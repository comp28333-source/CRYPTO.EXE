import base64
import binascii
import hashlib
import hmac
import os
import secrets
import string
import struct
import threading
import tkinter as tk
import zlib
from tkinter import filedialog, messagebox, ttk

MAGIC_V1 = b"PYENC01"  # 40 байт: 7(magic) + 1(alg) + 16(salt) + 16(nonce)
MAGIC_V2 = b"PYENC02"  # 41 байт: 7(magic) + 1(alg) + 1(flags) + 16(salt) + 16(nonce)
MAGIC_V3 = b"PYENC03"  # 41 байт: 7(magic) + 1(alg) + 1(flags) + 16(salt) + 16(nonce) + скрытое расширение в потоке
HEADER_V1 = 40
HEADER_V2 = 41
HEADER_V3 = 41
FLAG_ZLIB = 0x01
FLAG_HIDDEN_EXT = 0x02

ENC_EXT = ".blk"

ALG_CHACHA20 = 1
ALG_AES256 = 2
ALG_CHIMERA = 3
ALG_VORTEX = 4
ALG_SALSA20 = 5
ALG_TWOFISH = 6
ALG_SERPENT = 7
ALG_RC6 = 8
ALG_THREEFISH = 9
ALG_AES128 = 10
ALG_CITADEL = 11
ALG_XCHACHA20 = 12
ALG_BASTION = 13

ALG_LIST = [
    (ALG_CHACHA20, "ChaCha20 — быстрый стандарт (256-бит)"),
    (ALG_XCHACHA20, "XChaCha20 — расширенный HChaCha20 (256-бит)"),
    (ALG_AES256, "AES-256-CTR — мировой стандарт (256-бит)"),
    (ALG_AES128, "AES-128-CTR — быстрый стандарт (128-бит)"),
    (ALG_SALSA20, "Salsa20 — потоковый eSTREAM (256-бит)"),
    (ALG_TWOFISH, "Twofish-256 — финалист AES / Б. Шнайер"),
    (ALG_SERPENT, "Serpent-256 — финалист AES / 32 раунда"),
    (ALG_RC6, "RC6-256 — финалист AES / Р. Ривест"),
    (ALG_THREEFISH, "Threefish-256 — 256-бит блок / 72 раунда"),
    (ALG_CHIMERA, "Chimera-256 — Гибрид №1 (ARX+AES+BLAKE2b)"),
    (ALG_VORTEX, "Vortex-Cascade — Гибрид №2 (4-слойный каскад)"),
    (ALG_CITADEL, "Citadel-256 — Крепость (Serpent+Twofish+Threefish+BLAKE2b)"),
    (ALG_BASTION, "Bastion-512 — Макс. защита (5 шифров + 2 S-Box + 600k SHA-512)"),
]
ALG_NAMES = dict(ALG_LIST)
DISPLAY_NAMES = [name for _, name in ALG_LIST]
NAME_TO_ALG = {name: aid for aid, name in ALG_LIST}

TAG_SIZE = 32
PBKDF2_ITERS = 200_000
CHUNK_SIZE = 65536
M32 = 0xFFFFFFFF
M64 = 0xFFFFFFFFFFFFFFFF


def rotl32(v: int, r: int) -> int:
    return ((v << r) | (v >> (32 - r))) & M32


def rotr32(v: int, r: int) -> int:
    return ((v >> r) | (v << (32 - r))) & M32


def xor_bytes(a: bytes, b: bytes) -> bytes:
    n = len(a)
    if n == 0:
        return b""
    va = int.from_bytes(a, "little")
    vb = int.from_bytes(b[:n], "little")
    return (va ^ vb).to_bytes(n, "little")


def _build_dynamic_sbox(seed: bytes):
    arr = list(range(256))
    stream, c = b"", 0
    while len(stream) < 512:
        stream += hashlib.sha3_256(seed + c.to_bytes(4, "big")).digest()
        c += 1
    pos = 0
    for i in range(255, 0, -1):
        j = int.from_bytes(stream[pos:pos + 2], "big") % (i + 1)
        pos += 2
        arr[i], arr[j] = arr[j], arr[i]
    inv = [0] * 256
    for idx, v in enumerate(arr):
        inv[v] = idx
    return bytes(arr), bytes(inv)


def split_name_ext(path: str):
    dirname, basename = os.path.split(path)
    lower = basename.lower()
    for multi in (".tar.gz", ".tar.bz2", ".tar.xz", ".tar.zst"):
        if lower.endswith(multi) and len(basename) > len(multi):
            stem = basename[:-len(multi)]
            ext = basename[len(stem):]
            return os.path.join(dirname, stem), ext
    stem, ext = os.path.splitext(basename)
    return os.path.join(dirname, stem), ext


def _sanitize_ext(ext: str) -> str:
    ext = ext.replace("\x00", "").strip()
    if not ext:
        return ""
    if "/" in ext or "\\" in ext or ".." in ext:
        return ""
    if not ext.startswith("."):
        ext = "." + ext
    return ext


def _unique_path(path: str) -> str:
    stem, ext = split_name_ext(path)
    n = 1
    while True:
        cand = f"{stem} ({n}){ext}"
        if not os.path.exists(cand):
            return cand
        n += 1


class BufferedStreamCipher:
    """Точное совпадение ключевого потока при любой нарезке данных (в т.ч. после zlib)."""
    def __init__(self):
        self._buf = b""

    def _next_block(self) -> bytes:
        raise NotImplementedError

    def process(self, data: bytes) -> bytes:
        n = len(data)
        if n == 0:
            return b""
        buf = self._buf
        if len(buf) < n:
            chunks = [buf] if buf else []
            have = len(buf)
            while have < n:
                blk = self._next_block()
                chunks.append(blk)
                have += len(blk)
            buf = b"".join(chunks)
        ks = buf[:n]
        self._buf = buf[n:]
        return xor_bytes(data, ks)


# ===================== 1. ChaCha20 & XChaCha20 =====================
class ChaCha20Cipher(BufferedStreamCipher):
    def __init__(self, key: bytes, nonce16: bytes):
        super().__init__()
        self.key = struct.unpack("<8I", key)
        self.nonce = struct.unpack("<3I", nonce16[:12])
        self.counter = 1

    def _next_block(self) -> bytes:
        state = [0x61707865, 0x3320646E, 0x79622D32, 0x6B206574, *self.key, self.counter, *self.nonce]
        self.counter = (self.counter + 1) & M32
        x = state[:]
        for _ in range(10):
            for a, b, c, d in ((0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15)):
                x[a] = (x[a] + x[b]) & M32; x[d] = rotl32(x[d] ^ x[a], 16)
                x[c] = (x[c] + x[d]) & M32; x[b] = rotl32(x[b] ^ x[c], 12)
                x[a] = (x[a] + x[b]) & M32; x[d] = rotl32(x[d] ^ x[a], 8)
                x[c] = (x[c] + x[d]) & M32; x[b] = rotl32(x[b] ^ x[c], 7)
            for a, b, c, d in ((0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)):
                x[a] = (x[a] + x[b]) & M32; x[d] = rotl32(x[d] ^ x[a], 16)
                x[c] = (x[c] + x[d]) & M32; x[b] = rotl32(x[b] ^ x[c], 12)
                x[a] = (x[a] + x[b]) & M32; x[d] = rotl32(x[d] ^ x[a], 8)
                x[c] = (x[c] + x[d]) & M32; x[b] = rotl32(x[b] ^ x[c], 7)
        return struct.pack("<16I", *((x[i] + state[i]) & M32 for i in range(16)))


def _hchacha20(key32: bytes, nonce16: bytes) -> bytes:
    k = struct.unpack("<8I", key32)
    n = struct.unpack("<4I", nonce16)
    x = [0x61707865, 0x3320646E, 0x79622D32, 0x6B206574, *k, *n]
    for _ in range(10):
        for a, b, c, d in ((0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15)):
            x[a] = (x[a] + x[b]) & M32; x[d] = rotl32(x[d] ^ x[a], 16)
            x[c] = (x[c] + x[d]) & M32; x[b] = rotl32(x[b] ^ x[c], 12)
            x[a] = (x[a] + x[b]) & M32; x[d] = rotl32(x[d] ^ x[a], 8)
            x[c] = (x[c] + x[d]) & M32; x[b] = rotl32(x[b] ^ x[c], 7)
        for a, b, c, d in ((0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)):
            x[a] = (x[a] + x[b]) & M32; x[d] = rotl32(x[d] ^ x[a], 16)
            x[c] = (x[c] + x[d]) & M32; x[b] = rotl32(x[b] ^ x[c], 12)
            x[a] = (x[a] + x[b]) & M32; x[d] = rotl32(x[d] ^ x[a], 8)
            x[c] = (x[c] + x[d]) & M32; x[b] = rotl32(x[b] ^ x[c], 7)
    return struct.pack("<8I", x[0], x[1], x[2], x[3], x[12], x[13], x[14], x[15])


class XChaCha20Cipher(ChaCha20Cipher):
    def __init__(self, key: bytes, nonce16: bytes):
        subkey = _hchacha20(key, nonce16)
        subnonce = hashlib.blake2b(nonce16, key=key, person=b"XCHACHA_N", digest_size=16).digest()
        super().__init__(subkey, subnonce)


# ===================== 2. AES-256-CTR & AES-128-CTR (FIPS 197) =====================
def _gf_mul(a: int, b: int, poly: int) -> int:
    p = 0
    for _ in range(8):
        if b & 1:
            p ^= a
        hi = a & 0x80
        a = (a << 1) & 0xFF
        if hi:
            a ^= poly & 0xFF
        b >>= 1
    return p


def _build_aes_tables():
    def gf_inv(a):
        if a == 0:
            return 0
        res, base, exp = 1, a, 254
        while exp:
            if exp & 1:
                res = _gf_mul(res, base, 0x11B)
            base = _gf_mul(base, base, 0x11B)
            exp >>= 1
        return res

    sbox = []
    for i in range(256):
        v = gf_inv(i)
        s = v
        for r in range(1, 5):
            s ^= ((v << r) | (v >> (8 - r))) & 0xFF
        sbox.append(s ^ 0x63)

    t0, t1, t2, t3 = [], [], [], []
    for s in sbox:
        s2 = ((s << 1) ^ 0x1B) & 0xFF if (s & 0x80) else (s << 1)
        s3 = s2 ^ s
        t0.append((s2 << 24) | (s << 16) | (s << 8) | s3)
        t1.append((s3 << 24) | (s2 << 16) | (s << 8) | s)
        t2.append((s << 24) | (s3 << 16) | (s2 << 8) | s)
        t3.append((s << 24) | (s << 16) | (s3 << 8) | s2)
    return tuple(sbox), tuple(t0), tuple(t1), tuple(t2), tuple(t3)


SBOX, T0, T1, T2, T3 = _build_aes_tables()


class AES256CTRCipher(BufferedStreamCipher):
    def __init__(self, key: bytes, nonce16: bytes):
        super().__init__()
        self.rk = self._expand_key(key)
        self.ctr = int.from_bytes(nonce16, "big")
        self.mask128 = (1 << 128) - 1

    @staticmethod
    def _sub_word(w: int) -> int:
        return (
            (SBOX[(w >> 24) & 0xFF] << 24)
            | (SBOX[(w >> 16) & 0xFF] << 16)
            | (SBOX[(w >> 8) & 0xFF] << 8)
            | SBOX[w & 0xFF]
        )

    def _expand_key(self, key: bytes) -> tuple:
        w = list(struct.unpack(">8I", key))
        rcon = 1
        for i in range(8, 60):
            temp = w[i - 1]
            if i % 8 == 0:
                temp = ((temp << 8) & M32) | (temp >> 24)
                temp = self._sub_word(temp) ^ (rcon << 24)
                rcon = ((rcon << 1) ^ 0x1B) & 0xFF if (rcon & 0x80) else (rcon << 1)
            elif i % 8 == 4:
                temp = self._sub_word(temp)
            w.append(w[i - 8] ^ temp)
        return tuple(w)

    def _next_block(self) -> bytes:
        block = self.ctr.to_bytes(16, "big")
        self.ctr = (self.ctr + 1) & self.mask128
        rk, t0, t1, t2, t3, sb = self.rk, T0, T1, T2, T3, SBOX
        s0, s1, s2, s3 = struct.unpack(">4I", block)
        s0 ^= rk[0]; s1 ^= rk[1]; s2 ^= rk[2]; s3 ^= rk[3]
        for r in range(1, 14):
            k = r * 4
            n0 = t0[(s0 >> 24) & 0xFF] ^ t1[(s1 >> 16) & 0xFF] ^ t2[(s2 >> 8) & 0xFF] ^ t3[s3 & 0xFF] ^ rk[k]
            n1 = t0[(s1 >> 24) & 0xFF] ^ t1[(s2 >> 16) & 0xFF] ^ t2[(s3 >> 8) & 0xFF] ^ t3[s0 & 0xFF] ^ rk[k + 1]
            n2 = t0[(s2 >> 24) & 0xFF] ^ t1[(s3 >> 16) & 0xFF] ^ t2[(s0 >> 8) & 0xFF] ^ t3[s1 & 0xFF] ^ rk[k + 2]
            n3 = t0[(s3 >> 24) & 0xFF] ^ t1[(s0 >> 16) & 0xFF] ^ t2[(s1 >> 8) & 0xFF] ^ t3[s2 & 0xFF] ^ rk[k + 3]
            s0, s1, s2, s3 = n0, n1, n2, n3
        n0 = ((sb[(s0 >> 24) & 0xFF] << 24) | (sb[(s1 >> 16) & 0xFF] << 16) | (sb[(s2 >> 8) & 0xFF] << 8) | sb[s3 & 0xFF]) ^ rk[56]
        n1 = ((sb[(s1 >> 24) & 0xFF] << 24) | (sb[(s2 >> 16) & 0xFF] << 16) | (sb[(s3 >> 8) & 0xFF] << 8) | sb[s0 & 0xFF]) ^ rk[57]
        n2 = ((sb[(s2 >> 24) & 0xFF] << 24) | (sb[(s3 >> 16) & 0xFF] << 16) | (sb[(s0 >> 8) & 0xFF] << 8) | sb[s1 & 0xFF]) ^ rk[58]
        n3 = ((sb[(s3 >> 24) & 0xFF] << 24) | (sb[(s0 >> 16) & 0xFF] << 16) | (sb[(s1 >> 8) & 0xFF] << 8) | sb[s2 & 0xFF]) ^ rk[59]
        return struct.pack(">4I", n0, n1, n2, n3)


class AES128CTRCipher(BufferedStreamCipher):
    def __init__(self, key: bytes, nonce16: bytes):
        super().__init__()
        self.rk = self._expand_key(key[:16])
        self.ctr = int.from_bytes(nonce16, "big")
        self.mask128 = (1 << 128) - 1

    @staticmethod
    def _sub_word(w: int) -> int:
        return (
            (SBOX[(w >> 24) & 0xFF] << 24)
            | (SBOX[(w >> 16) & 0xFF] << 16)
            | (SBOX[(w >> 8) & 0xFF] << 8)
            | SBOX[w & 0xFF]
        )

    def _expand_key(self, key16: bytes) -> tuple:
        w = list(struct.unpack(">4I", key16))
        rcon = 1
        for i in range(4, 44):
            temp = w[i - 1]
            if i % 4 == 0:
                temp = ((temp << 8) & M32) | (temp >> 24)
                temp = self._sub_word(temp) ^ (rcon << 24)
                rcon = ((rcon << 1) ^ 0x1B) & 0xFF if (rcon & 0x80) else (rcon << 1)
            w.append(w[i - 4] ^ temp)
        return tuple(w)

    def _next_block(self) -> bytes:
        block = self.ctr.to_bytes(16, "big")
        self.ctr = (self.ctr + 1) & self.mask128
        rk, t0, t1, t2, t3, sb = self.rk, T0, T1, T2, T3, SBOX
        s0, s1, s2, s3 = struct.unpack(">4I", block)
        s0 ^= rk[0]; s1 ^= rk[1]; s2 ^= rk[2]; s3 ^= rk[3]
        for r in range(1, 10):
            k = r * 4
            n0 = t0[(s0 >> 24) & 0xFF] ^ t1[(s1 >> 16) & 0xFF] ^ t2[(s2 >> 8) & 0xFF] ^ t3[s3 & 0xFF] ^ rk[k]
            n1 = t0[(s1 >> 24) & 0xFF] ^ t1[(s2 >> 16) & 0xFF] ^ t2[(s3 >> 8) & 0xFF] ^ t3[s0 & 0xFF] ^ rk[k + 1]
            n2 = t0[(s2 >> 24) & 0xFF] ^ t1[(s3 >> 16) & 0xFF] ^ t2[(s0 >> 8) & 0xFF] ^ t3[s1 & 0xFF] ^ rk[k + 2]
            n3 = t0[(s3 >> 24) & 0xFF] ^ t1[(s0 >> 16) & 0xFF] ^ t2[(s1 >> 8) & 0xFF] ^ t3[s2 & 0xFF] ^ rk[k + 3]
            s0, s1, s2, s3 = n0, n1, n2, n3
        n0 = ((sb[(s0 >> 24) & 0xFF] << 24) | (sb[(s1 >> 16) & 0xFF] << 16) | (sb[(s2 >> 8) & 0xFF] << 8) | sb[s3 & 0xFF]) ^ rk[40]
        n1 = ((sb[(s1 >> 24) & 0xFF] << 24) | (sb[(s2 >> 16) & 0xFF] << 16) | (sb[(s3 >> 8) & 0xFF] << 8) | sb[s0 & 0xFF]) ^ rk[41]
        n2 = ((sb[(s2 >> 24) & 0xFF] << 24) | (sb[(s3 >> 16) & 0xFF] << 16) | (sb[(s0 >> 8) & 0xFF] << 8) | sb[s1 & 0xFF]) ^ rk[42]
        n3 = ((sb[(s3 >> 24) & 0xFF] << 24) | (sb[(s0 >> 16) & 0xFF] << 16) | (sb[(s1 >> 8) & 0xFF] << 8) | sb[s2 & 0xFF]) ^ rk[43]
        return struct.pack(">4I", n0, n1, n2, n3)


# ===================== 3. Chimera-256 (Гибрид №1) =====================
class Chimera256Cipher(BufferedStreamCipher):
    CONST = struct.unpack("<4I", b"CHIMERA-HYB-2026")

    def __init__(self, key: bytes, nonce16: bytes):
        super().__init__()
        self.key_words = struct.unpack("<8I", key)
        self.nonce16 = nonce16
        self.nonce_words = struct.unpack("<3I", nonce16[:12])
        self.rk = struct.unpack("<16I", hashlib.blake2b(key + nonce16, person=b"CHIMERA_RK", digest_size=64).digest())
        self.white_key = hashlib.blake2b(key, person=b"CHIMERA_WHT", digest_size=32).digest()
        self.counter = 1

    def _next_block(self) -> bytes:
        ctr = self.counter
        self.counter = (self.counter + 1) & M32
        state = [*self.CONST, *self.key_words, ctr, *self.nonce_words]
        x = state[:]
        rk, sb = self.rk, SBOX
        for r in range(12):
            for a, b, c, d in ((0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15)):
                x[a] = (x[a] + x[b]) & M32; x[d] = rotl32(x[d] ^ x[a], 16)
                x[c] = (x[c] + x[d]) & M32; x[b] = rotl32(x[b] ^ x[c], 12)
                x[a] = (x[a] + x[b]) & M32; x[d] = rotl32(x[d] ^ x[a], 8)
                x[c] = (x[c] + x[d]) & M32; x[b] = rotl32(x[b] ^ x[c], 7)
            for a, b, c, d in ((0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)):
                x[a] = (x[a] + x[b]) & M32; x[d] = rotl32(x[d] ^ x[a], 16)
                x[c] = (x[c] + x[d]) & M32; x[b] = rotl32(x[b] ^ x[c], 12)
                x[a] = (x[a] + x[b]) & M32; x[d] = rotl32(x[d] ^ x[a], 8)
                x[c] = (x[c] + x[d]) & M32; x[b] = rotl32(x[b] ^ x[c], 7)
            for idx in (r & 3, 4 + ((r + 1) & 3), 8 + ((r + 2) & 3), 12 + ((r + 3) & 3)):
                w = x[idx]
                x[idx] = (
                    sb[w & 0xFF] | (sb[(w >> 8) & 0xFF] << 8) | (sb[(w >> 16) & 0xFF] << 16) | (sb[(w >> 24) & 0xFF] << 24)
                ) ^ rk[(idx + r) & 15]

        mixed = struct.pack("<16I", *((x[i] + state[i]) & M32 for i in range(16)))
        whitening = hashlib.blake2b(self.white_key + self.nonce16 + struct.pack("<I", ctr), digest_size=64).digest()
        return xor_bytes(mixed, whitening)


# ===================== 4. Vortex-Cascade (Гибрид №2) =====================
class SHA3StreamCipher(BufferedStreamCipher):
    def __init__(self, key: bytes, nonce16: bytes):
        super().__init__()
        self.base = key + nonce16
        self.ctr = 0

    def _next_block(self) -> bytes:
        blk = hashlib.sha3_256(self.base + self.ctr.to_bytes(8, "big")).digest()
        self.ctr += 1
        return blk


class SHA3_512StreamCipher(BufferedStreamCipher):
    def __init__(self, key: bytes, nonce16: bytes):
        super().__init__()
        self.base = key + nonce16
        self.ctr = 0

    def _next_block(self) -> bytes:
        blk = hashlib.sha3_512(self.base + self.ctr.to_bytes(8, "big")).digest()
        self.ctr += 1
        return blk


class BLAKE2bStreamCipher(BufferedStreamCipher):
    def __init__(self, key: bytes, nonce16: bytes):
        super().__init__()
        self.key = key
        self.nonce16 = nonce16
        self.ctr = 0

    def _next_block(self) -> bytes:
        blk = hashlib.blake2b(self.nonce16 + self.ctr.to_bytes(8, "big"), key=self.key, digest_size=64).digest()
        self.ctr += 1
        return blk


class VortexCascadeCipher:
    def __init__(self, key: bytes, nonce16: bytes, decrypt: bool = False):
        self.decrypt = decrypt
        k_aes = hashlib.sha3_256(key + b"VORTEX_AES").digest()
        k_chacha = hashlib.sha3_256(key + b"VORTEX_CHACHA").digest()
        k_sha3 = hashlib.sha3_256(key + b"VORTEX_SHA3").digest()
        k_sbox = hashlib.sha3_256(key + nonce16 + b"VORTEX_SBOX").digest()

        self.aes = AES256CTRCipher(k_aes, nonce16)
        self.chacha = ChaCha20Cipher(k_chacha, bytes(b ^ 0xA5 for b in nonce16))
        self.sha3 = SHA3StreamCipher(k_sha3, nonce16)
        self.dyn_table, self.inv_table = _build_dynamic_sbox(k_sbox)

    def process(self, data: bytes) -> bytes:
        if not self.decrypt:
            d = self.aes.process(data)
            d = self.chacha.process(d)
            d = d.translate(self.dyn_table)
            return self.sha3.process(d)
        d = self.sha3.process(data)
        d = d.translate(self.inv_table)
        d = self.chacha.process(d)
        return self.aes.process(d)


# ===================== 5. Salsa20 (256-bit, eSTREAM) =====================
class Salsa20Cipher(BufferedStreamCipher):
    def __init__(self, key: bytes, nonce16: bytes):
        super().__init__()
        self.k = struct.unpack("<8I", key)
        self.n = struct.unpack("<2I", nonce16[:8])
        self.counter = 0

    def _next_block(self) -> bytes:
        c0 = self.counter & M32
        c1 = (self.counter >> 32) & M32
        self.counter += 1
        k, n = self.k, self.n
        state = [
            0x61707865, k[0], k[1], k[2],
            k[3], 0x3320646E, n[0], n[1],
            c0, c1, 0x79622D32, k[4],
            k[5], k[6], k[7], 0x6B206574,
        ]
        x = state[:]
        for _ in range(10):
            for a, b, c, d in ((0, 4, 8, 12), (5, 9, 13, 1), (10, 14, 2, 6), (15, 3, 7, 11)):
                x[b] ^= rotl32((x[a] + x[d]) & M32, 7)
                x[c] ^= rotl32((x[b] + x[a]) & M32, 9)
                x[d] ^= rotl32((x[c] + x[b]) & M32, 13)
                x[a] ^= rotl32((x[d] + x[c]) & M32, 18)
            for a, b, c, d in ((0, 1, 2, 3), (5, 6, 7, 4), (10, 11, 8, 9), (15, 12, 13, 14)):
                x[b] ^= rotl32((x[a] + x[d]) & M32, 7)
                x[c] ^= rotl32((x[b] + x[a]) & M32, 9)
                x[d] ^= rotl32((x[c] + x[b]) & M32, 13)
                x[a] ^= rotl32((x[d] + x[c]) & M32, 18)
        return struct.pack("<16I", *((x[i] + state[i]) & M32 for i in range(16)))


# ===================== 6. Twofish-256-CTR =====================
def _build_twofish_tables():
    ror4 = (0, 8, 1, 9, 2, 10, 3, 11, 4, 12, 5, 13, 6, 14, 7, 15)
    ashx = (0, 9, 2, 11, 4, 13, 6, 15, 8, 1, 10, 3, 12, 5, 14, 7)
    qt0 = ((8, 1, 7, 13, 6, 15, 3, 2, 0, 11, 5, 9, 14, 12, 10, 4), (2, 8, 11, 13, 15, 7, 6, 14, 3, 1, 9, 4, 0, 10, 12, 5))
    qt1 = ((14, 12, 11, 8, 1, 2, 3, 5, 15, 4, 10, 6, 7, 0, 9, 13), (1, 14, 2, 11, 4, 12, 3, 7, 6, 13, 10, 5, 15, 9, 0, 8))
    qt2 = ((11, 10, 5, 14, 6, 13, 9, 0, 12, 8, 15, 3, 2, 4, 7, 1), (4, 12, 7, 5, 1, 6, 9, 10, 0, 14, 13, 8, 2, 11, 3, 15))
    qt3 = ((13, 7, 15, 4, 1, 2, 6, 14, 9, 11, 3, 0, 8, 5, 12, 10), (11, 9, 5, 1, 12, 3, 13, 14, 6, 4, 7, 15, 2, 0, 8, 10))

    q0, q1 = [], []
    for n, dst in ((0, q0), (1, q1)):
        for x in range(256):
            a0, b0 = x >> 4, x & 15
            a1, b1 = a0 ^ b0, ror4[b0] ^ ashx[a0]
            a2, b2 = qt0[n][a1], qt1[n][b1]
            a3, b3 = a2 ^ b2, ror4[b2] ^ ashx[a2]
            a4, b4 = qt2[n][a3], qt3[n][b3]
            dst.append((b4 << 4) | a4)

    mds0, mds1, mds2, mds3 = [], [], [], []
    for x in range(256):
        m5b = _gf_mul(x, 0x5B, 0x169)
        mef = _gf_mul(x, 0xEF, 0x169)
        mds0.append(x | (m5b << 8) | (mef << 16) | (mef << 24))
        mds1.append(mef | (mef << 8) | (m5b << 16) | (x << 24))
        mds2.append(m5b | (mef << 8) | (x << 16) | (mef << 24))
        mds3.append(m5b | (x << 8) | (mef << 16) | (m5b << 24))
    return tuple(q0), tuple(q1), (tuple(mds0), tuple(mds1), tuple(mds2), tuple(mds3))


TF_Q0, TF_Q1, TF_MDS = _build_twofish_tables()
TF_RS = (
    (0x01, 0xA4, 0x55, 0x87, 0x5A, 0x58, 0xDB, 0x9E),
    (0xA4, 0x56, 0x82, 0xF3, 0x1E, 0xC6, 0x68, 0xE5),
    (0x02, 0xA1, 0xFC, 0xC1, 0x47, 0xAE, 0x3D, 0x19),
    (0xA4, 0x55, 0x87, 0x5A, 0x58, 0xDB, 0x9E, 0x03),
)


class Twofish256CTRCipher(BufferedStreamCipher):
    def __init__(self, key: bytes, nonce16: bytes):
        super().__init__()
        self.ctr = int.from_bytes(nonce16, "big")
        self.mask128 = (1 << 128) - 1
        self.k, self.mk = self._setup_key(key)

    @staticmethod
    def _h(x: int, l_words: tuple) -> int:
        q0, q1, mds = TF_Q0, TF_Q1, TF_MDS
        b0, b1, b2, b3 = x & 0xFF, (x >> 8) & 0xFF, (x >> 16) & 0xFF, (x >> 24) & 0xFF
        l0, l1, l2, l3 = l_words
        b0 = q1[b0] ^ (l3 & 0xFF); b1 = q0[b1] ^ ((l3 >> 8) & 0xFF)
        b2 = q0[b2] ^ ((l3 >> 16) & 0xFF); b3 = q1[b3] ^ ((l3 >> 24) & 0xFF)
        b0 = q1[b0] ^ (l2 & 0xFF); b1 = q1[b1] ^ ((l2 >> 8) & 0xFF)
        b2 = q0[b2] ^ ((l2 >> 16) & 0xFF); b3 = q0[b3] ^ ((l2 >> 24) & 0xFF)
        b0 = q1[q0[q0[b0] ^ (l1 & 0xFF)] ^ (l0 & 0xFF)]
        b1 = q0[q0[q1[b1] ^ ((l1 >> 8) & 0xFF)] ^ ((l0 >> 8) & 0xFF)]
        b2 = q1[q1[q0[b2] ^ ((l1 >> 16) & 0xFF)] ^ ((l0 >> 16) & 0xFF)]
        b3 = q0[q1[q1[b3] ^ ((l1 >> 24) & 0xFF)] ^ ((l0 >> 24) & 0xFF)]
        return mds[0][b0] ^ mds[1][b1] ^ mds[2][b2] ^ mds[3][b3]

    def _setup_key(self, key: bytes):
        mw = struct.unpack("<8I", key)
        me = (mw[0], mw[2], mw[4], mw[6])
        mo = (mw[1], mw[3], mw[5], mw[7])

        s_words = [0] * 4
        for i in range(4):
            chunk = key[8 * i:8 * i + 8]
            sb = [0] * 4
            for r in range(4):
                v = 0
                for c in range(8):
                    v ^= _gf_mul(TF_RS[r][c], chunk[c], 0x14D)
                sb[r] = v
            s_words[3 - i] = sb[0] | (sb[1] << 8) | (sb[2] << 16) | (sb[3] << 24)

        k = [0] * 40
        rho = 0x01010101
        for i in range(20):
            a = self._h((2 * i * rho) & M32, me)
            b = rotl32(self._h(((2 * i + 1) * rho) & M32, mo), 8)
            k[2 * i] = (a + b) & M32
            k[2 * i + 1] = rotl32((a + 2 * b) & M32, 9)

        q0, q1, mds = TF_Q0, TF_Q1, TF_MDS
        s0, s1, s2, s3 = s_words
        mk0, mk1, mk2, mk3 = [], [], [], []
        for x in range(256):
            mk0.append(mds[0][q1[q0[q0[q1[q1[x] ^ (s3 & 0xFF)] ^ (s2 & 0xFF)] ^ (s1 & 0xFF)] ^ (s0 & 0xFF)]])
            mk1.append(mds[1][q0[q0[q1[q1[q0[x] ^ ((s3 >> 8) & 0xFF)] ^ ((s2 >> 8) & 0xFF)] ^ ((s1 >> 8) & 0xFF)] ^ ((s0 >> 8) & 0xFF)]])
            mk2.append(mds[2][q1[q1[q0[q0[q0[x] ^ ((s3 >> 16) & 0xFF)] ^ ((s2 >> 16) & 0xFF)] ^ ((s1 >> 16) & 0xFF)] ^ ((s0 >> 16) & 0xFF)]])
            mk3.append(mds[3][q0[q1[q1[q0[q1[x] ^ ((s3 >> 24) & 0xFF)] ^ ((s2 >> 24) & 0xFF)] ^ ((s1 >> 24) & 0xFF)] ^ ((s0 >> 24) & 0xFF)]])
        return tuple(k), (tuple(mk0), tuple(mk1), tuple(mk2), tuple(mk3))

    def _next_block(self) -> bytes:
        block = self.ctr.to_bytes(16, "big")
        self.ctr = (self.ctr + 1) & self.mask128
        k, (m0, m1, m2, m3) = self.k, self.mk
        a, b, c, d = struct.unpack("<4I", block)
        a ^= k[0]; b ^= k[1]; c ^= k[2]; d ^= k[3]
        for r in range(16):
            t0 = m0[a & 0xFF] ^ m1[(a >> 8) & 0xFF] ^ m2[(a >> 16) & 0xFF] ^ m3[(a >> 24) & 0xFF]
            t1 = m0[(b >> 24) & 0xFF] ^ m1[b & 0xFF] ^ m2[(b >> 8) & 0xFF] ^ m3[(b >> 16) & 0xFF]
            c = rotr32(c ^ ((t0 + t1 + k[8 + 2 * r]) & M32), 1)
            d = rotl32(d, 1) ^ ((t0 + 2 * t1 + k[9 + 2 * r]) & M32)
            a, b, c, d = c, d, a, b
        return struct.pack("<4I", c ^ k[4], d ^ k[5], a ^ k[6], b ^ k[7])


# ===================== 7. Serpent-256-CTR =====================
SERPENT_SBOXES = (
    (3, 8, 15, 1, 10, 6, 5, 11, 14, 13, 4, 2, 7, 0, 9, 12),
    (15, 12, 2, 7, 9, 0, 5, 10, 1, 11, 14, 8, 6, 13, 3, 4),
    (8, 6, 7, 9, 3, 12, 10, 15, 13, 1, 14, 4, 0, 11, 5, 2),
    (0, 15, 11, 8, 12, 9, 6, 3, 13, 1, 2, 4, 10, 7, 5, 14),
    (1, 15, 8, 3, 12, 0, 11, 6, 2, 5, 4, 10, 9, 14, 7, 13),
    (15, 5, 2, 11, 4, 10, 9, 12, 0, 3, 14, 8, 13, 6, 7, 1),
    (7, 2, 12, 5, 8, 4, 6, 11, 14, 9, 1, 15, 13, 3, 10, 0),
    (1, 13, 15, 0, 14, 8, 2, 11, 7, 4, 12, 10, 9, 3, 5, 6),
)


class Serpent256CTRCipher(BufferedStreamCipher):
    def __init__(self, key: bytes, nonce16: bytes):
        super().__init__()
        self.ctr = int.from_bytes(nonce16, "big")
        self.mask128 = (1 << 128) - 1
        self.rk = self._expand_key(key)

    @staticmethod
    def _sbox(idx: int, x0: int, x1: int, x2: int, x3: int):
        sb = SERPENT_SBOXES[idx]
        y0 = y1 = y2 = y3 = 0
        for b in range(32):
            v = sb[((x0 >> b) & 1) | (((x1 >> b) & 1) << 1) | (((x2 >> b) & 1) << 2) | (((x3 >> b) & 1) << 3)]
            y0 |= (v & 1) << b
            y1 |= ((v >> 1) & 1) << b
            y2 |= ((v >> 2) & 1) << b
            y3 |= ((v >> 3) & 1) << b
        return y0, y1, y2, y3

    def _expand_key(self, key: bytes) -> tuple:
        w = list(struct.unpack("<8I", key))
        for i in range(132):
            val = w[i] ^ w[i + 3] ^ w[i + 5] ^ w[i + 7] ^ 0x9E3779B9 ^ i
            w.append(rotl32(val, 11))
        pre = w[8:]
        rk = []
        for j in range(33):
            rk.append(self._sbox((3 - j) & 7, pre[4 * j], pre[4 * j + 1], pre[4 * j + 2], pre[4 * j + 3]))
        return tuple(rk)

    def _next_block(self) -> bytes:
        block = self.ctr.to_bytes(16, "big")
        self.ctr = (self.ctr + 1) & self.mask128
        rk = self.rk
        x0, x1, x2, x3 = struct.unpack("<4I", block)
        for r in range(31):
            k0, k1, k2, k3 = rk[r]
            x0, x1, x2, x3 = self._sbox(r & 7, x0 ^ k0, x1 ^ k1, x2 ^ k2, x3 ^ k3)
            x0 = rotl32(x0, 13)
            x2 = rotl32(x2, 3)
            x1 = x1 ^ x0 ^ x2
            x3 = x3 ^ x2 ^ ((x0 << 3) & M32)
            x1 = rotl32(x1, 1)
            x3 = rotl32(x3, 7)
            x0 = x0 ^ x1 ^ x3
            x2 = x2 ^ x3 ^ ((x1 << 7) & M32)
            x0 = rotl32(x0, 5)
            x2 = rotl32(x2, 22)
        k0, k1, k2, k3 = rk[31]
        x0, x1, x2, x3 = self._sbox(7, x0 ^ k0, x1 ^ k1, x2 ^ k2, x3 ^ k3)
        f0, f1, f2, f3 = rk[32]
        return struct.pack("<4I", x0 ^ f0, x1 ^ f1, x2 ^ f2, x3 ^ f3)


# ===================== 8. RC6-32/20/256 (CTR) =====================
class RC6_256CTRCipher(BufferedStreamCipher):
    def __init__(self, key: bytes, nonce16: bytes):
        super().__init__()
        self.ctr = int.from_bytes(nonce16, "big")
        self.mask128 = (1 << 128) - 1
        self.s = self._expand_key(key)

    @staticmethod
    def _expand_key(key: bytes) -> tuple:
        l_arr = list(struct.unpack("<8I", key))
        s = [0] * 44
        s[0] = 0xB7E15163
        for i in range(1, 44):
            s[i] = (s[i - 1] + 0x9E3779B9) & M32
        a = b = i = j = 0
        for _ in range(132):
            a = s[i] = rotl32((s[i] + a + b) & M32, 3)
            b = l_arr[j] = rotl32((l_arr[j] + a + b) & M32, (a + b) & 31)
            i = (i + 1) % 44
            j = (j + 1) % 8
        return tuple(s)

    def _next_block(self) -> bytes:
        block = self.ctr.to_bytes(16, "big")
        self.ctr = (self.ctr + 1) & self.mask128
        s = self.s
        a, b, c, d = struct.unpack("<4I", block)
        b = (b + s[0]) & M32
        d = (d + s[1]) & M32
        for i in range(1, 21):
            t = rotl32((b * (2 * b + 1)) & M32, 5)
            u = rotl32((d * (2 * d + 1)) & M32, 5)
            a = (rotl32(a ^ t, u & 31) + s[2 * i]) & M32
            c = (rotl32(c ^ u, t & 31) + s[2 * i + 1]) & M32
            a, b, c, d = b, c, d, a
        a = (a + s[42]) & M32
        c = (c + s[43]) & M32
        return struct.pack("<4I", a, b, c, d)


# ===================== 9. Threefish-256 (CTR, 72 раунда) =====================
class Threefish256CTRCipher(BufferedStreamCipher):
    R256 = ((14, 16), (52, 57), (23, 40), (5, 37), (25, 33), (46, 12), (58, 22), (32, 32))

    def __init__(self, key: bytes, nonce16: bytes):
        super().__init__()
        self.ctr = 0
        k = list(struct.unpack("<4Q", key))
        k.append(0x1BD11BDAA9FC1A22 ^ k[0] ^ k[1] ^ k[2] ^ k[3])
        t0, t1 = struct.unpack("<2Q", nonce16)
        t = (t0, t1, t0 ^ t1)
        self.ks = tuple(
            (
                k[s % 5],
                (k[(s + 1) % 5] + t[s % 3]) & M64,
                (k[(s + 2) % 5] + t[(s + 1) % 3]) & M64,
                (k[(s + 3) % 5] + s) & M64,
            )
            for s in range(19)
        )

    def _next_block(self) -> bytes:
        block = self.ctr.to_bytes(32, "little")
        self.ctr += 1
        v0, v1, v2, v3 = struct.unpack("<4Q", block)
        ks, rot = self.ks, self.R256
        for d in range(72):
            if (d & 3) == 0:
                s = ks[d >> 2]
                v0 = (v0 + s[0]) & M64; v1 = (v1 + s[1]) & M64
                v2 = (v2 + s[2]) & M64; v3 = (v3 + s[3]) & M64
            r0, r1 = rot[d & 7]
            v0 = (v0 + v1) & M64
            v1 = (((v1 << r0) | (v1 >> (64 - r0))) & M64) ^ v0
            v2 = (v2 + v3) & M64
            v3 = (((v3 << r1) | (v3 >> (64 - r1))) & M64) ^ v2
            v1, v3 = v3, v1
        s = ks[18]
        return struct.pack("<4Q", (v0 + s[0]) & M64, (v1 + s[1]) & M64, (v2 + s[2]) & M64, (v3 + s[3]) & M64)


# ===================== 10. Citadel-256 (Крепость) =====================
class Citadel256Cipher:
    """5-слойная крепость: Serpent-256 -> DynSBox -> Twofish-256 -> Threefish-256 -> BLAKE2b-512."""
    def __init__(self, key: bytes, nonce16: bytes, decrypt: bool = False):
        self.decrypt = decrypt
        k_serp = hashlib.blake2b(key + nonce16, person=b"CITADEL_SERP", digest_size=32).digest()
        k_twof = hashlib.blake2b(key + nonce16, person=b"CITADEL_TWOF", digest_size=32).digest()
        k_tfish = hashlib.blake2b(key + nonce16, person=b"CITADEL_TFSH", digest_size=32).digest()
        k_sbox = hashlib.blake2b(key + nonce16, person=b"CITADEL_SBOX", digest_size=32).digest()
        k_wht = hashlib.blake2b(key + nonce16, person=b"CITADEL_WHT_", digest_size=32).digest()

        n_serp = hashlib.sha3_256(nonce16 + b"C_N1").digest()[:16]
        n_twof = hashlib.sha3_256(nonce16 + b"C_N2").digest()[:16]
        n_tfish = hashlib.sha3_256(nonce16 + b"C_N3").digest()[:16]
        n_wht = hashlib.sha3_256(nonce16 + b"C_N4").digest()[:16]

        self.serpent = Serpent256CTRCipher(k_serp, n_serp)
        self.twofish = Twofish256CTRCipher(k_twof, n_twof)
        self.threefish = Threefish256CTRCipher(k_tfish, n_tfish)
        self.whitening = BLAKE2bStreamCipher(k_wht, n_wht)
        self.dyn_table, self.inv_table = _build_dynamic_sbox(k_sbox)

    def process(self, data: bytes) -> bytes:
        if not self.decrypt:
            d = self.serpent.process(data)
            d = d.translate(self.dyn_table)
            d = self.twofish.process(d)
            d = self.threefish.process(d)
            return self.whitening.process(d)
        d = self.whitening.process(data)
        d = self.threefish.process(d)
        d = self.twofish.process(d)
        d = d.translate(self.inv_table)
        return self.serpent.process(d)


# ===================== 11. Bastion-512 (Макс. защита) =====================
class Bastion512Cipher:
    """8-слойный каскад: AES-256 -> SBox1 -> ChaCha20 -> Twofish-256 -> Serpent-256 -> SBox2 -> Threefish-256 -> SHA3-512."""
    def __init__(self, key: bytes, nonce16: bytes, decrypt: bool = False):
        self.decrypt = decrypt

        def dk(tag: bytes) -> bytes:
            return hashlib.sha3_512(key + nonce16 + tag).digest()[:32]

        def dn(tag: bytes) -> bytes:
            return hashlib.blake2b(nonce16 + tag, key=key, digest_size=16).digest()

        self.aes = AES256CTRCipher(dk(b"BASTION_AES"), dn(b"BN_1"))
        self.chacha = ChaCha20Cipher(dk(b"BASTION_CHACHA"), dn(b"BN_2"))
        self.twofish = Twofish256CTRCipher(dk(b"BASTION_TWOFISH"), dn(b"BN_3"))
        self.serpent = Serpent256CTRCipher(dk(b"BASTION_SERPENT"), dn(b"BN_4"))
        self.threefish = Threefish256CTRCipher(dk(b"BASTION_THREEFISH"), dn(b"BN_5"))
        self.sha3 = SHA3_512StreamCipher(hashlib.sha3_512(key + b"BASTION_SHA3").digest(), dn(b"BN_6"))
        self.sbox1, self.inv1 = _build_dynamic_sbox(dk(b"BASTION_SB1"))
        self.sbox2, self.inv2 = _build_dynamic_sbox(dk(b"BASTION_SB2"))

    def process(self, data: bytes) -> bytes:
        if not self.decrypt:
            d = self.aes.process(data)
            d = d.translate(self.sbox1)
            d = self.chacha.process(d)
            d = self.twofish.process(d)
            d = self.serpent.process(d)
            d = d.translate(self.sbox2)
            d = self.threefish.process(d)
            return self.sha3.process(d)
        d = self.sha3.process(data)
        d = self.threefish.process(d)
        d = d.translate(self.inv2)
        d = self.serpent.process(d)
        d = self.twofish.process(d)
        d = self.chacha.process(d)
        d = d.translate(self.inv1)
        return self.aes.process(d)


# ===================== Общая крипто-логика =====================
def derive_keys(password: str, salt: bytes, alg_id: int = ALG_CHACHA20):
    pwd_bytes = password.encode("utf-8")
    if alg_id == ALG_BASTION:
        km = hashlib.pbkdf2_hmac("sha512", pwd_bytes, salt + b"BASTION_KDF", 600_000, dklen=64)
        enc_key = hashlib.sha3_256(km[:32] + b"BASTION_ENC").digest()
        mac_key = hashlib.sha3_256(km[32:] + b"BASTION_MAC").digest()
        return enc_key, mac_key
    if alg_id == ALG_CITADEL:
        km = hashlib.pbkdf2_hmac("sha512", pwd_bytes, salt + b"CITADEL_KDF", 400_000, dklen=64)
        enc_key = hashlib.blake2b(km[:32], person=b"CITADEL_ENC", digest_size=32).digest()
        mac_key = hashlib.blake2b(km[32:], person=b"CITADEL_MAC", digest_size=32).digest()
        return enc_key, mac_key
    km = hashlib.pbkdf2_hmac("sha256", pwd_bytes, salt, PBKDF2_ITERS, dklen=64)
    return km[:32], km[32:]


def make_cipher(alg_id: int, enc_key: bytes, nonce: bytes, decrypt: bool = False):
    if alg_id == ALG_CHACHA20:
        return ChaCha20Cipher(enc_key, nonce)
    if alg_id == ALG_XCHACHA20:
        return XChaCha20Cipher(enc_key, nonce)
    if alg_id == ALG_AES256:
        return AES256CTRCipher(enc_key, nonce)
    if alg_id == ALG_AES128:
        return AES128CTRCipher(enc_key, nonce)
    if alg_id == ALG_CHIMERA:
        return Chimera256Cipher(enc_key, nonce)
    if alg_id == ALG_VORTEX:
        return VortexCascadeCipher(enc_key, nonce, decrypt=decrypt)
    if alg_id == ALG_SALSA20:
        return Salsa20Cipher(enc_key, nonce)
    if alg_id == ALG_TWOFISH:
        return Twofish256CTRCipher(enc_key, nonce)
    if alg_id == ALG_SERPENT:
        return Serpent256CTRCipher(enc_key, nonce)
    if alg_id == ALG_RC6:
        return RC6_256CTRCipher(enc_key, nonce)
    if alg_id == ALG_THREEFISH:
        return Threefish256CTRCipher(enc_key, nonce)
    if alg_id == ALG_CITADEL:
        return Citadel256Cipher(enc_key, nonce, decrypt=decrypt)
    if alg_id == ALG_BASTION:
        return Bastion512Cipher(enc_key, nonce, decrypt=decrypt)
    raise ValueError("Неизвестный алгоритм шифрования.")


def make_mac(alg_id: int, mac_key: bytes, initial_data: bytes):
    if alg_id in (ALG_CHIMERA, ALG_CITADEL):
        return hashlib.blake2b(initial_data, key=mac_key, digest_size=32)
    if alg_id in (ALG_VORTEX, ALG_BASTION):
        return hmac.new(mac_key, initial_data, hashlib.sha3_256)
    if alg_id in ALG_NAMES:
        return hmac.new(mac_key, initial_data, hashlib.sha256)
    raise ValueError("Неизвестный алгоритм MAC.")


def parse_header_bytes(buf: bytes):
    if len(buf) >= 8 and buf[:7] == MAGIC_V1:
        if len(buf) < HEADER_V1:
            raise ValueError("Неполный заголовок файла.")
        return HEADER_V1, buf[7], False, False, buf[8:24], buf[24:40]
    if len(buf) >= 9 and buf[:7] == MAGIC_V2:
        if len(buf) < HEADER_V2:
            raise ValueError("Неполный заголовок файла.")
        return HEADER_V2, buf[7], bool(buf[8] & FLAG_ZLIB), False, buf[9:25], buf[25:41]
    if len(buf) >= 9 and buf[:7] == MAGIC_V3:
        if len(buf) < HEADER_V3:
            raise ValueError("Неполный заголовок файла.")
        return HEADER_V3, buf[7], bool(buf[8] & FLAG_ZLIB), bool(buf[8] & FLAG_HIDDEN_EXT), buf[9:25], buf[25:41]
    raise ValueError("Формат данных не распознан.")


def inspect_encrypted_file(path: str):
    with open(path, "rb") as f:
        hdr = f.read(HEADER_V3)
    _, alg_id, compressed, hidden_ext, _, _ = parse_header_bytes(hdr)
    return alg_id, compressed, hidden_ext


def encrypt_file(in_path: str, out_path: str, password: str, alg_id: int, compress: bool, progress_cb):
    salt = os.urandom(16)
    nonce = os.urandom(16)
    progress_cb(0, "Генерация ключей...")
    enc_key, mac_key = derive_keys(password, salt, alg_id)
    cipher = make_cipher(alg_id, enc_key, nonce, decrypt=False)

    _, orig_ext = split_name_ext(in_path)
    ext_bytes = orig_ext.encode("utf-8")[:255]
    pad_len = max(0, 62 - len(ext_bytes))
    meta_block = struct.pack("<H", len(ext_bytes)) + ext_bytes + os.urandom(pad_len)

    flags = (FLAG_ZLIB if compress else 0) | FLAG_HIDDEN_EXT
    header = MAGIC_V3 + bytes([alg_id, flags]) + salt + nonce
    mac = make_mac(alg_id, mac_key, header)
    total_size = os.path.getsize(in_path)
    processed = 0
    comp = zlib.compressobj(level=6) if compress else None

    try:
        with open(in_path, "rb") as fin, open(out_path, "wb") as fout:
            fout.write(header)
            ct_meta = cipher.process(meta_block)
            mac.update(ct_meta)
            fout.write(ct_meta)

            while True:
                chunk = fin.read(CHUNK_SIZE)
                if not chunk:
                    break
                processed += len(chunk)
                data = comp.compress(chunk) if comp else chunk
                if data:
                    ct = cipher.process(data)
                    mac.update(ct)
                    fout.write(ct)
                pct = int(processed * 100 / total_size) if total_size else 100
                progress_cb(pct, f"Шифрование... {pct}%")
            if comp:
                tail = comp.flush()
                if tail:
                    ct = cipher.process(tail)
                    mac.update(ct)
                    fout.write(ct)
            fout.write(mac.digest())
    except Exception:
        if os.path.exists(out_path):
            try:
                os.remove(out_path)
            except OSError:
                pass
        raise


def decrypt_file(
    in_path: str,
    out_path: str,
    password: str,
    allow_decompress: bool,
    progress_cb,
    restore_ext: bool = True,
    overwrite_cb=None,
) -> str:
    total_size = os.path.getsize(in_path)
    with open(in_path, "rb") as fin:
        probe = fin.read(HEADER_V3)
        header_size, alg_id, compressed, has_hidden_ext, salt, nonce = parse_header_bytes(probe)
        if alg_id not in ALG_NAMES:
            raise ValueError("Неподдерживаемый метод шифрования.")
        if total_size < header_size + TAG_SIZE:
            raise ValueError("Файл слишком мал или повреждён.")

        header = probe[:header_size]
        fin.seek(header_size)

        progress_cb(0, "Проверка пароля и подписи...")
        enc_key, mac_key = derive_keys(password, salt, alg_id)

        ct_size = total_size - header_size - TAG_SIZE
        mac = make_mac(alg_id, mac_key, header)
        remaining = ct_size
        while remaining > 0:
            chunk = fin.read(min(CHUNK_SIZE, remaining))
            if not chunk:
                raise ValueError("Неожиданный конец файла.")
            mac.update(chunk)
            remaining -= len(chunk)
            pct = int((ct_size - remaining) * 50 / ct_size) if ct_size else 50
            progress_cb(pct, f"Проверка подписи... {pct * 2}%")

        file_tag = fin.read(TAG_SIZE)
        if len(file_tag) != TAG_SIZE or not hmac.compare_digest(mac.digest(), file_tag):
            raise ValueError("Неверный ключ (пароль) или файл повреждён!")

        cipher = make_cipher(alg_id, enc_key, nonce, decrypt=True)
        decomp = zlib.decompressobj() if (compressed and allow_decompress) else None
        fin.seek(header_size)
        remaining = ct_size

        orig_ext = ""
        if has_hidden_ext:
            if remaining < 2:
                raise ValueError("Повреждён зашифрованный блок метаданных.")
            len_ct = fin.read(2)
            remaining -= 2
            ext_len = struct.unpack("<H", cipher.process(len_ct))[0]
            meta_rest_len = max(62, ext_len)
            if remaining < meta_rest_len:
                raise ValueError("Повреждён зашифрованный блок метаданных.")
            meta_ct = fin.read(meta_rest_len)
            remaining -= meta_rest_len
            meta_pt = cipher.process(meta_ct)
            orig_ext = _sanitize_ext(meta_pt[:ext_len].decode("utf-8", errors="replace"))

        final_out_path = out_path
        if restore_ext and has_hidden_ext and orig_ext:
            if not final_out_path.lower().endswith(orig_ext.lower()):
                final_out_path = final_out_path + orig_ext

        if os.path.abspath(final_out_path) == os.path.abspath(in_path):
            stem, ext = split_name_ext(final_out_path)
            final_out_path = _unique_path(f"{stem}_decrypted{ext}")
        elif final_out_path != out_path and os.path.exists(final_out_path):
            should_overwrite = overwrite_cb(final_out_path) if overwrite_cb else False
            if not should_overwrite:
                final_out_path = _unique_path(final_out_path)

        try:
            with open(final_out_path, "wb") as fout:
                while remaining > 0:
                    chunk = fin.read(min(CHUNK_SIZE, remaining))
                    if not chunk:
                        break
                    pt = cipher.process(chunk)
                    out_bytes = decomp.decompress(pt) if decomp else pt
                    if out_bytes:
                        fout.write(out_bytes)
                    remaining -= len(chunk)
                    pct = 50 + (int((ct_size - remaining) * 50 / ct_size) if ct_size else 50)
                    progress_cb(pct, f"Расшифровка... {(pct - 50) * 2}%")
                if decomp:
                    tail = decomp.flush()
                    if tail:
                        fout.write(tail)
        except Exception:
            if os.path.exists(final_out_path):
                try:
                    os.remove(final_out_path)
                except OSError:
                    pass
            raise

        return final_out_path


def encrypt_text_data(text: str, password: str, alg_id: int, compress: bool) -> str:
    raw = text.encode("utf-8")
    payload = zlib.compress(raw, level=6) if compress else raw
    salt = os.urandom(16)
    nonce = os.urandom(16)
    enc_key, mac_key = derive_keys(password, salt, alg_id)
    flags = FLAG_ZLIB if compress else 0
    header = MAGIC_V3 + bytes([alg_id, flags]) + salt + nonce
    ct = make_cipher(alg_id, enc_key, nonce, decrypt=False).process(payload)
    mac = make_mac(alg_id, mac_key, header)
    mac.update(ct)
    return base64.b64encode(header + ct + mac.digest()).decode("ascii")


def decrypt_text_data(b64_text: str, password: str):
    cleaned = "".join(b64_text.split())
    try:
        blob = base64.b64decode(cleaned, validate=True)
    except (binascii.Error, ValueError):
        raise ValueError("Некорректный зашифрованный текст (ожидается Base64).")

    header_size, alg_id, compressed, _, salt, nonce = parse_header_bytes(blob)
    if alg_id not in ALG_NAMES:
        raise ValueError("Неподдерживаемый метод шифрования.")
    if len(blob) < header_size + TAG_SIZE:
        raise ValueError("Данные повреждены или обрезаны.")

    header = blob[:header_size]
    ct = blob[header_size:-TAG_SIZE]
    tag = blob[-TAG_SIZE:]

    enc_key, mac_key = derive_keys(password, salt, alg_id)
    mac = make_mac(alg_id, mac_key, header)
    mac.update(ct)
    if not hmac.compare_digest(mac.digest(), tag):
        raise ValueError("Неверный пароль или текст повреждён!")

    pt = make_cipher(alg_id, enc_key, nonce, decrypt=True).process(ct)
    if compressed:
        pt = zlib.decompress(pt)
    return pt.decode("utf-8"), alg_id, compressed


# ===================== Графический интерфейс =====================
class CryptoApp:
    def __init__(self, root: tk.Tk):
        self.root = root
        self.root.title(f"Шифратор файлов и текста ({len(ALG_LIST)} систем)")
        if self.root.winfo_screenwidth() > 750:
            self.root.geometry("660x640")
        self.busy = False

        self.enc_files = []
        self.dec_files = []
        self.dec_custom_out = False

        main = ttk.Frame(root, padding=8)
        main.pack(fill="both", expand=True)

        self.nb = ttk.Notebook(main)
        self.nb.pack(fill="both", expand=True)

        self.tab_enc = ttk.Frame(self.nb, padding=8)
        self.tab_dec = ttk.Frame(self.nb, padding=8)
        self.tab_txt = ttk.Frame(self.nb, padding=8)
        self.nb.add(self.tab_enc, text="ЗАКОДИРОВАТЬ")
        self.nb.add(self.tab_dec, text="РАСКОДИРОВАТЬ")
        self.nb.add(self.tab_txt, text="ТЕКСТ")

        self._build_encrypt_tab()
        self._build_decrypt_tab()
        self._build_text_tab()

        sf = ttk.Frame(main, padding=(0, 6, 0, 0))
        sf.pack(fill="x")
        self.progress = ttk.Progressbar(sf, mode="determinate", maximum=100)
        self.progress.pack(fill="x", pady=(0, 3))
        self.status_var = tk.StringVar(value="Готов к работе")
        ttk.Label(sf, textvariable=self.status_var).pack(anchor="w")

    # ---------- Вкладка ЗАКОДИРОВАТЬ ----------
    def _build_encrypt_tab(self):
        f = self.tab_enc
        self.enc_out_var = tk.StringVar()
        self.enc_out_label = tk.StringVar(value="4. Куда сохранить (.blk, исходное расширение будет скрыто):")
        self.enc_pass_var = tk.StringVar()
        self.enc_alg_var = tk.StringVar(value=DISPLAY_NAMES[0])
        self.enc_zip_var = tk.BooleanVar(value=True)
        self.enc_show_var = tk.BooleanVar(value=False)

        ttk.Label(f, text="1. Исходные файлы (1 или несколько):", font=("", 9, "bold")).pack(anchor="w")
        btns = ttk.Frame(f)
        btns.pack(fill="x", pady=(2, 4))
        ttk.Button(btns, text="Выбрать файлы...", command=lambda: self._add_enc_files(replace=True)).pack(side="left", padx=(0, 4))
        ttk.Button(btns, text="+ Добавить", command=lambda: self._add_enc_files(replace=False)).pack(side="left", padx=(0, 4))
        ttk.Button(btns, text="Папка...", command=self._add_enc_folder).pack(side="left", padx=(0, 4))
        ttk.Button(btns, text="Очистить", command=self._clear_enc_files).pack(side="right")

        lb_fr = ttk.Frame(f)
        lb_fr.pack(fill="x", pady=(0, 8))
        self.enc_listbox = tk.Listbox(lb_fr, height=4)
        sb = ttk.Scrollbar(lb_fr, orient="vertical", command=self.enc_listbox.yview)
        self.enc_listbox.config(yscrollcommand=sb.set)
        self.enc_listbox.pack(side="left", fill="x", expand=True)
        sb.pack(side="right", fill="y")

        ttk.Label(f, text="2. Метод шифрования:", font=("", 9, "bold")).pack(anchor="w")
        ttk.Combobox(
            f, textvariable=self.enc_alg_var, values=DISPLAY_NAMES, state="readonly"
        ).pack(fill="x", pady=(2, 4))
        ttk.Checkbutton(f, text="Сжимать перед шифрованием (zlib)", variable=self.enc_zip_var).pack(anchor="w", pady=(0, 8))

        ttk.Label(f, text="3. Ключ (пароль):", font=("", 9, "bold")).pack(anchor="w")
        r2 = ttk.Frame(f)
        r2.pack(fill="x", pady=(2, 2))
        self.enc_pass_entry = ttk.Entry(r2, textvariable=self.enc_pass_var, show="*")
        self.enc_pass_entry.pack(side="left", fill="x", expand=True, padx=(0, 6))
        ttk.Button(r2, text="Случайный", command=lambda: self._gen_password(self.enc_pass_var, self.enc_show_var, self.enc_pass_entry)).pack(side="right")
        ttk.Checkbutton(
            f, text="Показать пароль", variable=self.enc_show_var,
            command=lambda: self.enc_pass_entry.config(show="" if self.enc_show_var.get() else "*"),
        ).pack(anchor="w", pady=(0, 8))

        ttk.Label(f, textvariable=self.enc_out_label, font=("", 9, "bold")).pack(anchor="w")
        r3 = ttk.Frame(f)
        r3.pack(fill="x", pady=(2, 12))
        ttk.Entry(r3, textvariable=self.enc_out_var).pack(side="left", fill="x", expand=True, padx=(0, 6))
        self.enc_out_btn = ttk.Button(r3, text="Сохранить как...", command=self._choose_enc_out)
        self.enc_out_btn.pack(side="right")

        self.btn_enc = ttk.Button(f, text="ЗАШИФРОВАТЬ", command=self._start_encrypt)
        self.btn_enc.pack(fill="x", ipady=8)

    # ---------- Вкладка РАСКОДИРОВАТЬ ----------
    def _build_decrypt_tab(self):
        f = self.tab_dec
        self.dec_out_var = tk.StringVar()
        self.dec_out_label = tk.StringVar(value="3. Куда сохранить результат (расширение восстановится):")
        self.dec_pass_var = tk.StringVar()
        self.dec_info_var = tk.StringVar(value="Метод, сжатие и скрытое расширение определятся автоматически")
        self.dec_zip_var = tk.BooleanVar(value=True)
        self.dec_show_var = tk.BooleanVar(value=False)

        ttk.Label(f, text="1. Зашифрованные файлы (.blk / .enc):", font=("", 9, "bold")).pack(anchor="w")
        btns = ttk.Frame(f)
        btns.pack(fill="x", pady=(2, 4))
        ttk.Button(btns, text="Выбрать файлы...", command=lambda: self._add_dec_files(replace=True)).pack(side="left", padx=(0, 4))
        ttk.Button(btns, text="+ Добавить", command=lambda: self._add_dec_files(replace=False)).pack(side="left", padx=(0, 4))
        ttk.Button(btns, text="Очистить", command=self._clear_dec_files).pack(side="right")

        lb_fr = ttk.Frame(f)
        lb_fr.pack(fill="x", pady=(0, 4))
        self.dec_listbox = tk.Listbox(lb_fr, height=4)
        sb = ttk.Scrollbar(lb_fr, orient="vertical", command=self.dec_listbox.yview)
        self.dec_listbox.config(yscrollcommand=sb.set)
        self.dec_listbox.pack(side="left", fill="x", expand=True)
        sb.pack(side="right", fill="y")

        ttk.Label(f, textvariable=self.dec_info_var, foreground="#2b5b84").pack(anchor="w", pady=(0, 2))
        ttk.Checkbutton(f, text="Распаковать сжатие (zlib) — авто по файлу", variable=self.dec_zip_var).pack(anchor="w", pady=(0, 8))

        ttk.Label(f, text="2. Ключ (пароль):", font=("", 9, "bold")).pack(anchor="w")
        self.dec_pass_entry = ttk.Entry(f, textvariable=self.dec_pass_var, show="*")
        self.dec_pass_entry.pack(fill="x", pady=(2, 2))
        ttk.Checkbutton(
            f, text="Показать пароль", variable=self.dec_show_var,
            command=lambda: self.dec_pass_entry.config(show="" if self.dec_show_var.get() else "*"),
        ).pack(anchor="w", pady=(0, 8))

        ttk.Label(f, textvariable=self.dec_out_label, font=("", 9, "bold")).pack(anchor="w")
        r3 = ttk.Frame(f)
        r3.pack(fill="x", pady=(2, 12))
        ttk.Entry(r3, textvariable=self.dec_out_var).pack(side="left", fill="x", expand=True, padx=(0, 6))
        self.dec_out_btn = ttk.Button(r3, text="Сохранить как...", command=self._choose_dec_out)
        self.dec_out_btn.pack(side="right")

        self.btn_dec = ttk.Button(f, text="РАСШИФРОВАТЬ", command=self._start_decrypt)
        self.btn_dec.pack(fill="x", ipady=8)

    # ---------- Вкладка ТЕКСТ ----------
    def _build_text_tab(self):
        f = self.tab_txt
        self.txt_alg_var = tk.StringVar(value=DISPLAY_NAMES[0])
        self.txt_zip_var = tk.BooleanVar(value=True)
        self.txt_pass_var = tk.StringVar()
        self.txt_show_var = tk.BooleanVar(value=False)

        ttk.Label(f, text="Метод для шифрования текста:", font=("", 9, "bold")).pack(anchor="w")
        ttk.Combobox(
            f, textvariable=self.txt_alg_var, values=DISPLAY_NAMES, state="readonly"
        ).pack(fill="x", pady=(2, 4))
        ttk.Checkbutton(f, text="Сжимать текст (zlib) / авто-распаковка при расшифровке", variable=self.txt_zip_var).pack(anchor="w", pady=(0, 6))

        ttk.Label(f, text="Ключ (пароль):", font=("", 9, "bold")).pack(anchor="w")
        r2 = ttk.Frame(f)
        r2.pack(fill="x", pady=(2, 2))
        self.txt_pass_entry = ttk.Entry(r2, textvariable=self.txt_pass_var, show="*")
        self.txt_pass_entry.pack(side="left", fill="x", expand=True, padx=(0, 6))
        ttk.Button(r2, text="Случайный", command=lambda: self._gen_password(self.txt_pass_var, self.txt_show_var, self.txt_pass_entry)).pack(side="right")
        ttk.Checkbutton(
            f, text="Показать пароль", variable=self.txt_show_var,
            command=lambda: self.txt_pass_entry.config(show="" if self.txt_show_var.get() else "*"),
        ).pack(anchor="w", pady=(0, 6))

        bar = ttk.Frame(f)
        bar.pack(fill="x", pady=(0, 4))
        ttk.Label(bar, text="Текст / Шифр:", font=("", 9, "bold")).pack(side="left")
        ttk.Button(bar, text="Очистить", command=lambda: self.txt_box.delete("1.0", "end")).pack(side="right")
        ttk.Button(bar, text="Копировать", command=self._copy_text).pack(side="right", padx=4)
        ttk.Button(bar, text="Вставить", command=self._paste_text).pack(side="right")

        tf = ttk.Frame(f)
        tf.pack(fill="both", expand=True, pady=(0, 8))
        self.txt_box = tk.Text(tf, height=8, wrap="word")
        sb = ttk.Scrollbar(tf, orient="vertical", command=self.txt_box.yview)
        self.txt_box.config(yscrollcommand=sb.set)
        self.txt_box.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")

        act = ttk.Frame(f)
        act.pack(fill="x")
        self.btn_txt_enc = ttk.Button(act, text="ЗАШИФРОВАТЬ ТЕКСТ", command=lambda: self._run_text(True))
        self.btn_txt_dec = ttk.Button(act, text="РАСШИФРОВАТЬ ТЕКСТ", command=lambda: self._run_text(False))
        self.btn_txt_enc.pack(side="left", fill="x", expand=True, ipady=7, padx=(0, 4))
        self.btn_txt_dec.pack(side="right", fill="x", expand=True, ipady=7, padx=(4, 0))

    # ---------- Управление списками файлов ----------
    def _split_paths(self, res) -> list:
        if not res:
            return []
        if isinstance(res, str):
            return list(self.root.tk.splitlist(res))
        return list(res)

    @staticmethod
    def _default_enc_name(p: str) -> str:
        stem_path, _ = split_name_ext(p)
        return stem_path + ENC_EXT

    def _refresh_enc_ui(self):
        self.enc_listbox.delete(0, "end")
        for p in self.enc_files:
            self.enc_listbox.insert("end", p)
        if len(self.enc_files) <= 1:
            self.enc_out_label.set("4. Куда сохранить (.blk, исходное расширение будет скрыто):")
            self.enc_out_btn.config(text="Сохранить как...")
            self.enc_out_var.set(self._default_enc_name(self.enc_files[0]) if self.enc_files else "")
        else:
            self.enc_out_label.set(f"4. Папка сохранения .blk для {len(self.enc_files)} файлов (пусто = рядом с исходными):")
            self.enc_out_btn.config(text="Выбрать папку...")
            self.enc_out_var.set("")

    def _add_enc_files(self, replace: bool):
        res = filedialog.askopenfilenames(title="Выберите файл(ы) для шифрования")
        paths = self._split_paths(res)
        if not paths:
            return
        if replace:
            self.enc_files = []
        for p in paths:
            if p not in self.enc_files:
                self.enc_files.append(p)
        self._refresh_enc_ui()

    def _add_enc_folder(self):
        d = filedialog.askdirectory(title="Выберите папку (будут добавлены все файлы в ней)")
        if not d:
            return
        added = 0
        for name in sorted(os.listdir(d)):
            full = os.path.join(d, name)
            if os.path.isfile(full) and full not in self.enc_files:
                self.enc_files.append(full)
                added += 1
        self._refresh_enc_ui()
        if added == 0:
            messagebox.showinfo("Папка", "Новых файлов в выбранной папке не найдено.")

    def _clear_enc_files(self):
        self.enc_files.clear()
        self._refresh_enc_ui()

    def _choose_enc_out(self):
        if len(self.enc_files) <= 1:
            init = self.enc_out_var.get() or f"encrypted{ENC_EXT}"
            p = filedialog.asksaveasfilename(
                title="Сохранить зашифрованный файл",
                initialdir=os.path.dirname(init) or None,
                initialfile=os.path.basename(init),
                defaultextension=ENC_EXT,
                filetypes=[("Зашифрованные файлы (.blk)", "*.blk"), ("Все файлы", "*.*")],
            )
            if p:
                self.enc_out_var.set(p)
        else:
            d = filedialog.askdirectory(title="Выберите папку для сохранения зашифрованных файлов")
            if d:
                self.enc_out_var.set(d)

    def _refresh_dec_ui(self):
        self.dec_custom_out = False
        self.dec_listbox.delete(0, "end")
        for p in self.dec_files:
            self.dec_listbox.insert("end", p)
        if len(self.dec_files) == 0:
            self.dec_info_var.set("Метод, сжатие и скрытое расширение определятся автоматически")
            self.dec_zip_var.set(True)
            self.dec_out_label.set("3. Куда сохранить результат (расширение восстановится):")
            self.dec_out_btn.config(text="Сохранить как...")
            self.dec_out_var.set("")
        elif len(self.dec_files) == 1:
            p = self.dec_files[0]
            self.dec_out_label.set("3. Куда сохранить (расширение восстановится автоматически):")
            self.dec_out_btn.config(text="Сохранить как...")
            self.dec_out_var.set(self._default_dec_name(p))
            try:
                alg, comp, hidden_ext = inspect_encrypted_file(p)
                name = ALG_NAMES.get(alg, f"Неизвестный ({alg})")
                z = "да (zlib)" if comp else "нет"
                ext_note = " | Расширение скрыто (восстановится)" if hidden_ext else ""
                self.dec_zip_var.set(comp)
                self.dec_info_var.set(f"Метод: {name} | Сжатие: {z}{ext_note}")
            except Exception as e:
                self.dec_info_var.set(f"Внимание: {e}")
        else:
            self.dec_zip_var.set(True)
            self.dec_info_var.set(f"Выбрано файлов: {len(self.dec_files)} (сжатие и расширение определятся по каждому файлу)")
            self.dec_out_label.set(f"3. Папка сохранения для {len(self.dec_files)} файлов (пусто = рядом с исходными):")
            self.dec_out_btn.config(text="Выбрать папку...")
            self.dec_out_var.set("")

    @staticmethod
    def _default_dec_name(p: str) -> str:
        low = p.lower()
        if low.endswith(".blk") or low.endswith(".enc"):
            return p[:-4]
        base, ext = os.path.splitext(p)
        return f"{base}_decrypted{ext}"

    def _add_dec_files(self, replace: bool):
        res = filedialog.askopenfilenames(
            title="Выберите зашифрованные файлы",
            filetypes=[
                ("Зашифрованные файлы (.blk, .enc)", "*.blk *.enc"),
                ("Файлы .blk", "*.blk"),
                ("Файлы .enc", "*.enc"),
                ("Все файлы", "*.*"),
            ],
        )
        paths = self._split_paths(res)
        if not paths:
            return
        if replace:
            self.dec_files = []
        for p in paths:
            if p not in self.dec_files:
                self.dec_files.append(p)
        self._refresh_dec_ui()

    def _clear_dec_files(self):
        self.dec_files.clear()
        self._refresh_dec_ui()

    def _choose_dec_out(self):
        if len(self.dec_files) <= 1:
            init = self.dec_out_var.get() or "decrypted_file"
            p = filedialog.asksaveasfilename(
                title="Сохранить расшифрованный файл",
                initialdir=os.path.dirname(init) or None,
                initialfile=os.path.basename(init),
            )
            if p:
                self.dec_out_var.set(p)
                _, chosen_ext = os.path.splitext(p)
                self.dec_custom_out = bool(chosen_ext)
        else:
            d = filedialog.askdirectory(title="Выберите папку для сохранения расшифрованных файлов")
            if d:
                self.dec_out_var.set(d)

    # ---------- Вспомогательные ----------
    def _gen_password(self, pvar, svar, entry):
        alphabet = string.ascii_letters + string.digits + "!@#$%^&*-_"
        pwd = "".join(secrets.choice(alphabet) for _ in range(20))
        pvar.set(pwd)
        svar.set(True)
        entry.config(show="")
        self.root.clipboard_clear()
        self.root.clipboard_append(pwd)
        messagebox.showinfo("Пароль создан", "Надёжный пароль сгенерирован и скопирован в буфер обмена!")

    def _paste_text(self):
        try:
            clip = self.root.clipboard_get()
        except tk.TclError:
            messagebox.showwarning("Буфер пуст", "В буфере обмена нет текста.")
            return
        self.txt_box.delete("1.0", "end")
        self.txt_box.insert("1.0", clip)

    def _copy_text(self):
        content = self.txt_box.get("1.0", "end-1c")
        if not content:
            return
        self.root.clipboard_clear()
        self.root.clipboard_append(content)
        self.status_var.set("Текст скопирован в буфер обмена")

    def _set_busy(self, busy: bool):
        self.busy = busy
        state = "disabled" if busy else "normal"
        for btn in (self.btn_enc, self.btn_dec, self.btn_txt_enc, self.btn_txt_dec):
            btn.config(state=state)

    def _update_progress(self, pct: int, text: str):
        self.root.after(0, lambda: (self.progress.configure(value=pct), self.status_var.set(text)))

    def _ask_overwrite_from_thread(self, path: str) -> bool:
        ev = threading.Event()
        res = [False]

        def ask():
            res[0] = messagebox.askyesno(
                "Файл уже существует",
                f"Восстановленный файл уже существует:\n{path}\n\nПерезаписать? (Нет — сохранить под новым именем)",
            )
            ev.set()

        self.root.after(0, ask)
        ev.wait()
        return res[0]

    # ---------- Запуск файловых операций ----------
    def _start_encrypt(self):
        if self.busy:
            return
        if not self.enc_files:
            messagebox.showerror("Ошибка", "Выберите хотя бы один исходный файл.")
            return
        pwd = self.enc_pass_var.get()
        if not pwd:
            messagebox.showerror("Ошибка", "Введите ключ (пароль).")
            return

        alg = NAME_TO_ALG[self.enc_alg_var.get()]
        compress = self.enc_zip_var.get()
        out_spec = self.enc_out_var.get().strip()

        pairs = []
        if len(self.enc_files) == 1:
            in_p = self.enc_files[0]
            out_p = out_spec or self._default_enc_name(in_p)
            pairs.append((in_p, out_p))
        else:
            if out_spec and not os.path.isdir(out_spec):
                messagebox.showerror("Ошибка", "Указанная папка сохранения не существует.")
                return
            used_outs = set()
            for in_p in self.enc_files:
                stem_name = os.path.basename(split_name_ext(in_p)[0])
                parent_dir = out_spec if out_spec else os.path.dirname(in_p)
                cand = os.path.join(parent_dir, stem_name + ENC_EXT)
                idx_dup = 2
                while os.path.abspath(cand) in used_outs:
                    cand = os.path.join(parent_dir, f"{stem_name}_{idx_dup}{ENC_EXT}")
                    idx_dup += 1
                used_outs.add(os.path.abspath(cand))
                pairs.append((in_p, cand))

        for in_p, out_p in pairs:
            if not os.path.isfile(in_p):
                messagebox.showerror("Ошибка", f"Файл не найден:\n{in_p}")
                return
            if os.path.abspath(in_p) == os.path.abspath(out_p):
                messagebox.showerror("Ошибка", "Исходный и конечный файлы не должны совпадать!")
                return

        existing = [out_p for _, out_p in pairs if os.path.exists(out_p)]
        if existing:
            msg = f"Файл уже существует:\n{existing[0]}\nПерезаписать?" if len(existing) == 1 else f"Некоторые выходные файлы уже существуют ({len(existing)} шт.). Перезаписать их?"
            if not messagebox.askyesno("Подтверждение", msg):
                return

        self._set_busy(True)

        def worker():
            ok_cnt, errs = 0, []
            total = len(pairs)
            for idx, (in_p, out_p) in enumerate(pairs, 1):
                name = os.path.basename(in_p)
                try:
                    encrypt_file(
                        in_p, out_p, pwd, alg, compress,
                        lambda p, t, i=idx, n=name: self._update_progress(
                            int(((i - 1) * 100 + p) / total), f"[{i}/{total}] {n}: {t}"
                        ),
                    )
                    ok_cnt += 1
                except Exception as e:
                    errs.append(f"• {name}: {e}")
            self.root.after(0, lambda: self._batch_done("Шифрование", ok_cnt, total, errs))

        threading.Thread(target=worker, daemon=True).start()

    def _start_decrypt(self):
        if self.busy:
            return
        if not self.dec_files:
            messagebox.showerror("Ошибка", "Выберите хотя бы один зашифрованный файл.")
            return
        pwd = self.dec_pass_var.get()
        if not pwd:
            messagebox.showerror("Ошибка", "Введите ключ (пароль).")
            return

        allow_decomp = self.dec_zip_var.get()
        out_spec = self.dec_out_var.get().strip()
        pairs = []
        if len(self.dec_files) == 1:
            in_p = self.dec_files[0]
            out_p = out_spec or self._default_dec_name(in_p)
            pairs.append((in_p, out_p))
            restore_ext = not self.dec_custom_out
        else:
            if out_spec and not os.path.isdir(out_spec):
                messagebox.showerror("Ошибка", "Указанная папка сохранения не существует.")
                return
            for in_p in self.dec_files:
                def_name = os.path.basename(self._default_dec_name(in_p))
                out_p = os.path.join(out_spec, def_name) if out_spec else self._default_dec_name(in_p)
                pairs.append((in_p, out_p))
            restore_ext = True

        for in_p, out_p in pairs:
            if not os.path.isfile(in_p):
                messagebox.showerror("Ошибка", f"Файл не найден:\n{in_p}")
                return
            if os.path.abspath(in_p) == os.path.abspath(out_p):
                messagebox.showerror("Ошибка", "Исходный и конечный файлы не должны совпадать!")
                return

        existing = [out_p for _, out_p in pairs if os.path.exists(out_p)]
        if existing:
            msg = f"Файл уже существует:\n{existing[0]}\nПерезаписать?" if len(existing) == 1 else f"Некоторые выходные файлы уже существуют ({len(existing)} шт.). Перезаписать их?"
            if not messagebox.askyesno("Подтверждение", msg):
                return

        self._set_busy(True)

        def worker():
            ok_cnt, errs = 0, []
            last_out = None
            total = len(pairs)
            for idx, (in_p, out_p) in enumerate(pairs, 1):
                name = os.path.basename(in_p)
                try:
                    last_out = decrypt_file(
                        in_p, out_p, pwd, allow_decomp,
                        lambda p, t, i=idx, n=name: self._update_progress(
                            int(((i - 1) * 100 + p) / total), f"[{i}/{total}] {n}: {t}"
                        ),
                        restore_ext=restore_ext,
                        overwrite_cb=self._ask_overwrite_from_thread,
                    )
                    ok_cnt += 1
                except Exception as e:
                    errs.append(f"• {name}: {e}")
            self.root.after(0, lambda: self._batch_done("Расшифровка", ok_cnt, total, errs, last_out if total == 1 else None))

        threading.Thread(target=worker, daemon=True).start()

    def _batch_done(self, action: str, ok_cnt: int, total: int, errs: list, single_out: str = None):
        self._set_busy(False)
        if not errs:
            self.progress.configure(value=100)
            self.status_var.set(f"{action}: готово ({ok_cnt}/{total})")
            extra = f"\nСохранён как: {single_out}" if single_out else ""
            messagebox.showinfo("Успех", f"{action} завершена успешно!\nОбработано файлов: {ok_cnt}{extra}")
        else:
            self.progress.configure(value=0 if ok_cnt == 0 else int(ok_cnt * 100 / total))
            self.status_var.set(f"{action}: {ok_cnt}/{total}, с ошибками: {len(errs)}")
            err_txt = "\n".join(errs[:10])
            messagebox.showerror("Завершено с ошибками", f"Успешно: {ok_cnt} из {total}\n\nОшибки:\n{err_txt}")

    # ---------- Операции с текстом ----------
    def _run_text(self, encrypt: bool):
        if self.busy:
            return
        content = self.txt_box.get("1.0", "end-1c")
        if not content:
            messagebox.showerror("Ошибка", "Введите текст в поле.")
            return
        pwd = self.txt_pass_var.get()
        if not pwd:
            messagebox.showerror("Ошибка", "Введите ключ (пароль).")
            return

        alg = NAME_TO_ALG[self.txt_alg_var.get()]
        compress = self.txt_zip_var.get()
        self._set_busy(True)
        self._update_progress(30, "Обработка текста...")

        def worker():
            try:
                if encrypt:
                    res = encrypt_text_data(content, pwd, alg, compress)
                    msg = f"Текст зашифрован ({ALG_NAMES[alg]})"
                else:
                    res, used_alg, used_zip = decrypt_text_data(content, pwd)
                    z = ", zlib" if used_zip else ""
                    msg = f"Текст расшифрован ({ALG_NAMES.get(used_alg, used_alg)}{z})"

                def apply_ok():
                    self._set_busy(False)
                    self.txt_box.delete("1.0", "end")
                    self.txt_box.insert("1.0", res)
                    self.progress.configure(value=100)
                    self.status_var.set(msg)

                self.root.after(0, apply_ok)
            except Exception as e:
                def apply_err(err=e):
                    self._set_busy(False)
                    self.progress.configure(value=0)
                    self.status_var.set("Ошибка")
                    messagebox.showerror("Ошибка", str(err))

                self.root.after(0, apply_err)

        threading.Thread(target=worker, daemon=True).start()


if __name__ == "__main__":
    root = tk.Tk()
    try:
        icon_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "icon.png")
        if os.path.exists(icon_path):
            _app_icon = tk.PhotoImage(file=icon_path)
            root.iconphoto(True, _app_icon)
    except Exception:
        pass
    app = CryptoApp(root)
    root.mainloop()