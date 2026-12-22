"""Read and write the compressed certificate maps in `maps/`.

A map assigns 24 nonnegative integers to each of the 2^20 input words. On disk the values are
split into bytes and stored as (output, byte, word), least significant byte first, inside one
.xz stream. `maps/maps.json` gives the scale, the byte width and the SHA-256 of each file.
"""
import hashlib
import json
import lzma
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
WORDS, OUTPUTS = 1 << 20, 24
INDEX = json.loads((HERE / "maps/maps.json").read_text()) if (HERE / "maps/maps.json").is_file() else {}


def pack(values: np.ndarray, width: int) -> bytes:
    planes = values.astype("<i4").view("u1").reshape(WORDS, OUTPUTS, 4)
    if planes[:, :, width:].any():
        raise ValueError("byte width too small")
    data = np.ascontiguousarray(planes[:, :, :width].transpose(1, 2, 0)).tobytes()
    return lzma.compress(data, preset=6)


def load(name: str) -> tuple[np.ndarray, dict]:
    """Return the map as an int32 array of shape (words, outputs), after checking its hash."""
    info = INDEX[name]
    blob = (HERE / "maps" / info["file"]).read_bytes()
    if hashlib.sha256(blob).hexdigest() != info["sha256"]:
        raise ValueError(f"{info['file']}: SHA-256 mismatch")
    width = info["byte_width"]
    planes = np.frombuffer(lzma.decompress(blob), "u1").reshape(OUTPUTS, width, WORDS)
    values = np.zeros((WORDS, OUTPUTS), np.int32)
    for b in range(width):
        values |= planes[:, b, :].T.astype(np.int32) << (8 * b)
    return values, info
