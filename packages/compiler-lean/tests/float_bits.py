"""Read Prism round-trip decimals as binary64, keeping signed zeros and ignoring NaN payloads."""

import math
import struct
import sys


def bits(text):
    x = float(text)
    return "nan" if math.isnan(x) else str(int.from_bytes(struct.pack(">d", x), "big"))


for line in sys.stdin:
    sys.stdout.write(line)
    if not line.startswith("("):
        print(*(bits(word) for word in line.split()))
