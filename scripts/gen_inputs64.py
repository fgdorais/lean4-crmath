#!/usr/bin/env python3
"""Prints binary64 inputs (hex bit patterns) for comparing a port against CORE-MATH: every
hard-to-round case in a CORE-MATH `.wc` file, then random bit patterns, random values in
`[LO, HI]`, and random tiny values.

Usage: gen_inputs64.py WC_FILE LO HI [N]"""
import random, struct, sys

def bits(x):
    return '%016X' % struct.unpack('<Q', struct.pack('<d', x))[0]

wc, lo, hi = sys.argv[1], float(sys.argv[2]), float(sys.argv[3])
n = int(sys.argv[4]) if len(sys.argv) > 4 else 1000000
random.seed(1)
out = sys.stdout
for line in open(wc):
    t = line.split()
    if not t or t[0].startswith('#'):
        continue
    try:
        out.write(bits(float.fromhex(t[0])) + '\n')
    except ValueError:
        pass
for _ in range(2 * n):
    out.write('%016X\n' % random.getrandbits(64))
for _ in range(2 * n):
    out.write(bits(random.uniform(lo, hi)) + '\n')
for _ in range(n):
    out.write(bits(random.uniform(-0.3, 0.3) * 2.0 ** random.randint(-60, 0)) + '\n')
