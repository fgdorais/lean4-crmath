#!/usr/bin/env python3
"""Prints pairs of binary64 inputs (hex bit patterns) for comparing a binary function port
against CORE-MATH: every case in a CORE-MATH `.wc` file (`x,y` per line), then random bit
patterns, random values with nearby exponents, subnormals, and scaled Pythagorean triples.

Usage: gen_inputs64_2.py WC_FILE [N]"""
import math, random, struct, sys

def bits(x):
    return '%016X' % struct.unpack('<Q', struct.pack('<d', x))[0]

wc = sys.argv[1]
n = int(sys.argv[2]) if len(sys.argv) > 2 else 1000000
random.seed(1)
w = sys.stdout.write
for line in open(wc):
    line = line.strip()
    if not line or line.startswith('#'):
        continue
    try:
        x, y = (float.fromhex(t) for t in line.split(',')[:2])
        w(f'{bits(x)} {bits(y)}\n')
    except ValueError:
        pass
for _ in range(n):
    w('%016X %016X\n' % (random.getrandbits(64), random.getrandbits(64)))
for _ in range(2 * n):
    e = random.randint(-1074, 1023)
    x = math.ldexp(random.random(), e)
    y = math.ldexp(random.random(), e - random.randint(0, 30))
    w(f'{bits(random.choice([x, -x]))} {bits(y)}\n')
for _ in range(n // 4):
    w(f'{bits(math.ldexp(random.random(), -1022))} {bits(math.ldexp(random.random(), -1022))}\n')
for _ in range(n // 4):
    a, b = random.randint(1, 2**26), random.randint(1, 2**26)
    e = random.randint(-1100, 960)
    x, y = math.ldexp(a * a - b * b, e), math.ldexp(2 * a * b, e)
    w(f'{bits(x)} {bits(y)}\n')
for s in [0.0, -0.0, math.inf, -math.inf, math.nan, 1.0, 5e-324, 1.7976931348623157e308]:
    for t in [0.0, -0.0, math.inf, -math.inf, math.nan, 1.0, 5e-324, 1.7976931348623157e308]:
        w(f'{bits(s)} {bits(t)}\n')
