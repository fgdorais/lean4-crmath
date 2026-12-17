#!/usr/bin/env python3
"""Prints N pairs of binary32 inputs (hex bit patterns): the cases of an optional CORE-MATH `.wc`
file (`x,y` per line), random bit patterns, random values with nearby and with distant exponents,
scaled Pythagorean triples, and all pairs of special values.

Usage: gen_inputs32_2.py [N] [WC_FILE]"""
import math, random, struct, sys

def bits(x):
    return '%08X' % struct.unpack('<I', struct.pack('<f', x))[0]

n = int(sys.argv[1]) if len(sys.argv) > 1 else 1000000
random.seed(1)
w = sys.stdout.write
if len(sys.argv) > 2:
    for line in open(sys.argv[2]):
        line = line.strip()
        if not line or line.startswith('#'):
            continue
        try:
            x, y = (float.fromhex(t) for t in line.split(',')[:2])
            w(f'{bits(x)} {bits(y)}\n')
        except ValueError:
            pass
for _ in range(n):
    w('%08X %08X\n' % (random.getrandbits(32), random.getrandbits(32)))
for _ in range(2 * n):
    e = random.randint(-149, 127)
    x = math.ldexp(random.random(), e)
    y = math.ldexp(random.random(), e - random.randint(0, 14))
    try:
        w(f'{bits(random.choice([x, -x]))} {bits(y)}\n')
    except OverflowError:
        pass
for _ in range(n // 4):
    a, b = random.randint(1, 2**11), random.randint(1, 2**11)
    e = random.randint(-160, 100)
    w(f'{bits(math.ldexp(a * a - b * b, e))} {bits(math.ldexp(2 * a * b, e))}\n')
for _ in range(n // 4):
    e = random.randint(-149, 127)
    x = math.ldexp(random.random(), e)
    y = math.ldexp(random.random(), e - random.randint(15, 60))
    try:
        w(f'{bits(random.choice([x, -x]))} {bits(random.choice([y, -y]))}\n')
        w(f'{bits(random.choice([y, -y]))} {bits(random.choice([x, -x]))}\n')
    except OverflowError:
        pass
specials = [0.0, -0.0, math.inf, -math.inf, math.nan, 1.0, -1.0, 2.0 ** -149, -2.0 ** -149,
            2.0 ** -126, 3.4028234663852886e38, -3.4028234663852886e38]
for s in specials:
    for t in specials:
        w(f'{bits(s)} {bits(t)}\n')
