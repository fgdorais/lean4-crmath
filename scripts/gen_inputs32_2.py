#!/usr/bin/env python3
"""Prints N pairs of binary32 inputs (hex bit patterns): random bit patterns, random values with
nearby exponents, and scaled Pythagorean triples.

Usage: gen_inputs32_2.py [N]"""
import math, random, struct, sys

def bits(x):
    return '%08X' % struct.unpack('<I', struct.pack('<f', x))[0]

n = int(sys.argv[1]) if len(sys.argv) > 1 else 1000000
random.seed(1)
w = sys.stdout.write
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
