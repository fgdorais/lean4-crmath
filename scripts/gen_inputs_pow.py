#!/usr/bin/env python3
"""Prints pairs of inputs (hex bit patterns) for comparing a `pow` port against CORE-MATH: the
cases of a CORE-MATH `.wc` file (`x,y` per line), then random bit patterns, random pairs whose
power stays in range, bases near 1, exact powers, and all pairs of special values.

Usage: gen_inputs_pow.py 32|64 WC_FILE [N]"""
import math, random, struct, sys

w = int(sys.argv[1])
fmt, ifmt, hx = ('<f', '<I', '%08X') if w == 32 else ('<d', '<Q', '%016X')
emin, emax = (-149, 128) if w == 32 else (-1074, 1024)

def bits(x):
    return hx % struct.unpack(ifmt, struct.pack(fmt, x))[0]

def rnd(x):
    """Rounds a double to the format (to nearest)."""
    return struct.unpack(fmt, struct.pack(fmt, x))[0] if w == 32 else x

n = int(sys.argv[3]) if len(sys.argv) > 3 else 1000000
random.seed(1)
out = sys.stdout.write
def pair(x, y):
    try:
        out(f'{bits(rnd(x))} {bits(rnd(y))}\n')
    except (OverflowError, struct.error):
        pass
for line in open(sys.argv[2]):
    line = line.split('#')[0].strip()
    if not line or line.startswith('#'):
        continue
    try:
        x, y = (float.fromhex(t) for t in line.split(',')[:2])
        pair(x, y)
    except ValueError:
        pass
for _ in range(n):
    out(hx % random.getrandbits(w) + ' ' + hx % random.getrandbits(w) + '\n')
# random bases, exponents chosen so that the result is near the representable range
for _ in range(2 * n):
    x = math.ldexp(random.random() + 0.5, random.randint(emin, emax - 1))
    if random.random() < 0.3:
        x = -x
    t = random.uniform(emin - 30, emax + 10)
    y = t / math.log2(abs(rnd(x))) if rnd(x) not in (0.0, 1.0, -1.0) else t
    if x < 0 or random.random() < 0.2:
        y = float(round(y))
    pair(x, y)
# bases near 1 with large exponents
for _ in range(n):
    x = 1 + random.uniform(-1, 1) * 2.0 ** -random.randint(1, 60 if w == 64 else 30)
    y = random.uniform(-1, 1) * 2.0 ** random.randint(0, 70 if w == 64 else 40)
    pair(x, y)
# exact and near-exact powers
for _ in range(n // 4):
    m = random.choice([1, 3, 5, 7, 9, 11, 13, 15, 17, 25, 27, 81, 243, 625, 3125])
    k = random.randint(-80, 80)
    y = random.choice([2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0.5, 0.25, 0.125, 1.5,
                       2.5, 0.75, -0.5, -1, -2, -3, -0.25, -1.5, 1 / 3, 1.0 / 16, 3.0 / 8])
    x = math.ldexp(m, k)
    if random.random() < 0.5:
        x = x * x
    pair(x, y)
    pair(-x, y)
    pair(math.ldexp(1, random.randint(emin, emax - 1)), float(random.randint(-200, 200)))
special = [0.0, -0.0, 1.0, -1.0, 0.5, -0.5, 2.0, -2.0, 3.0, -3.0, 1.5, -1.5, 0.25, 4.0,
           math.inf, -math.inf, math.nan, math.ldexp(1, emin), -math.ldexp(1, emin),
           rnd(math.ldexp(2 - 2.0 ** (-23 if w == 32 else -52), emax - 1)), 1e-30, 1e30]
for x in special:
    for y in special:
        pair(x, y)
