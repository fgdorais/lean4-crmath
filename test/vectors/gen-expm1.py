#!/usr/bin/env python3
"""
Generates `f64_expm1.txt.gz` and `f32_expm1.txt.gz` in Berkeley TestFloat format.

Usage: gen-expm1.py <path to CORE-MATH's src/binary64/expm1/expm1.wc>

Expected values are `exp x - 1` computed with mpmath at 1500 bits and rounded to nearest-even
with exact rational arithmetic. Requires the `mpmath` package.
"""
import gzip, math, random, struct, sys
from fractions import Fraction
import mpmath

mpmath.mp.prec = 1500

FORMATS = {
    64: dict(mbits=53, emin=-1022, emax=1023, nan=0x7FF8000000000000, digits=16, pack='d', int='Q'),
    32: dict(mbits=24, emin=-126, emax=127, nan=0x7FC00000, digits=8, pack='f', int='I'),
}

def to_bits(x, w):
    f = FORMATS[w]
    return struct.unpack('<' + f['int'], struct.pack('<' + f['pack'], x))[0]

def of_bits(b, w):
    f = FORMATS[w]
    return struct.unpack('<' + f['pack'], struct.pack('<' + f['int'], b))[0]

def round_nearest_even(q, w):
    """Rounds the nonzero rational `q` to format `w`; returns `(value, flags)`."""
    f = FORMATS[w]
    s = -1 if q < 0 else 1
    q = abs(q)
    e = q.numerator.bit_length() - q.denominator.bit_length()
    while Fraction(2) ** e > q: e -= 1
    while Fraction(2) ** (e + 1) <= q: e += 1
    ulp = max(e, f['emin']) - (f['mbits'] - 1)
    y = q / Fraction(2) ** ulp
    n, r = divmod(y.numerator, y.denominator)
    r = Fraction(r, y.denominator)
    if r > Fraction(1, 2) or (r == Fraction(1, 2) and n % 2): n += 1
    v = n * Fraction(2) ** ulp
    flags = 0x01  # inexact: `exp x - 1` is irrational for rational `x ≠ 0`
    if v >= Fraction(2) ** (f['emax'] + 1):
        return s * math.inf, flags | 0x04
    if e < f['emin']: flags |= 0x02
    return s * float(v), flags

def expm1(b, w):
    """Returns `(expected bits, flags)` for the input bit pattern `b`."""
    x = of_bits(b, w)
    if math.isnan(x): return FORMATS[w]['nan'], 0x00
    if math.isinf(x): return to_bits(math.inf if x > 0 else -1.0, w), 0x00
    if x == 0: return b, 0x00
    if x > 2000: return to_bits(math.inf, w), 0x05
    if x < -2000: return to_bits(-1.0, w), 0x01
    sign, man, exp, _ = mpmath.expm1(mpmath.mpf(x))._mpf_
    q = Fraction(int(man)) * Fraction(2) ** int(exp) * (-1 if sign else 1)
    v, flags = round_nearest_even(q, w)
    return to_bits(v, w), flags

def specials(w):
    f = FORMATS[w]
    xs = [0.0, 1.0, 2.0, 0.5, 1e-5, 0.15625, 0.25, 0.5 * math.log(2), math.log(2), 10.0, 20.0,
          math.inf, math.nan]
    if w == 64:
        xs += [5e-324, 2.2250738085072014e-308, 2 ** -53, 2 ** -54, 1.7976931348623157e308,
               709.782712893384, 709.7827128933841, 709.78, 36.04365338911715, 37.42994775023704,
               38.0, 54.0]
    else:
        xs += [1e-45, 1.1754944e-38, 2 ** -24, 2 ** -25, 3.4028235e38, 88.72283, 88.72284,
               88.7, 16.635532, 17.32868, 18.0, 25.0]
    xs = [of_bits(to_bits(x, w), w) for x in xs]
    out = []
    for x in xs:
        out += [to_bits(x, w), to_bits(-x, w)]
        if math.isfinite(x) and x != 0:
            b = to_bits(x, w)
            out += [b - 1, b + 1, (b - 1) | (1 << (w - 1)), (b + 1) | (1 << (w - 1))]
    return out

def randoms(w, n, seed):
    rng = random.Random(seed)
    out = []
    for i in range(n):
        k = i % 3
        if k == 0:
            x = rng.uniform(-60, 710) if w == 64 else rng.uniform(-30, 89)
        elif k == 1:
            x = rng.uniform(-1, 1) * 2.0 ** rng.randint(-1074 if w == 64 else -149, 0)
        else:
            out.append(rng.getrandbits(w)); continue
        out.append(to_bits(x, w))
    return out

def hard_cases(path):
    """Every 16th worst case from CORE-MATH's list, with both signs."""
    xs = []
    for line in open(path):
        t = line.split()[0] if line.strip() else ''
        if t.startswith('#') or not t or 'nan' in t or 'inf' in t: continue
        xs.append(float.fromhex(t.lstrip('+')))
    xs = xs[::16]
    return [to_bits(x, 64) for x in xs] + [to_bits(-x, 64) for x in xs]

def write(w, inputs):
    f = FORMATS[w]
    with gzip.GzipFile(f'f{w}_expm1.txt.gz', 'wb', mtime=0) as out:
        for b in inputs:
            r, flags = expm1(b, w)
            out.write(f"{b:0{f['digits']}X} {r:0{f['digits']}X} {flags:02X}\n".encode())

write(64, specials(64) + hard_cases(sys.argv[1]) + randoms(64, 4000, 1))
write(32, specials(32) + randoms(32, 12000, 2))
