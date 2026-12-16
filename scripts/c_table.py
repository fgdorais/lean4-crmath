#!/usr/bin/env python3
"""Prints a CORE-MATH C table (flattened in row-major order) as Lean `hexf!` entries.

Usage: c_table.py FILE START_LINE END_LINE  (1-based, inclusive)

Decimal entries are converted to hexadecimal; they must be exact binary64 values."""
import re, sys
from fractions import Fraction

f, a, b = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
text = ''.join(open(f).readlines()[a-1:b])
text = text.split('=', 1)[1] if '=' in text else text
text = re.sub(r'//.*|/\*.*?\*/', '', text, flags=re.S)
HEX = r'-?0x[0-9a-fA-F.]+p[-+]?\d+'
DEC = r'(?<![\w.])-?\d+(?:\.\d*)?(?:[eE][-+]?\d+)?(?![\w.])'
toks = re.findall(HEX + '|' + DEC, text)
items = []
for t in toks:
    if not t.lstrip('-').startswith('0x'):
        v = float(t)
        assert Fraction(v) == Fraction(t), f'inexact decimal {t}'
        t = v.hex()
    items.append('hexf!"%s"' % t)
for i in range(0, len(items), 3):
    print('    ' + ', '.join(items[i:i+3]) + (',' if i + 3 < len(items) else ''))
print('-- %d entries' % len(items), file=sys.stderr)
