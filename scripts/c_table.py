#!/usr/bin/env python3
"""Prints a CORE-MATH C table (flattened in row-major order) as Lean array entries.

Usage: c_table.py FILE START_LINE END_LINE     (1-based, inclusive)
       c_table.py FILE NAME[@K]                (K-th table named NAME, from 1)
Add --u64 for tables of integer bit patterns (printed as UInt64 literals); otherwise entries
are printed as `hexf!` literals, and decimal entries are converted to hexadecimal (they must be
exact binary64 values). Float32 tables (`float` or `{.f = ...}` unions) are read the same way."""
import re, sys
from fractions import Fraction

args = [a for a in sys.argv[1:] if not a.startswith('--')]
u64 = '--u64' in sys.argv
f = args[0]
src = open(f).read()
if len(args) == 3:
    text = ''.join(src.splitlines(True)[int(args[1]) - 1:int(args[2])])
    text = text.split('=', 1)[1] if '=' in text else text
else:
    name, _, k = args[1].partition('@')
    k = int(k or 1)
    ms = list(re.finditer(r'\b' + re.escape(name) + r'\s*(\[[^\]]*\])+\s*=\s*\{', src))
    m = ms[k - 1]
    depth, i = 1, m.end()
    while depth:
        depth += {'{': 1, '}': -1}.get(src[i], 0)
        i += 1
    text = src[m.end():i - 1]
text = re.sub(r'//[^\n]*|/\*.*?\*/', '', text, flags=re.S)
HEX = r'-?0x[0-9a-fA-F.]+p[-+]?\d+'
DEC = r'(?<![\w.])-?\d+(?:\.\d*)?(?:[eE][-+]?\d+)?(?![\w.])'
INT = r'0x[0-9a-fA-F]+'
items = []
if u64:
    items = [t for t in re.findall(INT, text)]
    per = 4
else:
    for t in re.findall(HEX + '|' + DEC, re.sub(r'(?<=[0-9a-fA-F.]p[-+]\d)f|(?<=\d)f\b', '', text)):
        if not t.lstrip('-').startswith('0x'):
            v = float(t)
            assert Fraction(v) == Fraction(t), f'inexact decimal {t}'
            t = v.hex()
        items.append('hexf!"%s"' % t)
    per = max(1, 96 // (max(len(i) for i in items) + 2))
for i in range(0, len(items), per):
    print('    ' + ', '.join(items[i:i+per]) + (',' if i + per < len(items) else ''))
print('-- %d entries' % len(items), file=sys.stderr)
