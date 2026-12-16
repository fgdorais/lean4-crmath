"""Print a CORE-MATH C table (flattened) as Lean `hexf!` entries.
Usage: c_table.py FILE START_LINE END_LINE  (1-based, inclusive)"""
import re, sys
f, a, b = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
text = ''.join(open(f).readlines()[a-1:b])
text = text.split('=', 1)[1] if '=' in text else text
toks = re.findall(r'-?0x[0-9a-fA-F.]+p[-+]?\d+|(?<![\w.])-?\d+(?![\w.])', text)
items = ['hexf!"%s"' % t for t in toks]
lines = []
for i in range(0, len(items), 3):
    lines.append('    ' + ', '.join(items[i:i+3]))
print(',\n'.join(lines))
print('-- %d entries' % len(items), file=sys.stderr)
