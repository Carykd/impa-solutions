import json, sys
from pathlib import Path
TOOLS = Path(__file__).resolve().parent
ROOT = TOOLS.parent
sys.path.insert(0, str(TOOLS))
from solver import Level

path = ROOT / 'data' / 'solutions.json'
sol = json.load(open(path, encoding='utf8'))
bad = []
for n, seq in sorted(sol.items(), key=lambda x: int(x[0])):
    ok, st, p = Level(int(n)).verify(seq)
    if not ok:
        bad.append((n, st, p))
print('solutions:', len(sol))
print('bad:', bad)
print('missing:', [i for i in range(1, 81) if str(i) not in sol])
