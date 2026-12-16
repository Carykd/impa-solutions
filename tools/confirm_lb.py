import sys,json,time
from pathlib import Path
root=str(Path(__file__).resolve().parent.parent)
sys.path.insert(0,str(Path(__file__).resolve().parent))
from compact_lb import solve_bound
from compact_lb3 import solve_bound3
prog=json.load(open(str(Path(root)/'data'/'optimal_progress.json'),encoding='utf8'))
for n in [74,77,78,79]:
    cap=len(prog[str(n)]['seq'])-1
    print('compact_lb Lv',n,'cap',cap,solve_bound(n,cap,order=True,workers=8,secs=30),flush=True)
for n in [75,80]:
    cap=len(prog[str(n)]['seq'])-1
    print('compact_lb3 Lv',n,'cap',cap,solve_bound3(n,cap,K=4,workers=8,secs=60),flush=True)
