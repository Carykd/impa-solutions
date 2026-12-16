import sys,json
from pathlib import Path
root=str(Path(__file__).resolve().parent.parent)
sys.path.insert(0,str(Path(__file__).resolve().parent))
from solver import Level
prog=json.load(open(str(Path(root)/'data'/'optimal_progress.json'),encoding='utf8'))
bad=[]; summary=[]
for n in range(1,81):
    if str(n) not in prog: continue
    rec=prog[str(n)]; seq=rec['seq']; lv=Level(n)
    st=lv.init; p=0; wins=[]; ok=True; why=''
    for idx,j in enumerate(seq):
        if not (isinstance(j,int) and 0<=j<lv.N): ok=False; why=f'bad index at {idx}: {j}'; break
        ns,np,ck,w=lv.apply(st,p,j)
        if not ck: ok=False; why=f'unchecked at step {idx+1} click {j}'; break
        st,p=ns,np
        if w: wins.append(idx+1)
    if ok:
        if not lv.is_goal(st,p): ok=False; why=f'final not goal state {st} parity {p}'
        if len(seq)!=rec.get('len',len(seq)): ok=False; why=f'len field mismatch {rec.get("len")} vs {len(seq)}'
        if wins != [len(seq)]: ok=False; why=f'wins {wins}'
    if not ok: bad.append((n,why))
print('entries',len(prog),'bad',bad)
print('nonoptimal',[int(k) for k,v in prog.items() if not v.get('optimal')])
# also verify against old solutions.json? not needed
