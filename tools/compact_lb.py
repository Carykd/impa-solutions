"""Necessary-condition count/order lower-bound model (copied from compact_bound.py), returning status."""
import sys,time,json
from pathlib import Path
root=str(Path(__file__).resolve().parent.parent)
sys.path.insert(0,str(Path(__file__).resolve().parent))
from cpsat_compact import Level, graph, cp_model

def solve_bound(n, cap, order=True, workers=4, secs=15, suffix=False):
    lv=Level(n)
    nodes,_,out=graph(lv)
    m=cp_model.CpModel()
    x=[{i:m.new_int_var(0,cap,'') for i in nodes} for _ in range(2)]
    even,odd=[sum(row.values()) for row in x]
    m.add_linear_constraint(even-odd,0,1)
    m.add(even+odd<=cap)
    if order:
        events=[(p,j) for p in range(2) for j in nodes]
        first,last,active={},{},{}
        for p,j in events:
            a=p,j; count=x[p][j]
            active[a]=m.new_bool_var('')
            m.add(count>=active[a]); m.add(count<=cap*active[a])
            first[a]=m.new_int_var(1,cap+1,''); last[a]=m.new_int_var(0,cap,'')
            m.add(first[a]==cap+1).only_enforce_if(~active[a])
            m.add(last[a]==0).only_enforce_if(~active[a])
            m.add(last[a]>=first[a]+2*(count-1)).only_enforce_if(active[a])
            m.add(last[a]<=even+odd)
            repeated=m.new_bool_var('')
            m.add(count>=2).only_enforce_if(repeated)
            m.add(count<=1).only_enforce_if(~repeated)
            m.add(last[a]==first[a]).only_enforce_if([active[a],~repeated])
            for v in (first[a],last[a]):
                m.add(v==2*m.new_int_var(0,cap//2,'')+1+p).only_enforce_if(active[a])
        for i in nodes:
            incoming=[a for a in events if i in out[a[0]][a[1]]]
            if not lv.init[i]:
                earliest=m.new_int_var(1,cap+1,'')
                if incoming:
                    m.add_min_equality(earliest,[first[a] for a in incoming])
                else:
                    m.add(earliest==cap+1)
                for p in range(2):
                    m.add(first[p,i]>earliest).only_enforce_if(active[p,i])
            if lv.T0[i]<2:
                end=m.new_int_var(0,cap,'')
                m.add_max_equality(end,[last[0,i],last[1,i]])
                later=[]
                for a in incoming:
                    b=m.new_bool_var('')
                    m.add(last[a]<end).only_enforce_if([active[a],~b])
                    p,j=a
                    many=m.new_bool_var('')
                    m.add(x[p][j]<=1).only_enforce_if(~many)
                    m.add(first[a]+2*(x[p][j]-2)<end).only_enforce_if(many)
                    later.append(b)
                m.add(sum(later)<=lv.T0[i])
    for i in nodes:
        clicks=x[0][i]+x[1][i]
        boosts=sum(x[p][j] for p in range(2) for j in nodes if i in out[p][j])
        waste=lv.init[i]+boosts-clicks-lv.T0[i]
        m.add(waste>=0); m.add(waste<=boosts)
        used=m.new_bool_var('')
        m.add(waste==0).only_enforce_if(~used)
        m.add(clicks>=2-lv.T0[i]).only_enforce_if(used)
    m.minimize(even+odd)
    so=cp_model.CpSolver(); so.parameters.num_search_workers=workers; so.parameters.max_time_in_seconds=secs
    t0=time.time(); rc=so.solve(m); dt=time.time()-t0
    return so.status_name(rc), float(so.best_objective_bound), (float(so.objective_value) if rc in (cp_model.OPTIMAL,cp_model.FEASIBLE) else None), dt

if __name__=='__main__':
    prog=json.load(open(str(Path(root)/'data'/'optimal_progress.json'),encoding='utf8'))
    levels=[int(x) for x in sys.argv[1].split(',')] if len(sys.argv)>1 else list(range(1,81))
    bad=[]
    for n in levels:
        if str(n) not in prog: continue
        try:
            cap=len(prog[str(n)]['seq'])
            st,bd,val,dt=solve_bound(n,cap,order=True,workers=4,secs=20)
            opt=prog[str(n)].get('optimal',False)
            flag=''
            if st=='INFEASIBLE': flag=' *** INFEASIBLE (UNSOUND?)'; bad.append(n)
            elif bd>cap+1e-9: flag=' *** BOUND>CAP'; bad.append(n)
            print(f'Lv{n:2d} cap={cap:2d} opt={int(opt)} {st:10s} bound={bd:4.1f} val={val} t={dt:.2f}{flag}',flush=True)
        except Exception as e:
            print(f'Lv{n} SKIP {e}',flush=True)
    print('BAD',bad,flush=True)
