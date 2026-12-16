"""compact_bound plus distinctness of retained first/last occurrence positions."""
import sys,time,json
from pathlib import Path
root=str(Path(__file__).resolve().parent.parent)
sys.path.insert(0,str(Path(__file__).resolve().parent))
from cpsat_compact import Level, graph, cp_model

def solve_bound2(n, cap, workers=4, secs=20, distinct=True, order=True):
    lv=Level(n); nodes,_,out=graph(lv)
    m=cp_model.CpModel()
    x=[{i:m.new_int_var(0,cap,'') for i in nodes} for _ in range(2)]
    even,odd=[sum(row.values()) for row in x]
    m.add_linear_constraint(even-odd,0,1)
    m.add(even+odd<=cap)
    events=[(p,j) for p in range(2) for j in nodes]
    first,last,active,repeated={},{},{},{}
    if order:
        for p,j in events:
            a=p,j; count=x[p][j]
            active[a]=m.new_bool_var('')
            m.add(count>=active[a]); m.add(count<=cap*active[a])
            first[a]=m.new_int_var(1,cap+1,''); last[a]=m.new_int_var(0,cap,'')
            m.add(first[a]==cap+1).only_enforce_if(~active[a])
            m.add(last[a]==0).only_enforce_if(~active[a])
            m.add(last[a]>=first[a]+2*(count-1)).only_enforce_if(active[a])
            m.add(last[a]<=even+odd)
            repeated[a]=m.new_bool_var('')
            m.add(count>=2).only_enforce_if(repeated[a])
            m.add(count<=1).only_enforce_if(~repeated[a])
            m.add(last[a]==first[a]).only_enforce_if([active[a],~repeated[a]])
            for v in (first[a],last[a]):
                m.add(v==2*m.new_int_var(0,cap//2,'')+1+p).only_enforce_if(active[a])
        for i in nodes:
            incoming=[a for a in events if i in out[a[0]][a[1]]]
            if not lv.init[i]:
                earliest=m.new_int_var(1,cap+1,'')
                if incoming: m.add_min_equality(earliest,[first[a] for a in incoming])
                else: m.add(earliest==cap+1)
                for p in range(2): m.add(first[p,i]>earliest).only_enforce_if(active[p,i])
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
        if distinct:
            # Retained occurrence positions: every active event's first, plus its last if repeated.
            occ=[]; base=cap+2; tag=0
            for a in events:
                p,j=a
                # first position (sentinel if inactive)
                v1=m.new_int_var(0,base+2*len(events)+5,'')
                m.add(v1==first[a]).only_enforce_if(active[a])
                m.add(v1==base+tag).only_enforce_if(~active[a]); tag+=1
                occ.append(v1)
                # last position only if repeated (count>=2)
                v2=m.new_int_var(0,base+2*len(events)+5,'')
                m.add(v2==last[a]).only_enforce_if(repeated[a])
                m.add(v2==base+tag).only_enforce_if(~repeated[a]); tag+=1
                occ.append(v2)
            m.add_all_different(occ)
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
    for n,cap in [(75,24),(75,23),(75,22),(80,26),(80,25),(47,20),(22,7)]:
        print('Lv',n,'cap',cap,solve_bound2(n,cap,workers=8,secs=30),flush=True)
