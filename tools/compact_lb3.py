"""Strengthened necessary-condition abstraction: exact counts, retained last K positions,
distinctness, and local suffix state-machine simulation."""
import sys,time,json
from pathlib import Path
root=str(Path(__file__).resolve().parent.parent)
sys.path.insert(0,str(Path(__file__).resolve().parent))
from cpsat_compact import Level, graph, cp_model

def solve_bound3(n, cap, K=4, workers=8, secs=60, suffix_target_lt2=True):
    lv=Level(n); nodes,_,out=graph(lv)
    m=cp_model.CpModel()
    x=[{i:m.new_int_var(0,cap,'') for i in nodes} for _ in range(2)]
    even,odd=[sum(row.values()) for row in x]
    m.add_linear_constraint(even-odd,0,1)
    m.add(even+odd<=cap)
    events=[(p,j) for p in range(2) for j in nodes]
    first,last,active,repeated,ge,tails={},{},{},{},{},{}
    zero=m.new_int_var(0,0,'')
    for p,j in events:
        a=p,j; count=x[p][j]
        # threshold bools ge[t] iff count>=t  (t=1..K+1)
        g={}
        for t in range(1,K+2):
            b=m.new_bool_var('')
            m.add(count>=t).only_enforce_if(b)
            m.add(count<=t-1).only_enforce_if(~b)
            g[t]=b
        ge[a]=g
        active[a]=g[1]; repeated[a]=g[2]
        first[a]=m.new_int_var(1,cap+1,''); last[a]=m.new_int_var(0,cap,'')
        m.add(first[a]==cap+1).only_enforce_if(~active[a])
        m.add(last[a]==0).only_enforce_if(~active[a])
        m.add(last[a]>=first[a]+2*(count-1)).only_enforce_if(active[a])
        m.add(last[a]<=even+odd)
        m.add(last[a]==first[a]).only_enforce_if([active[a],~repeated[a]])
        for v in (first[a],last[a]):
            m.add(v==2*m.new_int_var(0,cap//2,'')+1+p).only_enforce_if(active[a])
        tl=[last[a]]
        for r in range(1,K):
            on=g[r+1]
            tp=m.new_int_var(0,cap,'')
            m.add(tp==0).only_enforce_if(~on)
            m.add(tp>=1).only_enforce_if(on)
            m.add(tp==2*m.new_int_var(0,cap//2,'')+1+p).only_enforce_if(on)
            m.add(tp<=tl[r-1]-2).only_enforce_if(on)
            m.add(tp>=first[a]).only_enforce_if(on)
            # if there is any earlier occurrence, at least 2 before tp
            m.add(tp>=first[a]+2).only_enforce_if(g[r+2])
            # if count==r+1, tp is the first occurrence
            m.add(tp==first[a]).only_enforce_if([on,~g[r+2]])
            tl.append(tp)
        tails[a]=tl
    # distinct retained occurrence positions
    occ=[]; base=cap+2; tag=0; span=base+2*len(events)*K+10
    for a in events:
        for r in range(K):
            on=ge[a][r+1]
            v=m.new_int_var(0,span,'')
            m.add(v==tails[a][r]).only_enforce_if(on)
            m.add(v==base+tag).only_enforce_if(~on); tag+=1
            occ.append(v)
    m.add_all_different(occ)
    # component constraints (same necessary conditions as compact_bound)
    for i in nodes:
        incoming=[a for a in events if i in out[a[0]][a[1]]]
        own=[(0,i),(1,i)]
        if not lv.init[i]:
            earliest=m.new_int_var(1,cap+1,'')
            if incoming: m.add_min_equality(earliest,[first[a] for a in incoming])
            else: m.add(earliest==cap+1)
            for a in own: m.add(first[a]>earliest).only_enforce_if(active[a])
        if lv.T0[i]<2:
            end=m.new_int_var(0,cap,'')
            m.add_max_equality(end,[last[0,i],last[1,i]])
            later=[]
            for a in incoming:
                b=m.new_bool_var('')
                m.add(last[a]<end).only_enforce_if([active[a],~b])
                p,j=a; many=m.new_bool_var('')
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
    # local suffix backward simulation for target<2 components
    for i in nodes:
        if suffix_target_lt2 and lv.T0[i]>=2: continue
        own=[(0,i),(1,i)]
        incoming=[a for a in events if i in out[a[0]][a[1]]]
        keys=[]
        for a in own+incoming:
            if a not in keys: keys.append(a)
        if not keys: continue
        streams={a:tails[a] for a in keys}
        post=m.new_int_var(0,2,''); m.add(post==lv.T0[i])
        for step in range(K):
            heads=[streams[a][0] for a in keys]
            top=m.new_int_var(0,cap,'')
            m.add_max_equality(top,heads)
            empty=m.new_bool_var('')
            m.add(top==0).only_enforce_if(empty)
            m.add(top>=1).only_enforce_if(~empty)
            pick={a:m.new_bool_var('') for a in keys}
            m.add_exactly_one([empty]+list(pick.values()))
            for a in keys:
                h=streams[a][0]
                m.add(h==top).only_enforce_if(pick[a])
                m.add(h<top).only_enforce_if([~empty,~pick[a]])
            dec=m.new_bool_var('')
            m.add(dec==sum(pick[a] for a in own if a in pick))
            pre=m.new_int_var(0,2,'')
            m.add(pre==post).only_enforce_if(empty)
            m.add(post==lv.init[i]).only_enforce_if(empty)
            m.add(pre==post+1).only_enforce_if([~empty,dec])
            m.add_allowed_assignments([pre,post],[(0,1),(1,2),(2,2)]).only_enforce_if([~empty,~dec])
            new_streams={}
            for a in keys:
                st=streams[a]
                ns=[]
                for j in range(K):
                    v=m.new_int_var(0,cap,'')
                    if j+1<K:
                        m.add(v==st[j+1]).only_enforce_if(pick[a])
                    else:
                        m.add(v==zero).only_enforce_if(pick[a])
                    m.add(v==st[j]).only_enforce_if(~pick[a])
                    ns.append(v)
                new_streams[a]=ns
            post=pre; streams=new_streams
    m.minimize(even+odd)
    so=cp_model.CpSolver(); so.parameters.num_search_workers=workers; so.parameters.max_time_in_seconds=secs
    t0=time.time(); rc=so.solve(m); dt=time.time()-t0
    return so.status_name(rc), float(so.best_objective_bound), (float(so.objective_value) if rc in (cp_model.OPTIMAL,cp_model.FEASIBLE) else None), dt

if __name__=='__main__':
    tests=[(75,24),(75,23),(80,26),(80,25)]
    for n,cap in tests:
        t0=time.time(); r=solve_bound3(n,cap,K=4,workers=8,secs=60)
        print('Lv',n,'cap',cap,'K4',r,'wall',round(time.time()-t0,1),flush=True)
