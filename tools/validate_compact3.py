import sys,json,collections
from pathlib import Path
root=str(Path(__file__).resolve().parent.parent)
sys.path.insert(0,str(Path(__file__).resolve().parent))
from cpsat_compact import Level, graph

def validate_seq_compact3(n, seq, K=4):
    lv=Level(n); nodes,rep,out=graph(lv); cap=len(seq)
    events=[(p,j) for p in range(2) for j in nodes]
    # actual positions for each event (component action ids assumed nodes)
    pos=collections.defaultdict(list)
    # Need map original action seq to merged rep; for levels with Link, seq original IDs map via rep
    for t,act in enumerate(seq):
        a=(t%2, rep[act] if act<len(rep) else act)
        pos[a].append(t+1)
    x={}; first={}; last={}; tails={}; active={}
    for a in events:
        p,j=a; ps=pos.get(a,[])
        x[a]=len(ps); active[a]=len(ps)>0
        first[a]=min(ps) if ps else cap+1
        last[a]=max(ps) if ps else 0
        # quick checks
        if active[a]:
            if first[a]%2 != (1+p)%2 or last[a]%2 != (1+p)%2: return False,('parity',a,ps)
            if last[a] < first[a]+2*(x[a]-1): return False,('span',a,ps)
            if last[a] > cap: return False,('cap',a,last[a])
            if x[a]==1 and last[a]!=first[a]: return False,('one',a)
        # retained last K positions descending; 0 for inactive slots
        psdesc=list(reversed(ps[-K:]))
        # elements: r=0..K-1, value psdesc[r] if len>r else 0
        tl=[]
        for r in range(K):
            on = x[a]>=r+1
            val = psdesc[r] if on else 0
            tl.append(val)
            if on and r>=1:
                if val %2 != (1+p)%2: return False,('tailpar',a,r,val)
                if val < first[a]: return False,('tailfirst',a,r,val,first[a])
                if val > tl[r-1]-2: return False,('tailspacing',a,r,val,tl[r-1])
                if x[a]>=r+2 and val < first[a]+2: return False,('tailmore',a,r,val)
                if x[a]==r+1 and val != first[a]: return False,('taileqfirst',a,r,val,first[a])
        tails[a]=tl
    # even/odd parity count and total
    even=sum(x[(0,j)] for j in nodes); odd=sum(x[(1,j)] for j in nodes)
    if even-odd not in (0,1): return False,('evenodd',even,odd)
    if even+odd>cap: return False,('cap',even+odd,cap)
    # distinct retained positions (exclude 0 inactive)
    seen={}
    for a in events:
        for r,val in enumerate(tails[a]):
            if val>0:
                if val in seen: return False,('dup',a,r,val,seen[val])
                seen[val]=(a,r)
    # per-node checks
    for i in nodes:
        incoming=[a for a in events if i in out[a[0]][a[1]]]
        own=[(0,i),(1,i)]
        # init0 first click after earliest incoming first
        if lv.init[i]==0:
            earliest=min([first[a] for a in incoming], default=cap+1)
            for a in own:
                if active[a] and not (first[a]>earliest): return False,('init0order',i,a,first[a],earliest)
        # target<2 old later constraints
        if lv.T0[i]<2:
            end=max(last[0,i],last[(1,i)])
            late=0
            for a in incoming:
                p,j=a
                if active[a] and last[a]>=end: late+=1
                if x[a]>=2 and not (first[a]+2*(x[a]-2) < end):
                    return False,('latermany',i,a,x[a],first[a],end)
            if late>lv.T0[i]: return False,('later',i,late,lv.T0[i],end)
        # waste
        clicks=x[(0,i)]+x[(1,i)]
        boosts=sum(x[a] for a in incoming)
        waste=lv.init[i]+boosts-clicks-lv.T0[i]
        if waste<0 or waste>boosts: return False,('waste',i,waste,boosts)
        if waste>0 and clicks<2-lv.T0[i]: return False,('wasteclick',i,waste,clicks)
        # suffix simulation existence for target<2
        if lv.T0[i]<2:
            keys=[]
            for a in own+incoming:
                if a not in keys: keys.append(a)
            init_heads={a:list(tails[a]) for a in keys}
            # DFS over possible pre when post==2 boost
            def dfs(step, heads, post):
                if step==K: return True
                mx=max((heads[a][0] for a in keys), default=0)
                if mx==0:
                    if post!=lv.init[i]: return False
                    # empty: pre=post; streams unchanged
                    return dfs(step+1, heads, post)
                picks=[a for a in keys if heads[a][0]==mx]
                if len(picks)!=1: return False # ties shouldn't happen
                a=picks[0]
                # uniq top; enforce nonpicked heads < top already by max and distinct actual positions
                if a in own:
                    if post>1: return False
                    pres=[post+1]
                else:
                    if post==0: return False
                    if post==1: pres=[0]
                    else: pres=[1,2]
                # shift picked stream
                nh={k:list(v) for k,v in heads.items()}
                nh[a]=nh[a][1:]+[0]
                for pre in pres:
                    if dfs(step+1, nh, pre): return True
                return False
            if not dfs(0, init_heads, lv.T0[i]):
                return False,('suffix',i)
    return True,None

if __name__=='__main__':
    prog=json.load(open(str(Path(root)/'data'/'optimal_progress.json'),encoding='utf8'))
    bad=[]; tested=0
    for n in range(1,81):
        if str(n) not in prog: continue
        lv=Level(n)
        if lv.T0!=lv.T1: continue
        ok,info=validate_seq_compact3(n,prog[str(n)]['seq'],K=4)
        tested+=1
        if not ok:
            bad.append((n,info)); print('Lv',n,'BAD',info)
    print('tested',tested,'bad',bad)
