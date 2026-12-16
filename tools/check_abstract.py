import sys,json,collections
from pathlib import Path
root=str(Path(__file__).resolve().parent.parent)
sys.path.insert(0,str(Path(__file__).resolve().parent))
from cpsat_compact import Level, graph

def check_abstract(n, seq):
    lv=Level(n); nodes,rep,out=graph(lv); L=len(seq)
    # parity of each position: p=(t)%2 for t=0-based; clicks of component rep[j]
    ev_pos=collections.defaultdict(list)
    for t,j in enumerate(seq):
        c=rep[j]; p=t%2; ev_pos[(p,c)].append(t+1)
    all_events=[(p,c) for p in (0,1) for c in nodes]
    x={}; first={}; last={}; active={}
    used_ranks=set()
    for a in all_events:
        pos=ev_pos.get(a,[]); x[a]=len(pos); active[a]=len(pos)>0
        first[a]=min(pos) if pos else L+1
        last[a]=max(pos) if pos else 0
        if active[a]:
            cur=first[a]
            # check exact occurrence spacing? no need
            pass
    # parity counts total even <= odd+1? positions parity
    even=sum(1 for t in range(L) if t%2==0); odd=L-even
    # per component checks
    for i in nodes:
        incoming=[a for a in all_events if i in out[a[0]][a[1]]]
        own=[(0,i),(1,i)]
        if lv.init[i]==0:
            if incoming:
                earliest=min(first[a] for a in incoming)
            else:
                earliest=L+1
            for a in own:
                if active[a] and not (first[a]>earliest):
                    return False,('init0 first',i,a,first[a],earliest)
        if lv.T0[i]<2:
            end=max(last[0,i],last[1,i])
            late=0
            for a in incoming:
                p,j=a
                if active[a] and last[a]>=end:
                    late+=1
                if x[a]>=2:
                    if not (first[a]+2*(x[a]-2) < end):
                        return False,('later many',i,a,x[a],first[a],end)
            if late>lv.T0[i]:
                return False,('later count',i,late,lv.T0[i],end)
        clicks=x[(0,i)]+x[(1,i)]
        boosts=sum(x[a] for a in incoming)
        waste=lv.init[i]+boosts-clicks-lv.T0[i]
        if waste<0 or waste>boosts:
            return False,('waste',i,waste,boosts)
        if waste>0 and clicks<2-lv.T0[i]:
            return False,('waste click',i,waste,clicks)
    return True,None

if __name__=='__main__':
    prog=json.load(open(str(Path(root)/'data'/'optimal_progress.json'),encoding='utf8'))
    bad=[]
    for n in range(1,81):
        if str(n) not in prog: continue
        lv=Level(n)
        if lv.T0!=lv.T1: continue
        ok,info=check_abstract(n,prog[str(n)]['seq'])
        if not ok:
            bad.append((n,info)); print('Lv',n,'BAD',info)
    print('bad',bad)
