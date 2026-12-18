import json, collections, sys, heapq, time

from pathlib import Path as _Path
L=json.load(open(_Path(__file__).resolve().parent.parent / 'data' / 'levels.json', encoding='utf8'))

class Level:
    def __init__(self, n):
        lv=L[str(n)]
        self.n=n
        self.blocks=lv['blocks']
        self.N=len(self.blocks)
        mb2i={b['mb']:i for i,b in enumerate(self.blocks)}
        self.mb2i=mb2i
        self.types=[b['script'] for b in self.blocks]
        self.init=tuple(b['statu'] for b in self.blocks)
        self.T0=[b['target'] for b in self.blocks]
        self.T1=[b.get('tostatu',b['target']) for b in self.blocks]
        self.link=[None]*self.N
        self.moves=[]
        self.color=[]
        for i,b in enumerate(self.blocks):
            if b['script']==132:
                self.link[i]=mb2i[b['link']]
            elif b['script']==164:
                self.moves.append(i)
            elif b['script']==95:
                self.color.append(i)
        # base blocklist (indices, dedup preserving order)
        self.base=[[] for _ in range(self.N)]
        for i,b in enumerate(self.blocks):
            seen=set()
            for f,p in b['blocklist']:
                j=mb2i.get(p)
                if j is None: continue
                if j in seen: continue
                seen.add(j); self.base[i].append(j)
        # move sets S0/S1 (indices excluding self?)
        self.S0={}; self.S1={}
        for i in self.moves:
            b=self.blocks[i]
            self.S0[i]=[mb2i[p] for f,p in b['blocklist'] if p in mb2i]
            self.S1[i]=[mb2i[p] for f,p in b['targetlist'] if p in mb2i]
        # effective boost list per parity (bugfix 2026-12-18):
        # MoveBlock.MoveChange() swaps BlockList<->TagetBlockList on every valid click, so at
        # parity p a MoveBlock's OWN active list is S_p[m]. Previously a clicked MoveBlock at
        # odd parity used base/S0 instead of targetlist/S1, which wrongly made Lv72/Lv73 unsolvable.
        self.eff=[None,None]
        for p in (0,1):
            eff=[]
            for j in range(self.N):
                if j in self.moves:
                    eff.append(list(self.S0[j] if p==0 else self.S1[j]))
                    continue
                lst=list(self.base[j])
                for m in self.moves:
                    S = self.S0[m] if p==0 else self.S1[m]
                    has = m in lst
                    want = (j in S)
                    if want and not has: lst.append(m)
                    if not want and has:
                        lst=[x for x in lst if x!=m]
                eff.append(lst)
            self.eff[p]=eff
        self.goals=[self.T0,self.T1]
    def target(self,p): return self.goals[p]
    def is_goal(self,st,p):
        t=self.goals[p]
        return all(st[i]==t[i] for i in range(self.N))
    def apply(self,st,p,i):
        """returns (newstate,newparity,checked,win)"""
        s=list(st)
        typ=self.types[i]
        if typ==132:
            flag=False
            # order: partner then self
            for k in (self.link[i], i):
                if s[k]==0:
                    flag=False
                    continue
                s[k]-=1
                for j in self.eff[p][k]:
                    self.boost(s,j)
                flag=True
            checked=flag
        else:
            if s[i]==0:
                return st,p,False,False
            s[i]-=1
            for j in self.eff[p][i]:
                self.boost(s,j)
            checked=True
        if not checked:
            return tuple(s),p,False,False
        p^=1
        win=self.is_goal(s,p)
        return tuple(s),p,True,win
    def boost(self,s,j):
        if self.types[j]==132:
            a=self.link[j]
            s[j]=min(2,s[j]+1)
            if a is not None:
                s[a]=min(2,s[a]+1)
        else:
            s[j]=min(2,s[j]+1)
    def verify(self,seq):
        st=self.init; p=0
        for i in seq:
            st,p,checked,win=self.apply(st,p,i)
        return self.is_goal(st,p),st,p

def bfs(lv, max_states=5_000_000, max_time=None):
    start=(lv.init,0)
    q=collections.deque([start])
    prev={start:(None,None)}
    t0=time.time()
    while q:
        if max_time and time.time()-t0>max_time:
            return None,len(prev),time.time()-t0
        st,p=q.popleft()
        if lv.is_goal(st,p):
            # reconstruct
            seq=[]
            cur=(st,p)
            while prev[cur][0] is not None:
                cur2,i=prev[cur]; seq.append(i); cur=cur2
            return seq[::-1], len(prev), time.time()-t0
        for i in range(lv.N):
            ns,np,checked,win=lv.apply(st,p,i)
            if not checked:
                continue
            key=(ns,np)
            if key in prev: continue
            prev[key]=((st,p),i)
            q.append(key)
            if len(prev)>max_states:
                return None,len(prev),time.time()-t0
    return None,len(prev),time.time()-t0

if __name__=='__main__':
    for n in range(1,24):
        lv=Level(n)
        seq,nst,dt=bfs(lv)
        print('Lv',n,'N',lv.N,'moves',lv.moves,'color',lv.color,'links',sum(1 for x in lv.link if x is not None)//2,
              'solved',seq is not None,'len',len(seq) if seq else None,'states',nst,'time %.2f'%dt, 'seq', seq)
