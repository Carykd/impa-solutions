"""Bounded reachability for synchronized Link pairs and constant targets."""
from collections import Counter
from pathlib import Path
import sys
import json
sys.path.insert(0, str(Path(__file__).resolve().parent))
from ortools.sat.python import cp_model
from solver import Level


def graph(lv):
    if lv.T0 != lv.T1:
        raise ValueError('parity-dependent goal')
    rep = []
    for i, k in enumerate(lv.link):
        if k is not None and (k == i or lv.link[k] != i or lv.init[k] != lv.init[i]
                              or lv.T0[k] != lv.T0[i]):
            raise ValueError('asymmetric link')
        rep.append(i if k is None else min(i, k))
    nodes = sorted(set(rep))
    out = [{}, {}]
    for p in (0, 1):
        for j in nodes:
            # Each incoming edge to either endpoint increments the shared state once.
            edges = [rep[i] for x in (j, lv.link[j]) if x is not None for i in lv.eff[p][x]]
            if j in edges or len(edges) != len(set(edges)):
                raise ValueError('self or multiple boost: use general model')
            out[p][j] = set(edges)
    return nodes, rep, out


def build(lv, horizon, exact=False, counts=None, goal=True, cap_cut=False,
          return_stop=False):
    nodes, rep, out = graph(lv)
    m = cp_model.CpModel()
    s = [{i: m.new_int_var(0, 2, '') for i in nodes} for _ in range(horizon+1)]
    c = [{j: m.new_bool_var('') for j in nodes} for _ in range(horizon)]
    # A stopped suffix is bookkeeping only; never shift parity before a real click.
    stop = [m.new_bool_var('') for _ in c]
    for t, row in enumerate(c):
        m.add_exactly_one([*row.values(), stop[t]])
        if t:
            m.add(stop[t-1] <= stop[t])
    m.add(stop[-1 if exact else 0] == 0)
    for i in nodes:
        m.add(s[0][i] == lv.init[i])
        if goal:
            m.add(s[-1][i] == lv.T0[i])
        incoming = [[j for j in nodes if i in out[p][j]] for p in (0, 1)]
        net = []
        for t, row in enumerate(c):
            b = sum(row[j] for j in incoming[t % 2])
            w = m.new_bool_var('')
            m.add(w <= b)
            m.add(s[t][i] >= 2*w + row[i])
            m.add(s[t+1][i] == s[t][i] + b - row[i] - w)
            net.append(b - row[i])
        m.add(sum(net) >= s[-1][i] - s[0][i])
        if cap_cut and goal and lv.T0[i] < 2:
            full = m.new_bool_var('')
            m.add(sum(net) == lv.T0[i] - lv.init[i]).only_enforce_if(~full)
            m.add(sum(row[i] for row in c) >= 2-lv.T0[i]).only_enforce_if(full)
        if counts is not None:
            m.add(sum(row[i] for row in c) == sum(counts[j] for j,r in enumerate(rep) if r == i))
    if return_stop:
        return m, s, c, stop
    return m, s, c


def check(lv, seq):
    st, p = lv.init, 0
    for t, j in enumerate(seq):
        st, p, checked, win = lv.apply(st, p, j)
        if not checked:
            raise ValueError('non-effective click')
        if win and lv.verify(seq[:t+1])[0]:
            return seq[:t+1]
    raise ValueError('no win')


def run(n, horizon, seconds, workers, exact=False, counts=None, cap_cut=False):
    lv = Level(n)
    m, _, c = build(lv, horizon, exact, counts, cap_cut=cap_cut)
    so = cp_model.CpSolver()
    so.parameters.max_time_in_seconds = seconds
    so.parameters.num_search_workers = workers
    so.parameters.random_seed = 0
    rc = so.solve(m)
    result = dict(level=n, mode='exact' if exact else 'at_most', T=horizon,
                  counts=counts is not None, cap_cut=cap_cut, status=so.status_name(rc), seconds=round(so.wall_time,3),
                  workers=workers, variables=len(m.proto.variables), constraints=len(m.proto.constraints))
    if rc in (cp_model.FEASIBLE, cp_model.OPTIMAL):
        result['win'] = check(lv, [j for row in c for j,x in row.items() if so.value(x)])
    print(json.dumps(result), flush=True)
    return result


if __name__ == '__main__':
    n, t, secs, workers = map(int, sys.argv[1:5])
    if not (1 <= workers <= 14 and t > 0 and secs > 0):
        raise ValueError('invalid limits')
    counts = None
    if '--counts' in sys.argv:
        seq = json.loads(Path(sys.argv[sys.argv.index('--counts')+1]).read_text())['seq']
        if len(seq) != t:
            raise ValueError('length mismatch')
        counts = Counter(seq)
    run(n, t, secs, workers, '--exact' in sys.argv or counts is not None, counts, '--cap-cut' in sys.argv)
