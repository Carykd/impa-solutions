"""Minimum necessary clicks, dropping order but retaining cap and parity counts."""
from cpsat_compact import Level, graph, cp_model


def bound(n, cap, order=True):
    lv = Level(n)
    nodes, _, out = graph(lv)
    m = cp_model.CpModel()
    x = [{i: m.new_int_var(0, cap, '') for i in nodes} for _ in range(2)]
    even, odd = [sum(row.values()) for row in x]
    m.add_linear_constraint(even-odd, 0, 1)
    m.add(even+odd <= cap)
    if order:
        # First and last occurrence per action/parity. Ties between different
        # actions are relaxed, but a boost after the last click cannot be undone.
        events = [(p,j) for p in range(2) for j in nodes]
        first, last, active = {}, {}, {}
        for p,j in events:
            a = p,j
            count = x[p][j]
            active[a] = m.new_bool_var('')
            m.add(count >= active[a])
            m.add(count <= cap*active[a])
            first[a] = m.new_int_var(1,cap+1,'')
            last[a] = m.new_int_var(0,cap,'')
            m.add(first[a] == cap+1).only_enforce_if(~active[a])
            m.add(last[a] == 0).only_enforce_if(~active[a])
            m.add(last[a] >= first[a]+2*(count-1)).only_enforce_if(active[a])
            m.add(last[a] <= even+odd)
            repeated = m.new_bool_var('')
            m.add(count >= 2).only_enforce_if(repeated)
            m.add(count <= 1).only_enforce_if(~repeated)
            m.add(last[a] == first[a]).only_enforce_if([active[a], ~repeated])
            for v in (first[a], last[a]):
                m.add(v == 2*m.new_int_var(0,cap//2,'') + 1+p).only_enforce_if(active[a])
        for i in nodes:
            incoming = [a for a in events if i in out[a[0]][a[1]]]
            if not lv.init[i]:
                earliest = m.new_int_var(1,cap+1,'')
                if incoming:
                    m.add_min_equality(earliest,[first[a] for a in incoming])
                else:
                    m.add(earliest == cap+1)
                for p in range(2):
                    m.add(first[p,i] > earliest).only_enforce_if(active[p,i])
            if lv.T0[i] < 2:
                end = m.new_int_var(0,cap,'')
                m.add_max_equality(end,[last[0,i],last[1,i]])
                later = []
                for a in incoming:
                    b = m.new_bool_var('')
                    m.add(last[a] < end).only_enforce_if([active[a],~b])
                    p,j = a
                    many = m.new_bool_var('')
                    m.add(x[p][j] <= 1).only_enforce_if(~many)
                    m.add(first[a]+2*(x[p][j]-2) < end).only_enforce_if(many)
                    later.append(b)
                m.add(sum(later) <= lv.T0[i])
    for i in nodes:
        clicks = x[0][i]+x[1][i]
        boosts = sum(x[p][j] for p in range(2) for j in nodes if i in out[p][j])
        # If any boost was wasted, starting from that full state requires
        # at least 2-target decrements. No waste means exact conservation.
        waste = lv.init[i]+boosts-clicks-lv.T0[i]
        m.add(waste >= 0)
        m.add(waste <= boosts)
        used = m.new_bool_var('')
        m.add(waste == 0).only_enforce_if(~used)
        m.add(clicks >= 2-lv.T0[i]).only_enforce_if(used)
    m.minimize(even+odd)
    so = cp_model.CpSolver()
    so.parameters.num_search_workers = 4
    so.parameters.max_time_in_seconds = 15
    rc = so.solve(m)
    print(n, 'cap', cap, 'order', order, so.status_name(rc), 'objective bound', so.best_objective_bound, 'time', so.wall_time)


if __name__ == '__main__':
    for n in (71,72,73):
        bound(n, 50)
