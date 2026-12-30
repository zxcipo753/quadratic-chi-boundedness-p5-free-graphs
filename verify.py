#!/usr/bin/env python3
"""Finite checks for multicoloring from a maximum-weight clique (Python 3.8+).

Graphs are tuples of open-neighborhood bit masks. Subsets of vertices are
also bit masks. A color is an ordered pair of integer labels. Each top-level
test constructs a certificate and checks it directly against the input.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O or PYTHONOPTIMIZE: assertions are required.")

counts = Counter()
random = Random(580621)
pop = int.bit_count if hasattr(int, "bit_count") else lambda x: bin(x).count("1")


def bits(s):
    while s:
        bit = s & -s
        yield bit.bit_length() - 1
        s -= bit


def mask(vertices):
    return sum(1 << v for v in vertices)


def union(masks):
    out = 0
    for x in masks:
        out |= x
    return out


def graph(n, edges):
    g = [0] * n
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v
        g[u] |= 1 << v
        g[v] |= 1 << u
    return tuple(g)


def induced(g, vs):
    return tuple(mask(j for j, w in enumerate(vs) if (g[v] >> w) & 1) for v in vs)


def components(g, s, complement=False):
    while s:
        seen = todo = s & -s
        while todo:
            a = todo & -todo
            todo ^= a
            row = g[a.bit_length()-1]
            new = s & ~seen & (~row if complement else row)
            seen |= new
            todo |= new
        yield seen
        s ^= seen


def module(g, ground, d):
    return d & ~ground == 0 and all(g[v] & d in (0, d) for v in bits(ground ^ d))


def cliques(g, s):
    yield 0
    while s:
        a = s & -s
        s ^= a
        for c in cliques(g, s & g[a.bit_length()-1]):
            yield c | a


def maxima(g, b):
    w = -1
    out = []
    for c in cliques(g, (1 << len(g))-1):
        t = sum(b[v] for v in bits(c))
        if t > w:
            w = t
            out = []
        if t == w:
            out.append(c)
    return w, out


def is_p5(g, s):
    return (sorted(pop(g[v] & s) for v in bits(s)) == [1, 1, 2, 2, 2]
            and next(components(g, s)) == s)


def p5_free(g):
    return not any(is_p5(g, mask(t)) for t in combinations(range(len(g)), 5))


def canonical(g):
    # Refine by degree and neighbor degrees. Within each tie take all orders,
    # except when the whole cell consists of interchangeable twins.
    groups = defaultdict(list)
    for v, row in enumerate(g):
        groups[pop(row), tuple(sorted(pop(g[w]) for w in bits(row)))].append(v)
    choices = []
    for key in sorted(groups):
        cell = groups[key]
        twins = all((g[u] ^ g[v]) & ~((1 << u) | (1 << v)) == 0
                    for u, v in combinations(cell, 2))
        choices.append((tuple(cell),) if twins else permutations(cell))
    return min(induced(g, sum(order, ())) for order in product(*choices))


def census(limit):
    layer = {()}
    for n in range(1, limit+1):
        top = 1 << (n-1)
        five = [top | mask(c) for c in combinations(range(n-1), 4)]
        fresh = set()
        for g in layer:
            for row in range(top):
                h = tuple(r | (top if (row >> v) & 1 else 0)
                          for v, r in enumerate(g)) + (row,)
                if not any(is_p5(h, s) for s in five):
                    fresh.add(canonical(h))
        assert len(fresh) == (0, 1, 2, 4, 11, 33, 136, 685, 4550)[n]
        yield n, sorted(fresh)
        layer = fresh


def split(g, s):
    assert s
    if pop(s) == 1:
        return "leaf", ()
    for kind, co in (("union", False), ("join", True)):
        parts = tuple(components(g, s, co))
        if len(parts) > 1:
            return kind, parts
    # Two vertices belong to the same maximal proper module iff their closure
    # under adjoining distinguishers stays proper at this prime step.
    left = s
    parts = []
    while left:
        a = left & -left
        part = a
        for v in bits(left ^ a):
            d = a | (1 << v)
            while d != s:
                nxt = d | mask(w for w in bits(s ^ d) if g[w] & d not in (0, d))
                if nxt == d:
                    break
                d = nxt
            if d != s:
                part |= d
        assert module(g, s, part) and part != s
        parts.append(part)
        left ^= part
    if pop(s) <= 8:
        t = (s-1) & s
        while t:
            if module(g, s, t):
                assert any(t & ~p == 0 for p in parts)
            t = (t-1) & s
    return "prime", tuple(parts)


def matched(links, need):
    # An independent all-cuts check on small join problems, then augmentation.
    if len(links) <= 9:
        for subset in range(1 << len(links)):
            assert sum(need[k] for k in bits(subset)) <= len(
                set().union(*(links[k] for k in bits(subset))))
    used = {}

    def extend(k, seen):
        for j in links[k]:
            if j in seen:
                continue
            seen.add(j)
            if j not in used or extend(used[j], seen):
                used[j] = k
                return True
        return False

    for k, nr in enumerate(need):
        for _ in range(nr):
            assert extend(k, set())
    out = [set() for _ in links]
    for j, k in used.items():
        out[k].add(j)
    assert [len(z) for z in out] == need
    return out


def volume(k, mode):
    if mode == "square":
        return k*k
    assert mode in ("upper", "lower")
    return k*(k + (1 if mode == "upper" else -1))//2


def permitted(i, j, mode, ranks):
    if mode == "square":
        return True
    return ranks[i] <= ranks[j] if mode == "upper" else ranks[i] > ranks[j]


def construction(g, b, q=None, depth=0, trace=None, mode="square", ranks=None):
    """Return sets of actual pairs, recursively coloring induced quotients."""
    n = len(g)
    assert len(b) == n and all(isinstance(x, int) and x >= 0 for x in b)
    W, qs = maxima(g, b)
    if q is None:
        q = random.choice(qs)
    assert q in qs
    counts["certificates"] += 1
    counts["max recursion depth"] = max(counts["max recursion depth"], depth)
    if not depth:
        counts["top level"] += 1
    owner = [v for v in bits(q) for _ in range(b[v])]
    assert len(owner) == W
    if ranks is None:
        ranks = range(W)
    assert sorted(ranks) == list(range(W))

    def size(k):
        return volume(k, mode)

    def allowed(i, j):
        return permitted(i, j, mode, ranks)

    def prefix(A, n):
        return sorted(A, key=ranks.__getitem__, reverse=mode == "lower")[:n]

    def check(p):
        # No tree information is used in checking the returned certificate.
        assert len(p) == n
        for v, colors in enumerate(p):
            assert len(colors) == size(b[v])
            for i, j in colors:
                assert 0 <= i < W and 0 <= j < W
                assert allowed(i, j)
                assert not (g[v] >> owner[i]) & 1 and not (g[v] >> owner[j]) & 1
            for u in bits(g[v]):
                assert colors.isdisjoint(p[u])
        assert len(set().union(*p)) <= size(W)
        return p

    if 0 in b:
        counts["zero deletions"] += 1
        vs = tuple(v for v in range(n) if b[v])
        res = construction(induced(g, vs), tuple(b[v] for v in vs),
                           mask(k for k, v in enumerate(vs) if (q >> v) & 1), depth+1, mode=mode, ranks=ranks)
        p = [set() for _ in g]
        for v, colors in zip(vs, res):
            p[v] = colors
        return check(p)
    if not n:
        return check([])

    full = (1 << n)-1
    rows = tuple(full ^ g[v] for v in owner)
    labels = range(W)
    L = set(labels)
    R = [mask(i for i in labels if (rows[i] >> v) & 1) for v in range(n)]
    for h, other in product(set(rows), repeat=2):
        assert all(module(g, h, d) for d in components(g, h & other))

    @lru_cache(None)
    def cs(s):
        return tuple((c, sum(b[v] for v in bits(c)), union(R[v] for v in bits(c)))
                     for c in cliques(g, s))

    assert all(w <= pop(t) for c, w, t in cs(full))

    @lru_cache(None)
    def S(s):
        return frozenset(i for i in labels if rows[i] & s == s)

    @lru_cache(None)
    def deficit(s, outside):
        return max(w - pop(t & outside) for c, w, t in cs(s))

    def r(s):
        return deficit(s, ~mask(S(s)))

    @lru_cache(None)
    def tree(s):
        return split(g, s)

    # Independently reconstruct all incoming row groups.
    pred = defaultdict(dict)

    def visit(s, i, prev):
        kind, parts = tree(s)
        assert module(g, rows[i], s)
        if kind in ("prime", "leaf"):
            pred[s][i] = prev
            prev = s
        for part in parts:
            visit(part, i, prev)

    for i, row in enumerate(rows):
        visit(row, i, None)
    for d, incoming in pred.items():
        assert set(incoming) == S(d) and 0 <= r(d) <= len(S(d))
        for x in set(incoming.values()) - {None}:
            assert {i for i in incoming if incoming[i] == x} == S(x)

    # Test the branching argument on actual row labels, even when the
    # allocator happens to discard a label above the join in question.
    for row in set(rows):
        stack = [row]
        while stack:
            z = stack.pop()
            kind, parts = tree(z)
            stack.extend(parts)
            if kind != "join":
                continue
            for other in set(rows):
                support = z & other
                met = [d for d in parts if d & support]
                if len(met) >= 2:
                    assert list(components(g, support)) == [support]
                    assert module(g, z, support)
                    assert union(met) == support
                    if len(met) < len(parts):
                        counts["joins with a missed child"] += 1

    deliveries = defaultdict(set)
    sent = defaultdict(set)

    def distribute(h, x, child_palette, y, initial=None):
        # The negative token IDs are placeholders. All others are second labels.
        A = S(x) if x is not None else frozenset()
        group = A if x is not None else {initial}
        support = {j: rows[j] & h for j in L-A if rows[j] & h}
        fake = list(range(-y, 0))
        support.update({j: h for j in fake})
        old = sorted(child_palette)
        random.shuffle(old)
        assert len(old) == size(y) and all(i in A and j in A and allowed(i, j)
                                           for i, j in old)
        fake_rank = dict(zip(fake, random.sample(range(y), y)))
        keys = [(i, j) for i, j in product(fake, repeat=2)
                if permitted(i, j, mode, fake_rank)]
        assert len(keys) == len(old)
        pairs = dict(zip(keys, old))
        local_output = {}

        def debt(s, pool):
            return max(w - sum(bool(support[j] & c) for j in pool)
                       for c, w, t in cs(s))

        def descend(s, pool):
            assert debt(s, pool) == 0
            for j in pool:
                assert all(module(g, s, d) for d in components(g, support[j] & s))
            kind, parts = tree(s)
            if kind == "union":
                for z in parts:
                    descend(z, [j for j in pool if support[j] & z])
            elif kind == "join":
                counts["join matches"] += 1
                shared = [j for j in pool if sum(bool(support[j] & z) for z in parts) >= 2]
                loc, links, need = [], [], []
                for z in parts:
                    loc.append([j for j in pool if j not in shared and support[j] & z])
                    links.append([j for j in shared if support[j] & z])
                    assert all(support[j] & z == z for j in links[-1])
                    need.append(debt(z, loc[-1]))
                assign = matched(links, need)
                for z, a, granted in zip(parts, loc, assign):
                    descend(z, a + sorted(granted))
            else:
                rr, ss = r(s), len(S(s))
                partial = [j for j in pool if support[j] & s != s]
                assert debt(s, partial) == rr
                covering = [j for j in pool if support[j] & s == s]
                assert len(covering) >= rr
                taken = random.sample(covering, rr)
                ph = [j for j in taken if j < 0]
                real = {j for j in taken if j >= 0}
                a, z = len(group), len(ph)
                assert z <= y <= a and real <= S(s)-A
                new = {(i, j) for i, j in product(group, real) if allowed(i, j)}
                reuse = {pairs[t] for t in product(ph, repeat=2) if t in pairs}
                add = new | reuse
                assert len(reuse) == size(z) and len(add) == size(z)+len(new)
                if mode == "square":
                    assert len(add) == z*z + a*(rr-z) and ss*len(add) >= a*rr*rr
                else:
                    I = prefix(S(s), rr)
                    target = sum(allowed(i, j) for i in group for j in I)
                    assert len(add) >= target
                    if x is not None:
                        E = set(prefix(group, z))
                        assert not E & real and len(E | real) == rr
                        assert sum(allowed(i, j) for i in group for j in E | real) == len(add)
                assert all(pred[s][i] == x for i in group)
                assert not (group & sent[s]) and not (deliveries[s] & add)
                if trace is not None:
                    trace[s, x, initial] = frozenset(add)
                sent[s].update(group)
                deliveries[s].update(add)
                local_output[s] = add
                if ph and real:
                    counts["mixed deliveries"] += 1
                if 0 < z < a:
                    counts["positive square loss"] += 1

        pool = sorted(support)
        random.shuffle(pool)
        descend(h, pool)
        for d, e in combinations(local_output, 2):
            if g[next(bits(d))] & e:
                assert local_output[d].isdisjoint(local_output[e])

    for i, row in enumerate(rows):
        distribute(row, None, (), 0, i)
    answer = [None] * n
    for x in sorted(pred, key=lambda s: (-pop(s), s)):
        assert sent[x] == S(x)
        assert all(i in S(x) and j in S(x) for i, j in deliveries[x])
        assert len(deliveries[x]) >= size(r(x))
        palette = random.sample(sorted(deliveries[x]), size(r(x)))
        if len(set(pred[x].values()) - {None}) >= 2:
            counts["distinct prime predecessors"] += 1
        kind, parts = tree(x)
        if kind == "leaf":
            answer[next(bits(x))] = set(palette)
            continue
        counts["prime stops"] += 1
        assert kind == "prime" and len(parts) <= pop(x) < n
        if r(x) == 0:
            counts["zero prime budgets"] += 1
        if len(S(x)) > 1:
            counts["pooled prime stops"] += 1
        J = induced(g, tuple(next(bits(d)) for d in parts))
        outside = ~mask(S(x))
        for j in L-S(x):
            for d, e in combinations(parts, 2):
                if rows[j] & d and rows[j] & e:
                    assert not (g[next(bits(d))] & e)
        y = tuple(deficit(d, outside) for d in parts)
        assert maxima(J, y)[0] == r(x)
        sub = construction(J, y, depth=depth+1, mode=mode)
        colors = sorted(set().union(*sub))
        assert len(colors) <= len(palette)
        rename = dict(zip(colors, palette))
        for d, val, used in zip(parts, y, sub):
            distribute(d, x, {rename[c] for c in used}, val)
    return check(answer)


def ordered(g, b, q, ranks=None, traces=None):
    """Run the two inductions independently and check the combined certificate."""
    W = sum(b[v] for v in bits(q))
    if ranks is None:
        ranks = random.sample(range(W), W)
    if traces is None:
        traces = {}, {}
    left, right = (construction(g, b, q, trace=trace, mode=mode, ranks=ranks)
                   for trace, mode in zip(traces, ("upper", "lower")))
    owner = [v for v in bits(q) for _ in range(b[v])]
    together = [x | y for x, y in zip(left, right)]
    for v, pairs in enumerate(together):
        assert len(pairs) == b[v]**2
        assert sum(ranks[i] <= ranks[j] for i, j in pairs) == b[v]*(b[v]+1)//2
        for i, j in pairs:
            assert g[v] & ((1 << owner[i]) | (1 << owner[j])) == 0
        for w in bits(g[v]):
            assert pairs.isdisjoint(together[w])
    counts["ordered combined"] += 1
    return together


def arithmetic():
    checked = 0
    for s in range(1, 65):
        for r in range(s+1):
            for a in range(1, s+1):
                for x in range(max(0, r-s+a), min(r, a)+1):
                    assert s*x*(a-x) <= a*r*(s-r)
                    assert s*(x*x+a*(r-x)) >= a*r*r
                    u, v, w = r-x, a-x, s-a-(r-x)
                    assert min(u, v, w) >= 0
                    assert s*(x*x+a*u)-a*r*r == x*x*w + v*v*u + a*u*w
                    checked += 1
    assert checked == 812240
    print("budget identity, exact instances", checked, flush=True)


def small():
    construction((), ())
    ordered((), (), 0)
    target = 0
    for n, layer in census(8):
        for g in layer:
            uniform = (1,)*n
            for q in maxima(g, uniform)[1]:
                construction(g, uniform, q)
                ordered(g, uniform, q)
                target += 1
            if n <= 5:
                for b in product((1, 2), repeat=n):
                    for q in maxima(g, b)[1]:
                        construction(g, b, q)
                        ordered(g, b, q)
            elif n <= 7:
                for b in (tuple(1+(v+pop(g[v])) % 3 for v in range(n)),
                          tuple(random.randrange(4) for v in range(n))):
                    construction(g, b)
                    ordered(g, b, random.choice(maxima(g, b)[1]))
        print("order", n, "types", len(layer), "cumulative unit (G,Q)", target, flush=True)
    assert target == 17221
    print("census", dict(counts), flush=True)


def cycle(n):
    return [(i, (i+1) % n) for i in range(n)]


def stress():
    # A vertex substituted by a C5, a join or a union. On deleting the
    # substituted module, the arms are pairwise completely joined.
    for arms in (2, 3):
        for shape in ("leaf", "C5", "join", "union"):
            start = arms*5
            edges = []
            for k in range(arms):
                a = k*5
                edges += [(a+i, a+i+1) for i in range(1, 4)]
                edges += list(product(range(a, a+5), range(a)))
            inner = [] if shape == "leaf" else cycle(5)
            if shape == "join":
                inner += [(i, 5) for i in range(5)]
            nv = {"leaf": 1, "C5": 5, "join": 6, "union": 6}[shape]
            edges += [(start+u, start+v) for u, v in inner]
            for k in range(arms):
                edges += list(product([5*k+1, 5*k+4], range(start, start+nv)))
            g = graph(start+nv, edges)
            assert p5_free(g)
            q = mask(5*k for k in range(arms))
            # Each of the arms, with the substituted vertex, is a prime
            # quotient C5. The arms use disjoint sets of predecessor rows.
            for a in (3, 5):
                maxinner = arms*(a-1)
                if shape == "leaf":
                    inside = (maxinner,)
                elif shape == "join":
                    inside = ((maxinner-1)//2,)*5+(maxinner-2*((maxinner-1)//2),)
                else:
                    inside = (maxinner//2,)*nv
                b = (a, 1, 1, 1, 1)*arms + inside
                for _ in range(4):
                    construction(g, b, q)
                    ordered(g, b, q)

    # Interleaved prime steps, joins and unions, with two weight distributions.
    g = graph(5, cycle(5))
    for frame in ("C5", "join", "union", "C5", "C5"):
        n = len(g)
        edges = [(u, v) for u in range(n) for v in bits(g[u]) if u < v]
        if frame == "C5":
            edges += [(n+k, n+k+1) for k in range(3)]
            edges += list(product(range(n), (n, n+3)))
            g = graph(n+4, edges)
        else:
            if frame == "join":
                edges += [(v, n) for v in range(n)]
            g = graph(n+1, edges)
    assert p5_free(g)
    for _ in range(8):
        b = tuple(random.randint(1, 4) for v in g)
        construction(g, b)
        w, _ = maxima(g, b)
        # Put an isolated maximum-weight vertex above the entire graph.
        construction(g+(0,), b+(w,), 1 << len(g))
        ordered(g, b, random.choice(maxima(g, b)[1]))
        ordered(g+(0,), b+(w,), 1 << len(g))
    for key in ("mixed deliveries", "distinct prime predecessors", "positive square loss",
                "pooled prime stops", "zero deletions"):
        assert counts[key] > 0
    assert counts["max recursion depth"] >= 2
    print("after larger examples", dict(counts), flush=True)


def sharpness():
    from fractions import Fraction as F
    # Base case for t <= n, then doubling dominates k -> k+1.
    assert 256*12 <= 2**12 and 2*12 >= 12+1
    assert 6*F(1, 1000) + F(1, 16) < F(1, 2)
    assert F(512, 1000) + F(1, 8) < 1 and 256-1 >= 240
    for k in (12, 13, 24, 100, 1000):
        m = 1 << k
        n, t = m*m, 256*k*m
        p = F(1, 10*m)
        assert 2 <= t <= n and n**2 >= 16
        assert 6*n*p**3 + F(1, 16) < F(1, 2)
        assert 2*t*t*n*p**3 + F(1, 8) <= k*t
        assert t-1 >= 240*k*m
        assert F(t*(t-1), 20*m) >= 12*k*t >= 5*k*t
        assert F(2*t*t*n)*p**3 == F(512*k*t, 1000)
    print("triangle-free comparison: parameter bounds passed")


def join_examples():
    # The q label misses the final singleton child of Z in the p row.
    # Test both singleton and prime children on the two branches it meets.
    for size in (1, 5):
        left = range(3, 3+size)
        right = range(3+size, 3+2*size)
        w = 3+2*size
        edges = list(combinations(range(3), 2)) + [(1, w)]
        edges += list(product(left, right)) + [(i, w) for i in range(3, w)]
        if size == 5:
            for side in (left, right):
                edges.extend((side[i], side[j]) for i, j in cycle(5))
        g = graph(w+1, edges)
        b = ((1, 1, 1) if size == 1 else (2, 2, 1)) + (1,)*(2*size+1)
        assert p5_free(g)
        z = mask(range(3, w+1))
        assert z in components(g, mask(range(w+1)) ^ g[0])
        assert split(g, z) == ("join", (mask(left), mask(right), 1 << w))
        assert z & ~g[1] == mask(left) | mask(right)
        before = counts["joins with a missed child"]
        construction(g, b, mask(range(3)))
        ordered(g, b, mask(range(3)))
        assert counts["joins with a missed child"] > before
    print("three-child joins with one missed child: both examples passed")


def two_predecessors():
    # The two isolates are 0 and 5. Vertex 10 closes both paths.
    edges = list(product(range(5), range(5, 10)))
    for base in (0, 5):
        edges += [(base+i, base+i+1) for i in (1, 2, 3)]
        edges += [(10, base+i) for i in (1, 4)]
    g = graph(11, edges)
    b = (3, 1, 1, 1, 1)*2 + (4,)
    assert p5_free(g) and maxima(g, b)[0] == 6
    trace = {}
    p = construction(g, b, mask((0, 5)), trace=trace)
    v = 1 << 10
    received = set()
    for base, start in ((0, 0), (5, 3)):
        a = set(range(start, start+3))
        other = set(range(6))-a
        x = v | mask(range(base+1, base+5))
        delivered = trace[v, x, None]
        assert set(product(a, other)) <= delivered
        assert len(set(product(a, a)) & delivered) == 1
        assert len(delivered) == 10
        received.update(delivered)
    assert len(received) == 20 and len(p[10]) == 16 and p[10] <= received
    traces = {}, {}
    ordered(g, b, mask((0, 5)), list(range(6)), traces)
    for h, expected in zip(traces, ([10, 1], [0, 9])):
        assert [len(h[v, v | mask(range(j+1, j+5)), None]) for j in (0, 5)] == expected
    for a in combinations(range(6), 3):
        # Interleave the two triples in all possible ways.
        ordered(g, b, mask((0, 5)), list(a)+sorted(set(range(6))-set(a)))
    print("eleven vertices: square 10+10, upper 10+1, lower 0+9, all interleavings")


def prescribed_lists():
    """Test the seven-color obstruction and the lists from a maximizing edge."""
    family = [set(t) for t in combinations(range(7), 4)]
    hits = [set(bits(m)) for m in range(128)
            if all(set(bits(m)) & s for s in family)]
    assert len(family) == 35 and min(map(len, hits)) == 4
    assert not any(a.isdisjoint(b) for a in hits for b in hits)
    # A smaller complete bipartite graph has the same two clique-derived lists.
    g = graph(6, product(range(3), range(3, 6)))
    assert construction(g, (1,)*6, mask((0, 3))) == [{(0, 0)}]*3 + [{(1, 1)}]*3
    print("arbitrary lists and clique-derived lists distinguished")


def sharp_lists():
    """Section 7. Force an off-diagonal pair for every two clique labels."""
    for k in range(2, 6):
        pairs = list(combinations(range(k), 2))
        edges = pairs.copy()
        plain = list(range(k))
        for i, j in pairs:
            base = len(plain)
            edges.extend((base+x, base+y) for x, y in cycle(5))
            edges.extend(product(range(base, base+5), set(range(k))-{i, j}))
            plain.extend([i, j, i, j, k])
        g = graph(len(plain), edges)
        assert p5_free(g) and maxima(g, (1,)*len(g))[0] == k
        assert all(plain[x] != plain[y] for x, y in edges)
        colors = ordered(g, (1,)*len(g), mask(range(k)), list(range(k)))
        assert set().union(*colors) == set(pairs) | {(i, i) for i in range(k)}
        for h, (i, j) in enumerate(pairs):
            start = k + 5*h
            assert set().union(*colors[start:start+5]) == {(i, i), (j, j), (i, j)}
    print("sharp prescribed lists for clique orders two through five passed")


def rounding():
    """Section 7. Use integer arithmetic for the floors and exact layer costs."""
    from fractions import Fraction as F
    from math import isqrt

    def coverage(t):
        return isqrt(t)**2 + isqrt(4*t//7)**2 + isqrt(t//3)**2

    t = 1
    jumps = [t]
    while t < 30:
        assert coverage(t) >= t
        t = coverage(t) + 1
        jumps.append(t)
    assert jumps == [1, 2, 3, 4, 7, 10, 15, 18, 30]
    assert all(coverage(t) >= t for t in range(100001))

    # A cost at most two is available. For these test demands each useful
    # coefficient can be rounded down to a breakpoint i^2/t without loss.
    tests = (1, 2, 3, 6, 7)
    rates = {F(i*i, t) for t in tests for i in range(1, isqrt(2*t)+1)}
    choices = [(c, tuple(isqrt(t*c.numerator//c.denominator)**2 for t in tests))
               for c in rates]

    @lru_cache(None)
    def price(remaining):
        if not any(remaining):
            return F(0)
        options = []
        for c, supply in choices:
            nxt = tuple(max(0, x-y) for x, y in zip(remaining, supply))
            if nxt != remaining:
                options.append(c + price(nxt))
        return min(options)

    assert price(tests) == F(40, 21)
    print("integer rounding and the optimal charge for the fixed rule passed")


def ordered_budget():
    """Test arbitrary predecessor groups, outside labels and initial rows."""
    checked = 0
    for s in range(1, 10):
        S = range(s)
        for mask_a in range(1, 1 << s):
            A = list(bits(mask_a))
            for mode in ("upper", "lower"):
                prefix = sorted(S, reverse=mode == "lower")
                target = [sum(permitted(i, j, mode, S) for i in A for j in prefix[:r])
                          for r in range(s+1)]
                if len(A) == 1:
                    for t in range(1 << s):
                        assert sum(permitted(A[0], j, mode, S) for j in bits(t)) >= target[pop(t)]
                other = ((1 << s)-1) ^ mask_a
                t = other
                while True:
                    n = sum(permitted(i, j, mode, S) for i in A for j in bits(t))
                    for x in range(len(A)+1):
                        assert volume(x, mode)+n >= target[pop(t)+x]
                        checked += 1
                    if not t:
                        break
                    t = (t-1) & other
    print("ordered predecessor budgets", checked)


def triangular_rounding():
    """Section 7. Check the finite tables and all jumps using rationals."""
    from fractions import Fraction as F
    from math import isqrt

    rules = {
        "A": (F(16, 7),),
        "B": (F(13, 7), F(1, 2)),
        "C": (F(5, 4), F(2, 3), F(4, 11)),
        "D": (F(1), F(16, 23), F(25, 47)),
        "E": (F(1), F(3, 5), F(1, 3), F(4, 23), F(1, 14), F(1, 22)),
    }
    transitions = [(28, 7, 29), (37, 11, 47), (88, 18, 89),
                   (130, 22, 148), (266, 33, 281)]

    def tri(k):
        return k*(k+1)//2

    def root(z):
        return isqrt(z.numerator//z.denominator)

    def cost(c, z):
        return sum(tri(root(a*z)) for a in c)

    for c, (limit, steps, final) in zip(rules.values(), transitions):
        s = sum(c)
        q = len(c)*s/(s-2)**2
        assert s > 2 and limit-1 < q <= limit
        t = 1
        for _ in range(steps):
            assert t < limit and cost(c, t) >= t
            t = cost(c, t)+1
        assert t == final >= limit
        weights = [(a.numerator, a.denominator) for a in c]
        assert all(sum(tri(isqrt(p*t//q)) for p, q in weights) >= t
                   for t in range(100001))
    s = sum(rules["D"])
    assert s == F(2408, 1081) < F(57, 25) and 3*s < 2500*(F(57, 25)-s)**2
    blocks = [
        ("BCABDCDEDBCDDADBECEE", F(48), F(26, 23)),
        ("CABEECDEDADEEDEAEDDC", F(150), F(57, 50)),
        ("ADCEDCADAEEDCDDDADEE", F(980, 3), F(57, 50)),
        ("CEDDCDDEDADECEDCDDCD", F(15228, 25), F(277, 243)),
        ("DEDDDEDCDDEEDDDECEDD", F(27072, 25), F(223, 196)),
        ("ADDEEAEDEDEDDEDEDDAE", F(1694), F(7564, 6647)),
        ("DCDDDDDEDDDDDEDDCDDE", F(2500), F(2617, 2300))
    ]
    u = F(4)
    for letters, end, maximum in blocks:
        assert len(letters) == 20
        ratios = []
        for letter in letters:
            c = rules[letter]
            ratios.append(cost(c, u)/u)
            v = min((root(a*u)+1)**2/a for a in c)
            assert v > u
            u = v
        assert u == end and max(ratios) == maximum <= F(57, 50)

    # Check the whole lower envelope independently of the sequence of letters.
    breaks = {F(4)}
    for c in rules.values():
        for a in c:
            for k in range(1, root(2500*a)+1):
                if 4 <= k*k/a < 2500:
                    breaks.add(k*k/a)

    def independent_cost(c, z):
        # Integer binary search for the greatest k with k^2*q <= p.
        value = 0
        for a in c:
            p = a.numerator*z.numerator
            q = a.denominator*z.denominator
            lo, hi = 0, 1
            while hi*hi*q <= p:
                lo, hi = hi, 2*hi
            while hi-lo > 1:
                k = (lo+hi)//2
                if k*k*q <= p:
                    lo = k
                else:
                    hi = k
            value += lo*(lo+1)//2
        return value

    assert len(breaks) == 503
    assert max(min(independent_cost(c, z) for c in rules.values())/z
               for z in breaks) == F(57, 50)
    assert [cost(c, 100) for c in rules.values()] == [120, 119, 123, 119, 114]
    print("triangular rounding: 91 demand tests, 140 intervals, 503 endpoints passed")


def limiting_constants():
    """Check the complete next-breakpoint searches in the last part of Section 7."""
    from fractions import Fraction as F
    from math import isqrt

    tests = [[1], [2], [3, 4], [5, 6], [6, 7, 8, 10, 13],
             [11, 11, 14, 15, 15, 16, 21, 23],
             [13, 15, 21, 21, 21, 22, 22, 23, 23, 23, 35, 46, 47],
             [20, 22, 22, 22, 23, 23, 23, 35, 45, 48], [23, 24, 24, 24, 43]]
    rate = sum((F(1), F(3, 5), F(1, 3), F(4, 23), F(1, 14), F(1, 22)))
    assert rate == F(59084, 26565)
    for mode, h, target, levels, count in [
        ("upper", 48, rate, tests, 47),
        ("square", 7, F(40, 21), [[1], [2], [3], [6, 7]], 5)
    ]:
        layer = {()}
        seen = layer.copy()
        for expected in levels:
            children, failures = set(), []
            for c in layer:
                for t in range(1, h+1):
                    if sum(volume(isqrt(a.numerator*t//a.denominator), mode)
                           for a in c) < t:
                        break
                else:
                    raise AssertionError(("unexpected feasible sequence", c))
                failures.append(t)
                for j, a in enumerate(c+(F(0),)):
                    k = isqrt(a.numerator*t//a.denominator)
                    nxt = c[:j]+(F((k+1)**2, t),)+c[j+1:]
                    if sum(nxt) < target:
                        children.add(tuple(sorted(nxt, reverse=True)))
            assert sorted(failures) == expected
            layer = children-seen
            seen.update(layer)
        assert not layer and len(seen) == count
    print("optimal limiting charges: 47 triangular and five square states passed")


if __name__ == "__main__":
    arithmetic()
    small()
    stress()
    assert counts["zero prime budgets"] > 0
    join_examples()
    two_predecessors()
    sharpness()
    prescribed_lists()
    sharp_lists()
    rounding()
    ordered_budget()
    triangular_rounding()
    limiting_constants()
    print("ordered certificates", counts["ordered combined"])
    print("PASS")
