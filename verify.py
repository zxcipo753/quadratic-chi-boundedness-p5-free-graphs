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


def construction(g, b, q=None, depth=0, trace=None):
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

    def check(p):
        # No tree information is used in checking the returned certificate.
        assert len(p) == n
        for v, colors in enumerate(p):
            assert len(colors) == b[v] ** 2
            for i, j in colors:
                assert 0 <= i < W and 0 <= j < W
                assert not (g[v] >> owner[i]) & 1 and not (g[v] >> owner[j]) & 1
            for u in bits(g[v]):
                assert colors.isdisjoint(p[u])
        assert len(set().union(*p)) <= W * W
        return p

    if 0 in b:
        counts["zero deletions"] += 1
        vs = tuple(v for v in range(n) if b[v])
        res = construction(induced(g, vs), tuple(b[v] for v in vs),
                           mask(k for k, v in enumerate(vs) if (q >> v) & 1), depth+1)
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
        assert len(old) == y*y and all(i in A and j in A for i, j in old)
        pairs = dict(zip(product(fake, repeat=2), old))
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
                allowed = [j for j in pool if support[j] & s == s]
                assert len(allowed) >= rr
                taken = random.sample(allowed, rr)
                ph = [j for j in taken if j < 0]
                real = {j for j in taken if j >= 0}
                a, z = len(group), len(ph)
                assert z <= y <= a and real <= S(s)-A
                add = set(product(group, real)) | {pairs[t] for t in product(ph, repeat=2)}
                assert len(add) == z*z + a*(rr-z) and ss*len(add) >= a*rr*rr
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
        assert len(deliveries[x]) >= r(x)**2
        palette = random.sample(sorted(deliveries[x]), r(x)**2)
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
        assert maxima(J, y)[0] <= r(x)
        sub = construction(J, y, depth=depth+1)
        colors = sorted(set().union(*sub))
        assert len(colors) <= len(palette)
        rename = dict(zip(colors, palette))
        for d, val, used in zip(parts, y, sub):
            distribute(d, x, {rename[c] for c in used}, val)
    return check(answer)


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
    target = 0
    for n, layer in census(8):
        for g in layer:
            uniform = (1,)*n
            for q in maxima(g, uniform)[1]:
                construction(g, uniform, q)
                target += 1
            if n <= 5:
                for b in product((1, 2), repeat=n):
                    for q in maxima(g, b)[1]:
                        construction(g, b, q)
            elif n <= 7:
                for b in (tuple(1+(v+pop(g[v])) % 3 for v in range(n)),
                          tuple(random.randrange(4) for v in range(n))):
                    construction(g, b)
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
    print("eleven vertices: two deliveries of ten, sixteen retained")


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


if __name__ == "__main__":
    arithmetic()
    small()
    stress()
    assert counts["zero prime budgets"] > 0
    join_examples()
    two_predecessors()
    sharpness()
    prescribed_lists()
    rounding()
    print("PASS")
