#!/usr/bin/env python3
"""Exact finite regressions for the note. No finite check proves the limit theorems."""
from fractions import Fraction
from itertools import permutations, product, combinations
from math import factorial


def words(k):
    return [w for n in range(k + 1) for w in permutations(range(k), n)]


def check_deletions():
    """Check all diamonds of deletion-closed families for three coordinates."""
    ws = words(3)
    index = {w: i for i, w in enumerate(ws)}
    deps = {w: {w[:j] + w[j + 1:] for j in range(len(w))} for w in ws}
    assert len(ws) == 16
    count = same = different = 0
    for bits in range(1, 1 << len(ws), 2):
        D = {w for w in ws if bits & (1 << index[w])}
        if any(not deps[w] <= D for w in D):
            continue
        count += 1
        leaves = D - set().union(*(deps[w] for w in D)) - {()}
        for a, b in combinations(leaves, 2):
            old = D - {a, b}
            for w in (a, b):
                j = w[-1]
                sibs = {u for u in D if u and u[-1] == j}
                parents = {u[:-1] for u in sibs}
                assert parents <= old
                assert all(j not in p and deps[p] <= parents for p in parents)
                if a[-1] != b[-1]:
                    assert sibs - {w} <= old
                else:
                    assert {a, b} <= sibs and sibs - {a, b} <= old
            if a[-1] == b[-1]:
                same += 1
            else:
                different += 1
    assert same and different
    print(f'k=3 deletion ideals={count}, common-last diamonds={same}, other diamonds={different}')


def check_schedule():
    # Columns are trial position, length-two outputs, full words tested.
    rows = [('1', ['31', '21'], ['321', '231']),
            ('3', ['13', '23'], ['123', '213']),
            ('2', ['12', '32'], ['132', '312'])]
    events = [w for i, pairs, full in rows for w in [i] + pairs + full]
    assert sorted(events) == sorted(''.join(p) for n in range(1, 4)
                                    for p in permutations('123', n))
    for i, pairs, full in rows:
        assert all(w[-1] == i for w in pairs + full)
    for k in range(2, 9):
        W = set(permutations(range(k)))
        pairs = {w for w in W if w[0] < w[1]}
        assert len(pairs) * 2 == factorial(k)
        assert pairs | {(w[1], w[0]) + w[2:] for w in pairs} == W
        for d in [Fraction(i, 61) for i in range(62)]:
            new = 1 - len(pairs) * (1 - d*d)
            assert new >= 1 - factorial(k)*(1-d)
            assert (new > 0) == (d*d > 1 - Fraction(2, factorial(k)))
    print('all 15 nonempty word visits and pairing/thresholds k=2..8 checked')


def finite_replay():
    # Full finite, hence commuting, averages. Bit locations in all six products
    # are compared before evaluating any particular subset.
    G = list(permutations(range(3)))
    mul = {(i, j): G.index(tuple(p[t] for t in q))
           for i, p in enumerate(G) for j, q in enumerate(G)}
    assert any(mul[i,j] != mul[j,i] for i, j in mul)
    def evaluate(x, y, z):
        return mul[mul[x,y],z]
    counts = [0] * 6
    for x, y, z in product(range(6), repeat=3):
        # P,S,Q are the three singleton states, L moves left and R moves right.
        P = lambda a, b: evaluate(a, x, b)
        S = lambda a, b: evaluate(a, y, b)
        Q = lambda a, b: evaluate(a, z, b)
        U = lambda a, b: P(a, mul[y,b])
        V = lambda a, b: Q(mul[a,y], b)
        W = lambda b: P(0, mul[b,z])
        J = lambda b: Q(mul[x,b], 0)
        Sx = lambda a, b: S(mul[a,x], b)
        Sz = lambda a, b: S(a, mul[z,b])
        actual = evaluate(x, y, z)
        assert {V(x,0), Sz(x,0), U(0,z), Sx(0,z), W(y), J(y)} == {actual}
        counts[actual] += 1
    assert counts == [36]*6
    # The compact coordinate can be the entire finite group.
    for mask in range(64):
        d = Fraction(mask.bit_count(), 6)
        both = Fraction(sum(c for i,c in enumerate(counts) if mask >> i & 1), 216)
        assert both == d and both >= d*d
    print('S3 replay checked 216 triples and 64 subsets, with noncommuting elements')


def compact_test():
    # In S3 x C2 observe only the S3 coordinate. The two conditional draws
    # of the unobserved input bit in the two orders are independent.
    G = list(permutations(range(3)))
    def mul(p, q):
        return tuple(p[t] for t in q)
    A = {(p, bit) for p, bit in product(G, (0, 1)) if p[0] + bit < 2}
    def d(p):
        return Fraction(sum((p, b) in A for b in (0, 1)), 2)
    for p, q, r in product(G, repeat=3):
        result = mul(mul(p, r), q)
        for i, j in product((0, 1), repeat=2):
            joint = sum((result, i ^ b) in A and (result, a ^ j) in A
                        for a, b in product((0, 1), repeat=2))
            assert Fraction(joint, 4) == d(result)**2
    assert max(map(d, G)) == 1 and Fraction(len(A), 12) == Fraction(1, 2)
    print('compact test checked 864 conditional pairs with a fixed middle offset')


def mixing_boundary():
    for n in range(1, 50):
        signs = [(-1)**t for t in range(2*n)]
        assert sum(signs) == 0
        assert Fraction(sum(x*x for x in signs), len(signs)) == 1
    print('period-two obstruction to weighted invariant projection checked')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O so assertions are enabled')
    check_deletions()
    check_schedule()
    finite_replay()
    compact_test()
    mixing_boundary()
    print('PASS (finite checks only)')
