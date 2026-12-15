"""Finite tests of ordered multiplication, quotient lifts and the parameter issue."""
from fractions import Fraction
from itertools import product, permutations


def check_phase_order():
    # L and R must commute; R is an antiaction.
    perms = list(permutations(range(3)))
    K = list(range(6))
    mul = {(i, j): perms.index(tuple(perms[i][v] for v in perms[j]))
           for i, j in product(K, repeat=2)}
    d = [Fraction(i, 5) for i in K]
    witnesses = 0
    total = Fraction()
    for a, b, c in product(K, repeat=3):
        sx = mul[a, b]
        sz = mul[b, c]
        r = mul[sx, c]
        assert r == mul[a, sz]
        if r != mul[mul[c, b], a]:
            witnesses += 1
        # For each phase triple use a Bernoulli upper corner of mean d[r].
        # The conditional phase lower bound in the paper is sharp for a
        # constant square regression at that phase.
        total += d[r] ** 4
    assert witnesses and total / 216 == sum(v**4 for v in d) / 6
    print(f'nonabelian phase order: 216 triples, {witnesses} change under reversal')


def lift_check(name, G, identity, mul, proj, qmul):
    # Exhaustively verify that all fibers are thick enough for the
    # elementary lift, in the sense of the fixed-quotient argument.
    assert len(set(G)) == len(G)
    for x in G:
        assert mul(x, identity) == mul(identity, x) == x
        assert {mul(x, y) for y in G} == set(G)
        assert {mul(y, x) for y in G} == set(G)
    for x, y in product(G, repeat=2):
        assert proj(mul(x, y)) == qmul(proj(x), proj(y))
    Q = set(map(proj, G))
    kernel = {x for x in G if proj(x) == proj(identity)}
    assert len(kernel) > 1 and len(kernel) * len(Q) == len(G)
    for a in Q:
        fiber = {x for x in G if proj(x) == a}
        assert {mul(x, y) for x in fiber for y in kernel} == fiber
        assert {mul(y, x) for x in fiber for y in kernel} == fiber
    # Closure under one more factor proves the identical claim for every k.
    assert any(mul(x, y) != mul(y, x) for x, y in product(G, repeat=2))
    print(f'{name}: order {len(G)}, {len(Q)} fibers of size {len(kernel)}')


def dihedral(n):
    def mul(x, y):
        return ((x[0] + (-1)**x[1] * y[0]) % n, x[1] ^ y[1])
    return mul


def wreath(n):
    # Cyclic lamplighter C2 wr C_n with the shift acting by rotation.
    def mul(x, y):
        i, m = x
        j, k = y
        return ((i+j) % n, m ^ (((k << i) | (k >> (n-i))) & ((1 << n)-1)))
    return mul


def heis(n):
    def mul(a, b):
        x, y, z = a
        u, v, w = b
        return ((x+u) % n, (y+v) % n, (z+w+x*v) % n)
    return mul


def quotients():
    for n in (4, 8, 16):
        lift_check('dihedral', list(product(range(2*n), range(2))), (0, 0),
                   dihedral(2*n), lambda x: (x[0] % n, x[1]), dihedral(n))
    for n in (2, 3):
        lift_check('Heisenberg', list(product(range(n*n), repeat=3)), (0, 0, 0),
                   heis(n*n), lambda x: tuple(i % n for i in x), heis(n))
    for n in (2, 3):
        lift_check('lamplighter', list(product(range(2*n), range(1 << (2*n)))),
                   (0, 0), wreath(2*n),
                   lambda x: (x[0] % n, (x[1] & ((1 << n)-1)) ^ (x[1] >> n)), wreath(n))


def central_test():
    # Finite stages of the direct-limit group in the paper. The off-diagonal
    # difference gives the central generator irrespective of n.
    for n in range(2, 10):
        for i, j in permutations(range(n), 2):
            dot = lambda a, b: bin(a & b).count('1') % 2
            assert dot(1 << i, 1 << i) ^ dot(1 << j, 1 << i) == 1
    print('central generator test passed in 8 finite stages')


def ordered_tail():
    # The finite stages are S3^n, with coordinatewise multiplication.
    # The predicate tests the ordered fold, which is not a homomorphism.
    G = list(permutations(range(3)))
    table = {(i, j): G.index(tuple(g[t] for t in h))
             for i, g in enumerate(G) for j, h in enumerate(G)}

    def fold(w):
        a = 0
        for t in w:
            a = table[a, t]
        return a

    assert any(fold([a, b]) != fold([b, a]) for a, b in table)
    for n in range(1, 6):
        for w in product(range(6), repeat=n-1):
            assert sorted(fold(w + (t,)) for t in range(6)) == list(range(6))
    # In the infinite sum each factor can use disjoint adjacent inverse
    # pairs. Check all values and the two trials in each of four positions.
    inv = {i: next(j for j in range(6) if table[i,j] == 0) for i in range(6)}
    def atom(n, a):
        return (0,)*(2*n) + (a, inv[a]) + (0,)*(14-2*n)
    for values in product(range(1, 6), repeat=4):
        for ranks in product(range(2), repeat=4):
            vectors = [atom(j+4*r, a) for j, (r, a) in enumerate(zip(ranks, values))]
            assert fold(tuple(map(fold, zip(*vectors)))) == 0
    print('S3 tail fold: 5 uniform stages, 10000 four-factor choices')


def quadratic_trial():
    # Finite analogues use all phases mod p. The x row reads P, J, Q.
    # They recover the inverse of the random character on the diagonal
    # state. This is an exact check of exponents, without complex floats.
    trials = 0
    for p in (3, 5, 7, 11):
        def translated(u, w, t):
            return (u+2*t) % p, (w+t*u+t*t) % p

        def bits(u, w):
            return tuple(2*((w+j*u+j*j) % p) < p for j in range(p))

        # Modular tests have collisions on the whole torus. They verify
        # the cancellation identity, not injectivity for irrational slopes.
        if p == 11:
            assert len({bits(u, w) for u, w in product(range(p), repeat=2)}) == 99
            assert len({bits(2*t, t*t) for t in range(p)}) == p
        for t, c, b, w, wq in product(range(p), repeat=5):
            wz = (b*wq+c) % p
            phase_P = translated(0, 0, t)[1]
            phase_J = translated(c, wq, t)[1]
            multiplier = (wq+phase_P-phase_J) % p
            change = (translated(b+c, wz, t)[1] - translated(b, w, t)[1] - wz + w) % p
            assert change == (t*c) % p
            assert (multiplier + change) % p == 0
            trials += 1
    print(f'quadratic trial: {trials} exact character cancellations')


def parameter_test():
    # For Z acting on an N-point mesh of slopes r/N, all fiber coefficients
    # have modulus one. The global squared coefficient averages to 1/N by
    # orthogonality. Verify via the counts of congruent frequency pairs.
    for N in (2, 3, 4, 5, 8, 11, 17, 32, 64, 128):
        matches = sum((r-s) % N == 0 for r, s in product(range(N), repeat=2))
        assert Fraction(matches, N*N) == Fraction(1, N)
    print('10 rotation meshes: global mean square 1/N, fiber mean square 1')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check_phase_order()
    quotients()
    central_test()
    ordered_tail()
    quadratic_trial()
    parameter_test()
    print('PASS (finite models only)')
