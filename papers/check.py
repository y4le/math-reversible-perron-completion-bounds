#!/usr/bin/env python3
"""Check the numerical examples by rational arithmetic and 60-digit square roots."""

import random
import sys
from decimal import Decimal, localcontext
from fractions import Fraction as Fr
from itertools import product

sys.dont_write_bytecode = True

RING_RATES = ("1.390388", "1.427319", "1.618034")
RING_LABELS = ("1.390", "1.427", "1.618")


def require(condition, detail="verification condition failed"):
    if not condition:
        raise AssertionError(detail)


def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def pscale(p, c):
    return trim([c * a for a in p])


def pmul(p, q):
    out = [Fr(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return trim(out)


def pdivmod(p, q):
    p, q = trim(p), trim(q)
    out = [Fr(0)] * max(1, len(p) - len(q) + 1)
    r = list(p)
    while len(r) >= len(q) and any(r):
        c = r[-1] / q[-1]
        k = len(r) - len(q)
        out[k] = c
        for i, b in enumerate(q):
            r[i + k] -= c * b
        r = trim(r)
        if len(r) < len(q) or r == [0]:
            break
    return trim(out), trim(r)


def peval(p, x):
    v = Fr(0)
    for a in reversed(p):
        v = v * x + a
    return v


def pderiv(p):
    return trim([i * p[i] for i in range(1, len(p))]) or [Fr(0)]


def poly(*coeffs_high_first):
    return trim([Fr(c) for c in reversed(coeffs_high_first)])


def sturm(p):
    seq = [trim(p), pderiv(p)]
    while len(seq[-1]) > 1 or seq[-1][0] != 0:
        _, r = pdivmod(seq[-2], seq[-1])
        if r == [0]:
            break
        seq.append(pscale(r, -1))
    return seq


def sign_changes(seq, x):
    vals = [v for v in (peval(s, x) for s in seq) if v != 0]
    return sum(1 for a, b in zip(vals, vals[1:]) if (a > 0) != (b > 0))


def squarefree(p):
    """p divided by gcd(p, p'), so that Sturm counts stay valid at every point."""
    g = sturm(p)[-1]
    return pdivmod(p, g)[0] if len(g) > 1 else trim(p)


def roots_in(p, lo, hi):
    """Number of distinct real roots in (lo, hi]."""
    seq = sturm(squarefree(p))
    return sign_changes(seq, lo) - sign_changes(seq, hi)


def cauchy(p):
    return 1 + max(abs(a / p[-1]) for a in p[:-1])


def largest_root_in(p, lo, hi):
    """Exactly one root in (lo, hi] and none above hi."""
    return roots_in(p, lo, hi) == 1 and roots_in(p, hi, cauchy(p)) == 0 and peval(p, hi) != 0


def largest_bracket(p, width=Fr(1, 10 ** 30)):
    """A certified bracket (lo, hi] of the largest real root."""
    hi = cauchy(p)
    lo = -hi
    while hi - lo > width:
        mid = (lo + hi) / 2
        if roots_in(p, mid, hi) >= 1:
            lo = mid
        else:
            hi = mid
    return lo, hi


def rounds_to(p, text, above):
    """The largest real root of p exceeds `above` and rounds to the printed decimal `text`."""
    r = Fr(text)
    h = Fr(5, 10 ** (len(text.split(".")[1]) + 1))
    return r - h > above and largest_root_in(p, r - h, r + h) and peval(p, r - h) != 0


def divides(f, p):
    return pdivmod(p, f)[1] == [0]


# ---------- matrices ----------

def mat(rows):
    return [[Fr(x) for x in r] for r in rows]


def mmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))]
            for i in range(len(A))]


def charpoly(A):
    """det(tI - A) by Faddeev-LeVerrier, lowest degree first."""
    n = len(A)
    coeffs = [Fr(0)] * (n + 1)
    coeffs[n] = Fr(1)
    M = [[Fr(0)] * n for _ in range(n)]
    for k in range(1, n + 1):
        AM = mmul(A, M)
        M = [[AM[i][j] + (coeffs[n - k + 1] if i == j else 0) for j in range(n)]
             for i in range(n)]
        AM = mmul(A, M)
        coeffs[n - k] = -sum(AM[i][i] for i in range(n)) / k
    return trim(coeffs)


def growth_poly(flow, weights):
    """Characteristic polynomial of KD after deleting the zero-mass rows."""
    mass = [sum(row) for row in flow]
    keep = [i for i, m in enumerate(mass) if m > 0]
    return charpoly([[flow[i][j] * weights[j] / mass[i] for j in keep] for i in keep])


def weighted_poly(kernel, weights):
    return charpoly([[entry * w for entry, w in zip(row, weights)] for row in kernel])


def cycle(size, directed=False):
    kernel = [[Fr(0)] * size for _ in range(size)]
    for i in range(size):
        kernel[i][i] = Fr(1, 2)
        kernel[i][(i + 1) % size] = Fr(1, 2) if directed else Fr(1, 4)
        if not directed:
            kernel[i][(i - 1) % size] = Fr(1, 4)
    return kernel


def block_from_flow(flow, marks):
    return [sum(flow[i]) for i in marks], [[flow[i][j] for j in marks] for i in marks]


def block_flows(masses, block):
    """Return Q, H and the conditional-mass lift on the support of H."""
    c = 1 - sum(masses)
    u = [a - sum(row) for a, row in zip(masses, block)]
    e = c - sum(u)
    require(c >= 0 and e >= 0 and all(v >= 0 for v in u))
    k = len(masses)
    outside = u + [e]
    Q = [row + [v] for row, v in zip(block, u)] + [outside]
    size = 2 * k + 1
    H = [[Fr(0)] * size for _ in range(size)]
    lift = [[Fr(0)] * size for _ in range(size)]
    for i in range(k):
        H[i][:k] = lift[i][:k] = block[i]
        H[i][k + i] = H[k + i][i] = u[i]
    H[-1][-1] = e
    if c:
        for i, j in product(range(k), range(k + 1)):
            lift[i][k + j] = lift[k + j][i] = u[i] * outside[j] / c
        for i, j in product(range(k + 1), repeat=2):
            lift[k + i][k + j] = e * outside[i] * outside[j] / c**2
    return Q, H, lift


def check_flow(flow, masses):
    for i, row in enumerate(flow):
        require(sum(row) == masses[i])
        require(all(value >= 0 and value == flow[j][i] for j, value in enumerate(row)))
    require(sum(masses) == 1)


def is_top_root(p, at):
    return peval(p, at) == 0 and roots_in(p, at, max(at, cauchy(p))) == 0


def assert_rounds(p, *labels):
    for label in labels:
        require(rounds_to(p, label, 1), label)


def assert_top_factor(p, factor, label):
    require(divides(factor, p))
    assert_rounds(p, label)
    assert_rounds(factor, label)


def check_unequal_weights():
    masses = [Fr(1, 6)] * 2
    block = mat([["1/12", "1/24"], ["1/24", "1/24"]])
    Q, H, lift = block_flows(masses, block)
    require(Q[-1] == mat([["1/24", "1/12", "13/24"]])[0])
    weights = [Fr(3), Fr(2)]
    p = growth_poly(Q, weights + [1])
    q = growth_poly(H, weights + [1] * 3)
    require(p == pscale(poly(64, -180, 117, -12), Fr(1, 64)))
    require(q == pscale(pmul(poly(1, -1), poly(8, -16, -11, 15, 6)), Fr(1, 8)))
    assert_rounds(p, "1.904130")
    assert_rounds(q, "2.160335")
    require(growth_poly(lift, weights + [1] * 3) == pmul(poly(1, 0, 0), p))


def check_ring():
    kernel = cycle(6)
    flow = [[v / 6 for v in row] for row in kernel]
    masses, block = block_from_flow(flow, [0, 2])
    require(block_from_flow(flow, [0, 3]) == (masses, block))
    require(masses == [Fr(1, 6)] * 2)
    require(block == mat([["1/12", "0"], ["0", "1/12"]]))
    Q, H, _ = block_flows(masses, block)
    require(Q[-1] == mat([["1/12", "1/12", "1/2"]])[0])
    low = growth_poly(Q, [2, 2, 1])
    high = growth_poly(H, [2, 2, 1, 1, 1])
    antipodal = weighted_poly(kernel, [2, 1, 1, 2, 1, 1])
    near = weighted_poly(kernel, [2, 1, 2, 1, 1, 1])
    p, q, r = (poly(4, -7, 2), poly(16, -40, 28, -5), poly(1, -1, -1))
    for full, factor, label in zip((low, near, high), (p, q, r), RING_RATES):
        assert_top_factor(full, factor, label)
    for full, label in zip((low, near, high), RING_LABELS):
        assert_rounds(full, label)
    assert_top_factor(antipodal, p, RING_RATES[0])
    require(all(kernel[j][0] + kernel[j][3] == Fr(1, 4) for j in (1, 2, 4, 5)))
    require((kernel[1][0], kernel[2][0]) == (Fr(1, 4), 0))
    require((mmul(kernel, kernel)[0][2], mmul(kernel, kernel)[0][3]) == (Fr(1, 16), 0))

    cells = ((0, 2), (1,), (3, 5), (4,))
    folded = [[sum(kernel[c[0]][j] for j in d) for d in cells] for c in cells]
    for c, row in zip(cells, folded):
        require(all([sum(kernel[i][j] for j in d) for d in cells] == row for i in c))
    require(weighted_poly(folded, [2, 1, 1, 1]) == pmul(poly(1, 0), pscale(q, Fr(1, 16))))
    directed = cycle(6, directed=True)
    directed_flow = [[v / 6 for v in row] for row in directed]
    require(block_from_flow(directed_flow, [0, 2]) == (masses, block))
    p_dir = weighted_poly(directed, [2, 1, 2, 1, 1, 1])
    assert_top_factor(p_dir, poly(4, -8, 5, -2), "1.347810")
    require(largest_bracket(p_dir)[1] < largest_bracket(low)[0])

    with localcontext() as ctx:
        ctx.prec = 60
        a = (7 + Decimal(17).sqrt()) / 8
        b = (1 + Decimal(5).sqrt()) / 2
        for value, p, label in zip((a, b), (low, high), (RING_RATES[0], RING_RATES[2])):
            lo, hi = largest_bracket(p, Fr(1, 10**50))
            require(lo < Fr(value) < hi)
            require(format(value, ".6f") == label)


def check_one_mark():
    kernel = cycle(3, directed=True)
    p = weighted_poly(kernel, [2, 1, 1])
    require(p == poly(1, -2, "5/4", "-1/2"))
    require(largest_root_in(p, Fr(67, 50), Fr(27, 20)))
    assert_rounds(p, "1.347810")
    alpha, q, weight = Fr(1, 3), Fr(1, 2), 2
    r = alpha * (1 - q) / (1 - alpha)
    theta, d = q - r, weight - 1
    quotient = [[q, 1 - q], [r, 1 - r]]
    floor = weighted_poly(quotient, [weight, 1])
    require(floor == poly(1, -(1 + theta + d * q), weight * theta))
    require(floor == pscale(poly(4, -7, 2), Fr(1, 4)))
    altenberg = 1 + d * alpha + d**2 * alpha * (q - alpha) / (1 + d * alpha)
    require(altenberg == Fr(11, 8))
    require(largest_bracket(p)[1] < altenberg < largest_bracket(floor)[0])

    for a, stay, w in ((alpha, q, weight), (Fr(2, 3), q, weight), (Fr(1, 2), Fr(0), 3)):
        Q, H, _ = block_flows([a], [[a * stay]])
        r = a * (1 - stay) / (1 - a)
        e = Q[-1][-1]
        require((e == 0) == (r == 1))
        upper = poly(1, -w * stay, -w * (1 - stay))
        # The holding state's root one is present exactly when e is positive.
        expected = pmul(upper, poly(1, -1)) if e else upper
        require(growth_poly(H, [w, 1, 1]) == expected)
        require(largest_bracket(upper)[0] > 1)
        if e == 0:
            require(growth_poly(Q, [w, 1]) == upper)


def check_floor_schur(flow, weights, marks, rate, at_floor):
    # The two hidden states in Proposition 6 give a rational 2 x 2 inverse.
    hidden = [i for i in range(len(flow)) if i not in marks]
    masses = [sum(row) for row in flow]
    shifted = [[(rate * masses[i] / weights[i] if i == j else 0) - v
                for j, v in enumerate(row)] for i, row in enumerate(flow)]
    (a, b), (bt, d) = [[shifted[i][j] for j in hidden] for i in hidden]
    det = a * d - b * bt
    require(a > 0 and b == bt and det > 0)
    inverse = [[d / det, -b / det], [-bt / det, a / det]]
    entrance = [[shifted[i][j] for j in marks] for i in hidden]
    correction = mmul(mmul(list(zip(*entrance)), inverse), entrance)
    (p, q), (qt, r) = [[shifted[i][j] - correction[ii][jj] for jj, j in enumerate(marks)]
                       for ii, i in enumerate(marks)]
    require(q == qt)
    require((p >= 0 and r >= 0 and p * r >= q * qt) == at_floor)


def check_endpoint_examples():
    a = Fr(1, 3)
    masses = [a, a]
    block = mat([["1/6", "0"], ["0", "1/6"]])
    Q, H, _ = block_flows(masses, block)
    require(Q[-1] == mat([["1/6", "1/6", "0"]])[0])
    merged = [[Fr(v, 6) for v in row] for row in [[1, 1, 0], [1, 0, 1], [0, 1, 1]]]
    check_flow(merged, [a] * 3)
    for p in (growth_poly(H, [2, 2, 1, 1, 1]), growth_poly(merged, [2, 1, 2])):
        assert_top_factor(p, poly(1, -1, -1), RING_RATES[-1])

    # A zero private mass and no holding mass leave a connected quotient.
    masses = [Fr(1, 3), Fr(1, 2)]
    block = [[Fr(1, 6)] * 2 for _ in masses]
    Q, H, lift = block_flows(masses, block)
    require(Q[-1] == [0, Fr(1, 6), 0])
    require(Q[0][1] > 0 and Q[1][2] > 0)
    check_flow(H, masses + Q[-1])
    check_flow(lift, masses + Q[-1])
    require(growth_poly(Q, [3, 2, 1]) == growth_poly(H, [3, 2, 1, 1, 1]))
    require(growth_poly(H, [3, 2, 1, 1, 1]) == growth_poly(lift, [3, 2, 1, 1, 1]))

    fixed = Fr(29, 20)
    kernel = mat([["1/2", "1/2", 0, 0], ["1/2", "1/2", 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])
    masses = [Fr(1, 4)] * 2
    block = mat([["1/8", 0], [0, "1/4"]])
    Q, H, _ = block_flows(masses, block)
    require(Q[1] == [0, Fr(1, 4), 0] and Q[-1] == [Fr(1, 8), 0, Fr(3, 8)])
    check_flow(H, masses + Q[-1])
    require(is_top_root(growth_poly(Q, [2, fixed, 1]), fixed))
    for tau in (Fr(0), Fr(1, 2)):
        kernel[1][1], kernel[1][2] = Fr(1, 2) - tau, tau
        kernel[2][1], kernel[2][2] = tau, 1 - tau
        flow = [[v / 4 for v in row] for row in kernel]
        weights = [2, 1, 1, fixed]
        check_flow(flow, masses * 2)
        require(block_from_flow(flow, [0, 3]) == (masses, block))
        check_floor_schur(flow, weights, [0, 3], fixed, at_floor=tau > 0)
        require([kernel[i][0] for i in (1, 2)] == [Fr(1, 2), 0])
        require([kernel[i][3] for i in (1, 2)] == [0, 0])
        p = weighted_poly(kernel, weights)
        require(is_top_root(p, Fr(3, 2) if tau == 0 else fixed))
        if tau:
            sub = weighted_poly([row[:3] for row in kernel[:3]], [2, 1, 1])
            require(sub == poly(1, "-3/2", "-1/4", "1/2"))
            require(peval(sub, fixed) > 0 and peval(pderiv(sub), fixed) > 0)


def check_partial_blocks():
    a = Fr(1, 10)
    vertices = [pair + tail for pair, tail in product(
        ((a, 0), (0, a), (a, a)), product((0, a), repeat=2))]
    require(len(set(vertices)) == 12)
    middle = (a / 2, a / 2, 0, 0)

    def flows(diagonal):
        block = [[Fr(v if i == j else 0) for j in range(4)] for i, v in enumerate(diagonal)]
        return block_flows([a] * 4, block)

    Q, _, _ = flows(middle)
    require(sum(Q[-1]) == Fr(3, 5) and sum(Q[-1][:-1]) == Fr(3, 10))
    groups = ((0, 1), (2, 3), (4,))
    aggregated = [[sum(Q[i][j] for i in g for j in h) for h in groups] for g in groups]
    weights = [2, 2, 1]
    folded = [[v * w / sum(row) for v, w in zip(row, weights)] for row in aggregated]
    require(folded == mat([[1, 0, "1/2"], [0, 0, 1], ["1/3", "2/3", "1/2"]]))
    p = charpoly(folded)
    require(p == pscale(poly(6, -9, -2, 4), Fr(1, 6)))
    floor = growth_poly(Q, [2, 2, 2, 2, 1])
    assert_top_factor(floor, p, "1.397012")
    floor_hi = largest_bracket(floor)[1]
    for v in vertices:
        Q, H, _ = flows(v)
        require(floor_hi < largest_bracket(growth_poly(Q, [2] * 4 + [1]))[0])
        q = growth_poly(H, [2] * 4 + [1] * 5)
        require(roots_in(q, Fr(2), max(Fr(2), cauchy(q))) == 0)
        if v == (a,) * 4:
            require(is_top_root(q, Fr(2)))


def check_rational_blocks():
    """Audit the lift, interval and upper identity on reproducible rational data."""
    rng = random.Random(4242)
    for trial in range(12):
        n = rng.randint(4, 7)
        k = n if trial == 0 else rng.randint(1, n - 2)
        flow = [[Fr(0)] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1):
                flow[i][j] = flow[j][i] = Fr(rng.randint(1, 10))
        total = sum(map(sum, flow))
        flow = [[v / total for v in r] for r in flow]
        masses, block = block_from_flow(flow, range(k))
        weights = [Fr(rng.randint(11, 40), 10) for _ in range(k)]
        Q, H, lift = block_flows(masses, block)
        check_flow(H, masses + Q[-1])
        check_flow(lift, masses + Q[-1])
        p = growth_poly(Q, weights + [1])
        q = growth_poly(H, weights + [1] * (k + 1))
        h = growth_poly(flow, weights + [1] * (n - k))
        lifted = growth_poly(lift, weights + [1] * (k + 1))
        degree_gap = len(lifted) - len(p)
        require(lifted == pmul(p, poly(1, *([0] * degree_gap))))
        if k == n:
            require(p == q == h)
        else:
            require(largest_bracket(p)[1] < largest_bracket(h)[0])
            require(largest_bracket(h)[1] < largest_bracket(q)[0])

        t = Fr(7, 4)
        f = [Fr(rng.randint(-10, 10), 3) for _ in range(n)]
        hidden = range(k, n)
        w = weights + [1] * (n - k)
        denom = sum(sum(row) * v**2 / weight for row, v, weight in zip(flow, f, w))
        form = sum(flow[i][j] * f[i] * f[j] for i, j in product(range(n), repeat=2))
        block_form = sum(block[i][j] * f[i] * f[j] for i, j in product(range(k), repeat=2))
        block_form += sum(Q[k][i] * f[i]**2 / t for i in range(k))
        block_form -= t * sum(masses[i] * f[i]**2 / w[i] for i in range(k))
        cross = sum(flow[i][j] * (f[i] - t * f[j])**2 / t
                    for i in range(k) for j in hidden)
        within = sum(flow[i][j] * ((f[i] - f[j])**2 / 2 + (t - 1) * f[i]**2)
                     for i, j in product(hidden, repeat=2))
        require(block_form - (form - t * denom) == cross + within >= 0)


def main():
    check_unequal_weights()
    check_ring()
    check_one_mark()
    check_endpoint_examples()
    check_partial_blocks()
    check_rational_blocks()
    print("All exact and high-precision completion checks passed.")


if __name__ == "__main__":
    main()
