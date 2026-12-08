"""Stage B, G3. Run with python3 Research/gate_b3_roth.py (SymPy only)."""

import argparse
import os
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb, gcd, lcm

if __name__ == "__main__":
    # Fix the LLL implementation even on hosts with optional FLINT installed.
    os.environ["SYMPY_GROUND_TYPES"] = "python"

from sympy import Matrix, Poly, Rational as Q, Symbol, ZZ, factor, integer_nthroot, log, symbols
from sympy.matrices.normalforms import hermite_normal_form
from sympy.polys.matrices import DomainMatrix

T = Symbol("T")
TARGETS = {
    "sqrt2": T**2 - 2, "cbrt2": T**3 - 2,
    "fourth2": T**4 - 2, "plastic": T**3 - T - 1,
}
BOXES = ((2, 2), (12, 12), (12, 2), (2, 2, 2), (3, 3, 3), (6, 2, 1),
         (2, 2, 2, 2), (4, 3, 2, 1))
NEAR = Q(9, 20)
NS = (0, 1, 2, 3, 5, 6, 10, 11, 20, 50, 100, 1000)


def table(headers, rows):
    print()
    print("| " + " | ".join(headers) + " |")
    print("|" + "|".join("---" for _ in headers) + "|")
    for row in rows:
        print("| " + " | ".join(map(str, row)) + " |")


def convergents(f, count=5):
    # Both exact endpoints must yield the same next partial quotient.
    (lo, hi), = [ab for ab, _ in f.intervals(eps=Q(1, 10**12)) if ab[0] > 0]
    p0, p1, q0, q1 = 0, 1, 1, 0
    result = []
    for _ in range(count):
        a = lo.floor()
        assert a == hi.floor() and a < lo
        p0, p1 = p1, a*p1 + p0
        q0, q1 = q1, a*q1 + q0
        result.append(Q(p1, q1))
        lo, hi = 1/(hi-a), 1/(lo-a)
    return result


def primitive(row):
    g = gcd(*row)
    assert g
    return tuple(v // g for v in row)


def sparse_matrix(rows, width):
    data = {}
    for i, row in enumerate(rows):
        entries = {j: ZZ(v) for j, v in enumerate(row) if v}
        if entries:
            data[i] = entries
    return DomainMatrix(data, (len(rows), width), ZZ)


def kernel(rows, width):
    """Primitive integer multiples of the canonical free-coordinate RREF basis."""
    mat = sparse_matrix(rows, width)
    reduced, _, pivots = mat.rref_den()
    basis = reduced.nullspace_from_rref(pivots).to_list()
    return [primitive(tuple(map(int, v))) for v in basis], pivots


def compose(coefficients, basis):
    return tuple(sum(c*v for c, v in zip(coefficients, col) if c) for col in zip(*basis))


def restrict(rows, basis):
    """Kernel of the specified jet map on row span(basis), in ambient coordinates."""
    if not basis:
        return [], ()
    images = [[sum(c*v[j] for j, c in row) for v in basis] for row in rows]
    coefficients, pivots = kernel(images, len(basis))
    return [primitive(compose(c, basis)) for c in coefficients], pivots


def reduced_lattice(basis):
    # Columns of B generate H Z^s (column Hermite form). H^-1 B has
    # integral columns spanning Z^s, hence its row lattice is saturated.
    B = Matrix(basis)
    H = hermite_normal_form(B)
    saturated = H.inv() * B
    assert all(v.is_Integer for v in saturated)
    rows = saturated.lll().tolist()
    assert all(gcd(*row) == 1 for row in rows)
    return [tuple(map(int, row)) for row in rows]


class Box:
    def __init__(self, degrees):
        self.r = degrees
        self.m = len(degrees)
        self.mon = list(product(*(range(r+1) for r in degrees)))
        self.size = len(self.mon)
        self.weight = {i: sum(Q(k, r) for k, r in zip(i, degrees)) for i in self.mon}
        self.orders = sorted(self.mon, key=self.weight.get)
        self.jet = {}
        for i in self.orders:
            terms = []
            for j, a in enumerate(self.mon):
                if all(k <= b for k, b in zip(i, a)):
                    factor = 1
                    for b, k in zip(a, i):
                        factor *= comb(b, k)
                    terms.append((j, factor, sum(a)-sum(i)))
            self.jet[i] = terms

        # P(T+U_1,...,T+U_{m-1},T), grouped by total U-degree and T-power.
        layers = defaultdict(list)
        for i in self.orders:
            if i[-1] == 0:
                powers = defaultdict(list)
                for j, c, s in self.jet[i]:
                    powers[s].append((j, c))
                layers[sum(i)].extend(powers.values())
        self.layers = layers
        # In the full box, different total monomial degrees decouple.
        self.full_dims = [self.size]
        by_degree = defaultdict(list)
        for k in range(max(layers) + 1):
            for row in layers[k]:
                by_degree[sum(self.mon[row[0][0]])].append(row)
            rank = 0
            for rows in by_degree.values():
                cols = sorted({j for row in rows for j, _ in row})
                entries = [dict(row) for row in rows]
                small = [[row.get(j, 0) for j in cols] for row in entries]
                rank += sparse_matrix(small, len(cols)).rank()
            self.full_dims.append(self.size-rank)
            if rank == self.size:
                break
        assert self.full_dims[-1] == 0

    def equations(self, f):
        d = f.degree()
        x = Poly(T, T, domain=ZZ)
        powers = [Poly(1, T, domain=ZZ)]
        for _ in range(sum(self.r)):
            powers.append((powers[-1]*x).rem(f))
        remainders = [[int(p.nth(k)) for k in range(d)] for p in powers]
        groups = defaultdict(list)
        for i in self.orders:
            rows = [[0]*self.size for _ in range(d)]
            for j, c, s in self.jet[i]:
                for k, value in enumerate(remainders[s]):
                    rows[k][j] = c*value
            groups[self.weight[i]].extend(row for row in rows if any(row))
        return groups

    def symmetric(self, equations):
        orbits = sorted(set(tuple(sorted(a)) for a in self.mon))
        orbit_basis = [tuple(int(tuple(sorted(a)) == b) for a in self.mon) for b in orbits]
        coeffs, _ = kernel([[sum(c*v for c, v in zip(row, b)) for b in orbit_basis]
                            for row in equations], len(orbits))
        return [compose(c, orbit_basis) for c in coeffs]


class Measurements:
    def __init__(self, box, points):
        self.box = box
        self.points = points
        self.powers = [[int(x.p)**s * int(x.q)**(sum(box.r)-s)
                        for s in range(sum(box.r)+1)] for x in points]
        self.memo = {}

    def profile(self, v):
        if v in self.memo:
            return self.memo[v]
        box = self.box
        diagonal = [0]*(sum(box.r)+1)
        for a, c in zip(box.mon, v):
            diagonal[sum(a)] += c
        orders = []
        indices = [None]*len(self.points)
        for h, powers in enumerate(self.powers):
            if any(diagonal):
                order = next(i for i in range(len(diagonal))
                             if sum(comb(s, i)*c*powers[s-i]
                                    for s, c in enumerate(diagonal) if s >= i and c))
                orders.append(order)
                if order == 0:
                    indices[h] = Q(0)
            else:
                orders.append("inf")
        for i in box.orders:
            if None not in indices:
                break
            jet = defaultdict(int)
            for j, c, s in box.jet[i]:
                jet[s] += c*v[j]
            coeffs = [(s, c) for s, c in jet.items() if c]
            if coeffs:
                for h, powers in enumerate(self.powers):
                    if indices[h] is None and sum(c*powers[s] for s, c in coeffs):
                        indices[h] = box.weight[i]
        assert None not in indices
        result = tuple(zip(orders, indices))
        self.memo[v] = result
        return result

    def signature(self, v):
        pairs = [f"{o}@{i}" for o, i in self.profile(v)]
        return pairs[0] if len(set(pairs)) == 1 else "[" + ",".join(pairs) + "]"


def combinations(basis, pivots):
    # Normalize each canonical basis vector to free coordinate 1 before mixing.
    free = [j for j in range(len(basis[0])) if j not in pivots]
    for power, sign in ((1, 1), (2, -1)):
        weights = [Q(sign**j * (j+1)**power, v[col]) for j, (v, col) in
                   enumerate(zip(basis, free))]
        den = lcm(*(int(c.q) for c in weights))
        yield primitive(compose([int(c*den) for c in weights], basis))


def frequencies(items):
    return " ".join(f"{key}×{count}" for key, count in sorted(Counter(items).items())) or "—"


def experiment(name, box, f, points, dump_vectors=False):
    groups = box.equations(f)
    weights = sorted(groups)

    def system(bound):
        return [row for w in weights if w < bound for row in groups[w]]

    @cache
    def space(bound):
        return kernel(system(bound), box.size)

    # First jet layer whose inclusion gives full rank; its weight is attainable.
    lo, hi = 0, len(weights)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if space(weights[mid])[0]:
            lo = mid
        else:
            hi = mid
    maximum = weights[lo]/box.m
    next_bound = weights[hi] if hi < len(weights) else weights[-1]+1
    assert not space(next_bound)[0]
    measure = Measurements(box, points)
    summary, details = [], []
    tests = {maximum: "max"}
    if NEAR <= maximum:
        tests[NEAR] = "near"
    else:
        tests[weights[lo-1]/box.m] = "step"
    if box.r == (2, 2):
        tests[Q(1, 4)] = "control"
    # Different theta values can impose precisely the same discrete jet layers.
    bounds = defaultdict(list)
    for theta, role in sorted(tests.items()):
        bound = next(w for w in weights if w >= theta*box.m)
        bounds[bound].append(f"{theta} {role}")
    for bound, labels in bounds.items():
        basis, pivots = space(bound)
        assert basis
        label = ", ".join(labels)
        families = {"RREF": basis, "mix": list(combinations(basis, pivots)),
                    "LLL": reduced_lattice(basis)}
        if len(set(box.r)) == 1:
            families["sym"] = box.symmetric(system(bound))
        dims = [len(basis)]
        previous = basis
        for k, full_dim in enumerate(box.full_dims[1:], 1):
            remaining, pivot = restrict(box.layers[k-1], previous)
            if k == 1:
                families["quot"] = [basis[j] for j in pivot]
                if "sym" in families:
                    _, sym_pivots = restrict(box.layers[0], families["sym"])
                    assert len(sym_pivots) == len(pivot)
            if remaining:
                families[f"I^{k}"] = remaining
                for v in remaining:
                    assert all(o == "inf" and i >= Q(k, max(box.r))
                               for o, i in measure.profile(v))
            dims.append(len(remaining))
            assert dims[-1] <= full_dim
            previous = remaining
        assert not previous
        # A finite union of proper subspaces cannot cover a Q-vector space.
        generic = [min(measure.profile(v)[j][1] for v in basis) for j in range(len(points))]
        generic_text = ",".join(map(str, generic)) if len(set(generic)) > 1 else str(generic[0])
        shortest = min(max(map(abs, v)) for v in families["LLL"])
        light = [v for v in families["LLL"] if max(map(abs, v)) == shortest]
        light_summary = frequencies(measure.signature(v) for v in light)
        tag = (name, ",".join(map(str, box.r)), label)
        summary.append((*tag, "/".join(map(str, dims)), len(families["quot"]),
                        len(families["sym"]) if "sym" in families else "—",
                        generic_text, shortest, light_summary))
        for label2, vectors in families.items():
            if dump_vectors:
                for j, v in enumerate(vectors, 1):
                    print("vector", *tag, label2, j, max(map(abs, v)), measure.signature(v), v)
            hist = frequencies((f"h{max(map(abs, v))}:" if label2 == "LLL" else "")
                               + measure.signature(v) for v in vectors)
            details.append((*tag, label2, hist))
    space.cache_clear()
    return summary, details


def certificates(targets):
    print("\n## Exact certificates")
    # Exhaust the free monomial coefficients up to height two, modulo sign.
    box = Box((2, 2))
    rows = []
    for name, (f, points) in targets.items():
        groups = box.equations(f)
        basis, pivots = kernel([row for w in groups if w < 1 for row in groups[w]], box.size)
        free = [j for j in range(box.size) if j not in pivots]
        profiles = defaultdict(list)
        measure = Measurements(box, points)
        for z in product(range(-2, 3), repeat=len(free)):
            if next((c for c in z if c), 0) <= 0:
                continue
            v = compose([Q(c, b[j]) for c, b, j in zip(z, basis, free)], basis)
            h = max(map(abs, v))
            if h <= 2 and all(c.is_Integer for c in v):
                profiles[h].append(measure.signature(tuple(map(int, v))))
        assert min(profiles) == 2
        rows.append((name, len(profiles[1]), frequencies(profiles[2])))
    table(("target, r=(2,2), theta=9/20", "height 1", "all height-2 profiles up to sign"), rows)

    # Unit-height witnesses at every positive even m: products on disjoint pairs.
    rows = []
    for m in (2, 4):
        ones = Box((1,)*m)
        f, qs = targets["sqrt2"]
        def pair_coefficient(a):
            pairs = list(zip(a[::2], a[1::2]))
            if any(left == right for left, right in pairs):
                return 0
            return (-1)**sum(right for _, right in pairs)
        v = tuple(map(pair_coefficient, ones.mon))
        groups = ones.equations(f)
        assert all(sum(c*z for c, z in zip(row, v)) == 0
                   for w in groups if w < Q(m, 2) for row in groups[w])
        height = max(map(abs, v))
        measure = Measurements(ones, qs)
        assert height == 1 and all(i == Q(m, 2) for _, i in measure.profile(v))
        rows.append((m, height, measure.signature(v)))
    table(("disjoint-pair witness, r all 1", "height", "ord@index"), rows)

    # Find the maximal rational-point index on the WHOLE intersection by rank.
    box = Box((6, 2, 1))
    f, qs = targets["fourth2"]
    groups = box.equations(f)
    basis, _ = kernel([row for w in groups if w < 1 for row in groups[w]], box.size)
    ideal, _ = restrict(box.layers[0], basis)
    x, y, z = symbols("x y z")
    polys = [factor(sum(c*x**a*y**b*z**k for c, (a, b, k) in zip(v, box.mon)))
             for v in ideal]
    print("Quartic r=(6,2,1), theta=1/3, basis of V ∩ I:", *polys, sep="\n")
    rows = []
    for q in qs:
        active = ideal
        for i in box.orders:
            functional = [(j, c*int(q.p)**s*int(q.q)**(sum(box.r)-s)) for j, c, s in box.jet[i]]
            active, _ = restrict([functional], active)
            if not active:
                break
        assert not active and box.weight[i] == Q(2, 3)
        rows.append((q, box.weight[i], 1))
    table(("quartic convergent", "maximum index on V ∩ I", "required index"), rows)


def floor_log2(k):
    return int(k).bit_length()-1


def exponent(d, s):
    """s = n_R + 1. Return the exact E = log2(T), and its logarithmic factor."""
    L = floor_log2(d*s) + 2
    return 2**64 * s**6 * L**5, L


def log2(x):
    return log(x, 2)


def decimal(x):
    return format(x.evalf(24), ".5f")


def composition():
    print("\n## H1 on the Lean parameter grid")
    print("E = 2^64 s^6 L^5, L = floor(log2(d s))+2, s = 4^(n+1).")
    print("U = 12n+90; exact log2(E) = b+5 log2(L), b=76+12n.")
    rows = []
    for n in NS:
        U = 12*n+90
        s = 4**(n+1)
        row = [n, U, U-14]
        for d, same_floor in ((2, 3), (4, 6)):
            E, L = exponent(d, s)
            assert (E, L) == exponent(same_floor, s)
            assert L == 2*n+4+floor_log2(d)
            assert E == 2**(U-14)*L**5
            assert (E > 2**U) == (L**5 > 2**14)
            drift = 5*log2(L)-14
            row.extend((L, decimal(U+drift), decimal(drift)))
        rows.append(row)
    table(("n", "U", "b", "L (2,3)", "log2 E", "Δ", "L (4,6)", "log2 E", "Δ"), rows)
    print("\n## Variants")
    print("A. L0 = 2^(14/5) =", decimal(2**Q(14, 5)),
          "; 6^5 =", 6**5, "< 2^14 =", 2**14, "< 7^5 =", 7**5)
    print("B. Fixed integral bases. Signs compare E(d,c^(n+1)) with 2^U for d=2.")
    table(("c", "linear coefficient 6 log2(c)", *(f"n={n}" for n in NS)),
          [(c, decimal(6*log2(c)), *("+" if exponent(2, c**(n+1))[0] > 2**(12*n+90)
                                      else "−" for n in NS)) for c in (2, 3, 4, 5)])
    print("B. Compensated z=4^(n+1)/(2n+4)^(5/6). Use s=floor(z) in the drift columns.")
    rows = []
    for n in sorted((*NS, 30)):
        a, b = 4**(n+1), 2*n+4
        quotient, remainder = divmod(a**6, b**5)
        s, perfect = integer_nthroot(quotient, 6)
        integral = perfect and remainder == 0
        assert s**6*b**5 <= a**6 < (s+1)**6*b**5
        assert integral == (b & (b-1) == 0 and floor_log2(b) % 6 == 0)
        cols = []
        for d in (2, 3, 4, 6):
            E, L = exponent(d, s)
            # Avoid expanding a log of a very large, nearly cancelling ratio.
            delta = 6*log2(Q(s, a)) + 5*log2(L)-14
            assert E < 2**(12*n+90)
            cols.extend((L, decimal(delta)))
        rows.append((n, "yes" if integral else "no", floor_log2(s)+1, *cols))
    headers = [s for d in (2, 3, 4, 6) for s in (f"L d={d}", f"Δ d={d}")]
    table(("n", "z integer", "bits of floor(z)", *headers), rows)
    print("C. Subspace uses r=R=d=2 for this slice. M is Ridout's inner exponent.")
    rows = []
    for n in (0, 2, 10):
        s = 4**(n+1)
        Ls = floor_log2(3*s)+1
        Es = 80**76 * 3**7 * s**6 * Ls**7
        M = 24*s**2+2
        fields = 2**16*(n+2)
        rows.append((n, Ls, decimal(log2(Es)-(12*n+90)), M, fields, 12*n+90))
    table(("n", "subspace L", "subspace Δ", "Ridout M", "fields top at t=n", "U"), rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--vectors", action="store_true",
                        help="also print each primitive coefficient row in lexicographic box order")
    args = parser.parse_args()
    targets = {}
    for name, expr in TARGETS.items():
        f = Poly(expr, T, domain=ZZ)
        assert f.is_irreducible
        targets[name] = (f, convergents(f))
    print("## Convergents")
    table(("target", "minimal polynomial", "first five convergents"),
          [(name, f.as_expr(), ", ".join(map(str, qs))) for name, (f, qs) in targets.items()])
    boxes = list(map(Box, BOXES))
    print("\n## Ambient diagonal filtration")
    table(("r", "dim(box ∩ I^k), k=0,...,first zero"),
          [(",".join(map(str, b.r)), "/".join(map(str, b.full_dims))) for b in boxes])
    summaries, details = [], []
    for box in boxes:
        for name, (f, qs) in targets.items():
            summary, detail = experiment(name, box, f, qs, args.vectors)
            summaries.extend(summary)
            details.extend(detail)
    print("\n## Siegel spaces and lightest LLL rows")
    print("ord@index; a single pair applies to every q; brackets follow convergent order.")
    table(("target", "r", "theta", "dim(V ∩ I^k) from k=0", "quot", "sym",
           "generic index", "min LLL height", "lightest LLL profiles"), summaries)
    print("\n## Vector families")
    table(("target", "r", "theta", "family", "ord@index × number of rows"), details)
    certificates(targets)
    composition()
    print("\nK2a KILL (unrestricted diagonal selection); K2b KILL (H1 as stated); G3 KILL.")


if __name__ == "__main__":
    main()
