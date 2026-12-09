#!/usr/bin/env python3
"""Gate C1. Run with --full for exact coefficients, local margins and norm recipes.

Conventions are those of TwistedStepanovCertificate. For d embeddings, counting
both complex conjugates, their log sum is log |N|. Above q the finite log sum
is -v_q(N) log q, since ord_q(N) = sum_P f_P ord_P(G).

Local integrality lemma. The integral closure of Z_(q) in E is the intersection
of its valuation rings at P above q (localize the Dedekind ring of integers).
Equivalently all extensions of v_q give G nonnegative value. Every conjugate
then has nonnegative value in an algebraic closure of Q_q, so its elementary
symmetric functions, the rational monic minimal-polynomial coefficients, lie
in Z_(q). Conversely a root of a monic q-integral polynomial cannot have
negative value: its leading term would have uniquely smallest valuation.
This also proves the equivalence in a larger ambient field by lying over.

Norm descent. Write |N| = U product(p^n_p) over p dividing abc, so U is the
positive outside part. Subtract log(ab) + eps log(c) from log|N|/(dw).
Adding and subtracting sum (e_p-1)log(p) = log(abc/rad) gives exactly
Delta_abc + Delta_bad + log(U)/(dw). The local hypotheses make the last
two summands nonnegative. This argument works for any positive real weight.
The elementary specialization in perPrimeTwistedStepanov_iff_elementary
takes E=Q, G=abc/rad and w=1, for which both surplus terms vanish.
"""
from __future__ import annotations

import argparse
import itertools
import math
import sys
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache

sys.dont_write_bytecode = True
import mpmath as mp
import sympy as sp
import falsify_harness as harness

EPS = F(1, 20)
vp = harness.v_p_frac
mp.mp.dps = 70
mp.iv.dps = 60


@lru_cache(maxsize=8192)
def logn(n):
    return mp.log(n)


def logabs(x):
    return logn(abs(x.numerator)) - logn(x.denominator)


def real(x):
    return mp.mpf(x.numerator) / x.denominator


def strip(x, factors):
    part = math.prod(F(p)**vp(x, p) for p in factors)
    return x / part


def newton_values(poly, p):
    """Multiset of v_q(root), with embedding multiplicities, via the lower hull."""
    hull = []
    for i, coeff in enumerate(reversed(poly)):
        if not coeff:
            continue
        y = vp(coeff, p)
        while len(hull) >= 2:
            u, h = hull[-2]
            v, k = hull[-1]
            if (k-h)*(i-v) < (y-k)*(v-u):
                break
            hull.pop()
        hull.append((i, y))
    return [(F(h-k, v-u), v-u) for (u, h), (v, k) in zip(hull, hull[1:])]


def span(gens):
    group = {0}
    for gen in gens:
        group |= {x ^ gen for x in group}
    return group


def squarefree(n, primes):
    return math.prod(p for p in primes if harness.v_p_int(n, p) % 2)


class Torsion:
    """Integral radical basis indexed by bit masks, positive real square roots."""
    def __init__(self, t, primes):
        self.rad = [-1]
        self.roots = []
        for n in (t.a*t.c, t.b*t.c):
            s = squarefree(n, primes)
            for mask, v in enumerate(self.basis()):
                if v > 0 and math.isqrt(n*v)**2 == n*v:
                    u = F(math.isqrt(n*v), v)
                    if u.denominator == 1:
                        u = int(u)
                    break
            else:
                mask = 1 << len(self.rad)
                self.rad.append(s)
                u = math.isqrt(n//s)
            self.roots.append({mask: u})
        self.b = self.basis()
        self.d = len(self.b)
        assert self.d in (2, 4, 8)
        # A multiquadratic compositum ramifies exactly at the union of the
        # ramified primes of its quadratic generators (unramified base change).
        discs = [s if s % 4 == 1 else 4*s for s in self.rad]
        self.ram = {p for p in {2, *primes} if any(d % p == 0 for d in discs)}
        assert all(strip(F(abs(d)), {2, *primes}) == 1 for d in discs)

    def basis(self):
        return [math.prod(s for j, s in enumerate(self.rad) if m >> j & 1)
                for m in range(1 << len(self.rad))]

    def mul(self, x, y):
        z = defaultdict(int)
        for i, a in x.items():
            for j, b in y.items():
                z[i ^ j] += a*b*self.b[i & j]
        return {i: v for i, v in z.items() if v}

    def polynomial(self, x, den=1):
        # Minimal degree is the orbit size. Its stabilizer annihilates the
        # span of support characters. Normalized trace is the scalar term.
        n = len(span(x))
        coeff = [1]
        powers = []
        power = {0: 1}
        for j in range(1, n+1):
            power = self.mul(power, x)
            powers.append(n*power.get(0, 0))
            v = -sum(u*v for u, v in zip(reversed(coeff), powers))
            coeff.append(F(v, j))
        assert all(F(c).denominator == 1 for c in coeff)
        assert not add(power, *[scale(self.power(x, n-j), c)
                                for j, c in enumerate(coeff[1:], 1) if c])
        return tuple(F(c, den**j) for j, c in enumerate(coeff))

    def power(self, x, n):
        y = {0: 1}
        for _ in range(n):
            y = self.mul(y, x)
        return y

    def splitting(self, p):
        # Local squareclasses are (valuation parity, unit character) at odd
        # primes, and (parity, odd unit mod 8) at 2. The unique unramified
        # quadratic class is a nonsquare unit or respectively 5.
        classes = []
        for s in self.rad:
            e = harness.v_p_int(s, p)
            unit = s // p**e
            if p == 2:
                classes.append(4*(e % 2) + {1: 0, 7: 1, 5: 2, 3: 3}[unit % 8])
            else:
                classes.append(2*(e % 2) + int(pow(unit, (p-1)//2, p) != 1))
        group = span(classes)
        f = 2 if (2 if p == 2 else 1) in group else 1
        e = len(group)//f
        assert (e > 1) == (p in self.ram)
        return e, f, self.d//len(group)


def add(*terms):
    z = defaultdict(int)
    for term in terms:
        for i, v in term.items():
            z[i] += v
    return {i: v for i, v in z.items() if v}


def scale(x, k):
    return {i: k*v for i, v in x.items() if k*v}


def scaled_poly(poly, k):
    return tuple(c*k**j for j, c in enumerate(poly))


def norm(poly, d):
    n = len(poly)-1
    assert poly[0] == 1 and poly[-1] and d % n == 0
    return F((-1)**n * poly[-1])**(d//n)


def integral_outside(poly, factors):
    den = math.lcm(*(c.denominator for c in poly))
    outside = int(strip(F(den), factors))
    return outside  # every prime divisor, and only those, has a nonintegral place


def torsion_witnesses(t, field):
    a, b, c = t.a, t.b, t.c
    A, B = field.roots                    # sqrt(ac), sqrt(bc)
    mul, poly = field.mul, field.polynomial
    I, C = {1: 1}, {0: c}
    # c*x_lambda^+ = a + i sqrt(ab)
    L = add({0: a}, scale(mul(I, mul(A, B)), F(1, c)))
    U = add(C, B)
    a1 = poly(add({0: c+b}, scale(B, -2)), a)
    if len(a1) == 3:
        assert a1 == (1, F(-2*(c+b), a), 1)  # conjugation inverts G
    single = add(C, scale(B, -1))
    single_poly = poly(single)
    a2 = poly(mul(single, add(C, scale(A, -1))))
    expected = 1
    for n, partner in ((a*c, b), (b*c, a)):
        s = math.isqrt(n)
        expected *= ((c-s)**field.d if s*s == n else (c*partner)**(field.d//2))
    assert norm(a2, field.d) == expected
    a3 = poly(mul(add(U, scale(A, -1)), add(L, scale(A, -1))))
    # 2-isogenous modular invariant quotient over Q(sqrt(bc)) subset E:
    # lam' = ((1-v)/(1+v))^2, G_A4 = (lam'(1-lam')/(1-lam'+lam'^2))^2
    # = (4*sqrt(bc)*(c - sqrt(bc))^2 / (c*(16*b*c + a^2)))^2.
    a4_num = mul(scale(B, 4), field.power(single, 2))
    a4 = poly(mul(a4_num, a4_num), (c*(16*b*c+a*a))**2)
    assert abs(norm(a4, field.d)) == F(16*a*a*b*c, (16*b*c+a*a)**2)**field.d
    yield 'A1', 1, a1, None
    yield 'A2.single', 1, single_poly, None
    yield 'A2', 1, a2, None
    yield 'A3', 1, scaled_poly(a3, F(1, c*c)), None
    yield 'A3.clear', 1, a3, None
    yield 'A4.weber2', 1, a4, None

    # In the common algebraic frame the basis polynomials are
    # z^j(z-1)^(n-j), j=0..n. The basis change from monomials is unimodular.
    # Evaluation at h=n+1 points has det(M^t M)=Vandermonde(points)^2.
    lam = F(a, c)
    points = [A, U, L, scale(A, -1)]
    gram = {0: 1}
    for h in range(2, 5):
        for pt in points[:h-1]:
            diff = add(points[h-1], scale(pt, -1))
            gram = mul(gram, mul(diff, diff))
        cleared = poly(gram)
        raw = scaled_poly(cleared, F(1, c**(h*(h-1))))
        for m in {2: (4,), 3: (2, 5), 4: (3, 6)}[h]:
            scales = masses(lam, m, m-3) if m >= 4 else None
            shift = None if scales is None else sum(scales)
            yield f'B2.m{m}', 2, raw, shift
            yield f'B2.m{m}.clear', 2, cleared, shift


def det(mat):
    if len(mat) == 1:
        return mat[0][0]
    return sum((-1)**j * x * det([r[:j]+r[j+1:] for r in mat[1:]])
               for j, x in enumerate(mat[0]))


def masses(lam, m, n):
    """Exact scale is [pi prod Gamma(1-r/m)/Gamma(r/m)
    * lambda^(-2(1-r3/m)) (1-lambda)^(-2(1-r1/m))]^(-m/2).
    Return its logarithm for each basis section. Full-log sections have a
    pole of order m at lambda and infinite mass.
    """
    if m < 4:
        return None
    result = []
    for j in range(n+1):
        r = (m-1-j, m-1, m-1-(n-j))
        assert sum(r) == 2*m
        mass = harness.pluriform_mass_integral_3pt(float(lam), *r, m)
        value = (mp.log(mp.pi) + sum(mp.loggamma(1-mp.mpf(i)/m)
                                     - mp.loggamma(mp.mpf(i)/m) for i in r)
                 - 2*((m-r[2])*logabs(lam)+(m-r[0])*logabs(1-lam))/m)
        assert abs(math.log(mass)-value) < 1e-12
        result.append(-m*value/2)
    return result


def mass_formula(m, n, j):
    # The rational powers of the mark distances become integers on taking
    # M^(-m/2). This string is an exact expression, including the gamma factors.
    r = (m-1-j, m-1, m-1-(n-j))
    factors = '*'.join(f'Gamma({F(m-i, m)})/Gamma({F(i, m)})' for i in r)
    return f'lambda^{m-r[2]}*(1-lambda)^{m-r[0]}*(pi*{factors})^(-{F(m, 2)})'


def cubic_witnesses(t):
    lam = F(t.a, t.c)
    X = sp.Symbol('X')
    fiber = sp.Poly(2*X**3-3*X**2+lam, X)
    assert fiber.is_irreducible and fiber.discriminant() == 108*lam*(1-lam)
    # Nonmonic discriminant 108 lambda(1-lambda); the integral generator
    # 2c*t has polynomial X^3-3c X^2+4ac^2. Its discriminant bounds ramification.
    model = sp.Poly(X**3-3*t.c*X**2+4*t.a*t.c**2, X)
    assert model.discriminant() == 432*t.a*t.b*t.c**4
    assert strip(F(432*t.a*t.b*t.c**4), {2, 3, *harness.prime_factorization(t.a*t.b*t.c)}) == 1
    tr = [F(3), F(3, 2), F(9, 4)]
    for k in range(3, 13):
        tr.append((3*tr[k-1]-lam*tr[k-3])/2)
    for m in (2, 3, 4, 5, 6):
        n = m if m < 4 else m-3
        scales = masses(lam, m, n)
        # At one real fiber point the last basis section evaluates to t^n.
        # Its 1x1 Gram is t^(2n), with weight two for the square. Trace
        # variance excludes a rational specialization in the cubic root field.
        k = 2*n
        assert 3*tr[2*k] > tr[k]**2
        poly = (F(1), -tr[k], (tr[k]**2-tr[2*k])/2, -(-lam/2)**k)
        yield f'B1.point.m{m}', 2, poly, None if scales is None else scales[n]

        # All three Belyi points are real and distinct. Trace gives precisely
        # A^t A for the entire orbit. The pseudo-determinant is the sum of the
        # maximal principal minors; for four columns det(A^t A) is exactly 0.
        gram = [[sum((-1)**(2*n-i-j-k)*math.comb(2*n-i-j, k)*tr[i+j+k]
                     for k in range(2*n-i-j+1)) for j in range(n+1)]
                for i in range(n+1)]
        rank = min(n+1, 3)
        pieces = [(cols, det([[gram[i][j] for j in cols] for i in cols]))
                  for cols in itertools.combinations(range(n+1), rank)]
        value = sum(v for _, v in pieces)
        assert value > 0 and det(gram) == (value if rank == n+1 else 0)
        if n == 2:
            assert value == F(27, 4)*lam*(1-lam)
        shift = None
        if scales is not None:
            rescaled = sum(real(v)*mp.exp(2*sum(scales[i] for i in cols)) for cols, v in pieces)
            shift = (mp.log(rescaled)-logabs(value))/2  # divide by Gram weight
        yield f'B1.orbit.m{m}', 2, (F(1), -value), shift

    # Full m=4 HasUnitMass-admissible basis Bergman kernel at a Belyi point:
    # s_0(t)^2 + s_1(t)^2 = (t-1)^2 + t^2 = 2t^2 - 2t + 1 in E = Q(t).
    # Exact monic minimal polynomial from Res_X(2X^3-3X^2+lam, Y-(2X^2-2X+1)):
    # Y^3 - (9/2)Y^2 + 6Y - (4*lam^2 - 4*lam + 5)/2.
    berg_poly = (F(1), F(-9, 2), F(6), -(4*lam*lam-4*lam+5)/2)
    scales4 = masses(lam, 4, 1)
    roots_belyi = sorted(mp.polyroots([mp.mpf(2), mp.mpf(-3), mp.mpf(0), real(lam)]), key=lambda z: z.real)
    assert all(abs(r.imag) < mp.mpf('1e-40') for r in roots_belyi)
    berg_raw = sum(mp.log((r.real-1)**2 + r.real**2) for r in roots_belyi) / 6
    assert abs(berg_raw - logabs((4*lam*lam-4*lam+5)/2)/6) < mp.mpf('1e-12')
    c0_sq, c1_sq = mp.exp(2*scales4[0]), mp.exp(2*scales4[1])
    berg_um = sum(mp.log(c0_sq*(r.real-1)**2 + c1_sq*r.real**2) for r in roots_belyi) / 6
    yield 'B1.bergman.m4', 2, berg_poly, berg_um - berg_raw


def tate_factors(t, factors):
    # In Q (hence in E) L=((1+x)^p-1)/x, Gp=x/L^2, Rp=G*(L^2/x).
    # Store this exact factored expression even for primes with huge exponents.
    h = t.a*t.a-t.a*t.c+t.c*t.c
    x = F((t.a*t.b*t.c)**2, 256*h**3)
    result = {}
    for p, inv in harness.frey_local_invariants(t).items():
        n = inv.v_p_q
        if n is None:
            result[p] = None
            continue
        assert vp(x, p) == n and n >= 2 and inv.f_p == 1
        mod = p**(n+2)
        residue = x.numerator * pow(x.denominator, -1, mod) % mod
        term = (pow(1+residue, p, mod)-1) % mod
        assert harness.v_p_int(term, p) == n+1
        if p <= 13:
            L = ((1+x)**p-1)/x
            assert (x/L**2)*(L**2/x) == 1 and vp(x/L**2, p) == n-2
        result[p] = n-2
    assert result.keys() == factors.keys()
    return result


@dataclass
class Row:
    name: str
    d: int
    n: int
    w: int
    margins: dict
    outside_den: int
    arch: object
    slack: object
    arch_fail: bool
    detail: str


def decomposition(t, factors, arch, margins, outside):
    rad = math.prod(factors)
    base = (1-real(EPS))*logn(t.c)-logn(rad)
    bad = sum(real(margins[p])*logn(p) for p in factors)
    budget = logn(t.a*t.b)+real(EPS)*logn(t.c)
    slack = arch-budget
    assert abs(slack-(base+bad+outside)) < mp.mpf('1e-12')
    if all(v >= 0 for v in margins.values()) and outside >= 0:
        assert slack >= base-mp.mpf('1e-12')
    return slack, base, bad


def rational_row(t, factors, name, w, poly, d, field, tate, shift, full):
    N = norm(poly, d)
    mag = abs(N)
    dw = d*w
    vals = {p: vp(mag, p) for p in factors}
    inside = math.prod(F(p)**v for p, v in vals.items())
    U = mag/inside
    assert all(vp(U, p) == 0 for p in factors)
    W = t.a*t.b*t.c//math.prod(factors)
    # Exponentiate the identity after clearing 20dw from every denominator.
    # The c^(1-eps) and c^(-eps) factors cancel to c; the common power
    # 20 is unnecessary after cancellation.
    surplus = math.prod(F(p)**(vals[p]-dw*(e-1)) for p, e in factors.items())
    assert mag == W**dw * surplus * U and mag == inside*U
    assert mag/F(t.a*t.b)**dw == F(t.c, math.prod(factors))**dw * surplus * U
    margins = {p: F(v, dw)-(factors[p]-1) for p, v in vals.items()}
    den = integral_outside(poly, factors)
    if den == 1:
        assert U.denominator == 1
    arch = logabs(mag)/dw
    outside = logabs(U)/dw
    slack, base, bad = decomposition(t, factors, arch, margins, outside)
    assert abs(logabs(mag)-(logabs(U)+sum(v*logn(p) for p, v in vals.items()))) < 1e-12
    arch_fail = mag**20 > F(t.a*t.b)**(20*dw)*t.c**dw
    assert arch_fail == (slack > 0)
    notes = []
    for p, v in vals.items():
        # Charge Rp at equality: budget/log(p)=-ord_p N(Rp). Frobenius
        # then holds exactly when the combined C1-p margin is nonnegative.
        gp = tate[p] if tate[p] is not None else 0
        ratio = v-d*gp
        assert (d*gp >= dw*(factors[p]-1)-ratio) == (margins[p] >= 0)
        local = ''
        if field:
            e, f, g = field.splitting(p)
            orders = []
            for slope, count in newton_values(poly, p):
                ord_P = e*slope
                count = F(count*d, (len(poly)-1)*e*f)
                assert ord_P.denominator == count.denominator == 1
                orders.append((int(ord_P), int(count)))
            assert sum(n for _, n in orders) == g
            assert f*sum(o*n for o, n in orders) == v
            if full:
                local = f',e/f={e}/{f},ordP*count={orders}'
        if full:
            notes.append(f'{p}[vN={v},margin={margins[p]},vGp={d*gp},vR={ratio}{local}]')
    detail = ''
    if full:
        detail = (f'monic(desc)={",".join(map(str, poly))} N={N} outside={U} '
                  f'outsideDen={den} Dabc/bad/out={fmt(base)}/{fmt(bad)}/{fmt(outside)} '
                  + ' '.join(notes))
        if name.startswith(('B1', 'B2')):
            detail += (' unitMassArch=divergent' if shift is None else
                       f' unitMassArch={fmt(arch+shift)} logMassScale/w={fmt(shift)}')
    return Row(name, d, len(poly)-1, w, margins, den, arch, slack, arch_fail, detail)


@dataclass
class Jet:
    p: int
    h: int
    small: int | None
    vals: dict
    log_size: object
    degree: int
    root: int | None
    proof: str


def jet_residue(a, b, p, h, modulus):
    # Work modulo p*modulus before exact division, including at q=p.
    m = p*modulus
    r = a*b*(pow(b, h, m)-pow(a, h, m)) % m
    assert r % p == 0
    return r//p


def jet(t, p, factors):
    a, b, c = t.a, t.b, t.c
    assert 0 < a < b
    h = 2 if p == 2 and c % 2 == 0 else p-1
    vals = {}
    for q in factors:
        v = harness.v_p_int(a*b, q)-int(q == p)
        if c % q == 0:
            if q == 2:
                v += harness.v_p_int(b-a, 2)
                if h % 2 == 0:
                    v += factors[2]+harness.v_p_int(h, 2)-1
            elif h % 2 == 0:
                v += factors[q]+harness.v_p_int(h, q)
        assert v >= 0
        residue = jet_residue(a, b, p, h, q**(v+1))
        assert residue and residue % q**v == 0
        vals[q] = v
    assert vals[p] >= factors[p]-1
    value = None
    if h*b.bit_length() <= 32000:
        value, remainder = divmod(a*b*(b**h-a**h), p)
        assert not remainder and all(vp(value, q) == v for q, v in vals.items())
    size = logn(a*b)-logn(p)+h*logn(b)+mp.log1p(-mp.exp(h*(logn(a)-logn(b))))
    if value is not None:
        assert abs(logn(value)-size) < 1e-12

    # X^p-W is irreducible for prime p unless W is a pth power (binomial
    # irreducibility). Certify via valuations, an exact root, or a finite field.
    for q, v in vals.items():
        if v % p:
            return Jet(p, h, value, vals, size, p, None, f'v_{q}={v}')
    if value is not None:
        root, exact = sp.integer_nthroot(value, p)
        return Jet(p, h, value, vals, size, 1 if exact else p,
                   int(root) if exact else None, 'integer_nthroot')
    for k in range(2, 10002, 2):
        ell = k*p+1
        assert ell < 2**64  # deterministic primality range
        if sp.isprime(ell):
            u = jet_residue(a, b, p, h, ell)
            if u and pow(u, k, ell) != 1:
                return Jet(p, h, None, vals, size, p, None, f'nonpower mod {ell}')
    raise ArithmeticError(f'no radical degree certificate found for p={p}')


def certified_arch(t, jets, weights):
    """Outward-rounded interval proves the exact sign of the power comparison."""
    iv = mp.iv
    bound = iv.log(iv.mpf(t.a*t.b))+iv.log(iv.mpf(t.c))/20
    total = iv.mpf(0)
    for j, weight in zip(jets, weights):
        # b^h-a^h lies in [b^h(1-a/b), b^h]. The tighter interval below
        # uses the full power without constructing its exponential-size integer.
        ratio = iv.mpf(t.a)/t.b
        value = (iv.log(iv.mpf(t.a*t.b)/j.p)+j.h*iv.log(iv.mpf(t.b))
                 + iv.log(1-ratio**j.h))
        total += value*weight.numerator/weight.denominator
    delta = total-bound
    assert delta.a > 0 or delta.b < 0
    return bool(delta.a > 0)


def jet_rows(t, factors, full):
    jets = [jet(t, p, factors) for p in factors]
    for tame, name in ((False, 'C1.product'), (True, 'C2.roots')):
        weights = [F(1, j.p if tame else 1) for j in jets]
        # Distinct prime radical degrees are coprime. Their product both
        # divides and bounds the compositum degree. G generates it: G^(d/p)
        # isolates the pth radical to a power coprime to p, up to a rational.
        d = math.prod(j.degree for j in jets) if tame else 1
        assert not tame or d > 1
        # Positive real roots fix signs. For a trivial radical insert its exact
        # rational root. Then G^d=T is rational, m_G=X^d-T, N=(-1)^(d+1)T.
        terms = [(j.root, d) if tame and j.degree == 1 else
                 (j.small, int(d*w)) for j, w in zip(jets, weights)]
        assert all((d*w).denominator == 1 or (tame and j.degree == 1)
                   for j, w in zip(jets, weights))
        arch = sum(real(w)*j.log_size for j, w in zip(jets, weights))
        signed = (-1)**(d+1)
        explicit = None
        if all(v is not None for v, _ in terms) and sum(v.bit_length()*e for v, e in terms) < 32000:
            explicit = F(signed*math.prod(v**e for v, e in terms))
            assert abs(logabs(explicit)/d-arch) < 1e-12
        # Primitive integral minimal polynomial X^d-T gives integrality at
        # every ideal, including when no decimal expansion of T is feasible.
        assert all(exp >= 1 for _, exp in terms)
        avg = {p: sum(w*j.vals[p] for j, w in zip(jets, weights)) for p in factors}
        margins = {p: v-(factors[p]-1) for p, v in avg.items()}
        assert all((d*v).denominator == 1 for v in avg.values())
        # Represent U_j by the exact integer W_j / product(q^v_q(W_j)).
        # Modular residues above certify each division and coprimality, even
        # when the quotient has trillions of digits. In the free multiplicative
        # expression on the q and U_j, check the slack identity coefficientwise.
        outside = mp.mpf(0)
        for j, w in zip(jets, weights):
            part = math.prod(q**v for q, v in j.vals.items())
            log_u = j.log_size-logn(part)
            if j.small is not None:
                u, rem = divmod(j.small, part)
                assert rem == 0 and math.gcd(u, t.a*t.b*t.c) == 1
                log_u = logn(u)
            outside += real(w)*log_u
        # Independently build the divisor of |N| from its sparse constant
        # term. One formal generator U_j for each outside cofactor suffices
        # even if different U_j share primes: evaluation is multiplicative.
        # For a rational radical U_root^p=U_j, hence divide by p.
        norm_divisor = {}
        for j, (_, exp) in zip(jets, terms):
            power = F(exp, j.p if tame and j.degree == 1 else 1)
            norm_divisor['U', j.p] = power
            for q, v in j.vals.items():
                norm_divisor[q] = norm_divisor.get(q, 0)+power*v
        finite_divisor = {q: -d*v for q, v in avg.items()}
        finite_divisor.update({('U', j.p): -d*w for j, w in zip(jets, weights)})
        assert all(value+finite_divisor[key] == 0 for key, value in norm_divisor.items())
        ratio_budget = {}
        for p, e in factors.items():
            left = norm_divisor[p]/d-vp(t.a*t.b, p)-EPS*vp(t.c, p)
            right = (1-EPS)*vp(t.c, p)-1+margins[p]
            assert left == right
            if explicit is not None:
                assert vp(explicit, p) == d*avg[p]
        for j, w in zip(jets, weights):
            # Gp is this diagonal radical (or integer jet), Rp the product
            # of all other factors. Budget uses units of log(p).
            p = j.p
            local = d*w*j.vals[p]
            ratio = d*avg[p]-local
            assert local.denominator == ratio.denominator == 1
            assert (local >= d*(factors[p]-1)-ratio) == (margins[p] >= 0)
            ratio_budget[p] = (local, ratio)
            assert norm_divisor['U', p]/d == w  # outside exponent on both sides
        finite = -d*(outside+sum(real(v)*logn(p) for p, v in avg.items()))
        assert abs(d*arch+finite) < mp.mpf('1e-12')
        slack, base, bad = decomposition(t, factors, arch, margins, outside)
        arch_fail = certified_arch(t, jets, weights)
        assert arch_fail == (slack > 0)
        if explicit is not None:
            assert arch_fail == (abs(explicit)**20 > (t.a*t.b)**(20*d)*t.c**d)
        if not tame:
            assert min(margins.values()) >= 0
        detail = ''
        if full:
            recipe = '*'.join((str(j.root) if tame and j.degree == 1 else f'W{j.p}')
                              + f'^{exp}' for j, (_, exp) in zip(jets, terms))
            detail = (f'monic=X^{d}-T T={recipe} N=({signed})T outsideDen=1 '
                      f'Dabc/bad/out={fmt(base)}/{fmt(bad)}/{fmt(outside)} '
                      + ' '.join(f'{p}[vN={d*avg[p]},margin={margins[p]},vGp/vR={ratio_budget[p][0]}/{ratio_budget[p][1]}]' for p in factors))
            if tame:
                detail += ' radical degrees: ' + ', '.join(
                    f'{j.p}={j.degree} ({j.proof}, diagonal v={j.vals[j.p]})' for j in jets)
        yield Row(name, d, d, 1, margins, 1, arch, slack, arch_fail, detail)


def fmt(x):
    return mp.nstr(x, 12)


def corpus():
    triples = []
    seen = set()
    duplicates = []
    for t in harness.CURATED_ABC_TRIPLES+harness.family_mersenne()+harness.family_fermat_base3():
        key = (t.a, t.b, t.c)
        if key in seen:
            duplicates.append(t)
        else:
            seen.add(key)
            triples.append(t)
    assert len(triples) == 27
    assert duplicates == harness.family_fermat_base3((1,))
    assert next(t.name for t in triples if (t.a, t.b, t.c) == (1, 8, 9)) == 'Classic 1+8=9'
    return triples


def regressions():
    # (2+i)/(2-i)=(3+4i)/5, at the two primes above 5: -1,+1.
    # On the triple 1+8=9 this is an outside split prime with norm 1.
    poly = (F(1), F(-6, 5), F(1))
    assert norm(poly, 2) == 1 and integral_outside(poly, (2, 3)) == 5
    assert sorted(newton_values(poly, 5)) == [(F(-1), 1), (F(1), 1)]
    assert integral_outside(poly, (2, 3, 5)) == 1
    assert newton_values((F(1), F(0), F(-2)), 2) == [(F(1, 2), 2)]

    # Independent algebraic checks of the 4-torsion coordinates and Gram
    # pairing, using a small full-degree specialization and a different engine.
    t = harness.AbcTriple('degree-eight regression', 2, 3, 5)
    field = Torsion(t, (2, 3, 5))
    assert field.d == 8
    candidates = {name: poly for name, _, poly, _ in torsion_witnesses(t, field)}
    lam = sp.Rational(t.a, t.c)
    r, s = sp.sqrt(lam), sp.sqrt(1-lam)
    points = (r, 1+s, lam+sp.I*r*s)
    X = sp.Symbol('X')
    def independent_polynomial(g):
        return tuple(F(c) for c in sp.Poly(sp.minimal_polynomial(g, X), X).monic().all_coeffs())
    assert independent_polynomial((1-s)/(1+s)) == candidates['A1']
    diff = (points[1]-r)*(points[2]-r)
    assert independent_polynomial(diff) == candidates['A3']
    lam_p = ((1-s)/(1+s))**2
    weber2 = (lam_p*(1-lam_p)/(1-lam_p+lam_p**2))**2
    assert independent_polynomial(weber2) == candidates['A4.weber2']
    ev = sp.Matrix([[p**j*(p-1)**(2-j) for j in range(3)] for p in points])
    # det(A^t A)=det(A)^2, avoiding expression swell in the Gram entries.
    assert independent_polynomial(ev.det().expand()**2) == candidates['B2.m2']
    # Independent SymPy resultant check for B1.bergman.m4
    Y = sp.Symbol('Y')
    res = sp.Poly(sp.resultant(2*X**3-3*X**2+lam, Y-(2*X**2-2*X+1), X), Y).monic()
    cubic_cands = {name: poly for name, _, poly, _ in cubic_witnesses(t)}
    assert tuple(F(c) for c in res.all_coeffs()) == cubic_cands['B1.bergman.m4']


def mersenne_slope(name):
    """Exact even-family limit S/log(c) for A/B; a liminf bound for C.

    Write u=1/sqrt(c). The four real/imaginary sign combinations have
    B/c=+/-sqrt(1-u^2), U/c=1+B/c, L/c=u^2+i*u*B/c. For raw A3 the
    two differences have mean orders 1/2 and 1 at u=0. For B2 the mean
    orders of the new Vandermonde factors at points two, three and four
    are respectively 1/2, 3/2 and 5/2. Squaring cancels the Gram weight.
    Each unit of order in u contributes -1/2 to the log(c) slope.
    For B1 two cubic roots coalesce simply in u while the third tends to
    3/2. The rank-two Gram has a nonzero limit. For rank three, all maximal
    minors contain the colliding difference; some have order exactly one
    since the basis spans 1,z,z^2. Their real squares cannot cancel.
    """
    budget = 1+EPS
    if name == 'A1':
        return -budget
    if name == 'A2.single':
        return F(1, 2)-budget
    if name == 'A2':
        return F(3, 2)-budget
    if name.startswith('A3'):
        return -F(3, 4)-budget+2*name.endswith('.clear')
    if name == 'A4.weber2':
        return -2-budget
    if name == 'B1.bergman.m4':
        return -budget
    if name.startswith('C'):
        # W2=b*c*(c-2)/2. Every other factor is a positive integer.
        return (3 if name.startswith('C1') else F(3, 2))-budget
    m = int(name.split('.m')[1][0])
    n = m if m < 4 else m-3
    if name.startswith('B1.point'):
        return -F(n, 3)-budget
    if name.startswith('B1.orbit'):
        return -F(n >= 2, 2)-budget
    order = F(n*n, 2)
    return -order/2-budget+(n*(n+1)//2)*name.endswith('.clear')


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--full', action='store_true', help='print every triple, polynomial and local audit')
    full = parser.parse_args().full
    regressions()
    triples = corpus()
    stress = harness.family_mersenne(range(4, 61, 2))
    results = {}
    for t in dict.fromkeys(triples+stress):
        t.verify()
        factors = dict(sorted(harness.prime_factorization(t.a*t.b*t.c).items()))
        assert math.prod(p**v for p, v in factors.items()) == t.a*t.b*t.c
        field = Torsion(t, factors)
        tate = tate_factors(t, factors)
        # Lean's elementary specialization attains both finite budgets exactly.
        baseline = t.a*t.b*t.c//math.prod(factors)
        control = rational_row(t, factors, 'elementary', 1, (F(1), F(-baseline)),
                               1, None, dict.fromkeys(factors), None, False)
        assert control.outside_den == 1 and all(v == 0 for v in control.margins.values())
        rows = {}
        for name, w, poly, shift in torsion_witnesses(t, field):
            rows[name] = rational_row(t, factors, name, w, poly, field.d, field, tate, shift, full)
        for name, w, poly, shift in cubic_witnesses(t):
            rows[name] = rational_row(t, factors, name, w, poly, 3, None, tate, shift, full)
        for row in jet_rows(t, factors, full):
            rows[row.name] = row
        assert len(rows) == 29 and rows['A1'].n == 2 and rows['A1'].arch == 0
        assert all(row.n >= 2 for name, row in rows.items()
                   if not name.startswith(('B1.orbit', 'C1.product')))
        if t in stress:
            k = t.c.bit_length()-1
            root = 1 << (k//2)
            # sqrt(ac)=sqrt(c) is rational. This change of orbit affects
            # the slope even for arbitrarily large even k.
            expected = logn(t.c-root)+logn(t.c)/2-logn(t.b)-real(EPS)*logn(t.c)
            assert abs(rows['A2'].slack-expected) < 1e-12
        results[t] = rows
        if full:
            print(f'\n{t.name}  (a,b,c)=({t.a},{t.b},{t.c})  torsion ramified={sorted(field.ram)}')
            print('witness | d | deg G | w | arch/(dw) | S | exact audit')
            for m in (4, 5, 6):
                print(f'B1.m{m} unit-mass column scales in basis order: '
                      + ', '.join(mass_formula(m, m-3, j) for j in range(m-2)))
            for row in rows.values():
                print(f'{row.name} | {row.d} | {row.n} | {row.w} | {fmt(row.arch)} | '
                      f'{fmt(row.slack)} | {row.detail}')
    print(f'Corpus: 27 distinct (Classic 1+8=9 duplicates base-3 k=1). '
          f'Stress: 29 even k=4..60. Union: {len(results)} triples.')
    print('eps=1/20, K=1. Failures: C1-p counts (triple,p); int and inf count triples.')
    print('K1c columns: even-family S at k=4,30,60 and secant (S60-S30)/(30 log 2).')
    print('Last column is the analytic S/log(c) limit (lower bound for C). Positive forces K1c failure.')
    print('witness | w | corpus p/int/inf | stress p/int/inf | deg G (union) | d (union) | S4 | S30 | S60 | secant | limit')
    for name in results[triples[0]]:
        def failures(group):
            rows = [results[t][name] for t in group]
            return '/'.join(map(str, (sum(v < 0 for r in rows for v in r.margins.values()),
                                      sum(r.outside_den != 1 for r in rows),
                                      sum(r.arch_fail for r in rows))))
        all_rows = [rows[name] for rows in results.values()]
        samples = [results[stress[i]][name].slack for i in (0, 13, 28)]
        slope = (samples[2]-samples[1])/(30*logn(2))
        limit = mersenne_slope(name)
        if name.startswith('C'):
            # Exact lower witness for the finite sample's positive slack.
            for t in stress:
                w2 = t.b*t.c*(t.c-2)//2
                assert (w2 if name.startswith('C2') else w2*w2)**10 > t.b**20*t.c
            label = f'>={limit}'
        else:
            assert abs(slope-real(limit)) < mp.mpf('0.00001')
            label = str(limit)
        def degrees(values):
            ds = sorted(set(values))
            return ','.join(map(str, ds)) if len(ds) <= 4 else f'{ds[0]}..{ds[-1]}'
        print(f'{name:18} | {all_rows[0].w} | {failures(triples)} | {failures(stress)} | '
              f'{degrees(r.n for r in all_rows)} | {degrees(r.d for r in all_rows)} | '
              + ' | '.join(map(fmt, [*samples, slope])) + ' | ' + label)
    assert max(r['A3'].n for r in results.values()) == 8
    assert all(r['A4.weber2'].outside_den > 1 and not r['A4.weber2'].arch_fail
               and all(v >= 0 for v in r['A4.weber2'].margins.values())
               for r in results.values())
    assert all(r['B2.m6.clear'].outside_den == 1 and r['B2.m6.clear'].arch_fail
               and all(v >= 0 for v in r['B2.m6.clear'].margins.values())
               for r in results.values())
    assert any(v < 0 for r in results.values() for v in r['C2.roots'].margins.values())
    print('For the local columns x=1/j=(abc)^2/(256*(a^2-ac+c^2)^3), L=((1+x)^p-1)/x. '
          'vGp and vR denote norm valuations; the ratio budget is -vR*log(p).')
    print('K-SS: all algebraic rows use one G at every place. A/B use Gp=x/L^2 at '
          'multiplicative primes, Gp=1 elsewhere. C splits off its diagonal jet or radical.')
    print('A1 conjugates (c+b +/- 2 sqrt(bc))/a are reciprocals; all grouped local '
          'and archimedean sums vanish. A2 even-family slack/log(c) tends to 9/20.')
    print('A2 norm with both irrational roots is (abc^2)^(d/2). Each rational '
          'square-root specialization contributes its actual factor to the power d.')
    print('B2 uses the algebraic bilinear evaluation Gram in the displayed frame. '
          'Its determinant is the squared Vandermonde; equal dimensions give equal witnesses.')
    print('B1.orbit uses det(A^t A) at full column rank. For m=3,6 its determinant '
          'is zero; the reported nonzero witness is the product of its three nonzero eigenvalues.')
    print('Unit-mass scales are archimedean comparisons. Multiplying by a global '
          'algebraic scalar also changes the finite factors by its norm.')
    print('A purely archimedean transcendental scale does not define an element of a number field.')
    print('W_p=ab*(b^h-a^h)/p, h=p-1 except h=2 at p=2 dividing c. '
          'The integer product and the radical product use w=1.')
    print('All exact local, product-formula and slack-decomposition assertions passed.')


if __name__ == '__main__':
    main()
