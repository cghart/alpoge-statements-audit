#!/usr/bin/env python3
"""
Phase 2 Falsification & Numerical Verification Harness
======================================================
Fast (<1s) numerical counterexample and sanity-check suite aligned with the
Lean 4 statements in `StatementsOnly/`:
  (a) Extremal abc triples & Szpiro/Frey-Hellegouarch elliptic curves
      (`StatementsOnly/AbcInequalityRationals.lean`)
  (b) Extremal rational approximations to algebraic numbers via continued fractions
      (`StatementsOnly/EffectiveRoth.lean`)
  (c) Genus-0 separating-disc surrogate, pluriform mass (`HasUnitMass`),
      p-adic integrality (`IsIntegralForm`), and `PolarFormsLe` evaluators over Q
      (`StatementsOnly/SharpMordellConjecture.lean`)
  (d) Dedekind zeta, Dirichlet L-function, and S_3 Artin L-function evaluators
      for Q(i), Q(sqrt(-3)), Q(sqrt(5)), and Q(cbrt(2))
      (`StatementsOnly/ExtendedRiemannHypothesis.lean`)

Usage:
  python3 Research/falsify_harness.py          # run full self-test & baseline report
  python3 Research/falsify_harness.py --quiet  # run assertions only
"""

from __future__ import annotations

import argparse
import cmath
import math
import sys
import time
from dataclasses import dataclass
from fractions import Fraction
from typing import Callable, Dict, Iterable, List, Optional, Sequence, Tuple

try:
    import mpmath as mp  # type: ignore
    HAS_MPMATH = True
except ImportError:
    mp = None
    HAS_MPMATH = False

try:
    import numpy as np  # type: ignore
    HAS_NUMPY = True
except ImportError:
    np = None
    HAS_NUMPY = False

try:
    import sympy  # type: ignore
    HAS_SYMPY = True
except ImportError:
    sympy = None
    HAS_SYMPY = False


# =============================================================================
# Core Arithmetic Utilities
# =============================================================================

def prime_factorization(n: int) -> Dict[int, int]:
    """Return prime factorization {p: e} for positive integer n."""
    if n <= 0:
        raise ValueError(f"Expected positive integer, got {n}")
    if n == 1:
        return {}
    if HAS_SYMPY and n > 10**12:
        return {int(p): int(e) for p, e in sympy.factorint(n).items()}
    factors: Dict[int, int] = {}
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            factors[d] = e
        d = 3 if d == 2 else d + 2
        if d > 100000 and n > 1 and HAS_SYMPY:
            for p, e in sympy.factorint(n).items():
                factors[int(p)] = factors.get(int(p), 0) + int(e)
            return factors
    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    return factors


def natural_radical(m: int) -> int:
    """AbcStatement.naturalRadical m = prod_{p | m} p."""
    if m <= 0:
        raise ValueError("natural_radical requires positive integer")
    rad = 1
    for p in prime_factorization(m):
        rad *= p
    return rad


def v_p_int(n: int, p: int) -> int:
    """p-adic valuation of nonzero integer n."""
    if n == 0:
        raise ValueError("v_p(0) is infinite")
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def v_p_frac(x: Fraction, p: int) -> int:
    """p-adic valuation of nonzero Fraction x."""
    if x == 0:
        raise ValueError("v_p(0) is infinite")
    return v_p_int(x.numerator, p) - v_p_int(x.denominator, p)


def padic_abs(x: Fraction, p: int) -> float:
    """Normalized p-adic absolute value |x|_p = p^{-v_p(x)}."""
    if x == 0:
        return 0.0
    return float(p) ** (-v_p_frac(x, p))


# =============================================================================
# (a) Curated Extremal abc Triples & Szpiro Elliptic Curves
# =============================================================================

@dataclass(frozen=True)
class AbcTriple:
    name: str
    a: int
    b: int
    c: int

    def verify(self) -> None:
        assert self.a > 0 and self.b > 0, f"{self.name}: non-positive a,b"
        assert self.a + self.b == self.c, f"{self.name}: a + b != c"
        assert math.gcd(self.a, self.b) == 1, f"{self.name}: gcd(a,b) != 1"

    @property
    def rad(self) -> int:
        return natural_radical(self.a * self.b * self.c)

    @property
    def log_c(self) -> float:
        return math.log(self.c)

    @property
    def log_rad(self) -> float:
        return math.log(self.rad)

    @property
    def quality(self) -> float:
        """abc quality q(a,b,c) = log(c) / log(rad(abc))."""
        return self.log_c / self.log_rad

    @property
    def excess(self) -> float:
        return self.quality - 1.0

    def min_K(self, eps: float) -> float:
        """Minimal K such that c <= K * rad(abc)^(1 + eps)."""
        return math.exp(self.log_c - (1.0 + eps) * self.log_rad)


CURATED_ABC_TRIPLES: List[AbcTriple] = [
    AbcTriple("Reyssat (1987)", 2, 3**10 * 109, 23**5),
    AbcTriple("De Weger (1987)", 11**2, 3**2 * 5**6 * 7**3, 2**21 * 23),
    AbcTriple("Browkin-Brzezinski / Nitaj", 13 * 19**6, 2**30 * 5, 3**13 * 11**2 * 31),
    AbcTriple("Nitaj (1993a)", 19 * 1307, 7 * 29**2 * 31**8, 2**8 * 3**22 * 5**4),
    AbcTriple("Nitaj (1993b)", 283, 5**11 * 13**2, 2**8 * 3**8 * 17**3),
    AbcTriple("Oesterle / Lehmer", 1, 2 * 3**7, 5**4 * 7),
    AbcTriple("Classic 1+2400=2401", 1, 2400, 2401),
    AbcTriple("Classic 3+125=128", 3, 125, 128),
    AbcTriple("Classic 1+512=513", 1, 512, 513),
    AbcTriple("Classic 1+8=9", 1, 8, 9),
]


def family_mersenne(ks: Sequence[int] = (3, 4, 6, 8, 10, 12, 16, 18, 20, 24, 30, 36)) -> List[AbcTriple]:
    """Parametric family 1 + (2^k - 1) = 2^k."""
    return [AbcTriple(f"1+(2^{k}-1)=2^{k}", 1, (1 << k) - 1, 1 << k) for k in ks]


def family_fermat_base3(ks: Sequence[int] = (1, 2, 3, 4, 5, 6)) -> List[AbcTriple]:
    """Parametric family 1 + (3^(2^k) - 1) = 3^(2^k) (has 2^(k+2) | b)."""
    out: List[AbcTriple] = []
    for k in ks:
        c = 3 ** (1 << k)
        out.append(AbcTriple(f"1+(3^(2^{k})-1)=3^(2^{k})", 1, c - 1, c))
    return out


@dataclass(frozen=True)
class SzpiroCurve:
    """Elliptic curve over Q with minimal discriminant and conductor."""
    name: str
    a_invs: Tuple[int, int, int, int, int]
    delta_min: int
    conductor: int

    @property
    def szpiro_ratio(self) -> float:
        return math.log(abs(self.delta_min)) / math.log(self.conductor)


@dataclass(frozen=True)
class LocalCurveInvariant:
    """Local invariants of the normalized Frey curve, with v_p(p) = 1."""
    v_p_delta_min: int
    f_p: int
    reduction_type: str
    v_p_q: Optional[int]


def frey_local_invariants(t: AbcTriple) -> dict[int, LocalCurveInvariant]:
    """Return local data at every p | abc, including 2 when it has good reduction.

    We use y² = x(x−A)(x+B), with B even and A ≡ −1 mod 4. This is a
    rational quadratic twist of a Legendre curve with cross-ratio λ = a/c.
    Primes outside abc have good reduction. At multiplicative primes,
    j(q) = 1/q + 744 + ... gives v_p(q) = −v_p(j) = v_p(Δ_min), also
    for nonsplit reduction over its unramified quadratic splitting field.
    At the other primes of this family j is integral and v_p_q is None.

    The 2-adic conductor table is in E. Soto Ballesteros, Prop. 4.3.1 and footnote 6:
    https://diposit.ub.edu/server/api/core/bitstreams/9da65f62-6f7a-4c5d-bf4a-387015c0fda5/content#page=90
    """
    t.verify()
    factors = prime_factorization(t.a * t.b * t.c)
    k = factors.pop(2)
    if k <= 3:
        two = LocalCurveInvariant(2 * k + 4, 5 if k == 1 else 3, "additive", None)
    elif k == 4:
        two = LocalCurveInvariant(0, 0, "good", None)
    else:
        two = LocalCurveInvariant(2 * k - 8, 1, "multiplicative", 2 * k - 8)
    local = {2: two}
    for p, e in sorted(factors.items()):
        local[p] = LocalCurveInvariant(2 * e, 1, "multiplicative", 2 * e)
    return local


def frey_curve_from_abc(t: AbcTriple) -> SzpiroCurve:
    """Construct a global minimal model of the normalized Frey curve.

    The starting model has Δ = 16(ABC)² and c4 = 16(A²+AB+B²).
    At an odd prime dividing ABC the latter is a unit. At 2, k = v_2(B)
    ≤ 3 gives v_2(Δ) < 12, hence minimality. For k ≥ 4 the substitution
    x = 4X, y = 8Y + 4X divides Δ by 2^12 and makes c4 a 2-adic unit.
    """
    local = frey_local_invariants(t)
    terms = (t.a, t.b, -t.c)
    B = next(x for x in terms if x % 2 == 0)
    A = next(x for x in terms if x % 2)
    if A % 4 != 3:
        A, B = -A, -B

    if B % 16 == 0:
        coeffs = (1, (B - A - 1) // 4, 0, -(A * B) // 16, 0)
    else:
        coeffs = (0, B - A, 0, -A * B, 0)
    return SzpiroCurve(
        name=f"Frey({t.name})",
        a_invs=coeffs,
        delta_min=math.prod(p**v.v_p_delta_min for p, v in local.items()),
        conductor=math.prod(p**v.f_p for p, v in local.items()),
    )


# Curated non-Frey & Frey high Szpiro-ratio elliptic curves (LMFDB verified)
CURATED_SZPIRO_CURVES: List[SzpiroCurve] = [
    SzpiroCurve("LMFDB 11a3 (X_1(11))", (0, -1, 1, 0, 0), -11, 11),
    SzpiroCurve("LMFDB 11a1 (X_0(11))", (0, -1, 1, -10, -20), -11**5, 11),
    SzpiroCurve("LMFDB 14a4", (1, 0, 1, -1, 0), 2**2 * 7, 14),
    SzpiroCurve("LMFDB 14a1", (1, 0, 1, 4, -6), -2**6 * 7**3, 14),
    SzpiroCurve("LMFDB 15a1", (1, 1, 1, -10, -10), 3**4 * 5**4, 15),
    SzpiroCurve("LMFDB 17a1", (1, -1, 1, -1, -14), -17**4, 17),
    SzpiroCurve("LMFDB 19a1", (0, 1, 1, -9, -15), -19**3, 19),
    SzpiroCurve("LMFDB 26b1", (1, -1, 1, -3, 3), -2**7 * 13, 26),
] + [
    frey_curve_from_abc(t)
    for t in CURATED_ABC_TRIPLES[:7]
]


def test_abc_candidate_bound(
    K_fn: Callable[[float], float],
    eps_list: Sequence[float] = (0.1, 0.25, 0.5, 1.0),
    triples: Optional[Sequence[AbcTriple]] = None,
) -> List[Tuple[str, float, float, float]]:
    """
    Test a candidate bound c <= K(eps) * rad(abc)^(1 + eps) against abc triples.
    Returns list of counterexamples (triple_name, eps, K_candidate, K_required).
    """
    if triples is None:
        triples = list(CURATED_ABC_TRIPLES) + family_mersenne() + family_fermat_base3()
    failures: List[Tuple[str, float, float, float]] = []
    for eps in eps_list:
        K_cand = K_fn(eps)
        for t in triples:
            K_req = t.min_K(eps)
            if K_req > K_cand:
                failures.append((t.name, eps, K_cand, K_req))
    return failures


# =============================================================================
# (b) Extremal Rational Approximations to Algebraic Numbers (`EffectiveRoth`)
# =============================================================================

@dataclass(frozen=True)
class AlgebraicTarget:
    """Irreducible integer polynomial f(x) = sum coeffs[i] x^i and a real root."""
    name: str
    coeffs: Tuple[int, ...]  # ascending powers: coeffs[i] * x^i
    root_approx: float       # initial bracket / approximation for refinement

    @property
    def degree(self) -> int:
        return len(self.coeffs) - 1

    @property
    def l1_norm(self) -> int:
        return sum(abs(c) for c in self.coeffs)

    def eval_poly(self, x):
        acc = 0
        for c in reversed(self.coeffs):
            acc = acc * x + c
        return acc

    def eval_deriv(self, x):
        acc = 0
        for i in range(len(self.coeffs) - 1, 0, -1):
            acc = acc * x + i * self.coeffs[i]
        return acc

    def high_precision_root(self, dps: int = 80):
        """Refine real root via Newton's method."""
        if HAS_MPMATH:
            with mp.workdps(dps):
                x = mp.mpf(self.root_approx)
                for _ in range(15):
                    fx = self.eval_poly(x)
                    dfx = self.eval_deriv(x)
                    x = x - fx / dfx
                return x
        # Pure Python float fallback
        x = self.root_approx
        for _ in range(20):
            x = x - self.eval_poly(x) / self.eval_deriv(x)
        return x


@dataclass(frozen=True)
class ConvergentResult:
    p: int
    q: int
    partial_quotient: int
    abs_error: float
    mu_eff: float  # -log|alpha - p/q| / log(q)


def continued_fraction_convergents(
    target: AlgebraicTarget,
    max_terms: int = 35,
    dps: int = 80,
) -> List[ConvergentResult]:
    """Compute continued fraction convergents p_k/q_k and effective exponents."""
    results: List[ConvergentResult] = []
    if HAS_MPMATH:
        with mp.workdps(dps):
            alpha = target.high_precision_root(dps=dps)
            x = alpha
            p_prev2, p_prev1 = 0, 1
            q_prev2, q_prev1 = 1, 0
            for _ in range(max_terms):
                a_k = int(mp.floor(x))
                p_k = a_k * p_prev1 + p_prev2
                q_k = a_k * q_prev1 + q_prev2
                err = abs(alpha - mp.mpf(p_k) / mp.mpf(q_k))
                if q_k > 1 and err > 0:
                    mu = float(-mp.log(err) / mp.log(q_k))
                    results.append(ConvergentResult(p_k, q_k, a_k, float(err), mu))
                frac = x - a_k
                if frac < mp.mpf(10) ** (-(dps - 10)):
                    break
                x = mp.mpf(1) / frac
                p_prev2, p_prev1 = p_prev1, p_k
                q_prev2, q_prev1 = q_prev1, q_k
    else:
        alpha = target.high_precision_root()
        x = alpha
        p_prev2, p_prev1 = 0, 1
        q_prev2, q_prev1 = 1, 0
        for _ in range(min(max_terms, 18)):
            a_k = int(math.floor(x))
            p_k = a_k * p_prev1 + p_prev2
            q_k = a_k * q_prev1 + q_prev2
            err = abs(alpha - p_k / q_k)
            if q_k > 1 and err > 0:
                mu = -math.log(err) / math.log(q_k)
                results.append(ConvergentResult(p_k, q_k, a_k, err, mu))
            frac = x - a_k
            if frac < 1e-12:
                break
            x = 1.0 / frac
            p_prev2, p_prev1 = p_prev1, p_k
            q_prev2, q_prev1 = q_prev1, q_k
    return results


def roth_explicit_threshold_log2(e: int, n: int) -> int:
    """
    Exact log_2 of EffectiveRoth.ExplicitBounds.RothTheorem.rothExplicitThreshold e n:
      2^(2^64 * (n + 1)^6 * (floor(log_2(e * (n + 1))) + 2)^5)
    """
    m = e * (n + 1)
    nat_log2 = m.bit_length() - 1 if m > 0 else 0
    return (1 << 64) * ((n + 1) ** 6) * ((nat_log2 + 2) ** 5)


CURATED_ALGEBRAIC_TARGETS: List[AlgebraicTarget] = [
    AlgebraicTarget("sqrt(2)", (-2, 0, 1), math.sqrt(2.0)),
    AlgebraicTarget("phi (x^2-x-1)", (-1, -1, 1), (1.0 + math.sqrt(5.0)) / 2.0),
    AlgebraicTarget("cbrt(2)", (-2, 0, 0, 1), 2.0 ** (1.0 / 3.0)),
    AlgebraicTarget("2^(1/4)", (-2, 0, 0, 0, 1), 2.0 ** (1.0 / 4.0)),
    AlgebraicTarget("2^(1/5)", (-2, 0, 0, 0, 0, 1), 2.0 ** (1.0 / 5.0)),
    AlgebraicTarget("2^(1/7)", (-2, 0, 0, 0, 0, 0, 0, 1), 2.0 ** (1.0 / 7.0)),
    AlgebraicTarget("root(x^3-x-1)", (-1, -1, 0, 1), 1.324717957244746),
    AlgebraicTarget("root(x^4-x-1)", (-1, -1, 0, 0, 1), 1.2207440846057595),
    AlgebraicTarget("root(x^5-x-1)", (-1, -1, 0, 0, 0, 1), 1.1673039782614187),
    AlgebraicTarget("root(x^7-x-1)", (-1, -1, 0, 0, 0, 0, 0, 1), 1.1127756842787055),
]


def test_roth_candidate_bound(
    log_q_threshold_fn: Callable[[int, int, int], float],
    n_list: Sequence[int] = (1, 2, 5, 10),
    targets: Sequence[AlgebraicTarget] = CURATED_ALGEBRAIC_TARGETS,
    max_terms: int = 35,
) -> List[Tuple[str, int, int, int, float, float]]:
    """
    Test a candidate effective Roth threshold:
      log(q) >= log_q_threshold_fn(degree, l1_norm, n) => |alpha - p/q| > q^(-2 - 1/(n+1)).
    Returns counterexamples (name, n, p, q, mu_eff, 2 + 1/(n+1)).
    """
    failures: List[Tuple[str, int, int, int, float, float]] = []
    for target in targets:
        convs = continued_fraction_convergents(target, max_terms=max_terms)
        for n in n_list:
            thresh = log_q_threshold_fn(target.degree, target.l1_norm, n)
            bound_mu = 2.0 + 1.0 / (n + 1)
            for c in convs:
                if math.log(c.q) >= thresh and c.mu_eff >= bound_mu:
                    failures.append((target.name, n, c.p, c.q, c.mu_eff, bound_mu))
    return failures


# =============================================================================
# (c) Genus-0 separating-disc surrogate and logarithmic pluriforms (`PolarFormsLe`)
# =============================================================================

@dataclass(frozen=True)
class MarkedDiscEvaluation:
    """Radii and heights for the degree-one separating-disc surrogate over Q."""
    points: Tuple[Fraction, ...]
    bad_primes: Tuple[int, ...]
    mu_inf: float
    nu_primes: Dict[int, float]  # p -> |nu_p|_p
    disc_height: float           # -(log|mu_inf| + sum_p log|nu_p|_p)
    diff_height: float           # Arithmetic.MilnorWood.diffHeight(points)
    prime_sum: float             # sum_{p in S} log(p)
    all_local_checks_ok: bool


def diff_height_Q(points: Sequence[Fraction]) -> Tuple[float, Tuple[int, ...]]:
    """
    Exact Arithmetic.MilnorWood.diffHeight over Q:
      diffHeight(alpha) = sum_{v in M_Q} log max_{i,j} |alpha_i - alpha_j|_v.
    Also returns the sorted tuple of primes where any pairwise difference or
    coordinate has non-unit p-adic valuation.
    """
    n = len(points)
    assert n >= 2, "Need at least 2 distinct marked points"
    diffs = [points[i] - points[j] for i in range(n) for j in range(i + 1, n)]
    assert all(d != 0 for d in diffs), "Marked points must be distinct"

    # Archimedean contribution
    max_inf = max(abs(float(d)) for d in diffs)
    h = math.log(max_inf)

    # Collect all primes dividing numerators or denominators of any difference
    primes_set = set()
    for d in diffs:
        primes_set.update(prime_factorization(abs(d.numerator)).keys())
        primes_set.update(prime_factorization(d.denominator).keys())
    bad_primes = tuple(sorted(primes_set))

    for p in bad_primes:
        max_p = max(padic_abs(d, p) for d in diffs)
        h += math.log(max_p)
    return h, bad_primes


def separating_disc_g0_surrogate(points: Sequence[Fraction]) -> MarkedDiscEvaluation:
    """
    Compute optimal radii for the k=1 separating-disc surrogate on Q[X^{-1}].
    In Lean, Set.Icc (2*g) (4*g) = {0} at g=0. As isMarkedDisc_zero_iff
    shows, the marked-polynomial clause is vacuous: the constant 1 witnesses
    k=0. The coordinate order and leading-coefficient clause still applies.
    Here we impose the additional degree-one condition at each marked point:
      f = mu * iota(u) + c_0 = X^{-1} + (mu*beta_0 + c_0)
      with v(coeff_m(f)) <= 1 and v(mu * alpha_i + c_0) <= 1 for all i.
    """
    pts = tuple(points)
    diff_h, bad_primes = diff_height_Q(pts)

    # Archimedean optimal disc: center c_0 = -mu_inf * (max + min)/2
    fpts = [float(x) for x in pts]
    span_inf = max(fpts) - min(fpts)
    mu_inf = 2.0 / span_inf
    c0_inf = -mu_inf * 0.5 * (max(fpts) + min(fpts))
    inf_ok = all(abs(mu_inf * x + c0_inf) <= 1.0 + 1e-12 for x in fpts)

    # Non-archimedean optimal discs: ultrametric ball radius max_{i,j} |alpha_i - alpha_j|_p
    nu_primes: Dict[int, float] = {}
    padic_ok = True
    for p in bad_primes:
        max_d_p = max(
            padic_abs(pts[i] - pts[j], p)
            for i in range(len(pts))
            for j in range(i + 1, len(pts))
        )
        nu_p_norm = 1.0 / max_d_p
        nu_primes[p] = nu_p_norm
        # Choose shift c_0 = -nu_p * alpha_0; then |nu_p * alpha_i + c_0|_p = |nu_p|_p * |alpha_i - alpha_0|_p <= 1
        for x in pts:
            if nu_p_norm * padic_abs(x - pts[0], p) > 1.0 + 1e-12:
                padic_ok = False

    disc_height = -(math.log(mu_inf) + sum(math.log(val) for val in nu_primes.values()))
    prime_sum = sum(math.log(p) for p in bad_primes)

    return MarkedDiscEvaluation(
        points=pts,
        bad_primes=bad_primes,
        mu_inf=mu_inf,
        nu_primes=nu_primes,
        disc_height=disc_height,
        diff_height=diff_h,
        prime_sum=prime_sum,
        all_local_checks_ok=(inf_ok and padic_ok),
    )


# Compatibility for callers of the Stage A harness.
evaluate_marked_disc_g0 = separating_disc_g0_surrogate


def check_candidate_disc_radii(
    points: Sequence[Fraction],
    mu_inf: float,
    nu_primes: Dict[int, float],
) -> Tuple[bool, float]:
    """
    Verify whether candidate radii (mu_inf, {p: |nu_p|_p}) satisfy the g=0
    separating marked-disc inequalities at infinity and all bad primes,
    and return (is_valid, global_disc_height).
    """
    pts = tuple(points)
    fpts = [float(x) for x in pts]
    span_inf = max(fpts) - min(fpts)
    if mu_inf <= 0 or mu_inf * span_inf > 2.0 + 1e-12:
        return False, float("nan")
    _, bad_primes = diff_height_Q(pts)
    for p in bad_primes:
        nu_norm = nu_primes.get(p, 1.0)
        max_d_p = max(
            padic_abs(pts[i] - pts[j], p)
            for i in range(len(pts))
            for j in range(i + 1, len(pts))
        )
        if nu_norm <= 0 or nu_norm * max_d_p > 1.0 + 1e-12:
            return False, float("nan")
    h = -(math.log(mu_inf) + sum(math.log(v) for v in nu_primes.values()))
    return True, h


def pluriform_mass_integral_3pt(
    lam: float,
    r1: int = 2,
    r2: int = 2,
    r3: int = 2,
    m: int = 3,
    n_quad: int = 20,
) -> float:
    """Evaluate the three-mark planar integral by the star-triangle identity.

    The exponents r_i/m sum to two. The complex beta integral after a
    Mobius substitution gives a gamma factor per mark and distance powers
    for each opposite pair. n_quad is retained for Stage A callers.
    """
    assert 0 < lam < 1
    assert r1 + r2 + r3 == 2*m and all(0 < r < m for r in (r1, r2, r3))
    log_mass = math.log(math.pi) + sum(
        math.lgamma((m-r)/m) - math.lgamma(r/m) for r in (r1, r2, r3)
    )
    log_mass -= 2*((m-r3)*math.log(lam) + (m-r1)*math.log1p(-lam))/m
    return math.exp(log_mass)


@dataclass(frozen=True)
class PolarFormEvaluation:
    """Numerical evaluation of PolarFormsLe at g = 0 over Q for an abc triple."""
    triple_name: str
    m: int
    exponents: Tuple[int, int, int]
    mass_integral: float
    log_eta0_inf: float          # log |eta_inf.coeff 0|_inf for HasUnitMass
    log_theta0_finite_sum: float # sum_p log |theta_p.coeff 0|_p (= 0 for optimal logarithmic theta_p)
    polar_lhs_per_m: float       # (log_eta0_inf + sum_p log_theta0_p) / m
    log_c: float
    log_rad: float
    ratio_to_log_rad: float      # polar_lhs_per_m / log_rad


def evaluate_polar_forms_abc(
    t: AbcTriple,
    m: int = 3,
    exponents: Tuple[int, int, int] = (2, 2, 2),
) -> PolarFormEvaluation:
    """
    Evaluate PolarFormsLe at g = 0 over Q for marked points alpha = (0, a, c)
    from a + b = c:
      - Archimedean form: eta_inf = C_inf * (du)^m / (u^r1 (u-a)^r2 (u-c)^r3)
        scaled to HasUnitMass: M_m(eta_inf) = 1 =>
          |C_inf|_inf = c^m * I(a/c; r1, r2, r3, m)^(-m/2).
      - Non-archimedean optimal integral forms:
          * For p not dividing c: theta_p = (c du / (u (u - c)))^m = (d log(u/(u-c)))^m,
            which satisfies IsIntegralForm at every valuation O automatically with |theta_p.coeff 0|_p = |c^m|_p = 1.
          * For p dividing c: theta_p = (a du / (u (u - a)))^m = (d log(u/(u-a)))^m,
            which satisfies IsIntegralForm with |theta_p.coeff 0|_p = |a^m|_p = 1 (since gcd(a,c)=1).
        Hence sum_p log |theta_p.coeff 0|_p = 0!
    """
    t.verify()
    r1, r2, r3 = exponents
    lam = t.a / t.c
    I_val = pluriform_mass_integral_3pt(lam, r1, r2, r3, m)
    log_eta0_inf = m * t.log_c - 0.5 * m * math.log(I_val)
    log_theta_sum = 0.0
    lhs_per_m = (log_eta0_inf + log_theta_sum) / m
    return PolarFormEvaluation(
        triple_name=t.name,
        m=m,
        exponents=exponents,
        mass_integral=I_val,
        log_eta0_inf=log_eta0_inf,
        log_theta0_finite_sum=log_theta_sum,
        polar_lhs_per_m=lhs_per_m,
        log_c=t.log_c,
        log_rad=t.log_rad,
        ratio_to_log_rad=lhs_per_m / t.log_rad,
    )


# =============================================================================
# (d) Dedekind Zeta & Dirichlet / Artin L-Function Helpers (`ExtendedRiemannHypothesis`)
# =============================================================================

def kronecker_chi(D: int, n: int) -> int:
    """Exact Kronecker symbol (D/n) for small fundamental discriminants D in {-4, -3, 5}."""
    if D == -4:
        r = n % 4
        return 1 if r == 1 else (-1 if r == 3 else 0)
    if D == -3:
        r = n % 3
        return 1 if r == 1 else (-1 if r == 2 else 0)
    if D == 5:
        r = n % 5
        return 1 if r in (1, 4) else (-1 if r in (2, 3) else 0)
    raise ValueError(f"Unsupported discriminant D={D}")


def dirichlet_L(D: int, s: complex) -> complex:
    """
    Evaluate L(s, chi_D) for fundamental discriminants D in {-4, -3, 5}
    via Hurwitz zeta decomposition:
      L(s, chi_D) = q^{-s} sum_{a=1}^{q} chi_D(a) zeta(s, a/q),
    with exact digamma limit at s = 1:
      L(1, chi_D) = -(1/q) sum_{a=1}^{q} chi_D(a) psi(a/q).
    """
    q = abs(D)
    if HAS_MPMATH:
        s_mp = mp.mpc(s)
        if abs(s_mp - 1) < mp.mpf("1e-14"):
            acc = mp.mpc(0)
            for a in range(1, q + 1):
                c = kronecker_chi(D, a)
                if c != 0:
                    acc -= c * mp.digamma(mp.mpf(a) / q)
            return complex(acc / q)
        acc = mp.mpc(0)
        for a in range(1, q + 1):
            c = kronecker_chi(D, a)
            if c != 0:
                acc += c * mp.zeta(s_mp, mp.mpf(a) / q)
        return complex(mp.power(q, -s_mp) * acc)
    # Pure-Python fallback (valid for Re(s) > 1)
    if s.real <= 1.0:
        raise RuntimeError("mpmath required for analytic continuation to Re(s) <= 1")
    return sum(kronecker_chi(D, n) * (n ** (-s)) for n in range(1, 5000))


def dedekind_zeta_quadratic(D: int, s: complex) -> complex:
    """zeta_{Q(sqrt(D))}(s) = zeta(s) * L(s, chi_D)."""
    if HAS_MPMATH:
        return complex(mp.zeta(mp.mpc(s))) * dirichlet_L(D, s)
    z = sum(n ** (-s) for n in range(1, 5000))
    return z * dirichlet_L(D, s)


def completed_dedekind_quadratic(D: int, s: complex) -> complex:
    """
    Completed Dedekind zeta Lambda_F(s) satisfying Lambda_F(s) = Lambda_F(1 - s):
      - D < 0 (r1=0, r2=1): Lambda_F(s) = |D|^(s/2) (2*pi)^(-s) Gamma(s) zeta_F(s)
      - D > 0 (r1=2, r2=0): Lambda_F(s) = |D|^(s/2) pi^(-s) Gamma(s/2)^2 zeta_F(s)
    """
    if not HAS_MPMATH:
        raise RuntimeError("mpmath required for completed_dedekind_quadratic")
    s_mp = mp.mpc(s)
    zf = mp.mpc(dedekind_zeta_quadratic(D, s))
    if D < 0:
        return complex(mp.power(abs(D), s_mp / 2) * mp.power(2 * mp.pi, -s_mp) * mp.gamma(s_mp) * zf)
    return complex(mp.power(D, s_mp / 2) * mp.power(mp.pi, -s_mp) * (mp.gamma(s_mp / 2) ** 2) * zf)


def euler_product_quadratic(D: int, s: complex, P: int = 2000) -> complex:
    """Direct Euler product of zeta_{Q(sqrt(D))}(s) over primes p <= P (for Re(s) > 1)."""
    is_p = [True] * (P + 1)
    is_p[0] = is_p[1] = False
    for i in range(2, int(P ** 0.5) + 1):
        if is_p[i]:
            for j in range(i * i, P + 1, i):
                is_p[j] = False
    prod = 1.0 + 0.0j
    for p in range(2, P + 1):
        if not is_p[p]:
            continue
        ps = p ** (-s)
        c = kronecker_chi(D, p)
        if c == 0:
            prod /= (1.0 - ps)
        elif c == 1:
            prod /= (1.0 - ps) ** 2
        else:
            prod /= (1.0 - ps * ps)
    return prod


# --- Non-Galois cubic field Q(cbrt(2)) (D = -108, S_3 Artin L-function) ---

_RHO2_COEFFS_CACHE: List[int] = []


def artin_rho2_coeffs(N: int) -> List[int]:
    """
    Dirichlet series coefficients a_n of the 2-dimensional S_3 Artin L-function
    L(s, rho_2) = zeta_{Q(cbrt(2))}(s) / zeta(s) (conductor 108, weight 1).
    """
    global _RHO2_COEFFS_CACHE
    if len(_RHO2_COEFFS_CACHE) > N:
        return _RHO2_COEFFS_CACHE[: N + 1]

    spf = list(range(N + 1))
    for i in range(2, int(N ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, N + 1, i):
                if spf[j] == j:
                    spf[j] = i
    ptab: Dict[int, List[int]] = {}
    for p in range(2, N + 1):
        if spf[p] != p:
            continue
        if p in (2, 3):
            ap, bp = 0, 0
        elif p % 3 == 2:
            ap, bp = 0, -1
        else:
            ap, bp = (2, 1) if pow(2, (p - 1) // 3, p) == 1 else (-1, 1)
        vals = [1, ap]
        pk = p * p
        while pk <= N:
            vals.append(ap * vals[-1] - bp * vals[-2])
            pk *= p
        ptab[p] = vals

    a = [0] * (N + 1)
    a[1] = 1
    for n in range(2, N + 1):
        p = spf[n]
        k = 0
        m = n
        while m % p == 0:
            m //= p
            k += 1
        a[n] = a[m] * ptab[p][k]

    _RHO2_COEFFS_CACHE = a
    return a


def artin_L_cbrt2(s: complex, N_terms: int = 60) -> complex:
    """
    Evaluate L(s, rho_2) for Q(cbrt(2)) anywhere in C via the exact incomplete-Gamma
    functional-equation series (conductor N = 108, root number +1):
      Lambda(s, rho_2) = (sqrt(108)/(2*pi))^s Gamma(s) L(s, rho_2)
                       = sum_{n>=1} a_n [ x_n^{-s} Gamma(s, x_n) + x_n^{-(1-s)} Gamma(1-s, x_n) ],
      where x_n = 2*pi*n / sqrt(108).
    """
    a = artin_rho2_coeffs(N_terms)
    if HAS_MPMATH:
        s_mp = mp.mpc(s)
        sqrt108 = mp.sqrt(108)
        two_pi = 2 * mp.pi
        lam_val = mp.mpc(0)
        for n in range(1, N_terms + 1):
            an = a[n]
            if an == 0:
                continue
            x = two_pi * n / sqrt108
            lam_val += an * (
                mp.power(x, -s_mp) * mp.gammainc(s_mp, x)
                + mp.power(x, -(1 - s_mp)) * mp.gammainc(1 - s_mp, x)
            )
        return complex(lam_val / (mp.power(sqrt108 / two_pi, s_mp) * mp.gamma(s_mp)))
    if s.real <= 1.0:
        raise RuntimeError("mpmath required for Re(s) <= 1")
    return sum(a[n] * (n ** (-s)) for n in range(1, N_terms + 1))


def completed_artin_L_cbrt2(s: complex, N_terms: int = 60) -> complex:
    """Completed Artin L-function Lambda(s, rho_2) = (sqrt(108)/(2*pi))^s Gamma(s) L(s, rho_2)."""
    if not HAS_MPMATH:
        raise RuntimeError("mpmath required")
    s_mp = mp.mpc(s)
    return complex(
        mp.power(mp.sqrt(108) / (2 * mp.pi), s_mp) * mp.gamma(s_mp) * mp.mpc(artin_L_cbrt2(s, N_terms))
    )


def dedekind_zeta_cbrt2(s: complex, N_terms: int = 60) -> complex:
    """zeta_{Q(cbrt(2))}(s) = zeta(s) * L(s, rho_2)."""
    if HAS_MPMATH:
        return complex(mp.zeta(mp.mpc(s))) * artin_L_cbrt2(s, N_terms)
    z = sum(n ** (-s) for n in range(1, 5000))
    return z * artin_L_cbrt2(s, N_terms)


def euler_product_cbrt2(s: complex, P: int = 2000) -> complex:
    """Direct Euler product of zeta_{Q(cbrt(2))}(s) over primes p <= P (for Re(s) > 1)."""
    is_p = [True] * (P + 1)
    is_p[0] = is_p[1] = False
    for i in range(2, int(P ** 0.5) + 1):
        if is_p[i]:
            for j in range(i * i, P + 1, i):
                is_p[j] = False
    prod = 1.0 + 0.0j
    for p in range(2, P + 1):
        if not is_p[p]:
            continue
        ps = p ** (-s)
        if p in (2, 3):
            prod /= (1.0 - ps)
        elif p % 3 == 2:
            prod /= (1.0 - ps) * (1.0 - ps * ps)
        elif pow(2, (p - 1) // 3, p) == 1:
            prod /= (1.0 - ps) ** 3
        else:
            prod /= (1.0 - ps ** 3)
    return prod


# =============================================================================
# CLI Self-Test & Baseline Report
# =============================================================================

def run_self_tests(verbose: bool = True) -> float:
    t_start = time.perf_counter()

    def log(msg: str = "") -> None:
        if verbose:
            print(msg)

    log("=" * 78)
    log("Phase 2 Falsification Harness — Baseline Verification Run")
    log(f"Backends: mpmath={HAS_MPMATH}, numpy={HAS_NUMPY}, sympy={HAS_SYMPY}")
    log("=" * 78)

    # --- (a) Extremal abc triples & Szpiro curves ---
    t0 = time.perf_counter()
    log("\n[1/4] Extremal abc Triples & Szpiro Elliptic Curves")
    all_triples = list(CURATED_ABC_TRIPLES) + family_mersenne() + family_fermat_base3()
    # Recover Δ and j independently from each returned Weierstrass equation,
    # then compare with the Legendre j-invariant and all local Tate valuations.
    for tr in all_triples:
        curve = frey_curve_from_abc(tr)
        a1, a2, a3, a4, a6 = curve.a_invs
        assert a3 == a6 == 0
        b2, b4 = a1**2 + 4 * a2, 2 * a4
        delta = b2**2 * a4**2 - 8 * b4**3
        c4 = b2**2 - 24 * b4
        c6 = -b2**3 + 36 * b2 * b4
        assert c4**3 - c6**2 == 1728 * delta
        assert curve.delta_min == delta
        abc = tr.a * tr.b * tr.c
        j = Fraction(256 * (tr.c**2 - tr.a * tr.c + tr.a**2)**3, abc**2)
        assert j == Fraction(c4**3, delta)
        local = frey_local_invariants(tr)
        assert set(local) == set(prime_factorization(2 * abc))
        for p, v in local.items():
            assert v_p_int(curve.conductor, p) == v.f_p
            assert v_p_int(delta, p) == v.v_p_delta_min
            vj = v_p_frac(j, p)
            assert v.v_p_q == (-vj if vj < 0 else None)
            assert (v.reduction_type == "multiplicative") == (vj < 0)

    # Two odd-unit classes at v_2(B)=3 catch the former spurious mod-8 branch.
    for a, b, d2, f2 in ((1, 2, 6, 5), (1, 4, 8, 3), (1, 8, 10, 3),
                         (3, 8, 10, 3), (1, 16, 0, 0), (1, 32, 2, 1)):
        tr = AbcTriple("2-adic regression", a, b, a + b)
        v = frey_local_invariants(tr)[2]
        assert (v.v_p_delta_min, v.f_p) == (d2, f2)
    # Check record Reyssat quality
    reyssat = CURATED_ABC_TRIPLES[0]
    assert 1.629 < reyssat.quality < 1.630, f"Unexpected Reyssat quality: {reyssat.quality}"
    log(f"  Verified {len(all_triples)} abc triples (10 curated + 12 Mersenne + 6 Fermat-base-3).")
    log(f"  {'Triple':<28} {'q(a,b,c)':>10} {'log c':>10} {'log rad':>10} {'K_min(0.1)':>12}")
    for tr in CURATED_ABC_TRIPLES:
        log(f"  {tr.name:<28} {tr.quality:10.5f} {tr.log_c:10.4f} {tr.log_rad:10.4f} {tr.min_K(0.1):12.3e}")

    # Verify parametric families achieve arbitrarily large 2-adic valuation
    f3 = family_fermat_base3()
    for k, tr in zip((1, 2, 3, 4, 5, 6), f3):
        assert v_p_int(tr.b, 2) == k + 2, f"Expected v_2(3^(2^{k})-1) == {k+2}"
    log(f"  Fermat-base-3 family 1+(3^(2^k)-1)=3^(2^k): max q = {max(tr.quality for tr in f3):.5f}, v_2(b)=k+2 verified.")

    # Verify Szpiro curves
    top_szpiro = sorted(CURATED_SZPIRO_CURVES, key=lambda e: e.szpiro_ratio, reverse=True)
    assert top_szpiro[0].szpiro_ratio > 6.0, "Expected Szpiro ratio > 6.0 for extremal curve"
    log(f"  Verified {len(CURATED_SZPIRO_CURVES)} Szpiro / Frey-Hellegouarch curves:")
    log(f"  {'Curve':<34} {'Szpiro sigma':>13} {'log|Delta|':>11} {'log N':>10}")
    for cv in top_szpiro[:6]:
        log(f"  {cv.name:<34} {cv.szpiro_ratio:13.5f} {math.log(abs(cv.delta_min)):11.4f} {math.log(cv.conductor):10.4f}")

    # Falsification sanity check: trivial bound K(eps)=1 must fail for eps=0.5
    fails = test_abc_candidate_bound(lambda eps: 1.0, eps_list=(0.5,))
    assert len(fails) > 0, "Trivial bound K=1 should be falsified"
    log(f"  Sanity falsification (K=1, eps=0.5): caught {len(fails)} counterexamples. ({time.perf_counter()-t0:.3f}s)")

    # --- (b) Extremal rational approximations (EffectiveRoth) ---
    t0 = time.perf_counter()
    log("\n[2/4] Extremal Rational Approximations (EffectiveRoth)")
    log(f"  {'Target':<18} {'deg':>3} {'H_1':>4} {'max a_k':>8} {'max mu_eff':>11} {'at q':>14}")
    for target in CURATED_ALGEBRAIC_TARGETS:
        convs = continued_fraction_convergents(target, max_terms=30, dps=70)
        assert len(convs) >= 10
        best_mu = max(convs, key=lambda c: c.mu_eff)
        best_ak = max(convs, key=lambda c: c.partial_quotient)
        # Verify polynomial residual at high-precision root
        if HAS_MPMATH:
            with mp.workdps(60):
                r = target.high_precision_root(dps=60)
                assert abs(target.eval_poly(r)) < mp.mpf("1e-50")
        log(
            f"  {target.name:<18} {target.degree:3d} {target.l1_norm:4d} "
            f"{best_ak.partial_quotient:8d} {best_mu.mu_eff:11.5f} {best_mu.q:14d}"
        )
    # Check golden ratio has all partial quotients == 1
    phi_convs = continued_fraction_convergents(CURATED_ALGEBRAIC_TARGETS[1], max_terms=20)
    assert all(c.partial_quotient == 1 for c in phi_convs)
    log2_t = roth_explicit_threshold_log2(3, 1)
    assert log2_t == (1 << 64) * (2**6) * (4**5)
    # Falsification sanity check: an overly aggressive threshold log(q) >= 1.0 at n=10 is falsified
    roth_fails = test_roth_candidate_bound(lambda e, h1, n: 1.0, n_list=(10,), max_terms=25)
    assert len(roth_fails) > 0, "Overly aggressive Roth threshold should be falsified"
    log(f"  EffectiveRoth threshold log2(e=3,n=1) = {log2_t:.4e}; sanity falsification caught {len(roth_fails)} hits. ({time.perf_counter()-t0:.3f}s)")

    # --- (c) Genus-0 separating-disc surrogate & PolarFormsLe evaluators ---
    t0 = time.perf_counter()
    log("\n[3/4] Genus-0 separating-disc surrogate & PolarFormsLe Evaluators over Q")
    log(f"  {'Triple':<28} {'disc_h':>8} {'diff_h':>8} {'I(a/c)':>10} {'LHS/m(m=3)':>11} {'LHS/m(m=6)':>11} {'log c':>8} {'log rad':>8}")
    for tr in CURATED_ABC_TRIPLES[:6]:
        pts = (Fraction(0), Fraction(tr.a), Fraction(tr.c))
        md = separating_disc_g0_surrogate(pts)
        assert md.all_local_checks_ok, f"Separating-disc surrogate failed for {tr.name}"
        # For integer points (0, a, c) with gcd(a,c)=1:
        # diffHeight = log(c) and disc_height = log(c) - log(2)
        assert abs(md.diff_height - tr.log_c) < 1e-10
        assert abs(md.disc_height - (tr.log_c - math.log(2.0))) < 1e-10
        ok_cand, h_cand = check_candidate_disc_radii(pts, md.mu_inf, md.nu_primes)
        assert ok_cand and abs(h_cand - md.disc_height) < 1e-10
        # Oversized mu_inf must fail check_candidate_disc_radii
        ok_bad, _ = check_candidate_disc_radii(pts, md.mu_inf * 1.05, md.nu_primes)
        assert not ok_bad

        pf3 = evaluate_polar_forms_abc(tr, m=3, exponents=(2, 2, 2))
        pf6 = evaluate_polar_forms_abc(tr, m=6, exponents=(5, 2, 5))
        assert pf3.mass_integral > 0 and pf6.mass_integral > 0
        # As m grows with (m-1, 2, m-1), LHS/m approaches log(c) from below
        assert pf6.polar_lhs_per_m > pf3.polar_lhs_per_m
        log(
            f"  {tr.name:<28} {md.disc_height:8.4f} {md.diff_height:8.4f} "
            f"{pf3.mass_integral:10.3e} {pf3.polar_lhs_per_m:11.4f} {pf6.polar_lhs_per_m:11.4f} "
            f"{tr.log_c:8.4f} {tr.log_rad:8.4f}"
        )
    # Fixed-chart independent numerical reference at the closest pair of marks.
    assert math.isclose(pluriform_mass_integral_3pt(3.0**-64), 5.53658765824462e21,
                        rel_tol=2e-13)
    # Cross-check symmetry I(lam; r1, r2, r3, m) == I(1-lam; r3, r2, r1, m)
    i_sym1 = pluriform_mass_integral_3pt(0.2, 2, 2, 2, 3)
    i_sym2 = pluriform_mass_integral_3pt(0.8, 2, 2, 2, 3)
    assert abs(i_sym1 - i_sym2) / i_sym1 < 1e-10
    log(f"  Symmetry check I(0.2) == I(0.8) = {i_sym1:.8f} (rel err {abs(i_sym1-i_sym2)/i_sym1:.2e}). ({time.perf_counter()-t0:.3f}s)")

    # --- (d) Dedekind zeta / Dirichlet & Artin L-functions (ERH) ---
    t0 = time.perf_counter()
    log("\n[4/4] Dedekind Zeta & Dirichlet / Artin L-Functions (ERH)")
    if HAS_MPMATH:
        with mp.workdps(20):
            # Quadratic fields: Q(i), Q(sqrt(-3)), Q(sqrt(5))
            quad_specs = [
                ("Q(i)", -4, math.pi / 4.0, 6.0209489047),
                ("Q(sqrt(-3))", -3, math.pi / (3.0 * math.sqrt(3.0)), 8.0397371571),
                ("Q(sqrt(5))", 5, 2.0 * math.log((1.0 + math.sqrt(5.0)) / 2.0) / math.sqrt(5.0), 6.6484533447),
            ]
            log(f"  {'Field':<14} {'L(1,chi) err':>13} {'Euler(3) err':>13} {'FE err':>11} {'1st zero t_1':>14}")
            s_test = 0.3 + 4.2j
            for fname, D, class_num_L1, t1_approx in quad_specs:
                l1 = dirichlet_L(D, 1.0 + 0j).real
                l1_err = abs(l1 - class_num_L1)
                assert l1_err < 1e-12, f"{fname}: L(1) mismatch {l1_err}"

                z3 = dedekind_zeta_quadratic(D, 3.0 + 0j)
                e3 = euler_product_quadratic(D, 3.0 + 0j, P=2000)
                e3_err = abs(z3 - e3)
                assert e3_err < 5e-8, f"{fname}: Euler product mismatch {e3_err}"

                fe_diff = abs(completed_dedekind_quadratic(D, s_test) - completed_dedekind_quadratic(D, 1.0 - s_test))
                assert fe_diff < 1e-12, f"{fname}: FE mismatch {fe_diff}"

                # Refine first nontrivial zero of L(s, chi_D) on Re(s) = 1/2
                # Completed Lambda_F(1/2 + it) is real-valued on the critical line
                t1 = float(mp.findroot(
                    lambda t: mp.re(mp.mpc(completed_dedekind_quadratic(D, 0.5 + 1j * float(t)))),
                    t1_approx,
                    tol=mp.mpf("1e-12"),
                ))
                val_t1 = abs(dirichlet_L(D, 0.5 + 1j * t1))
                assert val_t1 < 1e-11, f"{fname}: expected zero at {t1}, got {val_t1}"
                log(f"  {fname:<14} {l1_err:13.2e} {e3_err:13.2e} {fe_diff:11.2e} {t1:14.10f}")

            # Non-Galois cubic field Q(cbrt(2)), D = -108
            # Analytic class number formula: Res_{s=1} zeta_F(s) = L(1, rho_2) = pi * log(eps) / (3 * sqrt(3))
            # where fundamental unit eps = 1 + cbrt(2) + cbrt(4) = 1 / (cbrt(2) - 1)
            eps_cubic = 1.0 / (2.0 ** (1.0 / 3.0) - 1.0)
            l1_cubic_exact = math.pi * math.log(eps_cubic) / (3.0 * math.sqrt(3.0))
            l1_cubic_num = artin_L_cbrt2(1.0 + 0j, N_terms=60).real
            l1_cubic_err = abs(l1_cubic_num - l1_cubic_exact)
            assert l1_cubic_err < 1e-12, f"Q(cbrt(2)) L(1, rho_2) mismatch {l1_cubic_err}"

            z3_c = dedekind_zeta_cbrt2(3.0 + 0j, N_terms=60)
            e3_c = euler_product_cbrt2(3.0 + 0j, P=2000)
            e3_c_err = abs(z3_c - e3_c)
            assert e3_c_err < 5e-8, f"Q(cbrt(2)) Euler product mismatch {e3_c_err}"

            fe_c_err = abs(completed_artin_L_cbrt2(s_test) - completed_artin_L_cbrt2(1.0 - s_test))
            assert fe_c_err < 1e-12, f"Q(cbrt(2)) Artin FE mismatch {fe_c_err}"

            t1_c = float(mp.findroot(
                lambda t: mp.re(mp.mpc(completed_artin_L_cbrt2(0.5 + 1j * float(t)))),
                4.54,
                tol=mp.mpf("1e-12"),
            ))
            assert abs(artin_L_cbrt2(0.5 + 1j * t1_c)) < 1e-11
            log(f"  {'Q(cbrt(2))':<14} {l1_cubic_err:13.2e} {e3_c_err:13.2e} {fe_c_err:11.2e} {t1_c:14.10f}")
    else:
        # Pure-Python Euler-product check only
        for D in (-4, -3, 5):
            assert abs(dedekind_zeta_quadratic(D, 3.0 + 0j) - euler_product_quadratic(D, 3.0 + 0j, P=500)) < 1e-4
        assert abs(dedekind_zeta_cbrt2(3.0 + 0j) - euler_product_cbrt2(3.0 + 0j, P=500)) < 1e-4
        log("  Pure-Python Euler product checks at s=3 passed (install mpmath for critical-strip checks).")

    log(f"  Dedekind zeta / L-function checks passed. ({time.perf_counter()-t0:.3f}s)")

    elapsed = time.perf_counter() - t_start
    log("\n" + "=" * 78)
    log(f"ALL SELF-TESTS PASSED in {elapsed:.3f}s")
    log("=" * 78)
    return elapsed


def main() -> int:
    parser = argparse.ArgumentParser(description="Phase 2 Falsification Harness")
    parser.add_argument("--quiet", action="store_true", help="Suppress verbose tables")
    args = parser.parse_args()
    run_self_tests(verbose=not args.quiet)
    return 0


if __name__ == "__main__":
    sys.exit(main())
