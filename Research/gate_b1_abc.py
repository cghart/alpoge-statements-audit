#!/usr/bin/env python3
"""Stage B G1 genus-zero pluriform and rational global-element experiments."""

from __future__ import annotations

import math
import os
import sys
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache

# These are hundreds of tiny least-squares problems. Thread setup is much
# more expensive than the matrices, especially on a many-core machine.
os.environ["OPENBLAS_NUM_THREADS"] = "1"
sys.dont_write_bytecode = True
import mpmath as mp
import numpy as np
import sympy
import falsify_harness as harness


def _det_three(matrix):
    a, b, c = matrix[0]
    d, e, f = matrix[1]
    g, h, i = matrix[2]
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def _invariant(lam):
    return (lam * (1 - lam))**2 / (1 - lam + lam**2)**3


def _global_elements(t):
    """Compute the evaluation Gram, raw Frey discriminant/16, and 256/j."""
    t.verify()
    a, b, c = t.a, t.b, t.c
    lam = Fraction(a, c)
    rows = [(1, x, x*x) for x in (Fraction(0), lam, Fraction(1))]
    gram = [[sum(row[i] * row[j] for row in rows) for j in range(3)]
            for i in range(3)]
    g = _det_three(gram)
    d = Fraction((a*b*c)**2)
    j_inv_scaled = _invariant(lam)
    h = a*a - a*c + c*c
    assert g == (lam * (1 - lam))**2
    assert j_inv_scaled == d / h**3 and math.gcd(h, a*b*c) == 1
    orbit = (lam, 1 - lam, 1 / lam, 1 / (1 - lam), lam / (lam - 1), (lam - 1) / lam)
    assert all(_invariant(x) == j_inv_scaled for x in orbit)
    return (g, d, j_inv_scaled), h


def _tate_check(x, p, n, v_disc):
    """Check the Frobenius ratio via modular arithmetic even for large p."""
    assert harness.v_p_frac(x, p) == n
    modulus = p**(n + 2)
    x_mod = (x.numerator * pow(x.denominator, -1, modulus)) % modulus
    p_series = (pow(1 + x_mod, p, modulus) - 1) % modulus
    assert harness.v_p_int(p_series, p) == n + 1
    # Gp = x / ([p](x)/x)^2. The rational ratio D/Gp accounts for the rest.
    v_gp = n - 2
    assert v_disc - v_gp == (10 if p == 2 else 2)


def _candidate_slacks(t, values):
    return tuple((math.log(g.numerator) - math.log(g.denominator)) / 2
                 - math.log(t.a * t.b) - math.log(t.c) / 20 for g in values)


def candidate_report(triples):
    """Produce the exact local audits and archimedean stress tables."""
    assert math.prod(Fraction(math.factorial(i) * math.factorial(2-i), 6)
                     for i in range(3)) == Fraction(1, 54)
    triples = list(triples)
    local_rows, height_rows = [], []
    prime_failures, integral_failures, arch_failures = [0]*3, [0]*3, [0]*3
    n_places = n_tate = 0
    for t in triples:
        abc = t.a * t.b * t.c
        factors = harness.prime_factorization(abc)
        locals_ = harness.frey_local_invariants(t)
        values, h = _global_elements(t)
        cells = []
        assert set(locals_) == set(factors)
        assert values[0].denominator == t.c**4
        assert values[1].denominator == 1 and values[2].denominator == h**3
        for p, e in sorted(factors.items()):
            valuations = tuple(harness.v_p_frac(g, p) for g in values)
            required = 2 * (e - 1)
            for i, vp in enumerate(valuations):
                prime_failures[i] += int(vp < required)
            assert valuations == ((-4 if t.c % p == 0 else 2) * e, 2*e, 2*e)
            inv = locals_[p]
            if inv.v_p_q is not None:
                assert inv.f_p == 1 and inv.v_p_delta_min == inv.v_p_q
                _tate_check(values[2] / 256, p, inv.v_p_q, valuations[1])
                n_tate += 1
            n_places += 1
            v_str = ",".join(map(str, valuations))
            q_str = "–" if inv.v_p_q is None else str(inv.v_p_q)
            cells.append(f"{p}: {required}→({v_str}) [{inv.v_p_delta_min}/{inv.f_p}/{q_str}]")
        local_rows.append(f"| {t.name} | {' · '.join(cells)} |")
        for i, g in enumerate(values):
            outside = g.denominator
            for p in factors:
                outside //= p**harness.v_p_int(outside, p)
            integral_failures[i] += int(outside > 1)
            arch_failures[i] += int(g**10 > (t.a*t.b)**20 * t.c)
        height = " | ".join(f"{s:.5f}" for s in _candidate_slacks(t, values))
        height_rows.append(f"| {t.name} | {h} | {height} |")

    mersenne_rows = []
    for t in harness.family_mersenne(range(4, 61, 2)):
        values, h = _global_elements(t)
        slacks = _candidate_slacks(t, values)
        lc = math.log(t.c)
        predicted = (-2.05*lc, .95*lc, .95*lc - 1.5*math.log(h))
        assert all(abs(s - v) < 1e-11 for s, v in zip(slacks, predicted))
        row = " | ".join(f"{s:.5f}" for s in slacks)
        mersenne_rows.append(f"| {t.c.bit_length() - 1} | {lc:.5f} | {row} |")

    description = """## Part B. Three rational global elements

Write λ = a/c, b = c−a, H = a²−ac+c². Each candidate uses E = ℚ, |p|ₚ = 1/p and one fixed value at every place. We fix ε = 1/20 and weight w = 2 before testing. This is the collision order of the squared evaluation determinant, the double root-discriminant exponent, and the double boundary zero of the inverse j-invariant, respectively. We report normalized slack S = log|G|∞/w − log(ab) − ε log c. C1-∞ requires S ≤ log K for one constant across triples. At K = 1 its exact rational test is G¹⁰ ≤ (ab)²⁰ c. The signs of local margins and the integrality checks use exact integers.

**G — Evaluation Gram on logarithmic quadratic differentials.** Put Δ = [0]+[λ]+[1], F(z) = z(z−λ)(z−1). The three sections zⁱ(dz)²/F(z)², i = 0,1,2, form a basis of H⁰(ℙ¹,(ω(Δ))²), of degree 2. Use the displayed rational frame (dz)²/F² at the three marked fibers and the standard dot product on their three coefficient values. The evaluation matrix has rows (1,x,x²) for x = 0,λ,1. Its Gram determinant det(AᵀA) = λ²(1−λ)² is nonzero. In the chosen frame the same Gram entries are sums of residues at the three marks of zⁱ⁺ʲ F′(z) dz/F(z). Each simple root contributes its exact evaluation xⁱ⁺ʲ, which explains why the result is rational. These choices fix the pairing and basis. The archimedean HasUnitMass functional uses the power 2/m. Here a quadratic section with a double pole already has divergent mass ∫r⁻¹ dr. For an explicit smooth Bergman calculation, identify the bundle with O(2) in the same rational frame. Give the frame norm (1+|z|²)⁻¹ and integrate against dA/(1+|z|²)². Angular integration makes the Gram diagonal. Its entries are π·Beta(i+1,3−i) for i=0,1,2, hence its determinant is π³/54. Rescaling the volume by 1/π instead gives 1/54, independent of λ. These ordinary analytic inner products depend on metric and volume choices. The rational marked-fiber pairing retains λ and supplies a single algebraic determinant for all primes. An arithmetic residue or evaluation pairing likewise needs specified algebraic frames and weights.

**D — Integral Frey discriminant with a local Frobenius refactoring.** On the raw integral model y² = x(x−A)(x+B), the three root differences give Δraw = 16(abc)². Fix D = Δraw/16 = (abc)² over ℚ. At an odd bad prime the minimal valuation is n = 2e, e = vₚ(abc). At 2 with e ≥ 4 the change to the minimal model divides Δraw by 2¹², giving n = 2e−8, with good reduction at e = 4. For e ≤ 3 at 2 the raw model is minimal and additive. At either good or additive reduction the global integer still supplies v₂(D) = 2e directly.

At a multiplicative prime, pass to the unramified splitting field if necessary and retain vₚ(p) = 1. The Tate parameter has vₚ(q) = vₚ(Δmin) = n. The expansion j(q) = q⁻¹ + 744 + … gives the **rational input** x = 1/j = q + O(q²), of valuation n. On the multiplicative formal group use [p](T) = (1+T)ᵖ−1 and Lₚ(x) = [p](x)/x. Its constant term p is the unique term of valuation 1 (n ≥ 2 here), so vₚ(Lₚ(x)) = 1 = fₚ. The script also evaluates [p](x) modulo pⁿ⁺² at each applicable place. The rational identity D = Gₚ Rₚ, with Gₚ = x/Lₚ(x)² and Rₚ = D Lₚ(x)²/x, has vₚ(Gₚ) = n−2. The exact ratio budget vₚ(Rₚ) is 2 at odd primes and 10 at 2. The analytic substitution x=q gives the identical valuation calculation in the completed local field. Using x=1/j supplies actual rational factors. The congruence [p](T)≡Tᵖ mod p concerns the formal group; q here is the input to a power series and its valuation alone gives no archimedean gain. This shows exactly how the conductor-sized subtraction reappears in the ratio. The archimedean bound must still control D. [Tate uniformization and the q-expansion, §4.2](https://math.bu.edu/people/yangzhe/Tian_RigidGeometry.pdf#page=107)

**J — S₃-invariant discriminant quotient.** Set J = 256/j(λ) = λ²(1−λ)²/(1−λ+λ²)³ = (abc)²/H³. The factor 256 fixes the boundary coefficient at λ = 0. Substitution of 1−λ and 1/λ preserves this expression, hence so do all six cross-ratio transforms, which are checked independently over ℚ. Equivalently, its numerator is the squared Vandermonde of the three branch roots in the affine coordinate, and the cubic power of their quadratic invariant cancels the scaling. H is coprime to abc by reducing it modulo each of a,b,c. Since H ≥ 3c²/4 > 1, every triple supplies an outside denominator.

### Exact local checks on the 28 harness triples

Each entry gives `p: required→(vₚ(G),vₚ(D),vₚ(J)) [vₚ(Δmin)/fₚ/vₚ(q)]`. The requirement is 2(vₚ(abc)−1). A dash indicates good or additive reduction without a Tate parameter for the model. For **every** prime ℓ outside abc the valuation vector is exactly (0,0,−3vℓ(H)). The next table supplies the full H for each row, so it determines all outside valuations without factoring large denominators.

| Triple | Exact prime checks and Frey data |
|---|---|"""
    heights_header = """### Outside denominators and archimedean slack

| Triple | H (outside denominator of J is H³) | S(G) | S(D) | S(J) |
|---|---:|---:|---:|---:|"""
    family_header = """### Mersenne stress test for fixed weight 2

Here a = 1, c = 2ᵏ. The sample checks the following exact identities, which also give the asymptotic slopes. S(G) = −(2+ε)log c, S(D) = (1−ε)log c, and S(J) = (1−ε)log c − (3/2)log(c²−c+1). Thus the signed slopes in log c tend to −2.05, +0.95, −2.05, respectively. K1c tests unbounded *positive* slack.

| k | log c | S(G) | S(D) | S(J) |
|---:|---:|---:|---:|---:|"""
    conclusion = f"""### Candidate verdicts

Failure counts for C1-p use all {n_places} (triple, prime) pairs. C1-int and C1-∞ counts use the {len(triples)} triples. The refactoring was checked at all {n_tate} multiplicative places; at the other places the rational discriminant gives its valuation directly.

| Element | K1b / C1-p failures | C1-int failures | C1-∞ failures at K=1 | K1c | K-SS | Verdict |
|---|---:|---:|---:|---|---|---|
| G, evaluation Gram | {prime_failures[0]} | {integral_failures[0]} | {arch_failures[0]} | PASS | PASS | KILL at every p dividing c |
| D, raw Frey discriminant/16 | {prime_failures[1]} | {integral_failures[1]} | {arch_failures[1]} | KILL | PASS | KILL, no fixed K absorbs the positive slope |
| J, S₃-invariant | {prime_failures[2]} | {integral_failures[2]} | {arch_failures[2]} | PASS | PASS | KILL at every prime dividing H |

For a small example in the harness, 1+8=9 gives v₃(G)=−8 against a target of 2, and H=73 gives v₇₃(J)=−3 outside abc. These objections persist for every positive weight. For D the family v₂(D)=2k forces w ≤ 2 in the limit if C1-p is to hold. Its slack divided by log c then tends to 4/w−1−ε ≥ 0.95. Thus retuning a single fixed weight cannot rescue D. All three satisfy K-SS structurally because the computations embed a single rational element with a fixed normalization into each completion. **No tested construction passes all gates.** This result concerns the three displayed global elements."""
    return "\n\n".join(("\n".join([description, *local_rows]),
                        "\n".join([heights_header, *height_rows]),
                        "\n".join([family_header, *mersenne_rows]), conclusion))



# Part A. The Mobius change of coordinate keeps every singularity in a fixed
# chart even when a/c is smaller than machine epsilon.


@lru_cache(None)
def log_gamma_ratio(j, m):
    return float(mp.loggamma(mp.mpf(j) / m) - mp.loggamma(1 - mp.mpf(j) / m))


def marked_masses(lam, m):
    """Enumerate every marked-root tuple by the planar star-triangle identity."""
    for i in range(m - 2):
        for j in range(m - 2 - i):
            k = m - 3 - i - j
            log_mass = (math.log(math.pi) + sum(log_gamma_ratio(h + 1, m) for h in (i, j, k))
                        - 2 * ((k + 1) * math.log(lam) + (i + 1) * math.log1p(-lam)) / m)
            yield log_mass, (i, j, k)


@lru_cache(None)
def chart_grid(m, order):
    """Integrate three copies of |y|<=1, Re(y)<=1/2. Real coefficients."""
    nodes, weights = np.polynomial.legendre.leggauss(order)
    t, dt = (1 + nodes) / 2, weights / 2
    angle = np.concatenate([t * math.pi / 3, (1 + 2*t) * math.pi / 3])
    dangle = np.concatenate([dt * math.pi / 3, dt * 2 * math.pi / 3])
    radius = 1 / np.maximum(1., 2 * np.cos(angle))
    y = radius * np.exp(1j * angle) * t[:, None] ** (m / 2)
    # r^(2/m-1) dr = (m/2) R^(2/m) dt. Double the upper half-plane.
    weight = (m * dt[:, None] * dangle * radius ** (2 / m)
              / abs(1-y) ** (2 - 2/m)).ravel()
    y = y.ravel()
    one = np.ones_like(y)
    # Homogeneous z=Z/H, retaining D=Z-H exactly near z=1.
    return (np.concatenate([y, 1-y, one]), np.concatenate([one, one, y]),
            np.concatenate([y-1, -y, 1-y]), np.tile(weight, 3))


def section_basis(lam, m, powers, order):
    """Partial fractions of Q/B span every monic Q, with a well-scaled basis."""
    z, h, diff, weight = chart_grid(m, order)
    # Compute z-lambda*h without subtracting two nearly equal unit coordinates
    # at z=1. There lambda is separated from 1 in the input corpus.
    move = z - lam*h
    repl = (move, -move / (1-lam), -move)
    # The physical perturbations are (s_i/(w-e_i))^n with
    # s=(lambda,lambda,1-lambda), e=(0,lambda,1).
    i, j, k = powers
    log_prefactor = (-2/m) * ((i+1)*math.log1p(-lam) + (k+1)*math.log(lam))
    cols = [diff**i * h**j * z**k]
    for idx, count in enumerate(powers):
        for n in range(1, count+1):
            exps = list(powers)
            exps[idx] -= n
            cols.append(repl[idx]**n * diff**exps[0] * h**exps[1] * z**exps[2])
    return np.ascontiguousarray(np.column_stack(cols)), weight, log_prefactor


def product_vec(matrix, x):
    # Small matrices: deterministic single-threaded contractions.
    return np.einsum('ij,j->i', matrix, x, optimize=False)


def full_search(matrix, weights, m):
    """Smoothed IRLS over every free real coefficient; keep the true objective."""
    base, dirs = matrix[:, 0], matrix[:, 1:]
    d = dirs.shape[1]
    zero = np.zeros(d)
    def score(value):
        return float(weights @ (abs(value)**(2/m)))
    best, best_x = score(base), zero.copy()
    if d == 0:
        return best_x
    # Normalize columns only for the linear solves. Use the same real direction
    # on the conjugate half-plane, as required for Q over the reals.
    scales = np.max(abs(dirs), axis=0)
    dirs = dirs / scales
    # Keep all d variables active, starting both at B and off its marked zeros.
    for x in (zero.copy(), 0.15 * np.cos(np.arange(d)+1), 1.5 * np.sin(np.arange(d)+1)):
        value = base + product_vec(dirs, x)
        for eps in (0.10, 0.015, 0.002, 0.0002, 1e-5, 1e-7):
            for _ in range(4):
                weight = weights * (abs(value)**2 + eps**2)**(1/m-1)
                # Solve weighted LS on stacked real/imaginary evaluations by QR.
                root_weight = np.sqrt(weight / weight.max())
                weighted = dirs * root_weight[:, None]
                target = -base * root_weight
                x = np.linalg.lstsq(np.vstack((weighted.real, weighted.imag)),
                                    np.concatenate((target.real, target.imag)), rcond=1e-13)[0]
                value = base + product_vec(dirs, x)
                mass = score(value)
                if mass < best:
                    best, best_x = mass, x / scales
    return best_x


def rounded_vectors(x, t, powers):
    """Round in the integer lattice generated by B_u/(u-e_i)^n."""
    sizes = [s**n for s, count in zip((t.a, t.a, t.b), powers)
             for n in range(1, count+1)]
    # Exact rounding even when an integer coefficient takes hundreds of digits.
    coeff = [round(Fraction.from_float(float(v)) * scale) for v, scale in zip(x, sizes)]
    def normalized(vals):
        return np.array([float(Fraction(b, s)) for b, s in zip(vals, sizes)])
    yield normalized(coeff)
    # Probe both neighboring integer coefficients on each lattice axis even
    # when the unrestricted solution rounded back to the incumbent.
    for i in range(len(coeff)):
        for step in (-1, 1):
            adjusted = coeff.copy()
            adjusted[i] += step
            yield normalized(adjusted)
    # Round-to-zero alternatives preserve whole clusters of marked zeros.
    for i, b in enumerate(coeff):
        if b:
            yield normalized(coeff[:i] + [0] + coeff[i+1:])


@dataclass
class MassResult:
    powers: tuple
    mono: float
    continuous: float
    integer: float
    lower: float
    grid_error: float
    mono_error: float


def mass_row(t, m):
    lam = t.a / t.c
    logmono, powers = min(marked_masses(lam, m))
    poles = [m-1-n for n in powers]
    harness_mass = harness.pluriform_mass_integral_3pt(lam, *poles, m)
    assert abs(math.log(harness_mass) - logmono) < 1e-12
    low, wlow, _ = section_basis(lam, m, powers, 9)
    x = full_search(low, wlow, m)
    # Score both optima and the incumbent on independent integration orders.
    ref, wr, pref = section_basis(lam, m, powers, 18)
    fine, wf, _ = section_basis(lam, m, powers, 30)
    def evaluate(mat, weight, v):
        return pref + math.log(weight @ abs(mat[:, 0] + product_vec(mat[:, 1:], v))**(2/m))
    zeros = np.zeros(m-3)
    integer_options = [zeros, *rounded_vectors(x, t, powers)]
    # Probe faces that keep repeated roots exactly at the marks. Smoothing
    # the full-space objective can miss a minimum on one of these faces.
    faces = []
    offset = 0
    for count in powers:
        if count:
            for v in (-0.5, -0.125, 0.125, 0.5):
                face = zeros.copy()
                face[offset] = v
                faces.append(face)
        offset += count
    options = [*integer_options, x, *faces]
    scores = [evaluate(ref, wr, v) for v in options]
    # A rounded solution is also available in the continuous space.
    ci = int(np.argmin(scores))
    ii = int(np.argmin(scores[:len(integer_options)]))
    verified = [evaluate(fine, wf, options[j]) for j in (0, ci, ii)]
    # Reject a supposed improvement when it disappears under refinement or
    # is smaller than the observed discretization error. The analytic marked
    # witness is always available and has known mass.
    def accepted(j, fine_score):
        gain = logmono - fine_score
        if gain > max(1e-8, 4 * abs(fine_score - scores[j])):
            return fine_score
        return logmono
    im = accepted(ii, verified[2])
    cm = min(accepted(ci, verified[1]), im)
    L = -math.log(min(lam, 1-lam))
    lower_mass = math.pi * (1 + m * math.expm1(2*L/m) + m/(m-2)*math.exp(2*L/m))
    lower = math.log(lower_mass)
    assert lower <= cm + 1e-8 and cm <= im <= logmono
    return MassResult(powers, logmono/2, cm/2, im/2, lower/2,
                      max(abs(verified[n] - scores[j]) for n, j in enumerate((0, ci, ii))),
                      abs(verified[0] - logmono))


def verify_coordinates():
    """Verify the homogeneous section directions and the mass prefactor."""
    z, lam = sympy.symbols("z lambda")
    w = lam*(z-1)/(z-lam)
    ratios = ((z-lam)/(z-1), -(z-lam)/(1-lam), -(z-lam)/z)
    for point, scale, ratio in zip((0, lam, 1), (lam, lam, 1-lam), ratios):
        assert sympy.cancel(scale/(w-point) - ratio) == 0
    m = 9
    i, j, k = 2, 1, 3
    density = w**i * (w-lam)**j * (w-1)**k * w.diff(z)**m / (w*(w-lam)*(w-1))**(m-1)
    canonical = (z-1)**i * z**k / (z*(z-1))**(m-1)
    factor = sympy.factor(density/canonical)
    assert sympy.cancel(factor**2 * (1-lam)**(2*i+2) * lam**(2*k+2)) == 1


def check_nonmarked_quadrature():
    """Independent integral for a nonmarked root by area of a polygon."""
    with mp.workdps(45):
        h = mp.mpf(3)/8
        roots = (0, h, 1)
        exps = tuple(mp.mpf(n)/4 for n in (-3, 1, -3))
        edges = (-mp.inf, *roots, mp.inf)
        vertex, area = 0j, 0
        for i, (a, b) in enumerate(zip(edges, edges[1:])):
            length = mp.quad(lambda x: mp.fprod(abs(x-v)**p for v, p in zip(roots, exps)), [a, b])
            step = mp.exp(mp.j * mp.pi * sum(exps[i:])) * length
            area += mp.im(mp.conj(vertex) * step)
            vertex += step
        assert abs(vertex) < 1e-11
        z, den, _, weights = chart_grid(4, 60)
        integrated = weights @ abs(z - float(h)*den)**.5
        assert abs(integrated/float(area)-1) < 3e-7
        return float(area)


def level_fit(ms, response, offset):
    """Profile linear parameters at each exponent, then refine its minimum."""
    def fit_at(gamma):
        power = ms**(-gamma)
        design = np.column_stack((power, np.ones_like(ms))) if offset else power[:, None]
        params = np.linalg.lstsq(design, response, rcond=None)[0]
        residual = response - design @ params
        return np.mean(residual**2), params
    grid = np.linspace(.01, 5., 251)
    idx = min(range(len(grid)), key=lambda i: fit_at(grid[i])[0])
    assert 0 < idx < len(grid)-1
    lo, hi = grid[idx-1], grid[idx+1]
    for _ in range(55):
        a, b = (2*lo+hi)/3, (lo+2*hi)/3
        if fit_at(a)[0] < fit_at(b)[0]:
            hi = b
        else:
            lo = a
    gamma = (lo+hi)/2
    _, params = fit_at(gamma)
    return (params[0], gamma, params[1] if offset else 0.)


@lru_cache(None)
def interval_log_ratio(n, m):
    iv = mp.iv
    t = iv.mpf(n)/m
    return iv.loggamma(t) - iv.loggamma(1-t)


def exponent_enclosure(indices, triples, rows):
    """Enclose the actual log-log exponent with directed interval arithmetic."""
    iv = mp.iv
    iv.dps = 35
    logm = [iv.ln(m) for m in range(3, 21)]
    mean = sum(logm)/len(logm)
    variance = sum((z-mean)**2 for z in logm)
    weights = [(z-mean)/variance for z in logm]
    low = high = iv.mpf(0)
    for i in indices:
        t = triples[i]
        lam = iv.mpf(t.a)/t.c
        L = iv.ln(iv.mpf(t.c)/min(t.a, t.b))
        for m, (r, weight) in enumerate(zip(rows[i], weights), 3):
            a, b, c = r.powers
            log_upper = (iv.ln(iv.pi) + sum(interval_log_ratio(n+1, m) for n in (a,b,c))
                         - 2*((c+1)*iv.ln(lam)+(a+1)*iv.ln(1-lam))/m)
            exp = iv.exp(2*L/m)
            log_lower = iv.ln(iv.pi * (1 + m*(exp-1) + m*exp/(m-2)))
            yl = iv.ln(log_lower/(2*iv.ln(t.c)))
            yu = iv.ln(log_upper/(2*iv.ln(t.c)))
            assert (weight > 0) or (weight < 0)
            low -= weight*(yu if weight > 0 else yl)
            high -= weight*(yl if weight > 0 else yu)
    low, high = low/len(indices), high/len(indices)
    left = math.floor(float(low.a)*10000)
    right = math.ceil(float(high.b)*10000)
    assert iv.mpf(left)/10000 <= low and high <= iv.mpf(right)/10000
    return left/10000, right/10000


def fit_tables(groups, triples, rows):
    ms = np.arange(3., 21.)
    logm = np.log(ms)
    slope_weights = (logm-logm.mean()) / sum((logm-logm.mean())**2)
    lines = ["| Sample | α | γ | β | A | γ₀ | log-log γ₀ | certified log-log γ₀ interval |",
             "|---|---:|---:|---:|---:|---:|---:|---:|"]
    for name, indices in groups:
        y = np.array([[r.continuous/triples[i].log_c for r in rows[i]] for i in indices])
        alpha, gamma, beta = level_fit(ms, y.mean(axis=0), True)
        a, gamma0, _ = level_fit(ms, y.mean(axis=0), False)
        log_y = np.log(y).mean(axis=0)
        signed = slope_weights @ log_y
        low, high = exponent_enclosure(indices, triples, rows)
        lines.append(f"| {name} | {alpha:.5f} | {gamma:.5f} | {beta:.5f} | {a:.5f} | "
                     f"{gamma0:.5f} | {-signed:.5f} | [{low:.4f}, {high:.4f}] |")
    return "\n".join(lines)


def mass_report(triples, rows, reference_area):
    top = sorted(range(len(triples)), key=lambda i: -triples[i].quality)[:10]
    fits = fit_tables([("Top ten", top), ("All 28", range(len(triples)))], triples, rows)
    doc = ["""# Stage B Gate G1 · Genus-zero abc

**Overall G1 — KILL for the three tested constructions.** None satisfies all of the finite and infinite place requirements. The pluriform calculation also fails Stage A’s literal fixed-sample decay test. The gate gives no obstruction to the abstract number-field interface or to a different global element.

| Gate | Verdict | Decisive observation |
|---|---|---|
| K1a, deficit divided by log c | **KILL** | The top-ten pure-power slope is shallower than −0.5 even after allowing for the unknown global optimum. At fixed λ the deficit has a strictly positive limit. |
| K1b, finite places | **KILL** for the evaluation Gram and, including C1-int, the inverse j-invariant. **PASS** for the integral discriminant. | The Gram has a denominator at primes dividing c. The inverse j-invariant meets C1-p and has an outside denominator on every row. |
| K1c, Mersenne archimedean bound | **KILL** for the discriminant. **PASS** for the other two. | The discriminant has slack +0.95 log c. No constant K absorbs this along the family. |
| K-SS, single global element | **PASS** for all three | Every valuation and archimedean size refers to the same rational number with the same weight. |

## Frey model and genus-zero semantics

The old name `evaluate_marked_disc_g0` aliases `separating_disc_g0_surrogate`. The harness now calls the latter. Its degree-one separating polynomial measures a geometric radius. At g=0 the Lean quantifier in `IsMarkedDisc` ranges only over k=0, where the constant 1 is a witness. The order and leading-coefficient coordinate clause still applies.

Choose signed terms A,B,C with A+B+C=0, B even and A≡−1 mod 4. The normalized curve y²=x(x−A)(x+B) has the Legendre j-invariant and can be a quadratic twist of the literal Legendre equation. All reduction data here refer to the displayed Frey model. For k=v₂(B)≤3, v₂(Δraw)<12 proves minimality. For k≥4, x=4X, y=8Y+4X gives integral coefficients (1,(B−A−1)/4,0,−AB/16,0) and divides Δ by 2¹² and c₄ by 2⁴. The resulting c₄ is odd. The additive conductor exponent at k=2 is 3 and at k=3 is 3 for both odd unit classes. [Soto Ballesteros, Proposition 4.3.1 and footnote 6](https://diposit.ub.edu/server/api/core/bitstreams/9da65f62-6f7a-4c5d-bf4a-387015c0fda5/content#page=90)

| Place | v(Δmin) | f | Reduction | v(q) |
|---|---:|---:|---|---:|
| Odd p dividing abc, e=vₚ(abc) | 2e | 1 | multiplicative | 2e |
| 2, k=1 | 6 | 5 | additive | — |
| 2, k=2 | 8 | 3 | additive | — |
| 2, k=3 | 10 | 3 | additive | — |
| 2, k=4 | 0 | 0 | good | — |
| 2, k≥5 | 2k−8 | 1 | multiplicative | 2k−8 |
| Every other prime | 0 | 0 | good | — |

The harness checks c₄³−c₆²=1728Δ and j=c₄³/Δ from the returned coefficients, the conductor product, and −vₚ(j)=vₚ(q)=vₚ(Δmin) at every multiplicative prime. Part B lists every individual local result. Independent PARI/GP 2.15.4 checks started from ellinit([0,B−A,0,−AB,0]) and compared ellminimalmodel, ellglobalred and elllocalred against the harness. They agreed on the 28 corpus rows and 486 further coprime examples, covering 2,182 local entries. The extra grid uses odd a=1,…,31, b=u·2ᵏ with odd u=1,…,7 and k=1,…,9, retaining gcd(a,b)=1. [PARI elliptic-curve local reduction](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Elliptic_curves.html#elllocalred)

## Part A. Which optimization computes the deficit?

Write Dᵤ=u(u−a)(u−c), d=m−3 and X=1/u. The section Qᵤ(du)ᵐ/Dᵤᵐ⁻¹ has leading exponent 3(m−1)−2m−deg Qᵤ. Degree d and leading coefficient 1 give constant coefficient (−1)ᵐ. Multiplying by (−1)ᵐ gives the literal value +1. For the general denominator with pole orders rᵢ the degree condition is Σrᵢ−deg Q=2m. On putting u=cw and Q(w)=c⁻ᵈQᵤ(cw), its unscaled mass is c⁻²M. A unit-mass scalar therefore has absolute value cᵐM⁻ᵐ⁄², and δ=½ log M at the infimum. Rational scalars exhaust the same supremum by approximation from below; rational polynomial coefficients are dense in the real coefficient space. Integrability at each mark requires pole order <m.

**Finite-place optimum.** Both `PolarFormsLe` and `CanonicalLe` quantify archimedean and finite sections separately. At p take the mth power of dlog(u/(u−h)), with h=c for p∤c and h=a otherwise. It is logarithmic for every valuation extending p, using the displayed rational function itself as witness. Its constant coefficient in the X parameter has p-adic norm 1. Conversely use the p-adic Gauss valuation of ℚ(u), extending it to the Laurent field for `IsIntegralForm`. The Gauss norm satisfies |f′|≤|f| for polynomials, whence |dlog f/du|≤1 for rational functions. The change from du to dX is a Gauss unit. A polar section regular and nonvanishing at infinity can have finite poles only at 0,a,c, so its denominator in u can be taken monic with Gauss norm one (including the parameter-change factors). The norm of its numerator bounds its leading coefficient. Thus integrality implies |coeff₀|ₚ≤1, proving the supremum of the finite sum is zero. Integer coefficients for an archimedean trial alone do not establish the universally quantified finite predicate. The independent finite witnesses apply to every trial. See `StatementsOnly/SharpMordellConjecture.lean` definitions `HasUnitMass`, `IsIntegralForm`, `PolarFormsLe`, `IsLogarithmic`, `CanonicalLe` and `DivisorFormsAt`.

### Evaluation and numerical search

For k₁+k₂+k₃=d, put Q=wᵏ¹(w−λ)ᵏ²(w−1)ᵏ³, rᵢ=m−1−kᵢ, tᵢ=(kᵢ+1)/m. These enumerate every requested Jacobi tuple. The planar star–triangle identity evaluates the mass exactly as a function of the parameters,

`M = π ∏ [Γ(tᵢ)/Γ(1−tᵢ)] λ^(−2t₃) (1−λ)^(−2t₁).`

Sending one pole to infinity gives the complex beta integral. All logarithms in this report are natural and dA is ordinary Euclidean area. [Sarkissian and Spiridonov, complex beta and star–triangle integrals](https://sigma-journal.com/2020/074/sigma20-074.pdf#page=5)

For arbitrary Q, w=λ(z−1)/(z−λ) moves the integration poles to z=1,∞,0; evaluation at w=∞ moves to z=λ. Up to a sign the transformed section is [λ(1−λ)]⁻¹P(z)(dz)ᵐ/[z(z−1)]ᵐ⁻¹ with P(λ)=1 and degree at most d. The script checks the substitution symbolically. The baseline harness now also uses the marked beta formula, retaining the old call signature. At m=3 and λ=3⁻⁶⁴ the old fixed-node rule returned 2.33005×10²¹ against 5.53659×10²¹ from the beta integral. Every selected marked mass is checked against the harness. Use three disjoint interiors parameterized by z=y, 1−y, 1/y for |y|≤1 and Re y≤1/2. Every local pole is at y=0. In polar coordinates the angular boundary changes at π/3. The substitution r=R(θ)tᵐ⁄² cancels the singular radial weight exactly. All three integrations use the same fixed region even for λ=3⁻⁶⁴. Products in local homogeneous coordinates retain small distances to the pole.

The continuous search varies all d lower coefficients over ℝ. For the best marked product B it uses the partial fractions of Q/B, with directions B·(sᵢ/(w−eᵢ))ʲ for e=(0,λ,1), s=(λ,λ,1−λ), 1≤j≤kᵢ. Distinct principal parts give a basis. Three deterministic starts of iteratively reweighted least squares, decreasing smoothing and single-root perturbations explore this nonconvex objective. Rounding uses the original **u** lattice. In that coordinate a direction coefficient x becomes x(csᵢ)ʲ multiplying the integer polynomial Bᵤ/(u−ceᵢ)ʲ. The search rounds exactly to the nearest integer and tests neighboring integers and zero. This is a full-rank sublattice search. The best marked witness is retained in both searches.

Search uses 9 Gauss nodes in each radial/angular panel. Shortlisted continuous and lattice witnesses are re-evaluated at orders 18 and 30. An improvement must exceed both 10⁻⁸ in log mass and four times the observed refinement difference. These error diagnostics measure quadrature convergence. The analytic lower and upper bounds below independently enclose the unrestricted optimum. Interior numerical estimates and optimality certificates are distinguished in the tables.
"""]
    max_mono = max(r.mono_error for rr in rows for r in rr)
    max_change = max(r.grid_error for rr in rows for r in rr)
    cg = max(r.mono-r.continuous for rr in rows for r in rr)
    ig = max(r.mono-r.integer for rr in rows for r in rr)
    nbetter = sum(r.continuous < r.mono for rr in rows for r in rr)
    doc.append(f"An independent nonmarked test at m=4 uses P(z)=z−3/8 in the fixed chart. The holomorphic fourth root of the section in the upper half-plane has constant argument on each real boundary interval. Integrating its length on those intervals and using the signed polygon area gives the full-plane integral {reference_area:.10f} before evaluation normalization. Order 60 agrees within 3×10⁻⁷ relative error. The same check covers a tiny λ because only the normalization at z=λ changes.")
    doc.append(f"The largest absolute log-mass discrepancy between the order-30 marked integral and its gamma evaluation was {max_mono:.2e}. The largest order-18 to order-30 change over the shortlisted witnesses was {max_change:.2e}. Across 504 rows the continuous search resolved improvements on {nbetter} rows. Maximum accepted δ reductions were {cg:.6g} (continuous) and {ig:.6g} (integer). Equality of the reported witnesses does not certify global optimality for d>0.")
    doc.append("""### Bounds for the true optimum and collision asymptotics

Reflect the marks if necessary and put ρ=min(λ,1−λ), L=log(1/ρ). Write M* for the infimum. Circular Jensen gives angular mean log|Q|≥d log r since Q is monic. The means for the three denominator factors are log r, log max(r,ρ), log max(r,1). Arithmetic mean dominates geometric mean. Radial integration over (0,ρ), (ρ,1), (1,∞) therefore gives the **explicit lower bound**

`M* ≥ π [m/(m−2) exp(2L/m) + m expm1(2L/m) + 1].`

It holds even for complex coefficients. For a matching upper bound choose mt₃=max(1,⌊m/[2(1+L)]⌋) and split m−mt₃ as evenly as possible between mt₁ and mt₂. Then t₁,t₂ stay away from 0 and 1; the gamma ratio for t₃ is O(1/t₃). Substitution in the exact marked formula gives, with absolute implied constants,

`M* ≍ 1 + m expm1(2L/m).`

In particular at fixed m the **exact collision exponent is 2/m**. One can also write M* ∼ Cₘρ⁻²⁄ᵐ. Here Cₘ is the minimum of the fixed-chart integral with P(0)=1. The transformed integral defines a continuous positive homogeneous functional on the finite-dimensional polynomial space. Its unit ball is compact, so the maximum of |P(ρ)| there converges to the maximum at 0. This identifies the leading constant variationally for the continuous problem. The star–triangle formula gives individual marked constants in closed form.

For L≥m, δ = L/m + ½ log m + O(1); for L≤m, δ = ½ log(1+L) + O(1). At fixed λ, liminf M*≥2π(1+L). The limit exists: for admissible monic Qₘ and Qₙ, the product w(w−λ)(w−1)QₘQₙ has degree m+n−3 and its new mass density is the weighted geometric mean of the old densities. Hölder yields subadditivity of m log M*; the subadditivity lemma gives a limit for log M*. Bounded marked witnesses give finiteness. Thus the positive fixed-triple plateau is rigorous. In particular along a=1, c=2ᵐ, δ grows as ½ log m+O(1) while log c/m is constant.

**What the gate can exclude.** The literal δ/log c=O(1/m) test fails. For an abc formulation that permits an additive constant depending on m, one still has δ≤(log c)/m + ½ log(32πm). Indeed take mt₃=1 and split m−1 evenly: t₁,t₂∈[1/4,1/2], Γ(t)/Γ(1−t)≤1/t, and ρ≥1/c. A fitted plateau alone cannot exclude this weaker estimate or decide abc.

### Exponent fits

Each listed harness row has equal weight, including both occurrences of (1,8,9). Top ten by descending log c / log rad(abc) are """ + ", ".join(f"{triples[i].name} ({triples[i].quality:.5f})" for i in top) + """. Both fits minimize squared residuals on the original δ/log c scale over all listed triples and m=3,…,20. Equal counts at each m make fitting the group means equivalent for the coefficients. The offset fit uses αm⁻ᵞ+β. The constrained fit uses Am⁻ᵞ⁰. The additional log-log column fits the pure power on the log scale. Its last column bounds the true exponent by assigning the lower or upper analytic bound to each observation according to the sign of its regression weight, using 35-decimal directed interval arithmetic and rounding the endpoints outward.""")
    doc.append(fits)
    doc.append("""Both shifted fits give γ>1 and β>0. Their exponents describe approach to a nonzero offset, so neither shifted fit gives inverse-linear decay of the total deficit. The pure-power exponent is the direct test against 0.5 (failure below) and 1 (inverse-linear decay). The Jensen floor and the top-ten slope interval decide K1a independently of the nonconvex search.

### Complete mass results

Each table reports the optimal marked pole tuple (r₁,r₂,r₃), the rigorous Jensen lower bound for δ*, and the best measured δ and δ/log c for each search. The marked value is an analytic upper bound for δ*. At m=3 it equals δ* exactly. To recover sup LHS/m from either bound, subtract δ from log c. For the continuous and integer columns, the scope of optimality is the search described above.""")
    for idx, (t, rr) in enumerate(zip(triples, rows), 1):
        lines = [f"#### {idx}. {t.name}",
                 f"a={t.a}, b={t.b}, c={t.c}, log c={t.log_c:.7f}.",
                 "| m | r₁,r₂,r₃ | δ lower | δ marked | δ cont. | δ lattice | marked/log c | cont./log c | lattice/log c |\n"
                 "|---:|---|---:|---:|---:|---:|---:|---:|---:|"]
        table = []
        for m, r in enumerate(rr, 3):
            poles = ",".join(str(m-1-h) for h in r.powers)
            table.append(f"| {m} | {poles} | {r.lower:.6f} | {r.mono:.6f} | {r.continuous:.6f} | {r.integer:.6f} | "
                         f"{r.mono/t.log_c:.6f} | {r.continuous/t.log_c:.6f} | {r.integer/t.log_c:.6f} |")
        lines[-1] += "\n" + "\n".join(table)
        doc.append("\n\n".join(lines))
    return "\n\n".join(doc)


def main():
    verify_coordinates()
    triples = harness.CURATED_ABC_TRIPLES + harness.family_mersenne() + harness.family_fermat_base3()
    assert len(triples) == 28 and len({(t.a, t.b, t.c) for t in triples}) == 27
    rows = [[mass_row(t, m) for m in range(3, 21)] for t in triples]
    assert max(r.mono_error for rr in rows for r in rr) < 1e-7
    print(mass_report(triples, rows, check_nonmarked_quadrature()))
    print()
    print(candidate_report(triples))
    print("\n## Reproduction\n")
    print("Run `python3 Research/falsify_harness.py` for the harness assertions. "
          "From the repository root, `python3 Research/gate_b1_abc.py | cmp - Research/GATE_B1_ABC_RESULTS.md` "
          "checks the full report byte for byte. Both scripts run offline.")


if __name__ == "__main__":
    main()
