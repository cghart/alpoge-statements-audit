"""Gate G2 numerical audit. Run with Python 3, mpmath, numpy and sympy."""

from functools import lru_cache
from itertools import pairwise
from math import isqrt, log, pi, sqrt
from pathlib import Path

import mpmath as mp
import numpy as np
from sympy import primerange, sqrt_mod

D = 229
Y_GRID = (250, 1000, 2500, 5000, 10000)
ROOTS_OF_UNITY = (1, complex(-0.5, sqrt(3) / 2), complex(-0.5, -sqrt(3) / 2))


def norm(x, y):
    """Norm of x + y*w, w^2 = w + 57."""
    return x * x + x * y - 57 * y * y


def reduced_cycles():
    """Regular continued-fraction cycles of (b+sqrt(D))/(2a)."""
    reduced = {
        (a, b, (b * b - D) // (4 * a))
        for a in range(1, isqrt(D) + 1)
        for b in range(1, isqrt(D) + 1)
        if (b * b - D) % (4 * a) == 0 and (2 * a - b) ** 2 < D < (2 * a + b) ** 2
    }
    cycles = []
    while reduced:
        form = start = min(reduced)
        cycle = []
        while form in reduced:
            reduced.remove(form)
            cycle.append(form)
            a, b, _ = form
            new_b = 2 * a * ((isqrt(D) + b) // (2 * a)) - b
            new_a = (D - new_b**2) // (4 * a)
            form = new_a, new_b, -a
        assert form == start
        cycles.append(cycle)
    assert len(cycles) == 3 and norm(7, 1) == -1
    return cycles


def norm_generators(m):
    """Totally positive generators up to units, for any principal ideal of norm m."""
    # Multiply by eps^(2k) to put first embedding/sqrt(m) in [1/eps,eps].
    # Then |y| <= 15*sqrt(m/229) < sqrt(m). Include both embeddings.
    for y in range(-isqrt(m), isqrt(m) + 1):
        u = isqrt(4 * m + D * y * y)
        if u * u == 4 * m + D * y * y and (u - y) % 2 == 0:
            yield (u - y) // 2, y


def prime_class(p, r):
    """Exponent of omega on (p,w-r), with psi((3,w))=omega."""
    if p == 3:
        return 1 if r == 0 else 2
    if any((x + y * r) % p == 0 for x, y in norm_generators(p)):
        return 0
    # Norm and membership imply equality of ideals. Here p and 3 are coprime.
    for x, y in norm_generators(3 * p):
        if (x + y * r) % p == 0:
            if x % 3 == 0:
                return 2
            if (x + y) % 3 == 0:
                return 1
    raise ArithmeticError(f"Unclassified prime ideal over {p}")


def prime_data(limit):
    """Triples (residue degree, residue of w for degree 1, ideal class exponent)."""
    primes = {}
    for p in primerange(2, limit + 1):
        if p == 2 or pow(D, (p - 1) // 2, p) == p - 1:
            primes[p] = [(2, None, 0)]
        elif p == D:
            primes[p] = [(1, (p + 1) // 2, 0)]  # P^2=(229), h=3.
        else:
            r = int((1 + sqrt_mod(D, p)) * pow(2, -1, p) % p)
            e = prime_class(p, r)
            primes[p] = [(1, r, e), (1, (1 - r) % p, -e % 3)]
    return primes


@lru_cache(None)
def cubic_factors(p):
    """Return degree/ascending-coefficient tuples, with ramification multiplicity."""
    poly = [-1 % p, -4 % p, 0, 1]
    factors = []
    for r in range(p):
        if (r * r * r - 4 * r - 1) % p:
            continue
        while len(poly) > 1:
            quotient = [poly[-1]]
            for c in reversed(poly[1:-1]):
                quotient.append((c + r * quotient[-1]) % p)
            if (poly[0] + r * quotient[-1]) % p:
                break
            factors.append(((-r) % p, 1))
            poly = quotient[::-1]
    if len(poly) > 1:
        factors.append(tuple(poly))  # quadratic or cubic without any F_p root
    return tuple(factors)


def mul_poly(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def trace_det(p, places):
    if p == D:
        return 1, 0
    if places[0][0] == 2:
        return 0, -1
    return (2 if places[0][2] == 0 else -1), 1


def exact_coefficients(primes, limit):
    a = [1] * (limit + 1)
    a[0] = 0
    for p, places in primes.items():
        trace, det = trace_det(p, places)
        previous, current = 1, trace
        power = p
        while power <= limit:
            # Only v_p(n) = log_p(power) takes this local coefficient.
            for n in range(power, limit + 1, power):
                if n % (power * p):
                    a[n] *= current
            previous, current = current, trace * current - det * previous
            power *= p
    return a


def report_euler(primes):
    groups = {}
    for p, places in primes.items():
        if p > 500:
            break
        factors = cubic_factors(p)
        zeta_den = [1]
        for factor in dict.fromkeys(factors):
            degree = len(factor) - 1
            zeta_den = mul_poly(zeta_den, [1] + [0] * (degree - 1) + [-1])
        trace, det = trace_det(p, places)
        assert zeta_den == mul_poly([1, -1], [1, -trace, det] if det else [1, -trace])
        splitting = "+".join(str(len(f) - 1) for f in factors)
        key = ("ramified 1²+1" if p == D else splitting, trace)
        groups.setdefault(key, []).append(p)
    assert sum(map(len, groups.values())) == 95
    print("| factor degrees | a_p | primes checked | p |\n|---|---:|---:|---|")
    for (kind, a), ps in sorted(groups.items()):
        print(f"| {kind} | {a} | {len(ps)} | {', '.join(map(str, ps))} |")
    print(
        f"\nAt 229 the monic linear factors (constant, leading) are {cubic_factors(229)}.\n"
    )


def legendre(x, p):
    val = pow(x % p, (p - 1) // 2, p)
    return -1 if val == p - 1 else val


class CMTwist:
    """Squarefree (alpha) and alpha square mod 4; (1,w) integral basis."""

    def __init__(self, x, y, label):
        self.x, self.y, self.label = x, y, label
        self.fnorm = norm(x, y)
        assert 2 * x + y < 0 and self.fnorm > 0
        # At 2 the residue field is F4. Find b with alpha = b² mod 4.
        a, b = next(
            (a, b)
            for a in range(4)
            for b in range(4)
            if (a * a + 57 * b * b - x) % 4 == (2 * a * b + b * b - y) % 4 == 0
        )
        # T² - beta*T + (beta²-alpha)/4, beta=a+b*w, in F4.
        const = (a * a + 57 * b * b - x) // 4, (2 * a * b + b * b - y) // 4
        split = any(
            (i * i + j * j - a * i - b * j + const[0]) % 2 == 0
            and (j * j - a * j - b * i - b * j + const[1]) % 2 == 0
            for i in range(2)
            for j in range(2)
        )
        self.dyadic = 1 if split else -1

    def local(self, p, place):
        degree, r, _ = place
        if p == 2:
            return self.dyadic
        if degree == 2:  # quadratic symbol in F_{p²} is that of the norm in F_p
            return legendre(self.fnorm, p)
        return legendre(self.x + self.y * r, p)


def character_coefficients(primes, twist, with_psi, limit):
    # Euler factors of individual prime ideals. Ascending in-place unbounded
    # multiplication gives the geometric series, including the two split ideals.
    a = np.zeros(limit + 1, dtype=complex)
    a[1] = 1
    for p, places in primes.items():
        if p > limit:
            break
        for place in places:
            q = p ** place[0]
            if q > limit:
                continue
            h = twist.local(p, place) if twist else 1
            z = h * (ROOTS_OF_UNITY[place[2]] if with_psi else 1)
            if z:
                for n in range(q, limit + 1, q):
                    a[n] += z * a[n // q]
    return a


# Double-precision Mellin evaluation for the independent Riesz constants.
# The high-precision untwisted tests below use a separate quadrature.
_KH = 0.13
_COSH = np.cosh(np.arange(0, 9, _KH))
_GX, _GW = np.polynomial.legendre.leggauss(72)


def log_derivative(coeff, conductor, parity, degree, split=1.0):
    """Primitive entire character. Return L'/L(1), and theta inversion residual."""
    scale = sqrt(conductor) / (pi if degree == 2 else sqrt(pi))

    def theta(t):
        if degree == 1:
            top = int(scale * sqrt(46) / t)
            assert top < len(coeff)
            n = np.arange(1, top + 1)
            x = n * t / scale
            return np.sum(coeff[1 : top + 1] * x**parity * np.exp(-x * x))
        top = int(48 * scale / (2 * t))
        assert top < len(coeff)
        n = np.arange(1, top + 1)
        x = n * t / scale
        # K0(2x) = integral_0^infty exp(-2x cosh(v)) dv.
        cs = _COSH[2 * t / scale * _COSH < 48]
        if not len(cs) or not top:
            return 0.0
        terms = np.exp(-2 * x[:, None] * cs)
        k0 = _KH * (terms.sum(axis=1) - terms[:, 0] / 2)
        return np.sum(coeff[1 : top + 1] * x**parity * k0)

    def inferred_sign(t):
        return t * theta(t) / np.conj(theta(1 / t))

    sign = inferred_sign(1.31)
    inversion_error = max(abs(sign - inferred_sign(1.57)), abs(1 - abs(sign)))
    assert inversion_error < 1e-8, (conductor, sign, inversion_error)

    def integral(start, s):
        lo, hi = log(start), log(49 * max(scale, 1))
        u = lo + (hi - lo) * (_GX + 1) / 2
        h = np.array([theta(t) for t in np.exp(u)]) * np.exp(s * u)
        return (hi - lo) / 2 * np.array([np.sum(_GW * h), np.sum(_GW * h * u)])

    left, dleft = integral(split, 1)
    right, dright = integral(1 / split, 0)
    lam = left + sign * np.conj(right)
    dl = dleft - sign * np.conj(dright)
    # General completion N^(s/2) Gamma_R(s+parity)^degree
    arch_deriv = 0.5 * log(conductor) + degree / 2 * (
        float(mp.digamma((1 + parity) / 2)) - log(pi)
    )
    return dl / lam - arch_deriv, inversion_error


def add_prime_powers(weights, q, chi, e):
    """Bin one prime ideal's prime powers by their exact integer norm."""
    power, k = q, 1
    while power < len(weights):
        real = 1.0 if e * k % 3 == 0 else -0.5
        weights[power] += log(q) * real * (1 - chi**k)
        power *= q
        k += 1


def riesz_prefix(weights):
    norms = np.arange(1, len(weights))
    return np.cumsum(weights[1:] / norms) - np.cumsum(weights[1:]) / norms


def dirichlet_coeff(d, stop):
    return np.array([legendre(n, d) for n in range(stop + 1)])


def report_riesz(primes, exact):
    ys = np.arange(1, Y_GRID[-1] + 1)
    limit = len(exact) - 1
    dpsi, _ = log_derivative(np.array(exact), D, 0, 2)
    gamma_q = float(mp.euler)
    gamma_k = gamma_q + log_derivative(dirichlet_coeff(D, limit), D, 0, 1)[0].real
    twists = [CMTwist(-d, 0, f"−{d}") for d in (3, 7, 11, 19, 23, 43)]
    twists += [CMTwist(-11, 1, "w−11"), CMTwist(-35, 4, "4w−35")]
    print("| α | N(f) | Cψ | CK | CF | split check¹ |\n|---|---:|---:|---:|---:|---:|")
    all_rows = []
    envelope = []
    for twist in twists:
        conductor = D * twist.fnorm
        # Bound includes t=1/1.57 for the inversion check.
        stop = int(40 * sqrt(conductor) / pi) + 10
        weights = np.zeros((4, Y_GRID[-1] + 1))  # ψ, K, F and Q
        cs = []
        errors = []
        for with_psi in (True, False):
            coeff = character_coefficients(primes, twist, with_psi, stop)
            v1, err = log_derivative(coeff, conductor, 1, 2)
            v2, _ = log_derivative(coeff, conductor, 1, 2, split=1.27)
            errors.extend((abs(v1 - v2), err))
            cs.append(v1.real)
        cpsi, ck = cs[0] - dpsi.real, cs[1] - gamma_k - 1
        cf = None
        if twist.y == 0:
            d = -twist.x
            dq, _ = log_derivative(dirichlet_coeff(d, limit), d, 1, 1)
            cf = cpsi + dq.real - gamma_q - 1
        for p, places in primes.items():
            for place in places:
                q, chi = p ** place[0], twist.local(p, place)
                add_prime_powers(weights[0], q, chi, place[2])
                add_prime_powers(weights[1], q, chi, 0)
            if cf is not None:
                rational_chi = legendre(p, -twist.x)
                add_prime_powers(weights[3], p, rational_chi, 0)
                for factor in set(cubic_factors(p)):
                    f = len(factor) - 1
                    add_prime_powers(weights[2], p**f, rational_chi**f, 0)
        if cf is not None:
            # Verify the independent cubic factorization sum against zeta*Lpsi.
            assert np.max(abs(weights[2] - weights[0] - weights[3])) < 1e-11
        sums = [riesz_prefix(w) for w in weights[:3]]
        scaled = [
            np.sqrt(ys) * (sums[0] - cpsi),
            np.sqrt(ys) * (sums[1] - np.log(ys) - ck),
        ]
        if cf is not None:
            scaled.append(np.sqrt(ys) * (sums[2] - np.log(ys) - cf))
        bounds = []
        for sequence in scaled:
            j = Y_GRID[0] - 1 + np.argmax(abs(sequence[Y_GRID[0] - 1 :]))
            bounds.append(f"{abs(sequence[j]):.5f} at {ys[j]}")
        if cf is None:
            bounds.append("—")
        envelope.append(f"| {twist.label} | " + " | ".join(bounds) + " |")
        cfs = f"{cf:.8f}" if cf is not None else "—"
        err = max(errors)
        assert err < 1e-8
        print(
            f"| {twist.label} | {twist.fnorm} | {cpsi:.8f} | {ck:.8f} | {cfs} | {err:.1e} |"
        )
        for y in Y_GRID:
            j = y - 1
            rp = sums[0][j] - cpsi
            rk = sums[1][j] - log(y) - ck
            ftext = (
                "— | —"
                if cf is None
                else f"{sums[2][j]:.6f} | {sqrt(y) * (sums[2][j] - log(y) - cf):+.5f}"
            )
            all_rows.append(
                f"| {twist.label} | {y} | {sums[0][j]:.6f} | {rp:+.6f} | {sqrt(y) * rp:+.5f} | {sums[1][j]:.6f} | {sqrt(y) * rk:+.5f} | {ftext} |"
            )
    print("\n| α | y | Sψ | Rψ | √y Rψ | SK | √y RK | SF | √y RF |")
    print("|---|---:|---:|---:|---:|---:|---:|---:|---:|")
    print("\n".join(all_rows))
    print("\n| α | max √y abs(Rψ) | max √y abs(RK) | max √y abs(RF) |")
    print("|---|---:|---:|---:|")
    print("\n".join(envelope))


class _HeckeKernel:
    """H(t)=4 sum a_n K_0(2 pi n t / sqrt(D)); pure mpmath quadrature."""

    def __init__(self, coeffs, spacing=14, cutoff=138):
        self.scale = 2 * mp.pi / mp.sqrt(229)
        self.coeffs = coeffs
        self.spacing = spacing
        self.cutoff = cutoff
        # Smallest t used below is 1/2. This covers every retained n.
        assert len(coeffs) - 1 >= 2 * cutoff / self.scale
        self.cosh_nodes = [
            mp.cosh(mp.mpf(k) / spacing)
            for k in range(
                1 + int(mp.ceil(spacing * mp.acosh(2 * cutoff / self.scale)))
            )
        ]
        self.bits = mp.mp.prec + 8
        self.fixed_coeffs = [int(a) << self.bits for a in coeffs]

    def value(self, t):
        # K_0(x) = int_0^inf exp(-x cosh v) dv. Sum in n first via
        # Horner in q=exp(-x cosh v); binary fixed point avoids millions
        # of individually rounded, boxed mpf operations.
        x = self.scale * t
        total = 0
        for k, ch in enumerate(self.cosh_nodes):
            z = x * ch
            if z > self.cutoff:
                break
            last = int(self.cutoff / z)
            q = int(mp.ldexp(mp.exp(-z), self.bits))
            acc = 0
            for n in range(last, 0, -1):
                acc = self.fixed_coeffs[n] + ((acc * q) >> self.bits)
            term = (acc * q) >> self.bits
            total += term if k == 0 else 2 * term
        return 2 * mp.ldexp(mp.mpf(total), -self.bits) / self.spacing


def _mellin_grid(kernel, start, nodes, weights):
    """Four Gauss–Legendre panels in u=log(t), up to u=6."""
    halfwidth = (6 - start) / 8
    grid = []
    for panel in range(4):
        mid = start + (2 * panel + 1) * halfwidth
        for node, weight in zip(nodes, weights):
            u = mid + halfwidth * node
            grid.append((u, halfwidth * weight * kernel.value(mp.exp(u))))
    return grid


def _mellin(grid, s):
    return mp.fsum(w * mp.exp(s * u) for u, w in grid)


def run_kernel(coeffs):
    """Check the completed Hecke L-function from independently computed a_n."""
    with mp.workdps(50):
        kernel = _HeckeKernel(coeffs)
        ell = mp.log(mp.mpf("1.7"))
        nodes, weights = mp.gauss_quadrature(40, "legendre")
        base, right, left = [
            _mellin_grid(kernel, u, nodes, weights) for u in (mp.mpf(0), ell, -ell)
        ]

        # Both legs of the asymmetric split are separately integrated.
        def split(z):
            return _mellin(right, z) + _mellin(left, 1 - z)

        def symmetric(z):
            return _mellin(base, z) + _mellin(base, 1 - z)

        def gamma_factor(z):
            return (mp.sqrt(229) / mp.pi) ** z * mp.gamma(z / 2) ** 2

        fmt = mp.nstr
        print("\n### Completed functional equation\n")
        print(
            "| s | Λ(s), split 1 | absolute difference vs. Λ(1−s), split 1.7 | relative difference | same-s relative split difference |"
        )
        print("|---|---|---:|---:|---:|")
        for re, im in [("0.17", "0.71"), ("0.71", "3.25"), ("1.2", "5.1")]:
            s = mp.mpc(re, im)
            lhs = symmetric(s)
            err = abs(lhs - split(1 - s))
            rel = err / abs(lhs)
            same_s = abs(lhs - split(s)) / abs(lhs)
            assert max(rel, same_s) < mp.mpf("1e-32")
            print(
                f"| {re}+{im}i | {fmt(lhs, 31)} | {fmt(err, 4)} | {fmt(rel, 4)} | {fmt(same_s, 4)} |"
            )

        coarse_kernel = _HeckeKernel(coeffs, spacing=12, cutoff=125)
        ratios = [mp.mpf("1.25"), mp.mpf("1.7"), mp.mpf(2)]
        direct_err = max(
            abs(kernel.value(t) - coarse_kernel.value(1 / t) / t) / abs(kernel.value(t))
            for t in ratios
        )
        assert direct_err < mp.mpf("1e-30")
        print(
            f"\nMax relative theta-inversion error at t=1.25, 1.7, 2: {fmt(direct_err, 4)}."
        )

        # Independently call the special function rather than its cosh quadrature.
        t = mp.mpf(3)
        direct_k0 = 4 * mp.fsum(
            coeffs[n] * mp.besselk(0, kernel.scale * n * t)
            for n in range(1, 97)
            if coeffs[n]
        )
        bessel_err = abs(direct_k0 - kernel.value(t)) / abs(direct_k0)
        assert bessel_err < mp.mpf("1e-40")
        print(
            f"Direct mpmath.besselk sum at t=3, n≤96: relative discrepancy {fmt(bessel_err, 4)}."
        )

        # This Dirichlet series evaluation does not use the functional equation.
        s = mp.mpc("16.0", "2.0")
        series = mp.fsum(
            a * mp.exp(-s * mp.log(n)) for n, a in enumerate(coeffs) if a and n
        )
        nmax = len(coeffs) - 1
        tail = 2 * mp.mpf(nmax) ** (mp.mpf("1.5") - s.real) / (s.real - mp.mpf("1.5"))
        err = abs(series - split(1 - s) / gamma_factor(s))
        assert err < mp.mpf("1e-30")
        print(
            f"Direct L(16+2i) through n={nmax} vs. reflected split: "
            f"absolute error {fmt(err, 4)}, direct-series tail bound {fmt(tail, 4)}."
        )

        alpha, beta, _ = sorted(mp.polyroots([1, 0, -4, -1]))
        regulator = abs(
            mp.log(abs(alpha)) * mp.log(abs(beta + 2))
            - mp.log(abs(beta)) * mp.log(abs(alpha + 2))
        )
        l_one = symmetric(1) / gamma_factor(1)
        residue = 4 * regulator / mp.sqrt(229)
        assert abs(l_one - residue) < mp.mpf("1e-30")
        print(
            f"\nR_F = {fmt(regulator, 39)}; L(1) = {fmt(l_one, 39)}; "
            f"|L(1) − 4R_F/√229| = {fmt(abs(l_one - residue), 4)}."
        )

        eps = (15 + mp.sqrt(229)) / 2
        real_quadratic_sum = mp.fsum(
            (1 if pow(a, 114, 229) == 1 else -1) * mp.log(2 * mp.sin(mp.pi * a / 229))
            for a in range(1, 229)
        )
        quadratic_h = -real_quadratic_sum / (2 * mp.log(eps))
        assert abs(quadratic_h - 3) < mp.mpf("1e-40")
        print(
            f"Quadratic class-number cross-check from the finite log-sine sum: "
            f"h_K = {fmt(quadratic_h, 35)}."
        )

        half = mp.mpf("0.5")
        line_samples = [split(half + 1j * t) for t in (1, 4, 8, 11)]
        realness = max(abs(value.imag) / abs(value) for value in line_samples)
        assert realness < mp.mpf("1e-27")
        print(
            f"Relative imaginary part of asymmetric Λ(½+it), maximum over t=1,4,8,11: "
            f"{fmt(realness, 4)}."
        )
        cos_grid = [(u, 2 * w * mp.exp(u / 2)) for u, w in base]

        def real_completed(t):
            return mp.fsum(w * mp.cos(t * u) for u, w in cos_grid)

        print("\n### Positive critical-line zeros\n")
        print(
            "| ordinate (rounded) | Z(t−10⁻¹⁰) | Z(t+10⁻¹⁰) | abs L(½+it), split 1.7 at rounded t |"
        )
        print("|---:|---:|---:|---:|")
        left_t = mp.mpf(0)
        left_val = real_completed(left_t)
        zeros = 0
        for j in range(1, 161):
            t = mp.mpf(j) / 8
            val = real_completed(t)
            if val * left_val < 0:
                root = mp.findroot(real_completed, (left_t, t))
                assert left_t < root < t
                ordinate = fmt(root, 34)
                center = mp.mpf(ordinate)
                delta = mp.mpf("1e-10")
                lo, hi = center - delta, center + delta
                zlo = real_completed(lo) / abs(gamma_factor(half + 1j * lo))
                zhi = real_completed(hi) / abs(gamma_factor(half + 1j * hi))
                assert zlo * zhi < 0
                z = half + 1j * center
                residual = abs(split(z) / gamma_factor(z))
                assert residual < mp.mpf("1e-27")
                print(
                    f"| {ordinate} | {fmt(zlo, 5)} | {fmt(zhi, 5)} | {fmt(residual, 4)} |"
                )
                zeros += 1
                if zeros == 8:
                    break
            left_t, left_val = t, val
        assert zeros == 8

        coarse_nodes, coarse_weights = mp.gauss_quadrature(32, "legendre")
        coarse_grid = _mellin_grid(
            coarse_kernel, mp.mpf(0), coarse_nodes, coarse_weights
        )
        check_s = mp.mpc("0.37", "4.5")
        coarse = _mellin(coarse_grid, check_s) + _mellin(coarse_grid, 1 - check_s)
        refinement = abs(coarse - symmetric(check_s)) / abs(symmetric(check_s))
        assert refinement < mp.mpf("1e-27")
        print(
            f"\nScan mesh 1/8 from t=0 through {fmt(t, 5)}. "
            f"Relative refinement change at s=0.37+4.5i: {fmt(refinement, 4)}."
        )

        # CCW polygon sampled on two nested meshes. This is an empirical
        # argument-principle check, not an interval enclosure of the image.
        corners = [
            mp.mpc(-1, 0),
            mp.mpc(2, 0),
            mp.mpc(2, t),
            mp.mpc(-1, t),
            mp.mpc(-1, 0),
        ]
        boundary = []
        for a, b in pairwise(corners):
            steps = 2 * int(mp.ceil(8 * abs(b - a)))
            for k in range(steps):
                boundary.append(symmetric(a + (b - a) * k / steps))
        for stride in (2, 1):
            values = boundary[::stride]
            increments = [
                mp.arg(b / a) for a, b in zip(values, values[1:] + values[:1])
            ]
            winding = mp.fsum(increments) / (2 * mp.pi)
            assert abs(winding - zeros) < mp.mpf("1e-30")
            print(
                f"Rectangle winding on {len(values)} boundary segments: "
                f"{fmt(winding, 7)}; largest observed phase increment "
                f"{fmt(max(map(abs, increments)), 4)} radians."
            )


def report_arithmetic(primes, coeff):
    print("### Arithmetic invariants\n")
    print("| ideal representative | ψ | reduced forms [a,b,c] in its cycle |")
    print("|---|---|---|")
    cycles = reduced_cycles()
    for (ideal, value), forms in zip(
        (("O_K", "1"), ("(3,w)", "ω"), ("(3,w−1)", "ω²")), cycles
    ):
        print(f"| {ideal} | {value} | {', '.join(str(form) for form in forms)} |")
    assert norm(15, 2) == 27 and norm(7, 1) == -1
    assert not list(norm_generators(3))
    print("\nε = 7+w, N(ε) = −1. The norm of 15+2w is 27.")
    print("Exact a₁ through a₂₄:", ", ".join(map(str, coeff[1:25])))
    print("\n### Local Euler factors\n")
    report_euler(primes)


SOURCE = Path("/home/user/alpoge-statements/Research/sources/grh-lean")
KINDS = ("A", "B-direct", "B-trans")


def directory_totals(records):
    """Recalculate each directory recursively. Entry files count once."""
    by_dir = {}
    for name, loc, kind, cyclic, action in records:
        for parent in Path(name).parents:
            by_dir.setdefault(str(parent), []).append((loc, kind, cyclic, action))
    lines = []
    for directory, rows in sorted(by_dir.items()):
        files = len(rows)
        loc = sum(r[0] for r in rows)
        cells = []
        groups = [[r for r in rows if r[1] == kind] for kind in KINDS]
        groups.append([r for r in rows if r[1] != "A"])
        groups.append([r for r in rows if r[3]])
        groups.append([r for r in rows if r[2]])
        for subgroup in groups:
            count = len(subgroup)
            size = sum(r[0] for r in subgroup)
            cells.append(
                f"{count} ({100 * count / files:.1f}%) · {size} ({100 * size / loc:.1f}%)"
            )
        lines.append(f"| `{directory}` | {files} | {loc} | " + " | ".join(cells) + " |")
    return lines


def check_census(report, verbose=False):
    """Audit all physical source files against the manuscript's semantic decisions."""
    text = report.read_text()
    records = []
    for line in text.splitlines():
        parts = line.split(" | ", 5)
        if len(parts) == 6 and parts[2] in KINDS:
            name = parts[0].removeprefix("| ").strip("`")
            assert all(flag in ("yes", "—") for flag in parts[3:5])
            assert parts[4] != "yes" or parts[3] == "yes"
            records.append(
                (name, int(parts[1]), parts[2], parts[4] == "yes", parts[3] == "yes")
            )
    source_files = set()
    for edition in ("grh", "grh-compact"):
        src = SOURCE / edition / "src"
        for folder in ("New", "Lib"):
            source_files.update((src / folder).rglob("*.lean"))
        source_files.update(
            (src / "Main.lean", src / "Statements.lean", src.parent / "Challenge.lean")
        )
    assert len(source_files) == len(records)
    assert source_files == {SOURCE / name for name, *_ in records}
    for name, loc, *_ in records:
        assert len((SOURCE / name).read_text().splitlines()) == loc, name
    totals = directory_totals(records)
    documented = text.splitlines()
    for row in totals:
        assert documented.count(row) == 1, row
    if verbose:
        print("\n".join(totals))
    print(
        f"Census verified: {len(records)} source files, {sum(r[1] for r in records)} lines, {len(totals)} directory totals."
    )


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--census", action="store_true", help="print and check every census subtotal"
    )
    args = parser.parse_args()
    manuscript = Path(__file__).with_name("GATE_B2_ERH_RESULTS.md")
    if args.census:
        check_census(manuscript, verbose=True)
    else:
        primes = prime_data(Y_GRID[-1])
        coefficients = exact_coefficients(primes, Y_GRID[-1])
        report_arithmetic(primes, coefficients)
        run_kernel(coefficients[:1001])
        print("\n### Inert-prime Riesz sums\n")
        report_riesz(primes, coefficients)
        if manuscript.exists() and SOURCE.is_dir():
            check_census(manuscript)
