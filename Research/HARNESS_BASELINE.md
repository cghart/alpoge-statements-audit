# Phase 2 Falsification Harness — Baseline Verification & Usage Guide

**Script:** [falsify_harness.py](file:///home/user/alpoge-statements/Research/falsify_harness.py)  
**Environment:** Python 3.12.3 (`mpmath 1.3.0`, `numpy 2.4.5`, `sympy 1.14.0`; pure-Python fallbacks included)  
**Total Self-Test Runtime:** **0.222s** (`python3 Research/falsify_harness.py`)

---

## 1. Suite Architecture & Mapping to `StatementsOnly/`

| Module | Lean Target | What It Evaluates / Falsifies | Wall Time |
| :--- | :--- | :--- | :---: |
| **(a) Extremal *abc* & Szpiro** | [AbcInequalityRationals.lean](file:///home/user/alpoge-statements/StatementsOnly/AbcInequalityRationals.lean) | 10 curated high-quality *abc* triples (Reyssat, De Weger, Nitaj, Browkin–Brzeziński, Oesterlé/Lehmer, classics), 12 Mersenne triples $1 + (2^k - 1) = 2^k$, 6 Fermat-base-3 triples $1 + (3^{2^k} - 1) = 3^{2^k}$, and 15 Szpiro / Frey–Hellegouarch elliptic curves. | `0.001s` |
| **(b) Extremal Approximations** | [EffectiveRoth.lean](file:///home/user/alpoge-statements/StatementsOnly/EffectiveRoth.lean) | High-precision continued-fraction convergents $p/q$, partial quotients $a_k$, and effective exponents $\mu_{\mathrm{eff}} = -\frac{\log|\alpha - p/q|}{\log q}$ for $\sqrt{2}$, $\varphi$, $\sqrt[3]{2}$, $2^{1/d}$ ($d \in \{4,5,7\}$), and real roots of $x^d - x - 1$ ($d \in \{3,4,5,7\}$), plus exact $\log_2(\mathrm{rothExplicitThreshold}(e, n))$. | `0.029s` |
| **(c) Genus-0 `IsMarkedDisc` & `PolarFormsLe`** | [SharpMordellConjecture.lean](file:///home/user/alpoge-statements/StatementsOnly/SharpMordellConjecture.lean) | Exact `diffHeight` and optimal marked-disc radii $(\mu_\infty, \{\nu_p\})$ over $\mathbb{Q}$ for $A = \mathbb{Q}[X^{-1}]$; vectorized 2D quadrature of the `HasUnitMass` integral $I(\lambda; r_1, r_2, r_3, m)$ (accurate to $\sim 10^{-16}$ symmetry even for $\lambda \sim 10^{-15}$); exact finite-place `IsIntegralForm` logarithmic pluriforms $\theta_p$ and global `PolarFormsLe` LHS. | `0.005s` |
| **(d) Dedekind Zeta & $L$-Functions** | [ExtendedRiemannHypothesis.lean](file:///home/user/alpoge-statements/StatementsOnly/ExtendedRiemannHypothesis.lean) | $\zeta_F(s) = \zeta(s) L(s, \chi_D)$ for $\mathbb{Q}(i)$, $\mathbb{Q}(\sqrt{-3})$, $\mathbb{Q}(\sqrt{5})$ via Hurwitz zeta / digamma at $s=1$, and $\zeta_{\mathbb{Q}(\sqrt[3]{2})}(s) = \zeta(s) L(s, \rho_2)$ via the exact incomplete-Gamma functional-equation series for the $S_3$ Artin representation $\rho_2$ (conductor $108$). Verifies Euler products, analytic class-number formulas, functional equations, and critical-line zeros. | `0.186s` |

---

## 2. Baseline Verification Output

Command:
```bash
python3 Research/falsify_harness.py
```

Captured output:
```text
==============================================================================
Phase 2 Falsification Harness — Baseline Verification Run
Backends: mpmath=True, numpy=True, sympy=True
==============================================================================

[1/4] Extremal abc Triples & Szpiro Elliptic Curves
  Verified 28 abc triples (10 curated + 12 Mersenne + 6 Fermat-base-3).
  Triple                         q(a,b,c)      log c    log rad   K_min(0.1)
  Reyssat (1987)                  1.62991    15.6775     9.6186    1.635e+02
  De Weger (1987)                 1.62599    17.6916    10.8805    3.058e+02
  Browkin-Brzezinski / Nitaj      1.52700    22.5117    14.7425    5.419e+02
  Nitaj (1993a)                   1.62349    36.1524    22.2683    1.155e+05
  Nitaj (1993b)                   1.58076    22.8337    14.4448    1.037e+03
  Oesterle / Lehmer               1.56789     8.3837     5.3471    1.220e+01
  Classic 1+2400=2401             1.45567     7.7836     5.3471    6.698e+00
  Classic 3+125=128               1.42657     4.8520     3.4012    3.037e+00
  Classic 1+512=513               1.31757     6.2403     4.7362    2.802e+00
  Classic 1+8=9                   1.22629     2.1972     1.7918    1.254e+00
  Fermat-base-3 family 1+(3^(2^k)-1)=3^(2^k): max q = 1.29203, v_2(b)=k+2 verified.
  Verified 15 Szpiro / Frey-Hellegouarch curves:
  Curve                               Szpiro sigma  log|Delta|      log N
  Frey(Browkin-Brzezinski / Nitaj)         8.46189    124.7492    14.7425
  Frey(Nitaj (1993a))                      7.15385    159.3043    22.2683
  Frey(De Weger (1987))                    6.87586     74.8127    10.8805
  Frey(Nitaj (1993b))                      6.72079     97.0806    14.4448
  Frey(Reyssat (1987))                     5.39648     66.8688    12.3912
  LMFDB 11a1 (X_0(11))                     5.00000     11.9895     2.3979
  Sanity falsification (K=1, eps=0.5): caught 6 counterexamples. (0.001s)

[2/4] Extremal Rational Approximations (EffectiveRoth)
  Target             deg  H_1  max a_k  max mu_eff           at q
  sqrt(2)              2    3        2     3.54311              2
  phi (x^2-x-1)        2    3        1     3.08273              2
  cbrt(2)              3    3       14     3.32765              4
  2^(1/4)              4    3       40     3.02673             37
  2^(1/5)              5    3       52     2.64289              7
  2^(1/7)              7    3       48     2.68799            269
  root(x^3-x-1)        3    3      141     4.32747              3
  root(x^4-x-1)        4    3       38     2.96600              9
  root(x^5-x-1)        5    3       42     4.10672              6
  root(x^7-x-1)        7    3       13     2.91194              9
  EffectiveRoth threshold log2(e=3,n=1) = 1.2089e+24; sanity falsification caught 116 hits. (0.029s)

[3/4] Genus-0 IsMarkedDisc & PolarFormsLe Evaluators over Q
  Triple                         disc_h   diff_h     I(a/c)  LHS/m(m=3)  LHS/m(m=6)    log c  log rad
  Reyssat (1987)                14.9843  15.6775  5.368e+05      9.0808     11.4182  15.6775   9.6186
  De Weger (1987)               16.9984  17.6916  1.314e+05     11.7986     13.7570  17.6916  10.8805
  Browkin-Brzezinski / Nitaj    21.8186  22.5117  1.196e+02     20.1198     20.2867  22.5117  14.7425
  Nitaj (1993a)                 35.4593  36.1524  3.988e+08     26.2504     30.1145  36.1524  22.2683
  Nitaj (1993b)                 22.1406  22.8337  2.291e+06     15.5114     18.2271  22.8337  14.4448
  Oesterle / Lehmer              7.6905   8.3837  6.495e+03      3.9943      5.1627   8.3837   5.3471
  Symmetry check I(0.2) == I(0.8) = 82.46707559 (rel err 1.72e-16). (0.005s)

[4/4] Dedekind Zeta & Dirichlet / Artin L-Functions (ERH)
  Field           L(1,chi) err  Euler(3) err      FE err   1st zero t_1
  Q(i)                0.00e+00      1.78e-08    4.47e-19   6.0209489047
  Q(sqrt(-3))         0.00e+00      1.60e-08    4.47e-19   8.0397371557
  Q(sqrt(5))          0.00e+00      1.56e-08    1.73e-18   6.6484533447
  Q(cbrt(2))          0.00e+00      1.87e-08    1.23e-18   4.5401211545
  Dedekind zeta / L-function checks passed. (0.186s)

==============================================================================
ALL SELF-TESTS PASSED in 0.222s
==============================================================================
```

---

## 3. Key Numerical Observations for Stage B

1. **Genus-0 `IsMarkedDisc` vs. `diffHeight`:** For coprime $a + b = c$ with marked points $\alpha = (0, a, c)$ on $\mathbb{A}^1_{\mathbb{Q}}$, the optimal $k=1$ separating marked-disc radii satisfy $|\mu_\infty|_\infty = 2/c$ and $|\nu_p|_p = 1$ for all primes $p$, giving `disc_height = log(c) - log(2) = diffHeight(α) - log(2)`.
2. **Genus-0 `PolarFormsLe` recovers *abc* quantitatively:** At every finite prime $p$, choosing $\theta_p = (d\log(u/(u-c)))^m$ when $p \nmid c$ and $\theta_p = (d\log(u/(u-a)))^m$ when $p \mid c$ satisfies `IsIntegralForm` with $|\theta_p(0)|_p = 1$ everywhere ($\sum_p \log|\theta_p(0)|_p = 0$). At $\infty$, taking $\eta_\infty = C_\infty (du)^m / (u^{r_1}(u-a)^{r_2}(u-c)^{r_3})$ with `HasUnitMass` gives $\frac{1}{m}\log|\eta_\infty(0)|_\infty = \log c - \frac{1}{2}\log I(a/c; r_1, r_2, r_3, m)$, which already exceeds $\log\mathrm{rad}(abc)$ at $m = 6$, $(r_1, r_2, r_3) = (5, 2, 5)$ for Reyssat ($11.42 > 9.62$), De Weger ($13.76 > 10.88$), Browkin–Brzeziński ($20.29 > 14.74$), and Nitaj ($30.11 > 22.27$), and approaches $\log c$ as $m \to \infty$.
3. **Extremal Szpiro Ratios:** Among the Frey–Hellegouarch curves, `Frey(Browkin-Brzezinski / Nitaj)` reaches $\sigma = 8.46189$ (since $2^{30} \mid b$ triggers the minimal $v_2 \ge 5$ reduction), while `Frey(Nitaj 1993a)` reaches $\sigma = 7.15385$.
4. **Non-Galois Cubic $\mathbb{Q}(\sqrt[3]{2})$:** The $S_3$ Artin $L$-function $L(s, \rho_2) = \zeta_{\mathbb{Q}(\sqrt[3]{2})}(s)/\zeta(s)$ satisfies the analytic class-number identity $L(1, \rho_2) = \frac{\pi \log(1 + \sqrt[3]{2} + \sqrt[3]{4})}{3\sqrt{3}}$ to `0.00e+00`, the functional equation $\Lambda(s, \rho_2) = \Lambda(1-s, \rho_2)$ to `1.23e-18`, and has its first critical-line zero at $s = \frac{1}{2} + 4.5401211545i$.

---

## 4. Programmatic Usage Guide (Stage B Falsification)

Import `Research/falsify_harness.py` from any Stage B script or interactive Python session to test candidate bounds in milliseconds:

```python
import sys
sys.path.insert(0, "Research")
import falsify_harness as fh
from fractions import Fraction

# 1. Test a candidate abc bound c <= K(eps) * rad(abc)^(1 + eps)
fails = fh.test_abc_candidate_bound(lambda eps: 10.0 ** (1.0 / eps), eps_list=(0.1, 0.25, 0.5))

# 2. Test a candidate EffectiveRoth log(q) threshold
roth_fails = fh.test_roth_candidate_bound(lambda deg, h1, n: 2.0 * deg * (n + 1), n_list=(1, 2, 5))

# 3. Check candidate genus-0 marked-disc radii (mu_inf, {p: |nu_p|_p})
pts = (Fraction(0), Fraction(2), Fraction(23**5))
ok, h = fh.check_candidate_disc_radii(pts, mu_inf=2.0 / (23**5), nu_primes={})

# 4. Evaluate HasUnitMass / PolarFormsLe for any abc triple and weight m
pf = fh.evaluate_polar_forms_abc(fh.CURATED_ABC_TRIPLES[0], m=10, exponents=(9, 2, 9))

# 5. Evaluate Dedekind zeta / Artin L-function anywhere in C
val = fh.dedekind_zeta_cbrt2(0.5 + 4.5401211545j)
```
