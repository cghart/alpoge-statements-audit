# Stage C Gate C1′ · Genuine $E \neq \mathbb{Q}$ & $\Lambda$-Ring `TwistedStepanovCertificate` Audit

Companion script: `Research/gate_c1_number_field_abc.py` (deterministic self-tests exit `0` in ~2.2 s; `--full` outputs every minimal polynomial, exact norm expression, local splitting/Newton valuation, and slack decomposition).
Cross-verified against `Research/StageBBridges.lean` (`TwistedStepanovCertificate`, `certificate_bound`, `perPrimeTwistedStepanov_iff_elementary`) and `Research/falsify_harness.py`.

---

## 0. Executive Verdict

**Overall C1′ Verdict — KILL for all 29 tested $E \neq \mathbb{Q}$ single-element witnesses, coupled with a Sharpened Structural Obstruction Theorem.**

1. **No tested $E \neq \mathbb{Q}$ witness passes all gates simultaneously.** Across 29 explicit algebraic witnesses spanning all three target families (Frey 4-torsion / 2-isogeny extensions, $m$-pluriform algebraic evaluation / Fekete-point Grams over Belyi cubic and 4-torsion fields, and $\Lambda$-ring / Fermat-quotient / Witt-vector radical jets) tested on all **27 distinct extremal *abc* triples** (`135` `(triple, p)` pairs; `129` multiplicative Frey places) plus **29 even Mersenne stress triples** $1 + (2^k - 1) = 2^k$ ($k = 4, 6, \dots, 60$; `181` `(triple, p)` pairs; union `45` distinct triples), every construction fails at least one of `(C1-p)`, `(C1-int)`, or `(C1-∞)` / `K1c`.
2. **The Three-Corner Trilemma holds over genuine $E \neq \mathbb{Q}$ fields.** Every *pair* of the three certificate inequalities is simultaneously satisfied with zero failures across all 45 triples by an explicit non-rational algebraic witness, while the third inequality fails systematically:
   - Pass `(C1-int)` + `(C1-∞)` / `K1c`, **KILL `(C1-p)`**: e.g. `A1`, `A2.single`, `A3` (degree up to 8 in $\mathbb{Q}(E_\lambda[4])$), `B1.point.m2..6`, `B1.bergman.m4` (degree 3 in the Belyi cubic field), and `B2.m2..6`.
   - Pass `(C1-p)` + `(C1-int)`, **KILL `(C1-∞)` & `K1c`**: `B2.m3.clear` and `B2.m6.clear` (genuine degree-4 algebraic integers in $\mathbb{Q}(E_\lambda[4])$: `0/0/27` corpus, `0/0/29` stress, Mersenne slope `+27/10 = +2.70`), and `C1.product` (`0/0/27` corpus, `0/0/29` stress, Mersenne secant `+3417.03`, lower bound $\ge 39/20$).
   - Pass `(C1-p)` + `(C1-∞)` / `K1c`, **KILL `(C1-int)`**: `A4.weber2` (genuine degree-2 2-isogeny modular quotient in $\mathbb{Q}(\sqrt{bc}) \subset \mathbb{Q}(E_\lambda[4])$: `0/27/0` corpus, `0/29/0` stress, Mersenne slope `-61/20 = -3.05`, failing `(C1-int)` on every triple at primes dividing $16bc + a^2$).
3. **Exact Structural Obstruction (Theorem 6.1, Norm-Descent & Slack Decomposition).** Under `K-SS` (one fixed global $G \in E^\times$ with refactorings $G = G_p R_p$ in $E$), the product formula $\sum_{\sigma : E \hookrightarrow \mathbb{C}} \log \|\sigma G\| + \sum_{\mathfrak{p}} \log |G|_{\mathfrak{p}} = 0$ holds identically, and the normalized archimedean slack decomposes **exactly** as
   $$S(G) := \frac{1}{[E:\mathbb{Q}] w} \sum_{\sigma : E \hookrightarrow \mathbb{C}} \log \|\sigma G\| - \log(ab) - \varepsilon \log c = \Delta_{\mathrm{abc}}(a,b,c;\varepsilon) + \Delta_{\mathrm{bad}}(G) + \Delta_{\mathrm{out}}(G),$$
   where `(C1-p)` forces $\Delta_{\mathrm{bad}}(G) \ge 0$ and `(C1-int)` forces $\Delta_{\mathrm{out}}(G) \ge 0$. Any valid certificate automatically descends via $N = |N_{E/\mathbb{Q}}(G)| \in \mathbb{Z}_{>0}$ to an explicit rational integer divisible by $\prod_{p \mid abc} p^{\lceil [E:\mathbb{Q}] w (v_p(abc)-1) \rceil}$ with minimal outside numerator and zero outside poles. Passing to $E \neq \mathbb{Q}$, multiplying by global units $\mathcal{O}_E^\times$, rescaling by transcendental `HasUnitMass` constants, or taking $p$-th Witt/Kummer roots cannot evade this identity.

| Family | Witnesses tested | K-SS | `(C1-p)` | `(C1-int)` | `(C1-∞)` / `K1c` | Verdict |
|---|---:|---|---|---|---|---|
| **C1′-A** (Frey 4-torsion $\mathbb{Q}(E_\lambda[4])$, $d \in \{4,8\}$) | 6 | PASS | `A4.weber2` PASS (`0/135`); `A1`–`A3.clear` KILL | `A1`–`A3.clear` PASS; `A4.weber2` KILL (`27/27`) | `A1`, `A2.single`, `A3`, `A4.weber2` PASS; `A2` (`+9/20`), `A3.clear` (`+1/5`) KILL | **KILL** |
| **C1′-B1** (Belyi cubic $2t^3 - 3t^2 + \lambda = 0$, $d = 3$) | 11 | PASS | ALL KILL (`54`–`67/135`) | ALL PASS (`0/27`) | ALL PASS (slopes `-21/20` to `-41/20`) | **KILL** |
| **C1′-B2** (4-torsion Fekete Gram over $\mathbb{Q}(E_\lambda[4])$, $d \in \{4,8\}$) | 10 | PASS | `B2.m3.clear`, `B2.m6.clear` PASS (`0/135`); others KILL | ALL PASS (`0/27`) | Un-cleared + `m4.clear` PASS; `m2/m5.clear` (`+19/20`), `m3/m6.clear` (`+27/10`) KILL | **KILL** |
| **C1′-C** ($\Lambda$-ring / Fermat-quotient / Witt radical jets) | 2 | PASS | `C1.product` PASS (`0/135`); `C2.roots` KILL (`13/135`) | ALL PASS (`0/27`) | BOTH KILL (`C1`: `+3417` secant; `C2`: `+16.42` secant, $\ge 9/20$) | **KILL** |

---

## 1. Exact Mathematical Definitions, Normalization & Corpus

### 1.1 Alignment with `Research/StageBBridges.lean`

For a coprime positive triple $a + b = c$ ($\lambda = a/c$, $1 - \lambda = b/c$), a `TwistedStepanovCertificate ε K a b` consists of a number field $E / \mathbb{Q}$ of degree $d = [E : \mathbb{Q}]$, one fixed nonzero element $G \in E^\times$, a weight $w > 0$, and per-prime refactorings $G = G_p \cdot R_p$ in $E$ (`refactor`, enforcing `K-SS`) satisfying:

- **`(C1-∞)`**: $\displaystyle \sum_{\sigma : E \hookrightarrow \mathbb{C}} \log \|\sigma G\| \le d \cdot w \cdot \bigl(\log(ab) + \varepsilon \log c + \log K\bigr)$, where by `sum_log_embeddings` the LHS is identically $\log |N_{E/\mathbb{Q}}(G)|$.
- **`(C1-p)`**: For every prime $p \mid abc$, local Frobenius and ratio bounds adding up (`local_bound`) to
  $$\sum_{\mathfrak{p} \mid p} \log |G|_{\mathfrak{p}} = -v_p\bigl(N_{E/\mathbb{Q}}(G)\bigr) \log p \le -d \cdot w \cdot (v_p(abc) - 1) \log p.$$
  Equivalently, the normalized local margin
  $$m_p(G) := \frac{v_p(N_{E/\mathbb{Q}}(G))}{d w} - (v_p(abc) - 1)$$
  must satisfy $m_p(G) \ge 0$ for every $p \mid abc$.
- **`(C1-int)`**: For every finite place $\mathfrak{p} \in \mathrm{FinitePlace}\, E$ above no prime dividing $abc$, $|G|_{\mathfrak{p}} \le 1$.

Following Gate B1 (`Research/gate_b1_abc.py`), all numerical audits fix $\varepsilon = 1/20$ and test `(C1-∞)` at $K = 1$ via exact rational power comparison $|N|^{20} \le (ab)^{20 d w} c^{d w}$ (or directed interval arithmetic for astronomically large Witt products) together with the normalized archimedean slack
$$S(G) := \frac{\log |N_{E/\mathbb{Q}}(G)|}{d w} - \log(ab) - \frac{1}{20} \log c.$$
Gate `K1c` requires $S(G)$ not to grow proportionally to $+\log c$ along the even Mersenne family $1 + (2^k - 1) = 2^k$.

### 1.2 Exact Local Integrality Criterion for `(C1-int)` (Split-Prime Subtlety)

A critical distinction between $E = \mathbb{Q}$ and $E \neq \mathbb{Q}$ is that **`(C1-int)` is strictly stronger than $v_q(N_{E/\mathbb{Q}}(G)) \ge 0$** at a split prime $q \nmid abc$, because conjugate places $\mathfrak{p}_1, \mathfrak{p}_2 \mid q$ can have cancelling valuations $+e$ and $-e$.

> **Lemma (Minimal-Polynomial Criterion for `(C1-int)`).** Let $G \in E^\times$ and $q$ a rational prime. Then $|G|_{\mathfrak{p}} \le 1$ for every finite place $\mathfrak{p} \mid q$ of $E$ if and only if the monic minimal polynomial $m_G(X) \in \mathbb{Q}[X]$ of $G$ lies in $\mathbb{Z}_{(q)}[X]$.

*Proof.* The integral closure of $\mathbb{Z}_{(q)}$ in $E$ is the intersection of the valuation rings $\mathcal{O}_{E,\mathfrak{p}}$ over $\mathfrak{p} \mid q$. Hence $|G|_{\mathfrak{p}} \le 1$ for all $\mathfrak{p} \mid q$ iff every conjugate of $G$ in $\overline{\mathbb{Q}}_q$ has nonnegative $q$-adic valuation, iff the elementary symmetric functions of its conjugates—the coefficients of $m_G(X)$—lie in $\mathbb{Z}_{(q)}$. Conversely, a root of a monic polynomial in $\mathbb{Z}_{(q)}[X]$ cannot have negative valuation, as its leading term would have uniquely minimal valuation. $\square$

`Research/gate_c1_number_field_abc.py` tests this criterion directly in `regressions()` on $G = \frac{2+i}{2-i} = \frac{3+4i}{5} \in \mathbb{Q}(i)^\times$ (minimal polynomial $X^2 - \frac{6}{5} X + 1$): its norm is $1$, yet its $5$-adic Newton polygon gives slopes $\{-1, +1\}$ at the two split primes above $5$, so `integral_outside` returns `5` and rejects `(C1-int)` on `1 + 8 = 9`.

### 1.3 Deduplicated Corpus & Mersenne Stress Set

- **Harness corpus:** `CURATED_ABC_TRIPLES + family_mersenne() + family_fermat_base3()` from `Research/falsify_harness.py` contains 28 rows with one exact duplicate: `Classic 1+8=9` equals `1+(3^(2^1)-1)=3^(2^1)`. Deduplicating by `(a, b, c)` yields exactly **27 distinct extremal triples**, comprising **135 `(triple, p)` pairs** (`61` with $v_p(abc) \ge 2$) and **129 multiplicative Frey places**.
- **Mersenne stress family:** $1 + (2^k - 1) = 2^k$ for all 29 even exponents $k = 4, 6, 8, \dots, 60$, comprising **181 `(triple, p)` pairs** (`43` with $v_p(abc) \ge 2$).
- **Union:** 45 distinct triples (`11` even Mersenne triples $k \in \{4,6,8,10,12,16,18,20,24,30,36\}$ lie in both sets).

---

## 2. Master Summary Table (All 29 Witnesses Across 45 Triples)

Exact output of `python3 Research/gate_c1_number_field_abc.py` ($\varepsilon = 1/20$, $K = 1$). Failure columns report `(C1-p)` failures (count of `(triple, p)` pairs) / `(C1-int)` failures (triples) / `(C1-∞)` failures at $K = 1$ (triples). Columns `S4`, `S30`, `S60` report even-Mersenne slack at $k = 4, 30, 60$; `secant` is $(S_{60} - S_{30})/(30 \log 2)$; `limit` is the exact analytic limit of $S/\log c$ (or rigorous lower bound for Family C).

| Witness | $w$ | Corpus `p/int/inf` | Stress `p/int/inf` | $\deg G$ | $[E:\mathbb{Q}]$ | $S_4$ | $S_{30}$ | $S_{60}$ | Secant | Analytic limit |
|---|---:|---|---|---|---|---:|---:|---:|---:|---|
| `A1` | 1 | `61/0/0` | `43/0/0` | 2 | 4,8 | -2.84668 | -21.83414 | -43.66827 | -1.05000 | `-21/20` |
| `A2.single` | 1 | `58/0/0` | `43/0/0` | 2 | 4,8 | -1.46039 | -11.43693 | -22.87386 | -0.55000 | `-11/20` |
| `A2` | 1 | `16/0/27` | `7/0/29` | 2,4 | 4,8 | +1.02452 | +9.35746 | +18.71497 | +0.45000 | `+9/20` |
| `A3` | 1 | `51/0/0` | `36/0/0` | 4,8 | 4,8 | -4.52066 | -36.73683 | -74.16675 | -1.80000 | `-9/5` |
| `A3.clear` | 1 | `32/0/27` | `33/0/29` | 4,8 | 4,8 | +1.02452 | +4.85200 | +9.01091 | +0.20000 | `+1/5` |
| `A4.weber2` | 1 | `0/27/0` | `0/29/0` | 2 | 4,8 | -11.10043 | -66.19556 | -129.61852 | -3.05000 | `-61/20` |
| `B2.m4` | 2 | `63/0/0` | `37/0/0` | 2,4 | 4,8 | -3.33709 | -26.68618 | -53.71891 | -1.30000 | `-13/10` |
| `B2.m4.clear` | 2 | `56/0/0` | `37/0/0` | 2,4 | 4,8 | -0.56451 | -5.89177 | -12.13008 | -0.30000 | `-3/10` |
| `B2.m2` | 2 | `37/0/0` | `31/0/0` | 4,8 | 4,8 | -4.89950 | -41.58886 | -84.21738 | -2.05000 | `-41/20` |
| `B2.m2.clear` | 2 | `1/0/27` | `2/0/29` | 4,8 | 4,8 | +3.41827 | +20.79438 | +40.54911 | +0.95000 | `+19/20` |
| `B2.m5` | 2 | `37/0/0` | `31/0/0` | 4,8 | 4,8 | -4.89950 | -41.58886 | -84.21738 | -2.05000 | `-41/20` |
| `B2.m5.clear` | 2 | `1/0/27` | `2/0/29` | 4,8 | 4,8 | +3.41827 | +20.79438 | +40.54911 | +0.95000 | `+19/20` |
| `B2.m3` | 2 | `36/0/0` | `29/0/0` | 4 | 4,8 | -6.75580 | -66.19556 | -134.81713 | -3.30000 | `-33/10` |
| `B2.m3.clear` | 2 | `0/0/27` | `0/0/29` | 4 | 4,8 | +9.87974 | +58.57094 | +114.71586 | +2.70000 | `+27/10` |
| `B2.m6` | 2 | `36/0/0` | `29/0/0` | 4 | 4,8 | -6.75580 | -66.19556 | -134.81713 | -3.30000 | `-33/10` |
| `B2.m6.clear` | 2 | `0/0/27` | `0/0/29` | 4 | 4,8 | +9.87974 | +58.57094 | +114.71586 | +2.70000 | `+27/10` |
| `B1.point.m2` | 2 | `65/0/0` | `43/0/0` | 3 | 3 | -5.15717 | -36.15918 | -71.85626 | -1.71667 | `-103/60` |
| `B1.orbit.m2` | 2 | `55/0/0` | `29/0/0` | 1 | 3 | -3.31047 | -31.27657 | -63.50792 | -1.55000 | `-31/20` |
| `B1.point.m3` | 2 | `64/0/0` | `43/0/0` | 3 | 3 | -6.31242 | -43.32170 | -85.95025 | -2.05000 | `-41/20` |
| `B1.orbit.m3` | 2 | `54/0/0` | `29/0/0` | 1 | 3 | -2.91465 | -30.81843 | -63.04977 | -1.55000 | `-31/20` |
| `B1.point.m4` | 2 | `66/0/0` | `43/0/0` | 3 | 3 | -4.00192 | -28.99666 | -57.76227 | -1.38333 | `-83/60` |
| `B1.orbit.m4` | 2 | `57/0/0` | `36/0/0` | 1 | 3 | -2.09464 | -21.08210 | -42.91623 | -1.05000 | `-21/20` |
| `B1.point.m5` | 2 | `65/0/0` | `43/0/0` | 3 | 3 | -5.15717 | -36.15918 | -71.85626 | -1.71667 | `-103/60` |
| `B1.orbit.m5` | 2 | `55/0/0` | `29/0/0` | 1 | 3 | -3.31047 | -31.27657 | -63.50792 | -1.55000 | `-31/20` |
| `B1.point.m6` | 2 | `64/0/0` | `43/0/0` | 3 | 3 | -6.31242 | -43.32170 | -85.95025 | -2.05000 | `-41/20` |
| `B1.orbit.m6` | 2 | `54/0/0` | `29/0/0` | 1 | 3 | -2.91465 | -30.81843 | -63.04977 | -1.55000 | `-31/20` |
| `B1.bergman.m4` | 2 | `67/0/0` | `43/0/0` | 3 | 3 | -2.70197 | -21.68142 | -43.51556 | -1.05000 | `-21/20` |
| `C1.product` | 1 | `0/0/27` | `0/0/29` | 1 | 1 | +23.53175 | +11124.37799 | +82179.46519 | +3417.02740 | `>=39/20` |
| `C2.roots` | 1 | `13/0/27` | `8/0/29` | `6..8.05e29` | `6..8.05e29` | +5.59311 | +132.75369 | +474.13923 | +16.41717 | `>=9/20` |

---

## 3. Family C1′-A · Frey 4-Torsion Extension $E = \mathbb{Q}(E_\lambda[4])$

### 3.1 Field Construction, Degrees & Ramification

On the Legendre Frey curve $E_\lambda : y^2 = x(x - 1)(x - \lambda)$ ($\lambda = a/c$), the three 2-torsion points $(0,0), (1,0), (\lambda,0)$ are rational, while the 4-torsion $x$-coordinates satisfy $(x)^2 = \lambda$, $(x - 1)^2 = 1 - \lambda$, and $(x - \lambda)^2 = -\lambda(1 - \lambda)$, giving
$$x_0^\pm = \pm\sqrt{\lambda}, \qquad x_1^\pm = 1 \pm \sqrt{1 - \lambda}, \qquad x_\lambda^\pm = \lambda \pm i\sqrt{\lambda(1 - \lambda)}.$$
Thus the full 4-torsion field is the multiquadratic extension
$$E = \mathbb{Q}(E_\lambda[4]) = \mathbb{Q}\bigl(i,\; \sqrt{\lambda},\; \sqrt{1 - \lambda}\bigr) = \mathbb{Q}\bigl(i,\; \sqrt{ac},\; \sqrt{bc}\bigr),$$
with Galois group $\mathrm{Gal}(E/\mathbb{Q}) \subseteq (\mathbb{Z}/2\mathbb{Z})^3$, degree $d = [E : \mathbb{Q}] \in \{2, 4, 8\}$, and ramification strictly contained in $\{2\} \cup \{p \mid abc\}$ (verified via exact discriminant stripping and local square-class splitting $(e_{\mathfrak{p}}, f_{\mathfrak{p}}, g_{\mathfrak{p}})$ at every bad prime). Across the 27 corpus triples:

| # | Triple | Quality $q$ | $[E:\mathbb{Q}]$ | Ramified primes of $E$ | Bad primes of $abc$ | Multiplicative places |
|---:|---|---:|---:|---|---|---:|
| 1 | Reyssat (1987) | 1.62991 | 8 | `2, 23, 109` | `2, 3, 23, 109` | 3/4 |
| 2 | De Weger (1987) | 1.62599 | 8 | `2, 7, 23` | `2, 3, 5, 7, 11, 23` | 6/6 |
| 3 | Browkin-Brzezinski / Nitaj | 1.52700 | 8 | `2, 3, 5, 13, 31` | `2, 3, 5, 11, 13, 19, 31` | 7/7 |
| 4 | Nitaj (1993a) | 1.62349 | 8 | `2, 7, 19, 1307` | `2, 3, 5, 7, 19, 29, 31, 1307` | 8/8 |
| 5 | Nitaj (1993b) | 1.58076 | 8 | `2, 5, 17, 283` | `2, 3, 5, 13, 17, 283` | 6/6 |
| 6 | Oesterle / Lehmer | 1.56789 | 8 | `2, 3, 7` | `2, 3, 5, 7` | 3/4 |
| 7 | Classic 1+2400=2401 | 1.45567 | 4 | `2, 3` | `2, 3, 5, 7` | 4/4 |
| 8 | Classic 3+125=128 | 1.42657 | 8 | `2, 3, 5` | `2, 3, 5` | 3/3 |
| 9 | Classic 1+512=513 | 1.31757 | 8 | `2, 3, 19` | `2, 3, 19` | 3/3 |
| 10 | Classic 1+8=9 | 1.22629 | 4 | `2` | `2, 3` | 1/2 |
| 11–22 | Mersenne $k \in \{3, 4, 6, 8, 10, 12, 16, 18, 20, 24, 30, 36\}$ | 0.788–1.137 | 8 ($k=3$), 4 (even $k$) | $\subseteq \{2\} \cup \{p \mid b\}$ | $\{2\} \cup \{p \mid b\}$ | 1/2 ($k=3$), 2/3 ($k=4$), all ($k \ge 6$) |
| 23–27 | Base-3 Fermat $k \in \{2, 3, 4, 5, 6\}$ | 1.056–1.292 | 4 | $\{2\} \cup \{p \mid b,\, 2 \nmid v_p(b)\}$ | $\{2, 3\} \cup \{p \mid b\}$ | 2/3 ($k=2$), all ($k \ge 3$) |

### 3.2 Witness Definitions & Diagnostic Findings

Write $u = \sqrt{\lambda} = \sqrt{a/c}$ and $v = \sqrt{1 - \lambda} = \sqrt{b/c}$ (Jacobi theta-constant ratios $u = \theta_2^2/\theta_3^2$, $v = \theta_4^2/\theta_3^2$).

1. **`A1` (Theta-constant / Landen 2-isogeny ratio):**
   $$G_{A1} = \frac{1 - v}{1 + v} = \frac{\theta_3^2 - \theta_4^2}{\theta_3^2 + \theta_4^2} = \frac{c + b - 2\sqrt{bc}}{a} \in \mathbb{Q}(\sqrt{bc})^\times \subset E^\times.$$
   Its minimal polynomial is $X^2 - \frac{2(c+b)}{a} X + 1$. Its two conjugates are reciprocals, so $N_{E/\mathbb{Q}}(G_{A1}) = 1$, $\sum_\sigma \log \|\sigma G_{A1}\| = 0$, and $\sum_{\mathfrak{p} \mid p} \log |G_{A1}|_{\mathfrak{p}} = 0$ for every prime $p$. Even though individual places above $p \mid a$ carry nontrivial opposite valuations $\pm e_p$, Galois conjugation cancels them identically in the sum over $\mathfrak{p} \mid p$, causing `(C1-p)` to fail at all `61/135` corpus pairs (and `43/181` stress pairs) where $v_p(abc) \ge 2$.
2. **`A2.single` and `A2` (Integralized 4-torsion root differences):**
   $$G_{A2,\text{single}} = c - \sqrt{bc} \in \mathcal{O}_E, \qquad G_{A2} = (c - \sqrt{bc})(c - \sqrt{ac}) \in \mathcal{O}_E.$$
   While $G_{A2,\text{single}}$ has norm $(ac)^{d/2}$ (missing all primes dividing $b$, hence `58` `(C1-p)` failures), $G_{A2}$ has generic norm $(abc^2)^{d/2}$ when $\sqrt{ac}, \sqrt{bc} \notin \mathbb{Q}$ (and $(c - \sqrt{ac})^d (ac \text{ or } bc)^{d/2}$ when one root is rational, as on even Mersenne triples where $\sqrt{ac} = 2^{k/2} \in \mathbb{Z}$!). On the even Mersenne family, $\log|N(G_{A2})|/d = \log(2^k - 2^{k/2}) + \frac{1}{2}\log(2^k) \sim \frac{3}{2}\log c$, giving exact positive `K1c` slope **`+9/20 = +0.45`** while still missing odd $p \mid a, b$ where $v_p(N)/d = e_p/2 < e_p - 1$ (`16` corpus `(C1-p)` failures).
3. **`A3` and `A3.clear` (Degree-8 4-torsion coordinate differences):**
   $$G_{A3} = (x_1^+ - x_0^+)(x_\lambda^+ - x_0^+) = (1 + v - u)(\lambda + i u v - u) \in E^\times, \qquad G_{A3,\text{clear}} = c^2 G_{A3} \in \mathcal{O}_E.$$
   These attain the full ambient degree `8` on generic triples (verified independently against SymPy `minimal_polynomial` on $(2, 3, 5)$). Un-cleared `A3` fails `(C1-p)` at `51` corpus pairs (`-9/5` Mersenne slope); clearing $c^2$ flips the Mersenne slope to **`+1/5 = +0.20`** (`27/27` `(C1-∞)` failures) while still leaving `32` `(C1-p)` failures.
4. **`A4.weber2` (Degree-2 2-isogenous modular invariant quotient):**
   Let $\lambda' = \bigl(\frac{1-v}{1+v}\bigr)^2$ be the Legendre parameter of the 2-isogenous curve $E'_\lambda / \mathbb{Q}(\sqrt{bc})$. Setting
   $$G_{A4} = \left(\frac{\lambda'(1 - \lambda')}{1 - \lambda' + \lambda'^2}\right)^2 = \left(\frac{4\sqrt{bc}(c - \sqrt{bc})^2}{c(16bc + a^2)}\right)^2 \in \mathbb{Q}(\sqrt{bc})^\times \subset E^\times$$
   gives a genuine degree-2 algebraic witness with exact norm $|N_{E/\mathbb{Q}}(G_{A4})| = \bigl(\frac{16 a^2 b c}{(16bc + a^2)^2}\bigr)^d$. At weight $w = 1$, it passes **every single `(C1-p)` check** (`0/135` corpus, `0/181` stress) and **every single `(C1-∞)` check** (Mersenne slope `-61/20 = -3.05`), and fails **exclusively `(C1-int)`** on `27/27` corpus triples and `29/29` stress triples because the odd part of $16bc + a^2$ is strictly coprime to $abc$ and $> 1$.

### 3.3 Per-Prime Tate Uniformization Refactoring (`G = G_p · R_p`)

At all `129` multiplicative Frey places of the 27-triple corpus (and all multiplicative places of the Mersenne stress set), the script verifies the formal-group Frobenius refactoring inside $E$ using the rational input $x = 1/j = \frac{(abc)^2}{256(a^2 - ac + c^2)^3} \in \mathbb{Q} \subset E$ with $v_p(x) = v_p(q_p) = v_p(\Delta_{\min}) = n \ge 2$ and $f_p = 1$:
$$L_p(x) = \frac{(1 + x)^p - 1}{x}, \qquad G_p = \frac{x}{L_p(x)^2}, \qquad R_p = G \cdot \frac{L_p(x)^2}{x}.$$
Modular arithmetic modulo $p^{n+2}$ certifies $v_p((1+x)^p - 1) = n + 1$, hence $v_p(G_p) = n - 2$ and $v_p(N_{E/\mathbb{Q}}(G_p)) = d(n - 2)$. Because $G = G_p R_p$ is an identity in $E^\times$, the ratio valuation is forced to $v_p(N(R_p)) = v_p(N(G)) - d(n - 2)$, so charging `budget(p) = -v_p(N(R_p)) \log p` yields `(C1-p)` iff $m_p(G) \ge 0$—confirming numerically and algebraically that per-prime Tate refactorings cannot create valuation gain beyond $v_p(N_{E/\mathbb{Q}}(G))$ itself.

---

## 4. Family C1′-B · $m$-Pluriform Algebraic Evaluation & Fekete-Point Grams

We test both the full log-canonical bundle $\Gamma(\mathbb{P}^1, \omega(\log \Delta)^{\otimes m}) \cong H^0(\mathbb{P}^1, \mathcal{O}(m))$ ($m = 2, 3$, dimension $n + 1 = m + 1$) and the integrable `HasUnitMass`-admissible subspace $H^0(\mathbb{P}^1, \omega^{\otimes m}((m-1)\Delta)) \cong H^0(\mathbb{P}^1, \mathcal{O}(m - 3))$ ($m = 4, 5, 6$, dimension $n + 1 = m - 2$), using the unimodular polynomial frame $s_j(z) = z^j (z - 1)^{n-j}$ ($0 \le j \le n$).

### 4.1 Subfamily B1 · Cubic Belyi Fiber ($2t^3 - 3t^2 + \lambda = 0$, $d = 3$)

The Belyi map $\beta_3(t) = t^2(3 - 2t)$ is ramified only over $\{0, 1, \infty\}$. Its fiber $\beta_3(t) = \lambda$ defines an irreducible cubic $2t^3 - 3t^2 + \lambda = 0$ over $\mathbb{Q}$ (verified on all 45 triples) with three distinct real roots and discriminant $108\lambda(1 - \lambda)$, so $E = \mathbb{Q}(t)$ is a genuine cubic field unramified outside $6\operatorname{rad}(abc)$ (integral model $(2ct)^3 - 3c(2ct)^2 + 4ac^2 = 0$ has discriminant $432 abc^4$).

- **`B1.point.m2..6`** ($G = s_n(t)^2 = t^{2n} \in E^\times$, $\deg G = 3$, $w = 2$): Genuine cubic witness with norm $(-\lambda/2)^{2n}$. Passes `(C1-int)` and `(C1-∞)` (Mersenne slopes $-n/3 - 21/20$), but fails `(C1-p)` at `64`–`66/135` corpus pairs because $v_p(N)$ is negative at every $p \mid c$ and zero at every $p \mid b$.
- **`B1.bergman.m4`** ($G = s_0(t)^2 + s_1(t)^2 = 2t^2 - 2t + 1 \in E^\times$, $\deg G = 3$, $w = 2$): Full-basis evaluation Gram (Bergman kernel) of $H^0(\mathbb{P}^1, \omega^{\otimes 4}(3\Delta))$ at a Belyi fiber point. Its exact minimal polynomial is
  $$m_G(Y) = Y^3 - \frac{9}{2} Y^2 + 6Y - \frac{4\lambda^2 - 4\lambda + 5}{2}$$
  (verified against SymPy resultant). It acquires a large outside numerator $5c^2 - 4ac + 4a^2$ ($\Delta_{\mathrm{out}} > 0$) while still failing `(C1-p)` at `67/135` corpus pairs (Mersenne slope `-21/20`).
- **`B1.orbit.m2..6`** ($\deg G = 1$ inside $E$, $w = 2$): Evaluating over the full Galois orbit $\{t_1, t_2, t_3\}$ produces a symmetric Gram $\det(A^T A)$ (for $n \le 2$; e.g., $\frac{27}{4}\lambda(1-\lambda)$ at $n = 2$) or the product of its 3 nonzero eigenvalues $\det(A A^T)$ when $n + 1 = 4$ ($m = 3, 6$, where $\det(A^T A) = 0$). **Key observation:** symmetrizing over a full Galois orbit collapses $G$ back into $\mathbb{Q}^\times$, failing `(C1-p)` at `54`–`57/135` corpus pairs (and introducing outside numerators such as `1442897` on `1 + 15 = 16` at $m = 3, 6$).

### 4.2 Subfamily B2 · 4-Torsion Fekete-Point Evaluation Grams ($E = \mathbb{Q}(E_\lambda[4])$)

Evaluating the $h = n + 1 \in \{2, 3, 4\}$ basis sections at the $h$ distinct 4-torsion points $P_1, \dots, P_h \in \{\sqrt{\lambda}, 1 + \sqrt{1 - \lambda}, \lambda + i\sqrt{\lambda(1-\lambda)}, -\sqrt{\lambda}\} \subset E$ gives a genuine non-rational Gram determinant $G = \det(M^T M) = \prod_{1 \le r < s \le h}(P_r - P_s)^2 \in E^\times$ (`deg G` $\in \{2, 4, 8\}$, $w = 2$), together with its cleared algebraic-integer counterpart $c^{h(h-1)} G \in \mathcal{O}_E$.

- **Un-cleared `B2.m2..6`:** Negative Mersenne slopes (`-13/10`, `-41/20`, `-33/10`), `0` outside denominators, but `36`–`63` `(C1-p)` failures at primes dividing $c$.
- **Cleared `B2.m3.clear` & `B2.m6.clear` ($h = 4$, `deg G = 4`):** Pass **every single `(C1-p)` check (`0/135` corpus, `0/181` stress)** AND **every single `(C1-int)` check (`0/27`, `0/29`)** — yet fail `(C1-∞)` on **all 27 corpus triples and all 29 stress triples**, with exact positive Mersenne slope **`+27/10 = +2.70`**. Clearing $c^{12}$ forces $\Delta_{\mathrm{bad}}$ to overshoot by $+2.70 \log c$!

### 4.3 Effect of `HasUnitMass` Normalization ($m = 4, 5, 6$)

For every integrable pluriform basis section $s_j$ ($m \in \{4, 5, 6\}$, pole tuple $(r_1, r_2, r_3) = (m - 1 - j,\; m - 1,\; 2m - 2 - n + j)$), the exact star-triangle mass $M_j = \pi \prod_i \frac{\Gamma(1 - r_i/m)}{\Gamma(r_i/m)} \lambda^{-2(1-r_3/m)}(1-\lambda)^{-2(1-r_1/m)}$ is cross-checked against `falsify_harness.pluriform_mass_integral_3pt` to $< 10^{-12}$, giving the `HasUnitMass` scalar $C_j = M_j^{-m/2}$.

- For $m = 2, 3$ (full log-canonical sections with pole order $m$ at $\lambda$), the $L^{2/m}$ mass integral diverges (`unitMassArch=divergent`).
- For $m = 4, 5, 6$, rescaling columns by $C_j$ dramatically lowers the purely archimedean evaluation (e.g., on Reyssat: `B2.m6.clear` shifts by `umShift = -192.3006` to `umArch = -129.5245`; `B1.bergman.m4` shifts by `-26.9913` to `-26.8386`).
- **Why this cannot rescue `TwistedStepanovCertificate`:** First, $C_j$ contains transcendental factors $\pi^{-m/2} \prod (\Gamma(1-r_i/m)/\Gamma(r_i/m))^{-m/2}$, so $C_j s_j$ does not define an algebraic element $G \in E^\times$. Second, replacing $C_j$ by any *algebraic* scalar $q \in E^\times$ obeying `K-SS` shifts **both** the archimedean side by $+\frac{1}{dw}\log|N(q)|$ and the finite side by $-\frac{1}{dw}\log|N(q)|$ (product formula), leaving the sum $\Delta_{\mathrm{bad}} + \Delta_{\mathrm{out}}$ constrained by the exact same obstruction!

---

## 5. Family C1′-C · $\Lambda$-Ring / Fermat-Quotient / Witt-Vector Diagonal Jets

### 5.1 Per-Prime Fermat-Quotient Wronskian $W_p(a, b)$

Using Borger/Buium's $p$-derivation $\delta_p(x) = (x^p - x)/p$, define for each prime $p \mid abc$ the arithmetic Wronskian jet
$$W_p(a, b) := \frac{a b (b^h - a^h)}{p} \in \mathbb{Z}_{>0}, \qquad h = \begin{cases} 2 & \text{if } p = 2 \text{ and } 2 \mid c, \\ p - 1 & \text{otherwise.} \end{cases}$$
By Lifting the Exponent (verified modulo $q^{v+1}$ for every $q \mid abc$ on all 45 triples):
- If $p^e \parallel a$ or $p^e \parallel b$, then $p \nmid (b^h - a^h)$, so $v_p(W_p) = e - 1$.
- If $p^e \parallel c$ ($e \ge 1$), then $b \equiv -a \pmod{p^e}$ and $h$ is even, so $v_p(b^h - a^h) \ge e$ and $v_p(W_p) \ge e - 1$.
Thus **every single per-prime jet $W_p$ achieves the exact Mason–Stothers local target $v_p(W_p) \ge v_p(abc) - 1$**!

### 5.2 Global Gluing (`C1.product`) vs. Kummer/Witt Root-Taming (`C2.roots`)

1. **`C1.product`** ($G_{C1} = \prod_{p \mid abc} W_p(a, b) \in \mathbb{Z}_{>0}$, $d = 1$, $w = 1$):
   Satisfies `(C1-p)` with **`0/135` corpus and `0/181` stress failures** and `(C1-int)` with **`0/27` and `0/29` failures**. However, each factor has $\log W_p \approx p \log c$, causing an astronomical outside-prime tax $\Delta_{\mathrm{out}}$ (`S = 2123.81` on Reyssat, `50768.58` on Nitaj 1993a, Mersenne secant **`+3417.03`**, analytic lower bound $\ge 39/20$ from $W_2$ alone).
2. **`C2.roots`** ($G_{C2} = \prod_{p \mid abc} W_p(a, b)^{1/p} \in E = \mathbb{Q}(\{W_p^{1/p}\})$, $w = 1$):
   Attempting to neutralize the $p$-th power archimedean blowup by extracting $p$-th roots passes to a genuine high-degree radical compositum of exact degree $d = \prod_{p \mid abc} [\mathbb{Q}(W_p^{1/p}) : \mathbb{Q}]$ (ranging from `6` on `1 + 8 = 9` to `80,476,964,538,105,761,359,168,338,030` on $1 + (3^{64} - 1) = 3^{64}$, certified via Capelli irreducibility and non-$p$-th-power residue primes $\ell = kp + 1$).
   - **Homogeneity trap:** Extracting the $p$-th root scales the archimedean log-size of $W_p$ by $1/p$, **and simultaneously scales its $p$-adic valuation $v_p(W_p)$ by $1/p$**!
   - Result: `C2.roots` **still fails `(C1-∞)` on `27/27` corpus and `29/29` stress triples** (secant `+16.42`, lower bound $\ge 9/20$ from $W_2^{1/2}$ alone) AND **breaks `(C1-p)` at `13` corpus pairs and `8` stress pairs**!

**Exact `(C1-p)` failures of `C2.roots` on the 27-triple corpus (13 pairs across 11 triples):**

| Triple | Degree $d = [E:\mathbb{Q}]$ | Failing $(p,\; v_p(abc),\; \text{margin } m_p)$ |
|---|---:|---|
| Reyssat (1987) | 15,042 | $(3, 10, -1187/2507),\; (23, 5, -15896/7521)$ |
| Browkin-Brzezinski / Nitaj | 2,526,810 | $(3, 13, -800229/421135)$ |
| Oesterle / Lehmer | 210 | $(5, 4, -52/105)$ |
| Classic 1+2400=2401 | 210 | $(7, 4, -46/105)$ |
| Classic 1+512=513 | 114 | $(2, 9, -10/19),\; (3, 3, -61/57)$ |
| Classic 1+8=9 | 6 | $(3, 2, -2/3)$ |
| $1 + (3^4 - 1) = 3^4$ | 30 | $(3, 4, -6/5)$ |
| $1 + (3^8 - 1) = 3^8$ | 1,230 | $(3, 8, -1766/615)$ |
| $1 + (3^{16} - 1) = 3^{16}$ | 4,035,630 | $(3, 16, -3618949/672605)$ |
| $1 + (3^{32} - 1) = 3^{32}$ | $8.686 \times 10^{13}$ | $(3, 32, -496530077225519/43430160676215)$ |
| $1 + (3^{64} - 1) = 3^{64}$ | $8.048 \times 10^{28}$ | $(3, 64, -315704800620839630410466317701/13412827423017626893194723005)$ |

### 5.3 Exact Per-Triple Slack Decomposition on Extremal Triples

Every witness satisfies $S(G) = \Delta_{\mathrm{abc}} + \Delta_{\mathrm{bad}} + \Delta_{\mathrm{out}}$ identically (asserted both symbolically via factored divisors and numerically to $< 10^{-12}$ on every row). Representative values for high-quality triples ($\varepsilon = 1/20$):

| Triple ($\Delta_{\mathrm{abc}}$) | Witness | $d$ / $\deg G$ | `pFail` / `outDen>1` | $S(G)$ | $\Delta_{\mathrm{bad}}$ | $\Delta_{\mathrm{out}}$ |
|---|---|---|---:|---:|---:|---:|
| **Reyssat (1987)** (`+5.2750`) | `A1` | 8 / 2 | `2 / no` | -17.1545 | -22.4295 | 0.0000 |
| | `A2` | 8 / 4 | `1 / no` | +6.7083 | +1.4333 | 0.0000 |
| | `A4.weber2` | 8 / 2 | `0 / YES` | -49.8957 | +10.3117 | -65.4825 |
| | `B2.m6.clear` | 8 / 4 | `0 / no` | +45.6216 | +40.3466 | 0.0000 |
| | `B1.bergman.m4` | 3 / 3 | `3 / no` | -17.0018 | -27.7708 | +5.4941 |
| | `C1.product` | 1 / 1 | `0 / no` | +2123.8130 | +80.4668 | +2038.0712 |
| | `C2.roots` | 15042 / 15042 | `2 / no` | +45.2774 | -2.7662 | +42.7686 |
| **De Weger (1987)** (`+5.9265`) | `A4.weber2` | 8 / 2 | `0 / YES` | -51.9361 | +18.4489 | -76.3115 |
| | `B2.m6.clear` | 8 / 4 | `0 / no` | +56.1880 | +50.2615 | 0.0000 |
| | `C1.product` | 1 / 1 | `0 / no` | +914.4846 | +205.7468 | +702.8113 |
| | `C2.roots` | 53130 / 53130 | `0 / no` | +96.2416 | +22.7393 | +67.5758 |
| **Nitaj (1993a)** (`+12.0765`) | `A4.weber2` | 8 / 2 | `0 / YES` | -102.9175 | +35.1608 | -150.1548 |
| | `B2.m6.clear` | 8 / 4 | `0 / no` | +112.6874 | +100.6109 | 0.0000 |
| | `C1.product` | 1 / 1 | `0 / no` | +50768.5800 | +589.9085 | +50166.5951 |
| | `C2.roots` | $4.69 \times 10^9$ | `0 / no` | +270.6342 | +46.4141 | +212.1436 |
| **Oesterle / Lehmer** (`+2.6174`) | `A4.weber2` | 8 / 2 | `0 / YES` | -28.3423 | +8.1197 | -39.0794 |
| | `B2.m6.clear` | 8 / 4 | `0 / no` | +25.0618 | +22.4444 | 0.0000 |
| | `C1.product` | 1 / 1 | `0 / no` | +128.3684 | +41.9176 | +83.8334 |
| | `C2.roots` | 210 / 210 | `1 / no` | +23.4183 | +2.7968 | +18.0042 |
| **Classic 1+8=9** (`+0.2956`) | `A4.weber2` | 4 / 2 | `0 / YES` | -9.2403 | +4.5643 | -14.1002 |
| | `B2.m6.clear` | 4 / 4 | `0 / no` | +8.2996 | +8.0040 | 0.0000 |
| | `C1.product` | 1 / 1 | `0 / no` | +6.2669 | +2.0794 | +3.8918 |
| | `C2.roots` | 6 / 6 | `1 / no` | +1.1848 | -0.7324 | +1.6216 |

Notice how cleanly every single failure mode manifests in $(\Delta_{\mathrm{bad}}, \Delta_{\mathrm{out}})$:
- `A4.weber2` buys negative slack *solely* through a negative outside term $\Delta_{\mathrm{out}} < 0$ (forbidden by `(C1-int)`).
- `B2.m6.clear` has $\Delta_{\mathrm{out}} = 0$ and passes `(C1-p)`, so its failure is pure bad-prime overshooting $\Delta_{\mathrm{bad}} \gg 0$.
- `C1.product` and `C2.roots` fail via both $\Delta_{\mathrm{bad}}$ and an explosive positive outside-prime tax $\Delta_{\mathrm{out}} \gg 0$.

---

## 6. Sharpened Structural Obstruction Theorem & Implications for Absolute Shtukas

### 6.1 Exact No-Go / Norm-Descent Theorem for Single-Element `TwistedStepanovCertificate`

> **Theorem 6.1 (Norm-Descent & Product-Formula Rigidity).** Let $a + b = c$ be a coprime positive triple, $\varepsilon, K > 0$, and let $(E, G, w, (G_p, R_p, B_p)_p)$ be any `TwistedStepanovCertificate ε K a b` in the sense of `Research/StageBBridges.lean`. Set $d = [E : \mathbb{Q}]$ and $N := |N_{E/\mathbb{Q}}(G)| \in \mathbb{Q}_{>0}^\times$. Then:
>
> 1. **Exact Product-Formula Lock under `K-SS`:**
>    $$\sum_{\sigma : E \hookrightarrow \mathbb{C}} \log \|\sigma G\| + \sum_{\mathfrak{p} \in M_E^0} \log |G|_{\mathfrak{p}} = \log N - \log N = 0.$$
>    At every $p \mid abc$, any refactoring $G = G_p R_p$ in $E^\times$ satisfies $\sum_{\mathfrak{p} \mid p}(\log |G_p|_{\mathfrak{p}} + \log |R_p|_{\mathfrak{p}}) = -v_p(N)\log p$, so the refactoring cannot alter $v_p(N)$ or create local gain absent from $G$ itself.
> 2. **Global Unit & Rescaling Invariance:** Multiplying $G$ by any global unit $u \in \mathcal{O}_E^\times$ leaves `(C1-∞)`, `(C1-p)`, and `(C1-int)` strictly invariant. Multiplying $G$ by any $q \in E^\times$ adds $\frac{1}{dw}\log|N_{E/\mathbb{Q}}(q)|$ to the archimedean side and subtracts the exact same quantity from the finite sum.
> 3. **Exact Rational-Integer Descent & Slack Decomposition:** Conditions `(C1-p)` and `(C1-int)` force $N \in \mathbb{Z}_{>0}$, factoring uniquely as
>    $$N = \left(\prod_{p \mid abc} p^{v_p(N)}\right) \cdot N_{\mathrm{out}}, \qquad N_{\mathrm{out}} \in \mathbb{Z}_{\ge 1}, \qquad \gcd(N_{\mathrm{out}}, abc) = 1,$$
>    with $v_p(N) \ge \lceil d w (v_p(abc) - 1) \rceil$ for every $p \mid abc$. Consequently, the archimedean slack splits **identically** as
>    $$S(G) = \underbrace{\bigl((1 - \varepsilon)\log c - \log\operatorname{rad}(abc)\bigr)}_{\Delta_{\mathrm{abc}}(a,b,c;\varepsilon)} + \underbrace{\frac{1}{dw}\sum_{p \mid abc}\bigl(v_p(N) - dw(v_p(abc)-1)\bigr)\log p}_{\Delta_{\mathrm{bad}}(G)\;\ge\; 0} + \underbrace{\frac{\log N_{\mathrm{out}}}{dw}}_{\Delta_{\mathrm{out}}(G)\;\ge\; 0}.$$
>    In particular, `(C1-∞)` holds for $(E, G, w)$ **if and only if** the explicit positive rational integer $N = |N_{E/\mathbb{Q}}(G)|$ already satisfies
>    $$\left(\frac{abc}{\operatorname{rad}(abc)}\right)^{dw} \;\le\; N \;\le\; \bigl(K \cdot ab \cdot c^\varepsilon\bigr)^{dw}, \qquad \text{with } \Delta_{\mathrm{bad}}(G) + \Delta_{\mathrm{out}}(G) \le \log K - \Delta_{\mathrm{abc}}(a,b,c;\varepsilon).$$

*Proof.* By `sum_log_embeddings` and `finsum_log_finitePlace` in `Research/StageBBridges.lean`, $\sum_\sigma \log \|\sigma G\| = \log N$ and $\sum_{\mathfrak{p}} \log |G|_{\mathfrak{p}} = -\log N$, proving (1) and (2). By `(C1-int)`, $|G|_{\mathfrak{p}} \le 1$ for all $\mathfrak{p} \mid q$ whenever $q \nmid abc$, so $v_q(N) = \sum_{\mathfrak{p} \mid q} f_{\mathfrak{p}} \operatorname{ord}_{\mathfrak{p}}(G) \ge 0$; by `(C1-p)`, $v_p(N) \ge dw(v_p(abc) - 1) \ge 0$ for every $p \mid abc$. Hence $N \in \mathbb{Z}_{>0}$ and $N_{\mathrm{out}} \in \mathbb{Z}_{\ge 1}$. Using $\sum_{p \mid abc}(v_p(abc) - 1)\log p = \log(ab) + \log c - \log\operatorname{rad}(abc)$ in $\frac{\log N}{dw} - \log(ab) - \varepsilon \log c$ gives the exact identity in (3). $\square$

### 6.2 Why `E ≠ ℚ` Single-Element Witnesses Cannot Evade the Rung-0 Bottleneck

Theorem 6.1 sharpens `perPrimeTwistedStepanov_iff_elementary` (`Research/StageBBridges.lean`) from an existential equivalence of predicates into a **pointwise quantitative obstruction** on any candidate construction:

1. **No archimedean rescue via Galois conjugates:** Even if one real embedding $|\sigma_0 G|$ is tiny (like $c - \sqrt{bc} \approx a/2$ in `A2`), `(C1-∞)` sums over *all* embeddings $\sigma : E \hookrightarrow \mathbb{C}$, recovering $\log |N_{E/\mathbb{Q}}(G)|$.
2. **Exact triple-squeeze on $N = |N_{E/\mathbb{Q}}(G)|$:** Any algebraic formula built polynomially/rationally from $(a, b, c)$ and torsion/Belyi coordinates faces an inescapable three-way trap:
   - Monomial/discriminant powers of $(a, b, c)$ miss the "$-1$" at bad primes ($v_p(N)/(dw) \ge v_p(abc)$), forcing $\Delta_{\mathrm{bad}} \ge \log\operatorname{rad}(abc)$—which grows as $+\log c$ on the Mersenne family (`K1c` kill, seen in `B2.m6.clear` and Gate B1's `D`).
   - Quotients dividing out non-monomial invariants (like $H = a^2 - ac + c^2$ or $H_2 = 16bc + a^2$) achieve negative slack only by breaking `(C1-int)` (`A4.weber2`, Gate B1's `J`).
   - $\Lambda$-ring / Fermat-quotient operators $W_p = ab(b^{p-1}-a^{p-1})/p$ hit the exact $v_p(abc) - 1$ drop at one prime $p$ at a time, only by introducing an outside numerator of log-size $(p - 1)\log c$ (`C1.product`), and taking $p$-th roots over $E \neq \mathbb{Q}$ (`C2.roots`) divides both valuation and archimedean size by $p$ identically.
3. **Why $\Lambda$-rings / global $A_{\mathrm{inf}}$ cannot collapse into a single scalar $G \in E^\times$:** On $\mathbb{Z}$, the $p$-derivations $\delta_p(x) = (x^p - x)/p$ produce *distinct* Witt coordinates $w_1^{(p)} = \delta_p(x)$ for each prime $p$, with archimedean degree $p$; no ring homomorphism from the big Witt ring $W(\mathbb{Z})$ into a number field $E$ converts the family $(\delta_p)_p$ into a single fixed $G \in E^\times$ with $O(1)$ archimedean degree.

### 6.3 What a Valid Global Absolute-Shtuka Definition Must Do Beyond Single-Element `TwistedStepanovCertificate`

Comparing Theorem 6.1 with `Research/ABSOLUTE_SHTUKA_SYNTHESIS.md` and `Research/STAGE_B_VERDICT.md` pinpoints the exact architectural gap separating a single-element `TwistedStepanovCertificate` from a viable absolute-shtuka / Arakelov–Berkovich mechanism:

1. **Move from a single scalar $G \in E^\times$ to a higher-rank adelic vector bundle / lattice / disc-capacity modification.** In `grh-lean` (Dirichlet GRH), the product formula still closes on one global Gram determinant `Gram(1)`, *only* because the dimension grows ($m \asymp \sqrt{x}$) over an averaged prime-summed family whose archimedean baseline (`h_main`) cancels identically against Chowla–Selberg periods (`star_inequality`). For pointwise *abc* (one triple $(a, b, c)$ with no prime-sum averaging), a single fixed-weight scalar $G \in E^\times$ immediately collapses via Theorem 6.1 to constructing an explicit multiple of $(abc/\operatorname{rad}(abc))^{dw}$ of size $\le (K a b c^\varepsilon)^{dw}$.
2. **Realize the conductor drop $f_p = 1$ geometrically/cohomologically rather than as a scalar factor of $G$.** In `SharpMordellConjecture.lean` (`Arithmetic.MilnorWood`), `DivisorFormsAt` / `CanonicalLe` never asks for one global algebraic number $G$ to simultaneously carry all $p$-adic drops and archimedean unit-mass bounds: it pairs **independent** local logarithmic $m$-pluriforms $\theta_p$ (`IsLogarithmic`, allowing pole order $m$) and archimedean `HasUnitMass` pluriforms $\eta_\infty$ (capping poles at $m - 1$, with uniform deficit $\delta^*(m) \le (\log c)/m + \frac{1}{2}\log(32\pi m)$ established in Gate G1) against an **adelic disc / $\psi$-line modification** $(\mu_v, \nu_v)$.
3. **Satisfy the four proved shtuka filters (`ABSOLUTE_SHTUKA_SYNTHESIS.md` §2.5).** Any genuine global absolute-shtuka definition targeting *abc* must simultaneously avoid: (i) fixed legs under a divisible $\mathbb{R}_{\ge 1}$-flow (Chojecki Prop. 2.7), (ii) equivariant Rees/twistor archimedean modifications with zero Tate period (Prop. 2.9), (iii) purely commutative Frobenius modules $\mathrm{FMod}$ that cannot see non-CM elliptic curves (Rem. 6.13), and (iv) single-element product-formula collapse (Theorem 6.1 above)—instead coupling non-abelian/geometric moving-leg modifications across archimedean and $p$-adic loci of $\mathcal{M}(\mathbb{Z})$ with quantitative Arakelov–Tate degree bounds at $\kappa = 0$.

---

## 7. Reproducibility & Verification Ledger

All assertions in `Research/gate_c1_number_field_abc.py` are deterministic and cross-checked with exact `Fraction` arithmetic, modular LTE congruences, SymPy independent minimal polynomials/resultants, and 70-digit `mpmath` / directed interval arithmetic:

```bash
python3 Research/gate_c1_number_field_abc.py           # summary table + all assertions (~2.2s, exit 0)
python3 Research/gate_c1_number_field_abc.py --full    # full per-triple minimal polynomials, norms, local audits
python3 Research/falsify_harness.py                    # baseline harness self-tests (exit 0)
sha256sum -c SHA256SUMS.txt                            # StatementsOnly/ immutability (41/41 OK)
```
