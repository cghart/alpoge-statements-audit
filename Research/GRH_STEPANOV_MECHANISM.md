# Forensic Dissection of Alpöge's November 2026 GRH Proof (`lsernau/grh-lean`)

> **Epistemic Status Convention:** Every claim in Sections 1–4 is a **verified primary-source fact** read directly from `Research/sources/grh-lean/` (Luke Sernau et al., Nov 25, 2026 shortened Lean 4 proof) and the archived November 2026 primary documents (`alpo.ge/remark.pdf`, Michael Rubinstein's `rh-outline.tex`, Robin Zhang's IHES note, Andrew Sutherland's MIT verification page), with exact Lean file paths, declaration names, and line numbers. Section 5 explicitly distinguishes **verified structural dependencies** of `grh-lean` from **mathematical obstruction proofs / Stage B hypotheses** concerning `StatementsOnly/ExtendedRiemannHypothesis.lean` and `StatementsOnly/ArtinHolomorphy.lean`.

---

## 1. Primary Sources Cloned & Archived

All external sources are stored under the gitignored directory `Research/sources/`:

| Source | Local Path | Key Metadata / Verification Status |
|---|---|---|
| Luke Sernau et al., `grh-lean` (Nov 25, 2026) | `Research/sources/grh-lean/` | Shallow clone (`git clone --depth 1 https://github.com/lsernau/grh-lean`). Two Lake editions: `grh/` (~300k LOC, 495 files in `src/Lib`, 306 files in `src/New`) and `grh-compact/` (~76k LOC). Lean `v4.35.0`, Mathlib `56a00585`. Proves 5 theorems (`Main.lean:5–22`) using only `[propext, Classical.choice, Quot.sound]`; accepted by Lean default/paranoid kernels, `nanoda`, `con-leche`, `con-ron`, and `Comparator`. |
| Levent Alpöge, *Remark* (Nov 20, 2026) | `Research/sources/grh-notes/alpoge-remark.pdf` (`.txt`) | Original announcement of the 17.37M-line (175,187 modules) Lean proof of RH & GRH for Dirichlet $L$-functions; includes Alpöge's 20-item timeline of ideas (pp. 3–4). |
| Michael O. Rubinstein, *An outline of the shortened proof of RH* (v1.5.7, Nov 29, 2026) | `Research/sources/grh-notes/rubinstein-rh-outline.tex` (+ `rubinstein-zeta-paper_v2.tex`) | Detailed analytic-number-theory translation of `lsernau/grh-lean/grh/`, including explicit numerical worked examples (lemniscate sine, $8\times 8$ Gram determinant, $\mathbb{Q}(\sqrt{-23})$). |
| Robin Zhang, *A preliminary note on Alpöge's proposed proof of GRH* (Nov 22, 2026) | `Research/sources/grh-notes/robin-zhang-grh-note.pdf` (`.txt`) | Historical-provenance analysis of the Nov 20 17M-line proof (Section 1–6: $G_\psi$ sums, Bessel/GGP periods, Arakelov/Bost slope inequalities, Galois cohomology). |
| Andrew Sutherland, MIT Verification Log (Nov 27, 2026) | `Research/sources/grh-notes/sutherland-index.html` | Independent full-kernel verification receipts (`leanchecker`, `lean4lean`, `con-leche`, `con-ron`, `Comparator`) for the Nov 20 drop and link to `shortgrh/`. |
| Community Trackers | `Research/sources/grh-notes/riemannhypothesisclaude.html`, `verification-log.html`, `tao-grh-polymath.html` | Timeline and GRH Polymath launch (Sahay, Sawin, Silberman on Terence Tao's blog, Nov 24–25, 2026). |

### Original Nov 20 Proof vs. Shortened Nov 25 `grh-lean` Proof

Both proofs share the same core mathematical engine—high-order derivatives of CM theta functions assembled via chains of $m \asymp \sqrt{x}$ unitary theta lifts and Kudla's seesaw identity—but `lsernau/grh-lean` simplifies several outer layers (`rubinstein-rh-outline.tex:171`, `grh/README.md:10`):

| Layer | Original Nov 20 Proof (17.37M LOC; Alpöge / Zhang) | Shortened Nov 25 `grh-lean` (300k / 76k LOC; Sernau et al.) |
|---|---|---|
| **Analytic prime sum** | Positive combination $G_\psi(x) = G_1(x) + \frac{1}{3r+1}\sum_{\chi \in X_\psi\setminus\{1\}} \mathrm{Re}\,G_\chi(x)$ on intervals $[Y, Y^{3/2}]$ (`robin-zhang-grh-note.txt:228–264`). | Single-parameter inert-prime Riesz sum $S_d(y) = \sum_{n \le y,\, n \equiv 1 (q_0)} \Lambda(n)(1-\chi_d(n))(\frac{1}{n} - \frac{1}{y})$ + Landau one-sided criterion + Pólya–Vinogradov quadratic-twist zero density (`Criterion.lean:37`, `Lib/Analytic/QuadraticTwist.lean:10`). |
| **Local divisibility** | CM curve invariant derivation $D^p \equiv 0$ / formal-group arguments (`alpoge-remark.txt:115–116`). | Explicit local normal form $\theta(\varpi z) = W(z)\exp(c_\varpi \Xi(z))$ + null-frame linear change of variables + Legendre's bound (`FrobeniusCongruence.lean`, `Exponent.lean`, `ThetaProducts.lean`, `Count.lean`). |
| **Global lower bound** | Arakelov / Bost slope inequality (`alpoge-remark.txt:154`, `robin-zhang-grh-note.txt:2083`). | Product formula `HeightLe.nonneg_of_one` (`Heights.lean:191`) on a `TwistedLattice` Gram determinant (`TwistedLattice.lean:477`), with a prime-by-prime twist $\xi_\iota$. |
| **Galois cohomology / denominators** | Weakening of Vandiver's conjecture for $H^1(\mathcal{O}_E[1/\ell], \mathbb{Q}_\ell/\mathbb{Z}_\ell(-e))$ (`alpoge-remark.txt:165–166`). | Finite-level Stickelberger/Jacobi-sum Kolyvagin Euler system bound `exists_length_shaOdd_le` (`Lib/Cyclotomic/OddSha.lean:20`) + Taylor–Wiles auxiliary primes + integral $p$-adic Hodge theory (Kisin modules, `CupOrthogonalityBounds.lean`). |

---

## 2. End-to-End Proof Skeleton in `lsernau/grh-lean/grh/`

The entire proof in `grh/` flows into five headline theorems in `grh/src/Main.lean:5–22`, all deduced via functional-equation symmetry (`New/Main.lean:28, 47`) from `New.grh : DirichletLNonvanishingRightOfHalf` (`New/Reduction/OneSidedBound.lean:239`):

1. **Analytic Reduction (`New/Reduction/Zeros/Criterion.lean:37–91`, `Lib/Analytic/QuadraticTwist.lean`)**:
   Fix a Dirichlet character $\chi \pmod{q}$ and a putative zero $\rho \neq 1$ with $\mathrm{Re}(\rho) > \beta > \frac{1}{2}$. Set $q_0 = 18480\,q$ (note: $18480 = 16 \cdot 3 \cdot 5 \cdot 7 \cdot 11$; Rubinstein verified $1680 = 16 \cdot 3 \cdot 5 \cdot 7$ also compiles). Choose a prime $d \equiv q_0/2 - 1 \pmod{q_0}$ (so $d \equiv 7 \pmod 8$ and every prime dividing $q_0$ splits in $K = \mathbb{Q}(\sqrt{-d})$) via the quadratic-twist zero-density theorem `exists_entireL_quadTwist_ne_zero` (`Lib/Analytic/QuadraticTwist.lean:31`) so that for every character $\psi \pmod{q_0}$, the twisted function `entireL (quadTwist ψ d)` has **no zeros** in the box $\mathrm{Re}(s) \ge \beta$, $|\mathrm{Im}(s)| \le |\mathrm{Im}(\rho)|$.
   Define the weighted prime-power remainder (`New/Reduction/PrimeSums.lean:13–18`):
   $$R_{q_0}(y) := \sum_{\substack{n \le y \\ n \equiv 1 \pmod{q_0}}} \Lambda(n)\bigl(1 - \chi_K(n)\bigr)\Bigl(\frac{1}{n} - \frac{1}{y}\Bigr) - \frac{\log y}{\varphi(q_0)} - c_{q_0}, \qquad \chi_K(n) = \Bigl(\frac{n}{d}\Bigr),$$
   where $c_{q_0} = \frac{1}{\varphi(q_0)}\mathrm{Re}\Bigl(\sum_{\psi \bmod q_0}\bigl(\frac{L'}{L}(1,\psi\chi_K) - \frac{L'}{L}(1,\psi)\bigr) - 1\Bigr)$ makes $R_{q_0}(y) \to 0$.
   The Laplace transform $\int_0^\infty R_{q_0}(e^v) e^{(1-s)v}\,dv$ has simple poles at zeros of $\prod_{\psi \bmod q_0} L(s,\psi)$ with residue $+n(s)/(\varphi(q_0) s(1-s))$ and at zeros of $\prod_{\psi} L(s,\psi\chi_K)$ with **negative** residue; since $d$ excludes twist zeros in the box, the residue on $(\beta, \infty)$ is $\ge 0$ (`Criterion.lean:66–74`). By Landau's lemma (`h_polar.landau`, `Criterion.lean:78`), a **one-sided upper bound**
   $$R_{q_0}(y) \le y^{-1/2 + \varepsilon} \qquad \text{for all sufficiently large } y$$
   (`eventually_primeRemainder_le_rpow`, `OneSidedBound.lean:200`) forces $n(\rho) = 0$, hence $L(\rho, \chi) \neq 0$.

2. **Two-Scale Identity (`New/Reduction/PrimeSums.lean:177–182`)**:
   At a large integer scale $x$, choose a second cutoff $x_1 = \lfloor \exp(x^{\varepsilon/6}) \rfloor$ and weight $b$ with $\log b \in [x^\varepsilon, x^\varepsilon+1]$, setting $a = xb$. The infinite places $\Phi \cong (\mathbb{Z}/q_1\mathbb{Z})^\times$ ($f = \varphi(q_1)$, $q_1 = q_0 \cdot 3 l_0 2^s$) contain $\Phi_a = \{\tau \equiv 1 \pmod{q_0}\}$ ($A_0 = f/\varphi(q_0)$) and a Behrend-sparse subset $\Phi_b \subset \{\tau \equiv -1 \pmod{q_0}\}$ ($B_0 \ge A_0 / \log b$). Assigning weights $\kappa(\sigma) = b = a/x$ for $\sigma \in \Phi_b$ and $\kappa(\sigma) = a/x_1$ elsewhere, define:
   $$s_{\mathrm{fin}}(y, \tau) := \sum_{n=1}^{a} \Lambda_K(n)\Bigl(\frac{y}{n} - \kappa(-n\tau)\Bigr)_+, \qquad s_{\mathrm{main}} := a\Bigl(\log a - \frac{1}{f}\sum_{\sigma \in \Phi}\log\kappa(\sigma) + c_1\Bigr),$$
   $$\mathrm{rem} := \sum_{\tau \in \Phi_a} \bigl(s_{\mathrm{fin}}(a, \tau) - s_{\mathrm{main}}\bigr), \qquad \Lambda_K(n) := \Lambda(n)(1 - \chi_K(n)).$$
   Because $-n\tau \in \Phi_b$ for $\tau \in \Phi_a$ occurs iff $n \equiv 1 \pmod{q_0}$ (`mem_aPlaces_iff_of_mul_mem_bPlaces`, `PrimeSums.lean:89`), summing over $\tau \in \Phi_a$ yields the exact identity (`Data.totalRemainder_eq`, `PrimeSums.lean:177`):
   $$\mathrm{rem} = a\Bigl[ B_0\bigl(R_{q_0}(x) - R_{q_0}(x_1)\bigr) + A_0\,R_1(x_1) \Bigr].$$

3. **Main Inequality (`New/Reduction/MainInequality.lean:87–156`)**:
   Combining Theorems A, B, and C for a chain of $m \in [\sqrt{x}, 2\sqrt{x}]$ theta lifts on a $D$-dimensional target space (`D.targetDim`), the enormous baseline $h_{\mathrm{main}} = m k \sum_\sigma (s_\infty(\kappa(\sigma)) - s_{\mathrm{fin}}(\kappa(\sigma),\sigma)) \ge 0$ cancels cleanly:
   $$D\bigl(h_{\mathrm{main}} - 3\mathcal{E}\bigr) \;\overset{\text{Thm C}}{\le}\; c + 2\delta \;\overset{\text{Thms A, B}}{\le}\; n\bigl(h_{\mathrm{main}} - m\cdot\mathrm{rem} + \mathcal{E}\bigr) + 2\delta,$$
   with $(1 - 4/b^2) D \le n \le D$, $\mathcal{E} = f a (\log b)^4$, and $\delta \le 10 D \log(1 + 2b^2) f a (\log b)^3$. Dropping $(n - D) h_{\mathrm{main}} \le 0$ and dividing by $n \ge D/2$ yields `star_inequality` (`MainInequality.lean:87`):
   $$m \cdot \mathrm{rem} \le f a (\log b)^5.$$
   Substituting `totalRemainder_eq`, dividing by $m a B_0$, using $f/B_0 = \varphi(q_0) A_0/B_0 \le \varphi(q_0)\log b$, and bounding $|R_{q_0}(x_1)|, |R_1(x_1)| \le x^{-2}$ by the classical Prime Number Theorem (`eventually_abs_primeRemainder_exp_le`, `OneSidedBound.lean:95`), we get (`Data.primeRemainder_le`, `OneSidedBound.lean:33`):
   $$R_{q_0}(x) \le \frac{\varphi(q_0) (\log b)^6}{m} + |R_{q_0}(x_1)| + (\log b)|R_1(x_1)| \ll x^{-1/2 + 6\varepsilon}.$$

---

## 3. Part (a): Constructing "Stepanov High-Order Vanishing" Over $\mathbb{Z}$ Without Characteristic-$p$ Frobenius

In characteristic $p$, Stepanov (1969) / Bombieri (1973) construct an auxiliary polynomial $P(x, x^q)$ vanishing to high order $m$ at every $\mathbb{F}_q$-point by taking $p$-th powers (Frobenius) and Hasse derivatives. Over $\mathbb{Z}$, there is no global Frobenius endomorphism $\mathbb{Z} \to \mathbb{Z}$. Alpöge's proof replaces characteristic-$p$ high-order vanishing with **forced $p$-adic divisibility of high-order complex derivatives (Taylor jets) of CM theta functions at primes $p$ inert in $K = \mathbb{Q}(\sqrt{-d})$**, combined with **genuine finite-field Stepanov counts** for the exceptional primes where $a$-places collide.

### 3.1 Supersingular CM Theta Functions & the Local Normal Form

Fix a lattice $\Lambda = \omega \mathcal{O}_K \subset \mathbb{C}$ with complex multiplication by $\mathcal{O}_K$ ($K = \mathbb{Q}(\sqrt{-d})$, $d \equiv 7 \pmod 8$), scaled so $\wp_\Lambda''(t_0) = 2$ at the canonical 2-torsion point $t_0$ (`rubinstein-rh-outline.tex:603–609`). Its normalized translated sigma/theta function is
$$\theta(z) = \exp\Bigl(-\frac{\pi z \bar{t}_0}{A_\Lambda}\Bigr)\frac{\sigma_\Lambda(z + t_0)}{\sigma_\Lambda(t_0)}, \qquad g(z) := -\log \theta(z).$$
Let $p$ be any prime **non-split** in $K$ ($\chi_K(p) \neq 1$; note $p \ge 13$ since $2,3,5,7,11 \mid q_0$ split in $K$). Let $\pi_p = p$, $q_p = p^2$ if $p$ is inert ($\chi_K(p) = -1$), and $\pi_d = \sqrt{-d}$, $q_d = d$ if $p = d$ (ramified).

1. **Supersingular Frobenius Congruence (`New/Derivatives/FormalGroup/FrobeniusCongruence.lean:224, 257`)**:
   Because $\Lambda$ has CM by $\mathcal{O}_K$, multiplication by $\pi_p$ is an isogeny of degree $q_p$ whose reduction mod $\pi_p$ is supersingular (height-2 formal group for inert $p$, so $[\pi_p](T) \equiv T^{q_p} \pmod{\pi_p}$). In `𝒪[[y]]` (where `y = C.translatedY` is a formal parameter of the CM curve and `𝒪 = valRingCp p`):
   - `CMLattice.exists_rescale_theta_eq_pow_mul_one_add_smul` (`FrobeniusCongruence.lean:224`):
     $$\theta(\pi_p z) = \theta(z)^{q_p}\bigl(1 + \pi_p H(y)\bigr), \qquad H \in \mathcal{O}[[y]].$$
   - Taking logarithms (`CMLattice.exists_negLogTheta_frobenius_congruence`, `FrobeniusCongruence.lean:257`):
     $$q_p\,g(z) - g(\pi_p z) \in \pi_p\,\mathcal{O}[[y]].$$

2. **The One-Variable Exponential Normal Form (`New/Derivatives/FormalGroup/Exponent.lean:702`)**:
   Choose $\varpi \in \mathbb{C}_p$ of valuation $v_p(\varpi) = \rho_p := \frac{v_p(\pi_p)}{q_p - 1}$, i.e., $\rho_p = \frac{1}{p^2 - 1}$ for inert $p$ and $\rho_d = \frac{1}{2(d - 1)}$ for $p = d$. Set $c_\varpi := \varpi^{p+1}/p$. Notice that for inert $p$:
   $$v_p(j!) - j \rho_p \approx j\Bigl(\frac{1}{p-1} - \frac{1}{p^2-1}\Bigr) = j\,\frac{p}{p^2 - 1} = j\Bigl(\frac{1}{p} + \frac{1}{p^3} + \frac{1}{p^5} + \cdots\Bigr),$$
   which picks up **precisely the odd powers of inert primes** (matching $1 - \chi_K(p^e)$), whereas at split primes $\rho_p = \frac{1}{p-1}$ cancels $v_p(j!)$ completely!
   Unlike meromorphic elliptic functions ($\mathrm{sl}$ or $-2\wp/\wp'$), $\theta(z)$ is entire and develops an exponential factor whose exponent must be tracked explicitly. Averaging $g$ over $(q_p - 1)$-th roots of unity and solving the Frobenius functional equation degree-by-degree yields `CMLattice.exists_exponent_tsum` (`Exponent.lean:702–709`):
   $$\theta(\varpi z) = W(z)\,\exp\bigl(c_\varpi\,\Xi(z)\bigr), \qquad W, \Xi \in \mathcal{O}[[z]], \quad \Xi(0) = 0,$$
   $$\Xi(z) \equiv \sum_{e \in I_p^\circ}\sum_{j \ge 0} \lambda_{e,j}\,(z^{p^e} z)^{p^j} \pmod{\pi_p},$$
   where $I_p^\circ = \text{partnerExponents}(d, p)$ is the set of odd integers if $p$ is inert (with $\lambda_{e,0} \in \mathcal{O}^\times$ a unit!) and all $e \ge 0$ if $p = d$.

### 3.2 Multi-Variable Coupling via the Cyclotomic CM Field $E = K(\zeta_{q_1})$

To separate the cutoffs $x$ and $x_1$ and select $n \equiv 1 \pmod{q_0}$, the construction works over the abelian CM field $E = K(\zeta_{q_1})$ (`New/Reduction/Data/FieldsAndPlaces.lean:64–110`), whose $f = \varphi(q_1)$ infinite places (fixing $\sqrt{-d} \mapsto i\sqrt{d}$) form the group $\Phi \cong \mathrm{Gal}(E/K) \cong (\mathbb{Z}/q_1\mathbb{Z})^\times$.

1. **The Frobenius Partner Congruence (`New/Derivatives/FormalGroup/ThetaProducts.lean:107, 138`)**:
   Since every prime dividing $q_1$ splits in $K$ (`chiK_eq_one_of_dvd`, `FieldsAndPlaces.lean:144`), every non-split prime $p$ satisfies $p \nmid q_1$. The Frobenius $F_p \in \mathrm{Gal}(E/\mathbb{Q})$ sends $\zeta_{q_1} \mapsto \zeta_{q_1}^p$ and $\sqrt{-d} \mapsto -\sqrt{-d}$ (for inert $p$). Thus for any $e \in I_p^\circ$ (odd $e$), defining the **partner place** `Parameters.partner s p e τ` $= -p^e \tau \in \Phi$:
   $$\tau(\alpha)^{p^e} \equiv \overline{(-p^e \tau)(\alpha)} \pmod{\pi_p} \qquad \forall \alpha \in \mathcal{O}_E$$
   (`Parameters.norm_pow_sub_conj_partner_le`, `ThetaProducts.lean:138–140`).

2. **Resolution of the Identity & Multi-Variable Normal Form (`ThetaProducts.lean:443–451`)**:
   Each definite theta kernel is built from products $\prod_j \theta(u_j^\dagger z)^{m_j}$ over $p$-integral vectors $u_j \in E^n$ forming a tight frame / resolution of the identity $\sum_j m_j u_j u_j^\dagger = I$ (`New/Derivatives/Vacuum/TightFrames.lean`, `StandardDataProducts.lean`). Because cross terms in $(u_j^\dagger z)^{p^e}$ vanish mod $p$ and $\overline{u_{j,c}(\tau)}^{p^e} \equiv u_{j,c}(-p^e\tau) \pmod{\pi_p}$, the exponents sum to **couplings** (`New.coupling`):
   $$\sum_j m_j (u_j^\dagger z)^{p^e} (u_j^\dagger z) \equiv \Gamma_e(z) := \sum_{\tau \in \Phi}\sum_{c} z_{\tau, c}^{p^e}\, z_{-p^e\tau, c} \pmod{\pi_p}.$$
   Since $v_p(c_\varpi \pi_p) = \frac{1}{p-1}$ (`norm_pow_succ_div_mul_piPrimeInt`, `ThetaProducts.lean:114`), terms divisible by $\pi_p$ in $\Xi$ produce $p$-integral exponentials and are absorbed into $W$, giving `Parameters.exists_hasNormalForm` (`ThetaProducts.lean:443`):
   $$F(\varpi z) = W(z)\,\exp\Bigl(c_\varpi \sum_{e \in I_p^\circ,\, j \ge 0} \lambda_{e,j}\,\Gamma_e(z)^{p^j}\Bigr), \qquad W \in \mathcal{O}[[z]].$$

### 3.3 Null-Frame Change of Variables: How the Ramp $(a/p^e - \kappa(-p^e\tau))_+$ Emerges

Take a jet $P_y(\partial) F(0)$ along a product of minors `minorProd` (`New/Derivatives/Divisibility/Count.lean:119`) for a Young diagram $\kappa_\tau$ at each place $\tau$:
- At $\tau \in \Phi_a$: $a$ columns of height $1$ (representing $a$ differentiations along a single direction), plus $\kappa(\tau)$ columns of height $k$ (the "idle directions").
- At $\tau \notin \Phi_a$: $0$ columns of height $1$, plus $\kappa(\tau)$ columns of height $k$.

To kill the exponential couplings $\Gamma_e(z)$ up to the degree of the jet so that $F(\varpi z(s))$ becomes $p$-integral and Legendre's bound `norm_jet_le_of_isHomogeneous` (`Count.lean:97`) applies, `NullFrames.lean` / `Count.lean` performs a linear substitution $z = z(s)$ (`directionSubst`, `Count.lean:144`). Between a place $\tau \in \Phi_a$ (with $a$ height-1 columns) and its partner $\tau' = -p^e\tau$ (with $\kappa(\tau')$ height-$k$ columns), the coupling $z_{\tau}^{p^e} z_{\tau'}$ can be killed modulo $\pi_p$ in the cheaper of two ways (`rubinstein-rh-outline.tex:1196–1199`):
- Impose a congruence mod $p$ on each of the $\kappa(\tau')$ groups at $\tau'$ (costing $1$ in the determinant valuation per group $\Rightarrow$ total $\kappa(\tau')$); or
- Impose a congruence mod $p^{1/p^e}$ on each of the $a$ differentiations at $\tau$ (costing $1/p^e$ each $\Rightarrow$ total $a/p^e$).

Deducting $\min(a/p^e, \kappa(\tau'))$ from the raw gain $a/p^e$ yields the exact **ramp** (`Parameters.norm_jet_minorProd_le_of_hasNormalForm`, `Count.lean:707–714`):
$$\frac{a}{p^e} - \min\Bigl(\frac{a}{p^e},\, \kappa(-p^e\tau)\Bigr) = \Bigl(\frac{a}{p^e} - \kappa(-p^e\tau)\Bigr)_+.$$
Summing over $e \in I_p$ and multiplying by $v_p(\pi_p)$ produces `D.localPrimeSum p y σ` (`ShortColumns.lean:72`):
$$s_p(y, \sigma) = v_p(\pi_p)\sum_{e \in I_p}\Bigl(\frac{y}{p^e} - \kappa(-p^e \sigma)\Bigr)_+, \qquad \mathrm{gain}_p = m\Bigl(\sum_{\tau \in \Phi_a} s_p(a, \tau) + k \sum_{\sigma \in \Phi} s_p(\kappa(\sigma), \sigma)\Bigr).$$
(Note: `New/Derivatives/Sharpness/BoundAttained.lean` proves this valuation bound is essentially sharp on the CM theta vacuum.)

### 3.4 Where Genuine Finite-Field Stepanov Enters: Exceptional Primes & Hecke Elementary Divisors

A subtlety arises when an inert prime $p$ is **exceptional** (`Data.IsExceptional`, `ShortColumns.lean:118`): $p \not\equiv \pm 1 \pmod m$ and $-p^e \tau \in \Phi_a$ for some $\tau \in \Phi_a$ and odd $e \le \lceil \log_p m \rceil$. Such a collision between two $a$-places causes each lift to lose divisibility $a/p^e$. To repair this without destroying the index bound, `New/UpperBound/Divisibility/LocalDivisibility.lean` applies scaled Hecke operators (`scaledHeckeOperator`) at a **full mark** $\Lambda$ (picking one prime from each conjugate pair induced by $\Phi_a$) once per lift, and proves those operators have small colength (`isOntoUpToColength_prod_scaledHeckeOperator_pow`, `LocalDivisibility.lean:40`).

That elementary-divisor theorem (`New/UpperBound/ElementaryDivisors/ElementaryDivisorTheorem.lean`) is proved by a **literal finite-field Stepanov auxiliary-polynomial argument**:
- `New.stepanov_count` (`New/UpperBound/ElementaryDivisors/RootLemma.lean:61–80`): if a nonzero polynomial $\Phi \in R[X]$ satisfies $X^E \mid \Phi(X + \iota(x))$ for every $x$ in a local ring $W$ with $q$ residue classes, then $E \cdot q \le \deg \Phi$.
- Combined with Gauss filtrations (`gaussFiltration`, `RootLemma.lean:117`) for the Frobenius-twisted action of $\mathrm{SL}_2(W) \subset \mathrm{GL}_k(W)$, Pieri-cone volume counts (`PieriCone.lean`), and Schur-algebra averaging (`AveragingMap.lean`), this bounds the dimension of forms of large defect (`DefectCount.lean`), guaranteeing that the scaled Hecke operator recovers the full divisibility on a submodule of controlled colength.

### 3.5 Exact Archimedean Size Matching: Gaussian Norm, Chowla–Selberg, and Level $N$

Divisibility alone is half the battle: in the one-variable lemniscate model, $v_p(A_a)$ accounts for only $\sim 50\%$ of $\log|A_a|$ (`rubinstein-rh-outline.tex:1328–1332`). Three mechanisms make size match divisibility to $o(a)$:

1. **Bargmann–Fock (Gaussian) Norm**: Evaluating vectors in the polynomial/Weyl representation with $\|z^j\|^2 = j!$ divides $|f^{(j)}(0)|^2$ by $j!$, so $\log(\|v\|^2)$ grows like $\log j! + O(j) = j\log j + O(j)$, matching twice the inert-prime sum $2 \sum_{p \le j,\text{ inert}} \frac{j}{p}\log p = j\log j + O(j)$.
2. **Chowla–Selberg Period Matching (`New/UpperBound/Size/ArchimedeanSize.lean:74–95`)**:
   Each derivative of order $j$ is charged $s_\infty(j) = \log j! + j\log(M/\Omega)$, where
   $$\Omega = \exp\Bigl(\gamma - \mathrm{Re}\frac{L'}{L}(1, \chi_K)\Bigr)\cdot\frac{2\pi}{\mathrm{rd}_E}$$
   (`Parameters.bigOmega`, `Lib/CM/ChowlaSelberg`). By Stirling's formula,
   $$s_\infty(a) - s_{\mathrm{main}} \le a\Bigl(\log \bar{\kappa} + \log\frac{M\,\mathrm{rd}_E}{2\pi}\Bigr) + 1 + \frac{\log a}{2}$$
   (`jetSize_sub_mainPrimeSum_le`, `ArchimedeanSize.lean:74`): the terms $a\log a$, $-a$, $-\gamma a$, and $a\,\mathrm{Re}\,\frac{L'}{L}(1, \chi_K)$ **cancel identically**!
3. **Level Prime $N$ Cancellation (`ArchimedeanSize.lean:105–125`)**:
   The remaining linear excess $m a (\log\bar{\kappa} + \log(M\,\mathrm{rd}_E/2\pi))$ across $m$ lifts is absorbed by choosing a split prime $N = \pi_N \bar{\pi}_N$ with $\log N \in [\log N_-, \log N_- + \sqrt{\log b}]$, where $N_- = \bar{\kappa}^m (M\,\mathrm{rd}_E/2\pi)^{m-1} b^{-15/2}$ (`AdmissibleData.lean:67, 160`). Dividing by powers of $\bar{\pi}_N$ upon restriction $X_m \to Y_m$ subtracts $a \log N$ at every $a$-place, yielding `mul_jetSize_sub_mainPrimeSum_sub_le`:
   $$m\bigl(s_\infty(a) - s_{\mathrm{main}}\bigr) - a\log N \le 32\,a\log b.$$

---

## 4. Part (b): The Chain of Unitary Theta Lifts, Seesaw Identity, Amplification, and Global Product-Formula Contradiction

### 4.1 Exact Unitary Groups, Ranks, Signatures, and Scales

All hermitian spaces are defined over the abelian CM field $E = K(\zeta_{q_1})$ (with maximal totally real subfield $E^+$ of degree $f = \varphi(q_1)$, $2^s = m^{22}$, $l_0 = 3^{\lfloor\log_3 s\rfloor + 4}$, $q_1 = q_0 \cdot 3 l_0 2^s$). Scales satisfy $(\log b)^{100} \le x$, $x^{10^6} \le x_1$, $x_1^{10^6} \le b$, $(\log x_1)^6 \le \log b$ (`AdmissibleData.lean:98–106`), with:
$$m \in [\sqrt{x}, 2\sqrt{x}] \text{ (power of 2)}, \quad r \in [x^5, 3x^5] \text{ (power of 3)}, \quad k = r + 1 - m, \quad t = 5r, \quad \Delta = 2r^8.$$

Four families of hermitian spaces over $E$ appear (`GUIDE.md:11, 34, 110–125`; `Rows.lean`, `Columns.lean`, `Weights.lean`):

| Family | Rank | Signature (at every $\tau \in \Phi$) | Role in Proof |
|---|---|---|---|
| $X_j$ ($0 \le j \le m$) | $n_j = k + j(t+1)$ | **Totally definite** $(n_j, 0)$ | Upper chain $X_0 \to X_1 \to \cdots \to X_m$ of algebraic modular forms (finite class sums of CM theta derivatives). $X_0$ holds **source forms** (`D.SourceForm`). |
| $Y_j$ ($0 \le j \le m$) | $r + jt$ | **Indefinite** with $\lfloor(m-j)/2\rfloor$ minus signs | Lower chain $Y_0 \to Y_1 \to \cdots \to Y_m$. $Y_0 = X_0 \oplus \mathbb{H}^{\oplus\varrho} \oplus \langle -N\rangle$ ($m = 2\varrho + 2$) holds **target forms** (`D.targetForms`). Final space $Y_m \subset X_m$ (rank $n_m - 1 = r + mt$) is **totally definite** (`isStd_spaceY_last`). |
| $W_j$ ($1 \le j \le m$) | $r$ | $m - j$ minus signs (same rank as $Y_0$; $W_m$ definite) | Auxiliary comparison spaces differing from $Y_0$ only in archimedean signs; share the same Hecke eigensystem multiplicities on good forms via a simple trace formula (`EqualMultiplicities.lean`, `Lib/Adelic/TraceFormula/TraceComparison.lean`). |
| $V_j$ ($1 \le j \le m$) | $r + t = 6r$ | **Totally definite** $(r+t, 0)$ | Target of the single comparison lifts $W_j \to V_j$ (`D.goodLift ϑ j`, `D.descentPair ϑ j`) used in Theorem C (`LiftVolumeHeight.lean`). |

### 4.2 Kernels, Schwartz/Fock Data, Weights, and Levels

In `Lib/Weil/DualPair/Defs.lean:119` and `Lib/Weil/Lift.lean:1–55`, a theta lift between hermitian spaces $S, T$ acts via the Weil representation `pairWeil S T a b` on $\mathrm{Hom}(S, T) = T \otimes S^*$ with splitting characters $a, b \in \mathrm{AutChar}(E)$ (twisted by an anticyclotomic character $\vartheta$ of $U(1)(\mathbb{A}_E)$ of weight $0$, tamely ramified on a set $Q$ disjoint from $\bar{Q}$ and prime to $MN$, with $\vartheta, \vartheta^2, \dots, \vartheta^m$ all nontrivial on $Q$: `D.MFoldTwist`).

- **Archimedean Schwartz/Fock Vector (`Lib/Weil/Lift.lean:19–33`, `RowChain.lean:69–77`)**:
  For each infinite place $\tau$, the Schwartz vector is `Fock.polyVector` ($P(\zeta(x)) e^{-|x|^2/2}$) where $P = \text{jointHarmonic}$ is an explicit product of powers of nested minors (`isJointHighest_prod_det_pow_staircaseWeight`, `Lib/Weil/Lift.lean:19`), producing an archimedean `IsEdge` that transfers discrete-series projector kernels `typeKernel (D.paramY j) (D.signsY j)` in both directions (`isArrow_datumY`, `RowChain.lean:92`).
  The Harish-Chandra parameters on $X_j$ (`D.paramX`, `Weights.lean:146`) consist of $[k] + (a_\tau, 0, \dots, 0)$ (with $a_\tau = a$ for $\tau \in \Phi_a$, $0$ else) followed by shifted blocks $-\kappa_i(\tau) + [t+1]$ where $\kappa_i(\tau) = \kappa(\tau) + (i + \frac{1}{2})\Delta$, separated by the huge gap $\Delta = 2r^8$ so all discrete series are integrable and admit Laplace-method localization (`New/Appendix/DiscreteSeries/`).
- **Finite-Place Schwartz Data (`RowChain.lean:28, 75`; `Columns.lean:118–145`)**:
  On the lower chain, `pointDatumY ϑ j` is the indicator function of the standard inclusion modulo the level places (the chosen places dividing $\pi_M$ above $M = p_0 p_1$ and the twist modulus $Q$) and the standard Gaussian/lattice vacuum elsewhere (`modDatum`). On the definite upper chain, `compositeLift` uses vacuum translates glued in pairs above $N$ via `Seesaw.doubleLiftGluing` (`Columns.lean:118`).
- **Good Idempotent $e_0$ and Level $M = p_0 p_1$ (`LabelsAndIndexTypes.lean`, `SpanningTheorem.lean`)**:
  The finite group $\bar{G} = D.\text{chosenGL} = \prod_{i=0,1} \prod_{w \mid p_i} \mathrm{GL}_r(\mathbb{F}_{p_i})$ acts on principal-level forms on $Y_0$. Green's cuspidal characters of $\mathrm{GL}_r(\mathbb{F}_{p_i})$ are indexed by monic squarefree polynomials of degree $r$ (`IsLabel`). Good tuples have no $q_2$-th roots of unity ($q_2 = (q_0 d)^{s+6}$) and at least one primitive polynomial above each of $p_0, p_1$; their central idempotent $e_0$ cuts out `D.targetForms` (forcing cuspidality and guaranteeing clean trace-formula transfer and Galois-rep irreducibility).

### 4.3 The Seesaw Identity & Multiplicity Amplification ($m \asymp \sqrt{x}$)

A Bessel-period Poincaré series $\mathcal{P} = D.\text{poincare}$ maps source forms on definite $U(X_0)$ to automorphic forms on indefinite $U(Y_0)$ (using the unipotent radical of the $\varrho$ hyperbolic planes in $Y_0$). Unfolding the Bessel period one theta lift at a time along the $m$-step chain yields `New.Data.seesaw_identity` (`New/UpperBound/Seesaw/SeesawIdentity.lean:624–628`):
$$\exists\, c_{\mathrm{ss}} \in \mathbb{C}^\times,\;\; \forall \vartheta : D.\text{Twist},\;\; \exists \Psi\text{ (chain datum)},\;\; \forall \varphi \in D.\text{ramifiedSourceForms}, \qquad \Theta_\vartheta(\mathcal{P}\varphi) = c_{\mathrm{ss}} \cdot \mathcal{L}_\vartheta(\Psi, \varphi).$$
Commuting with $e_0$ and $\bar{G}$, and normalizing by $c_B = \prod_{p} p^{-\lfloor \mathrm{gain}_p - \mathrm{err}_p \rfloor}$ (`invGainFactor`, `ShortAndEnough.lean:93`) in $\mathfrak{p} := c_B c_{\mathrm{ss}}^{-1} |\bar{G}| e_0 \mathcal{P}$, the constant $c_{\mathrm{ss}}$ cancels:
$$\Theta_1(g\mathfrak{p}\varphi) = c_B |\bar{G}|\, g e_0\,\mathcal{L}_1(\Psi, \varphi).$$

**How amplification works and why $m \asymp \sqrt{x}$:**
- **Linear gain in $m$**: Each of the $m$ definite lifts $X_{j-1} \to X_j$ applies a matrix of CM theta derivatives of order $a$ at $\Phi_a$ (and $\kappa(\sigma)$ in $k$ idle directions), contributing the prime-sum surplus $\mathrm{rem}$ once more. Across the $m$-step chain, dividing out $c_B$ subtracts $2\sum_p \mathrm{gain}_p \log p$, so the squared length of $\Theta_1(g\mathfrak{p}\varphi)$ beats the baseline $h_{\mathrm{main}}$ by **$-m \cdot \mathrm{rem}$** (`ShortAndEnough.lean:254–286`).
- **Quadratic cost in $m$**: Three error terms scale quadratically in $m$ (`rubinstein-rh-outline.tex:1020, 1259`):
  1. Level-$N$ colength loss in Theorem A: $O(m f b \log N) = O(f m^2 b \log b)$ (since $\log N \asymp m\log b$);
  2. Archimedean size of the comparison operator $U_{j,1}$ in Theorem C: $O(f m b \log^2 b)$ per lift $\Rightarrow O(f m^2 b \log^2 b)$ over $m$ lifts (`LiftVolumeHeight.lean:744–749`);
  3. Congruence/Selmer denominators in Theorem C: $O(f m b \log b)$ per lift $\Rightarrow O(f m^2 b \log b)$ over $m$ lifts (`FitTwistsExist.lean:137–140`).
- **Optimal balance**: Setting $m^2 b \lesssim a = x b$ forces $m \asymp \sqrt{x}$. Dividing `star_inequality` ($m \cdot \mathrm{rem} \le f a (\log b)^5$) by $m \ge \sqrt{x}$ produces the exact critical-line exponent $R_{q_0}(x) \ll x^{-1/2 + \varepsilon}$.

### 4.4 Closing the Global Contradiction: The Three Theorems & Twisted-Lattice Product Formula

The global contradiction does **not** use positivity of a single inner product; it uses **Hadamard's upper bound vs. the Artin–Whaples product formula on a completed Gram determinant** (`New/Reduction/Lattices/Heights.lean:191`, `TwistedLattice.lean:477`):

1. **Theorem A (`ShortAndEnough.lean:254, 373`)**:
   - **(a) Shortness** (`span_short_integralRamified_eq_top`): Integral ramified source forms with $\|\Theta_1(g\mathfrak{p}\varphi)\|_\sigma^2 \le \exp(h_{\mathrm{main}} - m\cdot\mathrm{rem} + f a \log^4 b)$ for all $g \in \bar{G}$ and all $\sigma \in \mathrm{Aut}(\mathbb{C})$ span the source space $S$.
   - **(b) Index** (`indexLe_normalizedPoincare`): For any $T \subset \bar{G}$, any family in $\bigcup_{g \in T} g\mathfrak{p}(S_{\mathbb{Z}})$ has logarithmic index $\delta \le |T| \cdot \dim S \cdot 2 f a \log^3 b$ in `D.targetLattice`, **uniformly across all $m$-fold twists $\vartheta$ of modulus prime to $\ell$**.
2. **Theorem B (`ShortAndEnough.lean:448`, `SpanningTheorem.lean`)**:
   - Unfolding the second moment $\sum_{g \in \bar{G}} \|P^* g P\|_{\mathrm{HS}}^2$ via Poisson summation, Kloosterman sums, and real discrete-series Bessel functions (`New/Spanning/`), and cancelling $\deg \cdot \mathrm{mass}(E, r)$ against $D \le |\bar{G}| \cdot \deg \cdot \mathrm{mass}(E, r)$ (`targetDim_le_card_mul_besselDegree_mul_mass`, `SpanningTheorem.lean:93`), greedy selection yields $T \subset \bar{G}$ with $|T|\dim S \le 5 D \log(1 + 2b^2)$ whose images span at least $n \ge (1 - 4/b^2)D$ dimensions of `D.targetForms`.
3. **Theorem C (`LongForms.lean:214`) — "A Twist for Each Prime"**:
   - Complete the $n$ chosen vectors $y_1, \dots, y_n$ to a basis $y_1, \dots, y_n, z_1, \dots, z_{n'}$ of `D.targetForms` ($n' \le 4D/b^2$) using auxiliary spanning forms (`exists_span_isAuxiliaryForm_eq_top`, `LongForms.lean:59`).
   - Consider the **single fixed algebraic number** $\mathrm{Gram}(1) = \det(\langle \Theta_1 w_i, \Theta_1 w_j \rangle) \neq 0$. Its archimedean conjugates satisfy $|\sigma(\mathrm{Gram}(1))| \le \exp(c + n' b_{\mathrm{short}})$ via Cauchy–Schwarz for conjugates (`CovolumeLe.norm_map_det_gram_le`, `TwistedLattice.lean:294`) and Fischer/Hadamard (`sumElim`, `TwistedLattice.lean:330`).
   - At each prime $\ell$ and isomorphism $\iota : \mathbb{C} \simeq \overline{\mathbb{Q}}_\ell$, rewrite:
     $$\mathrm{Gram}(1) = \bigl(|\gamma(\xi_\iota)|^{2n'}\,\mathrm{Gram}(\xi_\iota)\bigr) \cdot \bigl(|\gamma(\xi_\iota)|^{-2}\bigr)^{n'} \cdot \frac{Z(1)}{Z(\xi_\iota)}, \qquad Z(\xi) := \det(\Theta_\xi^*\Theta_\xi).$$
     Because the index bound $\delta$ holds uniformly for all twists $\xi_\iota$ prime to $\ell$, the first factor has height $\le 2\delta$ (`heightLe_pow_mul_det_gram`, `TwistedLattice.lean:450`). Applying the product formula `HeightLe.nonneg_of_one` (`Heights.lean:191`) yields `TwistedLattice.covolume_add_index_nonneg` (`TwistedLattice.lean:477`):
     $$0 \le c + 2\delta + n'(b_{\mathrm{short}} + b_{\mathrm{denom}}) + b_{\mathrm{volume}}.$$
   - **Factoring $Z(1)/Z(\xi_\iota)$ into single lifts (`NormOfChain.lean:158`, `LongForms.lean:162, 180`)**:
     Using Siegel–Weil-type exchange identities (`TheoremForPartners.lean`, `OneSquare.lean`) moved across $m^2$ squares of a grid of unitary groups (`GridPaths.lean`, `DiagonalTurns.lean`) plus Rallis's inner product formula (`Lib/SiegelWeil/RallisInner/Doubling.lean`) and trace-formula multiplicity matching $Y_0 \leftrightarrow W_j$, the chain ratio factors into $m$ single-lift ratios $Z_j(1)/Z_j(\xi_\iota^j)$ (for $W_j \to V_j$) times explicit partial Hecke $L$-values of $E$.
   - **Evaluating one lift via comparison operators (`LiftVolumeHeight.lean:729–780`)**:
     Constructing an integral comparison operator $U_{j,\eta}$ from gluing lifts of $1$ on $U(1) \to U(2z)$ gives $Z_j(\eta)\,\Delta_j(\eta) = C_j (\Gamma_j(\eta)/\Gamma_j(1))^D$, where $\Gamma_j$ is an explicit product of partial Hecke $L$-values of $E$ at $1 \le z \le t$. The height of $\Gamma_j(1)/\Gamma_j(\xi_\iota^j)$ returns **$-D k \cdot \text{directionAmount}$**, which sums over $j = 1, \dots, m$ to **$-D h_{\mathrm{main}}$**!
   - **Controlling projection denominators $\Delta_j(\xi_\iota^j)$ (`New/Congruences/FitTwistsExist.lean:517`)**:
     Denominators of orthogonal projections onto theta lifts are congruence numbers with "false lifts" (`FalseLifts/`). Via Galois representations attached to definite unitary eigenforms (`Lib/GaloisRep/Main/AllRanks.lean:sphericalCompat_std`), Ribet's method (`FirstOrder/DenominatorBound.lean`), local crystalline cup-product bounds from Kisin modules (`Lifting/CupOrthogonalityBounds.lean`), Taylor–Wiles auxiliary primes (`TrianglePrimes.lean`), and the cyclotomic Euler system bound `exists_length_shaOdd_le` (`Lib/Cyclotomic/OddSha.lean:20`), `exists_isRegularFamily` constructs a twist $\xi_\iota$ for each $\iota$ keeping both projection denominators and $L$-value ratios inside the budget `D.denominatorBudget`.

---

## 5. Part (c): Why the Nov 2026 Proof Stops at Dirichlet $L$-Functions Over $\mathbb{Q}$, and Exact Bottlenecks for `ExtendedRiemannHypothesis.lean` & `ArtinHolomorphy.lean`

### 5.1 What `grh-lean` Immediately Covers vs. Where It Stops (Verified Primary-Source Fact)

In `grh/src/Statements.lean:3–16` and `grh/src/New/Reduction/OneSidedBound.lean:239–268`, the proof covers **all Dirichlet characters $\chi : (\mathbb{Z}/N\mathbb{Z})^\times \to \mathbb{C}^\times$ over $\mathbb{Q}$** by setting $q_0 = 18480 N$.
- **Immediate consequence (via Kronecker–Weber, not yet formalized in `grh-lean`):** For every **abelian** number field $F/\mathbb{Q}$, $\zeta_F(s) = \prod_{\chi \in \widehat{\mathrm{Gal}(F/\mathbb{Q})}} L(s, \chi)$, so `grh-lean` already resolves `ExtendedRiemannHypothesis` for all **abelian** extensions $F/\mathbb{Q}$.
- **Where it stops:** The target statements in this repo ask for:
  1. `StatementsOnly/ExtendedRiemannHypothesis.lean:8–12`: for **arbitrary** number fields $F$ (non-abelian, arbitrary signature $(r_1, r_2)$), $(s - 1)\zeta_F(s)$ extends to an entire function whose zeros in $\mathrm{Re}(s) > 0$ satisfy $\mathrm{Re}(s) = 1/2$.
  2. `StatementsOnly/ArtinHolomorphy.lean:42–51`: for **arbitrary** Galois extensions $L/K$ of number fields and **arbitrary** nontrivial irreducible complex representations $\rho : \mathrm{Gal}(L/K) \to \mathrm{GL}(V)$, the Artin $L$-function $L(s, \rho)$ extends to an **entire** function on $\mathbb{C}$.

### 5.2 Exact Mathematical Bottlenecks to `ExtendedRiemannHypothesis.lean` (Arbitrary Number Fields $F$)

Extending the `grh-lean` architecture from Dirichlet $L$-functions over $\mathbb{Q}$ to $\zeta_F(s)$ for an arbitrary number field $F$ (already for the simplest non-abelian cubic field $F = \mathbb{Q}(\sqrt[3]{2})$!) hits **six concrete structural obstructions**:

#### Obstruction 1 (Rigid Group-Theoretic Obstruction — Verified Mathematical Deduction): *Non-totally-real, non-CM number fields cannot embed into ANY CM field*
In `grh-lean`, the prime-selection condition $n \equiv 1 \pmod{q_0}$ is encoded by the action of Frobenius $F_p \in \mathrm{Gal}(E/\mathbb{Q})$ on the infinite places $\Phi$ of the CM field $E = K(\zeta_{q_1})$ (`ThetaProducts.lean:107, 138`). One might hope to detect prime splitting in an arbitrary number field $F$ (with Galois closure $L/\mathbb{Q}$) by replacing $E = K(\zeta_{q_1})$ with a larger Galois CM field $E$ containing $L$.
- **Theorem (CM Subfield Obstruction):** Let $E/\mathbb{Q}$ be any Galois CM field. Then complex conjugation $c \in \mathrm{Gal}(E/\mathbb{Q})$ is well-defined independently of the embedding $E \hookrightarrow \mathbb{C}$, so $c \in Z(\mathrm{Gal}(E/\mathbb{Q}))$ is **central**. Consequently, for *every* subfield $F \subset E$, complex conjugation preserves $F$ and is independent of the embedding $F \hookrightarrow \mathbb{C}$; hence every subfield of a CM field is either **totally real** or **CM**.
- **Consequence for $F = \mathbb{Q}(\sqrt[3]{2})$:** Its Galois closure $L = \mathbb{Q}(\sqrt[3]{2}, \omega)$ has $\mathrm{Gal}(L/\mathbb{Q}) \cong S_3$, whose center is trivial, while complex conjugation is a transposition (non-central). Therefore **$F = \mathbb{Q}(\sqrt[3]{2})$ cannot embed into ANY CM field $E$**! Even if one decomposes $\zeta_{\mathbb{Q}(\sqrt[3]{2})}(s) = \zeta(s) L(s, \psi_3)$ for a cubic ray-class Hecke character $\psi_3$ of the imaginary quadratic field $K_0 = \mathbb{Q}(\omega)$, the class field $L$ cut out by $\psi_3$ is dihedral ($S_3$) over $\mathbb{Q}$ and **still cannot embed into any CM field**.

#### Obstruction 2 (Unitary Group / Shimura Variety Obstruction): *No totally definite unitary groups or discrete series over fields with complex places*
The alternative to embedding $F$ into $E$ over $\mathbb{Q}$ is to **change the base field from $\mathbb{Q}$ to $F$** (or to the maximal totally real subfield). However:
- `grh-lean` relies at every step on **totally definite unitary groups** $U(X_j)$ (compact at every $\infty$-place, yielding finite class sums and algebraic modular forms), **discrete series** on $U(Y_j)$ (`Lib/DiscreteSeries/`), and **signature-$(1, n-1)$ unitary Shimura varieties** (`Lib/Shimura/`, `Lib/GaloisRep/Main/AllRanks.lean`) to attach Galois representations to eigenforms.
- Unitary groups $U(V)$ for a quadratic extension $E/F$ can be totally definite (and admit Shimura varieties / discrete series at all archimedean places) **only if the base field $F$ is totally real** and $E/F$ is CM! If $F$ has even a single complex place $v$ (such as $F = \mathbb{Q}(\sqrt[3]{2})$), then $U_n(E_v/F_v) \cong \mathrm{GL}_n(\mathbb{C})$ is **non-compact** (no finite class sums / algebraic modular forms) and has **no discrete series** for $n \ge 2$!

#### Obstruction 3 (Even for Totally Real Non-Abelian $F$): *Non-abelian Frobenius partner pairing & character selection*
Even restricting to a **totally real non-abelian** number field $F$ (e.g. a totally real $S_3$-cubic field, whose Galois closure $L$ IS totally real so $E = L \cdot K(\zeta_{q_1})$ IS a CM field!):
- The logarithmic derivative of $\zeta_F(s)$ has prime-power weight $\Lambda_F(p^h) = (\log p) \cdot \#\{\text{fixed points of }\mathrm{Frob}_p^h\text{ on }G/H\}$ ($G = \mathrm{Gal}(L/\mathbb{Q})$, $H = \mathrm{Gal}(L/F)$), which depends on the **conjugacy class** of $\mathrm{Frob}_p^h$ in non-abelian $G$.
- In `grh-lean`, $\Phi = \mathrm{Gal}(E/K)$ is an **abelian** group $(\mathbb{Z}/q_1\mathbb{Z})^\times$, so the Frobenius action at $p$ is globally given by multiplication by a single group element $-p^e \in \Phi$ (`PrimeSums.lean:89–108`), and the Behrend sparse set $\Phi_b$ (`Existence.lean:80`) uses a single cyclic generator $g = 1 + 3 l_0 q_0$ of order $2^s$ to avoid 3-term geometric progressions across all primes $\ell \le kt$. For non-abelian $G$, Frobenius elements $\mathrm{Frob}_p \in G$ vary over conjugacy classes and do not commute with a single cyclic tower action on $\Phi$; the two-scale identity (`PrimeSums.lean:177`) and `IsSparse` (`AdmissibleData.lean:58`) must be redesigned around conjugacy-class / coset-space combinatorics on $G \times (\mathbb{Z}/q_1\mathbb{Z})^\times$.

#### Obstruction 4 (Analytic Reduction — Quadratic-Twist Zero-Density Thinness): *Family size $X$ vs. conductor $d^{[F:\mathbb{Q}]}$*
To apply Landau's one-sided criterion to the inert-prime sum
$$S_{F,d}(y) = \sum_{N\mathfrak{a} \le y} \Lambda_F(\mathfrak{a})\bigl(1 - \chi_d(N\mathfrak{a})\bigr)\Bigl(\frac{1}{N\mathfrak{a}} - \frac{1}{y}\Bigr),$$
one must exclude zeros of the quadratic twist $L(s, \chi_{F,d}) = \zeta_{F(\sqrt{-d})}(s)/\zeta_F(s)$ (a Hecke $L$-function of degree $n = [F:\mathbb{Q}]$ over $\mathbb{Q}$, entire because $F(\sqrt{-d})/F$ is quadratic) in a box $\mathrm{Re}(s) \ge \beta, |\mathrm{Im}(s)| \le H$.
- In `Lib/Analytic/QuadraticTwist.lean`, for $F = \mathbb{Q}$ ($n = 1$), varying $d \le X$ gives a family of size $\asymp X$ with conductor $q \asymp X$, so the approximate functional equation / theta-series length is $\sqrt{q} \asymp X^{1/2}$ and Pólya–Vinogradov beats the off-diagonal easily.
- For a degree-$n$ number field $F$, twisting by rational primes $d \le X$ produces a family of size only $\asymp X$, whereas the analytic conductor of $L(s, \chi_{F,d})$ is $\asymp d^n \asymp X^n$ (approximate functional equation length $\sqrt{q} \asymp X^{n/2}$). For $n \ge 3$, the 1-parameter family of rational-$d$ twists is **strictly thinner than $\sqrt{q}$** ($X \ll X^{n/2}$), so mean-square / Pólya–Vinogradov zero-density over rational $d$ breaks down. (Replacing rational $d$ by quadratic CM extensions $K_F/F$ restores family size $\asymp X$ against norm $X$, but only for totally real $F$, and replaces the single CM elliptic curve over $\mathbb{Q}(\sqrt{-d})$ by higher-dimensional CM abelian varieties over $F$.)

#### Obstruction 5 (Period Matching): *Chowla–Selberg vs. Euler–Kronecker Constant $\gamma_F$ & Non-Abelian Colmez Conjecture*
In `ArchimedeanSize.lean:87–95`, exact matching of the constant term $c_1 = \mathrm{Re}\frac{L'}{L}(1, \chi_K) - \gamma - 1$ comes from the classical **Chowla–Selberg formula** (`Lib/CM/ChowlaSelberg`) for CM elliptic curves over $K = \mathbb{Q}(\sqrt{-d})$.
- For a general number field $F$, the constant term of the prime sum involves the **Euler–Kronecker constant** $\gamma_F = \lim_{s \to 1}(\frac{\zeta_F'}{\zeta_F}(s) + \frac{1}{s-1})$ and $\frac{L'}{L}(1, \chi_{F,d})$.
- When $F$ is totally real and $E/F$ is a CM quadratic extension, the period analogue of Chowla–Selberg is **Colmez's conjecture** (expressing Faltings heights of CM abelian varieties in terms of $\frac{L'}{L}(0, \chi)$)—proved for abelian CM fields (Colmez, Obus, Yang) and *on average* over CM types (Andreatta–Goren–Howard–Madapusi Pera; Yuan–Zhang), but **still open for individual non-abelian CM types**. (Note: if one only varies $E$ by adjoining cyclotomic roots over a fixed non-abelian totally real $L$, it is an *open hypothesis* whether the averaged Colmez formula suffices or whether $L$-factors can be cancelled in the two-scale identity as non-principal $\psi \neq 1$ constants cancel in `PrimeSums.lean:177`!)
- When $F$ is not totally real, there is no CM quadratic extension $E/F$ at all.

#### Obstruction 6 (Denominator Control in Theorem C): *Cyclotomic `OddSha` Euler System Requires Abelian $E/\mathbb{Q}$*
To bound the congruence denominators $\Delta_j(\xi_\iota^j)$ in Theorem C, `Lib/Cyclotomic/OddSha.lean:20` proves `exists_length_shaOdd_le`: a uniform explicit integer $X \le 2^{4(N+t+3)^{27}} h_E$ whose $\ell$-adic valuation bounds `Selmer.shaOdd` at *every* prime $\ell$ and twist $e < t$.
- This proof (`Lib/Cyclotomic/Voronoi`, `Stickelberger`, `Kolyvagin/DerivativeCocycles`) **explicitly requires $E \subset \mathbb{Q}(\mu_N)$ (abelian over $\mathbb{Q}$)** so that Jacobi sums / Stickelberger elements generate a Kolyvagin Euler system over $\mathbb{Q}$ (`OddSha.lean:7, 30–49`).
- For a non-abelian CM field $E$, no general Stickelberger / Kolyvagin Euler system bounding $\mathrm{Ш}^1(E, \mathcal{O}/\ell^n(-e))^-$ uniformly in $\ell$ is known (this is close to the non-abelian Iwasawa main conjecture / Coates–Sinnott for general CM fields).

> **Hypothesis on Alpöge's Remark ("I expect, with more time, the Extended Riemann Hypothesis too", `alpoge-remark.txt:8`):**
> Based on Obstructions 1–6, extending the Nov 2026 method to arbitrary `NumberField.dedekindZeta F s` is **not** a straightforward parameter tweak of `grh-lean`. For **totally real** (or CM) fields $F$, one might attempt to adapt the method using totally definite unitary groups over $F$ / CM abelian varieties, averaged Colmez, and new non-abelian Selmer bounds. For **arbitrary** number fields $F$ (like $\mathbb{Q}(\sqrt[3]{2})$), **either** one must abandon CM-unitary-group theta lifts in favor of a fundamentally more general automorphic/shtuka object (e.g., $\mathrm{GL}_n$ / absolute shtuka / motivic periods not restricted to CM fields), **or** reduce ERH for $F$ via Langlands automorphy / Brauer induction—which itself runs directly into `ArtinHolomorphy`.

---

### 5.3 Exact Mathematical Bottlenecks to `ArtinHolomorphy.lean`

`StatementsOnly/ArtinHolomorphy.lean:42–51` asks for a fundamentally **different** and **strictly orthogonal** theorem from GRH: proving that every irreducible non-trivial Artin $L$-function $L(s, \rho)$ (over an arbitrary Galois extension $L/K$) is **entire** (`Differentiable ℂ f`). Even a hypothetical full proof of ERH for all Dedekind zeta functions would **not** imply `ArtinHolomorphy`, and the Nov 2026 GRH engine fails at the very first step:

1. **Holomorphy Is an Input, Not an Output, of Landau's Positivity Criterion (`Criterion.lean:58–78`)**:
   Landau's lemma detects poles of $-\frac{L'}{L}(s)$ in $\mathrm{Re}(s) > \frac{1}{2}$ **only because** $L(s, \psi)$ is *already known to be entire*, so every pole of $-\frac{L'}{L}(s)$ is a **zero** of $L(s, \psi)$ with **positive** residue $+m_\rho > 0$. If $L(s, \rho)$ had an unknown **pole** of order $m$ at $s_0$, it would contribute a **negative** residue $-m < 0$ to $-\frac{L'}{L}(s, \rho)$—the exact opposite sign of a zero! A one-sided upper bound on prime sums cannot rule out poles (in fact, a real pole at $s_0 \in (\frac{1}{2}, 1)$ could hide zeros!).
2. **Non-Positive / Complex-Valued Prime Weights $\chi_\rho(\mathrm{Frob}_v)$**:
   For an irreducible Artin representation $\rho$ of dimension $d_\rho \ge 2$, the logarithmic derivative $-\frac{L'}{L}(s, \rho) = \sum_{v, k} \chi_\rho(\mathrm{Frob}_v^k) \log(Nv) (Nv)^{-ks}$ has **oscillatory, non-positive (often non-real) coefficients** $\chi_\rho(\mathrm{Frob}_v^k)$. In `grh-lean`, positivity of the residue sum `n s` (`Criterion.lean:57`) comes from summing over ALL characters $\psi \pmod{q_0}$ with equal weight $1$ (the indicator $\mathbf{1}_{n \equiv 1 (q_0)}$). Applying the analogous sum over all irreducible $\rho \in \widehat{G}$ with weight $\dim \rho$ simply recovers $\zeta_L(s) = \prod_\rho L(s, \rho)^{\dim \rho}$, which is *already* known to be holomorphic away from $s = 1$ (Hecke) and tells you **nothing** about whether a zero of one $L(s, \rho_1)$ cancels a pole of another $L(s, \rho_2)$!
3. **Brauer Induction Cannot Exclude Poles on $\mathrm{Re}(s) = 1/2$**:
   By Brauer's induction theorem, $L(s, \rho) = \prod_i L(s, \psi_i)^{n_i}$ ($n_i \in \mathbb{Z}$, $\psi_i$ 1-dimensional Hecke characters of intermediate subfields $F_i$). Even if one proved ERH for **all** Hecke $L$-functions of **all** number fields, that would only exclude zeros of the denominator factors off $\mathrm{Re}(s) = 1/2$—proving holomorphy of $L(s, \rho)$ on $\mathbb{C} \setminus \{\mathrm{Re}(s) = 1/2\}$, **leaving potential poles on the critical line $\mathrm{Re}(s) = 1/2$ completely untouched**!
4. **True Domain of `ArtinHolomorphy`**:
   Ruling out poles of $L(s, \rho)$ on $\mathrm{Re}(s) = 1/2$ (and in general for non-solvable groups like $A_5$ over general $K$, or higher-dimensional $\rho$) is a **representation-theoretic / Langlands automorphy** problem (base change, potential automorphy, automorphy lifting, or converse theorems for $\mathrm{GL}_n$), not an analytic prime-sum inequality problem.

---

## 6. Summary & Implications for Stage B (Synthesis Feed)

1. **What `grh-lean` truly invents (verified):**
   - **Arithmetic high-order vanishing over $\mathbb{Z}$** via CM theta-function formal groups at inert primes (`ThetaProducts.lean:443`, `Count.lean:707`), coupled across embeddings of $E = K(\zeta_{q_1})$ to produce sharp ramp divisibility $(a/p^e - \kappa(-p^e\tau))_+$.
   - **Multiplicity amplification** via $m \asymp \sqrt{x}$ iterated unitary theta lifts ($X_0 \to \cdots \to X_m$ and $Y_0 \to \cdots \to Y_m$) linked by Kudla's seesaw identity (`SeesawIdentity.lean:624`).
   - **Baseline cancellation & prime-by-prime twisting** in a `TwistedLattice` Gram determinant (`MainInequality.lean:87`, `TwistedLattice.lean:477`), where an enormous uncomputed baseline $h_{\mathrm{main}}$ drops out between Hadamard (Theorems A, B) and the product formula + Siegel–Weil exchanges + Selmer/Kolyvagin denominator bounds (Theorem C).
2. **Sharp Target Triage for Stage B (inferred from Section 5):**
   - **`ExtendedRiemannHypothesis.lean` for abelian $F/\mathbb{Q}$:** Already implied by `grh-lean` + Kronecker–Weber (formalization bridge only).
   - **`ExtendedRiemannHypothesis.lean` for general $F$ (e.g. $\mathbb{Q}(\sqrt[3]{2})$):** Blocked by the **CM Subfield Obstruction** (Obstruction 1), **non-existence of totally definite unitary groups at complex places** (Obstruction 2), **thin rational-$d$ twist family** (Obstruction 4), **non-abelian Colmez conjecture** (Obstruction 5), and **non-abelian `OddSha` Euler system** (Obstruction 6). Requires a genuinely new non-CM / non-abelian mechanism.
   - **`ArtinHolomorphy.lean`:** Strictly orthogonal to Stepanov/Landau prime-sum methods; requires Langlands automorphy / patching / converse-theorem machinery, not `grh-lean`.
   - **Cross-pollination with `Arithmetic.MilnorWood` (Stage A Synthesis question):** Notice that `grh-lean`'s core engine—*comparing archimedean norm bounds against $p$-adic divisibility via a twisted Gram determinant / product formula (`TwistedLattice`) with $m$ iterated lifts amplifying vanishing*—lives naturally in the same Bost-slope / Arakelov-height paradigm as `Arithmetic.MilnorWood` (`SharpMordellConjecture.lean`), and over $\mathbb{Q}$ (for genus-0 *abc* and `EffectiveRoth`) **does NOT hit the non-CM / complex-place obstructions of general-field ERH**!
