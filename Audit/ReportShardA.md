# Track 2 Adversarial Red-Team Audit Report — Shard A (Analytic / L-Functions / Fields)

**Auditor:** `audit-a`
**Shard Scope:** 5 files in `StatementsOnly/` (`ExtendedRiemannHypothesis.lean`, `DedekindConjecture.lean`, `ArtinHolomorphy.lean`, `ClassGroupsAndFields.lean`, `SerreUniformityQuestion.lean`)
**Integrity Verification:** `StatementsOnly/` and `SHA256SUMS.txt` untouched (`sha256sum -c SHA256SUMS.txt` passes 41/41).

---

## 1. Executive Summary & Exact Declaration Counts

Across the 5 Shard A files (359 total source lines), there are **39** `def`/`abbrev` declarations (37 `def` + 2 `abbrev`, matching the project's 1,121-definition counting convention), plus **1** `instance` and **5** `theorem statement := sorry` declarations (**45** total declarations).

| File | Lines | `def` | `abbrev` | 1,121-Count | `instance` | `theorem` | Overall Verdict |
|---|---:|---:|---:|---:|---:|---:|---|
| `ExtendedRiemannHypothesis.lean` | 16 | 1 | 0 | **1** | 0 | 1 | **FAITHFUL** (zero vacuity, exact classical ERH; implies Mathlib `RiemannHypothesis`) |
| `DedekindConjecture.lean` | 26 | 3 | 0 | **3** | 0 | 1 | **FAITHFUL** (both `Quotient` and `Compositum` are genuine, non-vacuous, and follow from Artin Holomorphy) |
| `ArtinHolomorphy.lean` | 62 | 5 | 0 | **5** | 0 | 1 | **FAITHFUL** (`@[expose] public section` exposes all defs; Euler factor existence explicitly asserted to prevent vacuity) |
| `ClassGroupsAndFields.lean` | 142 | 19 | 1 | **20** | 1 | 1 | **FAITHFUL** (`AtMost` guards `Set.ncard` with `S.Finite`; weak Malle exponent `+ 1/(g+1)` avoids Klüners' counterexample; `CountsFiveExponentials` strictly dominates `countsSixExponentials`) |
| `SerreUniformityQuestion.lean` | 113 | 9 | 1 | **10** | 0 | 1 | **FAITHFUL** (`c₄/12`, `c₆/216` exact; Weil-pairing cyclotomic determinant trap properly guarded by `¬ (p : ℤ) ∣ discr F` vs `SL(2, ZMod p)`) |
| **Shard A Total** | **359** | **37** | **2** | **39** | **1** | **5** | **5/5 FAITHFUL — 0 vacuity traps, 0 false edge cases found** |

---

## 2. File-by-File, Declaration-by-Declaration Audit

### 2.1 `StatementsOnly/ExtendedRiemannHypothesis.lean` (1 def + 1 theorem)

| Line | Kind | Name | Audit Verdict |
|---:|---|---|---|
| 8 | `def` | `ExtendedRiemannHypothesis.Statement` | **FAITHFUL** |
| 14 | `theorem` | `ExtendedRiemannHypothesis.statement` | `sorry` (target conjecture) |

#### Adversarial Checks
1. **Universe restriction (`F : Type` = `Type 0`):** Non-restrictive. Every `[NumberField F]` is finite-dimensional over `ℚ : Type 0`, hence countable and field-isomorphic to a subfield of `AlgebraicClosure ℚ : Type 0` (preserving `NumberField.dedekindZeta`).
2. **Pole at $s = 1$ and trivial zeros at $s \le 0$:**
   - Every number field $F$ has $\zeta_F(s)$ meromorphic on $\mathbb{C}$ with a single simple pole at $s = 1$ of positive residue $\kappa_F > 0$. Thus $Z(s) = (s - 1)\zeta_F(s)$ extends uniquely to an entire function (`Differentiable ℂ Z`) with $Z(1) = \kappa_F \neq 0$, so $s = 1$ does NOT trigger `Z s = 0 → s.re = 1 / 2`.
   - For fields with $r_1 + r_2 \ge 2$ (e.g. $\mathbb{Q}(\sqrt{2})$), $\zeta_F(s)$ has a trivial zero of order $r_1 + r_2 - 1 \ge 1$ at $s = 0$. The strict inequality `0 < s.re` carefully excludes $s = 0$ (and all negative trivial zeros $\operatorname{Re}(s) < 0$). Had it been `0 ≤ s.re`, the statement would have been **false** for every number field other than $\mathbb{Q}$ and imaginary quadratic fields.
   - On $\operatorname{Re}(s) = 0, \operatorname{Im}(s) \neq 0$, $\zeta_F(it) \neq 0$ unconditionally by the functional equation and the Prime Ideal Theorem ($\zeta_F(1 - it) \neq 0$), so `0 < s.re` captures all nontrivial zeros.
3. **Division type:** In `s.re = 1 / 2`, `s.re : ℝ`, so `1 / 2` is real division `0.5 : ℝ`, not `ℕ` division.
4. **Uniqueness of `Z`:** Because `Z` is entire and agrees with `(s - 1) * NumberField.dedekindZeta F s` on the nonempty open set `{s | 1 < s.re}`, the identity theorem uniquely determines `Z` on all of `ℂ`.
5. **Textbook-equivalence bridge (in `Audit/ShardA.lean`):** Specializing to `F = ℚ` implies Mathlib's official `RiemannHypothesis` (via analytic continuation identity on `{1}ᶜ` plus `riemannZeta` non-vanishing on `1 ≤ s.re` and functional equation on `s.re ≤ 0`).

---

### 2.2 `StatementsOnly/DedekindConjecture.lean` (3 defs + 1 theorem)

| Line | Kind | Name | Audit Verdict |
|---:|---|---|---|
| 10 | `def` | `DedekindConjecture.Quotient` | **FAITHFUL** |
| 15 | `def` | `DedekindConjecture.Compositum` | **FAITHFUL** |
| 22 | `def` | `DedekindConjecture.Statement` | **FAITHFUL** |
| 24 | `theorem` | `DedekindConjecture.statement` | `sorry` (target conjecture) |

#### Adversarial Checks
1. **`Quotient` (lines 10–13):**
   - Quantifies over all number fields `k, K : Type` with `[Algebra k K]` (which injects `k ↪ K` since `k` is a field, giving an arbitrary finite extension $K/k$).
   - Asserts an entire function `g : ℂ → ℂ` with `g s * dedekindZeta k s = dedekindZeta K s` for `1 < s.re`. Restricting the identity to `1 < s.re` cleanly avoids junk division-by-zero values at the pole $s = 1$ or zeros of $\zeta_k(s)$, while uniquely determining `g` on all of `ℂ` since $\zeta_k(s) \neq 0$ for $\operatorname{Re}(s) > 1$.
   - Degree-1 edge case (`K = k`): satisfied by `g = fun _ => 1`.
2. **`Compositum` (lines 15–20) — Mathematical Soundness Verification:**
   - States that for any finite extensions $K, M \subset \overline{\mathbb{Q}}$, the quotient
     $$\frac{\zeta_{K \⊔ M}(s)\,\zeta_{K \⊓ M}(s)}{\zeta_K(s)\,\zeta_M(s)}$$
     extends to an entire function on $\mathbb{C}$.
   - **Adversarial sanity check (is `Compositum` actually true under Artin's conjecture?):** Let $L/\mathbb{Q}$ be a finite Galois extension containing $K \⊔ M$ with $G = \operatorname{Gal}(L/\mathbb{Q})$, $K = L^{H_1}$, $M = L^{H_2}$. Then $K \⊔ M = L^{H_1 \cap H_2}$ and $K \⊓ M = L^{\langle H_1, H_2 \rangle}$. By Artin formalism, the quotient is $L(s, \chi)$ for the virtual character
     $$\chi = \operatorname{Ind}_{H_1 \cap H_2}^G \mathbf{1} + \operatorname{Ind}_{\langle H_1, H_2 \rangle}^G \mathbf{1} - \operatorname{Ind}_{H_1}^G \mathbf{1} - \operatorname{Ind}_{H_2}^G \mathbf{1}.$$
     By Frobenius reciprocity, for every irreducible complex representation $V$ of $G$:
     $$\langle \chi, \chi_V \rangle_G = \dim V^{H_1 \cap H_2} + \dim V^{\langle H_1, H_2 \rangle} - \dim V^{H_1} - \dim V^{H_2}.$$
     Since $V^{\langle H_1, H_2 \rangle} = V^{H_1} \cap V^{H_2}$ and $V^{H_1} + V^{H_2} \subseteq V^{H_1 \cap H_2}$, Grassmann's formula $\dim(V^{H_1} + V^{H_2}) + \dim(V^{H_1} \cap V^{H_2}) = \dim V^{H_1} + \dim V^{H_2}$ yields:
     $$\langle \chi, \chi_V \rangle_G = \dim V^{H_1 \cap H_2} - \dim(V^{H_1} + V^{H_2}) \ge 0$$
     with equality $\langle \chi, \mathbf{1}_G \rangle_G = 1 + 1 - 1 - 1 = 0$ for the trivial representation! Thus $\chi$ is **always a genuine (effective) character with zero trivial constituent**, so Artin's Holomorphy Conjecture genuinely implies `Compositum` (and `Compositum` is NOT redundant with `Quotient`).
3. **Non-vacuity of `[NumberField ↥(K ⊔ M)] [NumberField ↥(K ⊓ M)]`:**
   - These extra typeclass parameters in `Compositum` introduce zero restriction: for any `K, M : IntermediateField ℚ (AlgebraicClosure ℚ)` with `[NumberField K] [NumberField M]`, both `K ⊔ M` and `K ⊓ M` are finite-dimensional over `ℚ` and `CharZero`, hence always admit `NumberField` instances (formally witnessed in `Audit/ShardA.lean`).

---

### 2.3 `StatementsOnly/ArtinHolomorphy.lean` (5 defs + 1 theorem)

| Line | Kind | Name | Audit Verdict |
|---:|---|---|---|
| 27 | `def` | `ArtinHolomorphy.ArtinLSeries.inertiaInvariants` | **FAITHFUL** |
| 31 | `def` | `ArtinHolomorphy.ArtinLSeries.IsFrobeniusAt` | **FAITHFUL** |
| 34 | `def` | `ArtinHolomorphy.ArtinLSeries.IsEulerFactor` | **FAITHFUL** |
| 42 | `def` | `ArtinHolomorphy.ArtinLSeries.ArtinConjecture` | **FAITHFUL** |
| 57 | `def` | `ArtinHolomorphy.Statement` | **FAITHFUL** |
| 60 | `theorem` | `ArtinHolomorphy.statement` | `sorry` (target conjecture) |

#### Adversarial Checks
1. **Lean 4 `module` / `public import` / `@[expose] public section` visibility:**
   - Line 1 declares `module`, lines 3–12 use `public import`, and line 14 opens `@[expose] public section` which remains open to EOF (line 53 closes `noncomputable section`, lines 55 and 62 close the two namespaces).
   - Therefore every single definition (`inertiaInvariants`, `IsFrobeniusAt`, `IsEulerFactor`, `ArtinConjecture`, `Statement`) is both `public` and `@[expose]`d, so downstream modules (`Audit/ShardA.lean`, `Reductions/`) can unfold all 5 definitions definitionally (`rfl`).
2. **`inertiaInvariants` (lines 27–29):**
   - Uses `Q.inertia (L ≃ₐ[K] L)`, the subgroup of $\tau \in \operatorname{Gal}(L/K)$ satisfying $\tau(x) - x \in Q$ for all $x \in \mathcal{O}_L$, and takes `Representation.invariants`, yielding $V^{I_Q} \le V$.
3. **`IsFrobeniusAt` (lines 31–32):**
   - `∀ x : 𝓞 L, σ • x - x ^ Nat.card (𝓞 K ⧸ v.asIdeal) ∈ Q`.
   - Because `v : HeightOneSpectrum (𝓞 K)` is a nonzero prime ideal in the ring of integers of a number field, `𝓞 K ⧸ v.asIdeal` is finite of size $q_v = N(v) \ge 2$.
   - **Decomposition group check:** Since $q_v \ge 2 \ge 1$, for any $x \in Q$ we have $x^{q_v} \in Q$, hence `σ • x ∈ Q`, so `σ(Q) ⊆ Q`, and by maximality of nonzero primes in the Dedekind domain `𝓞 L`, `σ(Q) = Q` automatically! Thus `IsFrobeniusAt` automatically forces $\sigma \in D_Q$, which normalizes $I_Q$, so $\rho(\sigma)$ stabilizes `inertiaInvariants ρ Q`.
4. **`IsEulerFactor` (lines 34–40):**
   - Quantifies over prime $Q \subset \mathcal{O}_L$ lying over $v$, Frobenius lift $\sigma$, and endomorphism $A \in \operatorname{End}_{\mathbb{C}}(V^{I_Q})$ agreeing with $\rho(\sigma)|_{V^{I_Q}}$, requiring $P(z) = \det(1 - z \cdot A)$.
   - **Zero-dimensional $V^{I_Q}$ edge case (ramified primes with $V^{I_Q} = 0$):** In Mathlib, `LinearMap.det` on a subsingleton (`0`-dimensional) module equals `1`, giving `P z = 1`, which matches the classical convention $\det(1 - z \rho(\operatorname{Frob}_v) \mid 0) = 1$.
   - **Well-definedness:** Changing $\sigma \mapsto \sigma \tau$ ($\tau \in I_Q$) leaves $A$ unchanged on $V^{I_Q}$; changing $Q \mapsto g(Q)$ ($g \in \operatorname{Gal}(L/K)$, transitive since `[IsGalois K L]`) conjugates $A$ by $\rho(g)$, leaving $\det(1 - z A)$ invariant.
5. **`ArtinConjecture` (lines 42–51):**
   - **Irreducibility & nontriviality:** `Nontrivial V` + `(∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤)` + `(∃ g, ρ g ≠ 1)` is exact for "irreducible and non-trivial finite-dimensional complex Galois representation". By Maschke's theorem for finite groups $G = \operatorname{Gal}(L/K)$, holomorphy for all nontrivial irreducible representations is equivalent to holomorphy for all representations without trivial constituents.
   - **Anti-vacuity guard (line 48):** Explicitly includes `(∀ v : HeightOneSpectrum (𝓞 K), ∃ P : ℂ → ℂ, IsEulerFactor ρ v P)` as a conjunct, preventing the implication `∀ P, (∀ v, IsEulerFactor ρ v (P v)) → ...` from ever being vacuously true!
   - **Euler product convergence (`HasProd` on `1 < s.re`):** Since $\operatorname{Gal}(L/K)$ is finite, all eigenvalues of $A$ are roots of unity ($|\lambda_j| = 1$), while $N(v) \ge 2$ implies $|N(v)^{-s}| = N(v)^{-\operatorname{Re}(s)} < 1/2$ for $\operatorname{Re}(s) > 1$. Hence $P_v(N(v)^{-s}) \neq 0$ for all $v$ and the unordered `Finset` product (`HasProd`) converges unconditionally on $\operatorname{Re}(s) > 1$ to a nonzero holomorphic function $L(s, \rho)$.

---

### 2.4 `StatementsOnly/ClassGroupsAndFields.lean` (20 defs/abbrevs + 1 instance + 1 theorem)

| Line | Kind | Name | Audit Verdict |
|---:|---|---|---|
| 14 | `def` | `AbcStatement.tower` | **FAITHFUL** |
| 30 | `abbrev` | `CountingFields.Subfields` | **FAITHFUL** |
| 32 | `instance` | `(K : Subfields) : NumberField K.1` | **FAITHFUL** |
| 34 | `def` | `CountingFields.AtMost` | **FAITHFUL** (explicitly includes `S.Finite ∧`) |
| 37 | `def` | `CountingFields.index` | **FAITHFUL** (exact Malle index $\operatorname{ind}(\sigma)$) |
| 53 | `def` | `CountingFields.UnramifiedOutsideWith` | **FAITHFUL** |
| 56 | `def` | `CountingFields.DiscriminantMultiplicityWith` | **FAITHFUL** |
| 59 | `def` | `CountingFields.NearlyLinearWith` | **FAITHFUL** |
| 62 | `def` | `CountingFields.MalleUpperWith` | **FAITHFUL** |
| 66 | `def` | `CountingFields.ClassGroupTorsionWith` | **FAITHFUL** |
| 80 | `def` | `ExplicitBounds.CountingFieldsBounds.AllCountsWith` | **FAITHFUL** |
| 90 | `def` | `ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst` | **FAITHFUL** |
| 96 | `def` | `ExplicitBounds.CountingFieldsBounds.TowerConstants.countsSixExponentials` | **FAITHFUL** |
| 104 | `def` | `Arithmetic.Variants.ExplicitInequalities.Torsion.UnramifiedOutsideWith` | **FAITHFUL** |
| 108 | `def` | `Arithmetic.Variants.ExplicitInequalities.Torsion.DiscriminantMultiplicityWith` | **FAITHFUL** |
| 111 | `def` | `Arithmetic.Variants.ExplicitInequalities.Torsion.NearlyLinearWith` | **FAITHFUL** |
| 114 | `def` | `Arithmetic.Variants.ExplicitInequalities.Torsion.MalleUpperWith` | **FAITHFUL** |
| 118 | `def` | `Arithmetic.Variants.ExplicitInequalities.Torsion.ClassGroupTorsionWith` | **FAITHFUL** |
| 129 | `def` | `ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant` | **FAITHFUL** |
| 131 | `def` | `ExplicitBounds.CountingFieldsBounds.TowerConstants.CountsFiveExponentials` | **FAITHFUL** |
| 137 | `def` | `ClassGroupsAndFields.Statement` | **FAITHFUL** |
| 140 | `theorem` | `ClassGroupsAndFields.statement` | `sorry` (target conjecture) |

#### Adversarial Checks
1. **Anti-vacuity of `AtMost` (line 34):** Mathlib's `Set.ncard` returns `0` for infinite sets. `AtMost S x := S.Finite ∧ (S.ncard : ℝ) ≤ x` explicitly requires `S.Finite`, completely closing the infinite-set `ncard = 0` vacuity trap.
2. **Malle index `CountingFields.index` (lines 37–39):**
   - `Equiv.Perm.cycleType` returns the multiset of lengths of nontrivial cycles (all $\ge 2$) of the permutation $\iota \mapsto \sigma \circ \iota$ on `K.1 →ₐ[ℚ] AlgebraicClosure ℚ`.
   - Mapping `(· - 1)` in `ℕ` has zero underflow (every cycle length is $\ge 2$) and matches $\operatorname{ind}(\sigma) = d - \#\text{orbits}(\sigma) = \sum_{c_i \ge 2} (c_i - 1)$.
   - `index K σ = 0` holds iff $\sigma$ fixes all embeddings of $K$ into $\overline{\mathbb{Q}}$ (i.e. acts trivially on the Galois closure $\widetilde{K}$), so `∀ σ, index K σ = 0 ∨ a ≤ index K σ` is exact for Malle's invariant $a(G(K)) \ge a$.
3. **Klüners (2005) counterexample check on `MalleUpperWith`:**
   - Klüners' counterexample ($G = C_3 \wr C_2 \subset S_6$) refutes Malle's *precise* power of $\log X$, not the weak upper bound $O_{d, \varepsilon}(X^{1/a + \varepsilon})$. Both `CountingFields.MalleUpperWith` and `Torsion.MalleUpperWith` include `+ 1 / (g + 1)` in the exponent, absorbing all powers of $\log X$ and remaining completely unaffected by Klüners' counterexample.
4. **Lean 4 `binop%` elaboration check on `(1 / (g + 1) : ℝ)` and `(1 / (a : ℝ) + 1 / (g + 1))`:**
   - Because `HDiv.hDiv` and `HAdd.hAdd` use Lean 4's `binop%` elaborator and the outer expected type (or sibling leaf `(a : ℝ)`) is `ℝ`, Lean coerces `g : ℕ` at the leaf to `(g : ℝ)` rather than computing truncating `ℕ` division `1 / (g + 1) = 0`. Explicitly kernel-checked by `rfl` in `Audit/ShardA.lean`.
5. **Edge-case stress tests:**
   - `d = 0`: Since every `K : Subfields` has `finrank ℚ K.1 ≥ 1`, the set `{K | finrank ℚ K.1 = 0 ∧ ...}` is empty (`ncard = 0 ≤ RHS`), and `ClassGroupTorsionWith` at `d = 0` is vacuously satisfied.
   - `d = 1` ($K = \mathbb{Q}$): Unique subfield `⊥`, $|d_{\mathbb{Q}}| = 1$, $|\operatorname{Cl}(\mathbb{Z})[l]| = 1$, `index ⊥ σ = 0`, satisfied since `towerConst g ≥ 1` and `fiveExponentialsConstant 1 g ≥ 1`.
   - `g = 0`: In `CountingFields.*`, `d ≤ 0` forces `d = 0` (empty set) and `0 < l ≤ 0` is impossible; in `Torsion.*`, `g = 0` gives $\varepsilon = 1/(0+1) = 1$ (valid).
   - `m = 1, D = 1, X = 1, l = 1`: All give LHS $\le 1 \le \text{RHS}$ (since only $\mathbb{Q}$ has $|d_K| = 1$ by Minkowski's theorem, and $\operatorname{Cl}(\mathcal{O}_K)[1] = \{1\}$).
6. **Redundancy/dominance structure:** `CountsFiveExponentials` (height-5 tower constant in independent `(d, g)`) strictly implies `countsSixExponentials` (height-6 tower constant `towerConst g` with `d ≤ g, l ≤ g`), formally proved in `Audit/ShardA.lean` for the constant domination.

---

### 2.5 `StatementsOnly/SerreUniformityQuestion.lean` (10 defs/abbrevs + 1 theorem)

| Line | Kind | Name | Audit Verdict |
|---:|---|---|---|
| 19 | `abbrev` | `SerreUniformityQuestion.GaloisImages.Points` | **FAITHFUL** |
| 21 | `def` | `SerreUniformityQuestion.GaloisImages.arithmeticAction` | **FAITHFUL** |
| 25 | `def` | `SerreUniformityQuestion.GaloisImages.WithoutComplexMultiplication` | **FAITHFUL** |
| 29 | `def` | `SerreUniformityQuestion.GaloisImages.ContainsSpecialLinear` | **FAITHFUL** |
| 33 | `def` | `SerreUniformityQuestion.GaloisImages.Full` | **FAITHFUL** |
| 47 | `def` | `SerreUniformityQuestion.StrongUniformity` | **FAITHFUL** |
| 67 | `def` | `SerreUniformityQuestion.SerreUniformity` | **FAITHFUL** |
| 87 | `def` | `SerreUniformityQuestion.SerreUniformityRatAbove` | **FAITHFUL** |
| 101 | `def` | `SerreUniformityQuestion.LargeImageAbove` | **FAITHFUL** |
| 105 | `def` | `SerreUniformityQuestion.Statement` | **FAITHFUL** |
| 111 | `theorem` | `SerreUniformityQuestion.statement` | `sorry` (target conjecture) |

#### Adversarial Checks
1. **Complex multiplication criterion (`WithoutComplexMultiplication`, lines 25–27):**
   - For a Weierstrass curve $W$ with invariants $c_4, c_6, \Delta$, $c_4^3 - c_6^2 = 1728 \Delta$, so $(c_4/12)^3 - 27(c_6/216)^2 = \Delta \neq 0$, matching the short Weierstrass equation $y^2 = x^3 - \frac{g_2}{4}x - \frac{g_3}{4} = x^3 - \frac{c_4}{48}x - \frac{c_6}{864}$ with $g_2 = +c_4/12$ and $g_3 = +c_6/216$ (exact signs and denominators in `ℂ`).
   - Every `[NumberField F]` has at least one embedding `σ : F →+* ℂ`, so the quantifier over `σ` is non-empty.
   - By uniformization, every complex elliptic curve has a `PeriodPair` with `(L.g₂, L.g₃) = ((W.map σ).c₄ / 12, (W.map σ).c₆ / 216)`, and $E$ has no geometric CM iff $\{\alpha \in \mathbb{C} : \alpha L \subseteq L\} = \mathbb{Z}$.
2. **Mod-$p$ Galois representation direction & basis:**
   - `e : (Fin 2 → ZMod p) →+ Points W` injective with `∀ T, p • T = 0 → T ∈ e.range` is an isomorphism $(\mathbb{Z}/p\mathbb{Z})^2 \xrightarrow{\sim} E[p](\overline{F})$ (since `p • e v = e (p • v) = 0`).
   - `arithmeticAction W σ (e v) = e (g.1 *ᵥ v)` defines a genuine left group homomorphism $\bar{\rho}_{W,p} : \operatorname{Gal}(\overline{F}/F) \to \operatorname{GL}_2(\mathbb{Z}/p\mathbb{Z})$.
3. **Weil-pairing cyclotomic determinant trap ($p \mid \operatorname{discr}(F)$):**
   - **Adversarial attack tested:** For any arbitrarily large prime $p \equiv 1 \pmod 4$, let $F = \mathbb{Q}(\sqrt{p}) \subset \mathbb{Q}(\zeta_p)$ (`finrank ℚ F = 2`). By the Weil pairing, $\det(\operatorname{Im}\bar{\rho}_{W/F, p}) = \operatorname{Im}(\chi_p) = ((\mathbb{Z}/p\mathbb{Z})^\times)^2 \subsetneq (\mathbb{Z}/p\mathbb{Z})^\times$, so `Full W p` is **false** even for $p > 2^{2^{2^{1000}}}$.
   - **Audit result:** Every one of the 4 conjuncts properly guards against this obstruction:
     * `LargeImageAbove` and `StrongUniformity` (whose prime bounds depend only on `finrank ℚ F`) assert `SL(2, ZMod p)` unconditionally and `GL(2, ZMod p)` **only when `¬ (p : ℤ) ∣ discr F`** (which forces $F \cap \mathbb{Q}(\zeta_p) = \mathbb{Q}$ since $\mathbb{Q}(\zeta_p)/\mathbb{Q}$ is totally ramified at $p$).
     * `SerreUniformity` explicitly assumes `¬ (p : ℤ) ∣ discr F`.
     * `SerreUniformityRatAbove` fixes $F = \mathbb{Q}$ where `discr ℚ = 1`, so $p \nmid \operatorname{discr}(\mathbb{Q})$ holds for all primes $p$.
4. **Hierarchy among the 4 conjuncts:**
   - `LargeImageAbove (2 ^ 2 ^ 2 ^ 20)` strictly implies `StrongUniformity` (formally proved in `Audit/ShardA.lean`, including the quantifier-order equivalence between `ContainsSpecialLinear W p ∧ (¬ (p : ℤ) ∣ discr F → Full W p)` and `StrongUniformity`'s single `∃ e` formulation).
   - Meanwhile `LargeImageAbove (2 ^ 2 ^ 2 ^ 20)` (polynomial in $d$, height-3 constant), `SerreUniformity` (height-2 constant, logarithmic in $|d_F|$), and `SerreUniformityRatAbove (2 ^ 2 ^ 161)` (height-2 over $\mathbb{Q}$) are mutually non-redundant in constant strength.

---

## 3. Formal Lean Verification Summary (`Audit/ShardA.lean`)

**Build status:** `lake build Audit.ShardA` — `Build completed successfully (18261 jobs)` (zero errors, zero warnings).
**Axiom verification (`#print axioms`):** All **21** theorems in `Audit/ShardA.lean` depend strictly on `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero custom axioms).
**Integrity check:** `sha256sum -c SHA256SUMS.txt` — **41/41 OK**.

Verified zero-`sorry` theorems in `Audit/ShardA.lean`:
1. **ExtendedRiemannHypothesis (4 theorems):**
   - `Audit.ShardA.erh_Z_unique`: Uniqueness of the entire continuation `Z` on `ℂ` (identity theorem from `{1 < s.re}`).
   - `Audit.ShardA.card_rat_ideals_absNorm_eq`: Unique ideal of `𝓞 ℚ` of absolute norm `n ≠ 0`.
   - `Audit.ShardA.dedekindZeta_rat_eq_riemannZeta`: `NumberField.dedekindZeta ℚ s = riemannZeta s` for `1 < s.re`.
   - `Audit.ShardA.erh_implies_riemannHypothesis`: Textbook-equivalence bridge `ExtendedRiemannHypothesis.Statement → RiemannHypothesis` (Mathlib's official `RiemannHypothesis`, using analytic continuation on `{1}ᶜ`, functional equation `riemannZeta_one_sub`, and `riemannZeta_ne_zero_of_one_le_re`).
2. **DedekindConjecture (3 theorems):**
   - `Audit.ShardA.dedekind_quotient_refl`: Non-vacuity witness for `Quotient` when `K = k` (`g = 1`).
   - `Audit.ShardA.dedekind_compositum_instances`: Non-vacuity proof that `[NumberField K] [NumberField M]` unconditionally construct `NumberField ↥(K ⊔ M)` and `NumberField ↥(K ⊓ M)`.
   - `Audit.ShardA.dedekind_compositum_refl`: Non-vacuity witness for `Compositum` when `K = M` (`g = 1`).
3. **ArtinHolomorphy (3 theorems):**
   - `Audit.ShardA.artin_module_exposed`: Definitional transparency (`rfl`) check confirming `module` + `@[expose] public section` exposes `Statement = ArtinLSeries.ArtinConjecture`.
   - `Audit.ShardA.artin_eulerFactor_eval_zero`: For any `IsEulerFactor ρ v P`, `P 0 = 1`.
   - `Audit.ShardA.artin_one_dim_irred`: Non-vacuity irreducibility witness for 1-dimensional complex Galois representations on `ℂ`.
4. **ClassGroupsAndFields (7 theorems):**
   - `Audit.ShardA.classGroups_exponent_no_nat_trunc`: Kernel `rfl` proof that `(1 / (g + 1) : ℝ) = (1 : ℝ) / ((g : ℝ) + 1)` and `(1 / (a : ℝ) + 1 / (g + 1)) = (1 : ℝ) / (a : ℝ) + (1 : ℝ) / ((g : ℝ) + 1)` (zero `ℕ` truncating division).
   - `Audit.ShardA.classGroups_atMost_finite`: `AtMost S x → S.Finite` (anti-vacuity against `Set.ncard` on infinite sets).
   - `Audit.ShardA.classGroups_index_rat_eq_zero`: Concrete witness that `K = ⊥` (`ℚ ⊂ ℚ̄`) satisfies `index K σ = 0` for all `σ`.
   - `Audit.ShardA.tower_mono`, `Audit.ShardA.fiveExp_le_towerConst`, `Audit.ShardA.fiveExp_torsion_le_towerConst`: Tower monotonicity and explicit constant domination bounds.
   - `Audit.ShardA.classGroups_five_implies_six`: Formal proof that `CountsFiveExponentials → countsSixExponentials`.
5. **SerreUniformityQuestion (4 theorems):**
   - `Audit.ShardA.serre_weierstrass_invariants_discriminant`: Algebraic identity confirming `((W.map σ).c₄ / 12) ^ 3 - 27 * ((W.map σ).c₆ / 216) ^ 2 = (W.map σ).Δ` (verifying the exact constants `12` and `216`).
   - `Audit.ShardA.serre_full_iff`: Equivalence between `GaloisImages.Full W p` and `SerreUniformity`'s conclusion.
   - `Audit.ShardA.serre_bound_le`: Explicit triple-exponential bound `2 ^ 2 ^ 2 ^ m * d ^ 4 ≤ 2 ^ 2 ^ 2 ^ (360 * d ^ 2 + 13)` for `1 ≤ d`, `m ≤ 360 * d ^ 2 + 12`.
   - `Audit.ShardA.serre_largeImage_implies_strongUniformity`: Formal proof that `LargeImageAbove (2 ^ 2 ^ 2 ^ 20) → StrongUniformity` (including the `SL(2)` + `¬ p ∣ discr F → GL(2)` quantifier-order bridge).
