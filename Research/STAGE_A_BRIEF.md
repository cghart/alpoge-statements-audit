# Phase 2 — Stage A Brief: Primary-Source Forensics, Genus-0 `MilnorWood` Isolation & Falsification Harness

Goal: Before attempting frontier proof search (Stage B), extract the exact mathematical and Lean mechanisms from Alpöge/Sernau's public November 2026 GRH codebase and Peter Scholze's 2025–2026 Absolute Shtuka / Gestalten work, isolate the minimal elementary genus-0 `Arithmetic.MilnorWood` gap underlying rational *abc*, and build a sub-second Python falsification harness.

## Hard Integrity Rules
1. `StatementsOnly/` remains strictly immutable (`shasum -a 256 -c SHA256SUMS.txt` must pass 41/41).
2. Work on branch `phase2-research`. Keep external cloned repos and downloaded PDFs inside `Research/sources/` (gitignored). Commit all distilled Markdown reports, Python scripts, and zero-`sorry` Lean reduction skeletons inside `Research/`.
3. Any Lean `.lean` file added under `Research/` (or `Reductions/`) MUST have **zero `sorry`s** and **zero custom `axiom`s** (pass unproved target lemmas strictly as explicit hypotheses `h : CandidateLemma`, verified with `#print axioms`).

---

## Stage A Roster & Pinning (Cross-Model Setup)

Pin models explicitly when adding swarm workers:
- `grh-forensics` → **`Gemini 4 Neon (High)`**
- `shtuka-recon` → **`Gemini 4 Neon (High)`**
- `milnor-wood-reducer` → **`Claude Opus 5.5 (High)`**
- `falsification-harness` → **`Gemini 4 Neon (Medium)`**

---

## Workstreams & Deliverables

### 1. `grh-forensics` (`Gemini 4 Neon (High)`) — Dissecting `lsernau/grh-lean` & Nov 2026 GRH
- Create `Research/sources/` and shallow-clone Luke Sernau's compressed Lean 4 GRH repo:
  `git clone --depth 1 https://github.com/lsernau/grh-lean Research/sources/grh-lean`
  (If the repo URL moved or needs search, search GitHub / `https://riemannhypothesisclaude.org` and pull Michael Rubinstein's, Robin Zhang's, and Andrew Sutherland's public November 2026 exposition notes on Alpöge's GRH proof.)
- Extract the **exact mathematical and Lean architecture** of Alpöge's November 2026 proof:
  1. How "Stepanov auxiliary high-order vanishing" is constructed over $\mathbb{Z}$ without characteristic-$p$ Frobenius;
  2. The exact chain of unitary theta lifts (which groups, which kernel/Schwarz functions, how vanishing multiplicity is amplified, and how the archimedean/global positivity or product-formula contradiction closes);
  3. Why the Nov 2026 proof stops at Dirichlet $L$-functions over $\mathbb{Q}$, and the **exact mathematical bottleneck** to proving `StatementsOnly/ExtendedRiemannHypothesis.lean` (`NumberField.dedekindZeta F s` for arbitrary number fields $F$) and `StatementsOnly/ArtinHolomorphy.lean`.
- **Deliverable:** `Research/GRH_STEPANOV_MECHANISM.md` (with exact Lean file/theorem citations and explicit mathematical equations—no hand-waving).

### 2. `shtuka-recon` (`Gemini 4 Neon (High)`) — Scholze's Absolute Shtukas / Gestalten vs. `Arithmetic.MilnorWood`
- Download and analyze primary sources into `Research/sources/`:
  - Peter Scholze's Bonn lecture notes on *Gestalten*: `https://people.mpim-bonn.mpg.de/scholze/Gestalten.pdf`
  - Peter Scholze, *Berkovich Motives*: `https://arxiv.org/pdf/2412.03382` (`arXiv:2412.03382`)
  - Przemysław Chojecki (Sept 2026), *Arithmetic Shtukas with Moving Legs and Arithmetic Descent* (locate via arXiv / web search), plus any late-2026 community notes linking absolute shtukas to Alpöge's Dec 7 announcement.
- Extract the concrete mathematical data of a candidate **$\mathbb{Z}$-shtuka / absolute shtuka** ($\mathbb{R}_{\ge 1}$ norm-rescaling flows, $p$-adic Frobenius specialization at finite places, moving legs, modifications across archimedean + finite places).
- Compare line-by-line against `Arithmetic.MilnorWood` in `StatementsOnly/SharpMordellConjecture.lean` (`IsPointedCurve`, `IsDisc`, `IsMarkedDisc`, `IsDivisorDisc`, `HasUnitMass`, `IsIntegralForm`, `IsLogarithmic`, `PolarFormsLe`) to determine how `IsDisc` coordinate rescaling ($X \mapsto \mu_v^{-1} X$ across all places) and logarithmic pluriform duality relate to modifications of an absolute shtuka.
- **Deliverable:** `Research/ABSOLUTE_SHTUKA_SYNTHESIS.md`.

### 3. `milnor-wood-reducer` (`Claude Opus 5.5 (High)`) — Stripping Genus-0 `MilnorWood` Down to Elementary Rung-0 *abc* & Roth
- Study `StatementsOnly/SharpMordellConjecture.lean` (specifically `Arithmetic.MilnorWood` lines 40–235, `DivisorFormsAt 0 n`, `LineHeightWith`, `PsiFibre`), `StatementsOnly/AbcInequalityRationals.lean`, `StatementsOnly/EffectiveRoth.lean`, and `STUDY_GUIDE.md`.
- Specialize the `Arithmetic.MilnorWood` machine to **genus $g = 0$, ground field $F = \mathbb{Q}$, marked points $\{0, 1, \lambda\}$ at $\infty$** (corresponding to $a + b = c$ via $\lambda = -a/b$ or $a/c$):
  1. Strip away all scheme/genus-$g$ generality to formulate the **single cleanest, minimal elementary lemma over $\mathbb{Q}[X]$ / $\mathbb{Q}(\!(X)\!)$** that directly implies `AbcInequalityRationals` (up to explicit constants).
  2. Analyze the **quantitative exponent fingerprints** in `EffectiveRoth.lean` ($2^{2^{64}(n+1)^6(\lfloor\log_2(d(n+1))\rfloor+2)^5}$) and `AbcInequalityRationals.lean` ($\mathrm{tower}_3(12n+90)$): what auxiliary-space dimension / number of variables / theta-lift steps produces $(n+1)^6 (\log d)^5$ in Roth and a 3-story exponential tower linear in $12n$ in rational *abc*?
  3. Pinpoint the **exact missing step** where naive differentiation $\frac{d^k}{dX^k}$ over $\mathbb{Z}$ fails (archimedean growth vs. $p$-adic divided-power/denominator loss) and what properties an "arithmetic Stepanov / shtuka operator" must satisfy to close that gap.
- Formalize a **zero-`sorry` Lean 4 Rung-0 reduction skeleton** (`Research/Rung0AbcSkeleton.lean`, added to `lakefile.toml` or `Reductions/`) proving `ElementaryGenusZeroMilnorWood → TextbookAbcOverQ` cleanly (`#print axioms` verified).
- **Deliverables:** `Research/RUNG0_MILNOR_WOOD_GAP.md` and `Research/Rung0AbcSkeleton.lean`.

### 4. `falsification-harness` (`Gemini 4 Neon (Medium)`) — Fast Numerical Counterexample Suite
- Build an executable Python 3 suite `Research/falsify_harness.py` (with `pytest` or CLI self-test `python3 Research/falsify_harness.py`) containing:
  1. Curated extremal *abc* triples (Reyssat $2 + 3^{10}\cdot 109 = 23^5$, De Weger, Nitaj, Oesterlé, $1 + 8 = 9$, $1 + 2400 = 2401$, $3 + 125 = 128$, parametric families $1 + (2^k - 1) = 2^k$, $1 + (3^{2^k} - 1) = 3^{2^k}$) and extremal Szpiro elliptic curves;
  2. Extremal rational approximations to algebraic numbers ($\sqrt{2}$, $\sqrt[3]{2}$, $2^{1/d}$, golden ratio, roots of $x^d - x - 1$) for testing `EffectiveRoth` auxiliary bounds;
  3. Explicit Laurent-disc (`IsMarkedDisc`) & logarithmic pluriform (`PolarFormsLe`) numerical evaluators at $g = 0$ over $\mathbb{Q}$ so any candidate bound on disc radii $(\mu_\infty, \nu_p)$ can be checked numerically across primes $p$ and $\infty$ in milliseconds;
  4. NumericalDedekind zeta / Dirichlet $L$-function evaluation helpers for small quadratic/cubic fields (`ℚ(i)`, `ℚ(√-3)`, `ℚ(√5)`, `ℚ(∛2)`).
- Run the harness and save its baseline verification output in `Research/HARNESS_BASELINE.md`.

### 5. Joint Stage A Synthesis (`Research/STAGE_A_SYNTHESIS.md`)
- Once `grh-forensics`, `shtuka-recon`, `milnor-wood-reducer`, and `falsification-harness` report back, have `milnor-wood-reducer` (`Claude Opus 5.5 (High)`) and `coordinator` (`Gemini 4 Neon (High)`) synthesize the findings into `Research/STAGE_A_SYNTHESIS.md`:
  - How `grh-lean`'s Stepanov/theta-lift engine + Scholze's absolute shtukas connect to the genus-0 `MilnorWood` gap and `ERH`;
  - **2–3 concrete, mathematically precise, falsifiable Stage B candidate definitions/lemmas** ranked by plausibility and testability;
  - Exact recommended Stage B battle plan (`ERH` vs. genus-0 `MilnorWood` *abc* vs. `EffectiveRoth`).
- Verify `shasum -a 256 -c SHA256SUMS.txt` (41/41 OK), `lake build`, and `python3 Research/falsify_harness.py`, and commit all `Research/` deliverables on `phase2-research`.
