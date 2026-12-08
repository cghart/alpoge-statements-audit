# Phase 2 — Stage B Gate Sprint Brief (`GPT-6.2 Astra` × `Claude Opus 5.5` × `Gemini 4 Neon`)

Time-boxed (~35–40 min) empirical falsification & Lean bridge sprint executing the Stage B battle plan from `Research/STAGE_A_SYNTHESIS.md` (§4–§5), with a **strict hard-stop rule**.

## Hard Integrity & Stop Rules
1. **`StatementsOnly/` is strictly immutable:** `shasum -a 256 -c SHA256SUMS.txt` MUST pass 41/41.
2. **Kernel honesty:** Zero `sorry`s, zero custom `axiom`s, and zero `native_decide` across all `.lean` files (`lake build` + `#print axioms` + `Audit/VerifyAxioms.lean`).
3. **3-Lab Execution (`Codex GPT-6.2 Astra` + `Claude Opus 5.5 High` + `Gemini 4 Neon`):**
   - `codex-cli 0.174.0` is installed at `/home/user/.npm-global/bin/codex` with `sympy`, `mpmath`, and `numpy` available in `python3`.
   - Workers assigned to use **Codex Astra 6.2** MUST delegate their core symbolic/Python implementation and mathematical analysis by invoking:
     ```bash
     /home/user/.npm-global/bin/codex exec --trust -m gpt-6.2-astra -c model_reasoning_effort="high" -s danger-full-access -C "$PWD" -o /tmp/codex_<task>.md "<DETAILED_PROMPT>"
     ```
     (Note: `/home/user/alpoge-statements/Research/sources/grh-lean` holds the Stage A `grh-lean` clone; always pass that absolute path when referencing `grh-lean` from inside a git worktree!)
4. **Hard Stop Rule:** Execute Gates `B0`, `B1`, `B2`, and `B3`, cross-referee the results between `Claude Opus 5.5 (High)` and `GPT-6.2 Astra`, verify all Lean builds and Python scripts, commit `Research/STAGE_B_VERDICT.md` + all new files on `phase2-research`, and **STOP** (do NOT launch open-ended `B4` Lean grind unless a gate passes ALL of its kill criteria with an explicit closed-form surviving lemma, in which case prove only a self-contained local lemma or report the exact verified breakthrough in `STAGE_B_VERDICT.md`).

---

## Stage B Swarm Roster (Isolated `share` Worktrees)

Pin worker models explicitly via `swarm(action="add", ...)`:
- `b0-lean-bridges` → **`Claude Opus 5.5 (High)`** (`workspace: "share"`)
- `b1-astra-abc` → **`Gemini 4 Neon (Medium)`** driving **`Codex GPT-6.2 Astra (high)`** (`workspace: "share"`)
- `b2-astra-erh` → **`Gemini 4 Neon (Medium)`** driving **`Codex GPT-6.2 Astra (high)`** (`workspace: "share"`)
- `b3-astra-roth` → **`Gemini 4 Neon (Medium)`** driving **`Codex GPT-6.2 Astra (high)`** (`workspace: "share"`)

---

## Workstreams & Gates

### 1. `b0-lean-bridges` (`Claude Opus 5.5 (High)`) — Verified Number-Field Twisted-Stepanov & Abelian `ERH` Bridges
Create `Research/StageBBridges.lean` (register in `lakefile.toml` `Research` `roots` and add to `Audit/VerifyAxioms.lean` on merge) proving two zero-`sorry` Lean 4 bridges:
1. **Task B0.1 (`PerPrimeTwistedStepanov` over number fields $\implies$ `TextbookAbcOverQ` & `AbcInequalityRationals.Statement`):**
   - Formalize `STAGE_A_SYNTHESIS.md` §4 Candidate 1 (`PerPrimeTwistedStepanov`): given a number field $E/\mathbb{Q}$, a single fixed global element $G \in E^\times$, and weight $w > 0$ satisfying `(C1-∞)` archimedean bound, `(C1-p)` $p$-local bounds (allowing prime-dependent algebraic refactorings $G = G_p \cdot R_p$ referencing the **same** global $G$, enforcing `K-SS`), and `(C1-int)` integrality outside $p \mid abc$, prove via the field norm $N_{E/\mathbb{Q}}(G) \in \mathbb{Q}^\times$ and the product formula that `TextbookAbcOverQ (ε / (1 - ε)) (K ^ (1 / (1 - ε)))` (and `AbcInequalityRationals.Statement` for matching tower parameters) holds with zero `sorry`s!
2. **Task B0.2 (`DirichletGRH` $\implies$ Abelian / Cyclotomic / Quadratic `ExtendedRiemannHypothesis`):**
   - Formalize clean `DirichletGRH` (matching `lsernau/grh-lean/grh/src/Main.lean`: for every Dirichlet character $\chi$, $(s-1)\zeta(s)$ and $L(s, \chi)$ ($\chi \ne 1$) extend to entire functions whose zeros in $\operatorname{Re}(s) > 0$ satisfy $\operatorname{Re}(s) = 1/2$).
   - Prove in Lean 4 (zero `sorry`s, leveraging `Reductions/Analytic/` and Mathlib's `NumberField.dedekindZeta`) that:
     (a) For every number field $F$ whose Dedekind zeta function factors on $\operatorname{Re}(s) > 1$ as a finite product of Dirichlet $L$-functions $\zeta_F(s) = \zeta(s) \prod_{i} L(s, \chi_i)$ ($\chi_i$ nontrivial primitive/nonprincipal Dirichlet characters), `DirichletGRH` implies the full `StatementsOnly/ExtendedRiemannHypothesis.lean` conclusion for $F$ (`∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧ (∀ s, 1 < s.re → Z s = (s - 1) * dedekindZeta F s) ∧ (∀ s, 0 < s.re → Z s = 0 → s.re = 1 / 2)`); AND
     (b) Unconditionally discharge that hypothesis for $F = \mathbb{Q}$ (and quadratic/cyclotomic instances to the fullest extent supported cleanly by Mathlib v4.36 + `Reductions/Analytic/EulerProduct.lean`).

### 2. `b1-astra-abc` (`Neon Medium` + `Codex GPT-6.2 Astra`) — Gate G1: Genus-0 *abc* Pluriform Optimizer & `G(λ)` Stress Test
Invoke `codex exec` (`gpt-6.2-astra`, `model_reasoning_effort="high"`) in your worktree to:
1. Update `Research/falsify_harness.py`: rename `evaluate_marked_disc_g0` to `separating_disc_g0_surrogate` (keeping backwards-compatible alias if needed) and add exact Legendre/Frey curve local invariants ($v_p(\Delta_{\min})$, $f_p$, Tate parameter valuation $v_p(q_p)$).
2. Build and run `Research/gate_b1_abc.py` (`numpy`/`sympy`/`mpmath`):
   - **Gate K1a (Pluriform Deficit Scaling):** Across all **28 *abc* triples** in the harness and **$m \in \{3, 4, \dots, 20\}$**, optimize admissible pluriform numerators $Q(z)$ in $H^0(\mathbb{P}^1, mK + (m-1)\Delta)$ (testing both monomial/Jacobi-like exponent tuples $(r_1, r_2, r_3)$ and full continuous/integer polynomial optimization of $Q(z)$ under archimedean $L^{2/m}$-unit-mass `HasUnitMass` and finite-place `IsLogarithmic` integrality). Measure $\delta(m) = \log c - \sup \mathrm{LHS}/m$, fit $\delta(m)/\log c \approx \alpha m^{-\gamma} + \beta$ on the top-10 quality triples (Reyssat, De Weger, Nitaj, etc.), and test **Kill Criterion `K1a`**!
   - **Gates K1b, K1c, K-SS (Explicit `G(λ)` Candidates):** Formulate and test 3 concrete global $G(\lambda) \in E^\times$ candidates (e.g., Gram determinant of basis sections of $\omega(\log \Delta)^{\otimes m}$, Tate-curve $\widehat{\mathbb{G}}_m$ canonical Frobenius-lift refactorings on $E_\lambda$, and $S_3$-invariant cross-ratio determinants) against `(C1-∞)`, `(C1-p)` in exact rational arithmetic, `(C1-int)`, Mersenne scaling $1 + (2^k - 1) = 2^k$ ($k \le 60$, `K1c`), and `K-SS`.
3. Write complete numerical tables, fitted exponents, and an explicit **PASS / KILL** verdict in `Research/GATE_B1_ABC_RESULTS.md`.

### 3. `b2-astra-erh` (`Neon Medium` + `Codex GPT-6.2 Astra`) — Gate G2: `grh-lean` Non-Abelian $S_3$ Cubic `ERH` Census & $\mathbb{Q}(\sqrt{229})$ Numerics
Invoke `codex exec` (`gpt-6.2-astra`, `model_reasoning_effort="high"`) pointing at `/home/user/alpoge-statements/Research/sources/grh-lean` to:
1. **Gate K3a (`grh-lean` Abelianness Dependency Census):** Inspect `grh-compact/` and `grh/src/New/` + `grh/src/Lib/` module-by-module. Classify every file by whether it transfers unchanged to a degree-2 dihedral Hecke $L$-function $L(s, \psi)$ over $\mathbb{Q}(\sqrt{229})$ (for $F = \mathbb{Q}[x]/(x^3 - 4x - 1)$, $\Delta = 229$, $\zeta_F(s) = \zeta(s)L(s, \psi)$) twisted by quadratic CM extensions $\mathbb{Q}(\sqrt{229}, \sqrt{-d})$, OR depends essentially on cyclic abelianness of $\Phi \cong (\mathbb{Z}/q_1)^\times$ (partner pairing $\tau \mapsto -p^e\tau$, Behrend set, `OddSha`, Colmez/Chowla–Selberg). Compute exact directory percentages and evaluate **`K3a`**.
2. **Gate K3b ($\mathbb{Q}(\sqrt{229})$ Cubic Ring-Class Hecke $L$-Function Numerics):** Build and run `Research/gate_b2_s3_erh.py` (`mpmath`):
   - Construct the explicit cubic class-group character $\psi$ of $\mathbb{Q}(\sqrt{229})$ ($h = 3$, fundamental unit of norm $-1$), verify $\zeta_F(s) = \zeta(s)L(s, \psi)$ prime-by-prime across split/inert/ramified primes $p \le 500$, verify the completed functional equation $\Lambda(s, \psi) = \Lambda(1-s, \bar\psi)$ to >25 digits (`K3b`), verify low-lying zeros on $\operatorname{Re}(s) = 1/2$, and test `grh-lean`'s inert-prime Riesz sum criterion $S_d(y)$ across quadratic CM twists of $\psi$!
3. Save full module census tables, numerics, and explicit **GO / DEFER** verdict in `Research/GATE_B2_ERH_RESULTS.md`.

### 4. `b3-astra-roth` (`Neon Medium` + `Codex GPT-6.2 Astra`) — Gate G3: `EffectiveRoth` Diagonal Siegel Zero-Index & `H1` Drift
Invoke `codex exec` (`gpt-6.2-astra`, `model_reasoning_effort="high"`) in your worktree to:
1. Build and run `Research/gate_b3_roth.py` (`sympy` exact rational arithmetic):
   - For $\alpha \in \{\sqrt{2}, \sqrt[3]{2}, 2^{1/4}, \text{real root of } x^3 - x - 1\}$, $m \in \{2, 3, 4\}$, and polynomial degrees $r_h \le 12$, compute exact bases of the Siegel auxiliary nullspace $\{P \in \mathbb{Q}[X_1, \dots, X_m] : \operatorname{ind}_{(\alpha, \dots, \alpha)}(P) \ge \theta m\}$;
   - Measure the **exact diagonal vanishing index** $\operatorname{ind}_{(x/y, \dots, x/y)}(P)$ (i.e. order of vanishing of $P(T, \dots, T)$ or minimal weighted derivative order nonvanishing at $(x/y, \dots, x/y)$) across convergents $x/y$ of $\alpha$—testing both generic Siegel vectors, minimal-height integer Siegel vectors, and symmetric/anti-diagonal-projected subspaces—to test **Kill Criterion `K2a`**!
   - Also run an exact symbolic/numerical fit of **`K2b`** (`H1` Roth-to-*abc* composition intercept drift $5 \log_2(2n)$ vs `L`-free variants).
2. Write exact index tables and **PASS / KILL (`K2a`, `K2b`)** verdicts in `Research/GATE_B3_ROTH_RESULTS.md`.

---

## Final Cross-Lab Referee & Hard-Stop Deliverable (`Research/STAGE_B_VERDICT.md`)
1. Merge `b0-lean-bridges`, `b1-astra-abc`, `b2-astra-erh`, and `b3-astra-roth` onto `phase2-research` (updating `Audit/VerifyAxioms.lean` to verify `Research.Rung0AbcSkeleton` and `Research.StageBBridges`).
2. Run a **cross-lab referee pass**: have `b0-lean-bridges` (`Claude Opus 5.5 High`) audit Astra's 3 gate reports (`GATE_B1`, `GATE_B2`, `GATE_B3`), and run one final `codex exec` (`GPT-6.2 Astra`) audit over `StageBBridges.lean` and the synthesis!
3. Write `Research/STAGE_B_VERDICT.md` summarizing:
   - Exact empirical verdicts on Gates `G0`, `G1` (`K1a–K1c`, `K-SS`), `G2` (`K3a–K3b`), and `G3` (`K2a–K2b`);
   - What survived vs. what was falsified, and why;
   - All newly verified Lean theorems (`StageBBridges.lean`).
4. Run final checks (`shasum -a 256 -c SHA256SUMS.txt`, `lake build`, `python3 Research/falsify_harness.py`, `python3 Research/gate_b1_abc.py`, `python3 Research/gate_b2_s3_erh.py`, `python3 Research/gate_b3_roth.py`), commit everything cleanly on `phase2-research`, and **STOP**.
