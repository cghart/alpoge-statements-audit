# Stage B Gate G1 · Genus-zero abc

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


An independent nonmarked test at m=4 uses P(z)=z−3/8 in the fixed chart. The holomorphic fourth root of the section in the upper half-plane has constant argument on each real boundary interval. Integrating its length on those intervals and using the signed polygon area gives the full-plane integral 27.5007432721 before evaluation normalization. Order 60 agrees within 3×10⁻⁷ relative error. The same check covers a tiny λ because only the normalization at z=λ changes.

The largest absolute log-mass discrepancy between the order-30 marked integral and its gamma evaluation was 7.46e-10. The largest order-18 to order-30 change over the shortlisted witnesses was 5.21e-05. Across 504 rows the continuous search resolved improvements on 0 rows. Maximum accepted δ reductions were 0 (continuous) and 0 (integer). Equality of the reported witnesses does not certify global optimality for d>0.

### Bounds for the true optimum and collision asymptotics

Reflect the marks if necessary and put ρ=min(λ,1−λ), L=log(1/ρ). Write M* for the infimum. Circular Jensen gives angular mean log|Q|≥d log r since Q is monic. The means for the three denominator factors are log r, log max(r,ρ), log max(r,1). Arithmetic mean dominates geometric mean. Radial integration over (0,ρ), (ρ,1), (1,∞) therefore gives the **explicit lower bound**

`M* ≥ π [m/(m−2) exp(2L/m) + m expm1(2L/m) + 1].`

It holds even for complex coefficients. For a matching upper bound choose mt₃=max(1,⌊m/[2(1+L)]⌋) and split m−mt₃ as evenly as possible between mt₁ and mt₂. Then t₁,t₂ stay away from 0 and 1; the gamma ratio for t₃ is O(1/t₃). Substitution in the exact marked formula gives, with absolute implied constants,

`M* ≍ 1 + m expm1(2L/m).`

In particular at fixed m the **exact collision exponent is 2/m**. One can also write M* ∼ Cₘρ⁻²⁄ᵐ. Here Cₘ is the minimum of the fixed-chart integral with P(0)=1. The transformed integral defines a continuous positive homogeneous functional on the finite-dimensional polynomial space. Its unit ball is compact, so the maximum of |P(ρ)| there converges to the maximum at 0. This identifies the leading constant variationally for the continuous problem. The star–triangle formula gives individual marked constants in closed form.

For L≥m, δ = L/m + ½ log m + O(1); for L≤m, δ = ½ log(1+L) + O(1). At fixed λ, liminf M*≥2π(1+L). The limit exists: for admissible monic Qₘ and Qₙ, the product w(w−λ)(w−1)QₘQₙ has degree m+n−3 and its new mass density is the weighted geometric mean of the old densities. Hölder yields subadditivity of m log M*; the subadditivity lemma gives a limit for log M*. Bounded marked witnesses give finiteness. Thus the positive fixed-triple plateau is rigorous. In particular along a=1, c=2ᵐ, δ grows as ½ log m+O(1) while log c/m is constant.

**What the gate can exclude.** The literal δ/log c=O(1/m) test fails. For an abc formulation that permits an additive constant depending on m, one still has δ≤(log c)/m + ½ log(32πm). Indeed take mt₃=1 and split m−1 evenly: t₁,t₂∈[1/4,1/2], Γ(t)/Γ(1−t)≤1/t, and ρ≥1/c. A fitted plateau alone cannot exclude this weaker estimate or decide abc.

### Exponent fits

Each listed harness row has equal weight, including both occurrences of (1,8,9). Top ten by descending log c / log rad(abc) are Reyssat (1987) (1.62991), De Weger (1987) (1.62599), Nitaj (1993a) (1.62349), Nitaj (1993b) (1.58076), Oesterle / Lehmer (1.56789), Browkin-Brzezinski / Nitaj (1.52700), Classic 1+2400=2401 (1.45567), Classic 3+125=128 (1.42657), Classic 1+512=513 (1.31757), 1+(3^(2^2)-1)=3^(2^2) (1.29203). Both fits minimize squared residuals on the original δ/log c scale over all listed triples and m=3,…,20. Equal counts at each m make fitting the group means equivalent for the coefficients. The offset fit uses αm⁻ᵞ+β. The constrained fit uses Am⁻ᵞ⁰. The additional log-log column fits the pure power on the log scale. Its last column bounds the true exponent by assigning the lower or upper analytic bound to each observation according to the sign of its regression weight, using 35-decimal directed interval arithmetic and rounding the endpoints outward.

| Sample | α | γ | β | A | γ₀ | log-log γ₀ | certified log-log γ₀ interval |
|---|---:|---:|---:|---:|---:|---:|---:|
| Top ten | 1.07584 | 1.59619 | 0.25652 | 0.53121 | 0.25488 | 0.26989 | [0.2263, 0.3618] |
| All 28 | 1.19179 | 1.57919 | 0.33917 | 0.64044 | 0.22210 | 0.29533 | [0.2500, 0.3867] |

Both shifted fits give γ>1 and β>0. Their exponents describe approach to a nonzero offset, so neither shifted fit gives inverse-linear decay of the total deficit. The pure-power exponent is the direct test against 0.5 (failure below) and 1 (inverse-linear decay). The Jensen floor and the top-ten slope interval decide K1a independently of the nonconvex search.

### Complete mass results

Each table reports the optimal marked pole tuple (r₁,r₂,r₃), the rigorous Jensen lower bound for δ*, and the best measured δ and δ/log c for each search. The marked value is an analytic upper bound for δ*. At m=3 it equals δ* exactly. To recover sup LHS/m from either bound, subtract δ from log c. For the continuous and integer columns, the scope of optimality is the search described above.

#### 1. Reyssat (1987)

a=2, b=6436341, c=6436343, log c=15.6774711.

| m | r₁,r₂,r₃ | δ lower | δ marked | δ cont. | δ lattice | marked/log c | cont./log c | lattice/log c |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2,2,2 | 6.463012 | 6.590545 | 6.590545 | 6.590545 | 0.420383 | 0.420383 | 0.420383 |
| 4 | 3,2,3 | 5.214186 | 5.403188 | 5.403188 | 5.403188 | 0.344647 | 0.344647 | 0.344647 |
| 5 | 3,3,4 | 4.517041 | 4.653676 | 4.653676 | 4.653676 | 0.296838 | 0.296838 | 0.296838 |
| 6 | 4,3,5 | 4.074941 | 4.208682 | 4.208682 | 4.208682 | 0.268454 | 0.268454 | 0.268454 |
| 7 | 4,4,6 | 3.772136 | 3.884868 | 3.884868 | 3.884868 | 0.247799 | 0.247799 | 0.247799 |
| 8 | 5,4,7 | 3.553268 | 3.663308 | 3.663308 | 3.663308 | 0.233667 | 0.233667 | 0.233667 |
| 9 | 5,5,8 | 3.388549 | 3.490351 | 3.490351 | 3.490351 | 0.222635 | 0.222635 | 0.222635 |
| 10 | 6,5,9 | 3.260594 | 3.363188 | 3.363188 | 3.363188 | 0.214524 | 0.214524 | 0.214524 |
| 11 | 6,6,10 | 3.158628 | 3.259778 | 3.259778 | 3.259778 | 0.207928 | 0.207928 | 0.207928 |
| 12 | 7,6,11 | 3.075643 | 3.180453 | 3.180453 | 3.180453 | 0.202868 | 0.202868 | 0.202868 |
| 13 | 7,7,12 | 3.006905 | 3.114255 | 3.114255 | 3.114255 | 0.198645 | 0.198645 | 0.198645 |
| 14 | 8,7,13 | 2.949107 | 3.062111 | 3.062111 | 3.062111 | 0.195319 | 0.195319 | 0.195319 |
| 15 | 8,8,14 | 2.899880 | 3.017854 | 3.017854 | 3.017854 | 0.192496 | 0.192496 | 0.192496 |
| 16 | 9,8,15 | 2.857482 | 2.982416 | 2.982416 | 2.982416 | 0.190236 | 0.190236 | 0.190236 |
| 17 | 9,9,16 | 2.820605 | 2.952011 | 2.952011 | 2.952011 | 0.188296 | 0.188296 | 0.188296 |
| 18 | 10,9,17 | 2.788255 | 2.927445 | 2.927445 | 2.927445 | 0.186729 | 0.186729 | 0.186729 |
| 19 | 10,10,18 | 2.759656 | 2.906240 | 2.906240 | 2.906240 | 0.185377 | 0.185377 | 0.185377 |
| 20 | 11,10,19 | 2.734201 | 2.889065 | 2.889065 | 2.889065 | 0.184281 | 0.184281 | 0.184281 |

#### 2. De Weger (1987)

a=121, b=48234375, c=48234496, log c=17.6915850.

| m | r₁,r₂,r₃ | δ lower | δ marked | δ cont. | δ lattice | marked/log c | cont./log c | lattice/log c |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2,2,2 | 5.766812 | 5.894369 | 5.894369 | 5.894369 | 0.333174 | 0.333174 | 0.333174 |
| 4 | 3,2,3 | 4.691797 | 4.881056 | 4.881056 | 4.881056 | 0.275897 | 0.275897 | 0.275897 |
| 5 | 3,3,4 | 4.098355 | 4.235971 | 4.235971 | 4.235971 | 0.239434 | 0.239434 | 0.239434 |
| 6 | 4,3,5 | 3.724566 | 3.860595 | 3.860595 | 3.860595 | 0.218216 | 0.218216 | 0.218216 |
| 7 | 4,4,6 | 3.469688 | 3.586507 | 3.586507 | 3.586507 | 0.202724 | 0.202724 | 0.202724 |
| 8 | 5,4,7 | 3.285984 | 3.402242 | 3.402242 | 3.402242 | 0.192309 | 0.192309 | 0.192309 |
| 9 | 5,5,8 | 3.147960 | 3.258293 | 3.258293 | 3.258293 | 0.184172 | 0.184172 | 0.184172 |
| 10 | 6,5,9 | 3.040834 | 3.154336 | 3.154336 | 3.154336 | 0.178296 | 0.178296 | 0.178296 |
| 11 | 6,6,10 | 2.955492 | 3.069912 | 3.069912 | 3.069912 | 0.173524 | 0.173524 | 0.173524 |
| 12 | 7,6,11 | 2.886030 | 3.006410 | 3.006410 | 3.006410 | 0.169934 | 0.169934 | 0.169934 |
| 13 | 7,7,12 | 2.828474 | 2.953600 | 2.953600 | 2.953600 | 0.166949 | 0.166949 | 0.166949 |
| 14 | 8,7,13 | 2.780055 | 2.912932 | 2.912932 | 2.912932 | 0.164651 | 0.164651 | 0.164651 |
| 15 | 8,8,14 | 2.738790 | 2.878620 | 2.878620 | 2.878620 | 0.162711 | 0.162711 | 0.162711 |
| 16 | 9,8,15 | 2.703226 | 2.851884 | 2.851884 | 2.851884 | 0.161200 | 0.161200 | 0.161200 |
| 17 | 9,9,16 | 2.672272 | 2.829157 | 2.829157 | 2.829157 | 0.159915 | 0.159915 | 0.159915 |
| 18 | 10,9,17 | 2.645098 | 2.811417 | 2.811417 | 2.811417 | 0.158913 | 0.158913 | 0.158913 |
| 19 | 10,10,18 | 2.621058 | 2.796318 | 2.796318 | 2.796318 | 0.158059 | 0.158059 | 0.158059 |
| 20 | 11,10,19 | 2.599646 | 2.784639 | 2.784639 | 2.784639 | 0.157399 | 0.157399 | 0.157399 |

#### 3. Browkin-Brzezinski / Nitaj

a=611596453, b=5368709120, c=5980305573, log c=22.5117375.

| m | r₁,r₂,r₃ | δ lower | δ marked | δ cont. | δ lattice | marked/log c | cont./log c | lattice/log c |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2,2,2 | 2.190451 | 2.391783 | 2.391783 | 2.391783 | 0.106246 | 0.106246 | 0.106246 |
| 4 | 3,2,3 | 1.951168 | 2.254116 | 2.254116 | 2.254116 | 0.100131 | 0.100131 | 0.100131 |
| 5 | 3,3,4 | 1.839068 | 2.155995 | 2.155995 | 2.155995 | 0.095772 | 0.095772 | 0.095772 |
| 6 | 4,3,5 | 1.773032 | 2.127282 | 2.127282 | 2.127282 | 0.094497 | 0.094497 | 0.094497 |
| 7 | 4,4,6 | 1.729338 | 2.116222 | 2.116222 | 2.116222 | 0.094005 | 0.094005 | 0.094005 |
| 8 | 5,4,7 | 1.698246 | 2.115743 | 2.115743 | 2.115743 | 0.093984 | 0.093984 | 0.093984 |
| 9 | 5,5,8 | 1.674978 | 2.126724 | 2.126724 | 2.126724 | 0.094472 | 0.094472 | 0.094472 |
| 10 | 6,5,9 | 1.656905 | 2.135924 | 2.135924 | 2.135924 | 0.094880 | 0.094880 | 0.094880 |
| 11 | 7,6,9 | 1.642462 | 2.135843 | 2.135843 | 2.135843 | 0.094877 | 0.094877 | 0.094877 |
| 12 | 7,7,10 | 1.630652 | 2.125688 | 2.125688 | 2.125688 | 0.094426 | 0.094426 | 0.094426 |
| 13 | 8,7,11 | 1.620817 | 2.116957 | 2.116957 | 2.116957 | 0.094038 | 0.094038 | 0.094038 |
| 14 | 9,7,12 | 1.612498 | 2.115031 | 2.115031 | 2.115031 | 0.093952 | 0.093952 | 0.093952 |
| 15 | 9,8,13 | 1.605369 | 2.113846 | 2.113846 | 2.113846 | 0.093900 | 0.093900 | 0.093900 |
| 16 | 10,8,14 | 1.599193 | 2.115743 | 2.115743 | 2.115743 | 0.093984 | 0.093984 | 0.093984 |
| 17 | 10,9,15 | 1.593791 | 2.119544 | 2.119544 | 2.119544 | 0.094153 | 0.094153 | 0.094153 |
| 18 | 11,9,16 | 1.589025 | 2.123723 | 2.123723 | 2.123723 | 0.094338 | 0.094338 | 0.094338 |
| 19 | 12,10,16 | 1.584789 | 2.119047 | 2.119047 | 2.119047 | 0.094131 | 0.094131 | 0.094131 |
| 20 | 12,11,17 | 1.580999 | 2.115901 | 2.115901 | 2.115901 | 0.093991 | 0.093991 | 0.093991 |

#### 4. Nitaj (1993a)

a=24833, b=5020969537415167, c=5020969537440000, log c=36.1523994.

| m | r₁,r₂,r₃ | δ lower | δ marked | δ cont. | δ lattice | marked/log c | cont./log c | lattice/log c |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2,2,2 | 10.145735 | 10.273261 | 10.273261 | 10.273261 | 0.284165 | 0.284165 | 0.284165 |
| 4 | 3,2,3 | 7.976362 | 8.165224 | 8.165224 | 8.165224 | 0.225856 | 0.225856 | 0.225856 |
| 5 | 3,3,4 | 6.727410 | 6.863305 | 6.863305 | 6.863305 | 0.189844 | 0.189844 | 0.189844 |
| 6 | 4,3,5 | 5.918505 | 6.050040 | 6.050040 | 6.050040 | 0.167348 | 0.167348 | 0.167348 |
| 7 | 4,4,6 | 5.355195 | 5.463174 | 5.463174 | 5.463174 | 0.151115 | 0.151115 | 0.151115 |
| 8 | 5,4,7 | 4.942660 | 5.044326 | 5.044326 | 5.044326 | 0.139529 | 0.139529 | 0.139529 |
| 9 | 5,5,8 | 4.629043 | 4.717922 | 4.717922 | 4.717922 | 0.130501 | 0.130501 | 0.130501 |
| 10 | 6,5,9 | 4.383599 | 4.468002 | 4.468002 | 4.468002 | 0.123588 | 0.123588 | 0.123588 |
| 11 | 6,6,10 | 4.186969 | 4.264155 | 4.264155 | 4.264155 | 0.117949 | 0.117949 | 0.117949 |
| 12 | 7,6,11 | 4.026377 | 4.101132 | 4.101132 | 4.101132 | 0.113440 | 0.113440 | 0.113440 |
| 13 | 7,7,12 | 3.893073 | 3.964113 | 3.964113 | 3.964113 | 0.109650 | 0.109650 | 0.109650 |
| 14 | 8,7,13 | 3.780870 | 3.851265 | 3.851265 | 3.851265 | 0.106529 | 0.106529 | 0.106529 |
| 15 | 8,8,14 | 3.685287 | 3.754397 | 3.754397 | 3.754397 | 0.103849 | 0.103849 | 0.103849 |
| 16 | 9,8,15 | 3.602998 | 3.672925 | 3.672925 | 3.672925 | 0.101596 | 0.101596 | 0.101596 |
| 17 | 9,9,16 | 3.531494 | 3.601901 | 3.601901 | 3.601901 | 0.099631 | 0.099631 | 0.099631 |
| 18 | 10,9,17 | 3.468845 | 3.541231 | 3.541231 | 3.541231 | 0.097953 | 0.097953 | 0.097953 |
| 19 | 10,10,18 | 3.413547 | 3.487721 | 3.487721 | 3.487721 | 0.096473 | 0.096473 | 0.096473 |
| 20 | 11,10,19 | 3.364412 | 3.441472 | 3.441472 | 3.441472 | 0.095193 | 0.095193 | 0.095193 |

#### 5. Nitaj (1993b)

a=283, b=8251953125, c=8251953408, log c=22.8337158.

| m | r₁,r₂,r₃ | δ lower | δ marked | δ cont. | δ lattice | marked/log c | cont./log c | lattice/log c |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2,2,2 | 7.197666 | 7.325193 | 7.325193 | 7.325193 | 0.320806 | 0.320806 | 0.320806 |
| 4 | 3,2,3 | 5.765266 | 5.954174 | 5.954174 | 5.954174 | 0.260762 | 0.260762 | 0.260762 |
| 5 | 3,3,4 | 4.958269 | 5.094465 | 5.094465 | 5.094465 | 0.223112 | 0.223112 | 0.223112 |
| 6 | 4,3,5 | 4.443444 | 4.576007 | 4.576007 | 4.576007 | 0.200406 | 0.200406 | 0.200406 |
| 7 | 4,4,6 | 4.089310 | 4.199717 | 4.199717 | 4.199717 | 0.183926 | 0.183926 | 0.183926 |
| 8 | 5,4,7 | 3.832565 | 3.938801 | 3.938801 | 3.938801 | 0.172499 | 0.172499 | 0.172499 |
| 9 | 5,5,8 | 3.638946 | 3.735233 | 3.735233 | 3.735233 | 0.163584 | 0.163584 | 0.163584 |
| 10 | 6,5,9 | 3.488352 | 3.583582 | 3.583582 | 3.583582 | 0.156943 | 0.156943 | 0.156943 |
| 11 | 6,6,10 | 3.368260 | 3.460136 | 3.460136 | 3.460136 | 0.151536 | 0.151536 | 0.151536 |
| 12 | 7,6,11 | 3.270497 | 3.364115 | 3.364115 | 3.364115 | 0.147331 | 0.147331 | 0.147331 |
| 13 | 7,7,12 | 3.189518 | 3.283790 | 3.283790 | 3.283790 | 0.143813 | 0.143813 | 0.143813 |
| 14 | 8,7,13 | 3.121444 | 3.219536 | 3.219536 | 3.219536 | 0.140999 | 0.140999 | 0.140999 |
| 15 | 8,8,14 | 3.063485 | 3.164784 | 3.164784 | 3.164784 | 0.138601 | 0.138601 | 0.138601 |
| 16 | 9,8,15 | 3.013589 | 3.120162 | 3.120162 | 3.120162 | 0.136647 | 0.136647 | 0.136647 |
| 17 | 9,9,16 | 2.970215 | 3.081654 | 3.081654 | 3.081654 | 0.134961 | 0.134961 | 0.134961 |
| 18 | 10,9,17 | 2.932185 | 3.049887 | 3.049887 | 3.049887 | 0.133569 | 0.133569 | 0.133569 |
| 19 | 10,10,18 | 2.898586 | 3.022237 | 3.022237 | 3.022237 | 0.132359 | 0.132359 | 0.132359 |
| 20 | 11,10,19 | 2.868698 | 2.999262 | 2.999262 | 2.999262 | 0.131352 | 0.131352 | 0.131352 |

#### 6. Oesterle / Lehmer

a=1, b=4374, c=4375, log c=8.3836618.

| m | r₁,r₂,r₃ | δ lower | δ marked | δ cont. | δ lattice | marked/log c | cont./log c | lattice/log c |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2,2,2 | 4.262175 | 4.390401 | 4.390401 | 4.390401 | 0.523685 | 0.523685 | 0.523685 |
| 4 | 3,2,3 | 3.560366 | 3.753079 | 3.753079 | 3.753079 | 0.447666 | 0.447666 | 0.447666 |
| 5 | 3,3,4 | 3.187057 | 3.333635 | 3.333635 | 3.333635 | 0.397635 | 0.397635 | 0.397635 |
| 6 | 4,3,5 | 2.956286 | 3.108648 | 3.108648 | 3.108648 | 0.370798 | 0.370798 | 0.370798 |
| 7 | 4,4,6 | 2.800488 | 2.942014 | 2.942014 | 2.942014 | 0.350922 | 0.350922 | 0.350922 |
| 8 | 5,4,7 | 2.688743 | 2.838310 | 2.838310 | 2.838310 | 0.338553 | 0.338553 | 0.338553 |
| 9 | 5,5,8 | 2.604940 | 2.757045 | 2.757045 | 2.757045 | 0.328859 | 0.328859 | 0.328859 |
| 10 | 6,5,9 | 2.539898 | 2.703213 | 2.703213 | 2.703213 | 0.322438 | 0.322438 | 0.322438 |
| 11 | 6,6,10 | 2.488028 | 2.659821 | 2.659821 | 2.659821 | 0.317262 | 0.317262 | 0.317262 |
| 12 | 7,6,11 | 2.445740 | 2.630493 | 2.630493 | 2.630493 | 0.313764 | 0.313764 | 0.313764 |
| 13 | 7,7,12 | 2.410628 | 2.606618 | 2.606618 | 2.606618 | 0.310916 | 0.310916 | 0.310916 |
| 14 | 8,7,13 | 2.381026 | 2.590733 | 2.590733 | 2.590733 | 0.309022 | 0.309022 | 0.309022 |
| 15 | 8,8,14 | 2.355741 | 2.577916 | 2.577916 | 2.577916 | 0.307493 | 0.307493 | 0.307493 |
| 16 | 9,8,15 | 2.333901 | 2.569975 | 2.569975 | 2.569975 | 0.306546 | 0.306546 | 0.306546 |
| 17 | 9,9,16 | 2.314850 | 2.563844 | 2.563844 | 2.563844 | 0.305814 | 0.305814 | 0.305814 |
| 18 | 10,9,17 | 2.298090 | 2.560843 | 2.560843 | 2.560843 | 0.305456 | 0.305456 | 0.305456 |
| 19 | 10,10,18 | 2.283234 | 2.558945 | 2.558945 | 2.558945 | 0.305230 | 0.305230 | 0.305230 |
| 20 | 11,10,19 | 2.269976 | 2.559134 | 2.559134 | 2.559134 | 0.305253 | 0.305253 | 0.305253 |

#### 7. Classic 1+2400=2401

a=1, b=2400, c=2401, log c=7.7836406.

| m | r₁,r₂,r₃ | δ lower | δ marked | δ cont. | δ lattice | marked/log c | cont./log c | lattice/log c |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2,2,2 | 4.061861 | 4.190456 | 4.190456 | 4.190456 | 0.538367 | 0.538367 | 0.538367 |
| 4 | 3,2,3 | 3.409027 | 3.603121 | 3.603121 | 3.603121 | 0.462909 | 0.462909 | 0.462909 |
| 5 | 3,3,4 | 3.064138 | 3.213706 | 3.213706 | 3.213706 | 0.412880 | 0.412880 | 0.412880 |
| 6 | 4,3,5 | 2.851556 | 3.008707 | 3.008707 | 3.008707 | 0.386542 | 0.386542 | 0.386542 |
| 7 | 4,4,6 | 2.708217 | 2.856377 | 2.856377 | 2.856377 | 0.366972 | 0.366972 | 0.366972 |
| 8 | 5,4,7 | 2.605452 | 2.763378 | 2.763378 | 2.763378 | 0.355024 | 0.355024 | 0.355024 |
| 9 | 5,5,8 | 2.528383 | 2.690460 | 2.690460 | 2.690460 | 0.345656 | 0.345656 | 0.345656 |
| 10 | 6,5,9 | 2.468555 | 2.643286 | 2.643286 | 2.643286 | 0.339595 | 0.339595 | 0.339595 |
| 11 | 6,6,10 | 2.420827 | 2.605359 | 2.605359 | 2.605359 | 0.334722 | 0.334722 | 0.334722 |
| 12 | 7,6,11 | 2.381900 | 2.580570 | 2.580570 | 2.580570 | 0.331538 | 0.331538 | 0.331538 |
| 13 | 7,7,12 | 2.349566 | 2.560549 | 2.560549 | 2.560549 | 0.328965 | 0.328965 | 0.328965 |
| 14 | 8,7,13 | 2.322296 | 2.547955 | 2.547955 | 2.547955 | 0.327348 | 0.327348 | 0.327348 |
| 15 | 8,8,14 | 2.298993 | 2.538003 | 2.538003 | 2.538003 | 0.326069 | 0.326069 | 0.326069 |
| 16 | 9,8,15 | 2.278858 | 2.532555 | 2.532555 | 2.532555 | 0.325369 | 0.325369 | 0.325369 |
| 17 | 9,9,16 | 2.261288 | 2.528637 | 2.528637 | 2.528637 | 0.324866 | 0.324866 | 0.324866 |
| 18 | 10,9,17 | 2.245826 | 2.527592 | 2.527592 | 2.527592 | 0.324731 | 0.324731 | 0.324731 |
| 19 | 10,10,18 | 2.232115 | 2.527454 | 2.527454 | 2.527454 | 0.324714 | 0.324714 | 0.324714 |
| 20 | 11,10,19 | 2.219876 | 2.529218 | 2.529218 | 2.529218 | 0.324940 | 0.324940 | 0.324940 |

#### 8. Classic 3+125=128

a=3, b=125, c=128, log c=4.8520303.

| m | r₁,r₂,r₃ | δ lower | δ marked | δ cont. | δ lattice | marked/log c | cont./log c | lattice/log c |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2,2,2 | 2.705545 | 2.854815 | 2.854815 | 2.854815 | 0.588375 | 0.588375 | 0.588375 |
| 4 | 3,2,3 | 2.366782 | 2.601390 | 2.601390 | 2.601390 | 0.536145 | 0.536145 | 0.536145 |
| 5 | 3,3,4 | 2.199849 | 2.416981 | 2.416981 | 2.416981 | 0.498138 | 0.498138 | 0.498138 |
| 6 | 4,3,5 | 2.099540 | 2.344770 | 2.344770 | 2.344770 | 0.483255 | 0.483255 | 0.483255 |
| 7 | 4,4,6 | 2.032550 | 2.290617 | 2.290617 | 2.290617 | 0.472094 | 0.472094 | 0.472094 |
| 8 | 5,4,7 | 1.984655 | 2.268338 | 2.268338 | 2.268338 | 0.467503 | 0.467503 | 0.467503 |
| 9 | 5,5,8 | 1.948723 | 2.253013 | 2.253013 | 2.253013 | 0.464344 | 0.464344 | 0.464344 |
| 10 | 6,5,9 | 1.920777 | 2.249584 | 2.249584 | 2.249584 | 0.463638 | 0.463638 | 0.463638 |
| 11 | 6,6,10 | 1.898426 | 2.249566 | 2.249566 | 2.249566 | 0.463634 | 0.463634 | 0.463634 |
| 12 | 7,6,11 | 1.880146 | 2.254426 | 2.254426 | 2.254426 | 0.464636 | 0.464636 | 0.464636 |
| 13 | 7,7,12 | 1.864920 | 2.261286 | 2.261286 | 2.261286 | 0.466049 | 0.466049 | 0.466049 |
| 14 | 8,7,13 | 1.852042 | 2.270068 | 2.270068 | 2.270068 | 0.467859 | 0.467859 | 0.467859 |
| 15 | 9,8,13 | 1.841009 | 2.276615 | 2.276615 | 2.276615 | 0.469209 | 0.469209 | 0.469209 |
| 16 | 9,9,14 | 1.831452 | 2.265519 | 2.265519 | 2.265519 | 0.466922 | 0.466922 | 0.466922 |
| 17 | 10,9,15 | 1.823093 | 2.258212 | 2.258212 | 2.258212 | 0.465416 | 0.465416 | 0.465416 |
| 18 | 10,10,16 | 1.815720 | 2.253013 | 2.253013 | 2.253013 | 0.464344 | 0.464344 | 0.464344 |
| 19 | 11,10,17 | 1.809170 | 2.250000 | 2.250000 | 2.250000 | 0.463723 | 0.463723 | 0.463723 |
| 20 | 11,11,18 | 1.803311 | 2.248604 | 2.248604 | 2.248604 | 0.463436 | 0.463436 | 0.463436 |

#### 9. Classic 1+512=513

a=1, b=512, c=513, log c=6.2402758.

| m | r₁,r₂,r₃ | δ lower | δ marked | δ cont. | δ lattice | marked/log c | cont./log c | lattice/log c |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2,2,2 | 3.545729 | 3.676513 | 3.676513 | 3.676513 | 0.589159 | 0.589159 | 0.589159 |
| 4 | 3,2,3 | 3.017152 | 3.217663 | 3.217663 | 3.217663 | 0.515628 | 0.515628 | 0.515628 |
| 5 | 3,3,4 | 2.743627 | 2.905647 | 2.905647 | 2.905647 | 0.465628 | 0.465628 | 0.465628 |
| 6 | 4,3,5 | 2.576386 | 2.751991 | 2.751991 | 2.751991 | 0.441005 | 0.441005 | 0.441005 |
| 7 | 4,4,6 | 2.463974 | 2.636554 | 2.636554 | 2.636554 | 0.422506 | 0.422506 | 0.422506 |
| 8 | 5,4,7 | 2.383451 | 2.571033 | 2.571033 | 2.571033 | 0.412006 | 0.412006 | 0.412006 |
| 9 | 5,5,8 | 2.323048 | 2.519657 | 2.519657 | 2.519657 | 0.403773 | 0.403773 | 0.403773 |
| 10 | 6,5,9 | 2.276121 | 2.489563 | 2.489563 | 2.489563 | 0.398951 | 0.398951 | 0.398951 |
| 11 | 6,6,10 | 2.238647 | 2.465751 | 2.465751 | 2.465751 | 0.395135 | 0.395135 | 0.395135 |
| 12 | 7,6,11 | 2.208049 | 2.452596 | 2.452596 | 2.452596 | 0.393027 | 0.393027 | 0.393027 |
| 13 | 7,7,12 | 2.182606 | 2.442537 | 2.442537 | 2.442537 | 0.391415 | 0.391415 | 0.391415 |
| 14 | 8,7,13 | 2.161122 | 2.438373 | 2.438373 | 2.438373 | 0.390748 | 0.390748 | 0.390748 |
| 15 | 8,8,14 | 2.142745 | 2.435828 | 2.435828 | 2.435828 | 0.390340 | 0.390340 | 0.390340 |
| 16 | 9,8,15 | 2.126850 | 2.436767 | 2.436767 | 2.436767 | 0.390490 | 0.390490 | 0.390490 |
| 17 | 9,9,16 | 2.112967 | 2.438573 | 2.438573 | 2.438573 | 0.390780 | 0.390780 | 0.390780 |
| 18 | 10,9,17 | 2.100738 | 2.442532 | 2.442532 | 2.442532 | 0.391414 | 0.391414 | 0.391414 |
| 19 | 10,10,18 | 2.089886 | 2.446951 | 2.446951 | 2.446951 | 0.392122 | 0.392122 | 0.392122 |
| 20 | 11,10,19 | 2.080192 | 2.452740 | 2.452740 | 2.452740 | 0.393050 | 0.393050 | 0.393050 |

#### 10. Classic 1+8=9

a=1, b=8, c=9, log c=2.1972246.

| m | r₁,r₂,r₃ | δ lower | δ marked | δ cont. | δ lattice | marked/log c | cont./log c | lattice/log c |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2,2,2 | 2.160568 | 2.367440 | 2.367440 | 2.367440 | 1.077468 | 1.077468 | 1.077468 |
| 4 | 3,2,3 | 1.926390 | 2.235858 | 2.235858 | 2.235858 | 1.017583 | 1.017583 | 1.017583 |
| 5 | 3,3,4 | 1.817098 | 2.143369 | 2.143369 | 2.143369 | 0.975489 | 0.975489 | 0.975489 |
| 6 | 4,3,5 | 1.752822 | 2.116760 | 2.116760 | 2.116760 | 0.963379 | 0.963379 | 0.963379 |
| 7 | 4,4,6 | 1.710328 | 2.108618 | 2.108618 | 2.108618 | 0.959673 | 0.959673 | 0.959673 |
| 8 | 5,4,7 | 1.680105 | 2.109089 | 2.109089 | 2.109089 | 0.959888 | 0.959888 | 0.959888 |
| 9 | 6,4,8 | 1.657494 | 2.121253 | 2.121253 | 2.121253 | 0.965424 | 0.965424 | 0.965424 |
| 10 | 6,5,9 | 1.639937 | 2.131591 | 2.131591 | 2.131591 | 0.970129 | 0.970129 | 0.970129 |
| 11 | 7,6,9 | 1.625906 | 2.124364 | 2.124364 | 2.124364 | 0.966840 | 0.966840 | 0.966840 |
| 12 | 7,7,10 | 1.614436 | 2.115991 | 2.115991 | 2.115991 | 0.963029 | 0.963029 | 0.963029 |
| 13 | 8,7,11 | 1.604883 | 2.108006 | 2.108006 | 2.108006 | 0.959395 | 0.959395 | 0.959395 |
| 14 | 9,7,12 | 1.596804 | 2.106719 | 2.106719 | 2.106719 | 0.958809 | 0.958809 | 0.958809 |
| 15 | 9,8,13 | 1.589882 | 2.106749 | 2.106749 | 2.106749 | 0.958823 | 0.958823 | 0.958823 |
| 16 | 10,8,14 | 1.583884 | 2.109089 | 2.109089 | 2.109089 | 0.959888 | 0.959888 | 0.959888 |
| 17 | 10,9,15 | 1.578638 | 2.113864 | 2.113864 | 2.113864 | 0.962061 | 0.962061 | 0.962061 |
| 18 | 11,10,15 | 1.574010 | 2.113865 | 2.113865 | 2.113865 | 0.962061 | 0.962061 | 0.962061 |
| 19 | 12,10,16 | 1.569897 | 2.109600 | 2.109600 | 2.109600 | 0.960120 | 0.960120 | 0.960120 |
| 20 | 12,11,17 | 1.566217 | 2.107421 | 2.107421 | 2.107421 | 0.959129 | 0.959129 | 0.959129 |

#### 11. 1+(2^3-1)=2^3

a=1, b=7, c=8, log c=2.0794415.

| m | r₁,r₂,r₃ | δ lower | δ marked | δ cont. | δ lattice | marked/log c | cont./log c | lattice/log c |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2,2,2 | 2.117886 | 2.333428 | 2.333428 | 2.333428 | 1.122142 | 1.122142 | 1.122142 |
| 4 | 3,2,3 | 1.890841 | 2.210350 | 2.210350 | 2.210350 | 1.062954 | 1.062954 | 1.062954 |
| 5 | 3,3,4 | 1.785473 | 2.126112 | 2.126112 | 2.126112 | 1.022444 | 1.022444 | 1.022444 |
| 6 | 4,3,5 | 1.723657 | 2.102379 | 2.102379 | 2.102379 | 1.011031 | 1.011031 | 1.011031 |
| 7 | 4,4,6 | 1.682844 | 2.098541 | 2.098541 | 2.098541 | 1.009185 | 1.009185 | 1.009185 |
| 8 | 5,4,7 | 1.653839 | 2.100271 | 2.100271 | 2.100271 | 1.010017 | 1.010017 | 1.010017 |
| 9 | 6,4,8 | 1.632150 | 2.113415 | 2.113415 | 2.113415 | 1.016338 | 1.016338 | 1.016338 |
| 10 | 6,6,8 | 1.615313 | 2.126112 | 2.126112 | 2.126112 | 1.022444 | 1.022444 | 1.022444 |
| 11 | 7,6,9 | 1.601863 | 2.108676 | 2.108676 | 2.108676 | 1.014059 | 1.014059 | 1.014059 |
| 12 | 8,6,10 | 1.590868 | 2.102379 | 2.102379 | 2.102379 | 1.011031 | 1.011031 | 1.011031 |
| 13 | 8,7,11 | 1.581713 | 2.095943 | 2.095943 | 2.095943 | 1.007935 | 1.007935 | 1.007935 |
| 14 | 9,7,12 | 1.573970 | 2.095518 | 2.095518 | 2.095518 | 1.007731 | 1.007731 | 1.007731 |
| 15 | 9,8,13 | 1.567337 | 2.097344 | 2.097344 | 2.097344 | 1.008609 | 1.008609 | 1.008609 |
| 16 | 10,8,14 | 1.561591 | 2.100271 | 2.100271 | 2.100271 | 1.010017 | 1.010017 | 1.010017 |
| 17 | 11,9,14 | 1.556564 | 2.105619 | 2.105619 | 2.105619 | 1.012589 | 1.012589 | 1.012589 |
| 18 | 11,10,15 | 1.552130 | 2.100359 | 2.100359 | 2.100359 | 1.010059 | 1.010059 | 1.010059 |
| 19 | 12,10,16 | 1.548189 | 2.096805 | 2.096805 | 2.096805 | 1.008350 | 1.008350 | 1.008350 |
| 20 | 12,11,17 | 1.544664 | 2.096053 | 2.096053 | 2.096053 | 1.007989 | 1.007989 | 1.007989 |

#### 12. 1+(2^4-1)=2^4

a=1, b=15, c=16, log c=2.7725887.

| m | r₁,r₂,r₃ | δ lower | δ marked | δ cont. | δ lattice | marked/log c | cont./log c | lattice/log c |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2,2,2 | 2.365478 | 2.541480 | 2.541480 | 2.541480 | 0.916645 | 0.916645 | 0.916645 |
| 4 | 3,2,3 | 2.094626 | 2.366388 | 2.366388 | 2.366388 | 0.853494 | 0.853494 | 0.853494 |
| 5 | 3,3,4 | 1.965165 | 2.237144 | 2.237144 | 2.237144 | 0.806879 | 0.806879 | 0.806879 |
| 6 | 4,3,5 | 1.888267 | 2.194906 | 2.194906 | 2.194906 | 0.791645 | 0.791645 | 0.791645 |
| 7 | 4,4,6 | 1.837174 | 2.167993 | 2.167993 | 2.167993 | 0.781938 | 0.781938 | 0.781938 |
| 8 | 5,4,7 | 1.800733 | 2.161043 | 2.161043 | 2.161043 | 0.779431 | 0.779431 | 0.779431 |
| 9 | 5,5,8 | 1.773425 | 2.162175 | 2.162175 | 2.162175 | 0.779840 | 0.779840 | 0.779840 |
| 10 | 6,5,9 | 1.752197 | 2.167829 | 2.167829 | 2.167829 | 0.781879 | 0.781879 | 0.781879 |
| 11 | 6,6,10 | 1.735221 | 2.178956 | 2.178956 | 2.178956 | 0.785892 | 0.785892 | 0.785892 |
| 12 | 7,6,11 | 1.721337 | 2.189700 | 2.189700 | 2.189700 | 0.789767 | 0.789767 | 0.789767 |
| 13 | 8,7,11 | 1.709770 | 2.176045 | 2.176045 | 2.176045 | 0.784842 | 0.784842 | 0.784842 |
| 14 | 8,8,12 | 1.699985 | 2.167993 | 2.167993 | 2.167993 | 0.781938 | 0.781938 | 0.781938 |
| 15 | 9,8,13 | 1.691600 | 2.162166 | 2.162166 | 2.162166 | 0.779837 | 0.779837 | 0.779837 |
| 16 | 9,9,14 | 1.684334 | 2.160775 | 2.160775 | 2.160775 | 0.779335 | 0.779335 | 0.779335 |
| 17 | 10,9,15 | 1.677978 | 2.159629 | 2.159629 | 2.159629 | 0.778922 | 0.778922 | 0.778922 |
| 18 | 11,9,16 | 1.672370 | 2.161581 | 2.161581 | 2.161581 | 0.779625 | 0.779625 | 0.779625 |
| 19 | 11,10,17 | 1.667387 | 2.163943 | 2.163943 | 2.163943 | 0.780478 | 0.780478 | 0.780478 |
| 20 | 12,10,18 | 1.662928 | 2.167829 | 2.167829 | 2.167829 | 0.781879 | 0.781879 | 0.781879 |

#### 13. 1+(2^6-1)=2^6

a=1, b=63, c=64, log c=4.1588831.

| m | r₁,r₂,r₃ | δ lower | δ marked | δ cont. | δ lattice | marked/log c | cont./log c | lattice/log c |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2,2,2 | 2.844012 | 2.987314 | 2.987314 | 2.987314 | 0.718297 | 0.718297 | 0.718297 |
| 4 | 3,2,3 | 2.475696 | 2.700764 | 2.700764 | 2.700764 | 0.649397 | 0.649397 | 0.649397 |
| 5 | 3,3,4 | 2.292364 | 2.494887 | 2.494887 | 2.494887 | 0.599894 | 0.599894 | 0.599894 |
| 6 | 4,3,5 | 2.181803 | 2.409692 | 2.409692 | 2.409692 | 0.579408 | 0.579408 | 0.579408 |
| 7 | 4,4,6 | 2.107861 | 2.345125 | 2.345125 | 2.345125 | 0.563883 | 0.563883 | 0.563883 |
| 8 | 5,4,7 | 2.054967 | 2.316033 | 2.316033 | 2.316033 | 0.556888 | 0.556888 | 0.556888 |
| 9 | 5,5,8 | 2.015278 | 2.294523 | 2.294523 | 2.294523 | 0.551716 | 0.551716 | 0.551716 |
| 10 | 6,5,9 | 1.984413 | 2.286943 | 2.286943 | 2.286943 | 0.549894 | 0.549894 | 0.549894 |
| 11 | 6,6,10 | 1.959731 | 2.282805 | 2.282805 | 2.282805 | 0.548899 | 0.548899 | 0.548899 |
| 12 | 7,6,11 | 1.939549 | 2.284895 | 2.284895 | 2.284895 | 0.549401 | 0.549401 | 0.549401 |
| 13 | 7,7,12 | 1.922741 | 2.288798 | 2.288798 | 2.288798 | 0.550339 | 0.550339 | 0.550339 |
| 14 | 8,7,13 | 1.908529 | 2.295615 | 2.295615 | 2.295615 | 0.551979 | 0.551979 | 0.551979 |
| 15 | 8,8,14 | 1.896355 | 2.303507 | 2.303507 | 2.303507 | 0.553876 | 0.553876 | 0.553876 |
| 16 | 9,9,14 | 1.885812 | 2.312716 | 2.312716 | 2.312716 | 0.556091 | 0.556091 | 0.556091 |
| 17 | 10,9,15 | 1.876592 | 2.302633 | 2.302633 | 2.302633 | 0.553666 | 0.553666 | 0.553666 |
| 18 | 10,10,16 | 1.868462 | 2.294523 | 2.294523 | 2.294523 | 0.551716 | 0.551716 | 0.551716 |
| 19 | 11,10,17 | 1.861239 | 2.289326 | 2.289326 | 2.289326 | 0.550467 | 0.550467 | 0.550467 |
| 20 | 11,11,18 | 1.854780 | 2.285564 | 2.285564 | 2.285564 | 0.549562 | 0.549562 | 0.549562 |

#### 14. 1+(2^8-1)=2^8

a=1, b=255, c=256, log c=5.5451774.

| m | r₁,r₂,r₃ | δ lower | δ marked | δ cont. | δ lattice | marked/log c | cont./log c | lattice/log c |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2,2,2 | 3.312486 | 3.445468 | 3.445468 | 3.445468 | 0.621345 | 0.621345 | 0.621345 |
| 4 | 3,2,3 | 2.838665 | 3.044379 | 3.044379 | 3.044379 | 0.549014 | 0.549014 | 0.549014 |
| 5 | 3,3,4 | 2.596200 | 2.767412 | 2.767412 | 2.767412 | 0.499066 | 0.499066 | 0.499066 |
| 6 | 4,3,5 | 2.448551 | 2.636796 | 2.636796 | 2.636796 | 0.475512 | 0.475512 | 0.475512 |
| 7 | 4,4,6 | 2.349451 | 2.538096 | 2.538096 | 2.538096 | 0.457712 | 0.457712 | 0.457712 |
| 8 | 5,4,7 | 2.278489 | 2.484882 | 2.484882 | 2.484882 | 0.448116 | 0.448116 | 0.448116 |
| 9 | 5,5,8 | 2.225249 | 2.443296 | 2.443296 | 2.443296 | 0.440616 | 0.440616 | 0.440616 |
| 10 | 6,5,9 | 2.183871 | 2.420838 | 2.420838 | 2.420838 | 0.436566 | 0.436566 | 0.436566 |
| 11 | 6,6,10 | 2.150811 | 2.403452 | 2.403452 | 2.403452 | 0.433431 | 0.433431 | 0.433431 |
| 12 | 7,6,11 | 2.123804 | 2.395489 | 2.395489 | 2.395489 | 0.431995 | 0.431995 | 0.431995 |
| 13 | 7,7,12 | 2.101333 | 2.389973 | 2.389973 | 2.389973 | 0.431000 | 0.431000 | 0.431000 |
| 14 | 8,7,13 | 2.082351 | 2.389564 | 2.389564 | 2.389564 | 0.430927 | 0.430927 | 0.430927 |
| 15 | 8,8,14 | 2.066106 | 2.390404 | 2.390404 | 2.390404 | 0.431078 | 0.431078 | 0.431078 |
| 16 | 9,8,15 | 2.052047 | 2.394182 | 2.394182 | 2.394182 | 0.431759 | 0.431759 | 0.431759 |
| 17 | 9,9,16 | 2.039764 | 2.398608 | 2.398608 | 2.398608 | 0.432558 | 0.432558 | 0.432558 |
| 18 | 10,9,17 | 2.028940 | 2.404788 | 2.404788 | 2.404788 | 0.433672 | 0.433672 | 0.433672 |
| 19 | 10,10,18 | 2.019331 | 2.411297 | 2.411297 | 2.411297 | 0.434846 | 0.434846 | 0.434846 |
| 20 | 11,11,18 | 2.010743 | 2.418868 | 2.418868 | 2.418868 | 0.436211 | 0.436211 | 0.436211 |

#### 15. 1+(2^10-1)=2^10

a=1, b=1023, c=1024, log c=6.9314718.

| m | r₁,r₂,r₃ | δ lower | δ marked | δ cont. | δ lattice | marked/log c | cont./log c | lattice/log c |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2,2,2 | 3.777092 | 3.906587 | 3.906587 | 3.906587 | 0.563601 | 0.563601 | 0.563601 |
| 4 | 3,2,3 | 3.193238 | 3.390219 | 3.390219 | 3.390219 | 0.489105 | 0.489105 | 0.489105 |
| 5 | 3,3,4 | 2.888109 | 3.043496 | 3.043496 | 3.043496 | 0.439084 | 0.439084 | 0.439084 |
| 6 | 4,3,5 | 2.700846 | 2.866866 | 2.866866 | 2.866866 | 0.413601 | 0.413601 | 0.413601 |
| 7 | 4,4,6 | 2.574799 | 2.734879 | 2.734879 | 2.734879 | 0.394560 | 0.394560 | 0.394560 |
| 8 | 5,4,7 | 2.484478 | 2.657067 | 2.657067 | 2.657067 | 0.383334 | 0.383334 | 0.383334 |
| 9 | 5,5,8 | 2.416734 | 2.596023 | 2.596023 | 2.596023 | 0.374527 | 0.374527 | 0.374527 |
| 10 | 6,5,9 | 2.364124 | 2.558293 | 2.558293 | 2.558293 | 0.369084 | 0.369084 | 0.369084 |
| 11 | 6,6,10 | 2.322132 | 2.528144 | 2.528144 | 2.528144 | 0.364734 | 0.364734 | 0.364734 |
| 12 | 7,6,11 | 2.287863 | 2.509789 | 2.509789 | 2.509789 | 0.362086 | 0.362086 | 0.362086 |
| 13 | 7,7,12 | 2.259381 | 2.495256 | 2.495256 | 2.495256 | 0.359989 | 0.359989 | 0.359989 |
| 14 | 8,7,13 | 2.235344 | 2.487326 | 2.487326 | 2.487326 | 0.358845 | 0.358845 | 0.358845 |
| 15 | 8,8,14 | 2.214793 | 2.481453 | 2.481453 | 2.481453 | 0.357998 | 0.357998 | 0.357998 |
| 16 | 9,8,15 | 2.197025 | 2.479540 | 2.479540 | 2.479540 | 0.357722 | 0.357722 | 0.357722 |
| 17 | 9,9,16 | 2.181513 | 2.478773 | 2.478773 | 2.478773 | 0.357611 | 0.357611 | 0.357611 |
| 18 | 10,9,17 | 2.167856 | 2.480499 | 2.480499 | 2.480499 | 0.357860 | 0.357860 | 0.357860 |
| 19 | 10,10,18 | 2.155740 | 2.482868 | 2.482868 | 2.482868 | 0.358202 | 0.358202 | 0.358202 |
| 20 | 11,10,19 | 2.144920 | 2.486862 | 2.486862 | 2.486862 | 0.358778 | 0.358778 | 0.358778 |

#### 16. 1+(2^12-1)=2^12

a=1, b=4095, c=4096, log c=8.3177662.

| m | r₁,r₂,r₃ | δ lower | δ marked | δ cont. | δ lattice | marked/log c | cont./log c | lattice/log c |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2,2,2 | 4.240182 | 4.368441 | 4.368441 | 4.368441 | 0.525194 | 0.525194 | 0.525194 |
| 4 | 3,2,3 | 3.543765 | 3.736609 | 3.736609 | 3.736609 | 0.449232 | 0.449232 | 0.449232 |
| 5 | 3,3,4 | 3.173591 | 3.320462 | 3.320462 | 3.320462 | 0.399201 | 0.399201 | 0.399201 |
| 6 | 4,3,5 | 2.944831 | 3.097671 | 3.097671 | 3.097671 | 0.372416 | 0.372416 | 0.372416 |
| 7 | 4,4,6 | 2.790412 | 2.932607 | 2.932607 | 2.932607 | 0.352571 | 0.352571 | 0.352571 |
| 8 | 5,4,7 | 2.679662 | 2.830079 | 2.830079 | 2.830079 | 0.340245 | 0.340245 | 0.340245 |
| 9 | 5,5,8 | 2.596604 | 2.749730 | 2.749730 | 2.749730 | 0.330585 | 0.330585 | 0.330585 |
| 10 | 6,5,9 | 2.532141 | 2.696629 | 2.696629 | 2.696629 | 0.324201 | 0.324201 | 0.324201 |
| 11 | 6,6,10 | 2.480729 | 2.653838 | 2.653838 | 2.653838 | 0.319057 | 0.319057 | 0.319057 |
| 12 | 7,6,11 | 2.438813 | 2.625009 | 2.625009 | 2.625009 | 0.315591 | 0.315591 | 0.315591 |
| 13 | 7,7,12 | 2.404009 | 2.601556 | 2.601556 | 2.601556 | 0.312771 | 0.312771 | 0.312771 |
| 14 | 8,7,13 | 2.374665 | 2.586033 | 2.586033 | 2.586033 | 0.310905 | 0.310905 | 0.310905 |
| 15 | 8,8,14 | 2.349600 | 2.573531 | 2.573531 | 2.573531 | 0.309402 | 0.309402 | 0.309402 |
| 16 | 9,8,15 | 2.327948 | 2.565863 | 2.565863 | 2.565863 | 0.308480 | 0.308480 | 0.308480 |
| 17 | 9,9,16 | 2.309062 | 2.559975 | 2.559975 | 2.559975 | 0.307772 | 0.307772 | 0.307772 |
| 18 | 10,9,17 | 2.292445 | 2.557189 | 2.557189 | 2.557189 | 0.307437 | 0.307437 | 0.307437 |
| 19 | 10,10,18 | 2.277716 | 2.555484 | 2.555484 | 2.555484 | 0.307232 | 0.307232 | 0.307232 |
| 20 | 11,10,19 | 2.264570 | 2.555846 | 2.555846 | 2.555846 | 0.307276 | 0.307276 | 0.307276 |

#### 17. 1+(2^16-1)=2^16

a=1, b=65535, c=65536, log c=11.0903549.

| m | r₁,r₂,r₃ | δ lower | δ marked | δ cont. | δ lattice | marked/log c | cont./log c | lattice/log c |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2,2,2 | 5.164927 | 5.292561 | 5.292561 | 5.292561 | 0.477222 | 0.477222 | 0.477222 |
| 4 | 3,2,3 | 4.239856 | 4.429699 | 4.429699 | 4.429699 | 0.399419 | 0.399419 | 0.399419 |
| 5 | 3,3,4 | 3.735431 | 3.874888 | 3.874888 | 3.874888 | 0.349393 | 0.349393 | 0.349393 |
| 6 | 4,3,5 | 3.419872 | 3.559693 | 3.559693 | 3.559693 | 0.320972 | 0.320972 | 0.320972 |
| 7 | 4,4,6 | 3.205566 | 3.328593 | 3.328593 | 3.328593 | 0.300134 | 0.300134 | 0.300134 |
| 8 | 5,4,7 | 3.051451 | 3.176567 | 3.176567 | 3.176567 | 0.286426 | 0.286426 | 0.286426 |
| 9 | 5,5,8 | 2.935785 | 3.057694 | 3.057694 | 3.057694 | 0.275707 | 0.275707 | 0.275707 |
| 10 | 6,5,9 | 2.846045 | 2.973797 | 2.973797 | 2.973797 | 0.268143 | 0.268143 | 0.268143 |
| 11 | 6,6,10 | 2.774544 | 2.905787 | 2.905787 | 2.905787 | 0.262010 | 0.262010 | 0.262010 |
| 12 | 7,6,11 | 2.716324 | 2.855962 | 2.855962 | 2.855962 | 0.257518 | 0.257518 | 0.257518 |
| 13 | 7,7,12 | 2.668055 | 2.814726 | 2.814726 | 2.814726 | 0.253799 | 0.253799 | 0.253799 |
| 14 | 8,7,13 | 2.627421 | 2.783977 | 2.783977 | 2.783977 | 0.251027 | 0.251027 | 0.251027 |
| 15 | 8,8,14 | 2.592764 | 2.758263 | 2.758263 | 2.758263 | 0.248708 | 0.248708 | 0.248708 |
| 16 | 9,8,15 | 2.562873 | 2.739050 | 2.739050 | 2.739050 | 0.246976 | 0.246976 | 0.246976 |
| 17 | 9,9,16 | 2.536837 | 2.722961 | 2.722961 | 2.722961 | 0.245525 | 0.245525 | 0.245525 |
| 18 | 10,9,17 | 2.513962 | 2.711120 | 2.711120 | 2.711120 | 0.244457 | 0.244457 | 0.244457 |
| 19 | 10,10,18 | 2.493712 | 2.701301 | 2.701301 | 2.701301 | 0.243572 | 0.243572 | 0.243572 |
| 20 | 11,10,19 | 2.475662 | 2.694373 | 2.694373 | 2.694373 | 0.242947 | 0.242947 | 0.242947 |

#### 18. 1+(2^18-1)=2^18

a=1, b=262143, c=262144, log c=12.4766493.

| m | r₁,r₂,r₃ | δ lower | δ marked | δ cont. | δ lattice | marked/log c | cont./log c | lattice/log c |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2,2,2 | 5.627087 | 5.754655 | 5.754655 | 5.754655 | 0.461234 | 0.461234 | 0.461234 |
| 4 | 3,2,3 | 4.586918 | 4.776270 | 4.776270 | 4.776270 | 0.382817 | 0.382817 | 0.382817 |
| 5 | 3,3,4 | 4.014210 | 4.152142 | 4.152142 | 4.152142 | 0.332793 | 0.332793 | 0.332793 |
| 6 | 4,3,5 | 3.654022 | 3.790738 | 3.790738 | 3.790738 | 0.303827 | 0.303827 | 0.303827 |
| 7 | 4,4,6 | 3.408647 | 3.526630 | 3.526630 | 3.526630 | 0.282658 | 0.282658 | 0.282658 |
| 8 | 5,4,7 | 3.231889 | 3.349850 | 3.349850 | 3.349850 | 0.268490 | 0.268490 | 0.268490 |
| 9 | 5,5,8 | 3.099121 | 3.211722 | 3.211722 | 3.211722 | 0.257419 | 0.257419 | 0.257419 |
| 10 | 6,5,9 | 2.996088 | 3.112422 | 3.112422 | 3.112422 | 0.249460 | 0.249460 | 0.249460 |
| 11 | 6,6,10 | 2.914006 | 3.031809 | 3.031809 | 3.031809 | 0.242999 | 0.242999 | 0.242999 |
| 12 | 7,6,11 | 2.847194 | 2.971482 | 2.971482 | 2.971482 | 0.238163 | 0.238163 | 0.238163 |
| 13 | 7,7,12 | 2.791827 | 2.921359 | 2.921359 | 2.921359 | 0.234146 | 0.234146 | 0.234146 |
| 14 | 8,7,13 | 2.745243 | 2.882993 | 2.882993 | 2.882993 | 0.231071 | 0.231071 | 0.231071 |
| 15 | 8,8,14 | 2.705536 | 2.850677 | 2.850677 | 2.850677 | 0.228481 | 0.228481 | 0.228481 |
| 16 | 9,8,15 | 2.671309 | 2.825688 | 2.825688 | 2.825688 | 0.226478 | 0.226478 | 0.226478 |
| 17 | 9,9,16 | 2.641514 | 2.804502 | 2.804502 | 2.804502 | 0.224780 | 0.224780 | 0.224780 |
| 18 | 10,9,17 | 2.615353 | 2.788132 | 2.788132 | 2.788132 | 0.223468 | 0.223468 | 0.223468 |
| 19 | 10,10,18 | 2.592206 | 2.774259 | 2.774259 | 2.774259 | 0.222356 | 0.222356 | 0.222356 |
| 20 | 11,10,19 | 2.571586 | 2.763682 | 2.763682 | 2.763682 | 0.221508 | 0.221508 | 0.221508 |

#### 19. 1+(2^20-1)=2^20

a=1, b=1048575, c=1048576, log c=13.8629436.

| m | r₁,r₂,r₃ | δ lower | δ marked | δ cont. | δ lattice | marked/log c | cont./log c | lattice/log c |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2,2,2 | 6.089210 | 6.216752 | 6.216752 | 6.216752 | 0.448444 | 0.448444 | 0.448444 |
| 4 | 3,2,3 | 4.933736 | 5.122843 | 5.122843 | 5.122843 | 0.369535 | 0.369535 | 0.369535 |
| 5 | 3,3,4 | 4.292340 | 4.429400 | 4.429400 | 4.429400 | 0.319514 | 0.319514 | 0.319514 |
| 6 | 4,3,5 | 3.887015 | 4.021786 | 4.021786 | 4.021786 | 0.290111 | 0.290111 | 0.290111 |
| 7 | 4,4,6 | 3.610052 | 3.724671 | 3.724671 | 3.724671 | 0.268678 | 0.268678 | 0.268678 |
| 8 | 5,4,7 | 3.410171 | 3.523135 | 3.523135 | 3.523135 | 0.254140 | 0.254140 | 0.254140 |
| 9 | 5,5,8 | 3.259882 | 3.365753 | 3.365753 | 3.365753 | 0.242788 | 0.242788 | 0.242788 |
| 10 | 6,5,9 | 3.143197 | 3.251050 | 3.251050 | 3.251050 | 0.234514 | 0.234514 | 0.234514 |
| 11 | 6,6,10 | 3.050231 | 3.157834 | 3.157834 | 3.157834 | 0.227790 | 0.227790 | 0.227790 |
| 12 | 7,6,11 | 2.974571 | 3.087005 | 3.087005 | 3.087005 | 0.222680 | 0.222680 | 0.222680 |
| 13 | 7,7,12 | 2.911891 | 3.027996 | 3.027996 | 3.027996 | 0.218424 | 0.218424 | 0.218424 |
| 14 | 8,7,13 | 2.859176 | 2.982013 | 2.982013 | 2.982013 | 0.215107 | 0.215107 | 0.215107 |
| 15 | 8,8,14 | 2.814265 | 2.943096 | 2.943096 | 2.943096 | 0.212299 | 0.212299 | 0.212299 |
| 16 | 9,8,15 | 2.775570 | 2.912330 | 2.912330 | 2.912330 | 0.210080 | 0.210080 | 0.210080 |
| 17 | 9,9,16 | 2.741904 | 2.886047 | 2.886047 | 2.886047 | 0.208184 | 0.208184 | 0.208184 |
| 18 | 10,9,17 | 2.712358 | 2.865147 | 2.865147 | 2.865147 | 0.206677 | 0.206677 | 0.206677 |
| 19 | 10,10,18 | 2.686230 | 2.847220 | 2.847220 | 2.847220 | 0.205384 | 0.205384 | 0.205384 |
| 20 | 11,10,19 | 2.662966 | 2.832996 | 2.832996 | 2.832996 | 0.204357 | 0.204357 | 0.204357 |

#### 20. 1+(2^24-1)=2^24

a=1, b=16777215, c=16777216, log c=16.6355323.

| m | r₁,r₂,r₃ | δ lower | δ marked | δ cont. | δ lattice | marked/log c | cont./log c | lattice/log c |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2,2,2 | 7.013420 | 7.140948 | 7.140948 | 7.140948 | 0.429259 | 0.429259 | 0.429259 |
| 4 | 3,2,3 | 5.627067 | 5.815990 | 5.815990 | 5.815990 | 0.349612 | 0.349612 | 0.349612 |
| 5 | 3,3,4 | 4.847645 | 4.983917 | 4.983917 | 4.983917 | 0.299595 | 0.299595 | 0.299595 |
| 6 | 4,3,5 | 4.351101 | 4.483884 | 4.483884 | 4.483884 | 0.269537 | 0.269537 | 0.269537 |
| 7 | 4,4,6 | 4.009895 | 4.120755 | 4.120755 | 4.120755 | 0.247708 | 0.247708 | 0.247708 |
| 8 | 5,4,7 | 3.762709 | 3.869709 | 3.869709 | 3.869709 | 0.232617 | 0.232617 | 0.232617 |
| 9 | 5,5,8 | 3.576395 | 3.673818 | 3.673818 | 3.673818 | 0.220842 | 0.220842 | 0.220842 |
| 10 | 6,5,9 | 3.431533 | 3.528308 | 3.528308 | 3.528308 | 0.212095 | 0.212095 | 0.212095 |
| 11 | 6,6,10 | 3.316037 | 3.409887 | 3.409887 | 3.409887 | 0.204976 | 0.204976 | 0.204976 |
| 12 | 7,6,11 | 3.222023 | 3.318054 | 3.318054 | 3.318054 | 0.199456 | 0.199456 | 0.199456 |
| 13 | 7,7,12 | 3.144153 | 3.241271 | 3.241271 | 3.241271 | 0.194840 | 0.194840 | 0.194840 |
| 14 | 8,7,13 | 3.078690 | 3.180055 | 3.180055 | 3.180055 | 0.191160 | 0.191160 | 0.191160 |
| 15 | 8,8,14 | 3.022951 | 3.127934 | 3.127934 | 3.127934 | 0.188027 | 0.188027 | 0.188027 |
| 16 | 9,8,15 | 2.974961 | 3.085616 | 3.085616 | 3.085616 | 0.185483 | 0.185483 | 0.185483 |
| 17 | 9,9,16 | 2.933239 | 3.049140 | 3.049140 | 3.049140 | 0.183291 | 0.183291 | 0.183291 |
| 18 | 10,9,17 | 2.896653 | 3.019179 | 3.019179 | 3.019179 | 0.181490 | 0.181490 | 0.181490 |
| 19 | 10,10,18 | 2.864325 | 2.993146 | 2.993146 | 2.993146 | 0.179925 | 0.179925 | 0.179925 |
| 20 | 11,10,19 | 2.835564 | 2.971625 | 2.971625 | 2.971625 | 0.178631 | 0.178631 | 0.178631 |

#### 21. 1+(2^30-1)=2^30

a=1, b=1073741823, c=1073741824, log c=20.7944154.

| m | r₁,r₂,r₃ | δ lower | δ marked | δ cont. | δ lattice | marked/log c | cont./log c | lattice/log c |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2,2,2 | 8.399716 | 8.527242 | 8.527242 | 8.527242 | 0.410074 | 0.410074 | 0.410074 |
| 4 | 3,2,3 | 6.666841 | 6.855710 | 6.855710 | 6.855710 | 0.329690 | 0.329690 | 0.329690 |
| 5 | 3,3,4 | 5.679735 | 5.815694 | 5.815694 | 5.815694 | 0.279676 | 0.279676 | 0.279676 |
| 6 | 4,3,5 | 5.045227 | 5.177031 | 5.177031 | 5.177031 | 0.248963 | 0.248963 | 0.248963 |
| 7 | 4,4,6 | 4.606172 | 4.714881 | 4.714881 | 4.714881 | 0.226738 | 0.226738 | 0.226738 |
| 8 | 5,4,7 | 4.286387 | 4.389569 | 4.389569 | 4.389569 | 0.211094 | 0.211094 | 0.211094 |
| 9 | 5,5,8 | 4.044391 | 4.135916 | 4.135916 | 4.135916 | 0.198896 | 0.198896 | 0.198896 |
| 10 | 6,5,9 | 3.855701 | 3.944197 | 3.944197 | 3.944197 | 0.189676 | 0.189676 | 0.189676 |
| 11 | 6,6,10 | 3.704977 | 3.787968 | 3.787968 | 3.787968 | 0.182163 | 0.182163 | 0.182163 |
| 12 | 7,6,11 | 3.582148 | 3.664628 | 3.664628 | 3.664628 | 0.176231 | 0.176231 | 0.176231 |
| 13 | 7,7,12 | 3.480350 | 3.561185 | 3.561185 | 3.561185 | 0.171257 | 0.171257 | 0.171257 |
| 14 | 8,7,13 | 3.394760 | 3.477118 | 3.477118 | 3.477118 | 0.167214 | 0.167214 | 0.167214 |
| 15 | 8,8,14 | 3.321894 | 3.405193 | 3.405193 | 3.405193 | 0.163755 | 0.163755 | 0.163755 |
| 16 | 9,8,15 | 3.259184 | 3.345547 | 3.345547 | 3.345547 | 0.160887 | 0.160887 | 0.160887 |
| 17 | 9,9,16 | 3.204695 | 3.293781 | 3.293781 | 3.293781 | 0.158397 | 0.158397 | 0.158397 |
| 18 | 10,9,17 | 3.156947 | 3.250228 | 3.250228 | 3.250228 | 0.156303 | 0.156303 | 0.156303 |
| 19 | 10,10,18 | 3.114789 | 3.212034 | 3.212034 | 3.212034 | 0.154466 | 0.154466 | 0.154466 |
| 20 | 11,10,19 | 3.077312 | 3.179569 | 3.179569 | 3.179569 | 0.152905 | 0.152905 | 0.152905 |

#### 22. 1+(2^36-1)=2^36

a=1, b=68719476735, c=68719476736, log c=24.9532985.

| m | r₁,r₂,r₃ | δ lower | δ marked | δ cont. | δ lattice | marked/log c | cont./log c | lattice/log c |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2,2,2 | 9.786011 | 9.913537 | 9.913537 | 9.913537 | 0.397284 | 0.397284 | 0.397284 |
| 4 | 3,2,3 | 7.706568 | 7.895431 | 7.895431 | 7.895431 | 0.316408 | 0.316408 | 0.316408 |
| 5 | 3,3,4 | 6.511571 | 6.647471 | 6.647471 | 6.647471 | 0.266396 | 0.266396 | 0.266396 |
| 6 | 4,3,5 | 5.738618 | 5.870178 | 5.870178 | 5.870178 | 0.235247 | 0.235247 | 0.235247 |
| 7 | 4,4,6 | 5.200952 | 5.309007 | 5.309007 | 5.309007 | 0.212758 | 0.212758 | 0.212758 |
| 8 | 5,4,7 | 4.807590 | 4.909429 | 4.909429 | 4.909429 | 0.196745 | 0.196745 | 0.196745 |
| 9 | 5,5,8 | 4.508810 | 4.598014 | 4.598014 | 4.598014 | 0.184265 | 0.184265 | 0.184265 |
| 10 | 6,5,9 | 4.275151 | 4.360085 | 4.360085 | 4.360085 | 0.174730 | 0.174730 | 0.174730 |
| 11 | 6,6,10 | 4.088076 | 4.166048 | 4.166048 | 4.166048 | 0.166954 | 0.166954 | 0.166954 |
| 12 | 7,6,11 | 3.935362 | 4.011201 | 4.011201 | 4.011201 | 0.160748 | 0.160748 | 0.160748 |
| 13 | 7,7,12 | 3.808643 | 3.881099 | 3.881099 | 3.881099 | 0.155535 | 0.155535 | 0.155535 |
| 14 | 8,7,13 | 3.702014 | 3.774181 | 3.774181 | 3.774181 | 0.151250 | 0.151250 | 0.151250 |
| 15 | 8,8,14 | 3.611195 | 3.682452 | 3.682452 | 3.682452 | 0.147574 | 0.147574 | 0.147574 |
| 16 | 9,8,15 | 3.533018 | 3.605477 | 3.605477 | 3.605477 | 0.144489 | 0.144489 | 0.144489 |
| 17 | 9,9,16 | 3.465091 | 3.538421 | 3.538421 | 3.538421 | 0.141802 | 0.141802 | 0.141802 |
| 18 | 10,9,17 | 3.405578 | 3.481277 | 3.481277 | 3.481277 | 0.139512 | 0.139512 | 0.139512 |
| 19 | 10,10,18 | 3.353048 | 3.430923 | 3.430923 | 3.430923 | 0.137494 | 0.137494 | 0.137494 |
| 20 | 11,10,19 | 3.306369 | 3.387513 | 3.387513 | 3.387513 | 0.135754 | 0.135754 | 0.135754 |

#### 23. 1+(3^(2^1)-1)=3^(2^1)

a=1, b=8, c=9, log c=2.1972246.

| m | r₁,r₂,r₃ | δ lower | δ marked | δ cont. | δ lattice | marked/log c | cont./log c | lattice/log c |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2,2,2 | 2.160568 | 2.367440 | 2.367440 | 2.367440 | 1.077468 | 1.077468 | 1.077468 |
| 4 | 3,2,3 | 1.926390 | 2.235858 | 2.235858 | 2.235858 | 1.017583 | 1.017583 | 1.017583 |
| 5 | 3,3,4 | 1.817098 | 2.143369 | 2.143369 | 2.143369 | 0.975489 | 0.975489 | 0.975489 |
| 6 | 4,3,5 | 1.752822 | 2.116760 | 2.116760 | 2.116760 | 0.963379 | 0.963379 | 0.963379 |
| 7 | 4,4,6 | 1.710328 | 2.108618 | 2.108618 | 2.108618 | 0.959673 | 0.959673 | 0.959673 |
| 8 | 5,4,7 | 1.680105 | 2.109089 | 2.109089 | 2.109089 | 0.959888 | 0.959888 | 0.959888 |
| 9 | 6,4,8 | 1.657494 | 2.121253 | 2.121253 | 2.121253 | 0.965424 | 0.965424 | 0.965424 |
| 10 | 6,5,9 | 1.639937 | 2.131591 | 2.131591 | 2.131591 | 0.970129 | 0.970129 | 0.970129 |
| 11 | 7,6,9 | 1.625906 | 2.124364 | 2.124364 | 2.124364 | 0.966840 | 0.966840 | 0.966840 |
| 12 | 7,7,10 | 1.614436 | 2.115991 | 2.115991 | 2.115991 | 0.963029 | 0.963029 | 0.963029 |
| 13 | 8,7,11 | 1.604883 | 2.108006 | 2.108006 | 2.108006 | 0.959395 | 0.959395 | 0.959395 |
| 14 | 9,7,12 | 1.596804 | 2.106719 | 2.106719 | 2.106719 | 0.958809 | 0.958809 | 0.958809 |
| 15 | 9,8,13 | 1.589882 | 2.106749 | 2.106749 | 2.106749 | 0.958823 | 0.958823 | 0.958823 |
| 16 | 10,8,14 | 1.583884 | 2.109089 | 2.109089 | 2.109089 | 0.959888 | 0.959888 | 0.959888 |
| 17 | 10,9,15 | 1.578638 | 2.113864 | 2.113864 | 2.113864 | 0.962061 | 0.962061 | 0.962061 |
| 18 | 11,10,15 | 1.574010 | 2.113865 | 2.113865 | 2.113865 | 0.962061 | 0.962061 | 0.962061 |
| 19 | 12,10,16 | 1.569897 | 2.109600 | 2.109600 | 2.109600 | 0.960120 | 0.960120 | 0.960120 |
| 20 | 12,11,17 | 1.566217 | 2.107421 | 2.107421 | 2.107421 | 0.959129 | 0.959129 | 0.959129 |

#### 24. 1+(3^(2^2)-1)=3^(2^2)

a=1, b=80, c=81, log c=4.3944492.

| m | r₁,r₂,r₃ | δ lower | δ marked | δ cont. | δ lattice | marked/log c | cont./log c | lattice/log c |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2,2,2 | 2.924078 | 3.064728 | 3.064728 | 3.064728 | 0.697409 | 0.697409 | 0.697409 |
| 4 | 3,2,3 | 2.538278 | 2.758824 | 2.758824 | 2.758824 | 0.627798 | 0.627798 | 0.627798 |
| 5 | 3,3,4 | 2.345211 | 2.540670 | 2.540670 | 2.540670 | 0.578154 | 0.578154 | 0.578154 |
| 6 | 4,3,5 | 2.228559 | 2.447844 | 2.447844 | 2.447844 | 0.557031 | 0.557031 | 0.557031 |
| 7 | 4,4,6 | 2.150487 | 2.377352 | 2.377352 | 2.377352 | 0.540990 | 0.540990 | 0.540990 |
| 8 | 5,4,7 | 2.094626 | 2.344232 | 2.344232 | 2.344232 | 0.533453 | 0.533453 | 0.533453 |
| 9 | 5,5,8 | 2.052710 | 2.319219 | 2.319219 | 2.319219 | 0.527761 | 0.527761 | 0.527761 |
| 10 | 6,5,9 | 2.020114 | 2.309169 | 2.309169 | 2.309169 | 0.525474 | 0.525474 | 0.525474 |
| 11 | 6,6,10 | 1.994052 | 2.302708 | 2.302708 | 2.302708 | 0.524004 | 0.524004 | 0.524004 |
| 12 | 7,6,11 | 1.972744 | 2.303140 | 2.303140 | 2.303140 | 0.524102 | 0.524102 | 0.524102 |
| 13 | 7,7,12 | 1.955001 | 2.305383 | 2.305383 | 2.305383 | 0.524613 | 0.524613 | 0.524613 |
| 14 | 8,7,13 | 1.940000 | 2.311016 | 2.311016 | 2.311016 | 0.525894 | 0.525894 | 0.525894 |
| 15 | 8,8,14 | 1.927152 | 2.317659 | 2.317659 | 2.317659 | 0.527406 | 0.527406 | 0.527406 |
| 16 | 9,8,15 | 1.916027 | 2.325984 | 2.325984 | 2.325984 | 0.529300 | 0.529300 | 0.529300 |
| 17 | 10,9,15 | 1.906299 | 2.328977 | 2.328977 | 2.328977 | 0.529982 | 0.529982 | 0.529982 |
| 18 | 10,10,16 | 1.897722 | 2.319219 | 2.319219 | 2.319219 | 0.527761 | 0.527761 | 0.527761 |
| 19 | 11,10,17 | 1.890103 | 2.312722 | 2.312722 | 2.312722 | 0.526283 | 0.526283 | 0.526283 |
| 20 | 11,11,18 | 1.883291 | 2.307624 | 2.307624 | 2.307624 | 0.525123 | 0.525123 | 0.525123 |

#### 25. 1+(3^(2^3)-1)=3^(2^3)

a=1, b=6560, c=6561, log c=8.7888983.

| m | r₁,r₂,r₃ | δ lower | δ marked | δ cont. | δ lattice | marked/log c | cont./log c | lattice/log c |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2,2,2 | 4.397402 | 4.525454 | 4.525454 | 4.525454 | 0.514906 | 0.514906 | 0.514906 |
| 4 | 3,2,3 | 3.662373 | 3.854369 | 3.854369 | 3.854369 | 0.438550 | 0.438550 | 0.438550 |
| 5 | 3,3,4 | 3.269705 | 3.414652 | 3.414652 | 3.414652 | 0.388519 | 0.388519 | 0.388519 |
| 6 | 4,3,5 | 3.026503 | 3.176162 | 3.176162 | 3.176162 | 0.361383 | 0.361383 | 0.361383 |
| 7 | 4,4,6 | 2.862171 | 2.999872 | 2.999872 | 2.999872 | 0.341325 | 0.341325 | 0.341325 |
| 8 | 5,4,7 | 2.744268 | 2.888936 | 2.888936 | 2.888936 | 0.328703 | 0.328703 | 0.328703 |
| 9 | 5,5,8 | 2.655843 | 2.802037 | 2.802037 | 2.802037 | 0.318816 | 0.318816 | 0.318816 |
| 10 | 6,5,9 | 2.587223 | 2.743706 | 2.743706 | 2.743706 | 0.312179 | 0.312179 | 0.312179 |
| 11 | 6,6,10 | 2.532509 | 2.696626 | 2.696626 | 2.696626 | 0.306822 | 0.306822 | 0.306822 |
| 12 | 7,6,11 | 2.487913 | 2.664231 | 2.664231 | 2.664231 | 0.303136 | 0.303136 | 0.303136 |
| 13 | 7,7,12 | 2.450896 | 2.637754 | 2.637754 | 2.637754 | 0.300123 | 0.300123 | 0.300123 |
| 14 | 8,7,13 | 2.419694 | 2.619646 | 2.619646 | 2.619646 | 0.298063 | 0.298063 | 0.298063 |
| 15 | 8,8,14 | 2.393051 | 2.604897 | 2.604897 | 2.604897 | 0.296385 | 0.296385 | 0.296385 |
| 16 | 9,8,15 | 2.370042 | 2.595268 | 2.595268 | 2.595268 | 0.295289 | 0.295289 | 0.295289 |
| 17 | 9,9,16 | 2.349977 | 2.587645 | 2.587645 | 2.587645 | 0.294422 | 0.294422 | 0.294422 |
| 18 | 10,9,17 | 2.332328 | 2.583323 | 2.583323 | 2.583323 | 0.293930 | 0.293930 | 0.293930 |
| 19 | 10,10,18 | 2.316687 | 2.580237 | 2.580237 | 2.580237 | 0.293579 | 0.293579 | 0.293579 |
| 20 | 11,10,19 | 2.302731 | 2.579362 | 2.579362 | 2.579362 | 0.293480 | 0.293480 | 0.293480 |

#### 26. 1+(3^(2^4)-1)=3^(2^4)

a=1, b=43046720, c=43046721, log c=17.5777966.

| m | r₁,r₂,r₃ | δ lower | δ marked | δ cont. | δ lattice | marked/log c | cont./log c | lattice/log c |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2,2,2 | 7.327509 | 7.455036 | 7.455036 | 7.455036 | 0.424117 | 0.424117 | 0.424117 |
| 4 | 3,2,3 | 5.862656 | 6.051556 | 6.051556 | 6.051556 | 0.344273 | 0.344273 | 0.344273 |
| 5 | 3,3,4 | 5.036219 | 5.172370 | 5.172370 | 5.172370 | 0.294256 | 0.294256 | 0.294256 |
| 6 | 4,3,5 | 4.508497 | 4.640928 | 4.640928 | 4.640928 | 0.264022 | 0.264022 | 0.264022 |
| 7 | 4,4,6 | 4.145236 | 4.255364 | 4.255364 | 4.255364 | 0.242087 | 0.242087 | 0.242087 |
| 8 | 5,4,7 | 3.881734 | 3.987492 | 3.987492 | 3.987492 | 0.226848 | 0.226848 | 0.226848 |
| 9 | 5,5,8 | 3.682946 | 3.778514 | 3.778514 | 3.778514 | 0.214959 | 0.214959 | 0.214959 |
| 10 | 6,5,9 | 3.528292 | 3.622535 | 3.622535 | 3.622535 | 0.206086 | 0.206086 | 0.206086 |
| 11 | 6,6,10 | 3.404945 | 3.495548 | 3.495548 | 3.495548 | 0.198862 | 0.198862 | 0.198862 |
| 12 | 7,6,11 | 3.304522 | 3.396576 | 3.396576 | 3.396576 | 0.193231 | 0.193231 | 0.193231 |
| 13 | 7,7,12 | 3.221339 | 3.313753 | 3.313753 | 3.313753 | 0.188519 | 0.188519 | 0.188519 |
| 14 | 8,7,13 | 3.151412 | 3.247359 | 3.247359 | 3.247359 | 0.184742 | 0.184742 | 0.184742 |
| 15 | 8,8,14 | 3.091878 | 3.190752 | 3.190752 | 3.190752 | 0.181522 | 0.181522 | 0.181522 |
| 16 | 9,8,15 | 3.040629 | 3.144508 | 3.144508 | 3.144508 | 0.178891 | 0.178891 | 0.178891 |
| 17 | 9,9,16 | 2.996081 | 3.104568 | 3.104568 | 3.104568 | 0.176619 | 0.176619 | 0.176619 |
| 18 | 10,9,17 | 2.957027 | 3.071527 | 3.071527 | 3.071527 | 0.174739 | 0.174739 | 0.174739 |
| 19 | 10,10,18 | 2.922525 | 3.042738 | 3.042738 | 3.042738 | 0.173101 | 0.173101 | 0.173101 |
| 20 | 11,10,19 | 2.891836 | 3.018738 | 3.018738 | 3.018738 | 0.171736 | 0.171736 | 0.171736 |

#### 27. 1+(3^(2^5)-1)=3^(2^5)

a=1, b=1853020188851840, c=1853020188851841, log c=35.1555932.

| m | r₁,r₂,r₃ | δ lower | δ marked | δ cont. | δ lattice | marked/log c | cont./log c | lattice/log c |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2,2,2 | 13.186776 | 13.314302 | 13.314302 | 13.314302 | 0.378725 | 0.378725 | 0.378725 |
| 4 | 3,2,3 | 10.257143 | 10.446005 | 10.446005 | 10.446005 | 0.297136 | 0.297136 | 0.297136 |
| 5 | 3,3,4 | 8.552043 | 8.687930 | 8.687930 | 8.687930 | 0.247128 | 0.247128 | 0.247128 |
| 6 | 4,3,5 | 7.439079 | 7.570561 | 7.570561 | 7.570561 | 0.215344 | 0.215344 | 0.215344 |
| 7 | 4,4,6 | 6.658693 | 6.766478 | 6.766478 | 6.766478 | 0.192472 | 0.192472 | 0.192472 |
| 8 | 5,4,7 | 6.083553 | 6.184716 | 6.184716 | 6.184716 | 0.175924 | 0.175924 | 0.175924 |
| 9 | 5,5,8 | 5.643763 | 5.731603 | 5.731603 | 5.731603 | 0.163035 | 0.163035 | 0.163035 |
| 10 | 6,5,9 | 5.297755 | 5.380314 | 5.380314 | 5.380314 | 0.153043 | 0.153043 | 0.153043 |
| 11 | 6,6,10 | 5.019270 | 5.093529 | 5.093529 | 5.093529 | 0.144885 | 0.144885 | 0.144885 |
| 12 | 7,6,11 | 4.790916 | 4.861392 | 4.861392 | 4.861392 | 0.138282 | 0.138282 | 0.138282 |
| 13 | 7,7,12 | 4.600724 | 4.665891 | 4.665891 | 4.665891 | 0.132721 | 0.132721 | 0.132721 |
| 14 | 8,7,13 | 4.440197 | 4.502916 | 4.502916 | 4.502916 | 0.128085 | 0.128085 | 0.128085 |
| 15 | 8,8,14 | 4.303143 | 4.362605 | 4.362605 | 4.362605 | 0.124094 | 0.124094 | 0.124094 |
| 16 | 9,8,15 | 4.184950 | 4.243120 | 4.243120 | 4.243120 | 0.120695 | 0.120695 | 0.120695 |
| 17 | 9,9,16 | 4.082113 | 4.138556 | 4.138556 | 4.138556 | 0.117721 | 0.117721 | 0.117721 |
| 18 | 10,9,17 | 3.991930 | 4.048071 | 4.048071 | 4.048071 | 0.115147 | 0.115147 | 0.115147 |
| 19 | 10,10,18 | 3.912280 | 3.967886 | 3.967886 | 3.967886 | 0.112866 | 0.112866 | 0.112866 |
| 20 | 11,10,19 | 3.841483 | 3.897628 | 3.897628 | 3.897628 | 0.110868 | 0.110868 | 0.110868 |

#### 28. 1+(3^(2^6)-1)=3^(2^6)

a=1, b=3433683820292512484657849089280, c=3433683820292512484657849089281, log c=70.3111865.

| m | r₁,r₂,r₃ | δ lower | δ marked | δ cont. | δ lattice | marked/log c | cont./log c | lattice/log c |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2,2,2 | 24.905307 | 25.032833 | 25.032833 | 25.032833 | 0.356029 | 0.356029 | 0.356029 |
| 4 | 3,2,3 | 19.046041 | 19.234903 | 19.234903 | 19.234903 | 0.273568 | 0.273568 | 0.273568 |
| 5 | 3,3,4 | 15.583162 | 15.719048 | 15.719048 | 15.719048 | 0.223564 | 0.223564 | 0.223564 |
| 6 | 4,3,5 | 13.298348 | 13.429826 | 13.429826 | 13.429826 | 0.191006 | 0.191006 | 0.191006 |
| 7 | 4,4,6 | 11.680936 | 11.788705 | 11.788705 | 11.788705 | 0.167665 | 0.167665 | 0.167665 |
| 8 | 5,4,7 | 10.478059 | 10.579165 | 10.579165 | 10.579165 | 0.150462 | 0.150462 | 0.150462 |
| 9 | 5,5,8 | 9.550097 | 9.637780 | 9.637780 | 9.637780 | 0.137073 | 0.137073 | 0.137073 |
| 10 | 6,5,9 | 8.813667 | 8.895874 | 8.895874 | 8.895874 | 0.126521 | 0.126521 | 0.126521 |
| 11 | 6,6,10 | 8.215918 | 8.289492 | 8.289492 | 8.289492 | 0.117897 | 0.117897 | 0.117897 |
| 12 | 7,6,11 | 7.721736 | 7.791025 | 7.791025 | 7.791025 | 0.110808 | 0.110808 | 0.110808 |
| 13 | 7,7,12 | 7.306890 | 7.370168 | 7.370168 | 7.370168 | 0.104822 | 0.104822 | 0.104822 |
| 14 | 8,7,13 | 6.954124 | 7.014030 | 7.014030 | 7.014030 | 0.099757 | 0.099757 | 0.099757 |
| 15 | 8,8,14 | 6.650820 | 6.706311 | 6.706311 | 6.706311 | 0.095380 | 0.095380 | 0.095380 |
| 16 | 9,8,15 | 6.387538 | 6.440345 | 6.440345 | 6.440345 | 0.091598 | 0.091598 | 0.091598 |
| 17 | 9,9,16 | 6.157080 | 6.206532 | 6.206532 | 6.206532 | 0.088272 | 0.088272 | 0.088272 |
| 18 | 10,9,17 | 5.953860 | 6.001160 | 6.001160 | 6.001160 | 0.085351 | 0.085351 | 0.085351 |
| 19 | 10,10,18 | 5.773479 | 5.818180 | 5.818180 | 5.818180 | 0.082749 | 0.082749 | 0.082749 |
| 20 | 11,10,19 | 5.612426 | 5.655408 | 5.655408 | 5.655408 | 0.080434 | 0.080434 | 0.080434 |

## Part B. Three rational global elements

Write λ = a/c, b = c−a, H = a²−ac+c². Each candidate uses E = ℚ, |p|ₚ = 1/p and one fixed value at every place. We fix ε = 1/20 and weight w = 2 before testing. This is the collision order of the squared evaluation determinant, the double root-discriminant exponent, and the double boundary zero of the inverse j-invariant, respectively. We report normalized slack S = log|G|∞/w − log(ab) − ε log c. C1-∞ requires S ≤ log K for one constant across triples. At K = 1 its exact rational test is G¹⁰ ≤ (ab)²⁰ c. The signs of local margins and the integrality checks use exact integers.

**G — Evaluation Gram on logarithmic quadratic differentials.** Put Δ = [0]+[λ]+[1], F(z) = z(z−λ)(z−1). The three sections zⁱ(dz)²/F(z)², i = 0,1,2, form a basis of H⁰(ℙ¹,(ω(Δ))²), of degree 2. Use the displayed rational frame (dz)²/F² at the three marked fibers and the standard dot product on their three coefficient values. The evaluation matrix has rows (1,x,x²) for x = 0,λ,1. Its Gram determinant det(AᵀA) = λ²(1−λ)² is nonzero. In the chosen frame the same Gram entries are sums of residues at the three marks of zⁱ⁺ʲ F′(z) dz/F(z). Each simple root contributes its exact evaluation xⁱ⁺ʲ, which explains why the result is rational. These choices fix the pairing and basis. The archimedean HasUnitMass functional uses the power 2/m. Here a quadratic section with a double pole already has divergent mass ∫r⁻¹ dr. For an explicit smooth Bergman calculation, identify the bundle with O(2) in the same rational frame. Give the frame norm (1+|z|²)⁻¹ and integrate against dA/(1+|z|²)². Angular integration makes the Gram diagonal. Its entries are π·Beta(i+1,3−i) for i=0,1,2, hence its determinant is π³/54. Rescaling the volume by 1/π instead gives 1/54, independent of λ. These ordinary analytic inner products depend on metric and volume choices. The rational marked-fiber pairing retains λ and supplies a single algebraic determinant for all primes. An arithmetic residue or evaluation pairing likewise needs specified algebraic frames and weights.

**D — Integral Frey discriminant with a local Frobenius refactoring.** On the raw integral model y² = x(x−A)(x+B), the three root differences give Δraw = 16(abc)². Fix D = Δraw/16 = (abc)² over ℚ. At an odd bad prime the minimal valuation is n = 2e, e = vₚ(abc). At 2 with e ≥ 4 the change to the minimal model divides Δraw by 2¹², giving n = 2e−8, with good reduction at e = 4. For e ≤ 3 at 2 the raw model is minimal and additive. At either good or additive reduction the global integer still supplies v₂(D) = 2e directly.

At a multiplicative prime, pass to the unramified splitting field if necessary and retain vₚ(p) = 1. The Tate parameter has vₚ(q) = vₚ(Δmin) = n. The expansion j(q) = q⁻¹ + 744 + … gives the **rational input** x = 1/j = q + O(q²), of valuation n. On the multiplicative formal group use [p](T) = (1+T)ᵖ−1 and Lₚ(x) = [p](x)/x. Its constant term p is the unique term of valuation 1 (n ≥ 2 here), so vₚ(Lₚ(x)) = 1 = fₚ. The script also evaluates [p](x) modulo pⁿ⁺² at each applicable place. The rational identity D = Gₚ Rₚ, with Gₚ = x/Lₚ(x)² and Rₚ = D Lₚ(x)²/x, has vₚ(Gₚ) = n−2. The exact ratio budget vₚ(Rₚ) is 2 at odd primes and 10 at 2. The analytic substitution x=q gives the identical valuation calculation in the completed local field. Using x=1/j supplies actual rational factors. The congruence [p](T)≡Tᵖ mod p concerns the formal group; q here is the input to a power series and its valuation alone gives no archimedean gain. This shows exactly how the conductor-sized subtraction reappears in the ratio. The archimedean bound must still control D. [Tate uniformization and the q-expansion, §4.2](https://math.bu.edu/people/yangzhe/Tian_RigidGeometry.pdf#page=107)

**J — S₃-invariant discriminant quotient.** Set J = 256/j(λ) = λ²(1−λ)²/(1−λ+λ²)³ = (abc)²/H³. The factor 256 fixes the boundary coefficient at λ = 0. Substitution of 1−λ and 1/λ preserves this expression, hence so do all six cross-ratio transforms, which are checked independently over ℚ. Equivalently, its numerator is the squared Vandermonde of the three branch roots in the affine coordinate, and the cubic power of their quadratic invariant cancels the scaling. H is coprime to abc by reducing it modulo each of a,b,c. Since H ≥ 3c²/4 > 1, every triple supplies an outside denominator.

### Exact local checks on the 28 harness triples

Each entry gives `p: required→(vₚ(G),vₚ(D),vₚ(J)) [vₚ(Δmin)/fₚ/vₚ(q)]`. The requirement is 2(vₚ(abc)−1). A dash indicates good or additive reduction without a Tate parameter for the model. For **every** prime ℓ outside abc the valuation vector is exactly (0,0,−3vℓ(H)). The next table supplies the full H for each row, so it determines all outside valuations without factoring large denominators.

| Triple | Exact prime checks and Frey data |
|---|---|
| Reyssat (1987) | 2: 0→(2,2,2) [6/5/–] · 3: 18→(20,20,20) [20/1/20] · 23: 8→(-20,10,10) [10/1/10] · 109: 0→(2,2,2) [2/1/2] |
| De Weger (1987) | 2: 40→(-84,42,42) [34/1/34] · 3: 2→(4,4,4) [4/1/4] · 5: 10→(12,12,12) [12/1/12] · 7: 4→(6,6,6) [6/1/6] · 11: 2→(4,4,4) [4/1/4] · 23: 0→(-4,2,2) [2/1/2] |
| Browkin-Brzezinski / Nitaj | 2: 58→(60,60,60) [52/1/52] · 3: 24→(-52,26,26) [26/1/26] · 5: 0→(2,2,2) [2/1/2] · 11: 2→(-8,4,4) [4/1/4] · 13: 0→(2,2,2) [2/1/2] · 19: 10→(12,12,12) [12/1/12] · 31: 0→(-4,2,2) [2/1/2] |
| Nitaj (1993a) | 2: 14→(-32,16,16) [8/1/8] · 3: 42→(-88,44,44) [44/1/44] · 5: 6→(-16,8,8) [8/1/8] · 7: 0→(2,2,2) [2/1/2] · 19: 0→(2,2,2) [2/1/2] · 29: 2→(4,4,4) [4/1/4] · 31: 14→(16,16,16) [16/1/16] · 1307: 0→(2,2,2) [2/1/2] |
| Nitaj (1993b) | 2: 14→(-32,16,16) [8/1/8] · 3: 14→(-32,16,16) [16/1/16] · 5: 20→(22,22,22) [22/1/22] · 13: 2→(4,4,4) [4/1/4] · 17: 4→(-12,6,6) [6/1/6] · 283: 0→(2,2,2) [2/1/2] |
| Oesterle / Lehmer | 2: 0→(2,2,2) [6/5/–] · 3: 12→(14,14,14) [14/1/14] · 5: 6→(-16,8,8) [8/1/8] · 7: 0→(-4,2,2) [2/1/2] |
| Classic 1+2400=2401 | 2: 8→(10,10,10) [2/1/2] · 3: 0→(2,2,2) [2/1/2] · 5: 2→(4,4,4) [4/1/4] · 7: 6→(-16,8,8) [8/1/8] |
| Classic 3+125=128 | 2: 12→(-28,14,14) [6/1/6] · 3: 0→(2,2,2) [2/1/2] · 5: 4→(6,6,6) [6/1/6] |
| Classic 1+512=513 | 2: 16→(18,18,18) [10/1/10] · 3: 4→(-12,6,6) [6/1/6] · 19: 0→(-4,2,2) [2/1/2] |
| Classic 1+8=9 | 2: 4→(6,6,6) [10/3/–] · 3: 2→(-8,4,4) [4/1/4] |
| 1+(2^3-1)=2^3 | 2: 4→(-12,6,6) [10/3/–] · 7: 0→(2,2,2) [2/1/2] |
| 1+(2^4-1)=2^4 | 2: 6→(-16,8,8) [0/0/–] · 3: 0→(2,2,2) [2/1/2] · 5: 0→(2,2,2) [2/1/2] |
| 1+(2^6-1)=2^6 | 2: 10→(-24,12,12) [4/1/4] · 3: 2→(4,4,4) [4/1/4] · 7: 0→(2,2,2) [2/1/2] |
| 1+(2^8-1)=2^8 | 2: 14→(-32,16,16) [8/1/8] · 3: 0→(2,2,2) [2/1/2] · 5: 0→(2,2,2) [2/1/2] · 17: 0→(2,2,2) [2/1/2] |
| 1+(2^10-1)=2^10 | 2: 18→(-40,20,20) [12/1/12] · 3: 0→(2,2,2) [2/1/2] · 11: 0→(2,2,2) [2/1/2] · 31: 0→(2,2,2) [2/1/2] |
| 1+(2^12-1)=2^12 | 2: 22→(-48,24,24) [16/1/16] · 3: 2→(4,4,4) [4/1/4] · 5: 0→(2,2,2) [2/1/2] · 7: 0→(2,2,2) [2/1/2] · 13: 0→(2,2,2) [2/1/2] |
| 1+(2^16-1)=2^16 | 2: 30→(-64,32,32) [24/1/24] · 3: 0→(2,2,2) [2/1/2] · 5: 0→(2,2,2) [2/1/2] · 17: 0→(2,2,2) [2/1/2] · 257: 0→(2,2,2) [2/1/2] |
| 1+(2^18-1)=2^18 | 2: 34→(-72,36,36) [28/1/28] · 3: 4→(6,6,6) [6/1/6] · 7: 0→(2,2,2) [2/1/2] · 19: 0→(2,2,2) [2/1/2] · 73: 0→(2,2,2) [2/1/2] |
| 1+(2^20-1)=2^20 | 2: 38→(-80,40,40) [32/1/32] · 3: 0→(2,2,2) [2/1/2] · 5: 2→(4,4,4) [4/1/4] · 11: 0→(2,2,2) [2/1/2] · 31: 0→(2,2,2) [2/1/2] · 41: 0→(2,2,2) [2/1/2] |
| 1+(2^24-1)=2^24 | 2: 46→(-96,48,48) [40/1/40] · 3: 2→(4,4,4) [4/1/4] · 5: 0→(2,2,2) [2/1/2] · 7: 0→(2,2,2) [2/1/2] · 13: 0→(2,2,2) [2/1/2] · 17: 0→(2,2,2) [2/1/2] · 241: 0→(2,2,2) [2/1/2] |
| 1+(2^30-1)=2^30 | 2: 58→(-120,60,60) [52/1/52] · 3: 2→(4,4,4) [4/1/4] · 7: 0→(2,2,2) [2/1/2] · 11: 0→(2,2,2) [2/1/2] · 31: 0→(2,2,2) [2/1/2] · 151: 0→(2,2,2) [2/1/2] · 331: 0→(2,2,2) [2/1/2] |
| 1+(2^36-1)=2^36 | 2: 70→(-144,72,72) [64/1/64] · 3: 4→(6,6,6) [6/1/6] · 5: 0→(2,2,2) [2/1/2] · 7: 0→(2,2,2) [2/1/2] · 13: 0→(2,2,2) [2/1/2] · 19: 0→(2,2,2) [2/1/2] · 37: 0→(2,2,2) [2/1/2] · 73: 0→(2,2,2) [2/1/2] · 109: 0→(2,2,2) [2/1/2] |
| 1+(3^(2^1)-1)=3^(2^1) | 2: 4→(6,6,6) [10/3/–] · 3: 2→(-8,4,4) [4/1/4] |
| 1+(3^(2^2)-1)=3^(2^2) | 2: 6→(8,8,8) [0/0/–] · 3: 6→(-16,8,8) [8/1/8] · 5: 0→(2,2,2) [2/1/2] |
| 1+(3^(2^3)-1)=3^(2^3) | 2: 8→(10,10,10) [2/1/2] · 3: 14→(-32,16,16) [16/1/16] · 5: 0→(2,2,2) [2/1/2] · 41: 0→(2,2,2) [2/1/2] |
| 1+(3^(2^4)-1)=3^(2^4) | 2: 10→(12,12,12) [4/1/4] · 3: 30→(-64,32,32) [32/1/32] · 5: 0→(2,2,2) [2/1/2] · 17: 0→(2,2,2) [2/1/2] · 41: 0→(2,2,2) [2/1/2] · 193: 0→(2,2,2) [2/1/2] |
| 1+(3^(2^5)-1)=3^(2^5) | 2: 12→(14,14,14) [6/1/6] · 3: 62→(-128,64,64) [64/1/64] · 5: 0→(2,2,2) [2/1/2] · 17: 0→(2,2,2) [2/1/2] · 41: 0→(2,2,2) [2/1/2] · 193: 0→(2,2,2) [2/1/2] · 21523361: 0→(2,2,2) [2/1/2] |
| 1+(3^(2^6)-1)=3^(2^6) | 2: 14→(16,16,16) [8/1/8] · 3: 126→(-256,128,128) [128/1/128] · 5: 0→(2,2,2) [2/1/2] · 17: 0→(2,2,2) [2/1/2] · 41: 0→(2,2,2) [2/1/2] · 193: 0→(2,2,2) [2/1/2] · 21523361: 0→(2,2,2) [2/1/2] · 926510094425921: 0→(2,2,2) [2/1/2] |

### Outside denominators and archimedean slack

| Triple | H (outside denominator of J is H³) | S(G) | S(D) | S(J) |
|---|---:|---:|---:|---:|
| Reyssat (1987) | 41426498340967 | -32.13882 | 14.89360 | -32.13882 |
| De Weger (1987) | 2326560768014641 | -36.26775 | 16.80701 | -36.26775 |
| Browkin-Brzezinski / Nitaj | 32480571291474106969 | -46.14906 | 21.38615 | -46.00461 |
| Nitaj (1993a) | 25210135095775761825230969157889 | -74.11242 | 34.34478 | -74.11242 |
| Nitaj (1993b) | 68094732712500080089 | -46.80912 | 21.69203 | -46.80912 |
| Oesterle / Lehmer | 19136251 | -17.18651 | 7.96448 | -17.18616 |
| Classic 1+2400=2401 | 5762401 | -15.95646 | 7.39446 | -15.95584 |
| Classic 3+125=128 | 16009 | -9.94666 | 4.60943 | -9.91193 |
| Classic 1+512=513 | 262657 | -12.79257 | 5.92826 | -12.78964 |
| Classic 1+8=9 | 73 | -4.50431 | 2.08736 | -4.34833 |
| 1+(2^3-1)=2^3 | 57 | -4.26286 | 1.97547 | -4.08911 |
| 1+(2^4-1)=2^4 | 241 | -5.68381 | 2.63396 | -5.59324 |
| 1+(2^6-1)=2^6 | 4033 | -8.52571 | 3.95094 | -8.50246 |
| 1+(2^8-1)=2^8 | 65281 | -11.36761 | 5.26792 | -11.36177 |
| 1+(2^10-1)=2^10 | 1047553 | -14.20952 | 6.58490 | -14.20805 |
| 1+(2^12-1)=2^12 | 16773121 | -17.05142 | 7.90188 | -17.05105 |
| 1+(2^16-1)=2^16 | 4294901761 | -22.73523 | 10.53584 | -22.73520 |
| 1+(2^18-1)=2^18 | 68719214593 | -25.57713 | 11.85282 | -25.57713 |
| 1+(2^20-1)=2^20 | 1099510579201 | -28.41903 | 13.16980 | -28.41903 |
| 1+(2^24-1)=2^24 | 281474959933441 | -34.10284 | 15.80376 | -34.10284 |
| 1+(2^30-1)=2^30 | 1152921503533105153 | -42.62855 | 19.75469 | -42.62855 |
| 1+(2^36-1)=2^36 | 4722366482800925736961 | -51.15426 | 23.70563 | -51.15426 |
| 1+(3^(2^1)-1)=3^(2^1) | 73 | -4.50431 | 2.08736 | -4.34833 |
| 1+(3^(2^2)-1)=3^(2^2) | 6481 | -9.00862 | 4.17473 | -8.99022 |
| 1+(3^(2^3)-1)=3^(2^3) | 43040161 | -18.01724 | 8.34945 | -18.01701 |
| 1+(3^(2^4)-1)=3^(2^4) | 1853020145805121 | -36.03448 | 16.69891 | -36.03448 |
| 1+(3^(2^5)-1)=3^(2^5) | 3433683820292510631637660237441 | -72.06897 | 33.39781 | -72.06897 |
| 1+(3^(2^6)-1)=3^(2^6) | 11790184577738583171520872861409084981857919079791183260007681 | -144.13793 | 66.79563 | -144.13793 |

### Mersenne stress test for fixed weight 2

Here a = 1, c = 2ᵏ. The sample checks the following exact identities, which also give the asymptotic slopes. S(G) = −(2+ε)log c, S(D) = (1−ε)log c, and S(J) = (1−ε)log c − (3/2)log(c²−c+1). Thus the signed slopes in log c tend to −2.05, +0.95, −2.05, respectively. K1c tests unbounded *positive* slack.

| k | log c | S(G) | S(D) | S(J) |
|---:|---:|---:|---:|---:|
| 4 | 2.77259 | -5.68381 | 2.63396 | -5.59324 |
| 6 | 4.15888 | -8.52571 | 3.95094 | -8.50246 |
| 8 | 5.54518 | -11.36761 | 5.26792 | -11.36177 |
| 10 | 6.93147 | -14.20952 | 6.58490 | -14.20805 |
| 12 | 8.31777 | -17.05142 | 7.90188 | -17.05105 |
| 14 | 9.70406 | -19.89332 | 9.21886 | -19.89323 |
| 16 | 11.09035 | -22.73523 | 10.53584 | -22.73520 |
| 18 | 12.47665 | -25.57713 | 11.85282 | -25.57713 |
| 20 | 13.86294 | -28.41903 | 13.16980 | -28.41903 |
| 22 | 15.24924 | -31.26094 | 14.48678 | -31.26094 |
| 24 | 16.63553 | -34.10284 | 15.80376 | -34.10284 |
| 26 | 18.02183 | -36.94474 | 17.12074 | -36.94474 |
| 28 | 19.40812 | -39.78665 | 18.43772 | -39.78665 |
| 30 | 20.79442 | -42.62855 | 19.75469 | -42.62855 |
| 32 | 22.18071 | -45.47046 | 21.07167 | -45.47046 |
| 34 | 23.56700 | -48.31236 | 22.38865 | -48.31236 |
| 36 | 24.95330 | -51.15426 | 23.70563 | -51.15426 |
| 38 | 26.33959 | -53.99617 | 25.02261 | -53.99617 |
| 40 | 27.72589 | -56.83807 | 26.33959 | -56.83807 |
| 42 | 29.11218 | -59.67997 | 27.65657 | -59.67997 |
| 44 | 30.49848 | -62.52188 | 28.97355 | -62.52188 |
| 46 | 31.88477 | -65.36378 | 30.29053 | -65.36378 |
| 48 | 33.27106 | -68.20568 | 31.60751 | -68.20568 |
| 50 | 34.65736 | -71.04759 | 32.92449 | -71.04759 |
| 52 | 36.04365 | -73.88949 | 34.24147 | -73.88949 |
| 54 | 37.42995 | -76.73139 | 35.55845 | -76.73139 |
| 56 | 38.81624 | -79.57330 | 36.87543 | -79.57330 |
| 58 | 40.20254 | -82.41520 | 38.19241 | -82.41520 |
| 60 | 41.58883 | -85.25710 | 39.50939 | -85.25710 |

### Candidate verdicts

Failure counts for C1-p use all 137 (triple, prime) pairs. C1-int and C1-∞ counts use the 28 triples. The refactoring was checked at all 130 multiplicative places; at the other places the rational discriminant gives its valuation directly.

| Element | K1b / C1-p failures | C1-int failures | C1-∞ failures at K=1 | K1c | K-SS | Verdict |
|---|---:|---:|---:|---|---|---|
| G, evaluation Gram | 37 | 0 | 0 | PASS | PASS | KILL at every p dividing c |
| D, raw Frey discriminant/16 | 0 | 0 | 28 | KILL | PASS | KILL, no fixed K absorbs the positive slope |
| J, S₃-invariant | 0 | 28 | 0 | PASS | PASS | KILL at every prime dividing H |

For a small example in the harness, 1+8=9 gives v₃(G)=−8 against a target of 2, and H=73 gives v₇₃(J)=−3 outside abc. These objections persist for every positive weight. For D the family v₂(D)=2k forces w ≤ 2 in the limit if C1-p is to hold. Its slack divided by log c then tends to 4/w−1−ε ≥ 0.95. Thus retuning a single fixed weight cannot rescue D. All three satisfy K-SS structurally because the computations embed a single rational element with a fixed normalization into each completion. **No tested construction passes all gates.** This result concerns the three displayed global elements.

## Reproduction

Run `python3 Research/falsify_harness.py` for the harness assertions. From the repository root, `python3 Research/gate_b1_abc.py | cmp - Research/GATE_B1_ABC_RESULTS.md` checks the full report byte for byte. Both scripts run offline.
