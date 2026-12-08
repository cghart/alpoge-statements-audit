# Gate G2 · Dihedral ERH at discriminant 229

**K3a — GO under the stated kill rule.** The readable edition has 125/306 (40.85%) arithmetically specialized `New` files. The compact edition has 96/219 (43.84%). A residue-class action or its consequences occur in 106/306 (34.64%) and 82/219 (37.44%). The narrower count with a witness for the large-order or sparse-set construction is 21/306 (6.86%) and 17/219 (7.76%). The group of all infinite places in this construction is abelian and **noncyclic**. More importantly for the second part of K3a, a uniform odd-Selmer replacement for nonabelian-over-ℚ stage fields is already stated in the literature. [Axiom Math, §4.5, Proposition 4.9](https://hexagonmath.org/pdf/2611.01389v1#page=35)

**K3b — GO.** The independently computed local polynomials agree for 95/95 primes through 500. At 229, the coefficient is **1**. The asymmetric functional-equation checks agree to at least 43 relative decimal digits at the three off-axis test points. The cubic regulator predicts the computed value of $L(1,\psi)$ to working precision. Eight critical-line crossings and the sampled contour count agree through height 11.125. The Riesz tests include ramified prime powers and independently evaluated constants for eight CM twists.

**Overall G2 — GO for Candidate 3 under the Stage A decision rule. DEFER a direct port of the pinned Dirichlet proof.** The existing conditional Lean development has an endpoint for this precise character class. The remaining decision for a kernel-only project is how to discharge its three literature axioms. Neither the file counts nor the numerical tests discharge them. The deliverable here is the gate evaluation. [External theorem statements](https://raw.githubusercontent.com/AxiomMath/erh-totally-real/main/main.lean) · [Dependencies of the external deduction](https://github.com/AxiomMath/erh-totally-real)

## K3a · What the census measures

The source is the clean checkout at `/home/user/alpoge-statements/Research/sources/grh-lean`, revision `72fead102f663d5c7a407964a13dc0cf9d977207`. The inventory covers both entire `src/New` and `src/Lib` trees, both `src/Main.lean`, both `src/Statements.lean`, and both edition-root `Challenge.lean` files. The latter are comparator templates with placeholders. The editions are separate implementations of substantially the same argument. The K3a denominator is the number of physical `New` modules in each edition. The combined inventory answers the file-ownership question and counts both editions.

A Python inventory in `/tmp` read each Lean source, recorded physical lines, direct imports and declaration identifiers, and searched proof bodies with comments excluded. The classification follows the arithmetic hypotheses, specialized interfaces, and identifiable calls. Pivotal definitions and proof chains were checked against their source text. The classifications are a source review. Unqualified references, typeclass resolution and tactics limit how completely a lexical chain can recover elaborated proof dependencies. The per-file decisions and paths are published below so that a different porting assumption can be recounted.

| Class | Unit of judgment |
|---|---|
| A | The result can be reused with its stated general field, group, combinatorial, local or analytic hypotheses, or a trivial change of type. Constructing its inputs over a new tower can require substantial work. |
| B-direct | An exported construction or substantive proof step uses a concrete rational Dirichlet character, imaginary-quadratic CM arithmetic, cyclotomic field/quotient, specialized partner action, or the analogous abelian-only input. |
| B-trans | A declaration consumes the specialized construction or a data type that already fixes that arithmetic. Reuse requires replacing that input or factoring it out. Individual local lemmas can survive. |
| Tower witness | A separate flag for a large-order subgroup, order divisibility, the spacing obtained from it, or a traced consumer. The flag on a mixed file applies to at least one declaration. |

A file gets one primary classification. A general theorem in a file with an essential specialized construction still contributes its physical lines to the file's primary class. Importing such a file alone does not propagate its classification. Counts of lines measure the size of the corresponding files, including comments and blanks. They are not estimates of lines to rewrite.

### Infinite places, partner pairing and the K3a denominator

In the readable edition, `New/Reduction/Data/FieldsAndPlaces.lean:64–72,110,282` gives $18480\mid q_0$, $q_1=q_0\,\mathrm{towerDeg}(s)$ and $\Phi\simeq(\mathbb Z/q_1)^\times$. There is a surjection to $(\mathbb Z/16)^\times$, of order eight and exponent four. Thus $\Phi$ cannot be cyclic. In `New/Reduction/Data/Existence.lean:119,167–186`, one element has projected order $2^s$. Powers of this element index Behrend's progression-free exponents. The theorem produces many places in the $-1$ fiber with the required three-term exclusion. Compact `New/Data/DataExist.lean` constructs the corresponding thick set. [Readable construction](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Existence.lean#L167)

There are three different dependencies here. Multiplication by the class of $-p^e$ identifies a partner in `ThetaProducts`; the congruence-fiber count in `New/Reduction/PrimeSums.lean:89–135` uses the group law and the map to residues; sparse arcs and certain exceptional primes need a quantitative order bound. The first two can make a file B even when it has no tower witness. Conversely, a module working with an abstract finite Frobenius cycle can retain its proof in a nonabelian ambient group. The intermediate prevalence estimate is given below. Replacing the action requires supplying the new orbit map, its fibers and the size/spacing estimates where consumed.

| New-module dependency measured | Readable (306 files) | Compact (219 files) |
|---|---:|---:|
| High-order tower subgroup or the spacing it supplies | 21 (6.86%) | 17 (7.76%) |
| Transported Φ action or the preceding tower witness | 106 (34.64%) | 82 (37.44%) |
| Any of the arithmetic specializations in class B | 125 (40.85%) | 96 (43.84%) |

The action-inclusive measure crosses 30% on both layouts. It includes a witnessed unit-group coordinate or Frobenius labeling, place permutation, cardinality from the coordinate equivalence, or a consumer of these results. For example, the `NearPairs` and `ThickSpacing` arguments use the sparse-set restriction directly. The arithmetic `ThetaProducts` files and the two-scale residue counts use the transported action without that restriction. The action and tower columns are nested.

A broad count of all B files exceeds 30% in both editions. Counting only modules with a witnessed cyclic-order dependency falls below it in both. The source audit supplies lower bounds on witnessed uses, rather than a machine-checked minimal dependency graph. In particular, tagging every file downstream of an import of admissible tower data would charge generic subproofs for an assumption they never invoke. Even if the broader count is chosen, the second conjunct of the proposed kill criterion fails on the literature evidence below.

### OddSha and its replacement

The readable theorem is `New.exists_length_shaOdd_le` in `grh/src/Lib/Cyclotomic/OddSha.lean:645`. The compact counterpart is `grh-compact/src/Lib/Cyclotomic/OddSha/OddShaBound.lean:69`. Both require the image of the CM field $E$ in the fixed algebraic closure to lie in $\mathbb Q(\mu_N)$. Given $N>0$ and $t\ge0$, they supply **one** integer
$$
0<X\le 2^{4(N+t+3)^{27}}h_E,\qquad
\operatorname{length}_{\mathcal O}\mathrm{shaOdd}(\ell,E,\mathcal O,e,n)\le v_{\mathcal O}(X)
$$
for every prime $\ell$ (including 2), every allowed $\ell$-adic coefficient ring with enough roots of unity for the exponent of $(\mathbb Z/N)^\times$, every $0\le e<t$ and every depth $n$. The valuation is normalized on a uniformizer of $\mathcal O$. For $e=0$ the module consists of everywhere-unramified homomorphisms. For $e>0$ these are locally constant Tate-twisted cocycles with coefficients $\mathcal O/\ell^n(-e)$, unramified away from $\ell$, vanishing on the local cyclotomic kernels at $\ell$, and odd under conjugation. The source calls this a model of the odd part of Sha. It proves a length bound and makes no identification with the entire cohomological Tate–Shafarevich group. [Readable theorem and proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cyclotomic/OddSha.lean#L645) · [Compact theorem](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Cyclotomic/OddSha/OddShaBound.lean#L69)

For positive $e$, the cyclotomic containment gives access to Dirichlet-character components over $G_{\mathbb Q}$. The Voronoi estimate bounds denominators of twisted Stickelberger sums. A Jacobi-sum family supplies norm and local valuation relations, the Kolyvagin derivatives give reciprocity between Frobenius and inertia, and the resulting annihilators and detecting sets bound the module length. For small primes the detecting-set estimate uses ray classes. The prime-independent product also contains $h_E$ for $e=0$. The argument needs an abelian extension of ℚ. Composite $N$ need not have cyclic unit group. Bare $\mathbb Q(\sqrt{229},\sqrt{-d})$ is biquadratic, so the cyclotomic containment **does** hold there. It fails for a field containing the $S_3$ normal closure, and for the genuinely non-Galois quartic CM examples below. The theorem on the biquadratic field alone does not construct the $\psi$-component of the proposed proof.

In the full proof, `New/Congruences/FirstOrder/TraceRelations.lean:75–94` applies the theorem with `D.algebraMap_mem_cycloField`, defines `oddClassBound` and bounds the odd cocycles at sufficiently large coefficient rings. `TateTwistCocycles.lean` and the first-order relations use these lengths in the denominator cost. `New/Congruences/FitTwistsExist.lean:158,198,517` sums $v_\ell(X)\log\ell$, budgets it by $\log X$, and constructs the regular family. In compact `New/Selmer/RibetElement.lean:37,135` and `New/Selmer/FitTwistsExist.lean:47`, the calls are explicit. A bound for one residual prime, or mere finiteness at each prime, cannot be substituted in this sum. [Readable downstream use](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FitTwistsExist.lean#L153)

**Literature verdict.** The pinned tree supplies the cyclotomic version. Axiom Math's preprint, Proposition 4.9, supplies the corresponding one-integer estimate for its CM stage fields above a totally real base $k$, including fields nonabelian over ℚ. It gives $\log X\le(q_1(j)d+t'+3)^{C(k)}$, simultaneously for all $\ell$, $e<t'$ and depths, eventually in the coefficient rings for each $\ell$. It uses abelian CM layers over $E^+$, Brumer–Stark at odd primes and at 2, and Deligne–Ribet congruences to pass to the required twists. This is an analogue with the quantifiers needed by the denominator budget. Its constants, stage fields and coefficient-ring hypothesis differ from the pinned theorem. It bounds Tate-twisted odd classes used for the periods, without postulating a bound for every possible Hecke-character Selmer representation. [Proposition 4.9 and its precise quantifiers](https://hexagonmath.org/pdf/2611.01389v1#page=35) · [Dasgupta–Kakde](https://arxiv.org/abs/2010.00657) · [Dasgupta–Kakde–Silliman–Wang](https://arxiv.org/abs/2310.16399)

Jaswal's independent preprint gives another explicit comparison. Theorem 7.3 treats positive twists for CM fields with $[E^+:\mathbb Q]\ge2$, separates odd primes from 2, and Corollary 7.6 packages the bounds into one integer of controlled size on the paper's own discriminant-148 tower. The latter tower estimate requires its own field hypotheses. The Axiom Math endpoint `LiteratureERH.totallyReal_uniformSign` covers the present unramified, totally even $\psi$ and its totally odd quadratic CM twists. Their public deduction takes averaged Colmez and the two Brumer–Stark inputs as axioms. This gate checked those statements and the preprint hypotheses by source inspection. It did not replay the external formalization. [Jaswal, §7](https://manvirjaswal.github.io/papers/rh-dedekind-cubic/jaswal-rh-dedekind-cubic.pdf#page=18) · [External Lean endpoint and assumptions](https://github.com/AxiomMath/erh-totally-real)

### Census totals

Each class cell gives **files (% of files) · physical LOC (% of LOC)** within that row. “All B” combines the two B classes. “Tower” overlaps the primary classes. Each directory subtotal includes all descendants. The first table includes the edition-level and source-root totals so that the six entry files are accounted for at the correct level.

| Directory | Files | LOC | A | B-direct | B-trans | All B | Φ action | Tower |
|---|---:|---:|---|---|---|---|---|---|
| `.` | 1599 | 589991 | 1281 (80.1%) · 466104 (79.0%) | 190 (11.9%) · 74305 (12.6%) | 128 (8.0%) · 49582 (8.4%) | 318 (19.9%) · 123887 (21.0%) | 190 (11.9%) · 78756 (13.3%) | 40 (2.5%) · 15899 (2.7%) |
| `grh` | 804 | 477144 | 627 (78.0%) · 374498 (78.5%) | 108 (13.4%) · 60930 (12.8%) | 69 (8.6%) · 41716 (8.7%) | 177 (22.0%) · 102646 (21.5%) | 107 (13.3%) · 65906 (13.8%) | 22 (2.7%) · 13057 (2.7%) |
| `grh/src` | 803 | 477124 | 627 (78.1%) · 374498 (78.5%) | 107 (13.3%) · 60910 (12.8%) | 69 (8.6%) · 41716 (8.7%) | 176 (21.9%) · 102626 (21.5%) | 107 (13.3%) · 65906 (13.8%) | 22 (2.7%) · 13057 (2.7%) |
| `grh/src/New` | 306 | 191998 | 181 (59.2%) · 117289 (61.1%) | 61 (19.9%) · 35779 (18.6%) | 64 (20.9%) · 38930 (20.3%) | 125 (40.8%) · 74709 (38.9%) | 106 (34.6%) · 65884 (34.3%) | 21 (6.9%) · 13035 (6.8%) |
| `grh/src/Lib` | 495 | 285088 | 446 (90.1%) · 257209 (90.2%) | 44 (8.9%) · 25093 (8.8%) | 5 (1.0%) · 2786 (1.0%) | 49 (9.9%) · 27879 (9.8%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact` | 795 | 112847 | 654 (82.3%) · 91606 (81.2%) | 82 (10.3%) · 13375 (11.9%) | 59 (7.4%) · 7866 (7.0%) | 141 (17.7%) · 21241 (18.8%) | 83 (10.4%) · 12850 (11.4%) | 18 (2.3%) · 2842 (2.5%) |
| `grh-compact/src` | 794 | 112827 | 654 (82.4%) · 91606 (81.2%) | 81 (10.2%) · 13355 (11.8%) | 59 (7.4%) · 7866 (7.0%) | 140 (17.6%) · 21221 (18.8%) | 83 (10.5%) · 12850 (11.4%) | 18 (2.3%) · 2842 (2.5%) |
| `grh-compact/src/New` | 219 | 34948 | 123 (56.2%) · 20762 (59.4%) | 42 (19.2%) · 6881 (19.7%) | 54 (24.7%) · 7305 (20.9%) | 96 (43.8%) · 14186 (40.6%) | 82 (37.4%) · 12837 (36.7%) | 17 (7.8%) · 2829 (8.1%) |
| `grh-compact/src/Lib` | 573 | 77850 | 531 (92.7%) · 70844 (91.0%) | 37 (6.5%) · 6445 (8.3%) | 5 (0.9%) · 561 (0.7%) | 42 (7.3%) · 7006 (9.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |

The complete recursive directory and module tables follow the numerics. An A example is `Lib/ClassField/HeckeL/EulerProduct.lean`, whose arguments already include a number field and its finite prime ideals. The rational twist zero-density theorem in `Lib/Analytic/QuadraticTwist.lean` needs a new arithmetic input over $K$. Generic `Filling` takes a CM field, level, different and chosen Bessel data; the `FillingData` constructor for the chosen tower is specialized. `Lib/General/LinearAlgebra/PartnerAlgebra.lean` pairs matrix blocks and has no arithmetic Frobenius partner condition. Readable `Lib/Analytic/Landau.lean` contains a reusable one-sided transform theorem. Compact `Lib/Analytic/Landau/PolarLandau.lean` also exports a rational Dirichlet twist and has the mixed-file B classification.

## K3b · Construction and interpretation

Write $w=(1+\sqrt{229})/2$. Then $w^2=w+57$ and $N(x+yw)=x^2+xy-57y^2$. The unit $\epsilon=7+w$ has norm $-1$. For a unit $1<u<\epsilon$, the integer $y=(u-u')/\sqrt{229}$ would satisfy $0<y\le (u+u^{-1})/\sqrt{229}<1$. Thus $\epsilon$ is fundamental. Its signature and that of $-1$ generate all sign patterns, so narrow and ordinary ideal classes agree.

The code enumerates primitive reduced indefinite forms in the positive-leading-coefficient continued-fraction convention, $a>0$, $|\sqrt D-2a|<b<\sqrt D$, $c=(b^2-D)/(4a)$. One complete quotient step has $b'=2a\lfloor(\sqrt D+b)/(2a)\rfloor-b$ and $a'=(D-b'^2)/(4a)$. The resulting seven states partition into the three cycles printed below. With $[a,b,c]\mapsto(a,(-b+\sqrt D)/2)$, the representatives are $\mathcal O_K$, $P=(3,w)$ and $\bar P=(3,w-1)$. There is no element of norm $+3$ after balancing by the fundamental unit; $(15+2w)=P^3$ has norm 27. This constructs $\psi(P)=\omega$, $\psi(\bar P)=\omega^2$ for $\omega=e^{2\pi i/3}$. The finite real-quadratic log-sine formula gives a separate numerical class-number check.

For a split prime ideal $I=(p,w-r)$, principal membership is tested by solving $u^2=4m+229y^2$, $x=(u-y)/2$, for $m=p$ or $3p$ and testing $x+yr\equiv0\pmod p$. For $m=3p$ the congruence modulo $P$ or $\bar P$ distinguishes the inverse class. A totally positive generator can be moved by a power of $\epsilon^2$ so its first embedding divided by $\sqrt m$ is between $1/\epsilon$ and $\epsilon$. Hence $|y|\le15\sqrt{m/229}<\sqrt m$, giving an exhaustive finite search. The primes over 3 are assigned by construction. An inert rational prime generates its prime ideal of norm $p^2$. At 229 the unique prime ideal has square principal and therefore has trivial class in $C_3$.

The polynomial has no rational root, has three real roots and squarefree discriminant 229, so $\mathbb Z[\theta]=\mathcal O_F$ for a root $\theta$. Its normal closure has quadratic resolvent $K$. The transposition inertia at 229 intersects $A_3$ trivially; all infinite places are real. The relative cyclic cubic closure over $K$ is unramified and realizes its class group. The permutation representation on the three roots splits as $1\oplus\operatorname{Ind}_{G_K}^{G_{\mathbb Q}}\psi$, giving $\zeta_F=\zeta L_K(\psi)$. This is a degree-one Hecke character over $K$ and a degree-two Artin function over ℚ. [Field and Artin data](https://www.lmfdb.org/NumberField/3.3.229.1)

For $T=p^{-s}$ the three unramified Hecke denominators are $(1-T)^2$, $1-T^2$, $1+T+T^2$. When $p=229$ the cubic factorization has two distinct degree-one primes, one of ramification index two. Each contributes once to $\zeta_F$, giving $(1-T)^{-2}$ there and $(1-T)^{-1}$ for $L_K(\psi)$. **The prescribed value $a_{229}=0$ is inconsistent with both Euler products.** The harness factors the cubic independently by finding its roots, dividing them out with multiplicity, and retaining any irreducible quadratic or cubic. It tests polynomial equality, including the determinant term. From $1-a_pT+\delta_pT^2$ it computes $a_{p^k}=a_p a_{p^{k-1}}-\delta_p a_{p^{k-2}}$ and multiplies across primes entirely in the integers.

### Analytic normalization and precision

Both real characters at infinity are even. The quotient of completed Dedekind zeta functions has conductor 229 and sign $+1$. Conjugating ideals identifies the coefficients of $\psi$ with those of $\bar\psi$. Put $C(s)=(\sqrt{229}/\pi)^s\Gamma(s/2)^2$. The Mellin transform of $2K_0(2xt)$ against $t^{s-1}dt$ is $\tfrac12 x^{-s}\Gamma(s/2)^2$. Thus the kernel for $\Lambda=C L$ needs a factor of **four**:
$$
H(t)=4\sum_{n\ge1}a_n K_0(2\pi n t/\sqrt{229}),\quad
J(s,b)=\int_b^\infty H(t)t^s\,dt/t,\quad
\Lambda_b(s)=J(s,b)+J(1-s,1/b).
$$
The split formula uses $H(t)=H(1/t)/t$. The script tests that identity on the coefficients, compares $b=1$ and $1.7$ at the same point and at reflected points, and evaluates a separate absolutely convergent Dirichlet series at $16+2i$. A wrong sign or coefficients can fail these tests even when the symmetric split reflects identically. The Dirichlet tail bound uses $|a_n|\le d(n)\le2\sqrt n$. [NIST Mellin transform](https://dlmf.nist.gov/10.43.E19) · [Bessel integral](https://dlmf.nist.gov/10.32.E9)

The computation uses 50 decimal digits, four 40-node Gauss–Legendre panels in $\log t$ ending at 6, and the integral $K_0(x)=\int_0^\infty e^{-x\cosh v}\,dv$ with mesh $1/14$. Terms with exponential argument above 138 are discarded; Horner summation uses binary fixed point with eight extra bits. It repeats a sample at 32 nodes, mesh $1/12$ and cutoff 125, and checks the kernel against direct `mpmath.besselk`. The tail decreases exponentially since $K_0(x)\le e^{-x}\sqrt{\pi/(2x)}$. The printed residuals measure numerical agreement.

The cubic Minkowski bound is $2\sqrt{229}/9<4$. There is no norm-3 prime, and the sole prime of norm 2 is principal since $|N(1+\theta)|=2$, so $h_F=1$. The fundamental units for this defining polynomial are $\theta$ and $\theta+2$. The script calculates $R_F$ as the absolute two-by-two determinant of their logarithmic absolute values under two real embeddings, independently of the Hecke series. The totally real class-number residue $2^3 h_F R_F/(2\sqrt{229})$ equals $L_K(1,\psi)$. [LMFDB units, class number and regulator](https://www.lmfdb.org/NumberField/3.3.229.1)

The zero table uses $Z(t)=\Lambda(1/2+it)/|C(1/2+it)|$, which has the same sign as the real completed function. Each sign-changing bracket is refined, printed at 34 significant digits, and checked at its rounded center with the asymmetric split. Two boundary meshes on $[-1,2]+i[0,11.125]$ give a numerical argument-principle count for the entire completion. This tests for skipped crossings or off-line zeros throughout that rectangle. The mesh phases and residuals are reported so the numerical completeness claim can be assessed; the contour has no interval certificate.

### Riesz sums and independent constants

Readable `New/Reduction/Zeros/PrimeError.lean:45–68` supplies $\Lambda(n)(1-\chi_d(n))$ in the residue class, subtracts $\log y/\varphi(q_0)$, and includes the $-1/\varphi(q_0)$ term in the constant. `PrimeSums.lean:135,177` recovers a combination of two scales. `Zeros/Criterion.lean:37` assumes a one-sided eventual bound for every admissible prime $d$ in a congruence class with $8\mid q_0$. Here we take the unrestricted ideal sum (the $q=1$ analogue) and also insert $\operatorname{Re}\psi$. These changes give a signed numerical diagnostic. The one-sided positivity and twist-density conclusions of the Lean theorem require additional arguments. [Remainder definition](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Zeros/PrimeError.lean#L45) · [One-sided criterion](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Zeros/Criterion.lean#L37)

With $q=N\mathfrak p$, the tested quantity is
$$
S_\psi(y)=\sum_{q^j\le y}\log q\,\operatorname{Re}(\psi(\mathfrak p)^j)
   (1-\chi(\mathfrak p)^j)(q^{-j}-y^{-1}),
\qquad C_\psi=\operatorname{Re}\left(\frac{L'_K}{L_K}(1,\psi\chi)-\frac{L'_K}{L_K}(1,\psi)\right).
$$
Here the real part is taken **after** exponentiating the character. Ramified primes have $\chi(\mathfrak p)=0$. Split primes contribute zero, and at inert primes only odd powers contribute. $R_\psi=S_\psi-C_\psi$ has no logarithmic main term because $\psi$ and $\psi\chi$ are nontrivial. Taking the real part of the logarithmic derivative matters for non-rational twists.

For $M=K,F$, $S_M$ is the same prime-ideal sum with class-character weight 1 over $M$. Write $\gamma_M$ for the constant term of $\zeta'_M/\zeta_M(s)+1/(s-1)$ at 1. Then $R_M=S_M-\log y-C_M$ with $C_M=L'_M/L_M(1,\chi_M)-\gamma_M-1$. The $-1$ comes from the expansion of the Riesz kernel $y^z/[z(z+1)]$ against the pole at $z=0$. For rational $-d$ the character at a prime of residue degree $f$ is $(p/d)^f$. The script factors the cubic to compute the full $F$ weights and verifies, at every norm through 10000, the independent coefficient identity underlying $S_F=S_{\mathbb Q}+S_\psi$. It uses $\gamma_K=\gamma+L'(1,\chi_{229})/L(1,\chi_{229})$ and $C_F=C_\psi+L'(1,\chi_{-d})/L(1,\chi_{-d})-\gamma-1$.

For $\alpha=w-11$ and $4w-35$, both real embeddings are negative, the norms are the split primes 53 and 173, and the principal ideals ramify on only one side of the split pair. Their conjugate squareclasses therefore differ. Neither twist descends from ℚ. Since the $S_3$ normal closure $FK/K$ is unramified, the unequal valuations above these primes persist after passage to $FK$ and are exchanged by $\operatorname{Gal}(FK/F)$. There is no corresponding quadratic twist over $F$ with this base change. Dashes in the $F$ columns record that obstruction. For odd $p$ the script evaluates the quadratic symbol of $\alpha$ in the actual residue field. For residue degree two it uses the finite-field norm. All eight radicands are unit squares **modulo 4** at the dyadic place, so their conductor is prime to 2. The code solves $T^2-\beta T+(\beta^2-\alpha)/4$ in $\mathbb F_4$ for a lift $\beta^2\equiv\alpha\pmod4$, determining the dyadic character without treating 2 as an odd prime.

The constants use a separate, double-precision Mellin computation of $L'/L(1)$. For a totally odd degree-two twist the conductor is $229\,N\mathfrak f$, the kernel is proportional to $\sum b_n x_nK_0(2x_n)$ with $x_n=\pi nt/\sqrt{229\,N\mathfrak f}$ and the dual coefficients are conjugated. The logarithmic derivative is independent of the kernel's overall constant. The degree-one factors use the Gaussian theta kernel. The sign/phase is inferred at $t=1.31$, checked for unit modulus and checked again at $1.57$. Differentiating the split integrals introduces $\log t$ and a minus sign on the reflected leg. No constant is fitted to prime-sum data. “Split check¹” gives the larger of the split-point changes ($1$ versus $1.27$) and the phase/inversion discrepancies for the two degree-two twisted characters.

The last table checks **every integer** $250\le y\le10000$; the preceding table shows five cutoffs in detail. The largest $\sqrt y\,|R_\psi|$ on this grid is 5.91379, for $-43$ at $y=911$. For $-19$ the maximum occurs at the final cutoff. This finite range is compatible with critical-line scaling and shows substantial twist-dependent oscillation. An asymptotic $O(y^{-1/2})$ estimate, or a uniform one-sided bound on an infinite twist family, cannot be established by a finite grid.

## K3b · Reproducible numerical output

Run `python3 Research/gate_b2_s3_erh.py` using Python 3.10+, mpmath, NumPy and SymPy. The numerical calculation needs no database, network or source checkout. Alongside this report and the pinned checkout it also verifies every module path, physical LOC and directory subtotal. Use `--census` to print the recalculated subtotals alone.

### Arithmetic invariants

| ideal representative | ψ | reduced forms [a,b,c] in its cycle |
|---|---|---|
| O_K | 1 | (1, 15, -1) |
| (3,w) | ω | (3, 11, -9), (5, 13, -3), (9, 7, -5) |
| (3,w−1) | ω² | (3, 13, -5), (9, 11, -3), (5, 7, -9) |

ε = 7+w, N(ε) = −1. The norm of 15+2w is 27.
Exact a₁ through a₂₄: 1, 0, -1, 1, -1, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 1, -1, 0, -1, -1, 0, 0, 0, 0

### Local Euler factors

| factor degrees | a_p | primes checked | p |
|---|---:|---:|---|
| 1+1+1 | 2 | 12 | 37, 53, 173, 193, 241, 347, 359, 383, 439, 443, 449, 461 |
| 1+2 | 0 | 48 | 2, 7, 13, 23, 29, 31, 41, 47, 59, 67, 73, 79, 89, 101, 107, 109, 113, 127, 131, 137, 139, 157, 163, 179, 191, 197, 199, 211, 223, 227, 239, 251, 257, 263, 269, 281, 283, 313, 317, 331, 349, 353, 379, 389, 419, 479, 487, 499 |
| 3 | -1 | 34 | 3, 5, 11, 17, 19, 43, 61, 71, 83, 97, 103, 149, 151, 167, 181, 233, 271, 277, 293, 307, 311, 337, 367, 373, 397, 401, 409, 421, 431, 433, 457, 463, 467, 491 |
| ramified 1²+1 | 1 | 1 | 229 |

At 229 the monic linear factors (constant, leading) are ((171, 1), (29, 1), (29, 1)).


### Completed functional equation

| s | Λ(s), split 1 | absolute difference vs. Λ(1−s), split 1.7 | relative difference | same-s relative split difference |
|---|---|---:|---:|---:|
| 0.17+0.71i | (7.021458194480935813393114577072 - 1.457836060284777192789267233676j) | 9.134e-50 | 1.274e-50 | 3.563e-50 |
| 0.71+3.25i | (-0.1668617377477371282802551239495 - 0.02865882765708853247987703307897j) | 8.887e-48 | 5.249e-47 | 1.853e-47 |
| 1.2+5.1i | (0.0003932903461235595025960293657228 + 0.01636325548495650492141043646497j) | 9.044e-46 | 5.526e-44 | 4.013e-45 |

Max relative theta-inversion error at t=1.25, 1.7, 2: 1.36e-51.
Direct mpmath.besselk sum at t=3, n≤96: relative discrepancy 0.0.
Direct L(16+2i) through n=1000 vs. reflected split: absolute error 4.446e-34, direct-series tail bound 4.362e-45.

R_F = 2.35545459084456450651274095536766170356; L(1) = 0.622611282462968497108231227320919613306; |L(1) − 4R_F/√229| = 1.069e-50.
Quadratic class-number cross-check from the finite log-sine sum: h_K = 3.0.
Relative imaginary part of asymmetric Λ(½+it), maximum over t=1,4,8,11: 9.31e-35.

### Positive critical-line zeros

| ordinate (rounded) | Z(t−10⁻¹⁰) | Z(t+10⁻¹⁰) | abs L(½+it), split 1.7 at rounded t |
|---:|---:|---:|---:|
| 2.614123450212663743230495810317453 | 4.0872e-10 | -4.0872e-10 | 1.56e-33 |
| 4.294614562522648427225598104946247 | -5.16e-10 | 5.16e-10 | 1.855e-33 |
| 5.628187614051094886552353737103606 | 4.1813e-10 | -4.1813e-10 | 6.586e-34 |
| 6.581842257531846494192890054058614 | -3.9257e-10 | 3.9257e-10 | 4.155e-34 |
| 7.581204277150526022503194014757163 | 5.0514e-10 | -5.0514e-10 | 1.75e-33 |
| 8.528305526393594437996343711788761 | -8.5572e-10 | 8.5572e-10 | 4.059e-33 |
| 10.28491487460053379618174041810404 | 5.825e-10 | -5.825e-10 | 2.421e-32 |
| 11.01832128183280679619842080549544 | -2.5743e-10 | 2.5743e-10 | 7.766e-33 |

Scan mesh 1/8 from t=0 through 11.125. Relative refinement change at s=0.37+4.5i: 4.836e-37.
Rectangle winding on 226 boundary segments: 8.0; largest observed phase increment 0.4515 radians.
Rectangle winding on 452 boundary segments: 8.0; largest observed phase increment 0.3212 radians.

### Inert-prime Riesz sums

| α | N(f) | Cψ | CK | CF | split check¹ |
|---|---:|---:|---:|---:|---:|
| −3 | 9 | -1.68099189 | -1.26336281 | -2.88992594 | 8.9e-16 |
| −7 | 49 | -1.99153784 | -0.91385754 | -3.55311781 | 1.3e-15 |
| −11 | 121 | -1.28636150 | -2.97687172 | -2.94779547 | 8.9e-16 |
| −19 | 361 | -0.45242069 | -2.55092413 | -2.11455004 | 8.9e-16 |
| −23 | 529 | -1.73264453 | -0.63362393 | -3.73198114 | 1.8e-15 |
| −43 | 1849 | -1.71678884 | -1.42870356 | -3.04452218 | 8.9e-16 |
| w−11 | 53 | -0.13964134 | -1.44388070 | — | 5.6e-15 |
| 4w−35 | 173 | -0.03971486 | -1.34055701 | — | 6.7e-15 |

| α | y | Sψ | Rψ | √y Rψ | SK | √y RK | SF | √y RF |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| −3 | 250 | -1.683738 | -0.002746 | -0.04342 | 4.480954 | +3.52367 | 2.628435 | -0.04901 |
| −3 | 1000 | -1.624931 | +0.056061 | +1.77281 | 5.661306 | +0.53486 | 4.074381 | +1.78833 |
| −3 | 2500 | -1.651968 | +0.029024 | +1.45120 | 6.540175 | -1.02542 | 4.962821 | +1.43503 |
| −3 | 5000 | -1.678708 | +0.002283 | +0.16146 | 7.235415 | -1.30216 | 5.629423 | +0.15246 |
| −3 | 10000 | -1.686048 | -0.005056 | -0.50563 | 7.928268 | -1.87095 | 6.315372 | -0.50421 |
| −7 | 250 | -1.992930 | -0.001393 | -0.02202 | 4.822112 | +3.39168 | 1.962614 | -0.09058 |
| −7 | 1000 | -2.017847 | -0.026309 | -0.83197 | 6.153508 | +5.04731 | 3.328476 | -0.82731 |
| −7 | 2500 | -1.986251 | +0.005287 | +0.26436 | 6.998965 | +4.43885 | 4.279458 | +0.42651 |
| −7 | 5000 | -1.975251 | +0.016287 | +1.15169 | 7.651548 | +3.40913 | 4.979362 | +1.08095 |
| −7 | 10000 | -1.972597 | +0.018941 | +1.89409 | 8.316494 | +2.00116 | 5.676790 | +1.95676 |
| −11 | 250 | -1.145675 | +0.140687 | +2.22445 | 2.485882 | -0.92824 | 2.708944 | +2.13894 |
| −11 | 1000 | -1.245006 | +0.041356 | +1.30778 | 3.937503 | +0.20933 | 4.005145 | +1.42888 |
| −11 | 2500 | -1.282992 | +0.003370 | +0.16849 | 4.877569 | +1.51972 | 4.875588 | -0.03311 |
| −11 | 5000 | -1.303140 | -0.016778 | -1.18642 | 5.568953 | +2.02457 | 5.555769 | -0.96369 |
| −11 | 10000 | -1.296680 | -0.010318 | -1.03182 | 6.240800 | +0.73315 | 6.253720 | -0.88245 |
| −19 | 250 | -0.347463 | +0.104958 | +1.65953 | 3.031142 | +0.95825 | 3.545409 | +2.18984 |
| −19 | 1000 | -0.342984 | +0.109437 | +3.46069 | 4.337566 | -0.60920 | 4.914241 | +3.82750 |
| −19 | 2500 | -0.369335 | +0.083086 | +4.15429 | 5.217551 | -2.77855 | 5.780831 | +3.56675 |
| −19 | 5000 | -0.391448 | +0.060973 | +4.31141 | 5.944986 | -1.50492 | 6.454935 | +3.69762 |
| −19 | 10000 | -0.396576 | +0.055844 | +5.58443 | 6.657540 | -0.18765 | 7.150286 | +5.44957 |
| −23 | 250 | -1.514513 | +0.218132 | +3.44897 | 4.834214 | -0.84786 | 2.030292 | +3.80757 |
| −23 | 1000 | -1.657061 | +0.075584 | +2.39017 | 6.225724 | -1.53078 | 3.251557 | +2.39647 |
| −23 | 2500 | -1.728075 | +0.004570 | +0.22849 | 7.217135 | +1.33564 | 4.102692 | +0.53135 |
| −23 | 5000 | -1.747584 | -0.014940 | -1.05640 | 7.904783 | +1.50002 | 4.768382 | -1.19005 |
| −23 | 10000 | -1.755177 | -0.022532 | -2.25320 | 8.611018 | +3.43014 | 5.454868 | -2.34912 |
| −43 | 250 | -1.451283 | +0.265506 | +4.19802 | 4.422973 | +5.22117 | 2.769784 | +4.63030 |
| −43 | 1000 | -1.531239 | +0.185550 | +5.86761 | 5.556049 | +2.43486 | 3.988204 | +3.95192 |
| −43 | 2500 | -1.620337 | +0.096452 | +4.82259 | 6.430545 | +1.76012 | 4.838277 | +2.93765 |
| −43 | 5000 | -1.681635 | +0.035153 | +2.48572 | 7.109110 | +1.45806 | 5.486317 | +0.96490 |
| −43 | 10000 | -1.708847 | +0.007942 | +0.79419 | 7.797275 | +1.56378 | 6.171909 | +0.60912 |
| w−11 | 250 | -0.170824 | -0.031183 | -0.49304 | 4.362313 | +4.50203 | — | — |
| w−11 | 1000 | -0.185803 | -0.046162 | -1.45976 | 5.551951 | +2.78523 | — | — |
| w−11 | 2500 | -0.190623 | -0.050982 | -2.54908 | 6.395753 | +0.77940 | — | — |
| w−11 | 5000 | -0.187521 | -0.047879 | -3.38557 | 7.068876 | -0.31370 | — | — |
| w−11 | 10000 | -0.171539 | -0.031898 | -3.18977 | 7.745228 | -2.12313 | — | — |
| 4w−35 | 250 | -0.090149 | -0.050434 | -0.79743 | 4.439458 | +4.08810 | — | — |
| 4w−35 | 1000 | -0.037461 | +0.002254 | +0.07127 | 5.725775 | +5.01465 | — | — |
| 4w−35 | 2500 | -0.047405 | -0.007690 | -0.38451 | 6.583754 | +5.01323 | — | — |
| 4w−35 | 5000 | -0.057680 | -0.017965 | -1.27030 | 7.222795 | +3.26389 | — | — |
| 4w−35 | 10000 | -0.056226 | -0.016511 | -1.65111 | 7.883212 | +1.34286 | — | — |

| α | max √y abs(Rψ) | max √y abs(RK) | max √y abs(RF) |
|---|---:|---:|---:|
| −3 | 2.41498 at 1523 | 3.52367 at 250 | 2.47546 at 1726 |
| −7 | 1.92180 at 9623 | 5.22741 at 1507 | 1.97900 at 9659 |
| −11 | 2.22445 at 250 | 2.08645 at 4310 | 2.15430 at 294 |
| −19 | 5.58443 at 10000 | 2.82509 at 2729 | 5.44957 at 10000 |
| −23 | 3.77291 at 431 | 3.43014 at 10000 | 3.88670 at 302 |
| −43 | 5.91379 at 911 | 5.22117 at 250 | 4.66784 at 279 |
| w−11 | 3.52838 at 4481 | 4.50203 at 250 | — |
| 4w−35 | 1.65111 at 10000 | 5.16096 at 2054 | — |

## K3a · Recursive directory breakdown

The totals above include the edition roots, their source roots, and the four requested main directories. Below are all their subdirectories with Lean files, including intermediate directories whose files are all in descendants. Percentages are rounded to one decimal place and counts are exact.

### grh/src/New

| Directory | Files | LOC | A | B-direct | B-trans | All B | Φ action | Tower |
|---|---:|---:|---|---|---|---|---|---|
| `grh/src/New/Appendix` | 9 | 4979 | 9 (100.0%) · 4979 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/New/Appendix/DiscreteSeries` | 9 | 4979 | 9 (100.0%) · 4979 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/New/Congruences` | 53 | 34811 | 35 (66.0%) · 23614 (67.8%) | 7 (13.2%) · 5625 (16.2%) | 11 (20.8%) · 5572 (16.0%) | 18 (34.0%) · 11197 (32.2%) | 15 (28.3%) · 9722 (27.9%) | 6 (11.3%) · 4600 (13.2%) |
| `grh/src/New/Congruences/FirstOrder` | 15 | 10789 | 10 (66.7%) · 6852 (63.5%) | 3 (20.0%) · 3021 (28.0%) | 2 (13.3%) · 916 (8.5%) | 5 (33.3%) · 3937 (36.5%) | 3 (20.0%) · 2735 (25.3%) | 3 (20.0%) · 2735 (25.3%) |
| `grh/src/New/Congruences/GaloisRepresentations` | 5 | 3432 | 0 (0.0%) · 0 (0.0%) | 1 (20.0%) · 739 (21.5%) | 4 (80.0%) · 2693 (78.5%) | 5 (100.0%) · 3432 (100.0%) | 5 (100.0%) · 3432 (100.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/New/Congruences/Lifting` | 11 | 9085 | 11 (100.0%) · 9085 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/New/Congruences/LocalLoss` | 5 | 2524 | 2 (40.0%) · 921 (36.5%) | 2 (40.0%) · 1330 (52.7%) | 1 (20.0%) · 273 (10.8%) | 3 (60.0%) · 1603 (63.5%) | 2 (40.0%) · 1330 (52.7%) | 2 (40.0%) · 1330 (52.7%) |
| `grh/src/New/Congruences/Selmer` | 16 | 8446 | 12 (75.0%) · 6756 (80.0%) | 0 (0.0%) · 0 (0.0%) | 4 (25.0%) · 1690 (20.0%) | 4 (25.0%) · 1690 (20.0%) | 4 (25.0%) · 1690 (20.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/New/Derivatives` | 23 | 12391 | 2 (8.7%) · 866 (7.0%) | 20 (87.0%) · 11171 (90.2%) | 1 (4.3%) · 354 (2.9%) | 21 (91.3%) · 11525 (93.0%) | 15 (65.2%) · 8500 (68.6%) | 3 (13.0%) · 1609 (13.0%) |
| `grh/src/New/Derivatives/Divisibility` | 3 | 1695 | 2 (66.7%) · 866 (51.1%) | 1 (33.3%) · 829 (48.9%) | 0 (0.0%) · 0 (0.0%) | 1 (33.3%) · 829 (48.9%) | 1 (33.3%) · 829 (48.9%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/New/Derivatives/Field` | 3 | 1878 | 0 (0.0%) · 0 (0.0%) | 3 (100.0%) · 1878 (100.0%) | 0 (0.0%) · 0 (0.0%) | 3 (100.0%) · 1878 (100.0%) | 3 (100.0%) · 1878 (100.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/New/Derivatives/FormalGroup` | 4 | 1914 | 0 (0.0%) · 0 (0.0%) | 4 (100.0%) · 1914 (100.0%) | 0 (0.0%) · 0 (0.0%) | 4 (100.0%) · 1914 (100.0%) | 1 (25.0%) · 479 (25.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/New/Derivatives/Sharpness` | 6 | 3199 | 0 (0.0%) · 0 (0.0%) | 5 (83.3%) · 2845 (88.9%) | 1 (16.7%) · 354 (11.1%) | 6 (100.0%) · 3199 (100.0%) | 3 (50.0%) · 1609 (50.3%) | 3 (50.0%) · 1609 (50.3%) |
| `grh/src/New/Derivatives/Vacuum` | 7 | 3705 | 0 (0.0%) · 0 (0.0%) | 7 (100.0%) · 3705 (100.0%) | 0 (0.0%) · 0 (0.0%) | 7 (100.0%) · 3705 (100.0%) | 7 (100.0%) · 3705 (100.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/New/Determinant` | 33 | 21707 | 17 (51.5%) · 10477 (48.3%) | 2 (6.1%) · 1564 (7.2%) | 14 (42.4%) · 9666 (44.5%) | 16 (48.5%) · 11230 (51.7%) | 16 (48.5%) · 11230 (51.7%) | 1 (3.0%) · 250 (1.2%) |
| `grh/src/New/Determinant/AuxiliaryForms` | 11 | 7775 | 2 (18.2%) · 533 (6.9%) | 2 (18.2%) · 1564 (20.1%) | 7 (63.6%) · 5678 (73.0%) | 9 (81.8%) · 7242 (93.1%) | 9 (81.8%) · 7242 (93.1%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/New/Determinant/Chain` | 6 | 3432 | 2 (33.3%) · 1009 (29.4%) | 0 (0.0%) · 0 (0.0%) | 4 (66.7%) · 2423 (70.6%) | 4 (66.7%) · 2423 (70.6%) | 4 (66.7%) · 2423 (70.6%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/New/Determinant/Exchange` | 12 | 8762 | 12 (100.0%) · 8762 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/New/Determinant/Norms` | 2 | 1253 | 1 (50.0%) · 173 (13.8%) | 0 (0.0%) · 0 (0.0%) | 1 (50.0%) · 1080 (86.2%) | 1 (50.0%) · 1080 (86.2%) | 1 (50.0%) · 1080 (86.2%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/New/Determinant/Twist` | 2 | 485 | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 2 (100.0%) · 485 (100.0%) | 2 (100.0%) · 485 (100.0%) | 2 (100.0%) · 485 (100.0%) | 1 (50.0%) · 250 (51.5%) |
| `grh/src/New/OneLift` | 24 | 17323 | 9 (37.5%) · 5888 (34.0%) | 5 (20.8%) · 3846 (22.2%) | 10 (41.7%) · 7589 (43.8%) | 15 (62.5%) · 11435 (66.0%) | 13 (54.2%) · 10033 (57.9%) | 2 (8.3%) · 1872 (10.8%) |
| `grh/src/New/OneLift/ComparisonOperator` | 11 | 8667 | 4 (36.4%) · 2228 (25.7%) | 3 (27.3%) · 2503 (28.9%) | 4 (36.4%) · 3936 (45.4%) | 7 (63.6%) · 6439 (74.3%) | 6 (54.5%) · 5385 (62.1%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/New/OneLift/FalseLifts` | 3 | 2738 | 3 (100.0%) · 2738 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/New/OneLift/HeckeValues` | 8 | 4515 | 1 (12.5%) · 300 (6.6%) | 2 (25.0%) · 1343 (29.7%) | 5 (62.5%) · 2872 (63.6%) | 7 (87.5%) · 4215 (93.4%) | 6 (75.0%) · 3867 (85.6%) | 1 (12.5%) · 1091 (24.2%) |
| `grh/src/New/Reduction` | 17 | 6153 | 3 (17.6%) · 1014 (16.5%) | 12 (70.6%) · 4861 (79.0%) | 2 (11.8%) · 278 (4.5%) | 14 (82.4%) · 5139 (83.5%) | 11 (64.7%) · 4364 (70.9%) | 5 (29.4%) · 2171 (35.3%) |
| `grh/src/New/Reduction/Data` | 6 | 3059 | 0 (0.0%) · 0 (0.0%) | 6 (100.0%) · 3059 (100.0%) | 0 (0.0%) · 0 (0.0%) | 6 (100.0%) · 3059 (100.0%) | 6 (100.0%) · 3059 (100.0%) | 2 (33.3%) · 1287 (42.1%) |
| `grh/src/New/Reduction/Lattices` | 3 | 1014 | 3 (100.0%) · 1014 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/New/Reduction/Zeros` | 3 | 775 | 0 (0.0%) · 0 (0.0%) | 3 (100.0%) · 775 (100.0%) | 0 (0.0%) · 0 (0.0%) | 3 (100.0%) · 775 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/New/Spanning` | 91 | 59251 | 84 (92.3%) · 55535 (93.7%) | 1 (1.1%) · 552 (0.9%) | 6 (6.6%) · 3164 (5.3%) | 7 (7.7%) · 3716 (6.3%) | 6 (6.6%) · 3226 (5.4%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/New/Spanning/Bessel` | 12 | 6513 | 11 (91.7%) · 5961 (91.5%) | 1 (8.3%) · 552 (8.5%) | 0 (0.0%) · 0 (0.0%) | 1 (8.3%) · 552 (8.5%) | 1 (8.3%) · 552 (8.5%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/New/Spanning/Frames` | 22 | 15932 | 22 (100.0%) · 15932 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/New/Spanning/MainTerm` | 10 | 5833 | 10 (100.0%) · 5833 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/New/Spanning/Multiplicities` | 2 | 902 | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 2 (100.0%) · 902 (100.0%) | 2 (100.0%) · 902 (100.0%) | 1 (50.0%) · 412 (45.7%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/New/Spanning/RemainingTerms` | 23 | 14117 | 23 (100.0%) · 14117 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/New/Spanning/SecondMoment` | 3 | 1130 | 2 (66.7%) · 762 (67.4%) | 0 (0.0%) · 0 (0.0%) | 1 (33.3%) · 368 (32.6%) | 1 (33.3%) · 368 (32.6%) | 1 (33.3%) · 368 (32.6%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/New/Spanning/Unfolding` | 19 | 14824 | 16 (84.2%) · 12930 (87.2%) | 0 (0.0%) · 0 (0.0%) | 3 (15.8%) · 1894 (12.8%) | 3 (15.8%) · 1894 (12.8%) | 3 (15.8%) · 1894 (12.8%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/New/UpperBound` | 55 | 35318 | 22 (40.0%) · 14916 (42.2%) | 13 (23.6%) · 8095 (22.9%) | 20 (36.4%) · 12307 (34.8%) | 33 (60.0%) · 20402 (57.8%) | 30 (54.5%) · 18809 (53.3%) | 4 (7.3%) · 2533 (7.2%) |
| `grh/src/New/UpperBound/Divisibility` | 11 | 6038 | 0 (0.0%) · 0 (0.0%) | 6 (54.5%) · 3654 (60.5%) | 5 (45.5%) · 2384 (39.5%) | 11 (100.0%) · 6038 (100.0%) | 11 (100.0%) · 6038 (100.0%) | 4 (36.4%) · 2533 (42.0%) |
| `grh/src/New/UpperBound/ElementaryDivisors` | 10 | 8308 | 10 (100.0%) · 8308 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/New/UpperBound/Kernels` | 3 | 1832 | 0 (0.0%) · 0 (0.0%) | 3 (100.0%) · 1832 (100.0%) | 0 (0.0%) · 0 (0.0%) | 3 (100.0%) · 1832 (100.0%) | 3 (100.0%) · 1832 (100.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/New/UpperBound/Objects` | 12 | 7920 | 3 (25.0%) · 2413 (30.5%) | 1 (8.3%) · 628 (7.9%) | 8 (66.7%) · 4879 (61.6%) | 9 (75.0%) · 5507 (69.5%) | 7 (58.3%) · 4821 (60.9%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/New/UpperBound/Seesaw` | 15 | 9049 | 8 (53.3%) · 4005 (44.3%) | 0 (0.0%) · 0 (0.0%) | 7 (46.7%) · 5044 (55.7%) | 7 (46.7%) · 5044 (55.7%) | 6 (40.0%) · 4137 (45.7%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/New/UpperBound/Size` | 4 | 2171 | 1 (25.0%) · 190 (8.8%) | 3 (75.0%) · 1981 (91.2%) | 0 (0.0%) · 0 (0.0%) | 3 (75.0%) · 1981 (91.2%) | 3 (75.0%) · 1981 (91.2%) | 0 (0.0%) · 0 (0.0%) |

### grh-compact/src/New

| Directory | Files | LOC | A | B-direct | B-trans | All B | Φ action | Tower |
|---|---:|---:|---|---|---|---|---|---|
| `grh-compact/src/New/Columns` | 7 | 1376 | 0 (0.0%) · 0 (0.0%) | 5 (71.4%) · 937 (68.1%) | 2 (28.6%) · 439 (31.9%) | 7 (100.0%) · 1376 (100.0%) | 6 (85.7%) · 1273 (92.5%) | 3 (42.9%) · 595 (43.2%) |
| `grh-compact/src/New/Core` | 2 | 110 | 2 (100.0%) · 110 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/New/Curve` | 12 | 1525 | 1 (8.3%) · 111 (7.3%) | 11 (91.7%) · 1414 (92.7%) | 0 (0.0%) · 0 (0.0%) | 11 (91.7%) · 1414 (92.7%) | 9 (75.0%) · 1124 (73.7%) | 1 (8.3%) · 146 (9.6%) |
| `grh-compact/src/New/Data` | 7 | 1233 | 0 (0.0%) · 0 (0.0%) | 6 (85.7%) · 1179 (95.6%) | 1 (14.3%) · 54 (4.4%) | 7 (100.0%) · 1233 (100.0%) | 6 (85.7%) · 1179 (95.6%) | 2 (28.6%) · 259 (21.0%) |
| `grh-compact/src/New/DiscreteSeries` | 5 | 824 | 5 (100.0%) · 824 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/New/Endgame` | 4 | 480 | 0 (0.0%) · 0 (0.0%) | 3 (75.0%) · 388 (80.8%) | 1 (25.0%) · 92 (19.2%) | 4 (100.0%) · 480 (100.0%) | 2 (50.0%) · 270 (56.2%) | 2 (50.0%) · 270 (56.2%) |
| `grh-compact/src/New/Exchange` | 31 | 4258 | 14 (45.2%) · 1619 (38.0%) | 3 (9.7%) · 490 (11.5%) | 14 (45.2%) · 2149 (50.5%) | 17 (54.8%) · 2639 (62.0%) | 14 (45.2%) · 2386 (56.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/New/Filling` | 31 | 6497 | 26 (83.9%) · 6117 (94.2%) | 1 (3.2%) · 149 (2.3%) | 4 (12.9%) · 231 (3.6%) | 5 (16.1%) · 380 (5.8%) | 5 (16.1%) · 380 (5.8%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/New/Forms` | 1 | 179 | 1 (100.0%) · 179 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/New/GaloisRep` | 1 | 59 | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 1 (100.0%) · 59 (100.0%) | 1 (100.0%) · 59 (100.0%) | 1 (100.0%) · 59 (100.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/New/Heights` | 2 | 226 | 2 (100.0%) · 226 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/New/Lift` | 8 | 1873 | 8 (100.0%) · 1873 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/New/Patching` | 2 | 422 | 2 (100.0%) · 422 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/New/RealPlace` | 18 | 3117 | 18 (100.0%) · 3117 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/New/Rows` | 19 | 3231 | 8 (42.1%) · 1106 (34.2%) | 4 (21.1%) · 981 (30.4%) | 7 (36.8%) · 1144 (35.4%) | 11 (57.9%) · 2125 (65.8%) | 11 (57.9%) · 2125 (65.8%) | 3 (15.8%) · 742 (23.0%) |
| `grh-compact/src/New/Seesaw` | 21 | 3143 | 12 (57.1%) · 1650 (52.5%) | 1 (4.8%) · 314 (10.0%) | 8 (38.1%) · 1179 (37.5%) | 9 (42.9%) · 1493 (47.5%) | 8 (38.1%) · 1457 (46.4%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/New/Selmer` | 32 | 4104 | 12 (37.5%) · 1666 (40.6%) | 7 (21.9%) · 825 (20.1%) | 13 (40.6%) · 1613 (39.3%) | 20 (62.5%) · 2438 (59.4%) | 16 (50.0%) · 2035 (49.6%) | 5 (15.6%) · 613 (14.9%) |
| `grh-compact/src/New/SiegelWeil` | 2 | 267 | 2 (100.0%) · 267 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/New/Trace` | 4 | 481 | 1 (25.0%) · 136 (28.3%) | 0 (0.0%) · 0 (0.0%) | 3 (75.0%) · 345 (71.7%) | 3 (75.0%) · 345 (71.7%) | 3 (75.0%) · 345 (71.7%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/New/TwistedHecke` | 8 | 1304 | 8 (100.0%) · 1304 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/New/Weil` | 1 | 35 | 1 (100.0%) · 35 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |

### grh/src/Lib

| Directory | Files | LOC | A | B-direct | B-trans | All B | Φ action | Tower |
|---|---:|---:|---|---|---|---|---|---|
| `grh/src/Lib/Adelic` | 54 | 27345 | 54 (100.0%) · 27345 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Adelic/Adeles` | 6 | 3982 | 6 (100.0%) · 3982 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Adelic/AutomorphicForms` | 9 | 5086 | 9 (100.0%) · 5086 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Adelic/Hecke` | 2 | 1243 | 2 (100.0%) · 1243 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Adelic/QuotientMeasure` | 4 | 2026 | 4 (100.0%) · 2026 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Adelic/Reduction` | 4 | 2861 | 4 (100.0%) · 2861 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Adelic/TraceFormula` | 19 | 7438 | 19 (100.0%) · 7438 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Adelic/Unitary` | 6 | 2534 | 6 (100.0%) · 2534 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Adelic/Witt` | 3 | 1575 | 3 (100.0%) · 1575 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Analytic` | 10 | 3545 | 2 (20.0%) · 639 (18.0%) | 8 (80.0%) · 2906 (82.0%) | 0 (0.0%) · 0 (0.0%) | 8 (80.0%) · 2906 (82.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Analytic/PrimeNumberTheorem` | 3 | 971 | 1 (33.3%) · 378 (38.9%) | 2 (66.7%) · 593 (61.1%) | 0 (0.0%) · 0 (0.0%) | 2 (66.7%) · 593 (61.1%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/CM` | 16 | 8818 | 1 (6.2%) · 396 (4.5%) | 15 (93.8%) · 8422 (95.5%) | 0 (0.0%) · 0 (0.0%) | 15 (93.8%) · 8422 (95.5%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/CM/FormalGroup` | 4 | 1772 | 0 (0.0%) · 0 (0.0%) | 4 (100.0%) · 1772 (100.0%) | 0 (0.0%) · 0 (0.0%) | 4 (100.0%) · 1772 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/CM/Integrality` | 5 | 2211 | 0 (0.0%) · 0 (0.0%) | 5 (100.0%) · 2211 (100.0%) | 0 (0.0%) · 0 (0.0%) | 5 (100.0%) · 2211 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/CM/Sigma` | 2 | 1909 | 0 (0.0%) · 0 (0.0%) | 2 (100.0%) · 1909 (100.0%) | 0 (0.0%) · 0 (0.0%) | 2 (100.0%) · 1909 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/ClassField` | 42 | 23657 | 40 (95.2%) · 23037 (97.4%) | 1 (2.4%) · 394 (1.7%) | 1 (2.4%) · 226 (1.0%) | 2 (4.8%) · 620 (2.6%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/ClassField/Avatar` | 2 | 677 | 1 (50.0%) · 451 (66.6%) | 0 (0.0%) · 0 (0.0%) | 1 (50.0%) · 226 (33.4%) | 1 (50.0%) · 226 (33.4%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/ClassField/GaloisCohomology` | 5 | 2644 | 5 (100.0%) · 2644 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/ClassField/Global` | 7 | 3897 | 7 (100.0%) · 3897 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/ClassField/GreenbergWiles` | 6 | 3971 | 6 (100.0%) · 3971 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/ClassField/HeckeCharacter` | 5 | 2364 | 5 (100.0%) · 2364 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/ClassField/HeckeL` | 3 | 2025 | 3 (100.0%) · 2025 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/ClassField/Local` | 2 | 1467 | 2 (100.0%) · 1467 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/ClassField/LocalDuality` | 3 | 1617 | 3 (100.0%) · 1617 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/ClassField/Places` | 8 | 4059 | 7 (87.5%) · 3665 (90.3%) | 1 (12.5%) · 394 (9.7%) | 0 (0.0%) · 0 (0.0%) | 1 (12.5%) · 394 (9.7%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Cohomology` | 30 | 20590 | 30 (100.0%) · 20590 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Cohomology/Etale` | 7 | 5406 | 7 (100.0%) · 5406 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Cohomology/Hodge` | 7 | 4071 | 7 (100.0%) · 4071 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Cohomology/PointClass` | 4 | 3037 | 4 (100.0%) · 3037 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Cohomology/ProjectiveLine` | 4 | 3158 | 4 (100.0%) · 3158 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Cohomology/ProperBaseChange` | 4 | 2952 | 4 (100.0%) · 2952 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Cyclotomic` | 5 | 3760 | 0 (0.0%) · 0 (0.0%) | 5 (100.0%) · 3760 (100.0%) | 0 (0.0%) · 0 (0.0%) | 5 (100.0%) · 3760 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Cyclotomic/Kolyvagin` | 2 | 2202 | 0 (0.0%) · 0 (0.0%) | 2 (100.0%) · 2202 (100.0%) | 0 (0.0%) · 0 (0.0%) | 2 (100.0%) · 2202 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/DiscreteSeries` | 40 | 24620 | 40 (100.0%) · 24620 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/DiscreteSeries/Bessel` | 4 | 2626 | 4 (100.0%) · 2626 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/DiscreteSeries/Bruhat` | 8 | 4389 | 8 (100.0%) · 4389 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/DiscreteSeries/Character` | 4 | 3117 | 4 (100.0%) · 3117 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/DiscreteSeries/FlenstedJensen` | 6 | 4033 | 6 (100.0%) · 4033 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/DiscreteSeries/Haar` | 5 | 2529 | 5 (100.0%) · 2529 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/DiscreteSeries/Holomorphic` | 4 | 2408 | 4 (100.0%) · 2408 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/DiscreteSeries/Rigidity` | 3 | 2022 | 3 (100.0%) · 2022 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/DiscreteSeries/Theta` | 5 | 3098 | 5 (100.0%) · 3098 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/GLn` | 13 | 8353 | 13 (100.0%) · 8353 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/GLn/Branching` | 2 | 1238 | 2 (100.0%) · 1238 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/GLn/SchurModule` | 10 | 5964 | 10 (100.0%) · 5964 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/GaloisRep` | 31 | 19133 | 23 (74.2%) · 14153 (74.0%) | 4 (12.9%) · 2420 (12.6%) | 4 (12.9%) · 2560 (13.4%) | 8 (25.8%) · 4980 (26.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/GaloisRep/BaseChange` | 9 | 6565 | 9 (100.0%) · 6565 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/GaloisRep/Hilbert90` | 2 | 1236 | 2 (100.0%) · 1236 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/GaloisRep/LocalGlobal` | 3 | 1625 | 1 (33.3%) · 380 (23.4%) | 0 (0.0%) · 0 (0.0%) | 2 (66.7%) · 1245 (76.6%) | 2 (66.7%) · 1245 (76.6%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/GaloisRep/Main` | 12 | 6264 | 6 (50.0%) · 2529 (40.4%) | 4 (33.3%) · 2420 (38.6%) | 2 (16.7%) · 1315 (21.0%) | 6 (50.0%) · 3735 (59.6%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/GaloisRep/Pseudocharacter` | 2 | 1364 | 2 (100.0%) · 1364 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/General` | 68 | 28299 | 65 (95.6%) · 27062 (95.6%) | 3 (4.4%) · 1237 (4.4%) | 0 (0.0%) · 0 (0.0%) | 3 (4.4%) · 1237 (4.4%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/General/Algebra` | 15 | 6208 | 15 (100.0%) · 6208 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/General/Analysis` | 6 | 2062 | 6 (100.0%) · 2062 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/General/Geometry` | 9 | 6113 | 9 (100.0%) · 6113 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/General/Groups` | 5 | 2073 | 5 (100.0%) · 2073 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/General/LinearAlgebra` | 14 | 5189 | 14 (100.0%) · 5189 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/General/Measure` | 6 | 2277 | 6 (100.0%) · 2277 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/General/NumberTheory` | 11 | 3783 | 8 (72.7%) · 2546 (67.3%) | 3 (27.3%) · 1237 (32.7%) | 0 (0.0%) · 0 (0.0%) | 3 (27.3%) · 1237 (32.7%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/LocalGL` | 13 | 9565 | 13 (100.0%) · 9565 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/LocalGL/Green` | 4 | 3322 | 4 (100.0%) · 3322 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/LocalGL/Iwahori` | 5 | 3504 | 5 (100.0%) · 3504 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/LocalGL/Shintani` | 3 | 2112 | 3 (100.0%) · 2112 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/PadicComparison` | 18 | 11766 | 18 (100.0%) · 11766 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/PadicComparison/Crystalline` | 2 | 1862 | 2 (100.0%) · 1862 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/PadicComparison/Descent` | 3 | 2216 | 3 (100.0%) · 2216 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/PadicComparison/Duality` | 2 | 1705 | 2 (100.0%) · 1705 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/PadicComparison/HodgeTate` | 5 | 2354 | 5 (100.0%) · 2354 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/PadicComparison/Primitive` | 3 | 1447 | 3 (100.0%) · 1447 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/PadicHodge` | 24 | 17003 | 24 (100.0%) · 17003 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/PadicHodge/Crystalline` | 5 | 2949 | 5 (100.0%) · 2949 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/PadicHodge/Kisin` | 8 | 5690 | 8 (100.0%) · 5690 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/PadicHodge/Limit` | 2 | 1644 | 2 (100.0%) · 1644 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/PadicHodge/PeriodRings` | 4 | 3108 | 4 (100.0%) · 3108 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Shimura` | 43 | 29422 | 35 (81.4%) · 23468 (79.8%) | 8 (18.6%) · 5954 (20.2%) | 0 (0.0%) · 0 (0.0%) | 8 (18.6%) · 5954 (20.2%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Shimura/AbelianScheme` | 4 | 1768 | 4 (100.0%) · 1768 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Shimura/ComplexTheta` | 2 | 1526 | 2 (100.0%) · 1526 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Shimura/CongruenceRelation` | 3 | 2159 | 2 (66.7%) · 1106 (51.2%) | 1 (33.3%) · 1053 (48.8%) | 0 (0.0%) · 0 (0.0%) | 1 (33.3%) · 1053 (48.8%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Shimura/Deformation` | 2 | 1361 | 2 (100.0%) · 1361 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Shimura/GoodReduction` | 3 | 1957 | 3 (100.0%) · 1957 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Shimura/HeckeTower` | 2 | 1929 | 0 (0.0%) · 0 (0.0%) | 2 (100.0%) · 1929 (100.0%) | 0 (0.0%) · 0 (0.0%) | 2 (100.0%) · 1929 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Shimura/IntegralModel` | 4 | 2495 | 2 (50.0%) · 1548 (62.0%) | 2 (50.0%) · 947 (38.0%) | 0 (0.0%) · 0 (0.0%) | 2 (50.0%) · 947 (38.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Shimura/ThetaModuli` | 5 | 4359 | 5 (100.0%) · 4359 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Shimura/ThetaNormality` | 2 | 1434 | 2 (100.0%) · 1434 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Shimura/TraceFormula` | 3 | 1845 | 3 (100.0%) · 1845 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Shimura/Transfer` | 3 | 1487 | 1 (33.3%) · 231 (15.5%) | 2 (66.7%) · 1256 (84.5%) | 0 (0.0%) · 0 (0.0%) | 2 (66.7%) · 1256 (84.5%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Shimura/Uniformisation` | 7 | 5176 | 7 (100.0%) · 5176 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/SiegelWeil` | 27 | 14943 | 27 (100.0%) · 14943 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/SiegelWeil/Formula` | 3 | 2017 | 3 (100.0%) · 2017 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/SiegelWeil/OneVector` | 6 | 2399 | 6 (100.0%) · 2399 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/SiegelWeil/RallisInner` | 2 | 1640 | 2 (100.0%) · 1640 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/SiegelWeil/SingularForms` | 2 | 1705 | 2 (100.0%) · 1705 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/SiegelWeil/Tower` | 9 | 4235 | 9 (100.0%) · 4235 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/SiegelWeil/UnramifiedSeries` | 2 | 1334 | 2 (100.0%) · 1334 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Weil` | 59 | 34175 | 59 (100.0%) · 34175 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Weil/CompactLift` | 2 | 772 | 2 (100.0%) · 772 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Weil/Construction` | 12 | 7475 | 12 (100.0%) · 7475 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Weil/DualPair` | 14 | 7025 | 14 (100.0%) · 7025 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Weil/Fock` | 4 | 2616 | 4 (100.0%) · 2616 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Weil/MixedModel` | 10 | 6183 | 10 (100.0%) · 6183 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Weil/Periods` | 11 | 6164 | 11 (100.0%) · 6164 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh/src/Lib/Weil/Unramified` | 3 | 1918 | 3 (100.0%) · 1918 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |

### grh-compact/src/Lib

| Directory | Files | LOC | A | B-direct | B-trans | All B | Φ action | Tower |
|---|---:|---:|---|---|---|---|---|---|
| `grh-compact/src/Lib/Adelic` | 56 | 7171 | 55 (98.2%) · 6976 (97.3%) | 0 (0.0%) · 0 (0.0%) | 1 (1.8%) · 195 (2.7%) | 1 (1.8%) · 195 (2.7%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Adelic/Adeles` | 16 | 1894 | 16 (100.0%) · 1894 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Adelic/Cartan` | 1 | 167 | 1 (100.0%) · 167 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Adelic/CuspForms` | 14 | 1661 | 13 (92.9%) · 1466 (88.3%) | 0 (0.0%) · 0 (0.0%) | 1 (7.1%) · 195 (11.7%) | 1 (7.1%) · 195 (11.7%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Adelic/Hecke` | 3 | 321 | 3 (100.0%) · 321 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Adelic/Landherr` | 3 | 195 | 3 (100.0%) · 195 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Adelic/Poincare` | 2 | 107 | 2 (100.0%) · 107 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Adelic/QuotientMeasure` | 5 | 695 | 5 (100.0%) · 695 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Adelic/Reduction` | 4 | 619 | 4 (100.0%) · 619 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Adelic/Transference` | 1 | 213 | 1 (100.0%) · 213 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Adelic/Unitary` | 4 | 856 | 4 (100.0%) · 856 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Adelic/Witt` | 3 | 443 | 3 (100.0%) · 443 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Analytic` | 5 | 702 | 0 (0.0%) · 0 (0.0%) | 5 (100.0%) · 702 (100.0%) | 0 (0.0%) · 0 (0.0%) | 5 (100.0%) · 702 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Analytic/DirichletTheta` | 1 | 178 | 0 (0.0%) · 0 (0.0%) | 1 (100.0%) · 178 (100.0%) | 0 (0.0%) · 0 (0.0%) | 1 (100.0%) · 178 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Analytic/Landau` | 1 | 136 | 0 (0.0%) · 0 (0.0%) | 1 (100.0%) · 136 (100.0%) | 0 (0.0%) · 0 (0.0%) | 1 (100.0%) · 136 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Analytic/PolyaVinogradov` | 1 | 63 | 0 (0.0%) · 0 (0.0%) | 1 (100.0%) · 63 (100.0%) | 0 (0.0%) · 0 (0.0%) | 1 (100.0%) · 63 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Analytic/Primes` | 1 | 119 | 0 (0.0%) · 0 (0.0%) | 1 (100.0%) · 119 (100.0%) | 0 (0.0%) · 0 (0.0%) | 1 (100.0%) · 119 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Analytic/QuadraticTwist` | 1 | 206 | 0 (0.0%) · 0 (0.0%) | 1 (100.0%) · 206 (100.0%) | 0 (0.0%) · 0 (0.0%) | 1 (100.0%) · 206 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/CM` | 11 | 1868 | 2 (18.2%) · 262 (14.0%) | 9 (81.8%) · 1606 (86.0%) | 0 (0.0%) · 0 (0.0%) | 9 (81.8%) · 1606 (86.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/CM/FormalGroup` | 1 | 204 | 0 (0.0%) · 0 (0.0%) | 1 (100.0%) · 204 (100.0%) | 0 (0.0%) · 0 (0.0%) | 1 (100.0%) · 204 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/CM/Genus` | 1 | 76 | 0 (0.0%) · 0 (0.0%) | 1 (100.0%) · 76 (100.0%) | 0 (0.0%) · 0 (0.0%) | 1 (100.0%) · 76 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/CM/KroneckerLimit` | 1 | 178 | 0 (0.0%) · 0 (0.0%) | 1 (100.0%) · 178 (100.0%) | 0 (0.0%) · 0 (0.0%) | 1 (100.0%) · 178 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/CM/LocalHeight` | 3 | 521 | 0 (0.0%) · 0 (0.0%) | 3 (100.0%) · 521 (100.0%) | 0 (0.0%) · 0 (0.0%) | 3 (100.0%) · 521 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/CM/MainTheorem` | 1 | 109 | 0 (0.0%) · 0 (0.0%) | 1 (100.0%) · 109 (100.0%) | 0 (0.0%) · 0 (0.0%) | 1 (100.0%) · 109 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/CM/Reciprocity` | 1 | 79 | 1 (100.0%) · 79 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/CM/Sigma` | 3 | 701 | 1 (33.3%) · 183 (26.1%) | 2 (66.7%) · 518 (73.9%) | 0 (0.0%) · 0 (0.0%) | 2 (66.7%) · 518 (73.9%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/ClassField` | 55 | 6713 | 53 (96.4%) · 6525 (97.2%) | 2 (3.6%) · 188 (2.8%) | 0 (0.0%) · 0 (0.0%) | 2 (3.6%) · 188 (2.8%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/ClassField/Chebotarev` | 1 | 83 | 1 (100.0%) · 83 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/ClassField/GaloisCohomology` | 7 | 866 | 7 (100.0%) · 866 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/ClassField/Global` | 5 | 853 | 5 (100.0%) · 853 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/ClassField/GreenbergWiles` | 8 | 811 | 8 (100.0%) · 811 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/ClassField/Grunwald` | 1 | 64 | 1 (100.0%) · 64 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/ClassField/HeckeCharacter` | 9 | 805 | 9 (100.0%) · 805 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/ClassField/HeckeL` | 4 | 673 | 4 (100.0%) · 673 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/ClassField/Local` | 1 | 276 | 1 (100.0%) · 276 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/ClassField/LocalDuality` | 2 | 429 | 2 (100.0%) · 429 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/ClassField/Places` | 17 | 1853 | 15 (88.2%) · 1665 (89.9%) | 2 (11.8%) · 188 (10.1%) | 0 (0.0%) · 0 (0.0%) | 2 (11.8%) · 188 (10.1%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Cohomology` | 45 | 7124 | 44 (97.8%) · 6839 (96.0%) | 1 (2.2%) · 285 (4.0%) | 0 (0.0%) · 0 (0.0%) | 1 (2.2%) · 285 (4.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Cohomology/Duality` | 1 | 527 | 1 (100.0%) · 527 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Cohomology/Etale` | 17 | 1836 | 17 (100.0%) · 1836 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Cohomology/Hodge` | 9 | 1345 | 9 (100.0%) · 1345 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Cohomology/Kunneth` | 1 | 94 | 1 (100.0%) · 94 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Cohomology/PointClass` | 6 | 910 | 5 (83.3%) · 625 (68.7%) | 1 (16.7%) · 285 (31.3%) | 0 (0.0%) · 0 (0.0%) | 1 (16.7%) · 285 (31.3%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Cohomology/ProjectiveLine` | 3 | 1117 | 3 (100.0%) · 1117 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Cohomology/ProperBaseChange` | 6 | 1111 | 6 (100.0%) · 1111 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Cohomology/SmoothBaseChange` | 1 | 99 | 1 (100.0%) · 99 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Cohomology/WoodsHole` | 1 | 85 | 1 (100.0%) · 85 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Cyclotomic` | 5 | 875 | 0 (0.0%) · 0 (0.0%) | 5 (100.0%) · 875 (100.0%) | 0 (0.0%) · 0 (0.0%) | 5 (100.0%) · 875 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Cyclotomic/Kolyvagin` | 2 | 486 | 0 (0.0%) · 0 (0.0%) | 2 (100.0%) · 486 (100.0%) | 0 (0.0%) · 0 (0.0%) | 2 (100.0%) · 486 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Cyclotomic/OddSha` | 1 | 134 | 0 (0.0%) · 0 (0.0%) | 1 (100.0%) · 134 (100.0%) | 0 (0.0%) · 0 (0.0%) | 1 (100.0%) · 134 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Cyclotomic/Stickelberger` | 1 | 138 | 0 (0.0%) · 0 (0.0%) | 1 (100.0%) · 138 (100.0%) | 0 (0.0%) · 0 (0.0%) | 1 (100.0%) · 138 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Cyclotomic/Voronoi` | 1 | 117 | 0 (0.0%) · 0 (0.0%) | 1 (100.0%) · 117 (100.0%) | 0 (0.0%) · 0 (0.0%) | 1 (100.0%) · 117 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/DiscreteSeries` | 50 | 6047 | 50 (100.0%) · 6047 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/DiscreteSeries/Bessel` | 3 | 481 | 3 (100.0%) · 481 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/DiscreteSeries/Bruhat` | 5 | 1069 | 5 (100.0%) · 1069 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/DiscreteSeries/Character` | 5 | 864 | 5 (100.0%) · 864 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/DiscreteSeries/CuspKernel` | 4 | 544 | 4 (100.0%) · 544 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/DiscreteSeries/FlenstedJensen` | 9 | 795 | 9 (100.0%) · 795 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/DiscreteSeries/Haar` | 8 | 586 | 8 (100.0%) · 586 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/DiscreteSeries/Holomorphic` | 5 | 461 | 5 (100.0%) · 461 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/DiscreteSeries/Rigidity` | 5 | 661 | 5 (100.0%) · 661 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/DiscreteSeries/Theta` | 6 | 586 | 6 (100.0%) · 586 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/GLn` | 16 | 1740 | 16 (100.0%) · 1740 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/GLn/Branching` | 2 | 477 | 2 (100.0%) · 477 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/GLn/Dual` | 3 | 200 | 3 (100.0%) · 200 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/GLn/SchurModule` | 11 | 1063 | 11 (100.0%) · 1063 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/GaloisRep` | 32 | 4321 | 24 (75.0%) · 3267 (75.6%) | 4 (12.5%) · 688 (15.9%) | 4 (12.5%) · 366 (8.5%) | 8 (25.0%) · 1054 (24.4%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/GaloisRep/BaseChange` | 10 | 1583 | 10 (100.0%) · 1583 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/GaloisRep/Division` | 1 | 218 | 1 (100.0%) · 218 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/GaloisRep/EvenRank` | 1 | 91 | 1 (100.0%) · 91 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/GaloisRep/Hilbert90` | 2 | 283 | 2 (100.0%) · 283 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/GaloisRep/HodgeTateCocharacter` | 1 | 30 | 1 (100.0%) · 30 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/GaloisRep/LocalGlobal` | 6 | 523 | 3 (50.0%) · 245 (46.8%) | 0 (0.0%) · 0 (0.0%) | 3 (50.0%) · 278 (53.2%) | 3 (50.0%) · 278 (53.2%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/GaloisRep/Main` | 8 | 936 | 3 (37.5%) · 160 (17.1%) | 4 (50.0%) · 688 (73.5%) | 1 (12.5%) · 88 (9.4%) | 5 (62.5%) · 776 (82.9%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/GaloisRep/Pseudocharacter` | 2 | 363 | 2 (100.0%) · 363 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/GaloisRep/WeightCongruence` | 1 | 294 | 1 (100.0%) · 294 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/General` | 82 | 8382 | 78 (95.1%) · 7822 (93.3%) | 4 (4.9%) · 560 (6.7%) | 0 (0.0%) · 0 (0.0%) | 4 (4.9%) · 560 (6.7%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/General/Algebra` | 19 | 1571 | 19 (100.0%) · 1571 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/General/Analysis` | 4 | 452 | 4 (100.0%) · 452 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/General/Combinatorics` | 1 | 120 | 1 (100.0%) · 120 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/General/Geometry` | 15 | 1852 | 14 (93.3%) · 1578 (85.2%) | 1 (6.7%) · 274 (14.8%) | 0 (0.0%) · 0 (0.0%) | 1 (6.7%) · 274 (14.8%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/General/Groups` | 11 | 955 | 11 (100.0%) · 955 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/General/LinearAlgebra` | 17 | 2179 | 17 (100.0%) · 2179 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/General/Measure` | 3 | 428 | 3 (100.0%) · 428 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/General/NumberTheory` | 11 | 743 | 8 (72.7%) · 457 (61.5%) | 3 (27.3%) · 286 (38.5%) | 0 (0.0%) · 0 (0.0%) | 3 (27.3%) · 286 (38.5%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/General/Topology` | 1 | 82 | 1 (100.0%) · 82 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/LocalGL` | 23 | 3220 | 23 (100.0%) · 3220 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/LocalGL/Green` | 10 | 1083 | 10 (100.0%) · 1083 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/LocalGL/Iwahori` | 6 | 629 | 6 (100.0%) · 629 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/LocalGL/Shintani` | 2 | 681 | 2 (100.0%) · 681 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/LocalGL/Tadic` | 1 | 182 | 1 (100.0%) · 182 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/LocalGL/TaylorWiles` | 2 | 217 | 2 (100.0%) · 217 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/LocalGL/TraceFormula` | 2 | 428 | 2 (100.0%) · 428 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/PadicComparison` | 24 | 3517 | 24 (100.0%) · 3517 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/PadicComparison/Completion` | 1 | 300 | 1 (100.0%) · 300 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/PadicComparison/Crystalline` | 5 | 693 | 5 (100.0%) · 693 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/PadicComparison/CrystallineFrobenius` | 2 | 406 | 2 (100.0%) · 406 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/PadicComparison/Descent` | 4 | 697 | 4 (100.0%) · 697 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/PadicComparison/Duality` | 2 | 300 | 2 (100.0%) · 300 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/PadicComparison/HodgeTate` | 6 | 683 | 6 (100.0%) · 683 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/PadicComparison/Primitive` | 3 | 254 | 3 (100.0%) · 254 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/PadicComparison/ToricTower` | 1 | 184 | 1 (100.0%) · 184 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/PadicHodge` | 37 | 5867 | 37 (100.0%) · 5867 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/PadicHodge/BlochKato` | 2 | 218 | 2 (100.0%) · 218 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/PadicHodge/Characters` | 2 | 273 | 2 (100.0%) · 273 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/PadicHodge/Comparison` | 1 | 336 | 1 (100.0%) · 336 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/PadicHodge/Crystalline` | 7 | 968 | 7 (100.0%) · 968 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/PadicHodge/Herr` | 1 | 97 | 1 (100.0%) · 97 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/PadicHodge/Limit` | 3 | 303 | 3 (100.0%) · 303 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/PadicHodge/PeriodRings` | 7 | 1321 | 7 (100.0%) · 1321 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/PadicHodge/TateSen` | 2 | 200 | 2 (100.0%) · 200 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/PadicHodge/WachGamma` | 3 | 524 | 3 (100.0%) · 524 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/PadicHodge/WachKisin` | 9 | 1627 | 9 (100.0%) · 1627 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Shimura` | 52 | 8489 | 45 (86.5%) · 6948 (81.8%) | 7 (13.5%) · 1541 (18.2%) | 0 (0.0%) · 0 (0.0%) | 7 (13.5%) · 1541 (18.2%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Shimura/AbelianScheme` | 4 | 731 | 4 (100.0%) · 731 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Shimura/ComplexTheta` | 3 | 383 | 3 (100.0%) · 383 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Shimura/CongruenceRelation` | 2 | 348 | 1 (50.0%) · 226 (64.9%) | 1 (50.0%) · 122 (35.1%) | 0 (0.0%) · 0 (0.0%) | 1 (50.0%) · 122 (35.1%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Shimura/Deformation` | 2 | 311 | 2 (100.0%) · 311 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Shimura/Eigenspace` | 1 | 101 | 1 (100.0%) · 101 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Shimura/Extension` | 1 | 88 | 1 (100.0%) · 88 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Shimura/GoodReduction` | 5 | 748 | 5 (100.0%) · 748 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Shimura/HeckeTower` | 2 | 307 | 1 (50.0%) · 50 (16.3%) | 1 (50.0%) · 257 (83.7%) | 0 (0.0%) · 0 (0.0%) | 1 (50.0%) · 257 (83.7%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Shimura/IntegralModel` | 4 | 844 | 1 (25.0%) · 124 (14.7%) | 3 (75.0%) · 720 (85.3%) | 0 (0.0%) · 0 (0.0%) | 3 (75.0%) · 720 (85.3%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Shimura/ThetaGroup` | 4 | 445 | 4 (100.0%) · 445 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Shimura/ThetaModuli` | 5 | 1023 | 5 (100.0%) · 1023 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Shimura/ThetaNormality` | 2 | 415 | 2 (100.0%) · 415 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Shimura/TraceFormula` | 3 | 216 | 3 (100.0%) · 216 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Shimura/Transfer` | 2 | 381 | 1 (50.0%) · 60 (15.7%) | 1 (50.0%) · 321 (84.3%) | 0 (0.0%) · 0 (0.0%) | 1 (50.0%) · 321 (84.3%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Shimura/Uniformisation` | 12 | 2148 | 11 (91.7%) · 2027 (94.4%) | 1 (8.3%) · 121 (5.6%) | 0 (0.0%) · 0 (0.0%) | 1 (8.3%) · 121 (5.6%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/SiegelWeil` | 13 | 2312 | 13 (100.0%) · 2312 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/SiegelWeil/Formula` | 3 | 487 | 3 (100.0%) · 487 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/SiegelWeil/Mass` | 2 | 198 | 2 (100.0%) · 198 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/SiegelWeil/OneVector` | 1 | 161 | 1 (100.0%) · 161 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/SiegelWeil/RallisInner` | 1 | 511 | 1 (100.0%) · 511 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/SiegelWeil/SingularForms` | 2 | 510 | 2 (100.0%) · 510 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/SiegelWeil/StrongApproximation` | 1 | 63 | 1 (100.0%) · 63 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/SiegelWeil/Tower` | 3 | 382 | 3 (100.0%) · 382 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Weil` | 67 | 9502 | 67 (100.0%) · 9502 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Weil/CompactLift` | 2 | 438 | 2 (100.0%) · 438 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Weil/Construction` | 16 | 2067 | 16 (100.0%) · 2067 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Weil/DualPair` | 14 | 1831 | 14 (100.0%) · 1831 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Weil/Fock` | 9 | 952 | 9 (100.0%) · 952 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Weil/GaussSum` | 2 | 331 | 2 (100.0%) · 331 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Weil/Lift` | 3 | 436 | 3 (100.0%) · 436 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Weil/MixedModel` | 12 | 1979 | 12 (100.0%) · 1979 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Weil/Periods` | 5 | 883 | 5 (100.0%) · 883 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |
| `grh-compact/src/Lib/Weil/Unramified` | 4 | 585 | 4 (100.0%) · 585 (100.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) | 0 (0.0%) · 0 (0.0%) |

## K3a · Exhaustive module census

Each row names the file relative to the pinned root. “Tower” denotes the narrower order/spacing witness. Line numbers in reasons refer to that edition. For files with generic statements, the indicated declaration or construction identifies what transfers.

### Entry files

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh/Challenge.lean` | 20 | B-direct | — | — | Comparator declarations L7–20 explicitly target the Dirichlet statements and use placeholder proofs. The file contributes no tower proof. |
| `grh/src/Main.lean` | 22 | B-direct | yes | yes | The exported Dirichlet nonvanishing theorem calls New.grh, whose one-sided estimate consumes the high-order Behrend data. The public statements still specify Dirichlet characters. |
| `grh/src/Statements.lean` | 16 | B-direct | — | — | L6–16 defines the nonvanishing and zero-line inputs only for complex Dirichlet characters of integer modulus. There is no tower argument in the statement file. |
| `grh-compact/Challenge.lean` | 20 | B-direct | — | — | Comparator declarations L7–20 explicitly target the Dirichlet statements and use placeholder proofs. The file contributes no tower proof. |
| `grh-compact/src/Main.lean` | 13 | B-direct | yes | yes | The exported Dirichlet nonvanishing theorem calls New.grh, whose one-sided estimate consumes the high-order Behrend data. The public statements still specify Dirichlet characters. |
| `grh-compact/src/Statements.lean` | 16 | B-direct | — | — | L6–16 defines the nonvanishing and zero-line inputs only for complex Dirichlet characters of integer modulus. There is no tower argument in the statement file. |

### grh/src/New

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh/src/New/Main.lean` | 65 | B-direct | — | — | L28 and L47 pass from a Dirichlet half-plane nonvanishing hypothesis to line statements via functional equations. The half-plane result is an explicit hypothesis in this file. |

### grh/src/New/Appendix

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh/src/New/Appendix/DiscreteSeries/GaussianShape.lean` | 392 | A | — | — | `exists_norm_dsCoeff_div_cexp_sub_le (L332)` uses `Fintype`, `Matrix`. Source topic — The Gaussian shape of the coefficient. |
| `grh/src/New/Appendix/DiscreteSeries/Localization.lean` | 720 | A | — | — | `IsLaplaceDatum.exists_laplaceIntegrand_eq_and_norm_subOnePair_le (L664)` uses `Fintype`, `Matrix`. Source topic — Localizing products of discrete series coefficients near the compact subgroups. |
| `grh/src/New/Appendix/DiscreteSeries/MinorSecondOrder.lean` | 585 | A | — | — | `exists_det_one_add_proj_mul_eq_exp (L556)` uses `Fintype`, `Matrix`. Source topic — One minor of a product of three exponentials, to second order. |
| `grh/src/New/Appendix/DiscreteSeries/OneMinor.lean` | 628 | A | — | — | `exists_principalMinor_conj_reducedExp_eq_cexp (L573)` uses `Fintype`, `Matrix`. Source topic — One minor near the identity. |
| `grh/src/New/Appendix/DiscreteSeries/Periods.lean` | 548 | A | — | — | `IsLaplaceDatum.laplace_method (L493)` uses `Fintype`, `Matrix`. Source topic — Lower bounds for periods by Laplace's method. |
| `grh/src/New/Appendix/DiscreteSeries/PositionGroup.lean` | 743 | A | — | — | `IsSteep.exists_volume_le_mul_norm_integral_dsCoeff (L678)` uses `Fintype`, `Matrix`. Source topic — The group of a position. |
| `grh/src/New/Appendix/DiscreteSeries/Positions.lean` | 484 | A | — | — | `IsStationary.trace_eq_and_phase_eq (L476)` uses `Fintype`, `Module`. Source topic — Positions of a smaller unitary group, and the two traces. |
| `grh/src/New/Appendix/DiscreteSeries/StationaryPosition.lean` | 751 | A | — | — | `IsSteep.exists_isStationary (L699)` uses `Fintype`, `Matrix`. Source topic — The stationary position. |
| `grh/src/New/Appendix/DiscreteSeries/SteepParameters.lean` | 128 | A | — | — | `IsLaplaceDatum (L101)` uses `Fintype`, `Matrix`. Source topic — Steep parameters and the setting of Laplace's method. |

### grh/src/New/Congruences

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh/src/New/Congruences/FirstOrder/AuxiliaryPrimeTie.lean` | 714 | A | — | — | `exists_diagOp_mem_ellIntegralForms (L641)` is parameterized by the CM field and its stated local or Weil data. Source topic — The family of operators at the auxiliary places. |
| `grh/src/New/Congruences/FirstOrder/DenominatorBound.lean` | 1333 | B-direct | yes | yes | `exists_taylorWilesPlaces_hasRootChain (L297)` uses containment in a rational cyclotomic field (`D.algebraMap_mem_cycloField`). Tower witness `exists_isCommonRibetElement_ellVal_le → ribet_columns → … → notMem_bPlaces_of_short_arc` (D.sparse). |
| `grh/src/New/Congruences/FirstOrder/EvenClasses.lean` | 264 | A | — | — | `New.Selmer.eq_zero_of_forall_mem_Z1_of_mem_evenClasses (L234)` is conditional on the indicated CM-field hypotheses, including the large root of unity. The field and its places remain variable. Source topic — Even classes and auxiliary places for Selmer cocycles. |
| `grh/src/New/Congruences/FirstOrder/FittingBlock.lean` | 763 | A | — | — | `exists_row_apply_eq_zero (L743)` uses `Fintype`, `CommRing`. Source topic — Modules of functions, Fitting ideals and trace ideals for Ribet's method. |
| `grh/src/New/Congruences/FirstOrder/HeckeStrings.lean` | 496 | B-trans | — | — | `le_of_isotypic_mem (L456)` uses the paper’s cyclotomic admissible-data record (`Data P`). The admissible-data binder appears at L224. |
| `grh/src/New/Congruences/FirstOrder/KummerMaps.lean` | 866 | A | — | — | `exists_card_lt_finrank_kummerReductions (L825)` is conditional on the indicated CM-field hypotheses, including the large root of unity. The field and its places remain variable. Source topic — Kummer maps. |
| `grh/src/New/Congruences/FirstOrder/OnePrime.lean` | 865 | A | — | — | `exists_map_nsmul_mul_sub_one_eq_sum_mul (L835)` uses `Fintype`, `Field`. Source topic — Norms, logarithms and first-order deformations of the norm. |
| `grh/src/New/Congruences/FirstOrder/RibetElement.lean` | 420 | B-trans | yes | yes | `ribet_columns (L289)` uses the paper’s cyclotomic admissible-data record (`D.E`). Tower witness `ribet_columns → eventually_exists_inClass_sum_dualDefect_le → … → notMem_bPlaces_of_short_arc` (D.sparse). The admissible-data binder appears at L67. |
| `grh/src/New/Congruences/FirstOrder/RibetLemma.lean` | 685 | A | — | — | `exists_isCommonRibetElement_addVal_le (L551)` uses `Fintype`, `CommRing`. Source topic — Ribet's method to first order over a discrete valuation ring. |
| `grh/src/New/Congruences/FirstOrder/RibetMatrices.lean` | 1017 | A | — | — | `nonempty_characterRows (L933)` uses `Fintype`, `CommRing`. Source topic — Tied rows and the matrices of Ribet's method to first order. |
| `grh/src/New/Congruences/FirstOrder/RibetMethod.lean` | 563 | A | — | — | `Selmer.exists_ribet_element_of_tied_rows (L480)` uses `Fintype`, `CommRing`. Source topic — Amitsur's formula and Ribet's method for matrices over an algebra. |
| `grh/src/New/Congruences/FirstOrder/TateTwistCocycles.lean` | 299 | A | — | — | `hasTriangleCost_tateTwist (L232)` is conditional on the indicated CM-field hypotheses, including the large root of unity. The field and its places remain variable. Source topic — Cocycles of Tate twists: the even part and the triangle cost. |
| `grh/src/New/Congruences/FirstOrder/TiedTraces.lean` | 816 | A | — | — | `heckeAction_mul_norm_mul_eq_zero (L756)` is parameterized by the CM field and its stated local or Weil data. Source topic — Tied traces and the dictionary at one auxiliary place. |
| `grh/src/New/Congruences/FirstOrder/TraceRelations.lean` | 982 | B-direct | yes | yes | `eventually_length_shaOdd_le (L90)` uses the cyclotomic odd-Sha/detection input (`exists_length_shaOdd_le`). Tower witness `eventually_exists_inClass_sum_dualDefect_le → summand_defect_le_at_place → … → notMem_bPlaces_of_short_arc` (D.sparse). |
| `grh/src/New/Congruences/FirstOrder/TrianglePrimes.lean` | 706 | B-direct | — | — | `New.Selmer.exists_isPrimeTriangle (L643)` uses the cyclotomic odd-Sha/detection input (`exists_detecting_points_mem_ker`). |
| `grh/src/New/Congruences/FitTwistsExist.lean` | 535 | B-direct | yes | yes | `New.Selmer.isNegligible_padicValNat_oddClassBound (L158)` uses the fixed tower conductor or its cyclotomic different (`D.cyclotomicConductor`). Tower witness `denominatorLe_range_goodLift → denominatorLe_clearingBound → … → notMem_bPlaces_of_short_arc` (D.sparse). |
| `grh/src/New/Congruences/GaloisRepresentations/AttachedRepresentations.lean` | 704 | B-trans | yes | — | `isRepOfType_of_hasProductLabel (L641)` uses the paper’s cyclotomic admissible-data record (`D.E`). The admissible-data binder appears at L74. Action witness `exists_chosen_notMem_placesDividing (L246)` → `q_eq_pow_orderOf_frobElem` (galOfPlaceInt). |
| `grh/src/New/Congruences/GaloisRepresentations/BaseLevelOfLabel.lean` | 663 | B-trans | yes | — | `exists_baseLevel (L589)` uses the paper’s cyclotomic admissible-data record (`D.E`). The admissible-data binder appears at L57. Action witness `hasProductLabel_of_tupleIdem_apply_ne_zero (L399)` → `q_eq_pow_orderOf_frobElem` (galOfPlaceInt). |
| `grh/src/New/Congruences/GaloisRepresentations/RowsAndColumnsFromLabels.lean` | 762 | B-trans | yes | — | `normalisedRep_quadratic_on_inertia (L746)` uses the paper’s cyclotomic admissible-data record (`D.E`). The admissible-data binder appears at L56. Action witness `eventually_span_eq_top_and_exists_scalar_of_tame_pair (L510)` → `q_eq_pow_orderOf_frobElem` (galOfPlaceInt). |
| `grh/src/New/Congruences/GaloisRepresentations/RowsFromEigensystems.lean` | 564 | B-trans | yes | — | `exists_isMainSummand_descentPair (L480)` uses the paper’s cyclotomic admissible-data record (`D.E`). The admissible-data binder appears at L58. Action witness `exists_isMainSummand_descentPair (L480)` → `q_eq_pow_orderOf_frobElem` (galOfPlaceInt). |
| `grh/src/New/Congruences/GaloisRepresentations/SelmerHypotheses.lean` | 739 | B-direct | yes | — | `_root_.New.Data.algebraMap_mem_cycloField (L64)` uses containment in a rational cyclotomic field (`_root_.New.Data.algebraMap_mem_cycloField`). Action witness `IsLiftSetting.isChosen_chosenPlace (L679)` → `q_eq_pow_orderOf_frobElem` (galOfPlaceInt). |
| `grh/src/New/Congruences/Lifting/CupOrthogonalityBounds.lean` | 600 | A | — | — | `hasCupExponent_of_isTameType (L532)` uses `CommRing`, `Module`. Source topic — From sides to lattices: few low jumps, b-letters and tame types. |
| `grh/src/New/Congruences/Lifting/CupProductBound.lean` | 1248 | A | — | — | `killsCokernel_zero_of_jumps_le (L1220)` uses `CommRing`, `Module`. Source topic — Sides of a pairing, cokernel killers and the pairing lemma for cup products. |
| `grh/src/New/Congruences/Lifting/CutExponentBounds.lean` | 1052 | A | — | — | `SidePairing.isScaledCupCoboundary_any_pattern (L991)` uses the module’s abstract local or combinatorial data. Source topic — Exponent bounds by cuts for paired sides of a Kummer chart: sparse thick letters, two sizes. |
| `grh/src/New/Congruences/Lifting/DeepPoints.lean` | 411 | A | — | — | `SidePairing.isScaledCupCoboundary_of_killsCokernel (L378)` uses the module’s abstract local or combinatorial data. Source topic — Deep points and scaled cup coboundaries for a gap below zero or nonpositive jumps. |
| `grh/src/New/Congruences/Lifting/ExponentLattices.lean` | 1184 | A | — | — | `exists_valueAt_sub_mem_hodgeFil_succ (L1152)` uses `Fintype`, `CommRing`. Source topic — Lattices with prescribed orders, depth steps and the depth lemma. |
| `grh/src/New/Congruences/Lifting/FewLowJumps.lean` | 1030 | A | — | — | `exists_relLength_le_and_isScaledCupCoboundary (L945)` uses the module’s abstract local or combinatorial data. Source topic — Few low jumps: length lost to depth and a submodule cupping to zero. |
| `grh/src/New/Congruences/Lifting/HodgeExpansion.lean` | 774 | A | — | — | `exists_sum_smul_mem_locKisinPart_sup (L708)` uses `Fintype`, `Module`. Source topic — Exponents of lattice elements in a Hodge basis and the length of one step on a line. |
| `grh/src/New/Congruences/Lifting/LongGap.lean` | 477 | A | — | — | `PairingSide.pointsOver_nonempty_of_long_gap (L426)` uses the module’s abstract local or combinatorial data. Source topic — The long gap lemma for a side of a Kummer chart, by expansion in powers of E. |
| `grh/src/New/Congruences/Lifting/SafeMoves.lean` | 826 | A | — | — | `neg_le_jump_of_fitsWindows (L812)` uses `Fintype`, `Module`. Source topic — Safe moves and the walk for pairings of sides of a Kummer chart. |
| `grh/src/New/Congruences/Lifting/SidePoints.lean` | 845 | A | — | — | `map_wittPairing_extensionForm (L821)` uses `Fintype`, `Module`. Source topic — Jump windows, the gap condition and points of the sides of a Kummer chart. |
| `grh/src/New/Congruences/Lifting/TameCharts.lean` | 638 | A | — | — | `exists_tameChart (L573)` uses `Module`. Source topic — Tame Kummer charts and the power of p that kills cokernels of Kisin modules. |
| `grh/src/New/Congruences/LocalLoss/Basic.lean` | 661 | B-direct | yes | yes | `fixes_emb_of_fixes_rootsOfUnity (L151)` uses containment in a rational cyclotomic field (`cycloField`). Tower witness `notMem_bPlaces_of_short_arc` (D.sparse). |
| `grh/src/New/Congruences/LocalLoss/CrystallineCocycles.lean` | 649 | A | — | — | `New.Selmer.normLength_dualDefect_le_of_crystallineSizes (L571)` is conditional on the indicated CM-field hypotheses, including the large root of unity. The field and its places remain variable. Source topic — Crystalline cocycles and the defect of a crystalline lattice at a place above ℓ. |
| `grh/src/New/Congruences/LocalLoss/CrystallineDefect.lean` | 669 | B-direct | yes | yes | `New.Selmer.mem_range_of_modEq_one (L294)` uses the fixed tower conductor or its cyclotomic different (`D.cyclotomicConductor`). Tower witness `notMem_bPlaces_of_coefficientEmbedding_eq_pow → notMem_bPlaces_of_short_arc` (D.sparse). |
| `grh/src/New/Congruences/LocalLoss/LocalLattices.lean` | 273 | B-trans | — | — | `hasJumps_and_inClass_localLattice (L263)` uses the paper’s cyclotomic admissible-data record (`D.E`). The admissible-data binder appears at L45. |
| `grh/src/New/Congruences/LocalLoss/TateDualBound.lean` | 272 | A | — | — | `New.Selmer.relLength_ribetCocycles_le (L245)` uses `Fintype`, `CommRing`. Source topic — A bound for non-crystalline cocycles modulo `ℓ ^ m` by the Tate dual lattice. |
| `grh/src/New/Congruences/Selmer/AuxiliaryPrimes.lean` | 496 | A | — | — | `idOrConjInv_mem_inertiaAbove (L484)` uses a general CM field with the hypotheses given in the declarations. Source topic — Auxiliary primes, anticyclotomic characters, slopes and ties. |
| `grh/src/New/Congruences/Selmer/ClassSums.lean` | 477 | B-trans | yes | — | `exists_tameChar_invAvatar_eq (L437)` uses the paper’s cyclotomic admissible-data record (`D.E`). The admissible-data binder appears at L55. Action witness `exists_isIntegralMeasure_norm_sq_detPeriod (L232)` → `norm_jet_translate_le` (placePerm). |
| `grh/src/New/Congruences/Selmer/Count.lean` | 559 | A | — | — | `exists_length_tiedSelmer_le (L526)` uses a general CM field with the hypotheses given in the declarations. Source topic — The dual of a tied Selmer group and the count. |
| `grh/src/New/Congruences/Selmer/Descent.lean` | 704 | A | — | — | `exists_isTiedPrimes_card_le_and_length_le (L672)` uses a general CM field with the hypotheses given in the declarations. Source topic — The descent. |
| `grh/src/New/Congruences/Selmer/GeneralTheorem.lean` | 456 | A | — | — | `exists_anticyclotomic_twist (L392)` uses a general CM field with the hypotheses given in the declarations. Source topic — Twisting, general form. |
| `grh/src/New/Congruences/Selmer/LValueSystems.lean` | 408 | B-trans | yes | — | `exists_stickelbergerSystem_ellVal_ratio_le (L396)` uses the paper’s cyclotomic admissible-data record (`D.E`). The admissible-data binder appears at L41. Action witness `exists_stickelbergerSystem_β_le_and_norm_eq (L312)` → `norm_jet_translate_le` (placePerm). |
| `grh/src/New/Congruences/Selmer/Line.lean` | 686 | A | — | — | `exists_twistPolynomials (L646)` uses a general CM field with the hypotheses given in the declarations. Source topic — Restriction to a line. |
| `grh/src/New/Congruences/Selmer/MainSummands.lean` | 354 | B-trans | yes | — | `IsMainSummandLike.eventually_exists_selmerDatum (L294)` uses the paper’s cyclotomic admissible-data record (`D.E`). The admissible-data binder appears at L49. Action witness `IsMainSummandLike.normLength_congruenceTerm_le (L155)` → `q_eq_pow_orderOf_frobElem` (galOfPlaceInt). |
| `grh/src/New/Congruences/Selmer/Mirror.lean` | 707 | A | — | — | `length_dualSelmer_le (L667)` uses a general CM field with the hypotheses given in the declarations. Source topic — Reciprocity at conjugate primes. |
| `grh/src/New/Congruences/Selmer/OneSystem.lean` | 473 | A | — | — | `exists_sharp_polynomial (L459)` uses a general CM field with the hypotheses given in the declarations. Source topic — The universal twist and one system of equations for all twists. |
| `grh/src/New/Congruences/Selmer/RootsOfUnity.lean` | 513 | A | — | — | `exists_rootsOfUnity_ellVal_eval_le_add (L474)` uses `Fintype`. Source topic — Roots of unity `ζ` with polynomials hardly more divisible at `ζ - 1` than at given points. |
| `grh/src/New/Congruences/Selmer/SelmerData.lean` | 721 | A | — | — | `congruenceTerm_le (L692)` uses a general CM field with the hypotheses given in the declarations. Source topic — Selmer data, tied Selmer groups and classes as functions. |
| `grh/src/New/Congruences/Selmer/StickelbergerLine.lean` | 539 | A | — | — | `exists_point_ellVal_universalChar_le (L483)` uses a general CM field with the hypotheses given in the declarations. Source topic — Stickelberger systems on a line. |
| `grh/src/New/Congruences/Selmer/StickelbergerSystems.lean` | 324 | A | — | — | `groupRingEval_element_union (L296)` uses a general CM field with the hypotheses given in the declarations. Source topic — Stickelberger systems. |
| `grh/src/New/Congruences/Selmer/TwistingTheorem.lean` | 451 | B-trans | yes | — | `exists_mFoldTwist_hasDivisibleSelmerLengthLe (L370)` uses the paper’s cyclotomic admissible-data record (`Data P`). The admissible-data binder appears at L197. Action witness `exists_mFoldTwist_hasDivisibleSelmerLengthLe (L370)` → `q_eq_pow_orderOf_frobElem` (galOfPlaceInt). |
| `grh/src/New/Congruences/Selmer/Untied.lean` | 578 | A | — | — | `IsTiedPrimes.relLength_tieRelations_le_sum_addVal_det (L541)` uses a general CM field with the hypotheses given in the declarations. Source topic — The failure to be tied. |

### grh/src/New/Derivatives

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh/src/New/Derivatives/Divisibility/Count.lean` | 829 | B-direct | yes | — | `norm_jet_minorProd_le_of_hasNormalForm (L707)` uses the specified Dirichlet character or scalar Dirichlet prime weight (`chiK`). Action witness `norm_jet_minorProd_le_of_hasNormalForm (L707)` (P.partner). |
| `grh/src/New/Derivatives/Divisibility/NormalForm.lean` | 419 | A | — | — | L50 takes an arbitrary partner map pr : ℕ → Φ → Φ in HasNormalForm. The derivative and substitution identities apply for the supplied map. |
| `grh/src/New/Derivatives/Divisibility/NullFrames.lean` | 447 | A | — | — | The null-frame argument takes partner incidences as input and uses linear algebra over the valuation ring. It contains no specialization of the place coordinates. |
| `grh/src/New/Derivatives/Field/ChosenPlaces.lean` | 455 | B-direct | yes | — | `exists_abs_log_le_and_apply_deltaE_eq (L354)` uses the fixed tower conductor or its cyclotomic different (`P.ζ`). Action witness `prod_phi_zeta_pow_pow_liftWeight_zero_eq_one (L212)` → `prod_phi_eq_norm` (P.galOfPlace). |
| `grh/src/New/Derivatives/Field/PrimeDecomposition.lean` | 878 | B-direct | yes | — | `chiK_eq_one_of_modEq_one (L852)` uses the specified Dirichlet character or scalar Dirichlet prime weight (`chiK`). Action witness `frobElem_eq_one (L861)` (placeOfInt). |
| `grh/src/New/Derivatives/Field/WeilData.lean` | 545 | B-direct | yes | — | `eq_of_smul_eq_or_smul_eq_star (L111)` uses the congruence-class coordinates or integer action on infinite places (`galOfPlaceInt`). Action witness `eq_of_smul_eq_or_smul_eq_star (L111)` (galOfPlaceInt). |
| `grh/src/New/Derivatives/FormalGroup/Exponent.lean` | 749 | B-direct | — | — | `CMLattice.exists_exponent_tsum (L702)` uses the specified Dirichlet character or scalar Dirichlet prime weight (`chiK`). |
| `grh/src/New/Derivatives/FormalGroup/FrobeniusCongruence.lean` | 431 | B-direct | — | — | `norm_coeff_taylorVia_translatedX_eq_one (L416)` uses the specified Dirichlet character or scalar Dirichlet prime weight (`chiK`). |
| `grh/src/New/Derivatives/FormalGroup/Resolution.lean` | 255 | B-direct | — | — | `pderiv_mem_multiSeriesRing (L236)` uses the chosen imaginary quadratic field or its integral CM model (`PrimeSevenModEight`). |
| `grh/src/New/Derivatives/FormalGroup/ThetaProducts.lean` | 479 | B-direct | yes | — | L107 defines the partner by multiplication with placeOfInt(−p^e); L138 proves the Frobenius congruence. This uses the global cyclotomic coordinate and needs no lower bound for a generator’s order. Action witness `exists_hasNormalForm (L443)` (P.partner). |
| `grh/src/New/Derivatives/Sharpness/BoundAttained.lean` | 447 | B-direct | yes | yes | `norm_map_mul_intVacuum_le (L332)` uses the fixed tower conductor or its cyclotomic different (`D.q₁`). Tower witness `exists_rpow_neg_localPrimeSumTotal_le_norm_coeff → leastValLE_twelve → … → notMem_bPlaces_of_two_partners` (D.sparse). |
| `grh/src/New/Derivatives/Sharpness/Cases.lean` | 690 | B-direct | yes | yes | `norm_conj_piMBar_mul_jetScale_sq (L110)` uses the imaginary-quadratic period or scalar Dirichlet analytic constant (`P.bigOmega`). Tower witness `leastValLE_twelve_localPrimeSumTotal_of_le → exponent_unique → notMem_bPlaces_of_two_partners` (D.sparse). |
| `grh/src/New/Derivatives/Sharpness/Couplings.lean` | 623 | B-direct | — | — | `leastValLE_six_of_isCouplingFamily (L581)` uses the specified Dirichlet character or scalar Dirichlet prime weight (`chiK`). |
| `grh/src/New/Derivatives/Sharpness/LeastValuation.lean` | 613 | B-direct | — | — | `prod_rescale_theta_mem (L391)` uses the chosen imaginary quadratic field or its integral CM model (`PrimeSevenModEight`). |
| `grh/src/New/Derivatives/Sharpness/NearPairs.lean` | 472 | B-direct | yes | yes | `IsNearPair.end_ne_start (L189)` uses the specified Dirichlet character or scalar Dirichlet prime weight (`chiK`). Tower witness `notMem_bPlaces_of_two_partners` (D.sparse). |
| `grh/src/New/Derivatives/Sharpness/OneCurve.lean` | 354 | B-trans | — | — | The module uses the elliptic CM lattice for the quadratic discriminant parameter (`CMLattice`); see `katz_divisibility_limit (L330)`. |
| `grh/src/New/Derivatives/Vacuum/Divisibility.lean` | 275 | B-direct | yes | — | `norm_schurJet_jetSeries_le_of_charges (L246)` uses the specified Dirichlet character or scalar Dirichlet prime weight (`chiK`). Action witness `norm_schurJet_jetSeries_le_of_charges (L246)` (P.partner). |
| `grh/src/New/Derivatives/Vacuum/IntegralVacuum.lean` | 656 | B-direct | yes | — | `exists_isJetConjugate_translates (L595)` uses the imaginary-quadratic period or scalar Dirichlet analytic constant (`P.bigOmega`). Action witness `exists_isJetConjugate_translates (L595)` (placePerm). |
| `grh/src/New/Derivatives/Vacuum/JetIntegrality.lean` | 326 | B-direct | yes | — | `smul_derivative_derivative_negLogTheta_mem (L78)` uses the chosen imaginary quadratic field or its integral CM model (`PrimeSevenModEight`). Action witness `omega_finHeisenbergOp_intVacuum (L293)` → `numInfPlaces_E` (P.placeMulEquiv). |
| `grh/src/New/Derivatives/Vacuum/Scale.lean` | 154 | B-direct | yes | — | `norm_jetScale_sq (L140)` uses the imaginary-quadratic period or scalar Dirichlet analytic constant (`P.bigOmega`). Action witness `norm_periodFactor_mul_daggerForms_le_one (L113)` → `norm_iota_vacuumRoot` (galOfPlaceInt). |
| `grh/src/New/Derivatives/Vacuum/ShortVectors.lean` | 809 | B-direct | yes | — | `finiteImage_galOfPlace_mem (L192)` uses the congruence-class coordinates or integer action on infinite places (`galOfPlaceInt`). Action witness `sum_dualVector_mul_conj (L321)` (P.galOfPlace). |
| `grh/src/New/Derivatives/Vacuum/StandardDataProducts.lean` | 552 | B-direct | yes | — | `exists_coprime_isTightFrame_sq (L217)` uses the fixed tower conductor or its cyclotomic different (`P.q₁`). Action witness `mul_neg_sum_mul_conj_mem_cmCurve_lattice (L235)` → `coe_trace_eq_sum` (P.galOfPlace). |
| `grh/src/New/Derivatives/Vacuum/TightFrames.lean` | 933 | B-direct | yes | — | `norm_iota_periodFactor_eq_one (L341)` uses the imaginary-quadratic period or scalar Dirichlet analytic constant (`norm_iota_chowlaSelbergUnit`). Action witness `norm_iota_vacuumRoot (L265)` (galOfPlaceInt). |

### grh/src/New/Determinant

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh/src/New/Determinant/AuxiliaryForms/DeepLevelPoincarePeriod.lean` | 761 | B-trans | yes | — | `New.Data.exists_isSteep (L112)` uses the paper’s cyclotomic admissible-data record (`Data P`). The admissible-data binder appears at L63. Action witness `New.Data.exists_isSteep (L112)` → `numInfPlaces_E` (P.placeMulEquiv). |
| `grh/src/New/Determinant/AuxiliaryForms/DeepLevelVanishing.lean` | 768 | B-direct | yes | — | `New.Exchange.exists_forall_eq_zero_of_petersson_restrict_eq_zero (L639)` uses the fixed tower conductor or its cyclotomic different (`D.cyclotomicConductor`). Action witness `New.Data.exists_eq_zero_of_orthogonal_gridLevelForms (L694)` → `numInfPlaces_E` (P.placeMulEquiv). |
| `grh/src/New/Determinant/AuxiliaryForms/DiagonalTurns.lean` | 672 | B-trans | yes | — | `exists_transfersPeriods_first_last (L650)` uses the paper’s cyclotomic admissible-data record (`Data P`). The admissible-data binder appears at L46. Action witness `exists_transfersPeriods_diagonal (L592)` → `q_eq_pow_orderOf_frobElem` (galOfPlaceInt). |
| `grh/src/New/Determinant/AuxiliaryForms/FirstPath.lean` | 462 | B-trans | yes | — | `exists_isPathDatum_first (L446)` uses the paper’s cyclotomic admissible-data record (`D.MFoldTwist`). The admissible-data binder appears at L51. Action witness `exists_isFlatRestriction (L339)` → `q_eq_pow_orderOf_frobElem` (galOfPlaceInt). |
| `grh/src/New/Determinant/AuxiliaryForms/GridFirstColumns.lean` | 810 | B-trans | yes | — | `exists_isPathDatum_diagonalPeriodForm_eq (L795)` uses the paper’s cyclotomic admissible-data record (`D.MFoldTwist`). The admissible-data binder appears at L68. Action witness `exists_petersson_eq_diagonalPeriodForm (L192)` → `q_eq_pow_orderOf_frobElem` (galOfPlaceInt). |
| `grh/src/New/Determinant/AuxiliaryForms/GridPaths.lean` | 368 | A | — | — | `turn_induction (L341)` uses the module’s abstract local or combinatorial data. Source topic — Monotone paths through two square grids, and their turns. |
| `grh/src/New/Determinant/AuxiliaryForms/LastPath.lean` | 1151 | B-trans | yes | — | `isProportional_lastPathPeriod (L1096)` uses the paper’s cyclotomic admissible-data record (`D.MFoldTwist`). The admissible-data binder appears at L338. Action witness `exists_gridPathMap_eq_ofAlgForm_smul_lastPathChain (L1017)` → `numInfPlaces_E` (P.placeMulEquiv). |
| `grh/src/New/Determinant/AuxiliaryForms/PathData.lean` | 820 | B-trans | yes | — | `IsProportional (L811)` uses the paper’s cyclotomic admissible-data record (`D.m`). The admissible-data binder appears at L56. Action witness `gridChar_det (L367)` → `q_eq_pow_orderOf_frobElem` (galOfPlaceInt). |
| `grh/src/New/Determinant/AuxiliaryForms/RegularParameters.lean` | 165 | A | — | — | `exists_isHCParam_of_hasGap (L153)` uses `Fintype`. Source topic — Weights of regular parameters and bounds on boxes. |
| `grh/src/New/Determinant/AuxiliaryForms/SpanningForms.lean` | 796 | B-direct | yes | — | `sqrt_weylNormSq_lastPathKernel_le (L291)` uses the imaginary-quadratic period or scalar Dirichlet analytic constant (`P.bigOmega`). Action witness `sqrt_weylNormSq_lastPathKernel_le (L291)` → `norm_jet_translate_le` (placePerm). |
| `grh/src/New/Determinant/AuxiliaryForms/Turns.lean` | 1002 | B-trans | yes | — | `exists_transfersPeriods_off_diagonal (L944)` uses the paper’s cyclotomic admissible-data record (`D.m`). The admissible-data binder appears at L71. Action witness `squarePair (L614)` → `exists_zeta_pow_eq` (P.placeMulEquiv). |
| `grh/src/New/Determinant/Chain/ChainNorms.lean` | 807 | B-trans | yes | — | `lowerChainAtLevel_injective (L793)` uses the paper’s cyclotomic admissible-data record (`Data P`). The admissible-data binder appears at L82. Action witness `exists_stdLevelIndex_lastLevel_eq (L720)` → `q_eq_pow_orderOf_frobElem` (galOfPlaceInt). |
| `grh/src/New/Determinant/Chain/Moduli.lean` | 430 | B-trans | yes | — | `CriticalPair.isTameFor_inv_mul_pow (L420)` uses the paper’s cyclotomic admissible-data record (`D.MFoldTwist`). The admissible-data binder appears at L35. Action witness `quotientPair (L271)` → `exists_zeta_pow_eq` (P.placeMulEquiv). |
| `grh/src/New/Determinant/Chain/NormOfChain.lean` | 528 | B-trans | yes | — | `range_goodLift_le (L499)` uses the paper’s cyclotomic admissible-data record (`D.E`). The admissible-data binder appears at L58. Action witness `exists_normDet_goodLift_sq_eq (L122)` → `numInfPlaces_E` (P.placeMulEquiv). |
| `grh/src/New/Determinant/Chain/SquareLaw.lean` | 511 | A | — | — | `SquareLaw.exists_sum_matrixFourier_eq_sum_nextDatum (L477)` uses `Fintype`, `CommRing`. Source topic — The finite square law for theta lifts: special data, matched functions and Fourier form. |
| `grh/src/New/Determinant/Chain/TriangleLifts.lean` | 658 | B-trans | yes | — | `exists_isReversedPair (L645)` uses the paper’s cyclotomic admissible-data record (`D.m`). The admissible-data binder appears at L214. Action witness `isSharp_pointDatum (L359)` → `mem_asIdeal_smul_iff` (galOfPlaceInt). |
| `grh/src/New/Determinant/Chain/TriangleNorms.lean` | 498 | A | — | — | `IsTriangle.exists_inner_weightedChain_eq (L442)` uses `Fintype`, `CommRing`. Source topic — Orders of block triangular groups and Gram forms of chains in triangles. |
| `grh/src/New/Determinant/Exchange/ConeImage.lean` | 475 | A | — | — | `exists_thetaLarge_cone_eq (L453)` is parameterized by the CM field and its stated local or Weil data. Source topic — The image of the cone integral. |
| `grh/src/New/Determinant/Exchange/EquivariantDifference.lean` | 351 | A | — | — | `exists_isEquivariantLift_eq_thetaLarge_sub_smul (L281)` is parameterized by the CM field and its stated local or Weil data. Source topic — The difference in the exchange identity as an equivariant lift. |
| `grh/src/New/Determinant/Exchange/ExplicitMatching.lean` | 939 | A | — | — | `integral_modKernel_matchedPoly_of_isEmpty (L921)` is parameterized by the CM field and its stated local or Weil data. Source topic — Explicit real data: the exchange identity for a definite space with determinant data. |
| `grh/src/New/Determinant/Exchange/LargeTriple.lean` | 1185 | A | — | — | `rowColExchangeIdentity_of_periods (L1164)` is parameterized by the CM field and its stated local or Weil data. Source topic — Parabolic theta terms, equal ranks, and the exchange identity for the large triple. |
| `grh/src/New/Determinant/Exchange/MatchingPartners.lean` | 641 | A | — | — | `mem_sameSectionPairs (L602)` uses `Fintype`, `CommRing`. Source topic — Matched functions, sections over GL cosets and same-section pairs of matrix functions. |
| `grh/src/New/Determinant/Exchange/NegativeIndices.lean` | 514 | A | — | — | `New.Exchange.centreCoeff_eq_zero_of_not_representedBy (L451)` is parameterized by the CM field and its stated local or Weil data. Source topic — Theta coefficients vanish off negative forms. |
| `grh/src/New/Determinant/Exchange/OneSquare.lean` | 1042 | A | — | — | `one_square_identity_of_isEdgeFamily (L965)` is parameterized by the CM field and its stated local or Weil data. Source topic — One square: up then down against down then up. |
| `grh/src/New/Determinant/Exchange/RealVectors.lean` | 788 | A | — | — | `exists_rowColExchangeIdentity_sum (L748)` is parameterized by the CM field and its stated local or Weil data. Source topic — Smooth local Witt theorem and the exchange identity for `V' ⊕ W₁` and `V'`. |
| `grh/src/New/Determinant/Exchange/RemovingPlanes.lean` | 685 | A | — | — | `exists_rowColExchangeIdentity_removing_planes (L646)` is parameterized by the CM field and its stated local or Weil data. Source topic — Change of point and sign, and descent of the exchange identity by removing hyperbolic planes. |
| `grh/src/New/Determinant/Exchange/StableSpacesStandardData.lean` | 848 | A | — | — | `New.Exchange.IsEquivariantLift.apply_eq_zero_of_areMatched (L763)` is parameterized by the CM field and its stated local or Weil data. Source topic — Criteria for a function with a matched function to lie in a stable space; vanishing of lifts. |
| `grh/src/New/Determinant/Exchange/TheoremForPartners.lean` | 1109 | A | — | — | `exchange_identity (L1051)` is parameterized by the CM field and its stated local or Weil data. Source topic — Exchange of theta integrals for matched functions and for data modulo an ideal. |
| `grh/src/New/Determinant/Exchange/VanishingDescends.lean` | 185 | A | — | — | `ThetaLargeVanishes.of_add_planes (L153)` is parameterized by the CM field and its stated local or Weil data. Source topic — Vanishing of theta integrals descends along hyperbolic planes. |
| `grh/src/New/Determinant/Norms/AdjointThetaLift.lean` | 1080 | B-trans | yes | — | `heckePolyOnForms_liftHeckeRoot_singleLift_eq_zero (L1048)` uses the paper’s cyclotomic admissible-data record (`D.E`). The admissible-data binder appears at L251. Action witness `hasLiftHeckePolynomial_singleLift (L1030)` → `q_eq_pow_orderOf_frobElem` (galOfPlaceInt). |
| `grh/src/New/Determinant/Norms/VectorKernel.lean` | 173 | A | — | — | `normalizedDescent_eq_inner_vectorKernelForm (L164)` is parameterized by the CM field and its stated local or Weil data. Source topic — The theta kernel of a descent pair with values in the weight representation. |
| `grh/src/New/Determinant/Twist/FitTwists.lean` | 235 | B-trans | yes | — | `IsRegularFamily (L229)` uses the paper’s cyclotomic admissible-data record (`D.MFoldTwist`). The admissible-data binder appears at L53. Action witness `HasDenominatorsLe (L180)` → `q_eq_pow_orderOf_frobElem` (galOfPlaceInt). |
| `grh/src/New/Determinant/Twist/LongForms.lean` | 250 | B-trans | yes | yes | `integral_forms_long (L214)` uses the paper’s cyclotomic admissible-data record (`D.MFoldTwist`). Tower witness `exists_hasSmallRatios_heightLe_liftDeterminant_div → heightLe_liftDeterminant_ratio → … → notMem_bPlaces_of_two_partners` (D.sparse). The admissible-data binder appears at L35. |

### grh/src/New/OneLift

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh/src/New/OneLift/ComparisonOperator/DeterminantProducts.lean` | 173 | A | — | — | `twoSidedSubst_firstColsCoord (L136)` uses `Fintype`, `Matrix`. Source topic — Products of determinants and first-column coordinates under substitution. |
| `grh/src/New/OneLift/ComparisonOperator/ExchangeData.lean` | 821 | B-direct | yes | — | `shortRows (L197)` uses the fixed tower conductor or its cyclotomic different (`P.conductor_mem_differentIdeal`). Action witness `carrierChar_hasWeight (L276)` → `exists_zeta_pow_eq` (P.placeMulEquiv). |
| `grh/src/New/OneLift/ComparisonOperator/FirstFactors.lean` | 771 | B-direct | yes | — | `sqrt_weylNormSq_smul_eval_stackedDetProdCoords_le (L400)` uses the fixed tower conductor or its cyclotomic different (`P.q₁`). Action witness `exists_isIntegralAndSmall_leftSideSeries (L657)` → `norm_jet_translate_le` (placePerm). |
| `grh/src/New/OneLift/ComparisonOperator/GluedForms.lean` | 634 | A | — | — | `weylGauge_cartanProduct_le (L573)` is parameterized by the CM field and its stated local or Weil data. Source topic — Gluing: the descent of product forms and the denominators. |
| `grh/src/New/OneLift/ComparisonOperator/GluedLattices.lean` | 855 | A | — | — | `exists_isGlued (L790)` is parameterized by the CM field and its stated local or Weil data. Source topic — Gluing: residue rings, divided lattices, the congruence group and glued lattices. |
| `grh/src/New/OneLift/ComparisonOperator/GluingMaps.lean` | 1092 | B-trans | yes | — | `inner_periodLift (L1038)` uses the paper’s cyclotomic admissible-data record (`D.E`). The admissible-data binder appears at L53. Action witness `twistFactor_ne_zero (L1084)` → `numInfPlaces_E` (P.placeMulEquiv). |
| `grh/src/New/OneLift/ComparisonOperator/LineCoordinates.lean` | 764 | B-trans | yes | — | `exists_isHomogeneousOverEntries_smul_stackedDetProdCoords (L700)` uses the paper’s cyclotomic admissible-data record (`D.m`). The admissible-data binder appears at L242. Action witness `hasWeightNormSqLeIf_stackedDetProd (L519)` → `numInfPlaces_E` (P.placeMulEquiv). |
| `grh/src/New/OneLift/ComparisonOperator/OneExchange.lean` | 566 | A | — | — | `stdClassSum_rowStabilizer_eq (L499)` is parameterized by the CM field and its stated local or Weil data. Source topic — One exchange, and class sums at the level of a row stabilizer. |
| `grh/src/New/OneLift/ComparisonOperator/ProductsSpan.lean` | 911 | B-direct | yes | — | `exists_datum_norm_modKernel_sub_polyMatrixCoeff_le (L112)` uses the fixed tower conductor or its cyclotomic different (`D.q₁`). Action witness `integral_mul_sum_choiceFn_eq_zero (L778)` → `mem_asIdeal_smul_iff` (galOfPlaceInt). |
| `grh/src/New/OneLift/ComparisonOperator/ThetaKernelEstimates.lean` | 1054 | B-trans | — | — | `norm_apply_one_le_of_forall_isPeak (L981)` uses the paper’s cyclotomic admissible-data record (`D.Φ`). The admissible-data binder appears at L634. |
| `grh/src/New/OneLift/ComparisonOperator/ThreeExchanges.lean` | 1026 | B-trans | yes | — | `mul_choiceFn_mem_rapidOfLevel (L999)` uses the paper’s cyclotomic admissible-data record (`D.E`). The admissible-data binder appears at L84. Action witness `exchangePair (L142)` → `exists_zeta_pow_eq` (P.placeMulEquiv). |
| `grh/src/New/OneLift/FalseLifts/BottomOfTower.lean` | 1491 | A | — | — | `descentsVanish_of_hyperplaneSumsAnnihilate (L1466)` is parameterized by the CM field and its stated local or Weil data. Source topic — The bottom of the tower: from the block datum to all data. |
| `grh/src/New/OneLift/FalseLifts/HyperbolicPlaneStep.lean` | 479 | A | — | — | `descentsVanish_add_planes (L437)` is parameterized by the CM field and its stated local or Weil data. Source topic — Vanishing of theta descents from W to W plus hyperbolic planes. |
| `grh/src/New/OneLift/FalseLifts/PeriodsOfFalseLifts.lean` | 768 | A | — | — | `DividedSplitting.stdClassSum_inner_productForm_eq_zero (L718)` is parameterized by the CM field and its stated local or Weil data. Source topic — The tower of descents and the periods of false lifts. |
| `grh/src/New/OneLift/HeckeValues/AlgebraicPartIntegrality.lean` | 391 | B-trans | yes | — | `isIntegralMeasure_integralAlgebraicPart (L365)` uses the paper’s cyclotomic admissible-data record (`D.E`). The admissible-data binder appears at L51. Action witness `smul_kernelForm_apply (L129)` → `numInfPlaces_E` (P.placeMulEquiv). |
| `grh/src/New/OneLift/HeckeValues/AlgebraicPartSize.lean` | 525 | B-direct | yes | — | `New.Data.CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize (L338)` uses the imaginary-quadratic period or scalar Dirichlet analytic constant (`P.bigOmega`). Action witness `New.Data.CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize (L338)` (placePerm). |
| `grh/src/New/OneLift/HeckeValues/CentralAction.lean` | 348 | B-trans | — | — | `Selmer.DenominatorLe.norm_inner_starProjection_le (L324)` uses the paper’s cyclotomic admissible-data record (`D.E`). The admissible-data binder appears at L35. |
| `grh/src/New/OneLift/HeckeValues/CharacterLift.lean` | 818 | B-direct | yes | — | `LValueData.map_trivialLift (L733)` uses the imaginary-quadratic period or scalar Dirichlet analytic constant (`P.bigOmega`). Action witness `LValueData.map_trivialLift (L733)` (placePerm). |
| `grh/src/New/OneLift/HeckeValues/CharacterLiftNorm.lean` | 600 | B-trans | yes | — | `lValueData (L85)` uses the paper’s cyclotomic admissible-data record (`D.E`). The admissible-data binder appears at L61. Action witness `trivialLift (L100)` → `numInfPlaces_E` (P.placeMulEquiv). |
| `grh/src/New/OneLift/HeckeValues/PeriodAtOne.lean` | 300 | A | — | — | `detPeriod_insert (L264)` is parameterized by the CM field and its stated local or Weil data. Source topic — The period of a determinant theta kernel (used in rank two for the L-value at z = 1). |
| `grh/src/New/OneLift/HeckeValues/TwistedRatio.lean` | 442 | B-trans | yes | — | `CriticalPair.lValueProd_eq_mul_prod_ratio_sq (L421)` uses the paper’s cyclotomic admissible-data record (`D.E`). The admissible-data binder appears at L65. Action witness `exists_ofAlgForm_trivialLift_eq_smul_lift (L321)` → `numInfPlaces_E` (P.placeMulEquiv). |
| `grh/src/New/OneLift/HeckeValues/TwistedValueHeights.lean` | 1091 | B-trans | yes | yes | `heightLe_inv_heckeValueProd_div (L1066)` uses the paper’s cyclotomic admissible-data record (`D.MFoldTwist`). Tower witness `exists_isTestForm_le_norm_inner_trivialLift → exists_rpow_neg_localPrimeSumTotal_le_norm_coeff → … → notMem_bPlaces_of_two_partners` (D.sparse). The admissible-data binder appears at L68. |
| `grh/src/New/OneLift/LiftVolumeHeight.lean` | 781 | B-trans | yes | yes | `heightLe_liftDeterminant_ratio (L729)` uses the paper’s cyclotomic admissible-data record (`D.MFoldTwist`). Tower witness `heightLe_liftDeterminant_ratio → heightLe_inv_heckeValueProd_div → … → notMem_bPlaces_of_two_partners` (D.sparse). The admissible-data binder appears at L166. |
| `grh/src/New/OneLift/TestedForms.lean` | 622 | A | — | — | `normSqAt_starProjection_le (L591)` is parameterized by the CM field and its stated local or Weil data. Source topic — Point forms, Hecke adjoints and false lifts on the definite space of a descent pair. |

### grh/src/New/Reduction

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh/src/New/Reduction/Data/AdmissibleData.lean` | 362 | B-direct | yes | yes | L58–63 defines IsSparse by ratios and powers in units modulo the prime-to-ℓ part of q₁. New.Data requires that spacing, supplied by Existence L167. L251–252 weights −ν·σ with a scalar Dirichlet prime weight. |
| `grh/src/New/Reduction/Data/Existence.lean` | 925 | B-direct | yes | yes | L119–131 proves the specified projected element has order 2^s. L167–186 places Behrend exponents in its cyclic subgroup to construct the large sparse set. |
| `grh/src/New/Reduction/Data/FieldsAndPlaces.lean` | 526 | B-direct | yes | — | L64 fixes 18480 ∣ q₀, L110 sets q₁ = q₀·towerDeg and L282 identifies infinite places with modular units; the abelian group has a noncyclic quotient modulo 16. Action witness `prod_phi_eq_norm (L514)` (P.galOfPlace). |
| `grh/src/New/Reduction/Data/LevelAndTwists.lean` | 395 | B-direct | yes | — | `targetParameter_eq (L170)` uses the imaginary-quadratic period or scalar Dirichlet analytic constant (`P.bigOmega`). Action witness `untwistedLiftChar_hasWeight (L318)` → `exists_zeta_pow_eq` (P.placeMulEquiv). |
| `grh/src/New/Reduction/Data/Magnitudes.lean` | 612 | B-direct | yes | — | `le_constantBound (L56)` uses the imaginary-quadratic period or scalar Dirichlet analytic constant (`chowlaSelbergConst`). Action witness `hasLogBound_f (L487)` → `numInfPlaces_E` (P.placeMulEquiv). |
| `grh/src/New/Reduction/Data/Sizes.lean` | 239 | B-direct | yes | — | `log_M_div_bigOmega_mem_Icc (L219)` uses the imaginary-quadratic period or scalar Dirichlet analytic constant (`P.bigOmega`). Action witness `f_even (L135)` → `numInfPlaces_E` (P.placeMulEquiv). |
| `grh/src/New/Reduction/IntegralTargetForms.lean` | 120 | B-trans | yes | — | `injective_lift_targetLattice (L113)` uses the paper’s cyclotomic admissible-data record (`D.MFoldTwist`). The admissible-data binder appears at L31. Action witness `targetLattice (L64)` → `q_eq_pow_orderOf_frobElem` (galOfPlaceInt). |
| `grh/src/New/Reduction/Lattices/Colength.lean` | 264 | A | — | — | `IsOntoUpToColength.exists_relLength_le (L257)` uses `Fintype`, `CommRing`. Source topic — Colength of modules, and endomorphisms surjective up to a bounded colength. |
| `grh/src/New/Reduction/Lattices/Heights.lean` | 234 | A | — | — | `neg_le_of_norm_map_le (L225)` uses `Module`. Source topic — The height of a family over all places: products, monotonicity and the product formula. |
| `grh/src/New/Reduction/Lattices/TwistedLattice.lean` | 516 | A | — | — | `covolume_add_index_nonneg (L477)` uses `Fintype`, `Module`. Source topic — Twisted lattices. |
| `grh/src/New/Reduction/MainInequality.lean` | 158 | B-trans | yes | yes | `star_inequality (L87)` uses the paper’s cyclotomic admissible-data record (`Data P`). Tower witness `star_inequality → span_short_integralRamified_eq_top → … → isOntoUpToColength_scaledHeckeOperator` (h_orbits.m_dvd_orderOf). The admissible-data binder appears at L87. |
| `grh/src/New/Reduction/OneSidedBound.lean` | 269 | B-direct | yes | yes | `grh (L239)` uses the specified Dirichlet character or scalar Dirichlet prime weight (`DirichletLNonvanishingRightOfHalf`). Tower witness `eventually_exists_data_scales → eventually_exists_data → … → exists_large_isSparse` (P.exists_orderOf_placeClass_eq). |
| `grh/src/New/Reduction/PrimeSums.lean` | 301 | B-direct | yes | — | L89–114 counts translated a- and b-place fibers using placeClass and multiplication by −ν; L177 gives the two-scale remainder. These are congruence-fiber counts without a Behrend/order witness. Action witness `sum_aPlaces_lambdaKResidueClass_mul_posPart (L114)` (D.placeOfInt). |
| `grh/src/New/Reduction/ShortAndEnough.lean` | 457 | B-direct | yes | yes | `norm_invGainFactor (L153)` uses the specified Dirichlet character or scalar Dirichlet prime weight (`chiK`). Tower witness `exists_colengthDvd_gaugeLe_divisibilityError → exists_err_gaugeLe_compositeLift → … → isOntoUpToColength_scaledHeckeOperator` (h_orbits.m_dvd_orderOf). |
| `grh/src/New/Reduction/Zeros/Criterion.lean` | 91 | B-direct | — | — | `New.LFunction_ne_zero_of_primeRemainder_le (L37)` uses the specified Dirichlet character or scalar Dirichlet prime weight (`primeRemainder`). |
| `grh/src/New/Reduction/Zeros/PrimeError.lean` | 445 | B-direct | — | — | `re_logDerivMean_one (L166)` uses the imaginary-quadratic period or scalar Dirichlet analytic constant (`chowlaSelbergConst`). |
| `grh/src/New/Reduction/Zeros/PrimeNumberTheorem.lean` | 239 | B-direct | — | — | `tendsto_primeRemainder (L233)` uses the specified Dirichlet character or scalar Dirichlet prime weight (`primeRemainder`). |

### grh/src/New/Spanning

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh/src/New/Spanning/Bessel/Average.lean` | 161 | A | — | — | `besselAverage (L154)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — The group of the Bessel period at a real place. |
| `grh/src/New/Spanning/Bessel/Basic.lean` | 1057 | A | — | — | `BesselSystem (L1018)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — Bessel systems at a real place: length and norm bounds, lattice basis, discriminant. |
| `grh/src/New/Spanning/Bessel/CutTailBound.lean` | 465 | A | — | — | `exists_isCutPair_besselAverage (L411)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — The Bessel function at a real place: decay and cut. |
| `grh/src/New/Spanning/Bessel/FillingData.lean` | 552 | B-direct | yes | — | L461 constructs D.filling from the specific admissible D, using its split level primes, D.piN, tower different and local Bessel systems. Action witness `filling (L461)` → `q_eq_pow_orderOf_frobElem` (galOfPlaceInt). |
| `grh/src/New/Spanning/Bessel/GramSection.lean` | 692 | A | — | — | `exists_eq_mul_gramSection_mul (L656)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — The Gram section γ_Z of the frame Gram matrix map on the unitary group G₁. |
| `grh/src/New/Spanning/Bessel/LargeFunction.lean` | 771 | A | — | — | `besselBallVolume_le_of_period (L736)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — Bessel systems of discrete series type and a Bessel function large at a point. |
| `grh/src/New/Spanning/Bessel/MeanValue.lean` | 621 | A | — | — | `lintegral_gramSection_le (L588)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — The mean value inequality over the Gram matrix of two frames. |
| `grh/src/New/Spanning/Bessel/OpenCellBound.lean` | 725 | A | — | — | `New.BesselSystem.exists_isOpenCellBound (L695)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — Bounds near a point of Ω and the open cell bound for a Bessel system. |
| `grh/src/New/Spanning/Bessel/OpenCellPairing.lean` | 274 | A | — | — | `enorm_integral_pairKernel_cut_le (L240)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — One pairing on the open cell, at all places together. |
| `grh/src/New/Spanning/Bessel/Orthonormality.lean` | 217 | A | — | — | `New.IsCutPair.lintegral_sq_inner_cut_le (L183)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — Normalisation of a Bessel function and of its cut. |
| `grh/src/New/Spanning/Bessel/SchurBound.lean` | 323 | A | — | — | `IsBesselFunction.hasSchurBound_of_convolve_eq (L290)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — Schur's bound for a Bessel function and its derivatives. |
| `grh/src/New/Spanning/Bessel/SobolevBound.lean` | 655 | A | — | — | `New.RealPlace.lintegral_gramSection_integral_le (L592)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — Unfolding bounds over G₁ and the L² bound at the section γ_Z via Sobolev. |
| `grh/src/New/Spanning/Frames/BesselVector.lean` | 699 | A | — | — | `enorm_integral_extendedBesselChar_eq_enorm_mul (L663)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — The Bessel vector at the finite places. |
| `grh/src/New/Spanning/Frames/Correlations.lean` | 566 | A | — | — | `partialCorrelation_mul_left (L527)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — The scale, near points and partial correlations. |
| `grh/src/New/Spanning/Frames/Densities.lean` | 713 | A | — | — | `Gauge.integral_psi_mul_floorForm_succ (L700)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — The densities as integrals over pairs of frames. |
| `grh/src/New/Spanning/Frames/Depth.lean` | 917 | A | — | — | `hasMatrixSize_sub_one_of_stableProducts (L890)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — Depth. |
| `grh/src/New/Spanning/Frames/FiberMeasures.lean` | 524 | A | — | — | `HyperbolicBasis.integral_floorQuadricMeasure_top (L476)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — Fiber measures of the standard form, and the top quadric by its last entry. |
| `grh/src/New/Spanning/Frames/FiniteDepth.lean` | 548 | A | — | — | `exists_volume_stableProducts_le (L483)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — Depth, heads and far positions at the finite places. |
| `grh/src/New/Spanning/Frames/FiniteShells.lean` | 730 | A | — | — | `massIntegral_le_main_add_error (L693)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — Shells, decay and mass at the finite places. |
| `grh/src/New/Spanning/Frames/FixedLines.lean` | 897 | A | — | — | `IsFillingData.exists_intermediateGroup_places (L827)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — Groups that fix given vectors at chosen places have a small mass integral. |
| `grh/src/New/Spanning/Frames/Gains.lean` | 1011 | A | — | — | `Gauge.formIntegrandL1Norm_sq_le_of_heads (L955)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — Two frames: separation and the gains at one position. |
| `grh/src/New/Spanning/Frames/Lengths.lean` | 639 | A | — | — | `HasMatrixSize.inv (L628)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — Sizes, lengths and balanced frames. |
| `grh/src/New/Spanning/Frames/Levels.lean` | 849 | A | — | — | `lintegral_partialGroupMeasure_weylElem_inv_mul (L822)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — Place data, floor measures and depth. |
| `grh/src/New/Spanning/Frames/OneFrame.lean` | 790 | A | — | — | `Gauge.headDensity_mul_lintegral_le_mul_pairingNormSq (L705)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — One frame. |
| `grh/src/New/Spanning/Frames/QuadricPlancherel.lean` | 419 | A | — | — | `parseval_heisenbergMeasure_le (L340)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — Plancherel's formula on quadrics. |
| `grh/src/New/Spanning/Frames/QuadricVolumes.lean` | 558 | A | — | — | `Gauge.setLIntegral_sectionMeasure_le (L524)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — Volumes on quadrics and on sections. |
| `grh/src/New/Spanning/Frames/RealBandLimits.lean` | 758 | A | — | — | `exists_hasLocalBounds_of_isCutBessel (L696)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — The normalized cell integral Ξ and the local bounds at ℂ for cut Bessel functions. |
| `grh/src/New/Spanning/Frames/RealPlaceGauge.lean` | 1337 | A | — | — | `RealPlaceSizes.lengthAt_le_of_lengthLeAt (L1321)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — Floor measures at the complex place: Haar measure, place datum and gauge. |
| `grh/src/New/Spanning/Frames/RealShells.lean` | 744 | A | — | — | `norm_floorForm_le (L662)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — Cut Bessel functions at ℂ: integration of the local estimates over shells. |
| `grh/src/New/Spanning/Frames/Shells.lean` | 283 | A | — | — | `Gauge.lintegral_le_of_shells (L243)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — The sum over the shells. |
| `grh/src/New/Spanning/Frames/StandardLevel.lean` | 1009 | A | — | — | `isHaarMeasure_groupMeasure (L988)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — Place data and gauges at a finite place from the lattice of integral vectors. |
| `grh/src/New/Spanning/Frames/TopCorrelation.lean` | 760 | A | — | — | `floorForm_top_eq_integral (L699)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — Scaled orbital integrals of the finite Bessel vector on the floor group. |
| `grh/src/New/Spanning/Frames/TopFloor.lean` | 746 | A | — | — | `sum_lastEntryDensity_nonneg_and_eq_inv_mul_lintegral (L718)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — The density at the last entry. |
| `grh/src/New/Spanning/Frames/TwoGauges.lean` | 435 | A | — | — | `hasMatrixSize_of_isHead (L404)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — Comparing the lengths at two points; minors and heads. |
| `grh/src/New/Spanning/MainTerm/BadTypes.lean` | 274 | A | — | — | `New.re_coeff_one_sub_sum_tupleIdem_le (L228)` uses `Fintype`, `Field`. Source topic — The share of non-allowed polynomials and the bad share. |
| `grh/src/New/Spanning/MainTerm/EnergyEstimate.lean` | 686 | A | — | — | `linkSecondMoment_isOpenElement_le (L631)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — Main-term bound for the second moment over open reductions fixing given vectors. |
| `grh/src/New/Spanning/MainTerm/FillingLevel.lean` | 558 | A | — | — | `exists_isFillingData (L532)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — The place and level of a set of primes, orbit sums and the set of entries. |
| `grh/src/New/Spanning/MainTerm/FiniteSieveSystem.lean` | 332 | A | — | — | `IsFillingData.exists_intermediateGroup_sieveSystem (L280)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — The sieve system at the finite places. |
| `grh/src/New/Spanning/MainTerm/Frequencies.lean` | 282 | A | — | — | `sum_height_inv_cube_le (L253)` uses `Fintype`, `Field`. Source topic — Sums over frequencies. |
| `grh/src/New/Spanning/MainTerm/GlobalSieve.lean` | 1206 | A | — | — | `sieve (L1145)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — One-sided Poisson summation, sums over frequencies, and the sieve over all places. |
| `grh/src/New/Spanning/MainTerm/GlobalToLocal.lean` | 942 | A | — | — | `IsFillingData.scaledOrbitalIntegral_smul_eq_cosetAmplitude (L922)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — Class sums as orbit sums, and unfolding at a set of primes. |
| `grh/src/New/Spanning/MainTerm/KloostermanSum.lean` | 255 | A | — | — | `IntegralPlace.IsLargeLatticeData.besselOrbitalIntegral_besselVector_apply (L216)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — The orbital integral at the finite places is a Kloosterman sum. |
| `grh/src/New/Spanning/MainTerm/SiegelTopBound.lean` | 968 | A | — | — | `IsFillingData.sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity (L846)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — Siegel's formula as an upper bound, and domination of class sums by the density at the last entry. |
| `grh/src/New/Spanning/MainTerm/SieveSystem.lean` | 330 | A | — | — | `SieveSystem.sum_nonneg_and_lowerSemicontinuousAt (L317)` uses `Fintype`, `CommRing`. Source topic — Sieve systems over places: products, positivity and lower semicontinuity. |
| `grh/src/New/Spanning/Multiplicities/EqualMultiplicities.lean` | 412 | B-trans | yes | — | `goodForms_inf_eigenPart_eq_bot_of_eq_bot (L398)` uses the paper’s cyclotomic admissible-data record (`D.Φ`). The admissible-data binder appears at L50. Action witness `trace_mul_tupleIdem_eq (L237)` → `numInfPlaces_E` (P.placeMulEquiv). |
| `grh/src/New/Spanning/Multiplicities/HeckeEigensystems.lean` | 490 | B-trans | — | — | `iSup_eigenPart_eq_top (L464)` uses the paper’s cyclotomic admissible-data record (`Data P`). The admissible-data binder appears at L98. |
| `grh/src/New/Spanning/RemainingTerms/BorderedDeterminant.lean` | 784 | A | — | — | `HasCellRank.maxGauge_eq (L768)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — Links, lifts and gauges of a term. |
| `grh/src/New/Spanning/RemainingTerms/Box.lean` | 341 | A | — | — | `measurableSet_boxedPoints (L334)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — The box. |
| `grh/src/New/Spanning/RemainingTerms/ColumnLattice.lean` | 275 | A | — | — | `exists_isAddFundamentalDomain_columnLattice (L245)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — The covolume of the lattice of columns. |
| `grh/src/New/Spanning/RemainingTerms/Count.lean` | 214 | A | — | — | `sum_pairDiscriminant_inv_le (L187)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — The sum over pairs of near terms. |
| `grh/src/New/Spanning/RemainingTerms/Cut.lean` | 707 | A | — | — | `HasIntegralLifts.isIntMatrix_linkForm (L645)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — The cut: from the lattice of a link to the vectors common to two links. |
| `grh/src/New/Spanning/RemainingTerms/Data.lean` | 153 | A | — | — | `one_le_latticeDisc (L147)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — The data of a term and of a pair of terms. |
| `grh/src/New/Spanning/RemainingTerms/Denominators.lean` | 246 | A | — | — | `HasCellRank.linearIndependent_mkQ_frameImage_and_sup_eq (L231)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — Denominators: bases of `A⁺ / I_γ` and `γ A⁺ / I_γ`. |
| `grh/src/New/Spanning/RemainingTerms/Discriminants.lean` | 734 | A | — | — | `IsLatticeOfRank.tsum_submoduleIndex_inv_pow_le (L725)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — Discriminants of lattices and sums over sublattices. |
| `grh/src/New/Spanning/RemainingTerms/FrameCount.lean` | 737 | A | — | — | `exists_mem_classUnipotent₀_frameImage_mul_eq (L679)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — Frames of near terms: short shared vectors and moves between frames. |
| `grh/src/New/Spanning/RemainingTerms/FrameParts.lean` | 691 | A | — | — | `IsNear.genIndex_frameModulus_le (L674)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — The part in `X₀` of a frame, moves, and lifts of a lattice. |
| `grh/src/New/Spanning/RemainingTerms/FramesOverLattice.lean` | 608 | A | — | — | `encard_setOf_isNearTermAt_and_le_termLattice_le (L585)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — Counting frames over a lattice of small discriminant. |
| `grh/src/New/Spanning/RemainingTerms/Gain.lean` | 921 | A | — | — | `IsNear.levelGauge_le (L867)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — The gain: a discriminant bound for the common lattice of two terms over one block. |
| `grh/src/New/Spanning/RemainingTerms/LatticesOfCorank.lean` | 828 | A | — | — | `sum_discriminant_inv_le (L774)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — Sums over lattices of given corank and small discriminant. |
| `grh/src/New/Spanning/RemainingTerms/LinkLattice.lean` | 842 | A | — | — | `exists_hasLevelLifts_linkDiscSq_le (L795)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — The lattice of a link. |
| `grh/src/New/Spanning/RemainingTerms/LinkVectors.lean` | 466 | A | — | — | `gram_linkVectorPairs (L456)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — The vectors `z⁺` and `Υ_γ⁻¹ z⁺`. |
| `grh/src/New/Spanning/RemainingTerms/OneRealPlace.lean` | 1030 | A | — | — | `RealPlace.frameX₀Part_unipotentOf_inv_mul (L1013)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — The weight of Schur's test at one real place. |
| `grh/src/New/Spanning/RemainingTerms/OrbitSize.lean` | 396 | A | — | — | `prod_pairingBoundSq_le (L368)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — Near terms in the filling theorem: the bound for an orbit, the tail and the open-cell term. |
| `grh/src/New/Spanning/RemainingTerms/OrthogonalLifts.lean` | 505 | A | — | — | `isotropicRowsIndex_mul_dvd_submoduleIndex (L426)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — Orthogonal lifts and the two isotropic lists of a link. |
| `grh/src/New/Spanning/RemainingTerms/SchurOrbit.lean` | 1003 | A | — | — | `tsum_amplitudeMajorant_orbit_le (L963)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — Schur's test for one orbit. |
| `grh/src/New/Spanning/RemainingTerms/SchurTest.lean` | 326 | A | — | — | `lintegral_boxCutoff_le_of_average (L251)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — Schur's test: Cauchy–Schwarz and integration in stages. |
| `grh/src/New/Spanning/RemainingTerms/SiegelLemma.lean` | 685 | A | — | — | `tsum_sublatticeDiscriminant_inv_le (L630)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — Discriminants of sublattices, Siegel's lemma and a height zeta function of subspaces. |
| `grh/src/New/Spanning/RemainingTerms/Size.lean` | 789 | A | — | — | `enorm_amplitudeSum_le_tsum_termSize (L746)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — The orbit bound: a bound for a block of amplitudes; the second moment of a set of terms. |
| `grh/src/New/Spanning/RemainingTerms/Sum.lean` | 836 | A | — | — | `linkSecondMoment_le_of_le_meetNorm (L759)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — The remaining terms: a bound for their sum. |
| `grh/src/New/Spanning/SecondMoment/FewTranslates.lean` | 551 | A | — | — | `finrank_biSup_range_le (L537)` uses `Fintype`, `Module`. Source topic — Few translates fill. |
| `grh/src/New/Spanning/SecondMoment/PositiveType.lean` | 211 | A | — | — | `card_mul_sum_det_eq_zero_le (L153)` uses `Fintype`, `Field`. Source topic — Functions of positive type and singular minors. |
| `grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean` | 368 | B-trans | yes | — | `targetDim_mul_sum_hilbertSchmidtNorm_sq_le (L288)` uses the paper’s cyclotomic admissible-data record (`D.E`). The admissible-data binder appears at L52. Action witness `targetDim_le_card_mul_besselDegree_mul_mass (L93)` → `numInfPlaces_E` (P.placeMulEquiv). |
| `grh/src/New/Spanning/Unfolding/AmplitudeSums.lean` | 953 | A | — | — | `amplitudeSum_besselS_one_eq_ite (L891)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — Sums of amplitudes over blocks. |
| `grh/src/New/Spanning/Unfolding/BesselFormula.lean` | 429 | A | — | — | `exists_besselFn_eq_integral (L375)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — The Bessel function as an integral over `R(F_∞)`. |
| `grh/src/New/Spanning/Unfolding/BesselLevelStructure.lean` | 949 | A | — | — | `eq_one_of_reduceAt_eq_one (L925)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — Bessel data: level subgroup, Eichler maps and strong approximation for the unipotent group. |
| `grh/src/New/Spanning/Unfolding/Climbing.lean` | 1286 | A | — | — | `CharsAgree.exists_hasCellRank (L1269)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — Residue lifts, lattice charts and common flag vectors: which filling terms contribute. |
| `grh/src/New/Spanning/Unfolding/CutoffIntegral.lean` | 749 | A | — | — | `lintegral_classCutoff_eq_unipotentCovolume (L728)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — The Bessel kernel and the integral of a class cutoff over the real unipotent group. |
| `grh/src/New/Spanning/Unfolding/FillingAdmissible.lean` | 785 | B-trans | yes | — | `pow_div_le_pow_sub_one (L734)` uses the paper’s cyclotomic admissible-data record (`D.k`). The admissible-data binder appears at L54. Action witness `relIndex_latticeStabilizer (L338)` → `mem_asIdeal_smul_iff` (galOfPlaceInt). |
| `grh/src/New/Spanning/Unfolding/FrameMass.lean` | 354 | B-trans | yes | — | `prod_frameMass_mul_openCellConst_eq (L329)` uses the paper’s cyclotomic admissible-data record (`D.Φ`). The admissible-data binder appears at L38. Action witness `log_openCellConst (L311)` → `numInfPlaces_E` (P.placeMulEquiv). |
| `grh/src/New/Spanning/Unfolding/Link.lean` | 944 | A | — | — | `termDisc_eq_zero_iff (L929)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — Links of isometries, the link isometry Υ_γ, and invariance under `besselU`. |
| `grh/src/New/Spanning/Unfolding/MomentBounds.lean` | 517 | A | — | — | `sum_secondMoment_le (L441)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — The second moment over the whole group. |
| `grh/src/New/Spanning/Unfolding/Moments.lean` | 1253 | A | — | — | `HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp (L1230)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — The second moments of the operators `P* s P`, and good forms. |
| `grh/src/New/Spanning/Unfolding/Packing.lean` | 538 | A | — | — | `measurable_classCutoff (L530)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — Class cutoffs and counting frames in boxes. |
| `grh/src/New/Spanning/Unfolding/PoincareSeries.lean` | 1027 | A | — | — | `finrank_levelSpace_eq_sourceDim (L1013)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — Poincaré series of fitting spaces, unfolding, Petersson products and source form coordinates. |
| `grh/src/New/Spanning/Unfolding/ReducedGroups.lean` | 631 | A | — | — | `card_reducedImage_besselS (L614)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — The finite groups `Ū`, `H̄` and `R̄`. |
| `grh/src/New/Spanning/Unfolding/ReducedPoints.lean` | 670 | A | — | — | `IsResidueDomain.isBoxPartitionOfUnity (L637)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — Eichler-type unipotent elements, colouring bounds and reduced points. |
| `grh/src/New/Spanning/Unfolding/SeriesPeriod.lean` | 755 | B-trans | yes | — | `besselPoint (L733)` uses the paper’s cyclotomic admissible-data record (`D.E`). The admissible-data binder appears at L684. Action witness `poincare_eq_poincareMap_comp (L749)` → `q_eq_pow_orderOf_frobElem` (galOfPlaceInt). |
| `grh/src/New/Spanning/Unfolding/Setup.lean` | 761 | A | — | — | L58 defines Filling over arbitrary E [CMType E] and Shape, with split level data, a principal different and Bessel systems as hypotheses. The theorem code can use another supplied filling unchanged. |
| `grh/src/New/Spanning/Unfolding/SquareExpansion.lean` | 698 | A | — | — | `secondMoment_compl_besselS_le (L644)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — The expansion of the squares and the second moment near the Bessel subgroup. |
| `grh/src/New/Spanning/Unfolding/TermStructure.lean` | 897 | A | — | — | `CharsAgree.normOnePairOccursFrom_zero (L885)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — The structure of a term. |
| `grh/src/New/Spanning/Unfolding/Terms.lean` | 628 | A | — | — | `isIntegral_frameProducts (L618)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — Near terms in the filling theorem: frames, cell ranks, nearness and integrality. |

### grh/src/New/UpperBound

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh/src/New/UpperBound/Divisibility/ChainDatumExpansion.lean` | 435 | B-trans | yes | — | `IsChainDatum.isWeakChainDatum (L421)` uses the paper’s cyclotomic admissible-data record (`D.m`). The admissible-data binder appears at L42. Action witness `TameChar.M_mul_normQ_notMem_of_N_mem (L316)` → `q_eq_pow_orderOf_frobElem` (galOfPlaceInt). |
| `grh/src/New/UpperBound/Divisibility/ChainValuation.lean` | 456 | B-trans | yes | — | `weylGauge_le_one_iff_mem_span (L416)` uses the paper’s cyclotomic admissible-data record (`Data P`). The admissible-data binder appears at L61. Action witness `GaugeLe.restrictToY_of_diag (L296)` → `q_eq_pow_orderOf_frobElem` (galOfPlaceInt). |
| `grh/src/New/UpperBound/Divisibility/ColengthAtLevel.lean` | 292 | B-trans | yes | — | `exists_colengthDvd_upIntegralForms_pow (L273)` uses the paper’s cyclotomic admissible-data record (`D.m`). The admissible-data binder appears at L73. Action witness `colengthDvd_integralFormsAt_diagPointN (L159)` → `exists_smul_eq_or_star` (galOfPlaceInt). |
| `grh/src/New/UpperBound/Divisibility/HeckeEdges.lean` | 868 | B-trans | yes | — | `isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle (L769)` uses the paper’s cyclotomic admissible-data record (`Data P`). The admissible-data binder appears at L590. Action witness `isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle (L769)` → `q_eq_pow_orderOf_frobElem` (galOfPlaceInt). |
| `grh/src/New/UpperBound/Divisibility/JetExponent.lean` | 560 | B-direct | yes | — | `localPrimeSum_add_le_mul_tsum_partnerTerm_add (L417)` uses the congruence-class coordinates or integer action on infinite places (`D.placeOfInt`). Action witness `le_divisibilityBound (L504)` (P.partner). |
| `grh/src/New/UpperBound/Divisibility/LocalDivisibility.lean` | 528 | B-direct | yes | yes | `exists_err_gaugeLe_compositeLift (L494)` uses the specified Dirichlet character or scalar Dirichlet prime weight (`chiK`). Tower witness `isOntoUpToColength_prod_scaledHeckeOperator_pow → isOntoUpToColength_scaledHeckeOperator` (h_orbits.m_dvd_orderOf). |
| `grh/src/New/UpperBound/Divisibility/MarkOperator.lean` | 416 | B-direct | yes | yes | `dvd_letterEmbedding_sub_pow (L230)` uses the specified Dirichlet character or scalar Dirichlet prime weight (`chiK`). Tower witness `isOntoUpToColength_scaledHeckeOperator` (h_orbits.m_dvd_orderOf). |
| `grh/src/New/UpperBound/Divisibility/MarkedPrimes.lean` | 560 | B-direct | yes | yes | `inducedPlace_eq_or_star_iff (L255)` uses the specified Dirichlet character or scalar Dirichlet prime weight (`chiK`). Tower witness `hasExceptionalOrbits` (m_dvd_orderOf). |
| `grh/src/New/UpperBound/Divisibility/SetupAtLevel.lean` | 333 | B-trans | yes | — | `upOperator_mem_sourceForm (L290)` uses the paper’s cyclotomic admissible-data record (`D.E`). The admissible-data binder appears at L30. Action witness `isSplitLevel_nonInducedPlaces (L48)` → `exists_smul_eq_or_star` (galOfPlaceInt). |
| `grh/src/New/UpperBound/Divisibility/ValuationAtLevel.lean` | 561 | B-direct | yes | — | `exists_mem_inducedPlace_one_le_norm (L100)` uses the fixed tower conductor or its cyclotomic different (`not_dvd_q₁_mul_d_of_modEq_one`). Action witness `liftInPairs_gluedDoubleLiftDatum (L361)` → `exists_smul_eq_or_star` (galOfPlaceInt). |
| `grh/src/New/UpperBound/Divisibility/ValuationAtNonSplitPrimes.lean` | 1029 | B-direct | yes | yes | `IsMarked.neighborCharge_ne_zero_or_partner (L141)` uses the specified Dirichlet character or scalar Dirichlet prime weight (`chiK`). Tower witness `exists_q_eq_sq` (hΛ.isExceptional.m_dvd_orderOf). |
| `grh/src/New/UpperBound/ElementaryDivisors/AveragingMap.lean` | 622 | A | — | — | `exists_average_mem_defectConditions_and_dvd_sub (L579)` uses the given local Frobenius cycle on residue embeddings. Its cyclic index is internal to a local lemma. Source topic — Averaging: removing the terms of large defect in all Levi translates at once. |
| `grh/src/New/UpperBound/ElementaryDivisors/DefectCount.lean` | 987 | A | — | — | `FrobeniusCycle.index_mul_finrank_defectConditions_le (L939)` uses the given local Frobenius cycle on residue embeddings. Its cyclic index is internal to a local lemma. Source topic — The dimension of the forms of bounded defect. |
| `grh/src/New/UpperBound/ElementaryDivisors/Depth.lean` | 799 | A | — | — | `New.FrobeniusCycle.sum_finrank_deepForms_le (L755)` uses the given local Frobenius cycle on residue embeddings. Its cyclic index is internal to a local lemma. Source topic — Few forms have only deep translates. |
| `grh/src/New/UpperBound/ElementaryDivisors/Edges.lean` | 813 | A | — | — | `IsEdgePairing.pow_dvd_pairing_letterRep (L793)` uses the given local Frobenius cycle on residue embeddings. Its cyclic index is internal to a local lemma. Source topic — Edges, halfway lattices and duality. |
| `grh/src/New/UpperBound/ElementaryDivisors/ElementaryDivisorTheorem.lean` | 1250 | A | — | — | `elementary_divisors_length (L1230)` uses the given local Frobenius cycle on residue embeddings. Its cyclic index is internal to a local lemma. Source topic — Elementary divisors of the edge Hecke operator. |
| `grh/src/New/UpperBound/ElementaryDivisors/FrobeniusFactors.lean` | 821 | A | — | — | `degree_le_of_coeff_substitutionOperator (L793)` uses the given local Frobenius cycle on residue embeddings. Its cyclic index is internal to a local lemma. Source topic — The substitution by Frobenius powers of generic matrices; weight and defect. |
| `grh/src/New/UpperBound/ElementaryDivisors/InvariantAverage.lean` | 971 | A | — | — | `exists_isAverage (L946)` uses `Fintype`, `CommRing`. Source topic — An average on polynomials in the entries of a matrix. |
| `grh/src/New/UpperBound/ElementaryDivisors/PieriCone.lean` | 531 | A | — | — | `prod_mul_volume_real_inter_degreeSlab (L499)` uses `Fintype`, `Module`. Source topic — The Pieri cone, the step map and the slab: interlacing and volume of the cone. |
| `grh/src/New/UpperBound/ElementaryDivisors/RootLemma.lean` | 1069 | A | — | — | `FrobeniusCycle.weight_defectWeight_nonpos_of_least (L1056)` uses the given local Frobenius cycle on residue embeddings. Its cyclic index is internal to a local lemma. Source topic — Gauss filtrations, Stepanov's count and the root lemma. |
| `grh/src/New/UpperBound/ElementaryDivisors/TwistingData.lean` | 445 | A | — | — | `abs_weight_defectWeight_le (L410)` uses the given local Frobenius cycle on residue embeddings. Its cyclic index is internal to a local lemma. Source topic — Frobenius cycles, the twisted action of GL_k(W), depth and defect. |
| `grh/src/New/UpperBound/Kernels/DefiniteKernelSize.lean` | 374 | B-direct | yes | — | `hasConjugateGrowth_of_isHomogeneous (L227)` uses the imaginary-quadratic period or scalar Dirichlet analytic constant (`P.bigOmega`). Action witness `norm_modKernelScale_mul_modKernelStdSpace_le (L282)` → `norm_jet_translate_le` (placePerm). |
| `grh/src/New/UpperBound/Kernels/JetConjugatesAndBounds.lean` | 896 | B-direct | yes | — | `Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination (L876)` uses the imaginary-quadratic period or scalar Dirichlet analytic constant (`P.bigOmega`). Action witness `Parameters.norm_jet_translate_le (L615)` (placePerm). |
| `grh/src/New/UpperBound/Kernels/ThetaLiftGauge.lean` | 562 | B-direct | yes | — | `mem_raises_predictedDivisibility (L335)` uses the specified Dirichlet character or scalar Dirichlet prime weight (`chiK`). Action witness `mem_raises_predictedDivisibility (L335)` (P.partner). |
| `grh/src/New/UpperBound/Objects/AuxiliaryPair.lean` | 1141 | A | — | — | `card_GL_levelModulus (L1131)` is parameterized by the CM field and its stated local or Weil data. Source topic — Descent pairs: descent data for theta lifts to definite unitary groups. |
| `grh/src/New/UpperBound/Objects/CharactersAtLevel.lean` | 200 | B-trans | yes | — | `doubleLiftChain_eq_zero_of_ramified (L177)` uses the paper’s cyclotomic admissible-data record (`D.ramifiedSourceForms`). The admissible-data binder appears at L37. Action witness `liftKernel_omega_scaling (L73)` → `q_eq_pow_orderOf_frobElem` (galOfPlaceInt). |
| `grh/src/New/UpperBound/Objects/Columns.lean` | 1012 | B-trans | yes | — | `IsWeakChainDatum (L1001)` uses the paper’s cyclotomic admissible-data record (`D.m`). The admissible-data binder appears at L586. Action witness `card_piNPlaces (L623)` → `mem_asIdeal_smul_iff` (galOfPlaceInt). |
| `grh/src/New/UpperBound/Objects/InsertBlock.lean` | 336 | A | — | — | `IsParam.isBlockRule_neg_insert_of_up (L311)` uses `Fintype`. Source topic — Inserting a block into a parameter. |
| `grh/src/New/UpperBound/Objects/LabelsAndIndexTypes.lean` | 427 | B-trans | — | — | `chosenPlace (L334)` uses the paper’s cyclotomic admissible-data record (`D.E`). The admissible-data binder appears at L242. |
| `grh/src/New/UpperBound/Objects/LiftChains.lean` | 628 | B-direct | yes | — | `chiMLocal_zpow_ne_one_iff_isChosen (L577)` uses the fixed tower conductor or its cyclotomic different (`P.q₁`). Action witness `nonempty_infinitePlace_equiv_chosenPlace (L377)` → `mem_asIdeal_smul_iff` (galOfPlaceInt). |
| `grh/src/New/UpperBound/Objects/LiftLawsModuloN.lean` | 936 | A | — | — | `compUpTo_gluedLift_eq_smul (L895)` is parameterized by the CM field and its stated local or Weil data. Source topic — Direct and mirror data modulo `N`, and the operator `Up`. |
| `grh/src/New/UpperBound/Objects/Parameters.lean` | 991 | B-trans | yes | — | `paramsCorrespond_leftPair (L972)` uses the paper’s cyclotomic admissible-data record (`Data P`). The admissible-data binder appears at L47. Action witness `three_mul_halfGap_le_abs_targetParameter_add_liftWeight (L658)` → `numInfPlaces_E` (P.placeMulEquiv). |
| `grh/src/New/UpperBound/Objects/PoincareMap.lean` | 259 | B-trans | — | — | `integral_mul_poincareAt (L215)` uses the paper’s cyclotomic admissible-data record (`D.E`). The admissible-data binder appears at L142. |
| `grh/src/New/UpperBound/Objects/RowChain.lean` | 457 | B-trans | yes | — | `lowerChain_principalRep (L419)` uses the paper’s cyclotomic admissible-data record (`D.m`). The admissible-data binder appears at L57. Action witness `lowerChain_principalRep (L419)` → `q_eq_pow_orderOf_frobElem` (galOfPlaceInt). |
| `grh/src/New/UpperBound/Objects/Rows.lean` | 874 | B-trans | yes | — | `fitsParams_descentPair (L841)` uses the paper’s cyclotomic admissible-data record (`D.r`). The admissible-data binder appears at L59. Action witness `isSplitSquarefree_piNIdele (L154)` → `q_eq_pow_orderOf_frobElem` (galOfPlaceInt). |
| `grh/src/New/UpperBound/Objects/Weights.lean` | 659 | B-trans | yes | — | `sum_branchExponent (L649)` uses the paper’s cyclotomic admissible-data record (`D.Φ`). The admissible-data binder appears at L46. Action witness `targetParameter_k_sub_one_add (L389)` → `numInfPlaces_E` (P.placeMulEquiv). |
| `grh/src/New/UpperBound/Seesaw/AdmissibleCombinations.lean` | 907 | B-trans | — | — | `Parameters.norm_finMultiplier_eq_one (L451)` uses the parameters of the fixed imaginary-quadratic/cyclotomic family (`Parameters.`). |
| `grh/src/New/UpperBound/Seesaw/AdmissibleEvaluation.lean` | 812 | A | — | — | `matchesDenominators_lastDoubleLift (L789)` is parameterized by the CM field and its stated local or Weil data. Source topic — Finite evaluation of edge pairs takes translates of the vacuum to admissible combinations. |
| `grh/src/New/UpperBound/Seesaw/Cut.lean` | 373 | B-trans | yes | — | `isAdmissibleCombination_cutSum (L356)` uses the paper’s cyclotomic admissible-data record (`D.E`). The admissible-data binder appears at L32. Action witness `smul_mem_cutPoints_iff (L182)` → `q_eq_pow_orderOf_frobElem` (galOfPlaceInt). |
| `grh/src/New/UpperBound/Seesaw/EdgePairEvaluation.lean` | 1199 | B-trans | yes | — | `residueMatrixCount (L1183)` uses the paper’s cyclotomic admissible-data record (`D.m`). The admissible-data binder appears at L1138. Action witness `gradingY (L1144)` → `q_eq_pow_orderOf_frobElem` (galOfPlaceInt). |
| `grh/src/New/UpperBound/Seesaw/Frequency.lean` | 346 | A | — | — | `smul_map_stringMapFin_latticePlus_le (L307)` is parameterized by the CM field and its stated local or Weil data. Source topic — The shift at a nonzero constant term maps lattices into lattices. |
| `grh/src/New/UpperBound/Seesaw/GluedLevel.lean` | 165 | A | — | — | `Grading.inclXFin_mem_levelOf (L138)` is parameterized by the CM field and its stated local or Weil data. Source topic — Congruence levels inside the stabilizer of a glued lattice. |
| `grh/src/New/UpperBound/Seesaw/GoodDatum.lean` | 575 | B-trans | yes | — | `exists_isAdmissibleCombination_gluedVacuum (L535)` uses the paper’s cyclotomic admissible-data record (`D.E`). The admissible-data binder appears at L40. Action witness `isAdmissibleEval_doubleLiftEvalY (L167)` → `q_eq_pow_orderOf_frobElem` (galOfPlaceInt). |
| `grh/src/New/UpperBound/Seesaw/IntegralAsCosetSum.lean` | 426 | A | — | — | `_root_.New.Grading.exists_integral_eq_sum_over_cut (L367)` is parameterized by the CM field and its stated local or Weil data. Source topic — Integrals over a quotient as finite sums over cosets with controlled multiplicity. |
| `grh/src/New/UpperBound/Seesaw/LevelIdeles.lean` | 154 | B-trans | yes | — | `chosenLevel_inf_trivialOn_le (L140)` uses the paper’s cyclotomic admissible-data record (`D.E`). The admissible-data binder appears at L40. Action witness `absNorm_piM (L44)` → `q_eq_pow_orderOf_frobElem` (galOfPlaceInt). |
| `grh/src/New/UpperBound/Seesaw/NeighbourLattice.lean` | 1041 | A | — | — | `existsUnique_sub_neighbourCosetRep_mem (L996)` is parameterized by the CM field and its stated local or Weil data. Source topic — The neighbour lattice of a pair of edges. |
| `grh/src/New/UpperBound/Seesaw/NeighbourVacuum.lean` | 379 | A | — | — | `isAdmissibleCombination_finHeisenbergOp_sum_neighbourCosetRep (L318)` is parameterized by the CM field and its stated local or Weil data. Source topic — The vacuum of the neighbour lattice. |
| `grh/src/New/UpperBound/Seesaw/Sandwich.lean` | 267 | A | — | — | `SpansLattice.hasBoundedOrbit_zero (L253)` is parameterized by the CM field and its stated local or Weil data. Source topic — Bounds for the lattices of points on graded spaces. |
| `grh/src/New/UpperBound/Seesaw/SeesawIdentity.lean` | 666 | B-trans | yes | — | `seesaw_identity (L624)` uses the paper’s cyclotomic admissible-data record (`Data P`). The admissible-data binder appears at L62. Action witness `exists_isAdmissibleCombination_seesawDatum (L592)` → `numInfPlaces_E` (P.placeMulEquiv). |
| `grh/src/New/UpperBound/Seesaw/StandardLines.lean` | 569 | A | — | — | `odd_and_exists_place_of_notMem_latticeMinus (L557)` is parameterized by the CM field and its stated local or Weil data. Source topic — The standard lattice of a graded space, line by line. |
| `grh/src/New/UpperBound/Seesaw/UnfoldingStages.lean` | 1170 | B-trans | yes | — | `hasLatticeBounds_of_unfoldStage_ne_zero (L1104)` uses the paper’s cyclotomic admissible-data record (`D.E`). The admissible-data binder appears at L560. Action witness `unfoldStage_eq_zero_of_latticeSplitsAt (L1069)` → `q_eq_pow_orderOf_frobElem` (galOfPlaceInt). |
| `grh/src/New/UpperBound/Size/ArchimedeanSize.lean` | 565 | B-direct | yes | — | `sum_rowSizeSum_le (L290)` uses the imaginary-quadratic period or scalar Dirichlet analytic constant (`P.bigOmega`). Action witness `two_mul_sum_gain_mul_log (L146)` → `primeSum_eq_sum_localPrimeSum` (D.placeOfInt). |
| `grh/src/New/UpperBound/Size/ClassCount.lean` | 190 | A | — | — | `New.Space.card_stdClasses_le (L122)` is parameterized by the CM field and its stated local or Weil data. Source topic — Explicit bound for the number of classes in the genus. |
| `grh/src/New/UpperBound/Size/Estimates.lean` | 399 | B-direct | yes | — | `jetSize_le_add (L225)` uses the imaginary-quadratic period or scalar Dirichlet analytic constant (`P.bigOmega`). Action witness `primeSum_eq_sum_localPrimeSum (L107)` (D.placeOfInt). |
| `grh/src/New/UpperBound/Size/ShortColumns.lean` | 1017 | B-direct | yes | — | L72–83 defines the local partner prime sum; L113–123 introduces order, exceptional primes and collisions. The m-divisibility conclusion for that order is in MarkedPrimes L150. Action witness `IsCollision (L123)` (D.placeOfInt). |

### grh-compact/src/New

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/New/Main.lean` | 204 | B-direct | yes | yes | L149 uses exists_data to bound primeError; L174 specializes the Dirichlet character through modulus 18480q. The exists_data proof uses the cyclic-coset Behrend construction. |

### grh-compact/src/New/Columns

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/New/Columns/ChainValuation.lean` | 338 | B-trans | yes | — | `IsGoodDatum.gaugeLe_chain (L324)` uses the paper’s cyclotomic admissible-data record (`D.columnLevel`). The admissible-data binder appears at L86. Action witness `span_short_ramifiedColumns (L251)` → `nonempty_infinitePlace_equiv_finPlace` (galOfPlaceInt). |
| `grh-compact/src/New/Columns/ColumnDefs.lean` | 101 | B-trans | yes | — | `borderU (L88)` uses the paper’s cyclotomic admissible-data record (`D.E`). The admissible-data binder appears at L19. Action witness `card_piPlaces (L35)` → `nonempty_infinitePlace_equiv_finPlace` (galOfPlaceInt). |
| `grh-compact/src/New/Columns/JetExponentBound.lean` | 221 | B-direct | yes | yes | `Data.le_jetExponent (L168)` uses the specified Dirichlet character or scalar Dirichlet prime weight (`chiK`). Tower witness `exists_isMarked` (h.m_dvd_orderOf). |
| `grh-compact/src/New/Columns/LocalStatement.lean` | 307 | B-direct | yes | yes | `Data.weylNormSq_Bmu_le (L201)` uses the imaginary-quadratic period or scalar Dirichlet analytic constant (`P.bigOmega`). Tower witness `exists_hecke_transfer` (m_dvd_orderOf). |
| `grh-compact/src/New/Columns/MarkedPrimeType.lean` | 67 | B-direct | yes | yes | `IsMarked.hasType_markOperator (L15)` uses the congruence-class coordinates or integer action on infinite places (`D.placeOfInt`). Tower witness `hasType_markOperator` (m_dvd_orderOf). |
| `grh-compact/src/New/Columns/SizeEstimates.lean` | 103 | B-direct | — | — | `jetSize_le_add (L55)` uses the imaginary-quadratic period or scalar Dirichlet analytic constant (`P.bigOmega`). |
| `grh-compact/src/New/Columns/TwistedHeckeType.lean` | 239 | B-direct | yes | — | `Data.name_lastColDatum_mem_raises (L46)` uses the fixed tower conductor or its cyclotomic different (`not_dvd_N₁_mul_d_of_modEq_one`). Action witness `Data.gaugeLe_Bmu_at_N (L113)` → `inducedPlace_mul` (phi_mul). |

### grh-compact/src/New/Core

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/New/Core/ClassCountBound.lean` | 37 | A | — | — | `Space.card_classes_le (L14)` is parameterized by the CM field and its stated local or Weil data. Source topic — Crude explicit bound for the class number of the standard unimodular hermitian genus. |
| `grh-compact/src/New/Core/ModuleIndex.lean` | 73 | A | — | — | `IndexDvd.of_det_dvd (L68)` uses `Fintype`, `CommRing`. Source topic — Index of a submodule bounded via determinants; multiplicativity; operators onto up to small index. |

### grh-compact/src/New/Curve

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/New/Curve/ConjugateGenerator.lean` | 85 | B-direct | yes | — | `exists_isJetConjugate_generator (L26)` uses the imaginary-quadratic period or scalar Dirichlet analytic constant (`P.bigOmega`). Action witness `exists_isJetConjugate_generator (L26)` (placePerm). |
| `grh-compact/src/New/Curve/ConjugatesOfJets.lean` | 225 | B-direct | yes | — | `exists_semilinear_isJetConjugate (L164)` uses the imaginary-quadratic period or scalar Dirichlet analytic constant (`P.bigOmega`). Action witness `exists_semilinear_isJetConjugate (L164)` (placePerm). |
| `grh-compact/src/New/Curve/DepthPairs.lean` | 146 | B-direct | yes | yes | `exists_hasLargeSplit_of_pairs (L101)` uses the specified Dirichlet character or scalar Dirichlet prime weight (`chiK`). Tower witness `exists_isFrobPacking` (D.three_term). |
| `grh-compact/src/New/Curve/FormalParameter.lean` | 248 | B-direct | — | — | `CMLattice.exists_formal_parameter (L132)` uses the specified Dirichlet character or scalar Dirichlet prime weight (`chiK`). |
| `grh-compact/src/New/Curve/FrameSections.lean` | 126 | B-direct | yes | — | `Parameters.omega₀_mem_cmCurve_lattice (L76)` uses the chosen imaginary quadratic field or its integral CM model (`QuadField`). Action witness `Parameters.exists_finitePart_of_isTightFrame (L89)` → `coe_trace_eq_sum` (phi_mul). |
| `grh-compact/src/New/Curve/IntegralVacuum.lean` | 98 | B-direct | yes | — | `Parameters.norm_intVacuum_le (L77)` uses the fixed tower conductor or its cyclotomic different (`P.N₁`). Action witness `Parameters.norm_intVacuum_le (L77)` → `exists_isJetConjugate_generator` (placePerm). |
| `grh-compact/src/New/Curve/JetDivisibility.lean` | 111 | A | — | — | L24 and L65 quantify over finite Φ and an arbitrary partner map pr. The frame and Schur-jet estimates accept that map as input, including maps supplied by another construction. |
| `grh-compact/src/New/Curve/KatzDivisibility.lean` | 42 | B-direct | — | — | `CMLattice.katz_divisibility_limit (L15)` uses the chosen imaginary quadratic field or its integral CM model (`PrimeSevenModEight`). |
| `grh-compact/src/New/Curve/LiveSum.lean` | 102 | B-direct | yes | — | L19–24 weights non-split primes at (−p^e)·σ. L53–61 defines the order of a single residue element and collisions; the large-order divisibility for served primes is proved separately in Columns/JetExponentBound. Action witness `IsCollision (L61)` (D.placeOfInt). |
| `grh-compact/src/New/Curve/PeriodDefs.lean` | 51 | B-direct | yes | — | `Parameters.periodFactor (L46)` uses the imaginary-quadratic period or scalar Dirichlet analytic constant (`P.cmCurve.chowla_selberg`). Action witness `Parameters.norm_gal_vacuumRoot (L19)` → `prod_phi_eq_norm` (galOfPlace). |
| `grh-compact/src/New/Curve/ThetaProducts.lean` | 143 | B-direct | yes | — | L59–75 compares Frobenius with the place (−p^j)·v. L86–92 uses that identification for theta products; no high-order generator or thick-set spacing enters here. Action witness `thetaProducts_normal_form (L86)` (P.placeOfInt). |
| `grh-compact/src/New/Curve/TightFrameExists.lean` | 148 | B-direct | yes | — | `Parameters.norm_iota_periodFactor (L36)` uses the imaginary-quadratic period or scalar Dirichlet analytic constant (`P.cmCurve.chowla_selberg`). Action witness `Parameters.norm_iota_periodFactor (L36)` (galOfPlaceInt). |

### grh-compact/src/New/Data

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/New/Data/AdmissibleData.lean` | 151 | B-direct | yes | yes | The Data record’s three_term field at L36 imposes a no-three-term condition after projecting thick places to 2-power units. DataExist L86 supplies it. L138 defines the weighted scalar prime sum. |
| `grh-compact/src/New/Data/ChosenPlaceLevels.lean` | 98 | B-direct | yes | — | `v_N_eq_exp_neg_one (L26)` uses the fixed tower conductor or its cyclotomic different (`Parameters.not_dvd_N₁_mul_d_of_modEq_one`). Action witness `chosenEquiv (L18)` → `nonempty_infinitePlace_equiv_finPlace` (galOfPlaceInt). |
| `grh-compact/src/New/Data/DataExist.lean` | 108 | B-direct | yes | yes | L20 imposes an order bound on the image of one generator. L86–91 applies the cyclic-coset Behrend construction to obtain thick places. |
| `grh-compact/src/New/Data/Different.lean` | 366 | B-direct | yes | — | L23–28 fixes 18480 ∣ N₀; L44 multiplies by towerDeg; the modular-unit identification defines the place coordinates and the cyclotomic different. Action witness `Parameters.prod_phi_eq_norm (L249)` (galOfPlace). |
| `grh-compact/src/New/Data/Magnitudes.lean` | 213 | B-direct | yes | — | `placeClass_of_thick (L34)` uses the congruence-class coordinates or integer action on infinite places (`placeClass_of_thick`). Action witness `placeClass_of_thick (L34)` (placeClass_of_thick). |
| `grh-compact/src/New/Data/Weights.lean` | 54 | B-trans | — | — | `nominalWeight_mem_Icc (L14)` uses the paper’s cyclotomic admissible-data record (`D.logX`). The admissible-data binder appears at L11. |
| `grh-compact/src/New/Data/WeilDataOfE.lean` | 243 | B-direct | yes | — | `chiK_eq_one_of_modEq_one (L137)` uses the specified Dirichlet character or scalar Dirichlet prime weight (`chiK`). Action witness `nonempty_infinitePlace_equiv_finPlace (L178)` (galOfPlaceInt). |

### grh-compact/src/New/DiscreteSeries

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/New/DiscreteSeries/BesselExistence.lean` | 225 | A | — | — | `exists_isBesselFunction (L185)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. |
| `grh-compact/src/New/DiscreteSeries/GaussianShape.lean` | 99 | A | — | — | `dsCoeff_gaussian_shape (L48)` uses `Fintype`, `Matrix`. Source topic — Near 1 the coefficient is explicit phase times real factor, uniform error. |
| `grh-compact/src/New/DiscreteSeries/MinorExpansion.lean` | 109 | A | — | — | `exists_principalMinor_eq_exp (L49)` uses `Fintype`, `Matrix`. Source topic — Second-order expansion of log principal minors near 1 with absolute error constants. |
| `grh-compact/src/New/DiscreteSeries/RestrictionLemma.lean` | 243 | A | — | — | `IsSteep.exists_isTwoFactor_restriction (L200)` is parameterized by the CM field and its stated local or Weil data. |
| `grh-compact/src/New/DiscreteSeries/TwoFactorSetup.lean` | 148 | A | — | — | `IsTwoFactor.exists_near_one (L119)` uses `Fintype`, `Matrix`. Source topic — Steep parameters, phase cancellation; integrand is large only near diagonal U(X). |

### grh-compact/src/New/Endgame

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/New/Endgame/LongForms.lean` | 92 | B-trans | yes | yes | `Data.exists_family_covolumeSq_le (L78)` uses the paper’s cyclotomic admissible-data record (`Data P`). Tower witness `exists_family_covolumeSq_le → short_forms → … → exists_isMarked` (h.m_dvd_orderOf). The admissible-data binder appears at L13. |
| `grh-compact/src/New/Endgame/OneSidedCriterion.lean` | 99 | B-direct | — | — | `entireL_ne_zero_of_primeError_le (L28)` uses the specified Dirichlet character or scalar Dirichlet prime weight (`primeError`). |
| `grh-compact/src/New/Endgame/PrimeError.lean` | 111 | B-direct | — | — | `re_logDerivMean_one (L52)` uses the imaginary-quadratic period or scalar Dirichlet analytic constant (`chowlaSelbergConst`). |
| `grh-compact/src/New/Endgame/ShortAndEnough.lean` | 178 | B-direct | yes | yes | `Data.remainder_eq (L86)` uses the imaginary-quadratic period or scalar Dirichlet analytic constant (`chowlaSelbergConst`). Tower witness `short_forms → exists_indexDvd_Bmu_divisible → exists_isMarked` (h.m_dvd_orderOf). |

### grh-compact/src/New/Exchange

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/New/Exchange/AlgebraicPartConjugates.lean` | 81 | B-direct | yes | — | `Data.Pair.log_norm_map_norm_sq_trivialLift (L52)` uses the imaginary-quadratic period or scalar Dirichlet analytic constant (`bigOmega_pos`). Action witness `Data.Pair.log_norm_map_norm_sq_trivialLift (L52)` (placePerm_spec). |
| `grh-compact/src/New/Exchange/AlgebraicPartDefs.lean` | 255 | B-trans | yes | — | `trivialLift (L249)` uses the paper’s cyclotomic admissible-data record (`D.s`). The admissible-data binder appears at L18. Action witness `trivialLift (L249)` → `exists_isJetConjugate_generator` (placePerm). |
| `grh-compact/src/New/Exchange/BlockPartners.lean` | 108 | A | — | — | `partner_block (L94)` uses `Fintype`, `CommRing`. |
| `grh-compact/src/New/Exchange/ChainNorms.lean` | 55 | B-trans | yes | — | `iotaAtLevel_injective (L53)` uses the paper’s cyclotomic admissible-data record (`D.m`). The admissible-data binder appears at L10. Action witness `iotaAtLevel_injective (L53)` → `nonempty_infinitePlace_equiv_finPlace` (galOfPlaceInt). |
| `grh-compact/src/New/Exchange/CharacterLiftNorm.lean` | 252 | B-trans | yes | — | `Data.exists_isSphericalWith_iota (L91)` uses the paper’s cyclotomic admissible-data record (`D.m`). The admissible-data binder appears at L31. Action witness `Data.auxLift_injective_and_hasSum_inner (L113)` → `nonempty_infinitePlace_equiv_finPlace` (galOfPlaceInt). |
| `grh-compact/src/New/Exchange/CostOfSquares.lean` | 63 | B-trans | yes | — | `exists_isTameFor_costsSquares_one (L54)` uses the paper’s cyclotomic admissible-data record (`D.MFoldTwist`). The admissible-data binder appears at L12. Action witness `exists_isTameFor_costsSquares_one (L54)` → `nonempty_infinitePlace_equiv_finPlace` (galOfPlaceInt). |
| `grh-compact/src/New/Exchange/CrudeModularData.lean` | 139 | B-trans | yes | — | `Parameters.isAdmissibleComb_vacuumDatum (L133)` uses the parameters of the fixed imaginary-quadratic/cyclotomic family (`Parameters.`). The admissible-data binder appears at L22. Action witness `Parameters.isAdmissibleComb_vacuumDatum (L133)` → `exists_isJetConjugate_generator` (placePerm). |
| `grh-compact/src/New/Exchange/CrudeRows.lean` | 247 | B-direct | yes | — | `Data.exists_mul_endPeriod_mem_embValRing (L120)` uses the fixed tower conductor or its cyclotomic different (`D.N₁`). Action witness `Data.endPeriod_le (L156)` → `norm_jet_le_of_isAdmissibleComb` (placePerm). |
| `grh-compact/src/New/Exchange/DeterminantVectors.lean` | 144 | A | — | — | `surjOn_cone_integral_detVectors (L88)` is parameterized by the CM field and its stated local or Weil data. Source topic — Determinant vectors in Fock space are cone integrals of determinant vectors one floor up. |
| `grh-compact/src/New/Exchange/EqualRankValue.lean` | 209 | A | — | — | `exists_equalRankThetaRatio_value (L160)` is parameterized by the CM field and its stated local or Weil data. |
| `grh-compact/src/New/Exchange/ExchangeDifference.lean` | 60 | A | — | — | `exists_isEquivariantLift (L26)` is parameterized by the CM field and its stated local or Weil data. Source topic — Difference of both theta integrals is an equivariant functional of one partner datum. |
| `grh-compact/src/New/Exchange/ExchangeTheorem.lean` | 46 | A | — | — | `exchange_theorem (L16)` is parameterized by the CM field and its stated local or Weil data. |
| `grh-compact/src/New/Exchange/GridFirstColumns.lean` | 272 | B-trans | yes | — | `exists_isTidy_diagonalPeriodForm_eq (L242)` uses the paper’s cyclotomic admissible-data record (`D.m`). The admissible-data binder appears at L11. Action witness `gridPeriod_eq_endPeriod (L110)` → `exists_isJetConjugate_generator` (placePerm). |
| `grh-compact/src/New/Exchange/GridModuli.lean` | 142 | B-trans | yes | — | `triangleModulus (L133)` uses the paper’s cyclotomic admissible-data record (`D.MFoldTwist`). The admissible-data binder appears at L11. Action witness `isTameFor_of_hasWeight (L105)` → `nonempty_infinitePlace_equiv_finPlace` (galOfPlaceInt). |
| `grh-compact/src/New/Exchange/GridMove.lean` | 293 | B-trans | yes | — | `IsTidy.exists_square_move (L242)` uses the paper’s cyclotomic admissible-data record (`Data P`). The admissible-data binder appears at L14. Action witness `endDatum (L227)` → `exists_isJetConjugate_generator` (placePerm). |
| `grh-compact/src/New/Exchange/GridParameters.lean` | 176 | B-trans | — | — | `paramsCorrespond_first_arrow (L167)` uses the paper’s cyclotomic admissible-data record (`D.m`). The admissible-data binder appears at L14. |
| `grh-compact/src/New/Exchange/LValueRatio.lean` | 48 | B-trans | — | — | `Data.twist_one_spec (L42)` uses the paper’s cyclotomic admissible-data record (`D.MFoldTwist`). The admissible-data binder appears at L11. |
| `grh-compact/src/New/Exchange/LowRankIdentity.lean` | 205 | A | — | — | `stdExchange_of_periods (L111)` is parameterized by the CM field and its stated local or Weil data. |
| `grh-compact/src/New/Exchange/NonnegativeVanishing.lean` | 103 | A | — | — | `centreCoeff_eq_zero_of_not_negative (L21)` is parameterized by the CM field and its stated local or Weil data. Source topic — Theta integral coefficient vanishes at forms not negative definite, by circle weights. |
| `grh-compact/src/New/Exchange/OneSquare.lean` | 134 | A | — | — | `one_square (L59)` is parameterized by the CM field and its stated local or Weil data. Source topic — Up-then-down and down-then-up theta lifts agree on partner data up to L-values. |
| `grh-compact/src/New/Exchange/PartnersMatch.lean` | 26 | A | — | — | `IsPartner.mem_matchingPairs (L14)` uses `Fintype`, `Matrix`. Source topic — Locally constant partner data are matched pairs. |
| `grh-compact/src/New/Exchange/RealPair.lean` | 132 | A | — | — | `exists_stdExchange_top (L59)` is parameterized by the CM field and its stated local or Weil data. Source topic — Matched real data giving the exchange identity at the top of the tower. |
| `grh-compact/src/New/Exchange/RowLadder.lean` | 62 | B-trans | yes | — | `Data.descent_past_gridPathMap (L40)` uses the paper’s cyclotomic admissible-data record (`Data P`). The admissible-data binder appears at L11. Action witness `Data.exists_squareLaw_grid (L16)` → `q_eq_pow` (galOfPlaceInt). |
| `grh-compact/src/New/Exchange/RowsReached.lean` | 162 | B-direct | yes | — | `eq_zero_of_petersson_restrict_eq_zero (L67)` uses the fixed tower conductor or its cyclotomic different (`D.cycloConductor`). Action witness `Data.gridLevelForms_eq_map_iotaPlus (L39)` → `nonempty_infinitePlace_equiv_finPlace` (galOfPlaceInt). |
| `grh-compact/src/New/Exchange/SquareLawFourier.lean` | 220 | A | — | — | `SquareLaw.sum_fourier_eq_nextDatum (L202)` is parameterized by the CM field and its stated local or Weil data. |
| `grh-compact/src/New/Exchange/StableSpaces.lean` | 88 | A | — | — | `IntegralFrame.partner_mem_of_unimodular_vanishing (L57)` uses `Fintype`, `Matrix`. Source topic — A stable space containing a standard datum contains all partner data. |
| `grh-compact/src/New/Exchange/StandardCoefficients.lean` | 78 | A | — | — | `IsEquivariantLift.apply_stdColDatum_eq_zero (L18)` is parameterized by the CM field and its stated local or Weil data. Source topic — If coefficients at unimodular indices vanish, all standard ramified data are killed. |
| `grh-compact/src/New/Exchange/SteepParameters.lean` | 29 | B-trans | — | — | `Data.exists_isSteep (L13)` uses the paper’s cyclotomic admissible-data record (`Data P`). The admissible-data binder appears at L13. |
| `grh-compact/src/New/Exchange/TriangleArrows.lean` | 188 | B-trans | yes | — | `exists_isTriangle (L113)` uses the paper’s cyclotomic admissible-data record (`D.m`). The admissible-data binder appears at L23. Action witness `hasSum_inner_triLift (L77)` → `nonempty_infinitePlace_equiv_finPlace` (galOfPlaceInt). |
| `grh-compact/src/New/Exchange/TriangleLevelExponent.lean` | 175 | B-trans | yes | — | `Pair.lValueProd_eq (L166)` uses the paper’s cyclotomic admissible-data record (`Data P`). The admissible-data binder appears at L175. Action witness `pointDatum (L55)` → `exists_isJetConjugate_generator` (placePerm). |
| `grh-compact/src/New/Exchange/TriangleNorms.lean` | 66 | A | — | — | `IsTriangle.inner_weightedChain_eq (L54)` uses `Module`. Source topic — Abstract triangle of maps: chains are injective, Gram determinant factors over first arrows. |

### grh-compact/src/New/Filling

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/New/Filling/AmplitudeSums.lean` | 220 | A | — | — | `amplitudeSum_besselS_one (L201)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — Blocks of the unfolded moment: convergence, cut, weight change, moves, identity term. |
| `grh-compact/src/New/Filling/BesselSystem.lean` | 111 | A | — | — | `BesselSystem (L102)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. |
| `grh-compact/src/New/Filling/BlockBound.lean` | 394 | A | — | — | `enorm_amplitudeSum_le_classSize (L368)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. |
| `grh-compact/src/New/Filling/BoxPartition.lean` | 564 | A | — | — | `measurable_classCutoff (L563)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. |
| `grh-compact/src/New/Filling/ColumnCoords.lean` | 53 | A | — | — | `columnCoords (L51)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — Dictionary between adelic groups and frame coordinates; columns in orthonormal coordinates. |
| `grh-compact/src/New/Filling/CrudeBoundDefs.lean` | 116 | A | — | — | `Filling.CharsAgree (L115)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. |
| `grh-compact/src/New/Filling/CrudeEnergy.lean` | 191 | A | — | — | `Filling.energy_le_of_linkEnergy_le (L180)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — Agreeing characters with vanishing discriminant force a level; disagreeing terms contribute zero. |
| `grh-compact/src/New/Filling/DegreeBounds.lean` | 78 | B-trans | yes | — | `log_filling_besselDegree_mem_Icc (L61)` uses the paper’s cyclotomic admissible-data record (`D.k`). The admissible-data binder appears at L18. Action witness `log_filling_besselDegree_mem_Icc (L61)` → `q_eq_pow` (galOfPlaceInt). |
| `grh-compact/src/New/Filling/EichlerFlag.lean` | 175 | A | — | — | `exists_mem_besselU_eq_eichlerMap (L165)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. |
| `grh-compact/src/New/Filling/FillingAdmissible.lean` | 81 | B-trans | yes | — | `card_classes_filling (L30)` uses the paper’s cyclotomic admissible-data record (`D.k`). The admissible-data binder appears at L11. Action witness `relIndex_latStabilizer (L16)` → `nonempty_infinitePlace_equiv_finPlace` (galOfPlaceInt). |
| `grh-compact/src/New/Filling/FillingData.lean` | 149 | B-direct | yes | — | L127 constructs Data.filling for D.E from D.piIdele, the tower different, chosen places and the specialized Bessel systems; the construction uses conductor-splitting arithmetic. Action witness `Data.filling (L127)` → `q_eq_pow` (galOfPlaceInt). |
| `grh-compact/src/New/Filling/FillingTheorem.lean` | 47 | B-trans | yes | — | `Data.ramifiedColumns_fill_rows (L22)` uses the paper’s cyclotomic admissible-data record (`D.s`). The admissible-data binder appears at L9. Action witness `Data.ramifiedColumns_fill_rows (L22)` → `nonempty_infinitePlace_equiv_finPlace` (galOfPlaceInt). |
| `grh-compact/src/New/Filling/FiniteSystem.lean` | 293 | A | — | — | `Filling.IsFillingLevel.exists_finite_sieveSystem (L235)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. |
| `grh-compact/src/New/Filling/FixedLines.lean` | 143 | A | — | — | `IsFillingLevel.exists_intermediateGroup_lines (L86)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. |
| `grh-compact/src/New/Filling/GlobalSieve.lean` | 213 | A | — | — | `sieve (L172)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — Adelic sieve: one-sided Poisson summation per pivot, frequency sum bound, final sieve inequality. |
| `grh-compact/src/New/Filling/GlobalToLocal.lean` | 376 | A | — | — | `IsFillingLevel.correlation_smul_eq_cosetAmplitude (L302)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — Dictionary between global data and the places in T; phase sums as local integrals. |
| `grh-compact/src/New/Filling/GramLiouville.lean` | 79 | A | — | — | `sublatticeDisc_mul_index_sq_le (L64)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — Discriminant of lattice points in a subspace; Liouville inequality for Gram determinants. |
| `grh-compact/src/New/Filling/LatticeChart.lean` | 78 | A | — | — | `card_resField_eq_levelPrime (L77)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. |
| `grh-compact/src/New/Filling/LevelBridge.lean` | 157 | A | — | — | `principalLevel_eq_unitaryLevel (L154)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. |
| `grh-compact/src/New/Filling/LinkPairing.lean` | 315 | A | — | — | `pairInvariant_mul_le (L284)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. |
| `grh-compact/src/New/Filling/Moments.lean` | 345 | A | — | — | `Fits.exists_translate_finrank_comap_le (L301)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. |
| `grh-compact/src/New/Filling/NearTerms.lean` | 317 | A | — | — | `isIntegral_frameProducts (L315)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. |
| `grh-compact/src/New/Filling/PoincareSeries.lean` | 196 | A | — | — | `petersson_poincare (L177)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — Poincaré series from cut-off Bessel function: convergence, being a form, unfolding, inner products. |
| `grh-compact/src/New/Filling/RowDimension.lean` | 25 | B-trans | yes | — | `Data.finrank_rows_le_mass (L15)` uses the paper’s cyclotomic admissible-data record (`D.rowDim`). The admissible-data binder appears at L8. Action witness `Data.finrank_rows_le_mass (L15)` → `card_infinitePlace_E` (placeMulEquiv). |
| `grh-compact/src/New/Filling/SchurTest.lean` | 169 | A | — | — | `lintegral_boxCutoff_le_of_average (L145)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. |
| `grh-compact/src/New/Filling/Setup.lean` | 406 | A | — | — | L17–58 defines Filling with variable E [CMType E], rank data, split levels, Bessel systems and a purely imaginary generator of the different. Construction of those inputs belongs to the specialization. |
| `grh-compact/src/New/Filling/StableCells.lean` | 100 | A | — | — | `Filling.link_big_cell_eq_iff (L96)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. |
| `grh-compact/src/New/Filling/StandardLevel.lean` | 258 | A | — | — | `isHaarMeasure_groupMeasure (L255)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — Finite place carries a level and gauges for the tower method; masses of K. |
| `grh-compact/src/New/Filling/ThinClasses.lean` | 149 | A | — | — | `Filling.tsum_amplitudeAbs_class_le (L131)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — Schur-test bound for total amplitude of a thin double-coset class of terms. |
| `grh-compact/src/New/Filling/TopFloor.lean` | 592 | A | — | — | `continuous_topKernel (L586)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. |
| `grh-compact/src/New/Filling/UnipotentCovolume.lean` | 107 | A | — | — | `Filling.lintegral_classCutoff_eq_unipCovolume (L24)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. Source topic — Explicit covolume of the level-g arithmetic unipotent group in scaled real coordinates. |

### grh-compact/src/New/Forms

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/New/Forms/AuxiliaryPair.lean` | 179 | A | — | — | `AuxPair.theta_eq_smul_star_lift_swap (L169)` is parameterized by the CM field and its stated local or Weil data. |

### grh-compact/src/New/GaloisRep

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/New/GaloisRep/LabelUniqueness.lean` | 59 | B-trans | yes | — | `Data.occurringLabels_subsingleton (L23)` uses the paper’s cyclotomic admissible-data record (`D.s`). The admissible-data binder appears at L11. Action witness `Data.occurringLabels_subsingleton (L23)` → `q_eq_pow` (galOfPlaceInt). |

### grh-compact/src/New/Heights

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/New/Heights/Heights.lean` | 77 | A | — | — | `HeightLe.nonneg (L65)` uses `Module`. Source topic — Heights of families indexed by ℓ-adic embeddings: additivity and product formula. |
| `grh-compact/src/New/Heights/OneDeterminant.lean` | 149 | A | — | — | `one_determinant (L129)` uses `Fintype`, `Field`. Source topic — Positive-type functions avoid singular minors; Hilbert-Schmidt variance inequality giving spread. |

### grh-compact/src/New/Lift

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/New/Lift/CokernelKillers.lean` | 202 | A | — | — | `killsCokernel_of_isUnramified (L192)` uses the module’s abstract local or combinatorial data. |
| `grh-compact/src/New/Lift/CupProductBound.lean` | 122 | A | — | — | `Pairing.ScaledCupBounds.of_isSafe (L83)` uses the module’s abstract local or combinatorial data. |
| `grh-compact/src/New/Lift/ExponentLattices.lean` | 258 | A | — | — | `smul_sub_mem_zTauUnit_smul_of_deep (L256)` uses `Fintype`. Source topic — Lattices with prescribed exponents at each E_a, cost of Galois steps, retraction API. |
| `grh-compact/src/New/Lift/ExponentTheorems.lean` | 139 | A | — | — | `tame_types_exponent (L107)` uses `CommRing`, `Module`. Source topic — Final exponent and length bounds for crystalline classes against congruent dual lattices. |
| `grh-compact/src/New/Lift/FewLowJumps.lean` | 163 | A | — | — | `exists_scaledCupBounds_few_low_jumps (L148)` uses the module’s abstract local or combinatorial data. Source topic — Colength bound for constants lifting to deep points; cup products vanish on that submodule. |
| `grh-compact/src/New/Lift/HodgeExpansion.lean` | 207 | A | — | — | `wittPairing_mem_withExponents (L188)` uses `Module`, `Matrix`. Source topic — Galois operators (g-1)/zτ deepen Kisin module elements at explicit cost in p. |
| `grh-compact/src/New/Lift/LongGap.lean` | 496 | A | — | — | `PairingSide.pointsOver_nonempty_of_long_gap (L463)` uses `Fintype`, `Module`. |
| `grh-compact/src/New/Lift/SparseThickLetters.lean` | 286 | A | — | — | `SidePairing.scaledCupBounds_two_sizes (L273)` uses `Module`. Source topic — Polynomial in tame generator kills cokernel of Kisin modules independently of ramification index. |

### grh-compact/src/New/Patching

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/New/Patching/OnePrime.lean` | 118 | A | — | — | `one_prime_first_order (L81)` uses `Fintype`, `Field`. |
| `grh-compact/src/New/Patching/OnePrimeTie.lean` | 304 | A | — | — | `BaseLevel.exists_diagOp_mem_ellIntegralForms (L190)` is parameterized by the CM field and its stated local or Weil data. Source topic — Tie at each new prime; top coefficient of Ribet's element clears the projection's denominator. |

### grh-compact/src/New/RealPlace

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/New/RealPlace/BandLimits.lean` | 125 | A | — | — | `hasBandLimits_of_isCutBessel (L43)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — Band limits and energy bound for cut Bessel function at a real place. |
| `grh-compact/src/New/RealPlace/BesselCut.lean` | 157 | A | — | — | `HasPeakAt.exists_cut_isCutPair (L72)` uses `IsBesselFunction`, `Fintype`. |
| `grh-compact/src/New/RealPlace/BesselOrthonormal.lean` | 26 | A | — | — | `BesselSystem.orthonormal (L10)` uses `Matrix`. Source topic — the coordinates of the full function of a Bessel system are orthonormal. |
| `grh-compact/src/New/RealPlace/CellNeighbourhood.lean` | 166 | A | — | — | `euclidean_enorm_sq_eq_sum (L165)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. |
| `grh-compact/src/New/RealPlace/ComplexGauge.lean` | 214 | A | — | — | `RealPlaceSizes.gauge (L158)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — Tower measure at C is Haar with constant bound; level and gauge at C. |
| `grh-compact/src/New/RealPlace/ComplexShells.lean` | 144 | A | — | — | `norm_floorForm_le (L115)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — Summing the local theorem over shells at C; explicit band bound for forms. |
| `grh-compact/src/New/RealPlace/FlatCharts.lean` | 233 | A | — | — | `hasMatSize_sub_one_of_floorValues (L215)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — Gauge estimates: flat charts, fibre masses, nearness, supports and weights on floors. |
| `grh-compact/src/New/RealPlace/FloorKernels.lean` | 98 | A | — | — | `selfNorm_le_selfNorm_zero (L97)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — Laws of floor kernels; pairing on one floor is integral of next floor's pairings. |
| `grh-compact/src/New/RealPlace/FrameNorm.lean` | 127 | A | — | — | `besselSize_le_of_dual (L97)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. |
| `grh-compact/src/New/RealPlace/GramSection.lean` | 80 | A | — | — | `exists_eq_mul_gramSection_mul (L66)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — Explicit section is unitary and represents every double coset of the open cell. |
| `grh-compact/src/New/RealPlace/GramSectionBounds.lean` | 114 | A | — | — | `norm_sectionMatrix_le (L96)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — Definition of open-cell section, its domain, differentiability, norm and derivative bounds. |
| `grh-compact/src/New/RealPlace/LevelGauge.lean` | 308 | A | — | — | `Gauge.positionsOfSize (L307)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — Invariant measure as a tower of big cells; definitions of level, gauge, weights, pairing kernels. |
| `grh-compact/src/New/RealPlace/LocalTheorem.lean` | 458 | A | — | — | `Gauge.formModulus_sq_le_of_heads (L421)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — Local theorem: weighted bounds for pairings of cut Bessel kernels, descent between floors. |
| `grh-compact/src/New/RealPlace/OpenCellBound.lean` | 100 | A | — | — | `BesselSystem.open_cell (L16)` uses `Filling`, `Fintype`. Source topic — Mean-square bound for Bessel integrals on the open cell. |
| `grh-compact/src/New/RealPlace/Size.lean` | 174 | A | — | — | `hasMatSize_of_isHead (L168)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. |
| `grh-compact/src/New/RealPlace/SobolevCell.lean` | 134 | A | — | — | `lintegral_gramSection_integral_le (L62)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. |
| `grh-compact/src/New/RealPlace/VolumeKernel.lean` | 239 | A | — | — | `frameX₀Part_unipotentOf_inv_mul (L237)` uses the supplied filling over a variable CM field; its split levels, different and local systems are input data. |
| `grh-compact/src/New/RealPlace/WeightPlancherel.lean` | 220 | A | — | — | `Gauge.parseval_heisenbergMeasure_of_box (L194)` uses an abstract shape (ranks, finite column index and distinguished column) or its local group. Source topic — Three weight integrals and sliced Plancherel bounds on quadrics and Heisenberg radicals. |

### grh-compact/src/New/Rows

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/New/Rows/Carrier.lean` | 199 | A | — | — | `stdClassSum_carrierXi_eq_carrierForm (L178)` is parameterized by the CM field and its stated local or Weil data. |
| `grh-compact/src/New/Rows/CartanIntegrality.lean` | 69 | A | — | — | `weylGauge_cartanProduct_le (L56)` is parameterized by the CM field and its stated local or Weil data. Source topic — Denominator lost by the Cartan product at the glued lattice. |
| `grh-compact/src/New/Rows/ComparisonForms.lean` | 227 | B-trans | yes | — | `exists_comparison_forms (L200)` uses the paper’s cyclotomic admissible-data record (`D.r`). The admissible-data binder appears at L12. Action witness `exists_comparison_forms (L200)` → `card_infinitePlace_E` (placeMulEquiv). |
| `grh-compact/src/New/Rows/GluedFormTheta.lean` | 378 | B-direct | yes | yes | `Data.depth_indicator_jet (L33)` uses the specified Dirichlet character or scalar Dirichlet prime weight (`chiK`). Tower witness `depth_indicator_jet → exists_isFrobPacking` (D.three_term). |
| `grh-compact/src/New/Rows/HeckeValueHeight.lean` | 237 | B-trans | yes | yes | `heightLe_inv_heckeValueProd_div (L223)` uses the paper’s cyclotomic admissible-data record (`D.m`). Tower witness `heightLe_inv_ratio → depth_indicator_jet → exists_isFrobPacking` (D.three_term). The admissible-data binder appears at L20. |
| `grh-compact/src/New/Rows/LiftVolumeHeight.lean` | 127 | B-trans | yes | yes | `heightLe_liftVolume_ratio (L103)` uses the paper’s cyclotomic admissible-data record (`D.rowDim`). Tower witness `heightLe_liftVolume_ratio → heightLe_inv_heckeValueProd_div → … → exists_isFrobPacking` (D.three_term). The admissible-data binder appears at L39. |
| `grh-compact/src/New/Rows/LineArithmetic.lean` | 105 | B-trans | yes | — | `Data.lineMultiplier_integral_and_small (L30)` uses the paper’s cyclotomic admissible-data record (`D.r`). The admissible-data binder appears at L18. Action witness `Data.lineMultiplier_integral_and_small (L30)` → `norm_jet_le_of_isAdmissibleComb` (placePerm). |
| `grh-compact/src/New/Rows/LineCoordinates.lean` | 272 | B-trans | yes | — | `exists_denom_linePolyCoords (L248)` uses the paper’s cyclotomic admissible-data record (`D.m`). The admissible-data binder appears at L24. Action witness `ideal_untwistedModulus_eq_span (L26)` → `q_eq_pow` (galOfPlaceInt). |
| `grh-compact/src/New/Rows/MemberKernels.lean` | 221 | B-direct | yes | — | `exists_modKernel_integral_bound (L143)` uses the imaginary-quadratic period or scalar Dirichlet analytic constant (`bigOmega_pos`). Action witness `Parameters.norm_jet_le_of_isAdmissibleComb (L47)` (placePerm). |
| `grh-compact/src/New/Rows/MemberOrthogonality.lean` | 138 | A | — | — | `DividedSplitting.stdClassSum_inner_productForm_eq_zero (L126)` is parameterized by the CM field and its stated local or Weil data. |
| `grh-compact/src/New/Rows/MonomialCoefficientVector.lean` | 94 | B-trans | yes | — | `exists_int_vector_harmonicPoly_eq (L80)` uses the paper’s cyclotomic admissible-data record (`Data P`). The admissible-data binder appears at L38. Action witness `Data.Pair.norm_conj_intAlgPart_le (L20)` → `norm_jet_le_of_isAdmissibleComb` (placePerm). |
| `grh-compact/src/New/Rows/NaturalFormNear.lean` | 146 | B-direct | yes | — | `Data.exists_fNatural_approx (L65)` uses the fixed tower conductor or its cyclotomic different (`D.cycloConductor`). Action witness `Data.exists_fNatural_approx (L65)` → `nonempty_infinitePlace_equiv_finPlace` (galOfPlaceInt). |
| `grh-compact/src/New/Rows/PartnerCut.lean` | 43 | A | — | — | `columnDatum_mul_ite_eq (L33)` uses `Fintype`, `CommRing`. Source topic — Stabiliser subgroup, data on columns; on that subgroup the datum is a product. |
| `grh-compact/src/New/Rows/RealMatching.lean` | 113 | A | — | — | `real_matching (L61)` uses `Fintype`, `Field`. Source topic — Real-place matching of determinant polynomials via invariant functionals on Fock space. |
| `grh-compact/src/New/Rows/RowVolume.lean` | 82 | B-trans | yes | — | `Data.volume_iota_eq_prod_liftVolume (L37)` uses the paper’s cyclotomic admissible-data record (`D.m`). The admissible-data binder appears at L10. Action witness `Data.volume_iota_eq_prod_liftVolume (L37)` → `card_infinitePlace_E` (placeMulEquiv). |
| `grh-compact/src/New/Rows/SemiInvariantNorm.lean` | 20 | A | — | — | `HasWeightNormLe.prod (L13)` uses `Fintype`. Source topic — for products of polynomials, weights add and norm bounds multiply. |
| `grh-compact/src/New/Rows/Separation.lean` | 236 | B-direct | yes | — | `Data.eq_zero_of_integral_fNatural_tableTheta (L199)` uses the chosen imaginary quadratic field or its integral CM model (`star_sqrtNegDInE`). Action witness `heightLe_norm_trivialLift_sq (L83)` → `log_norm_map_norm_sq_trivialLift` (placePerm_spec). |
| `grh-compact/src/New/Rows/SparseThetaSum.lean` | 171 | A | — | — | `norm_modKernel_sub_realInner_le (L133)` is parameterized by the CM field and its stated local or Weil data. |
| `grh-compact/src/New/Rows/StackedDeterminants.lean` | 353 | A | — | — | `twoSidedSubst_firstColsCoord (L345)` is parameterized by the CM field and its stated local or Weil data. Source topic — Record of auxiliary dual pair: levels, characters, data, theta descent, Hecke test polynomial. |

### grh-compact/src/New/Seesaw

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/New/Seesaw/AdmissibleComb.lean` | 83 | A | — | — | `normUnit_smul (L79)` uses `Module`. Source topic — Calculus of finite combinations tracking support, denominator and size of conjugates. |
| `grh-compact/src/New/Seesaw/AdmissibleEvaluation.lean` | 215 | A | — | — | `isAdmissibleEval_finEval (L167)` is parameterized by the CM field and its stated local or Weil data. |
| `grh-compact/src/New/Seesaw/BesselGeneric.lean` | 123 | B-trans | yes | — | The module uses the paper’s cyclotomic admissible-data record (`Data P`); see `Filling.Fits.isGeneric_poincare (L101)`. The admissible-data binder appears at L10. Action witness `Data.filling_fits (L14)` → `q_eq_pow` (galOfPlaceInt). |
| `grh-compact/src/New/Seesaw/DoubleLiftValue.lean` | 118 | A | — | — | `ArrowPair.integral_constTermAtT_mul (L58)` is parameterized by the CM field and its stated local or Weil data. Source topic — Two unfolding steps equal a double theta lift of the evaluated datum. |
| `grh-compact/src/New/Seesaw/EdgePair.lean` | 256 | A | — | — | `lastPair (L249)` is parameterized by the CM field and its stated local or Weil data. |
| `grh-compact/src/New/Seesaw/EqualLinesOrbit.lean` | 106 | A | — | — | `Grading.IsAdaptedAt.exists_mem_besselFin (L84)` is parameterized by the CM field and its stated local or Weil data. |
| `grh-compact/src/New/Seesaw/FramesForY.lean` | 36 | A | — | — | `exists_frame_gradedGram (L29)` uses `Fintype`, `CommRing`. Source topic — Glued lattice is unimodular and real frames exist for the spaces Y_j. |
| `grh-compact/src/New/Seesaw/GoodDatumExists.lean` | 136 | B-trans | yes | — | `exists_isGoodDatum_of_invariant (L121)` uses the paper’s cyclotomic admissible-data record (`D.m`). The admissible-data binder appears at L19. Action witness `isAdmissibleComb_reducedVacuum (L101)` → `nonempty_infinitePlace_equiv_finPlace` (galOfPlaceInt). |
| `grh-compact/src/New/Seesaw/GradingsOfY.lean` | 222 | B-trans | yes | — | `Data.cutBound (L212)` uses the paper’s cyclotomic admissible-data record (`D.m`). The admissible-data binder appears at L19. Action witness `Data.iota_principalRep (L154)` → `q_eq_pow` (galOfPlaceInt). |
| `grh-compact/src/New/Seesaw/IndexTypes.lean` | 314 | B-direct | yes | — | `rowParameter (L126)` uses the imaginary-quadratic period or scalar Dirichlet analytic constant (`P.bigOmega`). Action witness `exists_char_hasWeight (L89)` → `exists_zeta_pow_eq` (placeMulEquiv). |
| `grh-compact/src/New/Seesaw/IntegralAsCosetSum.lean` | 107 | A | — | — | `Grading.exists_integral_eq_sum_over_cut (L67)` is parameterized by the CM field and its stated local or Weil data. Source topic — Finite coset cut with multiplicities dividing powers of q; period as weighted finite sum. |
| `grh-compact/src/New/Seesaw/IntegralAway.lean` | 36 | B-trans | — | — | `Parameters.norm_finMultiplier_eq_one (L29)` uses the parameters of the fixed imaginary-quadratic/cyclotomic family (`Parameters.`). |
| `grh-compact/src/New/Seesaw/LatticeAndTorsionDefs.lean` | 59 | A | — | — | `IsSplitSquarefree (L58)` is parameterized by the CM field and its stated local or Weil data. Source topic — Lattice basis `gradedLatticeBasis`, admissible combinations of translates with controlled denominators and size. |
| `grh-compact/src/New/Seesaw/LiftCharacters.lean` | 180 | B-trans | yes | — | `Data.spaceChar_rankTwist (L178)` uses the paper’s cyclotomic admissible-data record (`Data P`). The admissible-data binder appears at L18. Action witness `Data.isSplitLevel_nonInducedPlaces (L57)` → `inducedPlace_mul` (phi_mul). |
| `grh-compact/src/New/Seesaw/LinesStep.lean` | 94 | A | — | — | `Grading.HasNearLines.step (L57)` is parameterized by the CM field and its stated local or Weil data. Source topic — Support of unfolded periods: lattice lines move at most one step per lift. |
| `grh-compact/src/New/Seesaw/MovedVacuumComb.lean` | 22 | A | — | — | `isAdmissibleComb_weil_vacElem (L12)` is parameterized by the CM field and its stated local or Weil data. Source topic — A moved translate of the vacuum is an admissible average of vacuum translates. |
| `grh-compact/src/New/Seesaw/NamesAtSplitLevel.lean` | 521 | A | — | — | `translateSum_eq_sum_name (L479)` is parameterized by the CM field and its stated local or Weil data. |
| `grh-compact/src/New/Seesaw/PairTensorData.lean` | 216 | B-trans | yes | — | `Data.reducedVacuum (L215)` uses the paper’s cyclotomic admissible-data record (`Data P`). The admissible-data binder appears at L62. Action witness `absNorm_piGBar (L188)` → `q_eq_pow` (galOfPlaceInt). |
| `grh-compact/src/New/Seesaw/SeesawTheorem.lean` | 154 | B-trans | yes | — | `seesaw (L135)` uses the paper’s cyclotomic admissible-data record (`D.m`). The admissible-data binder appears at L30. Action witness `seesaw (L135)` → `nonempty_infinitePlace_equiv_finPlace` (galOfPlaceInt). |
| `grh-compact/src/New/Seesaw/StandardLatticeLevel.lean` | 33 | A | — | — | `Grading.inclXFin_mem_Kf (L25)` is parameterized by the CM field and its stated local or Weil data. |
| `grh-compact/src/New/Seesaw/UnfoldingStages.lean` | 112 | B-trans | yes | — | `hasNearLines_of_unfoldStage_ne_zero (L72)` uses the paper’s cyclotomic admissible-data record (`D.m`). The admissible-data binder appears at L15. Action witness `hasNearLines_of_unfoldStage_ne_zero (L72)` → `q_eq_pow` (galOfPlaceInt). |

### grh-compact/src/New/Selmer

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/New/Selmer/AptTupleDefs.lean` | 116 | B-trans | yes | — | `IsApt (L92)` uses the paper’s cyclotomic admissible-data record (`D.m`). The admissible-data binder appears at L16. Action witness `IsApt (L92)` → `q_eq_pow` (galOfPlaceInt). |
| `grh-compact/src/New/Selmer/AptTuples.lean` | 81 | B-trans | yes | — | `_root_.frequently_isSplit_notMem_places (L79)` uses the paper’s cyclotomic admissible-data record (`D.E`). The admissible-data binder appears at L12. Action witness `exists_chosen_notMem_placesDividing (L33)` → `nonempty_infinitePlace_equiv_finPlace` (galOfPlaceInt). |
| `grh-compact/src/New/Selmer/BaseLevelOfLabel.lean` | 74 | B-trans | yes | — | `exists_baseLevel (L23)` uses the paper’s cyclotomic admissible-data record (`Data P`). The admissible-data binder appears at L23. Action witness `exists_baseLevel (L23)` → `q_eq_pow` (galOfPlaceInt). |
| `grh-compact/src/New/Selmer/BlocksAndCocycles.lean` | 51 | A | — | — | `blockRep (L50)` uses `Fintype`, `Field`. Source topic — Cocycles obeying relations among u(g)-1, extension by Artin-Rees; blocks of a lift. |
| `grh-compact/src/New/Selmer/Corepresentable.lean` | 286 | A | — | — | `exists_corepresenting_coords (L267)` is conditional on the indicated CM-field hypotheses, including the large root of unity. The field and its places remain variable. Source topic — New primes with anticyclotomic characters, auxiliary sets, families of interpolated L-values. |
| `grh-compact/src/New/Selmer/CrystallineBound.lean` | 74 | A | — | — | `crystalline_defect_le (L17)` uses `Module`. Source topic — Case analysis on ℓ bounding crystalline classes modulo those orthogonal to congruent lattices. |
| `grh-compact/src/New/Selmer/CrystallineRank.lean` | 56 | A | — | — | `normLength_defect_le (L47)` is conditional on the indicated CM-field hypotheses, including the large root of unity. The field and its places remain variable. |
| `grh-compact/src/New/Selmer/DenominatorBound.lean` | 166 | B-direct | yes | yes | `denominatorLe_rowBudget (L47)` uses containment in a rational cyclotomic field (`D.algebraMap_mem_cycloField`). Tower witness `denominatorLe_rowBudget → ribet_columns → … → not_thick_of_short_arc` (D.three_term). |
| `grh-compact/src/New/Selmer/DeterminantBound.lean` | 127 | B-trans | — | — | `loss (L78)` uses the paper’s cyclotomic admissible-data record (`D.m`). The admissible-data binder appears at L30. |
| `grh-compact/src/New/Selmer/FitTwists.lean` | 263 | B-trans | yes | — | `Data.IsFitFamily (L256)` uses the paper’s cyclotomic admissible-data record (`D.MFoldTwist`). The admissible-data binder appears at L114. Action witness `Data.dvd_card_resField_sub_one (L155)` → `q_eq_pow` (galOfPlaceInt). |
| `grh-compact/src/New/Selmer/FitTwistsExist.lean` | 65 | B-direct | yes | yes | `exists_isFitFamily (L24)` uses the cyclotomic odd-Sha/detection input (`exists_length_shaOdd_le`). Tower witness `exists_isFitFamily → denominatorLe_rowBudget → … → not_thick_of_short_arc` (D.three_term). |
| `grh-compact/src/New/Selmer/HeckeStableSubspaces.lean` | 126 | B-trans | yes | — | `local_clauses_of_conjPlace (L83)` uses the paper’s cyclotomic admissible-data record (`D.E`). The admissible-data binder appears at L17. Action witness `isApt_rank_one (L34)` → `nonempty_infinitePlace_equiv_finPlace` (galOfPlaceInt). |
| `grh-compact/src/New/Selmer/HeckeString.lean` | 87 | B-trans | — | — | The module uses the paper’s cyclotomic admissible-data record (`Data P`); see `eventually_heckePoly_eq_string_mul (L68)`. The admissible-data binder appears at L11. |
| `grh-compact/src/New/Selmer/LabelledColumns.lean` | 197 | B-trans | yes | — | `IsLabelledColumn.isRow (L67)` uses the parameters of the fixed imaginary-quadratic/cyclotomic family (`P.d`). The admissible-data binder appears at L18. Action witness `IsLabelledColumn.isRow (L67)` → `q_eq_pow` (galOfPlaceInt). |
| `grh-compact/src/New/Selmer/LevelPlacesChosen.lean` | 89 | B-direct | yes | — | `Data.algebraMap_mem_cycloField (L20)` uses containment in a rational cyclotomic field (`Data.algebraMap_mem_cycloField`). Action witness `isChosen_chosenPlace (L86)` → `q_eq_pow` (galOfPlaceInt). |
| `grh-compact/src/New/Selmer/LinePointPowers.lean` | 95 | A | — | — | `dvd_one_add_mul_pow_sub_one (L88)` uses `Fintype`, `Field`. |
| `grh-compact/src/New/Selmer/OnePlaceDefect.lean` | 84 | B-direct | yes | yes | `block_defect_le_at_place (L15)` uses the fixed tower conductor or its cyclotomic different (`P.not_dvd_N₁_mul_d_of_modEq_one`). Tower witness `block_defect_le_at_place → not_thick_of_short_arc` (D.three_term). |
| `grh-compact/src/New/Selmer/RankOneDenominator.lean` | 66 | B-trans | — | — | `LValueData.centralRep (L13)` uses the paper’s cyclotomic admissible-data record (`D.E`). The admissible-data binder appears at L9. |
| `grh-compact/src/New/Selmer/ReciprocityLaw.lean` | 195 | A | — | — | `exists_isLaw (L48)` is conditional on the indicated CM-field hypotheses, including the large root of unity. The field and its places remain variable. |
| `grh-compact/src/New/Selmer/RibetCramer.lean` | 80 | A | — | — | `ribetNormaliser (L79)` uses `Fintype`, `CommRing`. Source topic — Ribet's operator by Cramer's rule twice; normalising element; Amitsur for families. |
| `grh-compact/src/New/Selmer/RibetElement.lean` | 223 | B-direct | yes | yes | `ribet_columns (L122)` uses the cyclotomic odd-Sha/detection input (`exists_length_shaOdd_le`). Tower witness `sum_blockLoss_le → block_defect_le_at_place → not_thick_of_short_arc` (D.three_term). |
| `grh-compact/src/New/Selmer/RibetFirstOrder.lean` | 245 | A | — | — | `ribet_first_order (L91)` uses `Fintype`, `CommRing`. Source topic — Fitting ideal of one character contains ∏X_j times a polynomial with bounded constant term. |
| `grh-compact/src/New/Selmer/RootsOfUnityPoints.lean` | 105 | A | — | — | `exists_roots_of_unity_ellVal_le (L72)` uses `Fintype`. Source topic — ℓ-power roots of unity keep valuations of polynomials of any degree low. |
| `grh-compact/src/New/Selmer/RowBalanced.lean` | 175 | B-trans | yes | — | The module uses the paper’s cyclotomic admissible-data record (`Data P`); see `IsRow.eventually_isBalanced (L124)`. The admissible-data binder appears at L17. Action witness `IsRow.eventually_isBalanced (L124)` → `nonempty_infinitePlace_equiv_finPlace` (galOfPlaceInt). |
| `grh-compact/src/New/Selmer/RowsExist.lean` | 89 | B-trans | yes | — | `exists_hasRow_auxPair (L61)` uses the paper’s cyclotomic admissible-data record (`D.m`). The admissible-data binder appears at L21. Action witness `exists_hasRow_auxPair (L61)` → `q_eq_pow` (galOfPlaceInt). |
| `grh-compact/src/New/Selmer/TateTwistSteps.lean` | 60 | A | — | — | `hasTriangleCost_tateTwist (L28)` is conditional on the indicated CM-field hypotheses, including the large root of unity. The field and its places remain variable. Source topic — Cocycles in a Tate twist cost only local loss and odd classes. |
| `grh-compact/src/New/Selmer/ThickSpacing.lean` | 75 | B-direct | yes | yes | `fixes_emb_of_fixes_rootsOfUnity (L12)` uses containment in a rational cyclotomic field (`cycloField`). Tower witness `not_thick_of_short_arc` (D.three_term). |
| `grh-compact/src/New/Selmer/TiltingLemma.lean` | 224 | A | — | — | `tilting (L206)` is conditional on the indicated CM-field hypotheses, including the large root of unity. The field and its places remain variable. |
| `grh-compact/src/New/Selmer/TrianglePrimes.lean` | 123 | B-direct | — | — | `exists_isPrimeTriangle (L24)` uses the cyclotomic odd-Sha/detection input (`exists_detecting_points_cocycles`). |
| `grh-compact/src/New/Selmer/TwistForRows.lean` | 59 | B-trans | yes | — | `exists_mFoldTwist_selmerLengthLe (L14)` uses the paper’s cyclotomic admissible-data record (`Data P`). The admissible-data binder appears at L14. Action witness `exists_mFoldTwist_selmerLengthLe (L14)` → `nonempty_infinitePlace_equiv_finPlace` (galOfPlaceInt). |
| `grh-compact/src/New/Selmer/TwistTheorem.lean` | 195 | A | — | — | `exists_anticyclotomic_twist (L103)` is conditional on the indicated CM-field hypotheses, including the large root of unity. The field and its places remain variable. Source topic — Boundedly many tied primes shorten Selmer groups; one anticyclotomic twist then does, controlling L-values. |
| `grh-compact/src/New/Selmer/ValueFamilies.lean` | 153 | B-trans | yes | — | The module uses the paper’s cyclotomic admissible-data record (`Data P`); see `exists_isFamily (L111)`. The admissible-data binder appears at L21. Action witness `Data.Pair.exists_isIntegralMeasure (L30)` → `norm_jet_le_of_isAdmissibleComb` (placePerm). |

### grh-compact/src/New/SiegelWeil

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/New/SiegelWeil/AuxPairVanishing.lean` | 158 | A | — | — | `AuxPair.descentsVanish_of_reflectionSum (L59)` is parameterized by the CM field and its stated local or Weil data. Source topic — Vanishing descent for one level datum passes to all data, via reflection sums. |
| `grh-compact/src/New/SiegelWeil/DescentsVanishPlanes.lean` | 109 | A | — | — | `descentsVanish_add_planes (L49)` is parameterized by the CM field and its stated local or Weil data. Source topic — Climbing the theta tower: bounded descents with a too small Hecke root vanish. |

### grh-compact/src/New/Trace

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/New/Trace/BadShare.lean` | 136 | A | — | — | `bad_share_le (L92)` uses `Fintype`, `Field`. |
| `grh-compact/src/New/Trace/GoodFormTransfer.lean` | 118 | B-trans | yes | — | `finrank_rows_eq_finrank_goodForms (L116)` uses the paper’s cyclotomic admissible-data record (`D.rowDim`). The admissible-data binder appears at L18. Action witness `trace_heckeOnGood_eq (L56)` → `card_infinitePlace_E` (placeMulEquiv). |
| `grh-compact/src/New/Trace/GoodIdempotent.lean` | 174 | B-trans | yes | — | `Data.reflectionSum_mul_e₀ (L171)` uses the paper’s cyclotomic admissible-data record (`Data P`). The admissible-data binder appears at L21. Action witness `nonempty_modulus_places (L48)` → `nonempty_infinitePlace_equiv_finPlace` (galOfPlaceInt). |
| `grh-compact/src/New/Trace/LabelRigidity.lean` | 53 | B-trans | yes | — | `Data.hasRigidLabels_spaceY_zero (L42)` uses the paper’s cyclotomic admissible-data record (`Data P`). The admissible-data binder appears at L15. Action witness `Data.hasRigidLabels_spaceY_zero (L42)` → `q_eq_pow` (galOfPlaceInt). |

### grh-compact/src/New/TwistedHecke

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/New/TwistedHecke/ClassMeans.lean` | 136 | A | — | — | `ClassMean.exists_mean (L80)` uses `Fintype`, `CommRing`. Source topic — Integral conjugation-invariant means on generic Levi matrices splitting evaluation at 1 by weight. |
| `grh-compact/src/New/TwistedHecke/Counting.lean` | 233 | A | — | — | `TwistingData.sum_finrank_deepForms_le (L210)` uses the given local Frobenius cycle on residue embeddings. Its cyclic index is internal to a local lemma. Source topic — Flag count; amplification bounds dimension of conditioned forms by flags times lattice points. |
| `grh-compact/src/New/TwistedHecke/DeepFormCost.lean` | 92 | A | — | — | `TwistingData.exists_le_weight_of_mem_deepForms (L21)` uses the given local Frobenius cycle on residue embeddings. Its cyclic index is internal to a local lemma. Source topic — A form deep in every frame has a monomial of large cost. |
| `grh-compact/src/New/TwistedHecke/ElementaryDivisors.lean` | 261 | A | — | — | `hasType_twisted_hecke (L217)` uses the given local Frobenius cycle on residue embeddings. Its cyclic index is internal to a local lemma. Source topic — Twisted Hecke operator has small elementary divisors; approximate projector; Smith form of ends. |
| `grh-compact/src/New/TwistedHecke/FrobeniusFactors.lean` | 138 | A | — | — | `degree_le_of_coeff_frobOperator (L133)` uses the given local Frobenius cycle on residue embeddings. Its cyclic index is internal to a local lemma. Source topic — Frobenius-power products of generic matrices: monomial weights track the excess up to error. |
| `grh-compact/src/New/TwistedHecke/InterlacingCone.lean` | 138 | A | — | — | `prod_mul_volume_inter_slab (L111)` uses `Fintype`, `Module`. Source topic — Cyclic interlacing cone volume as a signed sum over permutations, via determinant of indicators. |
| `grh-compact/src/New/TwistedHecke/RootLemma.lean` | 154 | A | — | — | `TwistingData.root_lemma (L88)` uses the given local Frobenius cycle on residue embeddings. Its cyclic index is internal to a local lemma. Source topic — Root lemma: a term least in all frames obeys Frobenius inequalities; Gauss filtrations. |
| `grh-compact/src/New/TwistedHecke/TwistingData.lean` | 152 | A | — | — | `excessWeight_mem_Icc (L150)` uses the given local Frobenius cycle on residue embeddings. Its cyclic index is internal to a local lemma. Source topic — Frobenius-twisted circle of letters: action, depth, excess, weight conditions, basic properties. |

### grh-compact/src/New/Weil

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/New/Weil/FockCoeffDecay.lean` | 35 | A | — | — | `norm_realInner_realHeisOp_le (L13)` uses `Fintype`, `Matrix`. Source topic — Explicit degree-uniform decay of Heisenberg matrix coefficients of homogeneous Fock vectors. |

### grh/src/Lib

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh/src/Lib/Base.lean` | 17 | A | — | — | The adjoint of a matrix for the Hermitian dot product (star_mulVec_dotProduct). |
| `grh/src/Lib/Speed.lean` | 77 | A | — | — | Speed settings (New.isEmpty_iff_isVoid). |

### grh/src/Lib/Adelic

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh/src/Lib/Adelic/Adeles/AdditiveCharacter.lean` | 495 | A | — | — | The additive character, Haar measures and the rational lattice in the adeles (finite_setOf_map_toAdele_mem). |
| `grh/src/Lib/Adelic/Adeles/Basic.lean` | 1215 | A | — | — | Finite adeles of number fields: topology, idempotents, functoriality and base change (mem_range_finAdeleIncl_iff). |
| `grh/src/Lib/Adelic/Adeles/IdeleModulus.lean` | 599 | A | — | — | The module of an idele, Haar measure scaling and the norm map on finite adeles (v_localNorm). |
| `grh/src/Lib/Adelic/Adeles/LocalFactors.lean` | 470 | A | — | — | Idelic generators of ideals, semilocal fields and tame local characters (mem_O_locProd). |
| `grh/src/Lib/Adelic/Adeles/SemilocalProducts.lean` | 437 | A | — | — | Products of completions at finite sets of places and approximation of adeles by elements of E (adeleOfLocal_star). |
| `grh/src/Lib/Adelic/Adeles/StrongApproximation.lean` | 766 | A | — | — | Standard character, self-duality, strong approximation and one-sided Poisson summation (New.volume_selfAdjointCodifferent_one). |
| `grh/src/Lib/Adelic/AutomorphicForms/AutomorphicAsAlgebraic.lean` | 417 | A | — | — | Automorphic forms on standard definite spaces as algebraic forms (classSum_gramForm_eq_mul_petersson). |
| `grh/src/Lib/Adelic/AutomorphicForms/Basic.lean` | 465 | A | — | — | Automorphic forms on adelic unitary groups, the Petersson product and rapid decay (IsAutomorphic.mem_rapidFunctions). |
| `grh/src/Lib/Adelic/AutomorphicForms/BlockPeriods.lean` | 206 | A | — | — | Periods of algebraic forms over a block subgroup as class sums via branching (integral_algFormCoeff_blockEmb). |
| `grh/src/Lib/Adelic/AutomorphicForms/Cuspidality.lean` | 946 | A | — | — | Cuspidality bounds, unipotent reduction, rapid decay and finite dimension of forms (isForm_realConv). |
| `grh/src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean` | 507 | A | — | — | Algebraic modular forms: delta forms, unitary translation and spanning by Hecke eigenforms (le_span_isSphericalOff). |
| `grh/src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean` | 886 | A | — | — | The p-adic gauge of algebraic forms, class sums, and integral forms of a level (sqrt_weylNormSq_classSum_le). |
| `grh/src/Lib/Adelic/AutomorphicForms/RealConvolution.lean` | 608 | A | — | — | Convolution over real points, cusp kernels, the Petersson product and Poincaré series (New.Space.exists_form_eq_tsum). |
| `grh/src/Lib/Adelic/AutomorphicForms/SmoothAlgebraicForms.lean` | 568 | A | — | — | Algebraic forms on definite unitary groups, their pairing and Harish-Chandra parameters (IsHCParam.prod_formalDegree). |
| `grh/src/Lib/Adelic/AutomorphicForms/UnipotentRadical.lean` | 483 | A | — | — | The mean along a unipotent radical vanishes. reduction in the radical (IsIntBounded.sub). |
| `grh/src/Lib/Adelic/Hecke/Basic.lean` | 420 | A | — | — | Level spaces, Hecke operators, stabilisers and class sums (IsHeckeFunction.heckeFun_mem). |
| `grh/src/Lib/Adelic/Hecke/ClassSums.lean` | 823 | A | — | — | Class sums as integrals over Γ\G, orbit unfolding and means over compact subgroups (classSum_le_card_mul_sq). |
| `grh/src/Lib/Adelic/Landherr.lean` | 600 | A | — | — | Sums of two squares, Landherr's theorem and the Hasse principle for unitary cocycles (U.hasse_principle_coboundary). |
| `grh/src/Lib/Adelic/QuotientMeasure/Basic.lean` | 873 | A | — | — | Quotient measures via cutoffs: unfolding, covolume, unimodularity, periodic means (quotMean_tsum_eq_integral). |
| `grh/src/Lib/Adelic/QuotientMeasure/IwasawaUnfolding.lean` | 661 | A | — | — | Unfolding over orbits and integration in Iwasawa coordinates (New.integral_quotMeasure_iwasawa). |
| `grh/src/Lib/Adelic/QuotientMeasure/MovingTheQuotient.lean` | 97 | A | — | — | Moving a quotient from one variable to another (integrable_mul_comp_inv_mul). |
| `grh/src/Lib/Adelic/QuotientMeasure/UnfoldingInStages.lean` | 395 | A | — | — | Pushing forward quotient measures, unfolding in stages and vanishing criteria (New.integral_quotMeasure_eq_zero_of_twist). |
| `grh/src/Lib/Adelic/Reduction/DefiniteClassSums.lean` | 390 | A | — | — | Mahler's criterion for hermitian spaces and class sums for definite spaces (classIntegral_eq_integral). |
| `grh/src/Lib/Adelic/Reduction/FiniteVolume.lean` | 777 | A | — | — | Adelic reduction theory, Mahler's criterion and finite volume of the arithmetic quotient (Space.lintegral_encard_ne_top). |
| `grh/src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean` | 957 | A | — | — | Transference, first minima and short bases of lattices of hermitian spaces (New.Rows.inf_le_firstMinimum_sum). |
| `grh/src/Lib/Adelic/Reduction/MinkowskiTheorems.lean` | 737 | A | — | — | Adelic Minkowski theorems and counts of rational points in boxes (New.Core.exists_eq_zero_of_zpow_mul_mem). |
| `grh/src/Lib/Adelic/TraceFormula/ChangingSigns.lean` | 411 | A | — | — | Types of frames with a similitude, and the permutation of orbits that changes signs (exists_hasSignType_mul_iff). |
| `grh/src/Lib/Adelic/TraceFormula/Convergence.lean` | 482 | A | — | — | Convergence of the geometric side (exists_norm_tsum_polyTerm_le). |
| `grh/src/Lib/Adelic/TraceFormula/CoprimeFactors.lean` | 812 | A | — | — | Coprime factors (eq_zero_of_coprime_factors). |
| `grh/src/Lib/Adelic/TraceFormula/CuspidalComparison.lean` | 114 | A | — | — | Comparison of traces for a cuspidal test function (trace_eq_of_isCuspidalAt). |
| `grh/src/Lib/Adelic/TraceFormula/CuspidalType.lean` | 271 | A | — | — | An irreducible label in a tuple gives a cuspidal test function (isCuspidalAt_convIndicator_tupleIdem). |
| `grh/src/Lib/Adelic/TraceFormula/FibreIntegral.lean` | 586 | A | — | — | Integration over the fibres of a conjugation map (IsInvariantDistribution.eq_zero_of_isImage). |
| `grh/src/Lib/Adelic/TraceFormula/IsotropicStabiliser.lean` | 241 | A | — | — | The stabiliser of an isotropic subspace (charpoly_radical_mul). |
| `grh/src/Lib/Adelic/TraceFormula/KernelBound.lean` | 351 | A | — | — | The sum of a majorant over the rational points (exists_tsum_majorant_le). |
| `grh/src/Lib/Adelic/TraceFormula/LevelAlgebra.lean` | 105 | A | — | — | The elements of a group algebra that keep a level (universalLevelAlgebra_le). |
| `grh/src/Lib/Adelic/TraceFormula/LevelCut.lean` | 385 | A | — | — | Passage to the stabiliser of a line at an auxiliary place (trace_eq_of_trace_cutLevel_eq). |
| `grh/src/Lib/Adelic/TraceFormula/LineCount.lean` | 327 | A | — | — | Lines and hyperplanes over a field (KeepsLine.rootMultiplicity_charpoly). |
| `grh/src/Lib/Adelic/TraceFormula/LineDeterminant.lean` | 367 | A | — | — | Traces on the range of an idempotent from traces of a raising operator (trace_mul_mean_eq). |
| `grh/src/Lib/Adelic/TraceFormula/LineStabiliser.lean` | 851 | A | — | — | The stabiliser of a line at a finite place (lineHecke_pow_mem_spanOn). |
| `grh/src/Lib/Adelic/TraceFormula/OffPlace.lean` | 150 | A | — | — | Test functions with a deeper level at an auxiliary place (exists_atPlace_eq_of_convIndicator_ne_zero). |
| `grh/src/Lib/Adelic/TraceFormula/OrbitalUnfolding.lean` | 651 | A | — | — | Kernels of levels as forms, and unfolding of orbital integrals (integral_mul_tripleKernel_mul). |
| `grh/src/Lib/Adelic/TraceFormula/ReduciblePolynomials.lean` | 260 | A | — | — | The geometric side, polynomial by polynomial (geometricSide_singleton_eq_zero). |
| `grh/src/Lib/Adelic/TraceFormula/Stretch.lean` | 111 | A | — | — | Rational points that pair short lattice vectors non-trivially (exists_one_le_pow_mul_prod_norm). |
| `grh/src/Lib/Adelic/TraceFormula/TestFunction.lean` | 251 | A | — | — | Test functions and the two local conditions of the comparison of traces (HasSimpleZero.charpoly_ne_pow). |
| `grh/src/Lib/Adelic/TraceFormula/TraceComparison.lean` | 712 | A | — | — | Comparison of traces of operators on forms for different spaces and signs (trace_comparison). |
| `grh/src/Lib/Adelic/Unitary/ComponentsAndBlockSums.lean` | 581 | A | — | — | Components of unitary adelic points at places. sums and moves of hermitian spaces (move). |
| `grh/src/Lib/Adelic/Unitary/CongruenceLevels.lean` | 574 | A | — | — | Principal levels and levels defined by reductions in the finite adelic unitary group (levelRep). |
| `grh/src/Lib/Adelic/Unitary/Defs.lean` | 590 | A | — | — | Adelic unitary groups over a CM field: levels, hermitian spaces, lattices and mass (exists_isUnit_sub_star). |
| `grh/src/Lib/Adelic/Unitary/GramMatrix.lean` | 140 | A | — | — | The Gram matrix of a space is invertible and hermitian. group elements from isometries (G.adeleMatrix_ofMatrix). |
| `grh/src/Lib/Adelic/Unitary/RationalPoints.lean` | 241 | A | — | — | Rational points and vectors of spaces under sums, moves and block embeddings (mem_move_Gamma). |
| `grh/src/Lib/Adelic/Unitary/WeakApproximation.lean` | 408 | A | — | — | Closed matrix embedding of adelic unitary groups, discrete rational points, weak approximation (weak_approximation). |
| `grh/src/Lib/Adelic/Witt/IwasawaDecomposition.lean` | 657 | A | — | — | Maximal compact subgroup, splittings of isotropic frames and the Iwasawa decomposition (exists_eq_radicalElement_mul_levi_mul_isAdapted). |
| `grh/src/Lib/Adelic/Witt/SmoothWitt.lean` | 111 | A | — | — | Smooth families of isometries that carry an isotropic vector to its neighbours (exists_contDiff_eventually_mulVec_eq). |
| `grh/src/Lib/Adelic/Witt/WittTheorem.lean` | 807 | A | — | — | Witt's theorem over fields and over Ô. quasi-reflections, Eichler maps, frames (exists_mulVec_eq_single_det). |

### grh/src/Lib/Analytic

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh/src/Lib/Analytic/DirichletTheta.lean` | 527 | B-direct | — | — | The theta Mellin identity is for a character on the integers modulo a conductor, with one parity and its Gaussian factor. |
| `grh/src/Lib/Analytic/EntireLFunction.lean` | 209 | B-direct | — | — | The regularized entire L-function, its logarithmic derivative and the quadratic twist lemmas specialize to rational Dirichlet characters. the polar-transform definition is general. |
| `grh/src/Lib/Analytic/Landau.lean` | 261 | A | — | — | IsPolar.landau takes an abstract polar transform, a one-sided growth inequality and sign conditions on real residues. Its statement is independent of the character. |
| `grh/src/Lib/Analytic/PolyaVinogradov.lean` | 205 | B-direct | — | — | Pólya–Vinogradov here bounds a rational Dirichlet character summed over an integer interval. |
| `grh/src/Lib/Analytic/PrimeNumberTheorem/LFunctionGrowth.lean` | 388 | B-direct | — | — | The growth and derivative estimates are for the regularized rational Dirichlet L-function near Re(s) = 1. |
| `grh/src/Lib/Analytic/PrimeNumberTheorem/Tauberian.lean` | 378 | A | — | — | The Lipschitz remainder and its holomorphic transform satisfy abstract Tauberian hypotheses. The theorem can accept a new analytic input. |
| `grh/src/Lib/Analytic/PrimeNumberTheorem/ZeroFreeRegion.lean` | 205 | B-direct | — | — | The zero-free region is proved for the rational Dirichlet L-function in its stated conductor and parity conventions. |
| `grh/src/Lib/Analytic/Primes.lean` | 453 | B-direct | — | — | Proves a rational progression prime-window theorem with Dirichlet L-functions. It supplies no specified S₃ Frobenius class or Hecke prime-ideal window. |
| `grh/src/Lib/Analytic/QuadraticTwist.lean` | 837 | B-direct | — | — | The zero-density estimate and surviving twist run over rational Dirichlet characters times Legendre symbols. |
| `grh/src/Lib/Analytic/ZeroSymmetry.lean` | 82 | B-direct | — | — | Reflects zeros of a Dirichlet L-function using the primitive Dirichlet character and its gamma factor. |

### grh/src/Lib/CM

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh/src/Lib/CM/ChowlaSelberg.lean` | 757 | B-direct | — | — | The Chowla–Selberg area of an elliptic CM lattice is expressed through the quadratic Dirichlet logarithmic derivative. The target Hecke period identity is missing. |
| `grh/src/Lib/CM/ConjugateCurve.lean` | 764 | B-direct | — | — | Conjugation of theta sections and torsion isogenies uses the action of Gal(ℂ/QuadField d) on the elliptic CM curve. |
| `grh/src/Lib/CM/FiniteLattices.lean` | 189 | B-direct | — | — | Finiteness and the uniform bound use scaled ideals in the imaginary-quadratic order and normalization at a chosen two-torsion point. |
| `grh/src/Lib/CM/FormalGroup/FormalParameter.lean` | 318 | B-direct | — | — | Uses the normalized elliptic CM lattice, its translated x,y coordinates and imaginary-quadratic formal endomorphisms. |
| `grh/src/Lib/CM/FormalGroup/InseparableDegree.lean` | 389 | B-direct | — | — | The bound at π_p distinguishes split and nonsplit rational primes for the imaginary-quadratic endomorphism ring. |
| `grh/src/Lib/CM/FormalGroup/IntegralParameter.lean` | 659 | B-direct | — | — | Mixed file. The integral series ring is identified with the parameter y of CMLattice d for prime d ≡ 7 mod 8. |
| `grh/src/Lib/CM/FormalGroup/PrimeNotation.lean` | 406 | B-direct | — | — | Defines the allowable partner exponents from the Legendre splitting law of Q(√−d). The formula acts on no set of embeddings in this file. |
| `grh/src/Lib/CM/GoodReduction.lean` | 820 | B-direct | — | — | Scaled fractional ideals of Q(√−d) give elliptic CM lattices and the normalized discriminant bound. |
| `grh/src/Lib/CM/Integrality/Doubling.lean` | 364 | B-direct | — | — | Mixed file. The theta and sigma doubling lemmas take C : CMLattice d. The separate polynomial identities over arbitrary rings remain reusable. |
| `grh/src/Lib/CM/Integrality/IntegralSections.lean` | 537 | B-direct | — | — | The integral section bound is stated for a one-variable CMLattice d with the prime-discriminant assumption. |
| `grh/src/Lib/CM/Integrality/IsogenyIntegrality.lean` | 166 | B-direct | — | — | The translated theta and formal coordinates live on CMLattice d. Their isogeny bounds use the elliptic model. |
| `grh/src/Lib/CM/Integrality/LogTheta.lean` | 705 | B-direct | — | — | The logarithmic theta series uses the p-adic closure of (α,αᾱ) for α in quadInt d and the elliptic formal parameter. |
| `grh/src/Lib/CM/Integrality/TorsionValues.lean` | 439 | B-direct | — | — | The integral theta values at torsion points are those of the normalized elliptic CM lattice for prime d ≡ 7 mod 8. |
| `grh/src/Lib/CM/KroneckerLimit.lean` | 396 | A | — | — | Kronecker's first limit formula (New.kronecker_limit). |
| `grh/src/Lib/CM/Sigma/Basic.lean` | 971 | B-direct | — | — | Mixed file. The elliptic sigma identities use arbitrary period pairs, but the CMLattice d structure imposes stability under quadInt d for d ≠ 0. |
| `grh/src/Lib/CM/Sigma/ThetaSections.lean` | 938 | B-direct | — | — | The section spaces and coordinate identities are constructed on CMLattice d with its imaginary-quadratic action. |

### grh/src/Lib/ClassField

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh/src/Lib/ClassField/Avatar/HeckeBaseChange.lean` | 451 | A | — | — | Base change of U(1) and Hecke characters, their L-functions and parallel twists (Variety.exists_twist_algHeckeChar). |
| `grh/src/Lib/ClassField/Avatar/LocalGlobalCompatibility.lean` | 226 | B-trans | — | — | The compatibility proof calls exists_isStep_hasQuadSubfield for a chosen place. Its final avatar theorem still has a general CM input. |
| `grh/src/Lib/ClassField/GaloisCohomology/ContinuousCocycles.lean` | 725 | A | — | — | Continuous cohomology of discrete modules: cocycles, H², cyclic classes, local Artin map (Hom.card_eq_card_comap_mul_card_map). |
| `grh/src/Lib/ClassField/GaloisCohomology/KummerCyclicClasses.lean` | 746 | A | — | — | Cup products, Hilbert 90, Kummer cocycles and cyclic symbols in Galois cohomology (cyclicClass_eq_zero_iff_norm). |
| `grh/src/Lib/ClassField/GaloisCohomology/ShapiroCorestriction.lean` | 405 | A | — | — | Shapiro's lemma, corestriction and reduction of H² statements to steps of prime index (mem_of_prime_step). |
| `grh/src/Lib/ClassField/GaloisCohomology/TameSelmerCocycles.lean` | 304 | A | — | — | Selmer groups unramified outside a set and cocycles of tamely ramified actions (exists_conj_side_detects). |
| `grh/src/Lib/ClassField/GaloisCohomology/TateIndexFormula.lean` | 464 | A | — | — | Coker/ker indices and Tate's index formula for cyclic actions of prime order (New.tate_index_formula_norm). |
| `grh/src/Lib/ClassField/Global/AlbertBrauerHasseNoether.lean` | 745 | A | — | — | Real place symbols, the second inequality and Albert–Brauer–Hasse–Noether (albert_brauer_hasse_noether). |
| `grh/src/Lib/ClassField/Global/ArtinMap.lean` | 305 | A | — | — | The global Artin map: product of local symbols, continuity, splitting and norms (artinMap_map_adeleNorm). |
| `grh/src/Lib/ClassField/Global/ArtinReciprocity.lean` | 563 | A | — | — | Artin's reciprocity law and the sign law (abelianLift_artinMap_principalIdele_eq_one_iff). |
| `grh/src/Lib/ClassField/Global/CMSplittingCharacters.lean` | 919 | A | — | — | CM fields: complex conjugation, invariant ideles and splitting characters (IsFromU1.eq_one_of_mem_inertiaAbove). |
| `grh/src/Lib/ClassField/Global/Chebotarev.lean` | 109 | A | — | — | Chebotarev: Frobenii at primes of degree one in every nonempty open set (New.chebotarev). |
| `grh/src/Lib/ClassField/Global/ExistenceTheorem.lean` | 1018 | A | — | — | Kummer characters, power indices and the existence theorem for totally complex fields (OddPart.exists_detecting_points_hom). |
| `grh/src/Lib/ClassField/Global/NormTheorems.lean` | 238 | A | — | — | Surjectivity of the Artin map, Hasse's norm theorem and norm groups of cyclic extensions (abelianLift_artinMap_eq_one_iff). |
| `grh/src/Lib/ClassField/GreenbergWiles/CocycleCounts.lean` | 798 | A | — | — | Counts of trivialised Galois cocycles for projective modules and central scalars (New.IsLargeLevel.SplitPlaces.hasFewCocycles_of_central). |
| `grh/src/Lib/ClassField/GreenbergWiles/Relations.lean` | 619 | A | — | — | Relations at split primes (exists_card_cocycles_le). |
| `grh/src/Lib/ClassField/GreenbergWiles/RelationsModL.lean` | 471 | A | — | — | Relations modulo ℓ (exists_pow_le_card_reductions). |
| `grh/src/Lib/ClassField/GreenbergWiles/SelmerLevels.lean` | 658 | A | — | — | Selmer cocycles, N-units, split places and the equivariant S-unit theorem (IsLargeLevel.dirichlet_fixedSUnits). |
| `grh/src/Lib/ClassField/GreenbergWiles/SelmerRelations.lean` | 488 | A | — | — | Relations at split primes and their number (Greenberg–Wiles) (card_relations_ge). |
| `grh/src/Lib/ClassField/GreenbergWiles/SplitPrimeReciprocity.lean` | 937 | A | — | — | Trivialised cocycles and power residue relations at split primes (IsLargeLevel.SplitPlaces.power_residue_reciprocity). |
| `grh/src/Lib/ClassField/Grunwald.lean` | 936 | A | — | — | Grunwald's theorem in prime degree and CM steps with prescribed local behaviour (New.GaloisRep.exists_step_of_local_char). |
| `grh/src/Lib/ClassField/HeckeCharacter/AlgebraicValues.lean` | 476 | A | — | — | Values of algebraic Hecke characters (norm_map_chiFin). |
| `grh/src/Lib/ClassField/HeckeCharacter/Basic.lean` | 829 | A | — | — | Characters of U(1) of a CM field: existence, weights and conjugates (exists_conj). |
| `grh/src/Lib/ClassField/HeckeCharacter/SplitTameCharacters.lean` | 433 | A | — | — | Splitting character on U(1), characters tamely ramified at split places, theta integrals (character_apply_of_integral). |
| `grh/src/Lib/ClassField/HeckeCharacter/SplittingCharacters.lean` | 191 | A | — | — | Splitting characters (inv_spaceChar_rankTwist_inv). |
| `grh/src/Lib/ClassField/HeckeCharacter/TameModulus.lean` | 435 | A | — | — | Characters on determinants, local values and characters tame for a modulus (exists_idele_star_eq_uniformizer). |
| `grh/src/Lib/ClassField/HeckeL/ContinuationAtOne.lean` | 957 | A | — | — | Analyticity at 1 of L-functions of nontrivial Hecke characters (eulerProd_ne_zero). |
| `grh/src/Lib/ClassField/HeckeL/EulerProduct.lean` | 621 | A | — | — | Permits a number field K, prime ideals v and general coefficients or Hecke characters. Euler products in the right half-plane are reusable. |
| `grh/src/Lib/ClassField/HeckeL/IdelicThetaSum.lean` | 447 | A | — | — | Idelic theta sums over principal ideles as Riemann sums (exists_abs_sub_thetaSum_le). |
| `grh/src/Lib/ClassField/Local/ArtinMap.lean` | 1115 | A | — | — | Local and global Artin maps, algebraic Hecke characters and tame inertia (exists_isTameUnit). |
| `grh/src/Lib/ClassField/Local/InvariantMap.lean` | 352 | A | — | — | The local invariant Br(k) ≅ Q/Z and its behaviour under restriction and maps of local fields (exists_resH2_classOfInvariant_eq). |
| `grh/src/Lib/ClassField/LocalDuality/CrystallineDuality.lean` | 856 | A | — | — | Classes of Galois lattices, pairings and local duality for crystalline cocycles (Period.IsPotentiallyCrystalline.relIndex_dvd_of_orthogonal). |
| `grh/src/Lib/ClassField/LocalDuality/DualityInequality.lean` | 373 | A | — | — | The inequality of local Tate duality for orthogonal groups of cocycles (DiscreteModule.local_duality_card_dvd). |
| `grh/src/Lib/ClassField/LocalDuality/KummerFiniteness.lean` | 388 | A | — | — | Index of l-th powers in a local field and finiteness of Kummer 1-cocycles (finite_Z1). |
| `grh/src/Lib/ClassField/Places/DecompositionCompletion.lean` | 844 | A | — | — | Decomposition groups of places above p as Galois groups of local fields in ℚ̄_p (decompGroup_le). |
| `grh/src/Lib/ClassField/Places/DecompositionCyclotomic.lean` | 394 | B-direct | — | — | Defines the cyclotomic kernel, Q(μ_N) and surjectivity onto (Z/N)×. The Tate-character and inertia lemmas still apply independently. |
| `grh/src/Lib/ClassField/Places/GaloisDefs.lean` | 256 | A | — | — | Vocabulary of Galois theory: places, decomposition, Frobenius elements and inertia (cyclotomicCharIn). |
| `grh/src/Lib/ClassField/Places/Ideles.lean` | 434 | A | — | — | Finite ideles, principal ideles and the class group. finite index of open subgroups (finiteIndex_idele_subgroup_of_isOpen). |
| `grh/src/Lib/ClassField/Places/LocalFields.lean` | 695 | A | — | — | Local fields: Frobenius, uniformisers, normalised valuation, extensions, unramified characters (existsUnique_unramified_char). |
| `grh/src/Lib/ClassField/Places/ProfiniteGalois.lean` | 272 | A | — | — | Profinite Galois groups: continuity, restriction maps and the Galois correspondence (finrank_fixedFieldOf). |
| `grh/src/Lib/ClassField/Places/TameInertia.lean` | 534 | A | — | — | Tame inertia, Frobenius on roots of unity over ℚ_p, the cyclotomic character, Weil pairs (not_dvd_pow_sub_one). |
| `grh/src/Lib/ClassField/Places/ValuationSubrings.lean` | 630 | A | — | — | Valuation subrings over primes, primes from p-adic embeddings, and the efg formula (New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg). |

### grh/src/Lib/Cohomology

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh/src/Lib/Cohomology/Etale/Basic.lean` | 1211 | A | — | — | Cohomology of functors as Ext: test rings, points, functoriality, coefficients (relFreeAb.hom_ext). |
| `grh/src/Lib/Cohomology/Etale/BijectiveComparisons.lean` | 951 | A | — | — | Criteria for comparison maps of Ext cohomology of functors of points to be bijective (isBijective_congr). |
| `grh/src/Lib/Cohomology/Etale/DenseSubfunctors.lean` | 612 | A | — | — | Dense subfunctors, Mayer–Vietoris and partitions along idempotents (hasPartitions_locConstCoeff). |
| `grh/src/Lib/Cohomology/Etale/EllAdicCohomology.lean` | 203 | A | — | — | ℓ-adic cohomology with its Galois action. finiteness and bijectivity from coefficients mod ℓ (IsCohomEquiv.bijective_ellAdicPull). |
| `grh/src/Lib/Cohomology/Etale/FilteredLimits.lean` | 937 | A | — | — | Continuity of cohomology along filtered limits, via test rings and relatively affine maps (IsCohomContinuous.of_hasCohomDenseImage). |
| `grh/src/Lib/Cohomology/Etale/ProperFunctors.lean` | 1005 | A | — | — | Local-to-global principle, density criteria and proper functors for cohomology on test rings (New.Variety.ellAdicCohom.transfer). |
| `grh/src/Lib/Cohomology/Etale/RelativeChains.lean` | 487 | A | — | — | Relative chains ℤ[V]/ℤ[U]: local isomorphisms, transfer, excision and gluing (relFreeAb.prod). |
| `grh/src/Lib/Cohomology/Hodge/CupProduct.lean` | 573 | A | — | — | Pointwise tensor product of functors, total Ext with Yoneda composition, external products (Comparison.pull_cup). |
| `grh/src/Lib/Cohomology/Hodge/DepthVanishing.lean` | 343 | A | — | — | Vanishing of Hodge cohomology with supports below the depth, and Zariski descent (hasZariskiDescent_hodgeCoeff). |
| `grh/src/Lib/Cohomology/Hodge/DiagonalClass.lean` | 282 | A | — | — | The Hodge class of the diagonal of a variety with an atlas, with its local description (exists_diagonal_class). |
| `grh/src/Lib/Cohomology/Hodge/FixedPointFormula.lean` | 1041 | A | — | — | Reduced coincidences and the fixed point formula in Hodge cohomology (New.Variety.IsPointSum.cup_pointClass). |
| `grh/src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean` | 1068 | A | — | — | Grothendieck's symbol [dT/T], cut-out loci and Hodge classes of points (IsPointSum.map_eq_sum_pointClass). |
| `grh/src/Lib/Cohomology/Hodge/Kunneth.lean` | 363 | A | — | — | Künneth formula: Hodge classes on X × X are sums of external products (kunneth). |
| `grh/src/Lib/Cohomology/Hodge/Site.lean` | 401 | A | — | — | Hodge cohomology on algebras with free modules. universal points of charts (EtaleChart.exists_univPoint). |
| `grh/src/Lib/Cohomology/LerayHirsch.lean` | 350 | A | — | — | The Leray–Hirsch map as a map of δ-functors, and dévissage from representable functors (isLerayHirschBasis_of_reprBy). |
| `grh/src/Lib/Cohomology/PointClass/LinearIndependence.lean` | 646 | A | — | — | The Hodge–Tate map keeps classes of points on a projective variety linearly independent (New.Variety.linearIndepOn_hodgeTateMap_pointClass). |
| `grh/src/Lib/Cohomology/PointClass/NoetherNormalization.lean` | 813 | A | — | — | Projective Noether normalisation and homogeneous coordinates of embedded points (IsCoordsWithUnit.exists_mem_open_of_isUnit). |
| `grh/src/Lib/Cohomology/PointClass/ProjectiveNonvanishing.lean` | 952 | A | — | — | The Hodge–Tate map does not kill point classes of the projective line and space (New.Variety.projSpace.hodgeTateMap_pointClass_ne_zero). |
| `grh/src/Lib/Cohomology/PointClass/ProjectiveSpace.lean` | 626 | A | — | — | Projective space as a functor, and injective pull-back along Noether normalisation (New.Variety.CutsOutLocus.IsNoetherNormalization.pullback_injective). |
| `grh/src/Lib/Cohomology/ProjectiveLine/ChernClass.lean` | 1080 | A | — | — | Tate module, Kummer sequence and the first Chern class of O(1) on the projective line (map_etaAt_onElements). |
| `grh/src/Lib/Cohomology/ProjectiveLine/ConstantLineFormula.lean` | 501 | A | — | — | The projective line formula for locally constant ℤ/ℓ coefficients (hasLineFormula_locallyConstant). |
| `grh/src/Lib/Cohomology/ProjectiveLine/PerfectLine.lean` | 521 | A | — | — | The perfect projective line glued from two perfect discs has the cohomology of a point (subsingleton_H_cokernel_gluing). |
| `grh/src/Lib/Cohomology/ProjectiveLine/TiltedLineFormula.lean` | 1056 | A | — | — | Leray–Hirsch bases and the projective line formula for the tilted theory (hasLineFormula_tiltTheory). |
| `grh/src/Lib/Cohomology/ProperBaseChange/LineCharts.lean` | 630 | A | — | — | Mayer–Vietoris for two charts of a line modulo an ideal (exists_eq_locConstSpec_map_sub_map). |
| `grh/src/Lib/Cohomology/ProperBaseChange/PlaceSpace.lean` | 572 | A | — | — | The space of places of residue fields and its properness over the base (exists_eq_projHom_comp_of_le_finiteValueSubring). |
| `grh/src/Lib/Cohomology/ProperBaseChange/SubringSplitting.lean` | 551 | A | — | — | Splitting absolutely integrally closed subrings with a Mayer–Vietoris sequence (absIntegrallyClosedSubrings.exists_isSplitting_isMayerVietorisExact). |
| `grh/src/Lib/Cohomology/ProperBaseChange/Theorem.lean` | 1199 | A | — | — | Proper base change over AIC valuation rings and its consequences for ℤ/ℓ-cohomology (IdealFamily.isDetectedAtPoints_of_proper). |
| `grh/src/Lib/Cohomology/SmoothBaseChange.lean` | 323 | A | — | — | Charted varieties, and smooth base change from a valuation ring to its fraction field (isTestCohomEquiv_baseChangeTransition). |
| `grh/src/Lib/Cohomology/TorsionTheories.lean` | 999 | A | — | — | Tensoring degree-two classes. cohomology theories with ℓ-torsion coefficients (TorsionCoeff.pullbackAlong_oneLocConst_surjective). |
| `grh/src/Lib/Cohomology/WoodsHole.lean` | 294 | A | — | — | Woods Hole (half of Atiyah–Bott): maps killed under λ_h on Hodge classes are h-null (New.Variety.ellAdicCohom.woods_hole). |

### grh/src/Lib/Cyclotomic

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh/src/Lib/Cyclotomic/Kolyvagin/DerivativeCocycles.lean` | 1034 | B-direct | — | — | Constructs derivative cocycles from cyclotomic Gauss sums with Dirichlet Galois action and the Jacobi distribution relation. |
| `grh/src/Lib/Cyclotomic/Kolyvagin/ReciprocityComponentBounds.lean` | 1168 | B-direct | — | — | Bounds rank-one cyclotomic–Dirichlet cocycle components by Kolyvagin derivatives and Stickelberger annihilators. |
| `grh/src/Lib/Cyclotomic/OddSha.lean` | 681 | B-direct | — | — | The uniform odd-Sha length bound assumes E embeds in Q(μ_N). The S₃ splitting field violates this hypothesis. |
| `grh/src/Lib/Cyclotomic/Stickelberger.lean` | 416 | B-direct | — | — | The Jacobi family uses prime-field Gauss sums and a prescribed cyclotomic Galois action for the Stickelberger system. |
| `grh/src/Lib/Cyclotomic/Voronoi.lean` | 461 | B-direct | — | — | Constructs a common Stickelberger integer by twisted power sums for Dirichlet characters modulo N. |

### grh/src/Lib/DiscreteSeries

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh/src/Lib/DiscreteSeries/Bessel/Basic.lean` | 679 | A | — | — | The real unitary group G₁, unipotent coordinates and Bessel functions (DiscreteSeries.besselValueRep). |
| `grh/src/Lib/DiscreteSeries/Bessel/FrameFibre.lean` | 326 | A | — | — | Haar measure of G₁ and the fibre measure on frames (_root_.New.LeGramFibre.mconv_fixerHaar_le). |
| `grh/src/Lib/DiscreteSeries/Bessel/SchurBound.lean` | 672 | A | — | — | Traces and L² bounds for Bessel functions (enorm_besselS_mul). |
| `grh/src/Lib/DiscreteSeries/Bessel/UnipotentHaarMeasure.lean` | 949 | A | — | — | Haar measures on the Bessel unipotent groups 𝖴⁰ ⊆ 𝖴 and σ-finiteness on G₁ (exists_tube). |
| `grh/src/Lib/DiscreteSeries/Bruhat/BigCell.lean` | 405 | A | — | — | The big cell: Bruhat decomposition of terms with non-zero leading minors, and its freeness (big_cell_factors_mem_intGL). |
| `grh/src/Lib/DiscreteSeries/Bruhat/ComplexPlace.lean` | 443 | A | — | — | The place ℂ: polar coordinates, Cartan decomposition and the measure of the hyperboloid (map_orbitPoint_cellLaw_top). |
| `grh/src/Lib/DiscreteSeries/Bruhat/FloorFibre.lean` | 461 | A | — | — | Measures of a floor below fibre measures, at the place ℂ (inv_mconv). |
| `grh/src/Lib/DiscreteSeries/Bruhat/FloorGroups.lean` | 1016 | A | — | — | Floor groups, Weyl elements and the Bessel subgroup of a split unitary group (div_mem_unitaryLevel_of_besselU_mul). |
| `grh/src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean` | 1138 | A | — | — | Heisenberg elements, measures of the floors, hyperbolic bases and Plancherel at a place (Place.plancherel_inequality). |
| `grh/src/Lib/DiscreteSeries/Bruhat/FourierKernels.lean` | 514 | A | — | — | Fourier kernels between solved measures (IsSolvedIn.fourierSqNormLe). |
| `grh/src/Lib/DiscreteSeries/Bruhat/QuadricBlocks.lean` | 282 | A | — | — | Solving the equation of a quadric in a block of coordinates (IsDisintegration.isSolvedIn_quadricMeasure). |
| `grh/src/Lib/DiscreteSeries/Bruhat/SphereFibres.lean` | 130 | A | — | — | The spheres of ℂ^κ as fibres of the standard form (exists_isDisintegration_le_sphereDensity). |
| `grh/src/Lib/DiscreteSeries/Character/FormalDegree.lean` | 592 | A | — | — | Harish-Chandra's formula for formal degrees and stable orbital integrals (harish_chandra_degree_and_orbital). |
| `grh/src/Lib/DiscreteSeries/Character/MultiplicityOrbitalIntegral.lean` | 903 | A | — | — | K-type multiplicities of the discrete series and orbital integrals as Laurent polynomials (New.Orbital.exists_laurent_orbital_integral). |
| `grh/src/Lib/DiscreteSeries/Character/OpenOrbitIntegral.lean` | 632 | A | — | — | Orbital integrals of discrete series coefficients and Weyl characters of U(n) (coeff_eq_zero_of_low_level). |
| `grh/src/Lib/DiscreteSeries/Character/WeylCharacterFormula.lean` | 990 | A | — | — | Laurent polynomials on the torus and Weyl's character and dimension formulas (trace_weylRep). |
| `grh/src/Lib/DiscreteSeries/CuspKernel.lean` | 398 | A | — | — | Kernels kill bounded radical-invariant functions. dilations along isotropic subspaces (New.DiscreteSeries.exists_conj_mem_dilationGroup). |
| `grh/src/Lib/DiscreteSeries/FlenstedJensen/CasimirEigenfunction.lean` | 848 | A | — | — | Flensted-Jensen's integral, analyticity of c_λ and its Casimir eigenvalue (casimir_dsCoeffSmooth). |
| `grh/src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean` | 433 | A | — | — | Harish-Chandra parameters, c_λ, deg_λ, e_λ and holomorphic discrete series (diagTorus). |
| `grh/src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean` | 794 | A | — | — | Integrals of densities over unitary groups and over the flag variety of K_ℂ (integral_haarK_mul_left_of_density). |
| `grh/src/Lib/DiscreteSeries/FlenstedJensen/PsiKTypes.lean` | 495 | A | — | — | First properties of c_λ and its K-types (New.integral_conj_weightMinors_mul_dsCoeff_eq_zero). |
| `grh/src/Lib/DiscreteSeries/FlenstedJensen/RightDerivatives.lean` | 508 | A | — | — | Right derivatives and bump convolution for smooth functions on U(p,q) (rightDeriv_smear). |
| `grh/src/Lib/DiscreteSeries/FlenstedJensen/SquareIntegrability.lean` | 955 | A | — | — | Decay, tail bounds and the L² model of the discrete series coefficient c_λ (integral_tail_le). |
| `grh/src/Lib/DiscreteSeries/Haar/CayleyChart.lean` | 797 | A | — | — | Cayley chart and an explicit Haar measure on the unitary group U(J) (measurePreserving_haarU). |
| `grh/src/Lib/DiscreteSeries/Haar/GramCoordinates.lean` | 446 | A | — | — | Coordinates for the Gram map (exists_measurePreserving_hermCorner). |
| `grh/src/Lib/DiscreteSeries/Haar/GramFibre.lean` | 377 | A | — | — | The fibre measure of the Gram map (LeGramFibre.insert). |
| `grh/src/Lib/DiscreteSeries/Haar/GramPolar.lean` | 427 | A | — | — | The polar formula for the Gram map on bases (lintegral_eq). |
| `grh/src/Lib/DiscreteSeries/Haar/TotalMass.lean` | 482 | A | — | — | Haar measure on U(J): U(n) has mass one, covering bounds for norm balls (lintegral_decay_le). |
| `grh/src/Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean` | 777 | A | — | — | Exponentials in U(diag ε) and holomorphic extension of coefficients of highest vectors (IsHolOfWeight.integral_mul_conj_weightMinors). |
| `grh/src/Lib/DiscreteSeries/Holomorphic/MaximalCompactMinors.lean` | 312 | A | — | — | Maximal compact subgroup, block diagonal matrices and equivariance of minors (IsKDominant.weightMinors_oppBorel_mul). |
| `grh/src/Lib/DiscreteSeries/Holomorphic/ModelFunction.lean` | 698 | A | — | — | The holomorphic model function and discrete series coefficients in the holomorphic chamber (dsCoeff_eq_holMinors). |
| `grh/src/Lib/DiscreteSeries/Holomorphic/PeaksAwayFromCusp.lean` | 621 | A | — | — | The peaks of a bounded holomorphic form lie away from the cusps (New.Rows.IsPeak.le_firstMinimum). |
| `grh/src/Lib/DiscreteSeries/Rigidity/HighestVectorsAndFiltration.lean` | 937 | A | — | — | K-highest vectors, norm bounds, Casimir growth on the filtration, and analytic vectors (IsDerivedAction.form_E_eq_sign_mul). |
| `grh/src/Lib/DiscreteSeries/Rigidity/KernelFixes.lean` | 623 | A | — | — | The idempotent e_λ, the operator π(e_λ), and rigidity of highest vectors of type Λ (integratedRep_fix_of_isKHighest). |
| `grh/src/Lib/DiscreteSeries/Rigidity/RepresentationsAndCasimirs.lean` | 462 | A | — | — | Gl_n-modules, unitary representations of U(J) and a Casimir bound on K-highest vectors (HCParam.IsKHighest.sum_card_sq_add_mul_nonneg). |
| `grh/src/Lib/DiscreteSeries/Theta/BlockRule.lean` | 452 | A | — | — | The block rule for corresponding parameters (isBlockRule_iff_of_character_conj). |
| `grh/src/Lib/DiscreteSeries/Theta/CasimirComparison.lean` | 451 | A | — | — | The Casimir elements of an oscillator pair (IsMatch.centred_casimirValue_eq). |
| `grh/src/Lib/DiscreteSeries/Theta/FockDualPair.lean` | 722 | A | — | — | Fock space oscillator actions, joint harmonics and Fischer decomposition (mapsTo_perpInDegree). |
| `grh/src/Lib/DiscreteSeries/Theta/FockJointHarmonics.lean` | 669 | A | — | — | Weights of matched pairs and uniqueness of joint harmonics in Fock space (IsJointHarmonic.exists_eq_smul_of_column_weight). |
| `grh/src/Lib/DiscreteSeries/Theta/LocalCorrespondence.lean` | 804 | A | — | — | Existence of joint harmonics, Howe's argument and the local theta correspondence (exists_bump_integratedRep_eq). |

### grh/src/Lib/GLn

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh/src/Lib/GLn/Branching/IntegralMap.lean` | 525 | A | — | — | Branching from GL(n+1) to GL(n) × GL(1): integral equivariant branching maps (_root_.New.exists_branching_matrix). |
| `grh/src/Lib/GLn/Branching/NormBound.lean` | 713 | A | — | — | Branching from GL(n+1) to GL(n) × GL(1): the branching vector and the norm bound (weylNormSq_mulVec_le_of_equivariant). |
| `grh/src/Lib/GLn/Dual.lean` | 1151 | A | — | — | Duality of integral GL(n) representations, mixed weights and the Cartan product (exists_isDualPairing_of_isHCParam). |
| `grh/src/Lib/GLn/SchurModule/Basic.lean` | 770 | A | — | — | Schur modules: semi-invariants, minors, Fock pairing, Schur and Gram matrices (detPow_zero). |
| `grh/src/Lib/GLn/SchurModule/GramMatrix.lean` | 716 | A | — | — | Fock pairing, Hermitian norm and Cartan products for the Gram matrix of the Weyl kernel (pairedDetProd). |
| `grh/src/Lib/GLn/SchurModule/LeadingRows.lean` | 502 | A | — | — | Fillings whose columns begin with the leading rows (exists_toPoly_eq_hookNumber_smul_leadingWedge). |
| `grh/src/Lib/GLn/SchurModule/MinorBasis.lean` | 883 | A | — | — | A basis of minor products for Borel semi-invariants over any ring, by induction on rows (exists_isStdMinorFamily). |
| `grh/src/Lib/GLn/SchurModule/Polarisation.lean` | 329 | A | — | — | Irreducibility under U(n)^Φ, polarisation and averaging of determinant polynomials (exists_forall_eq_mul_map_det_pow). |
| `grh/src/Lib/GLn/SchurModule/SchurMatrix.lean` | 1014 | A | — | — | Schur matrices, the standard basis of ∇, its weights and the highest vector (New.continuous_schur). |
| `grh/src/Lib/GLn/SchurModule/SchurNorm.lean` | 378 | A | — | — | Norm bound for Schur matrices and basic facts on the weight representations (gramForm_map_weightRep). |
| `grh/src/Lib/GLn/SchurModule/SchurOrthogonality.lean` | 334 | A | — | — | Algebraic representations of GL(n) on unitary groups: Schur orthogonality (gramForm_highestVector_self). |
| `grh/src/Lib/GLn/SchurModule/TensorModel.lean` | 345 | A | — | — | The Weyl module inside the tensors of its diagram (exists_fillingMatrix_mulVec_eq_iff_mem_span). |
| `grh/src/Lib/GLn/SchurModule/WeylKernel.lean` | 693 | A | — | — | The Weyl kernel and its Gram matrix: the hook number bound, positivity, Schur's lemma (mem_range_scalar_of_commute_schur). |

### grh/src/Lib/GaloisRep

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh/src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean` | 642 | A | — | — | Steps E'/E of base change and commuting families of Hecke operators (exists_remaining_places). |
| `grh/src/Lib/GaloisRep/BaseChange/CongruenceLevelMatching.lean` | 900 | A | — | — | Matching unit pairs at congruence levels and at unramified places of a step (exists_isBaseChangeLevel). |
| `grh/src/Lib/GaloisRep/BaseChange/Defs.lean` | 233 | A | — | — | Twisted norms, matching pairs and base change maps for unitary groups (galoisGf). |
| `grh/src/Lib/GaloisRep/BaseChange/GlobalRoot.lean` | 1015 | A | — | — | Idele Hasse principle, unitary roots and rationality of adelic roots up to coboundary (New.exists_global_root). |
| `grh/src/Lib/GaloisRep/BaseChange/IwahoriEigenforms.lean` | 837 | A | — | — | Hilbert 90 for the pro-p Iwahori group and base change of Iwahori eigenforms (exists_baseChange_isIwahoriEigen). |
| `grh/src/Lib/GaloisRep/BaseChange/PrimeDegreeTransfer.lean` | 922 | A | — | — | Base change in prime degree for definite U(n): a weak base change eigenform (exists_isWeakBaseChange_of_matching). |
| `grh/src/Lib/GaloisRep/BaseChange/ShintaniLift.lean` | 400 | A | — | — | Base change at an inert place carries a label to its Shintani lift (exists_baseChange_hasLabel). |
| `grh/src/Lib/GaloisRep/BaseChange/StepMatchingPairs.lean` | 590 | A | — | — | Hecke-stable matching pairs for a step E'/E at split matched places (exists_isHeckeStableMatching). |
| `grh/src/Lib/GaloisRep/BaseChange/TwistedTraceIdentity.lean` | 1026 | A | — | — | Twisted trace identity for a step E'/E of CM fields of prime degree (New.twisted_trace_identity). |
| `grh/src/Lib/GaloisRep/Hilbert90/TameActions.lean` | 728 | A | — | — | Hilbert 90 for GL_n and units under tame actions on Artinian, finite or profinite rings (IsTameAtLevel.exists_prod_range_pow_apply_eq). |
| `grh/src/Lib/GaloisRep/Hilbert90/UnitaryGroups.lean` | 508 | A | — | — | Hilbert 90 for unitary groups over profinite rings and for finite ideles (hilbert90_finite_idele). |
| `grh/src/Lib/GaloisRep/KillingPolynomials.lean` | 492 | A | — | — | Free cocharacter weights force rank n and identify killing polynomials (card_eq_and_charpoly_eq). |
| `grh/src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` | 730 | B-trans | — | — | The local Iwahori and eigencharacter comparisons use sphericalCompat_std for the attached representations, inheriting the quadratic-step proof. |
| `grh/src/Lib/GaloisRep/LocalGlobal/LabelCompatibility.lean` | 515 | B-trans | — | — | The proof of local-global compatibility for labels obtains an attached representation using sphericalCompat_std. |
| `grh/src/Lib/GaloisRep/LocalGlobal/LocalFormTypes.lean` | 380 | A | — | — | Local GL_N(E_w)-action on forms, parahoric types and labels at a split place (HasParahoricType.hasProductLabel). |
| `grh/src/Lib/GaloisRep/Main/AllRanks.lean` | 798 | B-trans | — | — | The all-ranks compatibility proof invokes sphericalCompat_of_odd and avatarCompatAt_of_hasPrimitiveRoot5040, obtained by quadratic-step descent. |
| `grh/src/Lib/GaloisRep/Main/AttachedRepresentations.lean` | 433 | A | — | — | Attached Galois representations: traces, characteristic polynomials and rank one (New.GaloisRep.Attached.exists_det_eq_avatar). |
| `grh/src/Lib/GaloisRep/Main/CuspidalTypes.lean` | 560 | A | — | — | Cuspidal types, multiplicity-free sums and the Hodge–Tate cocharacter (New.Period.aeval_cocharacter_eq_zero). |
| `grh/src/Lib/GaloisRep/Main/Defs.lean` | 324 | A | — | — | Weights, Hecke polynomials, eigenforms and the filter of most Frobenii (dense_of_mostFrobenii). |
| `grh/src/Lib/GaloisRep/Main/DivisibleSelmerModules.lean` | 171 | A | — | — | Selmer modules with divisible coefficients (length_le_divisibleSelmerLength). |
| `grh/src/Lib/GaloisRep/Main/LocalConditions.lean` | 529 | A | — | — | Local conditions on ℓ-adic Galois representations and their passage to retracts (New.GaloisRep.local_clauses_of_retract). |
| `grh/src/Lib/GaloisRep/Main/OddRank.lean` | 517 | B-trans | — | — | The descent proof of sphericalCompat_of_odd constructs auxiliary fields with imaginary-quadratic subfields and invokes sphericalCompat_of_split. |
| `grh/src/Lib/GaloisRep/Main/QuadraticStep.lean` | 574 | B-direct | — | — | The quadratic auxiliary step explicitly adjoins an imaginary-quadratic subfield with prescribed split places. The input CM field may be general. |
| `grh/src/Lib/GaloisRep/Main/SeedRepresentation.lean` | 862 | B-direct | — | — | The odd-rank seed requires HasQuadSubfield d E and a safe place below which the quadratic prime splits. |
| `grh/src/Lib/GaloisRep/Main/SelmerModules.lean` | 315 | B-direct | — | — | Mixed module. General CM Selmer definitions coexist with cyclotomicPowDirichlet and the cyclotomic odd-component module over Q. |
| `grh/src/Lib/GaloisRep/Main/SplitCase.lean` | 669 | B-direct | — | — | Spherical compatibility in the split case assumes an imaginary-quadratic subfield and prescribes splitting below distinguished places. |
| `grh/src/Lib/GaloisRep/Main/ThetaLift.lean` | 512 | A | — | — | Theta lift of an algebraic form to a larger definite unitary group and its Hecke polynomials (exists_theta_lift_heckePoly). |
| `grh/src/Lib/GaloisRep/Pseudocharacter/Pseudorepresentations.lean` | 711 | A | — | — | Spanning criteria, limits of traces and pseudorepresentations (GaloisRep.exists_continuous_isTraceNondeg_of_tendsto_trace). |
| `grh/src/Lib/GaloisRep/Pseudocharacter/SemisimpleRepresentations.lean` | 653 | A | — | — | Semisimple representations: conjugacy, continuity, cancellation and stable lattices (eventually_exists_isLatticeIn). |
| `grh/src/Lib/GaloisRep/TaylorWiles.lean` | 850 | A | — | — | Auxiliary places, base level, integral Hecke algebra and operators at the auxiliary places (exists_higman_operator). |
| `grh/src/Lib/GaloisRep/WeightCongruence.lean` | 737 | A | — | — | ℓ-adic models of algebraic forms and congruences that change the weight (padicModel_mem_uniformClosure). |

### grh/src/Lib/General

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh/src/Lib/General/Algebra/AbsIntegrallyClosed.lean` | 155 | A | — | — | Absolutely integrally closed rings and their stability properties. Frobenius powers (mem_range_of_isIntegralElem). |
| `grh/src/Lib/General/Algebra/AdicCompletion.lean` | 771 | A | — | — | Adic completeness: p-adic tools, extension by continuity, topological bases (exists_eq_pow_mul_of_not_forall_dvd). |
| `grh/src/Lib/General/Algebra/BlockFittingBound.lean` | 181 | A | — | — | A matrix of relations with small block determinant valuation (exists_rows_addVal_det_le_of_divisible). |
| `grh/src/Lib/General/Algebra/CartanMap.lean` | 640 | A | — | — | Higman's criterion, dévissage and multiplicative functions on finite modules (Cartan map) (IsMultiplicative.eq_one_of_eq_one_on_isHigmanProjective). |
| `grh/src/Lib/General/Algebra/CohomologyBaseChange.lean` | 305 | A | — | — | Flat base change in functor cohomology, and the base change adjunction for algebras (New.Variety.powers_le_comap_powers). |
| `grh/src/Lib/General/Algebra/FittingIdealsAndLengths.lean` | 720 | A | — | — | Relations, relative lengths and Fitting ideals for Selmer group estimates (fittingIdeal.exists_addVal_le_relLength). |
| `grh/src/Lib/General/Algebra/IntegralPowerSeries.lean` | 285 | A | — | — | Integral power series over ℂ_p: jets, the chain rule and the exponential (New.jet_rename). |
| `grh/src/Lib/General/Algebra/LevelModulus.lean` | 392 | A | — | — | Level moduli, residue data as Schwartz–Bruhat functions, and descent in positive degree (New.GaloisRep.eval₂_prod_eq_zero_of_mul_pow). |
| `grh/src/Lib/General/Algebra/LongExactSequences.lean` | 569 | A | — | — | Long exact sequences, four and five lemmas, and Ext with disjoint unions and products (H.pi_bijective). |
| `grh/src/Lib/General/Algebra/MultivariatePolynomials.lean` | 440 | A | — | — | Multivariate polynomials: cost of vanishing, homogenization, Nullstellensatz, Hensel (New.Variety.IsAbsIntegrallyClosedLocal.multivariate_hensel). |
| `grh/src/Lib/General/Algebra/PerfectAlgebras.lean` | 541 | A | — | — | Perfect algebras, étale algebras over perfect rings, and constant Laurent polynomials (perfectRing_of_etale). |
| `grh/src/Lib/General/Algebra/ResidueSums.lean` | 113 | A | — | — | Sums of residues at simple real poles (derivative_nodal_sign_of_strictMono). |
| `grh/src/Lib/General/Algebra/SeriesBounds.lean` | 426 | A | — | — | Integrality of exponentials, logarithms and roots of power series (expSubst_mem_of_pow_mem). |
| `grh/src/Lib/General/Algebra/SeriesCongruences.lean` | 395 | A | — | — | Power series with prime power exponents, congruences and convergent sums (norm_sub_le_of_norm_one_sub_mul_sub_le). |
| `grh/src/Lib/General/Algebra/SharpMinors.lean` | 275 | A | — | — | Maximal minors and lengths (isLeast_length_matrixKernel). |
| `grh/src/Lib/General/Analysis/FiniteFourier.lean` | 260 | A | — | — | Orthogonality, Fourier inversion and matrix Gauss sums over a finite ring (Exchange.exists_matrixFourier_eq_mul_inv_det). |
| `grh/src/Lib/General/Analysis/FourierTransforms.lean` | 346 | A | — | — | Fourier inversion for periodic functions and decay of Fourier transforms (New.exists_pow_mul_norm_fourier_le). |
| `grh/src/Lib/General/Analysis/GaussianIntegral.lean` | 236 | A | — | — | Matrix norm estimates, the Ostrowski–Taussky inequality, and the complex Gaussian integral (integral_gauss). |
| `grh/src/Lib/General/Analysis/HolomorphicIntegrals.lean` | 691 | A | — | — | Strong operator integrals, analyticity of parameter integrals, and Hua's integral bound (New.lintegral_norm_det_add_inv_pow_le). |
| `grh/src/Lib/General/Analysis/MeanValueAndTaylor.lean` | 268 | A | — | — | Circle means, Taylor series at zero, a power bound, and smooth matrix operations (contDiff_matrix_exp). |
| `grh/src/Lib/General/Analysis/PackingAndSobolev.lean` | 261 | A | — | — | Packing bounds for separated points and Sobolev trace inequalities (New.sobolev_trace_cube). |
| `grh/src/Lib/General/Combinatorics.lean` | 416 | A | — | — | The q-binomial theorem, fibre sums, and Schur polynomials in the coefficients (map_prod_rootCoeffEval_eq_zero). |
| `grh/src/Lib/General/Geometry/DenseComplexPoints.lean` | 431 | A | — | — | Dense families of complex points: reduced closures, separation of maps, and arcs (New.exists_valuative_arc_of_isDenseFamily). |
| `grh/src/Lib/General/Geometry/EtaleCharts.lean` | 1061 | A | — | — | Functors of points on algebras: open subfunctors, étale charts, atlases, charted schemes (IsCharted). |
| `grh/src/Lib/General/Geometry/GaloisCovers.lean` | 835 | A | — | — | Complex points over countable rings, Zariski generic members and Galois coverings (IsGaloisCovering.smoothOfRelativeDimension_baseChange). |
| `grh/src/Lib/General/Geometry/GeometricPoints.lean` | 498 | A | — | — | Geometric points, specialisation, separating products and integral abelian varieties (IsSeparatingFamily.prod). |
| `grh/src/Lib/General/Geometry/LineBundles.lean` | 1001 | A | — | — | Line bundles on schemes via ring-valued points: descent and the Picard group (eq_zero_of_isLocalRing). |
| `grh/src/Lib/General/Geometry/PointsOfProperSchemes.lean` | 550 | A | — | — | Functors of points of proper schemes: closed loci, atlases and descent of relations (New.Variety.exists_hom_of_rel). |
| `grh/src/Lib/General/Geometry/ProjectiveSpace.lean` | 866 | A | — | — | Projective space, linear systems and projective embeddings, with Segre and Veronese (IsProjEmbedding.pow). |
| `grh/src/Lib/General/Geometry/SerreTheorem.lean` | 409 | A | — | — | Absolute Frobenius, Serre's theorem on sections of powers, and projective embeddings (HasProjEmbedding.of_isClosedImmersion_pi). |
| `grh/src/Lib/General/Geometry/SmoothnessCriterion.lean` | 462 | A | — | — | Smoothness near an arc from an immersive generic family and a bound on the tangent space (New.Variety.exists_landsIn_smoothOfRelativeDimension). |
| `grh/src/Lib/General/Groups/BesselGroups.lean` | 307 | A | — | — | Block triangular groups, unipotent Bessel groups, Levi and parahoric subgroups (parahoric). |
| `grh/src/Lib/General/Groups/CharacterTheory.lean` | 847 | A | — | — | Characters of finite groups: averages, virtual characters and central projections (sum_norm_sq_conv_le). |
| `grh/src/Lib/General/Groups/CongruenceSubgroups.lean` | 481 | A | — | — | Integral, congruence and unitary matrix groups over a ring, with their topology (U_one_mem_unitaryGroup). |
| `grh/src/Lib/General/Groups/IndexOfProduct.lean` | 25 | A | — | — | The index of a product of subgroups is the product of the indices (New.Seesaw.index_pi_univ). |
| `grh/src/Lib/General/Groups/ProfiniteCharacters.lean` | 413 | A | — | — | ℚ/ℤ, characters of profinite groups, and extension of homomorphisms (New.exists_monoidHom_extend). |
| `grh/src/Lib/General/LinearAlgebra/BlockEmbeddings.lean` | 407 | A | — | — | Extending columns, block matrices and block embeddings (New.DiscreteSeries.isProperMap_inl). |
| `grh/src/Lib/General/LinearAlgebra/Eigenvalues.lean` | 785 | A | — | — | Eigenvalues: traces of powers, common eigenvectors, Amitsur's theorem, Sylvester's law (sylvester_law_of_inertia). |
| `grh/src/Lib/General/LinearAlgebra/GramDeterminant.lean` | 139 | A | — | — | Gram determinants (norm_det_pairing_sq_le). |
| `grh/src/Lib/General/LinearAlgebra/HermiteForm.lean` | 251 | A | — | — | Hermite forms over valuation pairs and integral matrices over valued fields (New.mem_intGL_iff_det). |
| `grh/src/Lib/General/LinearAlgebra/HermitianMatrices.lean` | 396 | A | — | — | Determinants of positive semidefinite matrices, principal minors and hermitian involutions (U.one_le_norm). |
| `grh/src/Lib/General/LinearAlgebra/IdempotentRadical.lean` | 186 | A | — | — | The unipotent radical attached to an idempotent matrix (semiconjBy_radicalHom_aeval_sub). |
| `grh/src/Lib/General/LinearAlgebra/IntegralLattices.lean` | 838 | A | — | — | Integral matrices over subrings: Smith normal form, Gelfand's condition and lattices (New.exists_mulVec_eq_of_annihilator). |
| `grh/src/Lib/General/LinearAlgebra/MatricesNearIdentity.lean` | 405 | A | — | — | Matrices near the identity: Jacobi's formula and norm estimates (isAccretive_of_norm_sub_one_lt). |
| `grh/src/Lib/General/LinearAlgebra/MatrixNormBounds.lean` | 162 | A | — | — | Auerbach's lemma, ultrametric matrix bounds and Gram norms (sqrt_weylNormSq_sum_le). |
| `grh/src/Lib/General/LinearAlgebra/MatrixPolynomials.lean` | 225 | A | — | — | Minors, polynomials of matrices and twisted norms (twistedNorm_diagGL). |
| `grh/src/Lib/General/LinearAlgebra/MinorProducts.lean` | 471 | A | — | — | Products of principal minors, Fischer's inequality and the Cauchy–Binet formula (sum_norm_det_fromCols_sq_le). |
| `grh/src/Lib/General/LinearAlgebra/PartnerAlgebra.lean` | 372 | A | — | — | AreMatched concerns functions on complementary matrix blocks over rings. Its partner law uses a determinant character. |
| `grh/src/Lib/General/LinearAlgebra/PolarDecomposition.lean` | 241 | A | — | — | Gram–Schmidt, tight frames, polar decomposition in U(p,q), forms representing one (New.exists_mem_dotProduct_mulVec_eq_one). |
| `grh/src/Lib/General/LinearAlgebra/TensorChains.lean` | 311 | A | — | — | Chains of linear maps, tensor products of their data, and separation by forms (New.tensor_eq_zero_of_separating). |
| `grh/src/Lib/General/Measure/FibreMeasure.lean` | 235 | A | — | — | Measures below a fibre measure (map). |
| `grh/src/Lib/General/Measure/HaarModulus.lean` | 491 | A | — | — | Pushforward of Haar measures, the modulus of GL_n and the generalised index (submoduleIndex_colLattice_intVectors). |
| `grh/src/Lib/General/Measure/HaarNormalisation.lean` | 227 | A | — | — | Uniqueness of Haar measure, integrals over subgroups and Gaussian normalisation of volumes (lintegral_inv_add_rpow). |
| `grh/src/Lib/General/Measure/IdempotentKernel.lean` | 225 | A | — | — | Fubini and convolution lemmas. idempotent kernels (IsIdempotentKernel.convolution_self). |
| `grh/src/Lib/General/Measure/IntegralOperators.lean` | 450 | A | — | — | Product measures, layer cake bounds, cocompact subgroups and L² bounds of integral operators (continuousAt_unitOrOne). |
| `grh/src/Lib/General/Measure/QuadricDisintegration.lean` | 649 | A | — | — | Measures on hermitian quadrics: existence and uniqueness of disintegrations (isDisintegration_quadricMeasure). |
| `grh/src/Lib/General/NumberTheory/CMFields.lean` | 212 | A | — | — | Criteria for CM fields (adjoinRoot_cm_presentation). |
| `grh/src/Lib/General/NumberTheory/CoefficientInclusion.lean` | 104 | A | — | — | Coefficient rings inside the ring of all integral elements (pow_dvd_geom_sum). |
| `grh/src/Lib/General/NumberTheory/CoefficientRings.lean` | 214 | A | — | — | Coefficient rings of ℓ-adic lattices, and length versus cardinality of modules (CoeffRing.eventually_mem). |
| `grh/src/Lib/General/NumberTheory/EmbeddingsAndDifferent.lean` | 276 | A | — | — | Embeddings, differents and the maximal real subfield of a CM field (roots_map_conjugate). |
| `grh/src/Lib/General/NumberTheory/FrobeniusOrbits.lean` | 269 | A | — | — | Frobenius orbits of roots over finite fields and residue fields at self-conjugate places (New.sum_eq_add_sum_units). |
| `grh/src/Lib/General/NumberTheory/GaussValuation.lean` | 507 | A | — | — | The Gauss valuation of a polynomial over the ring of integers of ℚ̄_ℓ (ellVal_pow_sub_one_le). |
| `grh/src/Lib/General/NumberTheory/ImaginaryQuadraticField.lean` | 588 | B-direct | — | — | Defines quadTwist and entireL for rational Dirichlet characters and the quadratic Chowla–Selberg constant, alongside reusable imaginary-quadratic arithmetic. |
| `grh/src/Lib/General/NumberTheory/LargeResidueField.lean` | 163 | A | — | — | Coefficient rings with a large residue field (frequently_lt_card_residueField). |
| `grh/src/Lib/General/NumberTheory/LatticeCovolumes.lean` | 801 | A | — | — | Lattice indices, primitive matrices, Jacobi's identity and covolumes of fundamental domains (exists_isAddFundamentalDomain_of_integral). |
| `grh/src/Lib/General/NumberTheory/PadicLimitsValuation.lean` | 369 | B-direct | — | — | Mixed file. The norm-pair closure and residue Frobenius powers use 𝓞(QuadField d) and primeNorm d p. The valuation estimates themselves are reusable. |
| `grh/src/Lib/General/NumberTheory/SUnitsAndClassNumber.lean` | 280 | B-direct | — | — | Mixed file. Alongside the general class number bound it proves quadGen and conjugation closure for quadInt d, the CM endomorphism order. |
| `grh/src/Lib/General/Topology.lean` | 178 | A | — | — | Open subgroups, a tube lemma, and procyclic images of ℓ-adic characters (New.Selmer.exists_isGeneratorModKer). |

### grh/src/Lib/LocalGL

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh/src/Lib/LocalGL/Green/CuspidalFunctions.lean` | 741 | A | — | — | Cuspidal class functions on GL_n over a finite field: μ, supports, values, inner products (rankInner_greenCuspidal_mulMoebius). |
| `grh/src/Lib/LocalGL/Green/HallAlgebra.lean` | 1115 | A | — | — | Hall algebra of class functions: induction product, Mackey formula, Frobenius reciprocity (classInner_evalGL_prod). |
| `grh/src/Lib/LocalGL/Green/LabelCharacters.lean` | 663 | A | — | — | Label characters Ξ_c: orthonormality, central idempotents and twisting by χ∘det (evalGL_labelChar_mul_det). |
| `grh/src/Lib/LocalGL/Green/TauFunctions.lean` | 803 | A | — | — | Green's characters of GL_n over a finite field: θ_x, τ_P, labels and their degrees (labelChar_degree_bounds). |
| `grh/src/Lib/LocalGL/Iwahori/HeckeDegrees.lean` | 655 | A | — | — | Iwahori degrees, partial Hecke sums and Satake's formula (partialHecke_dual). |
| `grh/src/Lib/LocalGL/Iwahori/ParahoricStructure.lean` | 816 | A | — | — | Parahoric and pro-p Iwahori subgroups of GL_n over a local field and U_t operators (exists_inv_mul_mul_map_eq_diagGL_mul). |
| `grh/src/Lib/LocalGL/Iwahori/QuadraticRelation.lean` | 476 | A | — | — | Quadratic relation and injectivity of U_t at pro-p Iwahori level (IsExponent.apply_monomial_translate). |
| `grh/src/Lib/LocalGL/Iwahori/SortedExponents.lean` | 918 | A | — | — | Sorted exponents at pro-p Iwahori level (New.exists_sorted_of_detChar). |
| `grh/src/Lib/LocalGL/Iwahori/SphericalExponents.lean` | 639 | A | — | — | Exponents that survive on spherical vectors, and a Hecke operator on parahoric eigenvectors (New.IsExponent.eq_zero_of_eq_zero_on_spherical). |
| `grh/src/Lib/LocalGL/Shintani/CosetDescent.lean` | 829 | A | — | — | Descent of class functions along a coset and lifts from GL_n(k') ⋊ Gal(k'/k) (exists_lift_brauerLift). |
| `grh/src/Lib/LocalGL/Shintani/CosetRootChoice.lean` | 539 | A | — | — | Root choices in a coset, induction, and extension of invariant characters (DescendsOnCoset.induce). |
| `grh/src/Lib/LocalGL/Shintani/LiftingGreenCharacters.lean` | 744 | A | — | — | Shintani lifting of Green's characters along extensions of prime degree (shintani_lift_labelChar). |
| `grh/src/Lib/LocalGL/SphericalChainLemma.lean` | 627 | A | — | — | Chains of roots of the Hecke polynomial of a spherical vector (New.Patching.pairing_aeval_heckeCoset_eq_zero). |

### grh/src/Lib/PadicComparison

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh/src/Lib/PadicComparison/Completion.lean` | 518 | A | — | — | Derived completeness, adic approximation of comparisons and completed base change (New.Variety.Comparison.coeffCompBijective_id_iff_restrict). |
| `grh/src/Lib/PadicComparison/Crystalline/ComparisonMap.lean` | 1278 | A | — | — | Crystalline comparison: bijectivity on étale charts and spanning of period cohomology (span_range_crysComparison_pull_eq_top). |
| `grh/src/Lib/PadicComparison/Crystalline/DividedPowerEnvelope.lean` | 584 | A | — | — | Divided power envelopes, lifts modulo divided powers, and one divided power variable (koszulExact_pd_line). |
| `grh/src/Lib/PadicComparison/CrystallineFrobenius.lean` | 827 | A | — | — | Crystallinity of p-adic cohomology of charted proper schemes and Frobenius congruences (ellAdicCohom.isCrystalline_and_linearFrob_rel). |
| `grh/src/Lib/PadicComparison/Descent/AlmostDescent.lean` | 940 | A | — | — | Almost coefficients, v-descent for perfect algebras and acyclicity of tilt points (isAcyclicOnPerfect_almostCoeff). |
| `grh/src/Lib/PadicComparison/Descent/TestCategory.lean` | 657 | A | — | — | Divided power ideal, p-adic test rings, tilt, Witt vectors and reduction modulo p (isSMulRegular_tensor_of_flat_mod). |
| `grh/src/Lib/PadicComparison/Descent/TestCovers.lean` | 619 | A | — | — | P-adic tests: tilts, Fontaine's map, covers by tests and flat base change (hasFlatBaseChange_of_iso_reprBy). |
| `grh/src/Lib/PadicComparison/Duality/GoodPairs.lean` | 727 | A | — | — | Good pairs: excision, Thom retraction and Alexander duality for principal opens (isFiniteLerayHirsch_standard_etale). |
| `grh/src/Lib/PadicComparison/Duality/LineIntegration.lean` | 978 | A | — | — | Integration over ℙ¹, compared cohomology theories, and moving kernel classes in (ℙ¹)^d (isFiniteLerayHirsch_topPoints_of_surjective). |
| `grh/src/Lib/PadicComparison/HodgeTate/ExtCocycles.lean` | 355 | A | — | — | Ext¹ classes of cocycles of functors, and contraction on exterior algebras (contraction_mul). |
| `grh/src/Lib/PadicComparison/HodgeTate/GaloisWeight.lean` | 272 | A | — | — | Galois twists and the weight of the Hodge–Tate map (hodgeTateMap_galois_twist). |
| `grh/src/Lib/PadicComparison/HodgeTate/GenericFibre.lean` | 497 | A | — | — | The ring R[1/p] of a p-adic test and the square-zero extension W(R♭)[1/p]/(ker θ)² (teichmullerLift). |
| `grh/src/Lib/PadicComparison/HodgeTate/Map.lean` | 855 | A | — | — | The Hodge–Tate maps λ_h on pairs (S, M): construction, properties and restriction (IsChartCovered.pairRestrictBijective). |
| `grh/src/Lib/PadicComparison/HodgeTate/PeriodMap.lean` | 375 | A | — | — | The period map for ℓ-adic cohomology on p-adic tests, and Hodge–Tate weights (New.Variety.exists_hasHodgeTateWeight). |
| `grh/src/Lib/PadicComparison/Primitive/ComparisonTheorem.lean` | 430 | A | — | — | The primitive comparison theorem and finiteness of p-adic cohomology (ellAdicCohom.continuous_galoisAction). |
| `grh/src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` | 696 | A | — | — | Tilts and period coefficients of p-adic tests: products, comparisons, theories (tiltTheory). |
| `grh/src/Lib/PadicComparison/Primitive/Periods.lean` | 321 | A | — | — | The primitive comparison with period coefficients (exists_primitive_period_comparison). |
| `grh/src/Lib/PadicComparison/ToricTower.lean` | 837 | A | — | — | Wang sequence on C × Bℕ, lines, and root systems of units via periodic sequences (PadicTest.isLine_compatibleRoots). |

### grh/src/Lib/PadicHodge

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh/src/Lib/PadicHodge/ArtinSchreierSequence.lean` | 518 | A | — | — | W(𝔪^♭), the diagonal tensor module W(C^♭) ⊗ T and the Artin–Schreier sequence (TateTwist.smallPart_spec). |
| `grh/src/Lib/PadicHodge/BlochKato.lean` | 898 | A | — | — | Bloch–Kato crystalline cocycles: reduction modulo p^m, rank and vanishing (crysCocycles.apply_eq_zero_of_cyclotomicGp). |
| `grh/src/Lib/PadicHodge/Characters.lean` | 1104 | A | — | — | P-adic avatars of Hecke characters and local conditions for twists and characters (AvatarCompatAt.isSphericalAbove_of_unramified). |
| `grh/src/Lib/PadicHodge/Crystalline/Basic.lean` | 695 | A | — | — | Crystalline and potentially crystalline representations and admissibility (equivFun_tensorAction). |
| `grh/src/Lib/PadicHodge/Crystalline/FixedRatios.lean` | 401 | A | — | — | Bounded poles, φ-fixed elements of B_max, and ratios of periods fixed near 1 (Period.Bmax.exists_witt_ratio). |
| `grh/src/Lib/PadicHodge/Crystalline/HodgeTateForms.lean` | 180 | A | — | — | Semilinear forms of given weight: independence, finiteness, and jumps read off a basis (hasJumps_of_basis). |
| `grh/src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean` | 886 | A | — | — | Hodge frames and Hodge–Tate jumps under operations on representations (IsPotentiallyCrystalline.sum_jump_eq_jump_overZp). |
| `grh/src/Lib/PadicHodge/Crystalline/Regularity.lean` | 787 | A | — | — | Regularity of B_max, closure of admissibility, and crystalline descent from inertia (New.Period.IsPotentiallyCrystalline.isCrystalline_of_inertia_fixes). |
| `grh/src/Lib/PadicHodge/Kisin/Bicommutant.lean` | 579 | A | — | — | The ring S_B of a chart and extension of S-linear maps of A_inf to B^+ (z_dvd_of_dvd_E_pow_mul). |
| `grh/src/Lib/PadicHodge/Kisin/Charts.lean` | 829 | A | — | — | Power series charts Λ⟦z⟧ in A_inf: Weierstrass division and fixed elements (eventually_exists_coeff_eq_of_fixed). |
| `grh/src/Lib/PadicHodge/Kisin/FrameTheorem.lean` | 1062 | A | — | — | The frame theorem for Kisin modules and stability under normalising Galois elements (smul_mem_kisinAinf). |
| `grh/src/Lib/PadicHodge/Kisin/KummerChartDeRham.lean` | 484 | A | — | — | Kummer charts: the different, the primes φ^a E of A_inf and their images in B_dR (smul_sub_mem_hodgeFil_of_valueField). |
| `grh/src/Lib/PadicHodge/Kisin/KummerChartExistence.lean` | 458 | A | — | — | Witt coefficients, the Frobenius group action and existence of Kummer charts (exists_kummerChart). |
| `grh/src/Lib/PadicHodge/Kisin/Modules.lean` | 737 | A | — | — | Kisin modules of Kummer charts: lattices with jump sets, letter projectors, invariant forms (formsOfType_subset_pred_of_notMem). |
| `grh/src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean` | 1033 | A | — | — | Period matrices over a chart: lattice bases and existence for crystalline lattices (IsChartOf.exists_isPeriodMatrixOf). |
| `grh/src/Lib/PadicHodge/Kisin/PeriodMatrixFrame.lean` | 508 | A | — | — | The frame theorem for a period matrix, with Frobenius and Galois action on the frame (IsPeriodMatrix.exists_frame). |
| `grh/src/Lib/PadicHodge/Limit/CrystallineLimit.lean` | 725 | A | — | — | Uniform period bounds and limits of crystalline lattices with bounded jumps (isCrystalline_of_trace_limit). |
| `grh/src/Lib/PadicHodge/Limit/TraceLimit.lean` | 919 | A | — | — | Hodge–Tate jumps with bounded denominators and local conditions at limits of traces (local_clauses_of_trace_limit). |
| `grh/src/Lib/PadicHodge/PeriodRings/Ainf.lean` | 1037 | A | — | — | The ring A_inf, the elements ε, μ, τ, ξ, the kernel of θ and adic completeness (Ainf.isAdicComplete_span_singleton). |
| `grh/src/Lib/PadicHodge/PeriodRings/AxTheorem.lean` | 534 | A | — | — | Tilting, Fontaine's θ, the ring O_C and Ax's theorem on Galois invariants in ℂ_p (exists_algebraic_of_fixed_near_one). |
| `grh/src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean` | 1090 | A | — | — | The period rings A, B⁺, B and B_dR⁺: θ, Frobenius, domains and contraction (New.Period.exists_Ainf_eq_of_contraction). |
| `grh/src/Lib/PadicHodge/PeriodRings/DeRhamPeriods.lean` | 447 | A | — | — | The cyclotomic action on μ, the period t, and the de Rham field B_dR (Bmax.fundamental_sequence_surjective). |
| `grh/src/Lib/PadicHodge/RadiusLemma.lean` | 542 | A | — | — | The radius lemma: after Frobenius a frame is a constant basis times a unit over A (radius_lemma). |
| `grh/src/Lib/PadicHodge/TateSen.lean` | 550 | A | — | — | Tate's vanishing theorem, Hodge–Tate elimination and the filtration of B_dR (BdR.exists_sub_mem_of_smul_sub_mem). |

### grh/src/Lib/Shimura

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh/src/Lib/Shimura/AbelianScheme/Basic.lean` | 511 | A | — | — | Abelian schemes: base change, finite kernels and constant functions (New.Variety.hasConstFunctions_of_isPullback). |
| `grh/src/Lib/Shimura/AbelianScheme/IsogenyFlatness.lean` | 290 | A | — | — | Isogenies: factorisation of homomorphisms, finiteness and flatness (isIsogeny_of_locallyQuasiFinite). |
| `grh/src/Lib/Shimura/AbelianScheme/Pairings.lean` | 389 | A | — | — | Pairings of line bundle classes on abelian schemes and their fpqc descent (New.Variety.pairing_eq_of_fpqc_cover). |
| `grh/src/Lib/Shimura/AbelianScheme/TangentCoordinates.lean` | 578 | A | — | — | Étale coordinates at zero, infinitesimal points and unramified torsion (New.Variety.eq_zero_of_nsmul_eq_zero_of_comp_eq_zero). |
| `grh/src/Lib/Shimura/ArcExtension.lean` | 619 | A | — | — | Uniformisations over an arc: theta coordinates, Weil pairing and extension of maps (exists_hom_of_hasThetaCoords). |
| `grh/src/Lib/Shimura/ComplexTheta/AppellHumbertData.lean` | 736 | A | — | — | Theta functions on complex tori: Appell–Humbert data and factors of automorphy (IsAppellHumbert.eq_exp_of_ne_zero). |
| `grh/src/Lib/Shimura/ComplexTheta/DimensionFormula.lean` | 790 | A | — | — | Theta functions on complex tori: dimension formula, base points, multipliers (IsAppellHumbert.normalizedShift_normalizedShift). |
| `grh/src/Lib/Shimura/CongruenceRelation/EichlerShimura.lean` | 219 | A | — | — | The congruence relation and the trivial action of inertia on ℓ-adic cohomology (galoisAction_eq_one_of_inertia). |
| `grh/src/Lib/Shimura/CongruenceRelation/HeckeNeighbours.lean` | 1053 | B-direct | — | — | The Hecke-neighbour comparison uses safe places distinguished by their restrictions to QuadField d₀. |
| `grh/src/Lib/Shimura/CongruenceRelation/KernelReduction.lean` | 887 | A | — | — | Reduction of isogeny kernels: Cartier density, the tangent line and torsion sections (exists_param_pow_card_eq_zero). |
| `grh/src/Lib/Shimura/Deformation/TangentBound.lean` | 860 | A | — | — | Drinfeld lifting over k[ε] and a bound on the tangent space of the moduli scheme (_root_.New.Variety.finrank_tangent_le_card_index_sub_one). |
| `grh/src/Lib/Shimura/Deformation/TangentCount.lean` | 501 | A | — | — | Counting w-torsion points bounds a space of natural semilinear functions by n − 1 (finrank_le_of_placeTorsion). |
| `grh/src/Lib/Shimura/Eigenspace.lean` | 769 | B-direct | — | — | The model cutting out the Galois representation is parameterized by HasQuadSubfield d₀ E. |
| `grh/src/Lib/Shimura/GoodReduction/GaussSums.lean` | 478 | A | — | — | Hermitian tori with multiplications, Gauss sums and unfolding of the Poincaré kernel (isSelfAdjoint_quotMean_pow). |
| `grh/src/Lib/Shimura/GoodReduction/MultiplicativeNorm.lean` | 999 | A | — | — | Good reduction of theta tori from shift bounds on kernels of multiplications (New.ThetaTori.ThetaTorus.hasGoodReduction_and_val_card_eq_one). |
| `grh/src/Lib/Shimura/GoodReduction/TorsionSizes.lean` | 480 | A | — | — | Sizes of theta functions at torsion points: products, bounds and shift bounds (IsAmpleType.eventually_isPosRiemann_smul_sub). |
| `grh/src/Lib/Shimura/HeckeTower/HeckeData.lean` | 1000 | B-direct | — | — | Defines HasQuadSubfield and the split-prime test using β in 𝓞(QuadField d), then uses these to define safe levels. |
| `grh/src/Lib/Shimura/HeckeTower/Model.lean` | 929 | B-direct | — | — | The Model structure itself takes d₀ and HasQuadSubfield d₀ E. The split-place congruence data depend on them. |
| `grh/src/Lib/Shimura/IntegralModel/BallImmersion.lean` | 492 | A | — | — | Balls immerse. holomorphy, arcs and complex points of the covers (point_surjective). |
| `grh/src/Lib/Shimura/IntegralModel/PELDataExistence.lean` | 471 | B-direct | — | — | The PEL datum with good levels is constructed by choosing embeddings distinguished on the specified imaginary-quadratic subfield. |
| `grh/src/Lib/Shimura/IntegralModel/TowerExistence.lean` | 476 | B-direct | — | — | The existence of this particular Kuga–Sato model requires HasQuadSubfield d₀ E throughout its good-place conditions. |
| `grh/src/Lib/Shimura/IntegralModel/UniversalFamily.lean` | 1056 | A | — | — | The universal family: models along arcs, rigid fibres and points of linear data (smooth_and_isDenseFamily_and_exists_comp_eq_act). |
| `grh/src/Lib/Shimura/ThetaGroup.lean` | 538 | A | — | — | Lifts of morphisms to sections of line bundles, and theta structures on abelian schemes (IsThetaStructure.card_nsmul_eq_zero_of_isTranslationLift). |
| `grh/src/Lib/Shimura/ThetaModuli/FamilyFromPoints.lean` | 1110 | A | — | — | Linear systems and theta families from dense complex points carrying theta tori (Variety.exists_thetaFamily_of_points). |
| `grh/src/Lib/Shimura/ThetaModuli/FlatClosure.lean` | 948 | A | — | — | Flat families of ideals cut out by points and the flat closure of theta points (exists_isFlatClosure). |
| `grh/src/Lib/Shimura/ThetaModuli/PELThetaTori.lean` | 1144 | A | — | — | PEL data, the adelic Riemann form and theta coordinates of polarised period maps (thetaCoord_vector_ne_zero). |
| `grh/src/Lib/Shimura/ThetaModuli/ThetaFamilyRigidity.lean` | 622 | A | — | — | Theta objects of PEL moduli problems, their pull-backs, and rigidity over local rings (eq_and_comp_toFamily_eq_of_hom). |
| `grh/src/Lib/Shimura/ThetaModuli/UniversalFamily.lean` | 535 | A | — | — | Existence of the universal theta family over a smooth projective base (nonempty_universalFamily). |
| `grh/src/Lib/Shimura/ThetaNormality/NormalGeneration.lean` | 713 | A | — | — | Orthogonality of theta translates and balls of integral theta functions (thetaNorm_lt_iff_coords). |
| `grh/src/Lib/Shimura/ThetaNormality/RiemannRelation.lean` | 721 | A | — | — | Riemann's theta relation and the reduction of theta functions at a valuation (_root_.New.paddingTuple). |
| `grh/src/Lib/Shimura/TraceFormula/DefiniteTrace.lean` | 607 | A | — | — | Trace formula for algebraic forms, finiteness of signed frame classes, the definite side (trace_definiteForms_eq_finsum_countTerm). |
| `grh/src/Lib/Shimura/TraceFormula/MarkedDefiniteSums.lean` | 850 | A | — | — | For a function with a cuspidal type at one place, marked and definite orbit sums agree (finsum_countTerm_marked_eq_definite). |
| `grh/src/Lib/Shimura/TraceFormula/TestFunction.lean` | 388 | A | — | — | Test vectors, and the regular Hecke element that does not kill them (exists_test_function). |
| `grh/src/Lib/Shimura/Transfer/Lefschetz.lean` | 546 | B-direct | — | — | The trace formula for the Hecke model assumes HasQuadSubfield d₀ E in its model variables. |
| `grh/src/Lib/Shimura/Transfer/MarkedPairs.lean` | 231 | A | — | — | Eigenline reflections of a separable matrix, and the term of the count at a marked triple (countTerm_mk). |
| `grh/src/Lib/Shimura/Transfer/WeightOccurs.lean` | 710 | B-direct | — | — | Uses HasQuadSubfield d₀ E, places above the quadratic subfield, and the resulting local Hecke model in the coefficient-system construction. |
| `grh/src/Lib/Shimura/Uniformisation/AdelicFrames.lean` | 677 | A | — | — | Adelic frames over a CM field, torsion classes, period lattices and period maps (New.Variety.exists_matrix_torsionClass_eq). |
| `grh/src/Lib/Shimura/Uniformisation/AppellHumbert.lean` | 471 | A | — | — | Existence in Appell–Humbert: projective embeddings are given by theta functions (New.Uniformisation.appell_humbert). |
| `grh/src/Lib/Shimura/Uniformisation/BallModel.lean` | 996 | A | — | — | Period signatures, analytic families of theta tori and the ball chart of moduli points (exists_isBallFamily). |
| `grh/src/Lib/Shimura/Uniformisation/HolomorphicFamilies.lean` | 978 | A | — | — | Holomorphic families of complex points, jets, uniformisations and theta coordinates (riemannForm_eq_of_isFrame). |
| `grh/src/Lib/Shimura/Uniformisation/LieExponential.lean` | 790 | A | — | — | Exponential of compact commutative Lie groups and uniformisation of abelian varieties (LineBundle.IsProjEmbedding.nonempty_uniformisation). |
| `grh/src/Lib/Shimura/Uniformisation/ModelExists.lean` | 462 | A | — | — | Every full complex object is modelled on a point (g, ℓ) (exists_torusModel). |
| `grh/src/Lib/Shimura/Uniformisation/TorusModel.lean` | 802 | A | — | — | Objects modelled on complex tori and their homomorphisms as rational matrices (exists_isogeny). |

### grh/src/Lib/SiegelWeil

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh/src/Lib/SiegelWeil/Formula/LagrangianZeroTerms.lean` | 963 | A | — | — | Lagrangians, zero terms of the Weil representation and vanishing of dominated functionals (New.SiegelWeil.eq_zero_of_le_tsum_zeroTerm). |
| `grh/src/Lib/SiegelWeil/Formula/StrongApproximation.lean` | 228 | A | — | — | Strong approximation and constancy of automorphic functions in equal rank (New.Exchange.IsAutFunction.apply_eq_apply_one). |
| `grh/src/Lib/SiegelWeil/Formula/WeilRange.lean` | 826 | A | — | — | Siegel sets and the Siegel–Weil formula in Weil's range (New.SiegelWeil.siegel_weil). |
| `grh/src/Lib/SiegelWeil/Mass.lean` | 463 | A | — | — | Masses of definite hermitian lattices and ideal zeta bounds for adelic Gauss sums (idealZeta_intAdeles_pow_le). |
| `grh/src/Lib/SiegelWeil/NeighbourLattices.lean` | 696 | A | — | — | Neighbours of the standard lattice (q_mul_norm_finMultiplier_mul_sq_le). |
| `grh/src/Lib/SiegelWeil/OneVector/ClassGaussSums.lean` | 256 | A | — | — | Gauss sums of classes modulo a lattice at a finite place (measure_residueClass_le_lintegral). |
| `grh/src/Lib/SiegelWeil/OneVector/FinitePlaceDensity.lean` | 743 | A | — | — | Local measure bounds and local densities at a finite place (integral_eq_mul_of_section). |
| `grh/src/Lib/SiegelWeil/OneVector/ResidueClasses.lean` | 92 | A | — | — | Classes modulo a lattice at a finite place (volume_residueClass). |
| `grh/src/Lib/SiegelWeil/OneVector/SemilocalDensityBounds.lean` | 237 | A | — | — | Bounds for local densities at finitely many finite places (one_add_enorm_measure_intVectors_sub_one_le). |
| `grh/src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` | 890 | A | — | — | Siegel–Weil for one vector, Siegel's class sum formula and the ratio of masses (New.abs_log_mass_ratio_sub_le). |
| `grh/src/Lib/SiegelWeil/OneVector/StandardQuadrics.lean` | 181 | A | — | — | The quadrics of the standard form at a finite place (IntegralPlace.exists_kernel_isDisintegration_le). |
| `grh/src/Lib/SiegelWeil/RallisInner/Doubling.lean` | 656 | A | — | — | Doubling: clean data, the doubling identity and the inner product formula (exists_integral_isotropic_frame). |
| `grh/src/Lib/SiegelWeil/RallisInner/SharpData.lean` | 984 | A | — | — | Rallis' inner product formula for sharp data and injectivity of the theta lift (vacuumSum_eq_L_div_eulerProd). |
| `grh/src/Lib/SiegelWeil/Reproduction.lean` | 454 | A | — | — | Holomorphic Fock vectors and a reproducing formula by theta lifts (reproducing_formula_modKernel). |
| `grh/src/Lib/SiegelWeil/SingularForms/CentreCoefficients.lean` | 841 | A | — | — | Fourier coefficients along the centre of a unipotent radical and their partial means (partialMean_radicalElement_mul). |
| `grh/src/Lib/SiegelWeil/SingularForms/UnimodularCoefficients.lean` | 864 | A | — | — | Singular forms governed by unimodular coefficients (centreCoeff_eq_zero_of_unimodular). |
| `grh/src/Lib/SiegelWeil/Tower/ConstantTerm.lean` | 721 | A | — | — | The constant term of a theta integral, unfolded along isotropic lines (exists_unfold_constant_term). |
| `grh/src/Lib/SiegelWeil/Tower/FiniteTateIntegral.lean` | 374 | A | — | — | Products of L-values and Tate's integral at the finite places (integral_ideleClass_tsum). |
| `grh/src/Lib/SiegelWeil/Tower/FunctionalEquation.lean` | 444 | A | — | — | The functional equation of the L-function of a tamely ramified character (exists_analytic_extension_ne_zero). |
| `grh/src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean` | 899 | A | — | — | Removing a plane: the constant term on the side of the large space (exists_planeConstantTerm_eq_thetaLarge_dualCone). |
| `grh/src/Lib/SiegelWeil/Tower/LineGaussSums.lean` | 666 | A | — | — | Standard partners, shear invariance, Gauss sums along lines and coefficients of lifts (comp_mul_mem_ker). |
| `grh/src/Lib/SiegelWeil/Tower/LineTerms.lean` | 365 | A | — | — | Coordinates on a line parabolic and Poisson's formula for terms along lines (isAdapted_lineTermSplitting). |
| `grh/src/Lib/SiegelWeil/Tower/PrincipalIdeles.lean` | 94 | A | — | — | Principal ideles and a majorant on the complex torus (integrable_prod_inv_one_add_log_sq). |
| `grh/src/Lib/SiegelWeil/Tower/RealConeIntegral.lean` | 253 | A | — | — | The real cone integral (isSchwartzVector_integral_coneIntegrand). |
| `grh/src/Lib/SiegelWeil/Tower/TestVector.lean` | 419 | A | — | — | The test vector of the zeta integral (coneIntegrand_tateVector). |
| `grh/src/Lib/SiegelWeil/UnramifiedSeries/RallisSeries.lean` | 670 | A | — | — | The series of translates weighted by the coefficients of the vacuum (vacuumSum_eq_of_hasProd). |
| `grh/src/Lib/SiegelWeil/UnramifiedSeries/VacuumCoefficients.lean` | 664 | A | — | — | Vacuum coefficients, coset representatives and the weight of steps through neighbours (tsum_ofReal_norm_vacuumCoeff_le). |

### grh/src/Lib/Weil

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh/src/Lib/Weil/CompactLift/DefiniteThetaLift.lean` | 351 | A | — | — | Theta lifts between definite unitary groups and algebraic lifts by jets (isThetaLift_thetaKernel). |
| `grh/src/Lib/Weil/CompactLift/ThetaKernelDefs.lean` | 421 | A | — | — | The jet matrix of a definite pair is a kernel for algebraic forms (thetaKernel). |
| `grh/src/Lib/Weil/Construction/AdelicRepresentation.lean` | 1075 | A | — | — | The adelic Weil representation on 𝒮(V) and its theta functional (hasSum_dataInner). |
| `grh/src/Lib/Weil/Construction/CanonicalTheta.lean` | 227 | A | — | — | Independence of the theta functional of the chosen group element. transport and sums (theta_boxProd). |
| `grh/src/Lib/Weil/Construction/FiniteCocycle.lean` | 475 | A | — | — | The finite cocycle as a finite Gauss sum, and its triviality (_root_.New.finAction). |
| `grh/src/Lib/Weil/Construction/FiniteMultiplier.lean` | 1050 | A | — | — | Finite Heisenberg datum, its lattice vacuum and the finite multiplier (finMultiplier_eq_of_supportedOn). |
| `grh/src/Lib/Weil/Construction/FourierInversion.lean` | 492 | A | — | — | Fourier inversion for theta functions (Space.norm_mul_vacElem_le_one_of_eq_sum). |
| `grh/src/Lib/Weil/Construction/HeisenbergModel.lean` | 740 | A | — | — | Heisenberg cocycles, vacua, the reproducing model and Schur's lemma (form_eq_mul_modelInner). |
| `grh/src/Lib/Weil/Construction/ProductsAndTransport.lean` | 439 | A | — | — | Products of data along a splitting of coordinates, and changes of coordinates (starCoordEquiv). |
| `grh/src/Lib/Weil/Construction/ThetaDictionary.lean` | 626 | A | — | — | The dictionary between vectors and theta functions (Space.isThetaFunction_iff). |
| `grh/src/Lib/Weil/Construction/ThetaJets.lean` | 296 | A | — | — | Jet series of theta functions and translation by rational vectors (semichar_finiteImage). |
| `grh/src/Lib/Weil/Construction/VacuumProjections.lean` | 981 | A | — | — | Vacuum projections and the finite part of the Weil representation (eventually_omega_eq_self). |
| `grh/src/Lib/Weil/Construction/WeilData.lean` | 193 | A | — | — | Splitting characters, Weil data, and the adelic Heisenberg cocycle and vacuum (adelicHeisenberg). |
| `grh/src/Lib/Weil/Construction/WeilOperators.lean` | 881 | A | — | — | Weil operators, orthogonal sums and transport of the reproducing model (norm_transport). |
| `grh/src/Lib/Weil/DualPair/Defs.lean` | 722 | A | — | — | Hom(S,T), the Weil representation and theta kernel of a pair, and data modulo an ideal (hom_point_inv_mul_kronecker). |
| `grh/src/Lib/Weil/DualPair/FiniteAction.lean` | 527 | A | — | — | Weil representation of unitary pairs: finite action, sums, negation and change of point (Space.pairTheta_move). |
| `grh/src/Lib/Weil/DualPair/Flip.lean` | 611 | A | — | — | Flipping a dual pair by adjoints: Weil actions and theta kernels modulo ideals (exists_modKernel_flip_line). |
| `grh/src/Lib/Weil/DualPair/GaloisLaw.lean` | 411 | A | — | — | Semilinear maps intertwining the Weil action up to σΔ/Δ (exists_map_schrodingerOp). |
| `grh/src/Lib/Weil/DualPair/HolomorphicData.lean` | 334 | A | — | — | Holomorphic data, functions of a level, and theta kernels modulo 𝔪 as level multipliers (mul_modKernel_mem_rapidOfLevel). |
| `grh/src/Lib/Weil/DualPair/KernelDecay.lean` | 592 | A | — | — | Rapid decay of theta kernels of unitary dual pairs under support conditions (pairTheta_modDatum_decay_of_rightInv). |
| `grh/src/Lib/Weil/DualPair/KernelLaws.lean` | 560 | A | — | — | Theta kernels of unitary pairs modulo an ideal: formal laws and seesaw identities (Rows.modKernelStdSpace_block). |
| `grh/src/Lib/Weil/DualPair/Kronecker.lean` | 53 | A | — | — | The action x ↦ hxg⁻¹ on matrices as a map of unitary groups (New.map_kronecker). |
| `grh/src/Lib/Weil/DualPair/MixedModel.lean` | 435 | A | — | — | Mixed models and zero terms of a pair with one split space: Levi and radical laws (homSlice_radicalElement). |
| `grh/src/Lib/Weil/DualPair/ShortIsotropicVectors.lean` | 598 | A | — | — | Short isotropic vectors and means of theta functionals over isotropic subspaces (Space.exists_norm_sub_subspaceMean_le). |
| `grh/src/Lib/Weil/DualPair/ThetaIntegrals.lean` | 500 | A | — | — | Terms of theta kernels at rational matrices and basic laws of theta integrals (ReadsAt.isTargetBounded). |
| `grh/src/Lib/Weil/DualPair/ThetaLiftConvergence.lean` | 553 | A | — | — | Growth of theta kernels and convergence of theta lifts (petersson_lift_eq_petersson_descent). |
| `grh/src/Lib/Weil/DualPair/TwoEdges.lean` | 311 | A | — | — | Two edges V → V′ → V″ joined into one datum of the pair (V′, V⁻ ⊕ V″) (theta_tripleWeil_rat_mul). |
| `grh/src/Lib/Weil/DualPair/WeilAction.lean` | 818 | A | — | — | Laws of the Weil action of a pair: translations, real points, levels, rational maps (IsThetaLift). |
| `grh/src/Lib/Weil/Fock/Basic.lean` | 932 | A | — | — | The Fock model of the Weil representation of U(ε) at a real place (realBoxProd_polyVector). |
| `grh/src/Lib/Weil/Fock/OscillatorPair.lean` | 609 | A | — | — | Harmonic matrix coefficients of the Weil representation and oscillator pairs on matrices (principalMinor_kronecker_one). |
| `grh/src/Lib/Weil/Fock/PolynomialVectors.lean` | 467 | A | — | — | Polynomial vectors in Fock space: inner product, density and Weil derivative (hasDerivAt_realWeil). |
| `grh/src/Lib/Weil/Fock/WeightedNorms.lean` | 608 | A | — | — | Moments on Fock space, approximation by polynomial vectors, bounds for functionals (New.Fock.exists_enorm_le_mul_fockMoment_of_norm_sub_le). |
| `grh/src/Lib/Weil/Lift.lean` | 977 | A | — | — | Theta lifts of forms: products of minors, edges, arrows between spaces of forms (inner_formLift_adjoint). |
| `grh/src/Lib/Weil/MixedModel/AdaptedSplitting.lean` | 337 | A | — | — | Adapted splittings: hyperbolic polarisation, Hom spaces, composition and stages (exists_isBaseAdapted_comp_removePlanes). |
| `grh/src/Lib/Weil/MixedModel/FockSections.lean` | 412 | A | — | — | Mixed Schrödinger–Fock models and rapid sections with prescribed values (MixedModel.exists_isSchwartzVector_slice_eq). |
| `grh/src/Lib/Weil/MixedModel/IsotropicSplitting.lean` | 1193 | A | — | — | Hyperbolic space and splittings of a hermitian space along isotropic subspaces (siegelParabolic_sup_symm_eq_top). |
| `grh/src/Lib/Weil/MixedModel/NamedData.lean` | 608 | A | — | — | Data named by Schwartz–Bruhat functions: Heisenberg laws, transport, Weil action (omega_schrodingerOp_of_mem_supportedOn). |
| `grh/src/Lib/Weil/MixedModel/RealTheta.lean` | 551 | A | — | — | Real data, the entire theta function, and the real vacuum in the mixed model (IsAdapted.exists_map_vacVector_apply_zero_omega_eq). |
| `grh/src/Lib/Weil/MixedModel/SchwartzBruhat.lean` | 621 | A | — | — | Schwartz–Bruhat functions on a set of places and the Schrödinger model there (_root_.New.Space.mem_range_schrodingerCombination). |
| `grh/src/Lib/Weil/MixedModel/Slices.lean` | 645 | A | — | — | Real, named and finite slices of data in the mixed model of an adapted splitting (ReadsAt.homSlice_localDatum). |
| `grh/src/Lib/Weil/MixedModel/TargetZeroTerm.lean` | 357 | A | — | — | Zero terms of the mixed models of the Weil representation at the real places (exists_realTargetZeroTerm_realPairWeil). |
| `grh/src/Lib/Weil/MixedModel/ThetaInvariance.lean` | 642 | A | — | — | Mixed model of the Weil representation: Levi intertwining and invariance of θ (omega_ratEmbed_apply). |
| `grh/src/Lib/Weil/MixedModel/ZeroTerm.lean` | 817 | A | — | — | Zero term and mixed model of the Weil representation: slices and θ as a sum of slices (IsAdapted.slice_omega_eq_integral). |
| `grh/src/Lib/Weil/Periods/BesselIntegral.lean` | 825 | A | — | — | Integrals over the Bessel subgroup and the orbits surviving unipotent twists (exists_agreesWithStringMap). |
| `grh/src/Lib/Weil/Periods/ConstantTerm.lean` | 913 | A | — | — | Constant terms of Weil functions along maps of positive degree (isEquivariant_unfoldStep). |
| `grh/src/Lib/Weil/Periods/DescentVanishing.lean` | 979 | A | — | — | Vanishing theta descents for unitary groups: Fourier coefficients and periods (integral_blockEmb_eq_zero_of_descentsVanish). |
| `grh/src/Lib/Weil/Periods/Equivariant.lean` | 421 | A | — | — | The character ψ_U and the function 𝒲_φ (besselReal). |
| `grh/src/Lib/Weil/Periods/GradedLattice.lean` | 331 | A | — | — | Iwasawa decomposition for the flag of the grades (exists_isGraded). |
| `grh/src/Lib/Weil/Periods/Grading.lean` | 940 | A | — | — | Graded hermitian spaces X ⊕ J_s, Bessel subgroups, the map T, and c_λ in a frame (formAdjoint_stringMap_mul_stringMap). |
| `grh/src/Lib/Weil/Periods/LatticeBounds.lean` | 225 | A | — | — | Finitely many orbits of lattices satisfy the bounds (exists_finite_representatives). |
| `grh/src/Lib/Weil/Periods/PointLattice.lean` | 467 | A | — | — | The lattice of a finite point of a graded space (exists_lattice_inclXFin_mul_eq). |
| `grh/src/Lib/Weil/Periods/RealAndFinitePoints.lean` | 177 | A | — | — | Real and finite points of the Bessel group (exists_integral_eq_mul_integral_besselReal). |
| `grh/src/Lib/Weil/Periods/StringPowers.lean` | 304 | A | — | — | The string of a graded space as the powers 𝔢 ^ i (stringMapFin_stringSum). |
| `grh/src/Lib/Weil/Periods/Unfolding.lean` | 582 | A | — | — | One step of the seesaw unfolding of the theta integral over the Bessel group (integral_besselGroup_unfold). |
| `grh/src/Lib/Weil/Seesaw.lean` | 741 | A | — | — | Theta lifts for families of characters over a real edge and the seesaw of periods (Exchange.seesaw_periods). |
| `grh/src/Lib/Weil/TameGaussSum.lean` | 304 | A | — | — | Tame local characters, integral frames and the local Gauss sum (New.invOnUnits_mul). |
| `grh/src/Lib/Weil/Unramified/HeckeGL.lean` | 662 | A | — | — | Hecke operators of GL_n at a finite place and local criteria for principal level (block_embFin). |
| `grh/src/Lib/Weil/Unramified/HeckeTransfer.lean` | 729 | A | — | — | Hecke polynomials pass through a theta lift (SiegelWeil.maximum_principle). |
| `grh/src/Lib/Weil/Unramified/SplitHecke.lean` | 527 | A | — | — | Hecke operators and Hecke polynomials at split places. spherical eigenvectors (exists_heckeSplit_eq_smul). |

### grh-compact/src/Lib/Adelic

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/Lib/Adelic/Adeles/AdditiveCharBasic.lean` | 81 | A | — | — | Standard additive character: conductor is the different, non-degeneracy, field is own annihilator (eq_zero_of_forall_stdAddChar_eq_one). |
| `grh-compact/src/Lib/Adelic/Adeles/AdditiveCharDefs.lean` | 74 | A | — | — | Standard additive character of the adeles. normalised Haar measures. topological instances (ψf_of_mem). |
| `grh-compact/src/Lib/Adelic/Adeles/AdeleIdempotent.lean` | 77 | A | — | — | Idempotents of sets of places, reduction maps, conjugation on integral finite adeles (star_singleAdele). |
| `grh-compact/src/Lib/Adelic/Adeles/AdeleSelfDual.lean` | 40 | A | — | — | Rational scalars and matrices are their own annihilators in the adeles (stdAddChar_half). |
| `grh-compact/src/Lib/Adelic/Adeles/AdeleTopology.lean` | 161 | A | — | — | Topology of completions and finite adeles: local compactness, density of field, conjugation (star_mem_Ô). |
| `grh-compact/src/Lib/Adelic/Adeles/AdelicAbs.lean` | 43 | A | — | — | Modulus of an idele: multiplicativity, continuity, product formula, invariance under conjugation (ideleAbs_eq_one_of_mem_unitary). |
| `grh-compact/src/Lib/Adelic/Adeles/AdelicModulus.lean` | 94 | A | — | — | Haar modulus of ideles and adelic matrices is the adelic absolute value (volume_map_mul_mul_adele). |
| `grh-compact/src/Lib/Adelic/Adeles/CoprimeValuation.lean` | 262 | A | — | — | Places, completions, adeles, integral adeles, maps under field embeddings, CM conjugation (Nat.Coprime.valuation_eq_one). |
| `grh-compact/src/Lib/Adelic/Adeles/ExtensionByZero.lean` | 36 | A | — | — | Projection of finite adeles to finitely many places has a continuous additive section (adeleOfLocal_evalPlaces). |
| `grh-compact/src/Lib/Adelic/Adeles/FinitePlaceDensity.lean` | 365 | A | — | — | Product of completions at finite set S: projection, section, measure, modulus, product formula (IntegralPlace.mass_near_quadric_off_places_le). |
| `grh-compact/src/Lib/Adelic/Adeles/IdeleHilbert90.lean` | 178 | A | — | — | A minor of a generic matrix is a non-zero polynomial (hilbert90_finite_idele). |
| `grh-compact/src/Lib/Adelic/Adeles/LocalComponents.lean` | 155 | A | — | — | Principal congruence subgroups form a neighbourhood basis of 1 in finite adelic GL_n (atSplits_mem_Kf). |
| `grh-compact/src/Lib/Adelic/Adeles/MatrixApprox.lean` | 45 | A | — | — | Additive strong approximation omitting finite places. density at infinite places (denseRange_rat_matrix_add). |
| `grh-compact/src/Lib/Adelic/Adeles/NormAbsValue.lean` | 28 | A | — | — | The adelic norm preserves the modulus. valuation of the local norm (v_localNorm). |
| `grh-compact/src/Lib/Adelic/Adeles/OneSidedPoisson.lean` | 47 | A | — | — | Self-duality of a number field in its adeles, strong approximation, and the Poisson inequality (IsDualFamily.sum_le_of_fourier). |
| `grh-compact/src/Lib/Adelic/Adeles/RationalPoints.lean` | 208 | A | — | — | Number field is a discrete cocompact lattice of covolume one in its adeles (ratEmbed_injective). |
| `grh-compact/src/Lib/Adelic/Cartan/ProjectiveModules.lean` | 167 | A | — | — | Multiplicative function trivial on projective modules is trivial. Higman criterion, dévissage (IsMultiplicative.eq_one_of_isHigmanProjective). |
| `grh-compact/src/Lib/Adelic/CuspForms/AlgebraicForms.lean` | 108 | A | — | — | Forms on a definite unitary group are algebraic modular forms. integrals become class sums (_root_.isSphericalWith_toAlgForm_iff). |
| `grh-compact/src/Lib/Adelic/CuspForms/BaseLevel.lean` | 195 | B-trans | — | — | Mixed file. Its isotypic attached representation comes from sphericalCompat_std and the quadratic-step construction. |
| `grh-compact/src/Lib/Adelic/CuspForms/ClassReps.lean` | 126 | A | — | — | P-adic gauge on algebraic forms: invariance, ultrametric, integral module, weak approximation (weylNormSq_deltaForm_le). |
| `grh-compact/src/Lib/Adelic/CuspForms/CuspStep.lean` | 149 | A | — | — | Parametrisation and product rule of the unipotent radical. norm bounds for integral matrices (_root_.Space.IsForm.norm_le_of_firstMinimum_lt). |
| `grh-compact/src/Lib/Adelic/CuspForms/Definite.lean` | 76 | A | — | — | Cusp forms: rapid decay, finite dimension, Poincaré series. algebraic modular forms (Space.IsAutomorphic.mem_rapidFunctions). |
| `grh-compact/src/Lib/Adelic/CuspForms/DeltaForms.lean` | 136 | A | — | — | Smooth vector-valued forms for a group pair and their right translation (finrank_levelSpace_smoothFormRep). |
| `grh-compact/src/Lib/Adelic/CuspForms/FormRepresentation.lean` | 32 | A | — | — | Algebraic modular forms: invariant inner product, finite dimension per level (finite_formTranslation_levelSpace). |
| `grh-compact/src/Lib/Adelic/CuspForms/HeckePolyEval.lean` | 10 | A | — | — | Two normalisations of the Hecke polynomial are reciprocal to each other (eval_heckePoly). |
| `grh-compact/src/Lib/Adelic/CuspForms/LevelForms.lean` | 239 | A | — | — | Algebraic modular forms on definite unitary groups: inner product, conjugate norms, integral lattice (covolumeSq_elim_le). |
| `grh-compact/src/Lib/Adelic/CuspForms/Petersson.lean` | 191 | A | — | — | Every conjugate of a small ball in U(J) contains a dilation along an isotropic subspace (IsForm.petersson_realConv_realConv). |
| `grh-compact/src/Lib/Adelic/CuspForms/RealConvolution.lean` | 151 | A | — | — | Adelic unitary groups unimodular. quotient integral on definite groups equals weighted class sum (Space.exists_form_eq_realConv). |
| `grh-compact/src/Lib/Adelic/CuspForms/ReproducingKernel.lean` | 114 | A | — | — | Forms reproduced by a cusp kernel decay rapidly. finite dimension at fixed level (Space.exists_kernel_form). |
| `grh-compact/src/Lib/Adelic/CuspForms/SmoothFormPairing.lean` | 59 | A | — | — | Integral elements supported off a modulus are congruent to one. block embedding (smoothPairing_formTranslation). |
| `grh-compact/src/Lib/Adelic/CuspForms/WeightParameter.lean` | 75 | A | — | — | Harish-Chandra parameter versus highest weight. highest coefficient, degree and dimension on compact unitary groups (IsHCParam.prod_formalDegree). |
| `grh-compact/src/Lib/Adelic/Hecke/ClassMean.lean` | 191 | A | — | — | Integral over double cosets as automorphism-weighted class sum. level change. smooth vectors (smoothFunctions). |
| `grh-compact/src/Lib/Adelic/Hecke/ClassSumBounds.lean` | 29 | A | — | — | Class sums stay integral after clearing automorphism orders. triangle inequality for their norms (sqrt_weylNormSq_classSum_le). |
| `grh-compact/src/Lib/Adelic/Hecke/HeckeBasic.lean` | 101 | A | — | — | Abstract Hecke operators of (G,K): coset sums, functoriality, composition as convolution (IsBiInvariant.heckeFun_mem). |
| `grh-compact/src/Lib/Adelic/Landherr/Landherr.lean` | 95 | A | — | — | Landherr's Hasse principle for hermitian forms, and weak approximation for unitary groups (Space.exists_eq_move). |
| `grh-compact/src/Lib/Adelic/Landherr/SumOfTwoSquares.lean` | 41 | A | — | — | A totally positive element is a sum of two squares in a quadratic algebra, via Hasse's norm theorem (exists_sq_add_sq_quadraticAlgebra). |
| `grh-compact/src/Lib/Adelic/Landherr/WeakApprox.lean` | 59 | A | — | — | Weak approximation for unitary groups over CM fields by a Cayley-type transform (weak_approximation). |
| `grh-compact/src/Lib/Adelic/Poincare/BesselSubgroup.lean` | 73 | A | — | — | Bessel subgroup S=UH of a unitary group: normality, factorisation, additive simple-root character (mem_unitaryLevel_of_besselU_mul). |
| `grh-compact/src/Lib/Adelic/Poincare/MiddleGroupEmbedding.lean` | 34 | A | — | — | Block embedding of U(k) onto the reductive part H of the Bessel subgroup (exists_besselU_mul_toBesselH). |
| `grh-compact/src/Lib/Adelic/QuotientMeasure/CocompactIntegrable.lean` | 187 | A | — | — | Unfolding quotient integrals in stages. pushing quotient measures along surjections (cocompact_prod). |
| `grh-compact/src/Lib/Adelic/QuotientMeasure/IwasawaIntegration.lean` | 82 | A | — | — | Iwasawa integration formula. quotient integral of N-invariant functions in coordinates n m k (integral_orbitMeasure_iwasawa). |
| `grh-compact/src/Lib/Adelic/QuotientMeasure/Packing.lean` | 146 | A | — | — | Quotient integral via weights: independence of the weight and Weil's unfolding formula (tsum_inv_pow_le_of_separated). |
| `grh-compact/src/Lib/Adelic/QuotientMeasure/PeriodicMean.lean` | 72 | A | — | — | Haar mean of periodic functions on a compact quotient. invariance, iteration, change of group (quotMean_comp). |
| `grh-compact/src/Lib/Adelic/QuotientMeasure/Unimodular.lean` | 208 | A | — | — | Proper actions have cutoff weights. discrete subgroups. unfolding a sum over a lattice (exists_eq_smul_haar). |
| `grh-compact/src/Lib/Adelic/Reduction/Defs.lean` | 233 | A | — | — | Haar measure on the adelic unitary group and on its automorphic quotient (formRep). |
| `grh-compact/src/Lib/Adelic/Reduction/FirstMinimum.lean` | 90 | A | — | — | First minimum of hermitian lattices: positivity, comparison, short vectors are orthogonal (firstMinimum_pos). |
| `grh-compact/src/Lib/Adelic/Reduction/MahlerForms.lean` | 83 | A | — | — | Field elements with bounded denominators and very small conjugates vanish (exists_finite_gram). |
| `grh-compact/src/Lib/Adelic/Reduction/MinkowskiSecond.lean` | 213 | A | — | — | A nonzero algebraic integer has a conjugate of modulus at least one (encard_le_of_dyadic_box). |
| `grh-compact/src/Lib/Adelic/Transference/MassBasic.lean` | 213 | A | — | — | Trace dual of a unimodular hermitian lattice. short bases by transference (classSum_card_norm_one_eq_mass). |
| `grh-compact/src/Lib/Adelic/Unitary/CongruenceLevel.lean` | 402 | A | — | — | Reduction maps, principal levels, levels cut out by reductions at split places. index (relIndex_principalLevel_le). |
| `grh-compact/src/Lib/Adelic/Unitary/SpaceBasic.lean` | 81 | A | — | — | Basic API for rational points, block embeddings and vectors of framed hermitian spaces (mem_move_Γ). |
| `grh-compact/src/Lib/Adelic/Unitary/SpaceDefs.lean` | 324 | A | — | — | Adelic unitary groups, split places, compact levels, framed hermitian spaces, lattices, masses (stdRatPoints). |
| `grh-compact/src/Lib/Adelic/Unitary/SpaceGram.lean` | 49 | A | — | — | Gram matrix of an adelically framed hermitian space is invertible and hermitian (Space.conjTranspose_J). |
| `grh-compact/src/Lib/Adelic/Witt/FrameAction.lean` | 190 | A | — | — | Left invertible and primitive matrices, hermitian symmetry, quasi-reflections (frameGram_inv_mul_mul). |
| `grh-compact/src/Lib/Adelic/Witt/MaximalCompact.lean` | 26 | A | — | — | Block embedding of U(Y) into U(Y ⊕ Y'). Maximal compact subgroup of the adelic unitary group and its compactness (isCompact_maxCompact). |
| `grh-compact/src/Lib/Adelic/Witt/SpaceOperations.lean` | 227 | A | — | — | Witt's extension theorem for primitive frames over integral finite adeles, unramified CM case (move). |

### grh-compact/src/Lib/Analytic

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/Lib/Analytic/DirichletTheta/MellinTheta.lean` | 178 | B-direct | — | — | The theta Mellin identity is for a character on the integers modulo a conductor, with one parity and its Gaussian factor. |
| `grh-compact/src/Lib/Analytic/Landau/PolarLandau.lean` | 136 | B-direct | — | — | Mixed module. IsPolar.landau applies to abstract transforms, but the same file supplies the Dirichlet quadTwist and logarithmic derivative identification used by the criterion. |
| `grh-compact/src/Lib/Analytic/PolyaVinogradov/PolyaVinogradov.lean` | 63 | B-direct | — | — | Pólya–Vinogradov here bounds a rational Dirichlet character summed over an integer interval. |
| `grh-compact/src/Lib/Analytic/Primes/AuxiliaryPrimes.lean` | 119 | B-direct | — | — | Proves a rational progression prime-window theorem with Dirichlet L-functions. It supplies no specified S₃ Frobenius class or Hecke prime-ideal window. |
| `grh-compact/src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean` | 206 | B-direct | — | — | The zero-density estimate and surviving twist run over rational Dirichlet characters times Legendre symbols. |

### grh-compact/src/Lib/CM

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/Lib/CM/FormalGroup/FormalHeight.lean` | 204 | B-direct | — | — | The Chowla–Selberg area of an elliptic CM lattice is expressed through the quadratic Dirichlet logarithmic derivative. The target Hecke period identity is missing. |
| `grh-compact/src/Lib/CM/Genus/QuadraticZeta.lean` | 76 | B-direct | — | — | Factors the zeta function of Q(√−d) into zeta times the Legendre L-function, using the prime-discriminant class group and quadratic splitting law. |
| `grh-compact/src/Lib/CM/KroneckerLimit/LogTheta.lean` | 178 | B-direct | — | — | Mixed file. The Kronecker limit for general period pairs survives, but normPairClosure and the logarithm of C.θ use quadInt d for d ≡ 7 mod 8. |
| `grh-compact/src/Lib/CM/LocalHeight/EulerAdditionFormula.lean` | 50 | B-direct | — | — | The integral addition law is for the translated ℘ derivative of CMLattice d for d ≡ 7 mod 8. |
| `grh-compact/src/Lib/CM/LocalHeight/IntegralParameter.lean` | 306 | B-direct | — | — | Uses the elliptic CM model, its ideal-scaling and p-adic parameter, alongside general power-series estimates. |
| `grh-compact/src/Lib/CM/LocalHeight/IsogenyIntegrality.lean` | 165 | B-direct | — | — | The bounds and transport of theta sections use isogenies of the elliptic CMLattice d model. |
| `grh-compact/src/Lib/CM/MainTheorem/ConjugateCurve.lean` | 109 | B-direct | — | — | Constructs the conjugate of a lattice and its theta translates under automorphisms fixing the imaginary-quadratic field. |
| `grh-compact/src/Lib/CM/Reciprocity/SemilinearWeilLaw.lean` | 79 | A | — | — | Semilinear map intertwining Heisenberg translations intertwines the finite Weil representation (Space.semilinear_intertwines_weil). |
| `grh-compact/src/Lib/CM/Sigma/CurveTheta.lean` | 390 | B-direct | — | — | Mixed elliptic sigma identities and the construction of CMLattice d, its quadratic ideal lattice and quadGen action. |
| `grh-compact/src/Lib/CM/Sigma/PadicSeriesDefs.lean` | 128 | B-direct | — | — | The spanning sections, translates and their power series use CMLattice d and its prime-discriminant model. |
| `grh-compact/src/Lib/CM/Sigma/SigmaFunction.lean` | 183 | A | — | — | From degree two on, theta functions have no common zero. Sigma function as odd canonical theta function. zeros, dimension, addition formula (sigma_add_mul_sigma_sub). |

### grh-compact/src/Lib/ClassField

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/Lib/ClassField/Chebotarev/FrobeniusFilter.lean` | 83 | A | — | — | Chebotarev, existence form: Frobenius elements at degree-one primes are dense. Filter of most degree-one Frobenius elements. density and properness from Chebotarev (dense_of_mostFrobenii). |
| `grh-compact/src/Lib/ClassField/GaloisCohomology/ContinuousCocycles.lean` | 63 | A | — | — | Continuous cocycles, coboundaries, H² and functoriality for discrete modules (charRep). |
| `grh-compact/src/Lib/ClassField/GaloisCohomology/CupProduct.lean` | 89 | A | — | — | Cup product on cocycles, Cartier dual module, annihilators and their orders (DiscreteModule.Hom.cartierDualMap). |
| `grh-compact/src/Lib/ClassField/GaloisCohomology/CyclicClass.lean` | 49 | A | — | — | Discrete Q/Z, continuous characters and the cyclic symbol δχ ∪ w (cyclicClass). |
| `grh-compact/src/Lib/ClassField/GaloisCohomology/CyclicNorm.lean` | 167 | A | — | — | Index of n-th powers in the multiplicative group of a local field (cyclicClass_eq_zero_iff_norm). |
| `grh-compact/src/Lib/ClassField/GaloisCohomology/DiscreteUnits.lean` | 239 | A | — | — | Module over Z/l^r with small l-torsion admits primitive relation with prescribed zeros (_root_.DiscreteUnits.exists_nsmul). |
| `grh-compact/src/Lib/ClassField/GaloisCohomology/SylowReduction.lean` | 175 | A | — | — | Shapiro's lemma in degrees 0–2, corestriction, cor∘res = index, projection formula for symbols (mem_of_prime_step). |
| `grh-compact/src/Lib/ClassField/GaloisCohomology/TameCocycles.lean` | 84 | A | — | — | Tame cocycles are determined by a tame generator and Frobenius. local length bound (exists_conj_side_detects). |
| `grh-compact/src/Lib/ClassField/Global/AlbertBrauerHasseNoether.lean` | 294 | A | — | — | Global class field theory, covering Albert–Brauer–Hasse–Noether, reciprocity, existence and norms (albert_brauer_hasse_noether). |
| `grh-compact/src/Lib/ClassField/Global/ArtinReciprocity.lean` | 141 | A | — | — | Artin reciprocity law on principal finite ideles, via cyclotomic characters. sign law (char_artinMap_principalIdele_eq_one_iff). |
| `grh-compact/src/Lib/ClassField/Global/Avatars.lean` | 267 | A | — | — | Existence theorem of class field theory for totally complex fields, by Kummer counting (AlgHeckeChar.avatar_localArtin). |
| `grh-compact/src/Lib/ClassField/Global/CMNorms.lean` | 78 | A | — | — | Class field theory of a CM extension: real ideles modulo norms, signs, splitting character (exists_eq_principalIdele_mul_norm). |
| `grh-compact/src/Lib/ClassField/Global/NormTheorems.lean` | 73 | A | — | — | Surjectivity of Artin map, cyclic norm group, Hasse norm theorem for totally positive elements (char_artinMap_eq_one_iff). |
| `grh-compact/src/Lib/ClassField/GreenbergWiles/EquivariantUnits.lean` | 81 | A | — | — | Herbrand's equivariant S-unit theorem: units plus Z span permutation module of places (dirichlet_fixedSUnits). |
| `grh-compact/src/Lib/ClassField/GreenbergWiles/ExtendCharacter.lean` | 131 | A | — | — | Herbrand-type index. counting equivariant maps from a lattice to a projective module. Tate's index formula for the Herbrand quotient of a prime-order action (exists_monoidHom_extend). |
| `grh-compact/src/Lib/ClassField/GreenbergWiles/GreenbergWilesBound.lean` | 71 | A | — | — | Bound on trivialised cocycles when a central element acts without fixed vectors (SplitPlaces.hasFewCocycles_of_central). |
| `grh-compact/src/Lib/ClassField/GreenbergWiles/ProjectiveCount.lean` | 81 | A | — | — | Count of trivialised cocycles for a projective module (Euler characteristic type formula) (SplitPlaces.card_trivialised_of_isHigmanProjective). |
| `grh-compact/src/Lib/ClassField/GreenbergWiles/SelmerBasic.lean` | 157 | A | — | — | Selmer cocycle groups, their finiteness, S-units, split primes, tame generators, places (SplitPlaces.mem_and_conj_mem). |
| `grh-compact/src/Lib/ClassField/GreenbergWiles/SelmerMembership.lean` | 25 | A | — | — | Membership in Selmer groups of cocycles. dropping conditions and places where unramified (selmerModule_mono). |
| `grh-compact/src/Lib/ClassField/GreenbergWiles/SelmerRelations.lean` | 141 | A | — | — | Selmer conditions against trivialisations. many relations at split primes: Greenberg–Wiles lower bound (exists_split_primes_relations). |
| `grh-compact/src/Lib/ClassField/GreenbergWiles/SplitPrimeReciprocity.lean` | 124 | A | — | — | Power residue symbols of S-units give exactly the relations on tame ramification of cocycles (SplitPlaces.power_residue_reciprocity). |
| `grh-compact/src/Lib/ClassField/Grunwald/Grunwald.lean` | 64 | A | — | — | Grunwald's theorem in prime exponent over a totally complex field. symmetrised characters (QZChar.abelianLift_symmetrise). |
| `grh-compact/src/Lib/ClassField/HeckeCharacter/CharOfDet.lean` | 25 | A | — | — | Tame Hecke character on determinants of integral adelic points is product of residue characters (apply_det_eq_one). |
| `grh-compact/src/Lib/ClassField/HeckeCharacter/CharacterConjugates.lean` | 154 | A | — | — | Existence, finiteness and algebraicity of tame algebraic characters of the norm-one torus (AutChar.HasWeight.exists_conj). |
| `grh-compact/src/Lib/ClassField/HeckeCharacter/CharacterDefs.lean` | 59 | A | — | — | Unitary Hecke characters, characters of U(1), base change, weight and tame part (AutChar.HasWeight). |
| `grh-compact/src/Lib/ClassField/HeckeCharacter/CharacterLevels.lean` | 59 | A | — | — | Rational and tame-level points of U(1). finiteness of its ray class group (reduceU1). |
| `grh-compact/src/Lib/ClassField/HeckeCharacter/LevelModulus.lean` | 160 | A | — | — | Surjective reduction of the level group. tame characters modulo a modulus (Modulus.matrix_ext_modulusResidue). |
| `grh-compact/src/Lib/ClassField/HeckeCharacter/LineParabolic.lean` | 185 | A | — | — | Tamely ramified characters, local components and residues. data and theta integrals named (lineLevi). |
| `grh-compact/src/Lib/ClassField/HeckeCharacter/LocalCharacters.lean` | 38 | A | — | — | Global characters of the determinant read through local components at chosen places (SplitTameChar.nu_det_of_mem_Kf). |
| `grh-compact/src/Lib/ClassField/HeckeCharacter/SplittingCharExists.lean` | 43 | A | — | — | Existence of an unramified splitting Hecke character of a CM field (nonempty_splittingChar). |
| `grh-compact/src/Lib/ClassField/HeckeCharacter/SplittingCharOnU1.lean` | 82 | A | — | — | Local values of base change. weight, powers and algebraicity of the splitting character (norm_map_chiFin). |
| `grh-compact/src/Lib/ClassField/HeckeL/AutCharLFunction.lean` | 94 | A | — | — | L-function of a base-changed U(1) character: type, symmetry, non-vanishing for s ≥ 1 (charUnramifiedAt_toAlgebraic). |
| `grh-compact/src/Lib/ClassField/HeckeL/EulerProduct.lean` | 286 | A | — | — | Permits a number field K, prime ideals v and general coefficients or Hecke characters. Euler products in the right half-plane are reusable. |
| `grh-compact/src/Lib/ClassField/HeckeL/HeckeContinuation.lean` | 190 | A | — | — | Hecke's theorem: L-function of a nontrivial Hecke character is analytic at 1 (eulerProd_ne_zero). |
| `grh-compact/src/Lib/ClassField/HeckeL/IdelicThetaSum.lean` | 103 | A | — | — | Adelic theta sum of a tent. Riemann-sum estimate replacing Poisson summation (exists_abs_sub_thetaSum_le). |
| `grh-compact/src/Lib/ClassField/Local/ArtinMapAtPlace.lean` | 276 | A | — | — | Local Artin map: norm functoriality, density, units to inertia, tame symbol, tame generator (exists_localArtin_eq_tameGenerator). |
| `grh-compact/src/Lib/ClassField/LocalDuality/CrystallineDuality.lean` | 132 | A | — | — | Dual crystalline lattices have complementary cocycle counts. index form of the local duality inequality (IsPotCrys.relIndex_dvd_of_orthogonal). |
| `grh-compact/src/Lib/ClassField/LocalDuality/RealPlaceSymbols.lean` | 297 | A | — | — | Invariant map Br(k) ≅ Q/Z of a henselian local field and its functoriality (IsComplexConj.cycChar_eq_neg_one). |
| `grh-compact/src/Lib/ClassField/Places/AdeleNorm.lean` | 167 | A | — | — | Ideles to ideals and class group. large S. open subgroups that contain the principal ideles of totally positive elements have finite index (units_map_adeleNorm_star). |
| `grh-compact/src/Lib/ClassField/Places/Conjugation.lean` | 95 | A | — | — | Complex conjugation on Galois group, places, Frobenius, inertia. anticyclotomic characters locally (IsFromU1.eq_one_of_mem_inertiaAbove). |
| `grh-compact/src/Lib/ClassField/Places/CyclotomicCharacter.lean` | 159 | B-direct | — | — | Defines the cyclotomic kernel, Q(μ_N) and surjectivity onto (Z/N)×. The Tate-character and inertia lemmas still apply independently. |
| `grh-compact/src/Lib/ClassField/Places/CyclotomicRamification.lean` | 30 | A | — | — | Cyclotomic p-power tower of Q_p is totally ramified. inertia hits each cyclotomic value (exists_inertia_cyclotomicGp_eq). |
| `grh-compact/src/Lib/ClassField/Places/DecompositionLocal.lean` | 196 | A | — | — | Places from p-adic embeddings. decomposition group is Galois group of the completion. Decomposition field is local. normalised valuation. index equals e·f in towers (decompGroup_le). |
| `grh-compact/src/Lib/ClassField/Places/FrobeniusOnRoots.lean` | 23 | A | — | — | Frobenius of Q_ℓ raises prime-to-ℓ roots of unity to powers of ℓ (exists_apply_eq_pow). |
| `grh-compact/src/Lib/ClassField/Places/GaloisDefs.lean` | 137 | A | — | — | Profinite Galois groups, local fields, places, decomposition, inertia, Frobenius, cyclotomic character (cycCharIn). |
| `grh-compact/src/Lib/ClassField/Places/LocalBasics.lean` | 29 | B-direct | — | — | The splitting lemma decompGroup_le_cycloGalGroup sends rational primes congruent to 1 mod m into the cyclotomic kernel. |
| `grh-compact/src/Lib/ClassField/Places/LocalDefs.lean` | 96 | A | — | — | Definitions: uniformiser, order, cyclotomic character, local invariant, local Artin map, chosen place (placeOver). |
| `grh-compact/src/Lib/ClassField/Places/LocalExtension.lean` | 56 | A | — | — | Finite extension of a local field is local, with ef equal to the degree (IsLocalGalois.exists_ordRat_eq_intCast). |
| `grh-compact/src/Lib/ClassField/Places/LocalFrobenius.lean` | 105 | A | — | — | Uniformisers and the normalised rational valuation on the algebraic closure of a local field (frobenius_spec). |
| `grh-compact/src/Lib/ClassField/Places/PadicDecomposition.lean` | 141 | A | — | — | Ax-Sen-Tate: fixed points in C_p are limits of fixed algebraic numbers. Decomposition group identified with Galois group of the p-adic completion (Krasner) (exists_inducesPlace). |
| `grh-compact/src/Lib/ClassField/Places/Places.lean` | 150 | A | — | — | Places as valuation rings over primes: existence, conjugacy, finitely many ramified (IsPlaceOver.exists_smul). |
| `grh-compact/src/Lib/ClassField/Places/ProfiniteGalois.lean` | 130 | A | — | — | Infinite Galois theory for an abstract profinite group: fixed fields, restriction, continuity (finrank_fixedFieldOf). |
| `grh-compact/src/Lib/ClassField/Places/SelmerDefs.lean` | 97 | A | — | — | Defines Selmer cocycles, the Tate twist and shaOdd for CM fields. The cyclotomic embedding hypothesis first restricts the later bound. |
| `grh-compact/src/Lib/ClassField/Places/TameInertia.lean` | 106 | A | — | — | Structure of tame inertia: acts through roots of uniformiser, Frobenius acts by q (IsLocalGalois.tame_inertia). |
| `grh-compact/src/Lib/ClassField/Places/UnramifiedCharacters.lean` | 136 | A | — | — | Prime induced by a p-adic embedding. extension to the completion and finite adeles (existsUnique_unramified_char). |

### grh-compact/src/Lib/Cohomology

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/Lib/Cohomology/Duality/Contraction.lean` | 527 | A | — | — | A degree-two Ext class between flat functors tensors naturally with every functor (contraction_mul). |
| `grh-compact/src/Lib/Cohomology/Etale/AcyclicTests.lean` | 124 | A | — | — | Relatively representable (affine) maps of functors on rings: pullbacks, closed and open loci (continuousUpTo_locConstCoeff). |
| `grh-compact/src/Lib/Cohomology/Etale/BijectiveComparisons.lean` | 216 | A | — | — | Covers by sums of representables. Ext commutes with products of coefficient functors (isBijective_congr). |
| `grh-compact/src/Lib/Cohomology/Etale/ClosedClasses.lean` | 31 | A | — | — | Closed classes of functors: stable under bijections, finite unions and exact functors (IsClosedClass.comap). |
| `grh-compact/src/Lib/Cohomology/Etale/ConnectedComponents.lean` | 195 | A | — | — | Locally constant functions on tests are additive for idempotent partitions (Components.isCohomEquiv_of_connected). |
| `grh-compact/src/Lib/Cohomology/Etale/ContinuityAtlas.lean` | 120 | A | — | — | Cohomology turns filtered limits of relatively affine functors into colimits. base change functors (IsCohomContinuous.of_atlas). |
| `grh-compact/src/Lib/Cohomology/Etale/Defs.lean` | 209 | A | — | — | Cohomology as Ext of presheaves: equivalences, dense subfunctors, comparisons, fibre powers, additivity (isoOfAppBijective). |
| `grh-compact/src/Lib/Cohomology/Etale/EllAdicCohomology.lean` | 94 | A | — | — | Geometric l-adic cohomology with Galois action. reduction from Z_l to F_l coefficients (IsCohomEquiv.bijective_ellAdicPull). |
| `grh-compact/src/Lib/Cohomology/Etale/FilteredColimits.lean` | 68 | A | — | — | Commutation of cohomology with filtered limits descends along Čech covers (ContinuousUpTo.of_cech). |
| `grh-compact/src/Lib/Cohomology/Etale/Functoriality.lean` | 105 | A | — | — | Functoriality of Ext of abelian presheaves in both variables and along exact functors (pull_trans). |
| `grh-compact/src/Lib/Cohomology/Etale/GluingWithSupports.lean` | 54 | A | — | — | Compatible classes with supports glue when lower degrees vanish (relFreeAb.prod). |
| `grh-compact/src/Lib/Cohomology/Etale/Partitions.lean` | 153 | A | — | — | Dense subfunctors form a Grothendieck topology. Mayer–Vietoris short exact sequence (HasPartitions.hasZariskiDescent). |
| `grh-compact/src/Lib/Cohomology/Etale/ProperFunctors.lean` | 82 | A | — | — | Proper functors: fibre products, base change, dense images, cover by the space of places (isCohomContinuous). |
| `grh-compact/src/Lib/Cohomology/Etale/Relations.lean` | 24 | A | — | — | A relation among maps on a locus with the same cohomology gives a relation among pull-backs (H.sum_map_eq_zero_of_relationLocus). |
| `grh-compact/src/Lib/Cohomology/Etale/RelativeChains.lean` | 136 | A | — | — | Relative cohomology of pairs of functors. locally zero sections, excision, transfer (excision). |
| `grh-compact/src/Lib/Cohomology/Etale/TestCohomology.lean` | 84 | A | — | — | Test rings, functors of points, locally constant coefficients, cohomology as Ext (baseChangeOf). |
| `grh-compact/src/Lib/Cohomology/Etale/TestEnvelope.lean` | 62 | A | — | — | Functorial envelope: maps from given rings to tests factor through a test ring (exists_functorial_test). |
| `grh-compact/src/Lib/Cohomology/Etale/TestRings.lean` | 79 | A | — | — | Test rings: products, quotients, localisations. local rings are valuation rings of algebraically closed fields (IsTest.exists_valuationSubring_atPrime). |
| `grh-compact/src/Lib/Cohomology/Hodge/CupProduct.lean` | 253 | A | — | — | Tensor product of functors, total Ext with Yoneda composition, cup product and naturality (Comparison.pull_cup). |
| `grh-compact/src/Lib/Cohomology/Hodge/DepthVanishing.lean` | 104 | A | — | — | Local cohomology vanishes below the depth. Zariski descent for Hodge tests (hasZariskiDescent_hodgeCoeff). |
| `grh-compact/src/Lib/Cohomology/Hodge/DiagonalClass.lean` | 55 | A | — | — | Class of the diagonal in Hodge cohomology, glued from local Grothendieck symbols (exists_diagonal_class). |
| `grh-compact/src/Lib/Cohomology/Hodge/FixedPointFormula.lean` | 126 | A | — | — | Pull-back of the diagonal class is a weighted sum of point classes (pointClass_eq_of_functions_eq). |
| `grh-compact/src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean` | 177 | A | — | — | Grothendieck symbols [dT/T]: definition, transformation law, multiplicativity, degree-one form (symbolClass_succ). |
| `grh-compact/src/Lib/Cohomology/Hodge/HodgeSite.lean` | 240 | A | — | — | Ext classes of cocycles of functors. connecting classes commute up to sign. Hodge cohomology as Ext on pairs (algebra, free module). scaling, base change, charts (EtaleChart.exists_univPoint). |
| `grh-compact/src/Lib/Cohomology/Hodge/Kunneth.lean` | 81 | A | — | — | Künneth formula in Hodge cohomology, surjectivity of the cross product (kunneth). |
| `grh-compact/src/Lib/Cohomology/Hodge/PointClass.lean` | 121 | A | — | — | Class of a rational point in Hodge cohomology. independence of choices, excision, sums (IsPointSum.map_eq_sum_pointClass). |
| `grh-compact/src/Lib/Cohomology/Hodge/WitnessCocycles.lean` | 188 | A | — | — | Class of the diagonal and Künneth surjectivity in Hodge cohomology (Grothendieck symbols) (pull_cocycleClass). |
| `grh-compact/src/Lib/Cohomology/Kunneth/LerayHirschBasis.lean` | 94 | A | — | — | Künneth in Leray–Hirsch form over the special fibre, passed from geometric points to tests (isDetectedAtPoints_projLine). |
| `grh-compact/src/Lib/Cohomology/PointClass/GaloisRep.lean` | 285 | B-direct | — | — | Mixed file. The point-class machinery is general, but Model.exists_galois_rep assumes an imaginary-quadratic subfield. |
| `grh-compact/src/Lib/Cohomology/PointClass/HomogeneousCoords.lean` | 262 | A | — | — | Homogeneous Noether normalisation and Galois closure of the cone over a variety (IsUnimodCoords.exists_mem_open_of_isUnit). |
| `grh-compact/src/Lib/Cohomology/PointClass/LinePointClass.lean` | 147 | A | — | — | Hodge–Tate image of dX/X is the units extension class mod (ker θ)². Cup product with the Hodge–Tate image of a point class on P¹ is injective (projSpace.exists_hodgeTateMap_pointClass_line). |
| `grh-compact/src/Lib/Cohomology/PointClass/LocusEquations.lean` | 107 | A | — | — | Projective space as functor with standard atlas. a map P^d×P¹ to P^{d+1}. Functions cutting out the locus where two points agree. basic properties (CutsOutLocus.preimage_fieldLocus_not). |
| `grh-compact/src/Lib/Cohomology/PointClass/PointClassProduct.lean` | 43 | A | — | — | Hodge class of a point of a product is the product of point classes (IsPointSum.cup_pointClass). |
| `grh-compact/src/Lib/Cohomology/PointClass/ProjectivePointClass.lean` | 66 | A | — | — | Hodge–Tate map does not kill the class of a point of projective space (projSpace.hodgeTateMap_pointClass_ne_zero). |
| `grh-compact/src/Lib/Cohomology/ProjectiveLine/LineChernClass.lean` | 341 | A | — | — | Kummer sequence, trivialised Tate twist, and its cup action on torsion coefficient theories (TorsionCoeff.map_etaAt_onElements). |
| `grh-compact/src/Lib/Cohomology/ProjectiveLine/NormalizationPullback.lean` | 608 | A | — | — | Projective line formula for tilted O/p coefficients via a left inverse of cup with η (CutsOutLocus.IsNoetherNormalization.pullback_injective). |
| `grh-compact/src/Lib/Cohomology/ProjectiveLine/PerfectLine.lean` | 168 | A | — | — | Perfected projective line from two perfect discs: tilted cohomology relative to infinity vanishes (subsingleton_coker_gluing). |
| `grh-compact/src/Lib/Cohomology/ProperBaseChange/FieldExtension.lean` | 94 | A | — | — | Cohomology invariant under algebraically closed field extension. classes detected at points (IsProperOver.isOpen_zero_set_and_eq_zero). |
| `grh-compact/src/Lib/Cohomology/ProperBaseChange/KummerLine.lean` | 161 | A | — | — | Mayer-Vietoris for locally constant functions on two rings with a common localisation (line_mayer_vietoris). |
| `grh-compact/src/Lib/Cohomology/ProperBaseChange/PointwiseTests.lean` | 80 | A | — | — | Proper base change with supports: classes detected on geometric points, field-extension invariance (IdealFamily.isDetectedAtPoints_of_proper). |
| `grh-compact/src/Lib/Cohomology/ProperBaseChange/ProperBaseChange.lean` | 121 | A | — | — | Proper base change: closed fibre over an absolutely integrally closed valuation ring, F_l coefficients (IsProperOver.proper_base_change). |
| `grh-compact/src/Lib/Cohomology/ProperBaseChange/SubringSplitting.lean` | 97 | A | — | — | A non-valuation subring splits into two larger ones with exact Mayer-Vietoris sequence (aicSubrings.exists_split_mayer_vietoris). |
| `grh-compact/src/Lib/Cohomology/ProperBaseChange/ValuativeDensity.lean` | 558 | A | — | — | Proper functors and the Riemann-Zariski type space of places covering them (IsCohomDense.of_affine_cover). |
| `grh-compact/src/Lib/Cohomology/SmoothBaseChange/SmoothBaseChange.lean` | 99 | A | — | — | Duality comparison globalised. smooth schemes over valuation rings keep cohomology on the generic fibre (isCohomEquiv_generic_fibre). |
| `grh-compact/src/Lib/Cohomology/WoodsHole/IsolatedCoincidences.lean` | 85 | A | — | — | Reduced coincidences of two maps are finitely many. local Jacobian terms (IsTangentPoly.hasJacobianRatio). |

### grh-compact/src/Lib/Cyclotomic

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/Lib/Cyclotomic/Kolyvagin/ComponentBound.lean` | 452 | B-direct | — | — | Bounds rank-one cyclotomic–Dirichlet cocycle components by Kolyvagin derivatives and Stickelberger annihilators. |
| `grh-compact/src/Lib/Cyclotomic/Kolyvagin/Components.lean` | 34 | B-direct | — | — | Defines the component by cycPowDirichlet over Gal(Q̄/Q) and inertia of Q(μ_N). |
| `grh-compact/src/Lib/Cyclotomic/OddSha/OddShaBound.lean` | 134 | B-direct | — | — | The uniform odd-Sha length bound assumes E embeds in Q(μ_N). The S₃ splitting field violates this hypothesis. |
| `grh-compact/src/Lib/Cyclotomic/Stickelberger/GaussSums.lean` | 138 | B-direct | — | — | The Jacobi family uses prime-field Gauss sums and a prescribed cyclotomic Galois action for the Stickelberger system. |
| `grh-compact/src/Lib/Cyclotomic/Voronoi/StickelbergerInteger.lean` | 117 | B-direct | — | — | Constructs a common Stickelberger integer by twisted power sums for Dirichlet characters modulo N. |

### grh-compact/src/Lib/DiscreteSeries

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/Lib/DiscreteSeries/Bessel/BesselNormInvariance.lean` | 23 | A | — | — | Norms of a Bessel function and of its means are invariant under Bessel subgroup (enorm_besselS_mul). |
| `grh-compact/src/Lib/DiscreteSeries/Bessel/RealMeasures.lean` | 214 | A | — | — | Haar measure on unipotent subgroups is Lebesgue in free entries, bi-invariant, conjugation-invariant. Haar measures on the real unitary group are σ-finite (measurePreserving_freeEntries_besselHaar). |
| `grh-compact/src/Lib/DiscreteSeries/Bessel/UnipotentCoords.lean` | 244 | A | — | — | Names for the real unitary group, frames, coordinates and measures on unipotent subgroups (besselQuotMeasure). |
| `grh-compact/src/Lib/DiscreteSeries/Bruhat/BigCell.lean` | 554 | A | — | — | Product integrals, measurability, and L² bounds of integral operators multiply over products (big_cell_unique). |
| `grh-compact/src/Lib/DiscreteSeries/Bruhat/ComplexFloorMeasure.lean` | 62 | A | — | — | Product of Heisenberg floor measures equals coordinate Haar measure on the unipotent group (exists_chart_ascConv_cellLaw). |
| `grh-compact/src/Lib/DiscreteSeries/Bruhat/ComplexPlace.lean` | 158 | A | — | — | The place C, boosts, cell densities, top floor carries Leray measure on hyperboloid (map_orbitPoint_cellLaw_top). |
| `grh-compact/src/Lib/DiscreteSeries/Bruhat/EichlerMaps.lean` | 53 | A | — | — | Hermitian form, Eichler transformations are isometries. leading minors invariant under unitriangular groups (exists_mulVec_eq_single_det). |
| `grh-compact/src/Lib/DiscreteSeries/Bruhat/FloorGroups.lean` | 242 | A | — | — | Flag stabilisers, unipotent radicals, Levi factors and Weyl-torus elements of a unitary group (unitriGroup_mulVec_dual). |
| `grh-compact/src/Lib/DiscreteSeries/Character/FormalDegree.lean` | 342 | A | — | — | Orbital integral times denominators is an antisymmetric Laurent polynomial confined by K-types (Orbital.harish_chandra_degree_and_orbital). |
| `grh-compact/src/Lib/DiscreteSeries/Character/KTypeMultiplicity.lean` | 183 | A | — | — | Weyl character and denominator formulas for U(p)×U(q). conjugacy into the torus (Orbital.exists_kType_multiplicity). |
| `grh-compact/src/Lib/DiscreteSeries/Character/LaurentAlternants.lean` | 139 | A | — | — | Laurent polynomials on the torus, Weyl denominators, alternants, leading monomials, density (exists_sign_isKDominant). |
| `grh-compact/src/Lib/DiscreteSeries/Character/SectorBound.lean` | 170 | A | — | — | Haar measure of U(p,q) as the measure of its open orbit on flags (le_norm_weightMinors_twoPowDiagConj). |
| `grh-compact/src/Lib/DiscreteSeries/Character/WeylTrace.lean` | 30 | A | — | — | Weyl character formula at regular semisimple elements of products of GL_n (trace_weylRep). |
| `grh-compact/src/Lib/DiscreteSeries/CuspKernel/BesselSchurBound.lean` | 137 | A | — | — | Definitions: convolution, Bessel functions, unitary action of U(κ). Schur orthogonality: convolution with reproduced functions is an isometry up to the degree (lintegral_sq_convolve_convolve_le). |
| `grh-compact/src/Lib/DiscreteSeries/CuspKernel/BumpConvolution.lean` | 66 | A | — | — | Convolution with compactly supported smooth functions is smooth. derivatives fall on the bump (rightDeriv_smear). |
| `grh-compact/src/Lib/DiscreteSeries/CuspKernel/CircleMean.lean` | 171 | A | — | — | Cauchy-Schwarz, Fubini along measure-preserving maps, convolution. integrable minimal idempotent definition (le_of_halving). |
| `grh-compact/src/Lib/DiscreteSeries/CuspKernel/SchurOrthogonality.lean` | 170 | A | — | — | Module generated by the coefficient: decay, embedding in L², Schur orthogonality, unitarity (isUnitaryCasimirGe_dsAction). |
| `grh-compact/src/Lib/DiscreteSeries/FlenstedJensen/CasimirOnPsi.lean` | 47 | A | — | — | Flensted-Jensen's function is a Casimir eigenfunction with value ∣λ∣²−∣ρ∣² (casimir_dsCoeffSmooth). |
| `grh-compact/src/Lib/DiscreteSeries/FlenstedJensen/FlenstedJensenInvariance.lean` | 123 | A | — | — | Flensted-Jensen integral is analytic and independent of the accretive splitting (dsCoeff_eq_flenstedJensen). |
| `grh-compact/src/Lib/DiscreteSeries/FlenstedJensen/KTypeProjection.lean` | 69 | A | — | — | Lowest K-type occurs once. K-types outside the cone above it do not occur (integral_conj_weightMinors_mul_dsCoeff). |
| `grh-compact/src/Lib/DiscreteSeries/FlenstedJensen/PsiBasic.lean` | 57 | A | — | — | Basic properties of the coefficient: polar formula, inversion, conjugation, values on K (dsCoeff_of_mem_maxCompactU). |
| `grh-compact/src/Lib/DiscreteSeries/FlenstedJensen/PsiDecay.lean` | 54 | A | — | — | Decay of the coefficient like (2/‖g‖)^h, constant free of the parameter (norm_dsCoeff_le_pow). |
| `grh-compact/src/Lib/DiscreteSeries/FlenstedJensen/PsiSmooth.lean` | 24 | A | — | — | The coefficient as a smooth function on the group. continuity (continuous_dsCoeff). |
| `grh-compact/src/Lib/DiscreteSeries/FlenstedJensen/RepresentationDefs.lean` | 244 | A | — | — | Parameters, lowest K-type, Flensted-Jensen integral, coefficient, degree and kernel for U(p,q) (GlModule.casimirK). |
| `grh-compact/src/Lib/DiscreteSeries/FlenstedJensen/RightDerivatives.lean` | 111 | A | — | — | Smooth functions on U(p,q) as gl_n-module by right derivatives. chain rule (one_le_cast_card). |
| `grh-compact/src/Lib/DiscreteSeries/FlenstedJensen/TailBounds.lean` | 66 | A | — | — | Explicit Lipschitz bound for the coefficient. crude bound for degree times tail integrals (integral_tail_le). |
| `grh-compact/src/Lib/DiscreteSeries/Haar/CompactDualMeasure.lean` | 189 | A | — | — | Cayley chart density gives Haar measure on U(J). area inequality. invariance under isometries (measurePreserving_haarU). |
| `grh-compact/src/Lib/DiscreteSeries/Haar/HaarColumnChart.lean` | 55 | A | — | — | Splitting a skew matrix into one column and block. Jacobian of column chart (abs_det_logDerivU_col_eq_cayleyDensity). |
| `grh-compact/src/Lib/DiscreteSeries/Haar/HaarMass.lean` | 30 | A | — | — | U(n) has total mass one. the measure on U(J) is right invariant. |
| `grh-compact/src/Lib/DiscreteSeries/Haar/LogDerivative.lean` | 93 | A | — | — | Logarithmic derivative on U(J), determinant of congruence, measure-preserving isometries (HasGaussianIntegral.exists_measurePreserving_equiv). |
| `grh-compact/src/Lib/DiscreteSeries/Haar/RegularRepL2.lean` | 92 | A | — | — | Polynomial volume growth of norm balls in closed subgroups. integrability of norm powers. Right regular representation on L² of U(p,q) is continuous and unitary (isUnitaryRep_rightRegularL2). |
| `grh-compact/src/Lib/DiscreteSeries/Haar/SkewCoordinates.lean` | 41 | A | — | — | Real determinant of two-sided multiplication. basic API for U(J) and skew coordinates (skewOfReal_skewCoords). |
| `grh-compact/src/Lib/DiscreteSeries/Haar/SphereFibreIntegral.lean` | 35 | A | — | — | Integrating one row and column of the Cayley density gives sphere volume (lintegral_cayleyDensity_skewColumnEquiv). |
| `grh-compact/src/Lib/DiscreteSeries/Haar/UnitaryNorm.lean` | 51 | A | — | — | Hermitian involutions and real coordinates on skew-hermitian matrices. Operator norm and determinant of elements of U(p,q) (U.one_le_norm). |
| `grh-compact/src/Lib/DiscreteSeries/Holomorphic/HolomorphicChamber.lean` | 39 | A | — | — | Discrete series coefficient equals a product of minors in the holomorphic chamber (dsCoeff_eq_holMinors). |
| `grh-compact/src/Lib/DiscreteSeries/Holomorphic/HolomorphicExtension.lean` | 197 | A | — | — | Coefficients of highest vectors extend holomorphically to G·B. mean value over circle (IsHolOfWeight.integral_mul_conj_weightMinors). |
| `grh-compact/src/Lib/DiscreteSeries/Holomorphic/HolomorphicMinor.lean` | 70 | A | — | — | Highest coefficient is holomorphic. circle mean and reproducing property of holomorphic functions (IsHolOfWeight.eq_holMinorsPi_mul). |
| `grh-compact/src/Lib/DiscreteSeries/Holomorphic/MinorEquivariance.lean` | 37 | A | — | — | Sums and products of holomorphic functions. semi-invariance of products of minors (IsKDominant.weightMinors_oppBorel_mul). |
| `grh-compact/src/Lib/DiscreteSeries/Holomorphic/NearMaximum.lean` | 118 | A | — | — | Rapidly decreasing holomorphic forms are large only away from cusps, explicit depth (exists_near_max). |
| `grh-compact/src/Lib/DiscreteSeries/Rigidity/AnalyticVectors.lean` | 65 | A | — | — | Lowest K-type and Casimir value determine a discrete series coefficient. analytic vectors (IsDerivedAction.form_E_eq_sign_mul). |
| `grh-compact/src/Lib/DiscreteSeries/Rigidity/CasimirBound.lean` | 185 | A | — | — | Invariant forms, compact Casimir value, words and filtration of a (g,K)-module (HCParam.IsKHighest.casimir_bound). |
| `grh-compact/src/Lib/DiscreteSeries/Rigidity/CasimirGrowth.lean` | 143 | A | — | — | Casimir bounds and linear growth of the Lie algebra action along the filtration. Compact Casimir grows along the filtration, so the lowest K-type occurs once (mem_orthogonal_filtration_of_casimirK). |
| `grh-compact/src/Lib/DiscreteSeries/Rigidity/HighestVectors.lean` | 70 | A | — | — | Highest weight vectors exist. filtration steps are spanned by lowering words, finite-dimensional (HCParam.IsKHighest.finite_filtration). |
| `grh-compact/src/Lib/DiscreteSeries/Rigidity/KernelFixes.lean` | 198 | A | — | — | Discrete series projector on representations: idempotent, fixes highest vectors, positivity, kills other K-types (eq_casimirValue_of_ge). |
| `grh-compact/src/Lib/DiscreteSeries/Theta/FischerDecomposition.lean` | 104 | A | — | — | Swap symmetry, vacuum weight, Laplacians and Fischer inner product for Howe's argument (mapsTo_perpInDegree). |
| `grh-compact/src/Lib/DiscreteSeries/Theta/HoweArgument.lean` | 35 | A | — | — | Howe's argument: joint harmonic generates Fock space modulo other K-types (IsJointHarmonic.howe_argument). |
| `grh-compact/src/Lib/DiscreteSeries/Theta/JointHarmonicExists.lean` | 93 | A | — | — | Products of minors are joint harmonics. existence for matched parameters (IsMatch.exists_isJointHarmonic). |
| `grh-compact/src/Lib/DiscreteSeries/Theta/JointHarmonicUnique.lean` | 132 | A | — | — | Weights of matched parameters. uniqueness up to scalar of the joint harmonic (IsMatch.unique). |
| `grh-compact/src/Lib/DiscreteSeries/Theta/LocalThetaCorrespondence.lean` | 89 | A | — | — | Local theta correspondence: positivity, fixed by partner projector, generation by the joint harmonic (exists_bump_integratedRep_eq). |
| `grh-compact/src/Lib/DiscreteSeries/Theta/OscillatorDefs.lean` | 133 | A | — | — | Oscillator actions on Fock polynomials, matched parameters, joint harmonics (IsJointHarmonic). |

### grh-compact/src/Lib/GLn

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/Lib/GLn/Branching/Branching.lean` | 276 | A | — | — | Extremal vector is cyclic. Schur's lemma for U(n) on Weyl modules (exists_branching_matrix). |
| `grh-compact/src/Lib/GLn/Branching/BranchingVector.lean` | 201 | A | — | — | Norm on Weyl's lattice, Zariski density of U(n), hook number clears denominators (exists_smul_weylKernel_mul_eq_toPoly). |
| `grh-compact/src/Lib/GLn/Dual/ClassSum.lean` | 113 | A | — | — | Tensors on complementary blocks lie in the Cartan component. integral, isometric, equivariant product (classSum_le_card_mul_sq). |
| `grh-compact/src/Lib/GLn/Dual/DualWeights.lean` | 40 | A | — | — | Integral invariant pairing of opposite weights. it gives the values of ofAlgForm (exists_dual_pairing_of_isHCParam). |
| `grh-compact/src/Lib/GLn/Dual/MixedCartan.lean` | 47 | A | — | — | Integral isometric Cartan component of a Weyl module tensor a dual Weyl module (mixedCartan). |
| `grh-compact/src/Lib/GLn/SchurModule/Bordering.lean` | 118 | A | — | — | Leading terms in one row, bordering of minors, recursion for alternants (alternant_succ). |
| `grh-compact/src/Lib/GLn/SchurModule/Gram.lean` | 185 | A | — | — | Contravariant form on Weyl's lattice: symmetric, positive, invariant, inverse to the Fischer product up to the hook number (range_toPoly). |
| `grh-compact/src/Lib/GLn/SchurModule/Hook.lean` | 119 | A | — | — | Weights majorised by λ, extremal weights have multiplicity one, symmetric power case. Positivity and crude bound for Fischer norms of products of minors (hookNumber_le). |
| `grh-compact/src/Lib/GLn/SchurModule/Interlacing.lean` | 56 | A | — | — | Leading exponent in a row interlaces. leading coefficient is again semi-invariant (HasLeadingTerm.leadingCoeff_mem_nabla). |
| `grh-compact/src/Lib/GLn/SchurModule/MinorBasis.lean` | 58 | A | — | — | Products of minors form a basis over every ring, with character identity (PolyRep.exists_minorProduct_basis). |
| `grh-compact/src/Lib/GLn/SchurModule/Nabla.lean` | 89 | A | — | — | Basic API: Borel semi-invariant polynomials, substitution, Fischer product, base change (detPow_zero). |
| `grh-compact/src/Lib/GLn/SchurModule/RationalRep.lean` | 13 | A | — | — | Rational representation of a product of GL_n on Weyl's lattice, twisted by determinants (weylRep). |
| `grh-compact/src/Lib/GLn/SchurModule/SchurContinuous.lean` | 13 | A | — | — | Continuity of the Schur matrix in its argument (continuous_schur). |
| `grh-compact/src/Lib/GLn/SchurModule/SchurMatrix.lean` | 180 | A | — | — | Universal basis, Schur matrices with functoriality and base change, Weyl character formula (schur_smul). |
| `grh-compact/src/Lib/GLn/SchurModule/SchurOrthogonality.lean` | 108 | A | — | — | Maps between algebraic forms and scalar functions on the adelic group. Schur orthogonality on products of U(n). highest coefficient as product of principal minors (gramForm_highestVector_self). |
| `grh-compact/src/Lib/GLn/SchurModule/WeightRepBasic.lean` | 124 | A | — | — | Unitary groups acting on Weyl modules, invariant metric, extremal vector, Harish-Chandra parameter (gramForm_map_weightRep). |

### grh-compact/src/Lib/GaloisRep

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/Lib/GaloisRep/BaseChange/BaseChangeEigenchar.lean` | 325 | A | — | — | Twisted trace over E' is proportional to trace over E for matching functions (exists_baseChange_isIwahoriEigen). |
| `grh-compact/src/Lib/GaloisRep/BaseChange/BaseChangeLabel.lean` | 110 | A | — | — | Base change keeps a depth-zero label at an inert place via Shintani lift (exists_baseChange_hasLabel). |
| `grh-compact/src/Lib/GaloisRep/BaseChange/BaseChangeLevel.lean` | 113 | A | — | — | Tame levels. matching of unit functions at principal congruence level, keeping unramified places maximal (exists_baseChange_level). |
| `grh-compact/src/Lib/GaloisRep/BaseChange/BaseChangePlaces.lean` | 162 | A | — | — | A totally complex number field with a conjugation for all embeddings is CM (adeleMap_pow_finrank_eq_one). |
| `grh-compact/src/Lib/GaloisRep/BaseChange/BaseChangeWeight.lean` | 161 | A | — | — | Matching of spherical Hecke functions at places splitting completely in the extension. Twisted character of base-changed weight equals character at the norm (exists_twisted_weightRep_trace). |
| `grh-compact/src/Lib/GaloisRep/BaseChange/OrbitClassSum.lean` | 140 | A | — | — | Polynomial roots inverting the norm, matched pairs of test functions, splitting of cocycles (classSum_card_orbit). |
| `grh-compact/src/Lib/GaloisRep/BaseChange/ParahoricColumns.lean` | 158 | A | — | — | Local matching of pro-p Iwahori double cosets of t and its norm. Sums over columns of a parahoric, counting vectors by last non-zero coordinate (exists_line_orbit_sums). |
| `grh-compact/src/Lib/GaloisRep/BaseChange/TwistedTraceSum.lean` | 117 | A | — | — | Level decomposition and commuting families of local and spherical operators for the trace comparison (Space.isSampleTotal_twisted_trace). |
| `grh-compact/src/Lib/GaloisRep/BaseChange/UnitaryRoots.lean` | 162 | A | — | — | Hasse principle for norms in one CM field via reciprocity and Hasse's norm theorem (IsRootQuotient.twistedNorm_eq_mul). |
| `grh-compact/src/Lib/GaloisRep/BaseChange/WeilDataExtension.lean` | 135 | A | — | — | An adelic polynomial root of the norm can be corrected to a rational one. Splitting data for the Weil representation pass to suitably unramified CM extensions (nonempty_weilData_of_unramified). |
| `grh-compact/src/Lib/GaloisRep/Division/MultiplicityFreeSum.lean` | 218 | A | — | — | Degree-n killing polynomials and free cocharacter weights force rank n and characteristic polynomials (exists_rep_span_diagonal). |
| `grh-compact/src/Lib/GaloisRep/EvenRank/ThetaLift.lean` | 91 | A | — | — | Nonzero theta lift to larger rank. Hecke polynomials twisted and gaining a string (exists_theta_lift_heckePoly). |
| `grh-compact/src/Lib/GaloisRep/Hilbert90/TameDescent.lean` | 187 | A | — | — | Hilbert 90 for GL_n and norm surjectivity on units, for a cyclic action at congruence level (exists_norm). |
| `grh-compact/src/Lib/GaloisRep/Hilbert90/UnitaryHilbert90.lean` | 96 | A | — | — | Unitary Hilbert 90 at level m and orthonormal frames over profinite rings (unitary_hilbert90_at_level). |
| `grh-compact/src/Lib/GaloisRep/HodgeTateCocharacter/HodgeTateCocharacter.lean` | 30 | A | — | — | Hodge–Tate cocharacter lies in the Zariski closure of the image near the identity (aeval_cocharacter_eq_zero). |
| `grh-compact/src/Lib/GaloisRep/LocalGlobal/EigencharCompatibility.lean` | 112 | B-trans | — | — | The local comparison uses sphericalCompat_std to obtain the required attached representations. |
| `grh-compact/src/Lib/GaloisRep/LocalGlobal/LabelCompatibility.lean` | 84 | B-trans | — | — | Uses sphericalCompat_std in the construction of the local type attached to each label. |
| `grh-compact/src/Lib/GaloisRep/LocalGlobal/LocalTranslates.lean` | 110 | A | — | — | Forms spherical off S. simultaneous diagonalisation of Hecke operators. levels off finite sets (hasHeckePolyAt_iff_localFormRep). |
| `grh-compact/src/Lib/GaloisRep/LocalGlobal/ParahoricTypeLabel.lean` | 56 | A | — | — | Parahoric types and depth-zero labels. type implies label by Frobenius reciprocity (HasParahoricType.hasProductLabel). |
| `grh-compact/src/Lib/GaloisRep/LocalGlobal/TameExponent.lean` | 79 | A | — | — | Fundamental tame characters of inertia. existence of exponents. link with local reciprocity (exists_isTameExponent). |
| `grh-compact/src/Lib/GaloisRep/LocalGlobal/TypeFrobenius.lean` | 82 | B-trans | — | — | The local Frobenius result calls Isotypic.attached_galRep and its eigencharacter comparison, inheriting the quadratic-step input. |
| `grh-compact/src/Lib/GaloisRep/Main/AttachedDefs.lean` | 32 | A | — | — | Definition of attached representation and statement of the main theorem (isRoot_of_isRoot_charpoly). |
| `grh-compact/src/Lib/GaloisRep/Main/AttachedDeterminant.lean` | 276 | B-direct | — | — | Mixed file. Its quadratic-step existence theorem supplies HasQuadSubfield D E′ with split primes above n. The final determinant and descent statements have broader inputs. |
| `grh-compact/src/Lib/GaloisRep/Main/AvatarCompatibility.lean` | 211 | B-direct | — | — | Mixed file. The split compatibility clause assumes HasQuadSubfield D E and IsSplitPrimeToDisc. The odd-rank theorem then descends from this case. |
| `grh-compact/src/Lib/GaloisRep/Main/HeckeOperatorOfFunction.lean` | 50 | A | — | — | Hecke polynomial coefficients, monic of degree n. jumps are distinct. Left translation. operators attached to test functions and their products with Hecke operators (IsOperatorOf.heckeFun_mul). |
| `grh-compact/src/Lib/GaloisRep/Main/LocalEmbedding.lean` | 78 | A | — | — | Local conditions: unramified or crystalline, finite type, killing polynomials, jumps (PadicPlaceEmbedding.cyclotomicGp_eq_cycChar). |
| `grh-compact/src/Lib/GaloisRep/Main/SeedRepresentation.lean` | 164 | B-direct | — | — | The seed representation takes a chosen imaginary-quadratic subfield and a place split in that subfield. |
| `grh-compact/src/Lib/GaloisRep/Main/SphericalAllRanks.lean` | 88 | B-trans | — | — | The general all-ranks statement uses sphericalCompat_of_odd and avatarCompatAt_of_stablyUnram, which descend from the quadratic split case. |
| `grh-compact/src/Lib/GaloisRep/Main/SplitPlaceCount.lean` | 37 | B-direct | — | — | The split-place count is relative to u in Q(√−d) and presupposes HasQuadSubfield d E. |
| `grh-compact/src/Lib/GaloisRep/Pseudocharacter/FibreSum.lean` | 198 | A | — | — | Cancelling disjoint sets of characters from two semisimple representations with equal trace differences (finsum_image_eq_zero_of_fibers). |
| `grh-compact/src/Lib/GaloisRep/Pseudocharacter/SemisimpleReps.lean` | 165 | A | — | — | Wedderburn tools, Brauer-Nesbitt, Clifford, representation from a trace, continuity from the trace (IsTraceNondeg.continuous_of_trace). |
| `grh-compact/src/Lib/GaloisRep/WeightCongruence/WeightCongruence.lean` | 294 | A | — | — | Ultrametric Stone-Weierstrass for modules. density of matrix coefficients of lacunary weights (padicModel_mem_uniformClosure). |

### grh-compact/src/Lib/General

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/Lib/General/Algebra/AdicRingHomExt.lean` | 144 | A | — | — | Absolutely integrally closed rings: definition and permanence. Frobenius ring map (ringHom_ext_of_approx). |
| `grh-compact/src/Lib/General/Algebra/BlockFittingBound.lean` | 30 | A | — | — | Fitting ideal bounded by a length over a DVR, through a matrix algebra quotient (exists_rows_addVal_det_le). |
| `grh-compact/src/Lib/General/Algebra/CechDescent.lean` | 220 | A | — | — | Long exact sequences of abelian groups, their morphisms and the shift (IsPointwiseSurjective.isCover). |
| `grh-compact/src/Lib/General/Algebra/DepthBounds.lean` | 71 | A | — | — | Coefficients of substituted p-adic series. bounds by products over columns. lowest terms (rescale_subst_linearSeries). |
| `grh-compact/src/Lib/General/Algebra/DisjointUnions.lean` | 17 | A | — | — | General lemmas of commutative and general algebra (textbook or folklore) (H.sigma_bijective). |
| `grh-compact/src/Lib/General/Algebra/FaithfulChar.lean` | 19 | A | — | — | A faithful complex character of the units of the algebraic closure of F_q exists. |
| `grh-compact/src/Lib/General/Algebra/FittingDuality.lean` | 280 | A | — | — | Relative lengths, kernels and determinants over a DVR. functions cut by matrix relations (fittingIdeal.exists_cost_le_relLength). |
| `grh-compact/src/Lib/General/Algebra/GeneralisedIndex.lean` | 41 | A | — | — | Generalised index is invariant under the involution. lattice index is index of the determinant (submoduleIndex_colLattice_intVectors). |
| `grh-compact/src/Lib/General/Algebra/InertResidue.lean` | 32 | A | — | — | A general count of the fixed points of an involution on a finite field, applied to finite places of a stably unramified CM field: a place with w̄ = w has norm… (isSplit_of_q_prime). |
| `grh-compact/src/Lib/General/Algebra/JetChainRule.lean` | 43 | A | — | — | General lemmas of commutative and general algebra (textbook or folklore) (jet_subst_linearSeries). |
| `grh-compact/src/Lib/General/Algebra/JetRename.lean` | 12 | A | — | — | The Fischer pairing is preserved by an injective renaming of the variables (jet_rename). |
| `grh-compact/src/Lib/General/Algebra/LatticeComplement.lean` | 102 | A | — | — | Integral finite adeles of a CM field with 5040th roots of unity: adelic-ring axioms (Filling.jacobi_perp_discriminant). |
| `grh-compact/src/Lib/General/Algebra/MultivariateHensel.lean` | 24 | A | — | — | Multivariable Hensel lemma over an absolutely integrally closed local domain (IsAICLocal.multivariate_hensel). |
| `grh-compact/src/Lib/General/Algebra/RingActions.lean` | 83 | A | — | — | Functoriality of adic completion. extending monoid actions to completions, localisations, Witt vectors (isSMulRegular_completion). |
| `grh-compact/src/Lib/General/Algebra/SuccessiveApprox.lean` | 34 | A | — | — | Successive approximation in adically complete modules. extracting the largest power of an element (exists_eq_pow_mul_of_not_forall_dvd). |
| `grh-compact/src/Lib/General/Algebra/SumOverUnits.lean` | 9 | A | — | — | Sum over Z/N, N prime, splits as zero term plus sum over units (sum_eq_add_sum_units). |
| `grh-compact/src/Lib/General/Algebra/TangentNakayama.lean` | 25 | A | — | — | General lemmas of commutative and general algebra (textbook or folklore) (exists_mem_colon_of_tangent). |
| `grh-compact/src/Lib/General/Algebra/TensorCohomology.lean` | 72 | A | — | — | Flat change of coefficients in Ext cohomology is a map of delta-functors (Comparison.IsBijective.baseChangeMap_bijective_iff). |
| `grh-compact/src/Lib/General/Algebra/ZerosCostDegree.lean` | 313 | A | — | — | Schur modules, Weyl lattices, Fischer product, kernel, Gram form, symmetric powers: definitions (exists_le_cost_of_vanishing). |
| `grh-compact/src/Lib/General/Analysis/FundamentalDomain.lean` | 132 | A | — | — | Fourier inversion and uniqueness on a compact abelian quotient, via Stone-Weierstrass (exists_fundDomain_prod). |
| `grh-compact/src/Lib/General/Analysis/HolomorphicIntegral.lean` | 123 | A | — | — | Holomorphic implies analytic in several variables. analyticity of parameter integrals (mellin_analytic_on_strip). |
| `grh-compact/src/Lib/General/Analysis/OstrowskiTaussky.lean` | 106 | A | — | — | Elementary lower bound n ≤ φ(n)(2 log n + 1) for Euler's totient (ostrowski_taussky). |
| `grh-compact/src/Lib/General/Analysis/ZpowSum.lean` | 91 | A | — | — | General facts on differents, root discriminants. ramified ideals divide the different (zpow_sum_of_ne_zero). |
| `grh-compact/src/Lib/General/Combinatorics/Average.lean` | 120 | A | — | — | Localisation identity for Schur polynomials. extracting Schur weights by algebraic independence of embeddings (finMean_comp_surjective). |
| `grh-compact/src/Lib/General/Geometry/ChartedSchemes.lean` | 33 | A | — | — | Bijectivity of a comparison defines a closed class. charted schemes (IsCharted) (IsCharted). |
| `grh-compact/src/Lib/General/Geometry/ConstantFunctions.lean` | 69 | A | — | — | Locus where a point lies in a closed subscheme is an ideal (hasConstFunctions_of_isPullback). |
| `grh-compact/src/Lib/General/Geometry/EtaleCharts.lean` | 205 | A | — | — | Charts with étale coordinates on functors: lifting criterion, shrinking, products, intersections, atlases (HasAtlas.exists_isCharting). |
| `grh-compact/src/Lib/General/Geometry/Lefschetz.lean` | 274 | B-direct | — | — | Mixed trace geometry with a final null-Hecke theorem for the model with HasQuadSubfield d₀ E. |
| `grh-compact/src/Lib/General/Geometry/LocalTerms.lean` | 103 | A | — | — | Functor of points on k-algebras. module-valued coefficient functors with scalar action (IsGaloisCovering). |
| `grh-compact/src/Lib/General/Geometry/OpenSubfunctors.lean` | 161 | A | — | — | Functor-of-points basics: open and separated subfunctors, étale charts, atlases, complements of points (HasAtlas). |
| `grh-compact/src/Lib/General/Geometry/PointFunctions.lean` | 128 | A | — | — | Regular functions via functor of points: evaluation, gluing, fpqc descent of functions (ext_of_dominant). |
| `grh-compact/src/Lib/General/Geometry/ProjectiveSpace.lean` | 299 | A | — | — | Picard group of a scheme, pull-back, fpqc descent of sections and frames (HasProjEmbedding). |
| `grh-compact/src/Lib/General/Geometry/ProperAtlas.lean` | 66 | A | — | — | Smooth proper schemes are separated functors with finite étale atlases and affine covers (isAffinelyCovered_algPoints). |
| `grh-compact/src/Lib/General/Geometry/ProperSchemes.lean` | 43 | A | — | — | A proper scheme has closed diagonal and valuative lifting from one affine atlas (isProperOver_pointsToBase). |
| `grh-compact/src/Lib/General/Geometry/ReducedClosure.lean` | 126 | A | — | — | Line bundles as cocycles of functions on ring-valued points. sections, frames. Dense complex points, reduced closure, lifting maps into closed subschemes (exists_reduced_closure). |
| `grh-compact/src/Lib/General/Geometry/SeparatingPoints.lean` | 87 | A | — | — | Very general point of a holomorphic family by Baire. countable residue fields (exists_map_of_coords). |
| `grh-compact/src/Lib/General/Geometry/SerreSaturation.lean` | 67 | A | — | — | Serre: sections of high powers of a very ample bundle are forms (eventually_span_coordSection). |
| `grh-compact/src/Lib/General/Geometry/SmoothnessCriterion.lean` | 89 | A | — | — | Smoothness from a tangent bound and an immersed generic holomorphic family (smooth_of_immersion). |
| `grh-compact/src/Lib/General/Geometry/TensorPowers.lean` | 102 | A | — | — | Projective embeddings by linear systems: properness, closed immersions, Segre, affine charts (LineBundle.IsProjEmbedding.pow). |
| `grh-compact/src/Lib/General/Groups/ArtinDefs.lean` | 108 | A | — | — | Pontryagin duality for the abelianisation of a profinite group. characters separate points. Definitions of algebraic Hecke characters and of the global Artin map (artinMap). |
| `grh-compact/src/Lib/General/Groups/CentralConvolution.lean` | 28 | A | — | — | Central projections of a group algebra act as orthogonal projections. convolution contracts (IsCentralProj.sum_norm_conv_le). |
| `grh-compact/src/Lib/General/Groups/CentralProjections.lean` | 51 | A | — | — | Central idempotents of group algebras and their tensor products over product groups (piTensorElem). |
| `grh-compact/src/Lib/General/Groups/CompactMean.lean` | 80 | A | — | — | Smooth and unitary representations. averaging projector over a compact subgroup (IsUnitary.compactMean_adjoint). |
| `grh-compact/src/Lib/General/Groups/CyclicSubrep.lean` | 30 | A | — | — | Cyclic subrepresentation of a vector. subrepresentation of smooth vectors (smoothVectorRep). |
| `grh-compact/src/Lib/General/Groups/IndexOfProduct.lean` | 11 | A | — | — | Index of a finite product of subgroups is the product of indices (index_pi_univ). |
| `grh-compact/src/Lib/General/Groups/IrreducibleCharacters.lean` | 65 | A | — | — | Recognising irreducible and virtual characters by pairings. when a character's projector vanishes (IsChar.groupAlgElem_eq_zero_iff). |
| `grh-compact/src/Lib/General/Groups/RatModInt.lean` | 65 | A | — | — | Basic facts on Q/Z. character group of a finite abelian group (card_hom_QZ). |
| `grh-compact/src/Lib/General/Groups/ResidualIrreducibility.lean` | 41 | A | — | — | Tame pair with residually distinct conjugate eigenvalues spans all matrices of a lattice (IsLatticeIn.span_eq_top_of_tame_pair). |
| `grh-compact/src/Lib/General/Groups/ValuationPair.lean` | 398 | A | — | — | Unitary group of a form over a star ring. integral, congruence subgroups. topology instances (U.cutAt). |
| `grh-compact/src/Lib/General/Groups/VirtualCharacters.lean` | 78 | A | — | — | Basic properties of characters and virtual characters of finite groups (isClassFunction_of_mem_virtualChars). |
| `grh-compact/src/Lib/General/LinearAlgebra/AdelicRingDefs.lean` | 112 | A | — | — | Generalised inverses, factorisation through a column space, ye + bx = 1 over a field (IsHermUnit). |
| `grh-compact/src/Lib/General/LinearAlgebra/Base.lean` | 155 | A | — | — | Instance priorities, shortcut instances, simp set-up. Mathlib matrix lemmas restated with classical decidability (det_vandermonde_ne_zero_iff'). |
| `grh-compact/src/Lib/General/LinearAlgebra/BlockDiagonalDet.lean` | 31 | A | — | — | ∣det∣ of the block diagonal part of g in U(p,q) is at least (‖g‖/2)² (sq_le_norm_det_blockDiagPart). |
| `grh-compact/src/Lib/General/LinearAlgebra/BlockMatrices.lean` | 68 | A | — | — | Two-block matrices: inclusion matrices, block embedding of GL_r, block-triangular criteria (index_rangeParabolic). |
| `grh-compact/src/Lib/General/LinearAlgebra/ColumnLattices.lean` | 188 | A | — | — | Smith normal form over rings that are valuation rings up to idempotents (col_mem_colLattice). |
| `grh-compact/src/Lib/General/LinearAlgebra/CommonEigenvectors.lean` | 133 | A | — | — | Auerbach's lemma: basis dual to chosen forms with all forms bounded by one (exists_eigencharacter). |
| `grh-compact/src/Lib/General/LinearAlgebra/ElementOfMatrix.lean` | 17 | A | — | — | The element of an adelic unitary group with a given isometric matrix (G.mat_ofMat). |
| `grh-compact/src/Lib/General/LinearAlgebra/ExpSurjective.lean` | 240 | A | — | — | Products of principal minors of weight w: transpose, inverse, triangular laws, analyticity (exists_eq_expU_mul_expU). |
| `grh-compact/src/Lib/General/LinearAlgebra/ExtendColumns.lean` | 192 | A | — | — | Kronecker products, parabolic, unitriangular, Levi, parahoric subgroups. Bessel subgroups and frame of the space (exists_GL_mul_inclMatrix). |
| `grh-compact/src/Lib/General/LinearAlgebra/FramedCoefficient.lean` | 147 | A | — | — | Hilbert-Schmidt estimates, matrix logarithm and integrated Jacobi formula near the identity (isIdempotentKernel_psiInFrame). |
| `grh-compact/src/Lib/General/LinearAlgebra/HaarUnique.lean` | 116 | A | — | — | Complex Gaussian integral for matrices of positive real part. linear change of variables (addHaar_eq_of_integral_eq_one). |
| `grh-compact/src/Lib/General/LinearAlgebra/HuaIntegral.lean` | 209 | A | — | — | Real Heisenberg bicharacter, Gaussian vacuum, creation and annihilation operators, Lie algebra action (hua_integral_le). |
| `grh-compact/src/Lib/General/LinearAlgebra/PartialDerivComm.lean` | 181 | A | — | — | Characteristic polynomials over a subring pass from spanning elements to the whole algebra (pderiv_comm). |
| `grh-compact/src/Lib/General/LinearAlgebra/PartnerAlgebra.lean` | 123 | A | — | — | The law of partner functions uses complementary columns and rows of an invertible matrix and a determinant character. |
| `grh-compact/src/Lib/General/LinearAlgebra/SmoothMatrices.lean` | 147 | A | — | — | A twisted trace identity between commuting families transfers eigensystems (contDiff_matrix_exp). |
| `grh-compact/src/Lib/General/LinearAlgebra/SubmersionZero.lean` | 34 | A | — | — | Separating forms separate U ⊗ V. ultrametric bound on Mx. vanishing via submersion (eq_zero_of_submersion). |
| `grh-compact/src/Lib/General/LinearAlgebra/ValuedMatrix.lean` | 86 | A | — | — | Polynomials in matrices: adjoints, base change, invertibility, characteristic polynomial divisibility (mem_intGL_iff_det). |
| `grh-compact/src/Lib/General/Measure/HaarModulus.lean` | 111 | A | — | — | Haar measure push-forwards, modulus versus index, modulus of GL_n equals modulus of determinant (distribHaarChar_GL_eq_det). |
| `grh-compact/src/Lib/General/Measure/Place.lean` | 242 | A | — | — | Leray measures on hermitian quadrics disintegrate volume, uniquely, over an axiomatised place (Place) (isDisintegration_quadricMeasure). |
| `grh-compact/src/Lib/General/Measure/SubgroupIntegral.lean` | 75 | A | — | — | Quotient measure defined by a cutoff weight of mass one on each orbit (setIntegral_eq_finsum). |
| `grh-compact/src/Lib/General/NumberTheory/ClassNumberBound.lean` | 24 | A | — | — | Crude bound for the class number by degree and discriminant (classNumber_le). |
| `grh-compact/src/Lib/General/NumberTheory/Embeddings.lean` | 20 | A | — | — | Complex embeddings of a totally complex field come in conjugate pairs (roots_map_conjugate). |
| `grh-compact/src/Lib/General/NumberTheory/FundamentalDomains.lean` | 74 | A | — | — | Fundamental domains and covolumes of adelic lattices. box domain for filtered discrete subgroups (Filling.exists_fundamental_domain_im_skew). |
| `grh-compact/src/Lib/General/NumberTheory/LocalProduct.lean` | 25 | A | — | — | A finite product of completions is an instance of SemilocalField (mem_O_locProd). |
| `grh-compact/src/Lib/General/NumberTheory/ProcyclicImage.lean` | 29 | A | — | — | Compact subgroups of l-adic units (1 mod 4) are procyclic (exists_procyclic_generator). |
| `grh-compact/src/Lib/General/NumberTheory/QuadField.lean` | 139 | B-direct | — | — | Defines quadTwist and entireL for rational Dirichlet characters and the quadratic Chowla–Selberg constant, alongside reusable imaginary-quadratic arithmetic. |
| `grh-compact/src/Lib/General/NumberTheory/QuadFieldSplitting.lean` | 114 | B-direct | — | — | Mixed file. The Legendre splitting and two-factor prime decomposition specialize to ideals of Q(√−d). Its general residue-degree lemmas remain reusable. |
| `grh-compact/src/Lib/General/NumberTheory/StableLattice.lean` | 110 | A | — | — | Integer rings of finite Galois extensions of Q_ℓ: DVR, compact, directed. length versus cardinality (eventually_exists_isLatticeIn). |
| `grh-compact/src/Lib/General/NumberTheory/UpsilonValues.lean` | 103 | A | — | — | Splitting character and Weil data: imaginary element, self-dual idele, inert sign (_root_.upsilon_atUnif_mul_star). |
| `grh-compact/src/Lib/General/NumberTheory/Valuation.lean` | 72 | A | — | — | Inertia at p fixes roots of unity of order prime to p. l-adic valuation on the algebraic closure. normalised lengths over integer rings (eventually_primitiveRoot). |
| `grh-compact/src/Lib/General/NumberTheory/ZeroSymmetry.lean` | 33 | B-direct | — | — | Reflects zeros of a Dirichlet L-function using the primitive Dirichlet character and its gamma factor. |
| `grh-compact/src/Lib/General/Topology/LocalDefs.lean` | 82 | A | — | — | Schwartz-Bruhat functions, products of local fields, tame and additive characters (HasIntegralConductor). |

### grh-compact/src/Lib/LocalGL

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/Lib/LocalGL/Green/CuspidalAtScalars.lean` | 63 | A | — | — | Values of Steinberg and cuspidal class functions at field elements, by generating series (mulMu_greenCuspidal_lsmul). |
| `grh-compact/src/Lib/LocalGL/Green/CuspidalFunction.lean` | 109 | A | — | — | Adjoint of multiplication. it is a derivation for cuspidal functions (Zelevinsky) (isCuspidal_greenCuspidal). |
| `grh-compact/src/Lib/LocalGL/Green/CuspidalInnerProduct.lean` | 116 | A | — | — | Naming characters of F_Q^× by field elements. multiplicativity and norm compatibility. Cuspidal character times Steinberg is induced from the Coxeter torus (rankInner_greenCuspidal_mulMu). |
| `grh-compact/src/Lib/LocalGL/Green/CuspidalSupport.lean` | 54 | A | — | — | Cuspidal class functions vanish unless the characteristic polynomial is a prime power (greenCuspidal_congr). |
| `grh-compact/src/Lib/LocalGL/Green/FrobeniusOrbits.lean` | 96 | A | — | — | Definitions: labels, cuspidal Green characters, their products, determinant characters, idempotents (exists_pow_card_pow_eq_of_root). |
| `grh-compact/src/Lib/LocalGL/Green/GreenTau.lean` | 100 | A | — | — | Cuspidality, independence of choices and orthogonality of the characters of irreducible polynomials (rankInner_greenTau). |
| `grh-compact/src/Lib/LocalGL/Green/InductionMean.lean` | 58 | A | — | — | Frobenius reciprocity between parabolic induction and block means on GL_n(F_q) (Hall.rankInner_mul_eq_sum_skew). |
| `grh-compact/src/Lib/LocalGL/Green/LabelDegree.lean` | 57 | A | — | — | Induction on squarefree labels. lower bound from the degree of Green's characters (labelChar_degree_bounds). |
| `grh-compact/src/Lib/LocalGL/Green/LabelIdempotents.lean` | 125 | A | — | — | Twisting a Green character by a determinant character scales the label's roots (isCentralProj_sum_tupleIdem). |
| `grh-compact/src/Lib/LocalGL/Green/MackeyFormula.lean` | 305 | A | — | — | Similarity classes of matrices, class functions, parabolic induction product, rank parts, means (Hall.charpoly_endOnSub_mul_endOnQuot). |
| `grh-compact/src/Lib/LocalGL/Iwahori/ExponentOfLabel.lean` | 56 | A | — | — | Depth-zero type induced from determinant characters yields a sorted tame Iwahori eigenvector (exists_sorted_of_detChar). |
| `grh-compact/src/Lib/LocalGL/Iwahori/HeckeCounts.lean` | 179 | A | — | — | Degree of I t I. spherical T_j acts on exponents by elementary symmetric functions (partialHecke_dual). |
| `grh-compact/src/Lib/LocalGL/Iwahori/HeckeOnLineStabiliser.lean` | 51 | A | — | — | U operator preserves character eigenspaces of the parahoric stabilising a line (heckeCoset_mem_parahoricEigenspace). |
| `grh-compact/src/Lib/LocalGL/Iwahori/IwahoriConjugation.lean` | 70 | A | — | — | Elements of I t I, t strictly dominant, are twisted-conjugate into the torus (exists_twisted_conj_diag). |
| `grh-compact/src/Lib/LocalGL/Iwahori/IwahoriInjective.lean` | 129 | A | — | — | Conjugation of parahorics by monomial matrices. quadratic relation of the Iwahori Hecke algebra (IsExponent.apply_monomial_translate). |
| `grh-compact/src/Lib/LocalGL/Iwahori/SortedExponents.lean` | 144 | A | — | — | Exchanging and sorting the θ_i(ϖ) of exponents (torusChar θ, l). eigenvectors give exponents in unitary representations (exists_sorted_of_type). |
| `grh-compact/src/Lib/LocalGL/Shintani/LabelCharacters.lean` | 484 | A | — | — | Shintani norm via IsRootChoice: descent keeps inner products, commutes with induction. extension (skew_detChar_labelChar_eq_zero). |
| `grh-compact/src/Lib/LocalGL/Shintani/ShintaniLifting.lean` | 197 | A | — | — | Occurrence of a parabolically induced character detected on the parabolic (Frobenius reciprocity) (shintani_lift_labelChar). |
| `grh-compact/src/Lib/LocalGL/Tadic/ChainLemma.lean` | 182 | A | — | — | An unramified exponent with sorted roots is non-zero on spherical vectors. Chain lemma: spherical vector orthogonal to a polynomial in U. strings of Satake roots (isRoot_string_of_norm). |
| `grh-compact/src/Lib/LocalGL/TaylorWiles/AuxPlaceOperators.lean` | 134 | A | — | — | Finite groups at auxiliary places act on forms. Higman operator up to stabiliser orders (exists_higman_operator). |
| `grh-compact/src/Lib/LocalGL/TaylorWiles/HeckeAlgebra.lean` | 83 | A | — | — | Algebra of scalar systems preserving integral forms, its action and closedness (isClosed_heckeAlgebra). |
| `grh-compact/src/Lib/LocalGL/TraceFormula/ChangingSigns.lean` | 145 | A | — | — | Finitely many double cosets of frames of given signature (finite class number). Changing real signs of elliptic classes by a global element locally a norm (exists_hasSignType_mul_iff). |
| `grh-compact/src/Lib/LocalGL/TraceFormula/TraceComparison.lean` | 283 | A | — | — | Equal Hecke traces on unitary groups differing at real places. Selberg principle (exists_trace_eq). |

### grh-compact/src/Lib/PadicComparison

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/Lib/PadicComparison/Completion/RootSystems.lean` | 300 | A | — | — | Derived completeness: Nakayama, retracts, cohomology, comparison mod a, completed base change (RootSystemsAreLines). |
| `grh-compact/src/Lib/PadicComparison/Crystalline/CrystallineClasses.lean` | 170 | A | — | — | Crystalline comparison on charts étale over tori, by adjoining roots of coordinates (span_range_crysComparison_pull_eq_top). |
| `grh-compact/src/Lib/PadicComparison/Crystalline/CrystallineEtale.lean` | 199 | A | — | — | A_max as Frobenius-twisted A_inf-algebra. map from O_C to A_max modulo divided powers (hasCrysComparison_of_etale). |
| `grh-compact/src/Lib/PadicComparison/Crystalline/CrystallineTests.lean` | 54 | A | — | — | Divided power ideal, p-complete torsion-free algebras, reduction modulo divided powers (isCompleteTorsionFree_completion). |
| `grh-compact/src/Lib/PadicComparison/Crystalline/PeriodLifting.lean` | 145 | A | — | — | Basis of the envelope. gamma-1 is onto with constant invariants (crystalline Poincare lemma) (CoeffCompBij.periodAlg_of_almostCoeff). |
| `grh-compact/src/Lib/PadicComparison/Crystalline/TestGenericFibre.lean` | 125 | A | — | — | Completed divided power envelope, its universal property, lifts from perfect rings and Witt vectors (PadicTest.eq_zero_of_algebraMap_genericRing). |
| `grh-compact/src/Lib/PadicComparison/CrystallineFrobenius/CrystallineCohomology.lean` | 325 | A | — | — | P-adic etale cohomology of smooth proper varieties is finite with continuous Galois action (ellAdicCohom.isCrystalline_and_linearFrob_rel). |
| `grh-compact/src/Lib/PadicComparison/CrystallineFrobenius/DenseRelation.lean` | 81 | A | — | — | Transfer: rational cohomology of the base is the invariants of a Galois cover. Relation among field points of special fibre holds locally modulo z on tests (exists_cancels_frobPow_locally). |
| `grh-compact/src/Lib/PadicComparison/Descent/AlmostAcyclic.lean` | 64 | A | — | — | Almost acyclicity of the tilted structure sheaf for perfect algebras on p-adic tests (isAcyclicAt_almostCoeff). |
| `grh-compact/src/Lib/PadicComparison/Descent/ReductionModP.lean` | 263 | A | — | — | P-adic tests, their tilts, Witt and completion functors, base change of coefficients (isSMulRegular_tensor_of_flat_mod). |
| `grh-compact/src/Lib/PadicComparison/Descent/TestCover.lean` | 117 | A | — | — | One test covers all points. dévissage from representables to affinely covered functors (hasFlatBaseChange_of_iso_reprBy). |
| `grh-compact/src/Lib/PadicComparison/Descent/VDescent.lean` | 253 | A | — | — | V-covers of perfect rings descend: follow a class by Zorn to a valuation ring (isCover_of_points). |
| `grh-compact/src/Lib/PadicComparison/Duality/IntegrationOverLine.lean` | 220 | A | — | — | Integration along P¹, natural operations, retract argument with the diagonal kernel on (P¹)^d (isGood_topPoints_of_surjective). |
| `grh-compact/src/Lib/PadicComparison/Duality/MovingKernel.lean` | 80 | A | — | — | Moving a supported kernel class between points of (P^1)^d one coordinate at a time (exists_move_kernel). |
| `grh-compact/src/Lib/PadicComparison/HodgeTate/GaloisTwist.lean` | 116 | A | — | — | For smooth spaces, forgetting first-order lifts of points preserves cohomology (HodgeTatePair.contractionPow_galTwist). |
| `grh-compact/src/Lib/PadicComparison/HodgeTate/GaloisWeight.lean` | 47 | A | — | — | Galois acts on Hodge–Tate images of degree h through a cyclotomic power (hodgeTateMap_galois_twist). |
| `grh-compact/src/Lib/PadicComparison/HodgeTate/GenericFibreTests.lean` | 209 | A | — | — | Relative ring B_dR+/ξ² on p-adic tests as square-zero extension of the generic fibre (teichmullerLift). |
| `grh-compact/src/Lib/PadicComparison/HodgeTate/HodgeTateMap.lean` | 113 | A | — | — | Hodge–Tate map in weight h: definition, naturality, scaling, multiplicativity (hodgeTateMap_cup). |
| `grh-compact/src/Lib/PadicComparison/HodgeTate/HodgeTatePairs.lean` | 145 | A | — | — | Tests with affine spaces of lifts modulo ξ², contraction class and its powers (HodgeTatePair.scaleModule_comp_contractionPow). |
| `grh-compact/src/Lib/PadicComparison/HodgeTate/HodgeTateVectors.lean` | 53 | A | — | — | Hodge classes map naturally to vectors of Hodge–Tate weight h in étale cohomology (exists_hasHodgeTateWeight). |
| `grh-compact/src/Lib/PadicComparison/Primitive/PrimitiveComparison.lean` | 111 | A | — | — | Primitive comparison and finiteness of mod p cohomology for smooth proper varieties (finite_and_primitive_comparison). |
| `grh-compact/src/Lib/PadicComparison/Primitive/PrimitivePeriods.lean` | 67 | A | — | — | Primitive comparison modulo p lifts to period-ring coefficients (exists_primitive_period_comparison). |
| `grh-compact/src/Lib/PadicComparison/Primitive/TiltedTheory.lean` | 76 | A | — | — | Comparison map from F_p to the tilt. tilted coefficients form a theory with supports (tiltTheory). |
| `grh-compact/src/Lib/PadicComparison/ToricTower/CrystallineLines.lean` | 184 | A | — | — | Periodic functions represent root systems of a unit. Kummer tower has Wang sequence. Poincaré lemma: gamma minus one on divided power envelopes of root systems (rootSystemsAreLines_crysTest). |

### grh-compact/src/Lib/PadicHodge

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/Lib/PadicHodge/BlochKato/BlochKato.lean` | 136 | A | — | — | Bloch–Kato rank formula for crystalline cocycles. positive weights and cyclotomic twists as consequences (crysCocycles.apply_eq_zero_of_cyclotomicGp). |
| `grh-compact/src/Lib/PadicHodge/BlochKato/CocycleContinuity.lean` | 82 | A | — | — | Filtered de Rham frame. extensions by crystalline cocycles are admissible. such cocycles are continuous (crysCocycles.eventually_eq_pow_smul). |
| `grh-compact/src/Lib/PadicHodge/Characters/LocalCharacters.lean` | 80 | A | — | — | Local behaviour of l-adic avatars and of characters with finite inertia image (AvatarCompatAt.sphericalClause_of_unramified). |
| `grh-compact/src/Lib/PadicHodge/Characters/UnramifiedPeriods.lean` | 193 | A | — | — | Algebra lemma: killing polynomials in all positive degrees give one in degree zero (isPotCrys_of_unramified_char). |
| `grh-compact/src/Lib/PadicHodge/Comparison/CrystallineLimit.lean` | 336 | A | — | — | Dwork's trick: after Frobenius the frame is constant basis times unit over A_max (isCrystalline_of_trace_limit). |
| `grh-compact/src/Lib/PadicHodge/Crystalline/Defs.lean` | 117 | A | — | — | Definitions: (potentially) crystalline, Hodge–Tate jumps, Weil pairs, linear Frobenius, crystalline cocycles (matrixRep). |
| `grh-compact/src/Lib/PadicHodge/Crystalline/GoodCriterion.lean` | 57 | A | — | — | Potentially crystalline with inertia acting trivially on D_pcris implies crystalline (isGoodAt_iff). |
| `grh-compact/src/Lib/PadicHodge/Crystalline/HodgeTateFrame.lean` | 180 | A | — | — | Base change of a bilinear pairing and its naturality (IsPotCrys.exists_hasJumps). |
| `grh-compact/src/Lib/PadicHodge/Crystalline/Jumps.lean` | 234 | A | — | — | Diagonal Galois action on B tensor T written in matrix coordinates (IsPotCrys.sum_jump_eq_jump_overZp). |
| `grh-compact/src/Lib/PadicHodge/Crystalline/NonUnitalUnits.lean` | 45 | A | — | — | Sums over coset representatives are invariant under left translation (exists_GL_col_mem_of_span). |
| `grh-compact/src/Lib/PadicHodge/Crystalline/PairingDefs.lean` | 81 | A | — | — | Potentially crystalline representations, Hodge–Tate weights, Weil–Deligne Frobenius (exists_isKilledBy_tateDual_tensor). |
| `grh-compact/src/Lib/PadicHodge/Crystalline/RegularityFrobenius.lean` | 254 | A | — | — | Admissibility under subobjects, tensors, duals. the linear Weil–Deligne Frobenius and killing polynomials (IsAdmissible.of_pairing). |
| `grh-compact/src/Lib/PadicHodge/Herr/GaloisLattices.lean` | 97 | A | — | — | Artin–Schreier–Witt resolution over the tilt (Pairing.modPairing_rho). |
| `grh-compact/src/Lib/PadicHodge/Limit/HodgeTateProjectors.lean` | 153 | A | — | — | Crystalline cocycles modulo p^m: continuity, kernel of reduction, stability under corestriction (exists_uniform_trace_sum_eq_jump). |
| `grh-compact/src/Lib/PadicHodge/Limit/LimitDefs.lean` | 33 | A | — | — | A_max periods embed in B_max periods. crystalline with weights in [0,h]. bundled representations (applyVec). |
| `grh-compact/src/Lib/PadicHodge/Limit/LocalLimit.lean` | 117 | A | — | — | Uniform limits of traces keep crystallinity, Hodge-Tate weights and killing polynomials (local_clauses_of_trace_limit). |
| `grh-compact/src/Lib/PadicHodge/PeriodRings/Ainf.lean` | 190 | A | — | — | Tilt of O_C, A_inf, theta, epsilon, xi, mu, actions. tilt is algebraically closed (frobEnd_algebraMap). |
| `grh-compact/src/Lib/PadicHodge/PeriodRings/AmaxStructure.lean` | 323 | A | — | — | Adic extension of linear maps. existence of (p,z)-adic topological bases with coordinates (mem_span_pow_of_p_pow_dvd). |
| `grh-compact/src/Lib/PadicHodge/PeriodRings/BdR.lean` | 222 | A | — | — | The ideal W(m♭) and continuity of the Galois action on W(C♭) modulo p^m (Bcris.fundamental_sequence_surjective). |
| `grh-compact/src/Lib/PadicHodge/PeriodRings/BdRPlus.lean` | 156 | A | — | — | B_max^+ is a domain, kernel of theta. B_dR^+ is a discrete valuation ring (Amax.nonempty_adicBasis). |
| `grh-compact/src/Lib/PadicHodge/PeriodRings/CpIntegers.lean` | 141 | A | — | — | C_p, its integers, isometric Galois action. functoriality of tilt, untilt and Fontaine's θ (OC.exists_dvd_pow). |
| `grh-compact/src/Lib/PadicHodge/PeriodRings/FundamentalKernel.lean` | 38 | A | — | — | Kernel of the fundamental exact sequence for B_max. pole bound by powers of μ (Bcris.exists_padic_eq_of_frobEnd_fixed). |
| `grh-compact/src/Lib/PadicHodge/PeriodRings/ThetaKernel.lean` | 251 | A | — | — | A_inf: kernel of θ, divisibility by μ and τ, φ-equations, completeness (Ainf.isAdicComplete_span_singleton). |
| `grh-compact/src/Lib/PadicHodge/TateSen/DeRhamFiltration.lean` | 71 | A | — | — | Filtration of B_dR by powers of t. Galois invariants of B_dR modulo submodules (BdR.exists_sub_mem_of_smul_sub_mem). |
| `grh-compact/src/Lib/PadicHodge/TateSen/NearOne.lean` | 129 | A | — | — | Tate: normalised trace bounded on cyclotomic tower. H^0 of C_p(i) vanishes. Filter near 1, fixed field, embeddings of Q̄_p into C_p are Galois elements (exists_gp_eq_algHom). |
| `grh-compact/src/Lib/PadicHodge/WachGamma/GaloisOnFrames.lean` | 35 | A | — | — | Galois stability of the Kisin lattice. congruence step towards triviality modulo the variable (smul_mem_kisinAinf). |
| `grh-compact/src/Lib/PadicHodge/WachGamma/KisinModuleDefs.lean` | 302 | A | — | — | The Artin–Schreier–Witt resolution over the tilt (valueAt). |
| `grh-compact/src/Lib/PadicHodge/WachGamma/Letters.lean` | 187 | A | — | — | Functoriality of Kisin modules, projectors to embeddings, pole orders of invariant forms (formsOfType_subset_pred_of_notMem). |
| `grh-compact/src/Lib/PadicHodge/WachKisin/ChartScalars.lean` | 241 | A | — | — | Maps θφ^{-n}. tilt elements fixed by the fixer of S approximated from S (Ax). S-linear maps extend from A_inf to B+. closure of S[1/p] and its properties (z_dvd_of_dvd_E_pow_mul). |
| `grh-compact/src/Lib/PadicHodge/WachKisin/CrystallinePeriodMatrix.lean` | 84 | A | — | — | Period matrix of a crystalline lattice with Frobenius matrix and Hodge basis (Lift.Chart.IsChartOf.exists_isPeriodMatrix). |
| `grh-compact/src/Lib/PadicHodge/WachKisin/DeRhamValues.lean` | 111 | A | — | — | Value fields in B_dR, filtration lemmas, S-linear retractions preserve B_dR^+ relations (smul_sub_mem_hodgeFil_of_valueField). |
| `grh-compact/src/Lib/PadicHodge/WachKisin/FrameTheorem.lean` | 162 | A | — | — | Kisin module of a crystalline lattice: frame, finite height, divisibility tests, spanning by nearly invariant vectors (frame_theorem). |
| `grh-compact/src/Lib/PadicHodge/WachKisin/HodgeFrame.lean` | 354 | A | — | — | Hodge–Tate maps of distinct weights are independent. jumps read from a basis of them (exists_hodge_frame). |
| `grh-compact/src/Lib/PadicHodge/WachKisin/KummerChart.lean` | 183 | A | — | — | Regularity of B_max: invariant fractions lie in W[1/p], via a Kummer chart. Kisin's ring W[[z]] in A_inf, primes φ^a E, Galois congruences, different bound (zTau_mul_E_dvd_smul_sub). |
| `grh-compact/src/Lib/PadicHodge/WachKisin/KummerChartExists.lean` | 211 | A | — | — | Weil pairs (s, m): products, powers, uniqueness of m (Lift.exists_kummer_chart). |
| `grh-compact/src/Lib/PadicHodge/WachKisin/PeriodMatrixBasis.lean` | 153 | A | — | — | Kisin lattice of a period matrix is free and dense up to p-powers (exists_basis). |
| `grh-compact/src/Lib/PadicHodge/WachKisin/PeriodMatrixFrame.lean` | 128 | A | — | — | Existence of a finite-height Kisin frame in A_inf for a crystalline period matrix (IsPeriodMatrix.exists_frame). |

### grh-compact/src/Lib/Shimura

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/Lib/Shimura/AbelianScheme/KernelRing.lean` | 160 | A | — | — | Abelian schemes with ring action, translations, Picard pairing, parallelogram law: definitions (exists_finite_kernel_ring). |
| `grh-compact/src/Lib/Shimura/AbelianScheme/Specialisation.lean` | 72 | A | — | — | Geometric points in locally closed sets. homogeneity and dimension of group schemes. Properties at geometric specialisations. flat maps are injective on stalks (stalkMap_injective_of_flat). |
| `grh-compact/src/Lib/Shimura/AbelianScheme/TangentCoords.lean` | 185 | A | — | — | Lie algebra via étale charts and square-zero extensions. action matrices. signature condition (IsInfinitesimal.nsmul_injective_and_eq_zero). |
| `grh-compact/src/Lib/Shimura/AbelianScheme/ThetaFamily.lean` | 314 | A | — | — | Isogenies are finite flat. homomorphisms killing the kernel factor through them (FullStructure.exists_pullback). |
| `grh-compact/src/Lib/Shimura/ComplexTheta/CanonicalMultiplier.lean` | 57 | A | — | — | Canonical semicharacter from an endomorphism b with b + b* = 1 for the Riemann form. normalised translations and their cocycle (IsAppellHumbert.normalizedShift_normalizedShift). |
| `grh-compact/src/Lib/Shimura/ComplexTheta/PeriodVanishing.lean` | 106 | A | — | — | Vanishing theta descent to the split group forces zero period over the stabiliser (period_eq_zero). |
| `grh-compact/src/Lib/Shimura/ComplexTheta/ThetaDimension.lean` | 220 | A | — | — | Theta series converge. Frobenius dimension formula, irreducibility and Schur's lemma for the theta group (IsAppellHumbert.exists_nsmul_mem_of_mem_dualLattice). |
| `grh-compact/src/Lib/Shimura/CongruenceRelation/CongruenceStep.lean` | 122 | B-direct | — | — | The congruence step assumes HasQuadSubfield d₀ E and the safe-level data attached to that subfield. |
| `grh-compact/src/Lib/Shimura/CongruenceRelation/KernelReduction.lean` | 226 | A | — | — | Cartier's theorem. finite flat kernel is closure of its generic points (exists_param_pow_card_eq_zero). |
| `grh-compact/src/Lib/Shimura/Deformation/DrinfeldLifting.lean` | 183 | A | — | — | Linear functions on w-torsion with zero differential span at most n-1 dimensions (drinfeld_lift). |
| `grh-compact/src/Lib/Shimura/Deformation/TangentBound.lean` | 128 | A | — | — | Deformations of the PEL object have at most n-1 parameters (tangent_bound). |
| `grh-compact/src/Lib/Shimura/Eigenspace/EigenQuotient.lean` | 101 | A | — | — | Largest Hecke eigen-quotient of cohomology: existence, continuity, crystallinity, killed Frobenius, weights (IsEigenQuotient.exists_word_kill_of_jump_eq_zero). |
| `grh-compact/src/Lib/Shimura/Extension/ArcExtension.lean` | 88 | A | — | — | Polarisation-multiplying isogenies of complex tori extend to abelian schemes over valuation rings (exists_hom_of_hasThetaCoords). |
| `grh-compact/src/Lib/Shimura/GoodReduction/ArcReduction.lean` | 53 | A | — | — | Theta tori over good places have multiplicative sup norm. degree and level are units (ThetaTorus.hasGoodReduction_and_val_card_eq_one). |
| `grh-compact/src/Lib/Shimura/GoodReduction/GaussUnfolding.lean` | 91 | A | — | — | Mean of the theta kernel as Gauss sum times Gaussian integral. real fourth power (isSelfAdjoint_quotMean_pow). |
| `grh-compact/src/Lib/Shimura/GoodReduction/HermitianAction.lean` | 111 | A | — | — | Polarised torus with multiplications: canonical multiplier, normalised translations, isogeny kernels and degree (normShift_sum_eq_char_smul). |
| `grh-compact/src/Lib/Shimura/GoodReduction/PeakContraction.lean` | 243 | A | — | — | Theta identity by Schur, kernel of c keeps peaks, descent and contraction of defects (_root_.hasMultiplicativeNorm_of_expanding). |
| `grh-compact/src/Lib/Shimura/GoodReduction/ThetaOrthogonality.lean` | 250 | A | — | — | Valuations of theta values at torsion points, sup norm, boundedness, peak-shifting defects (IsAppellHumbert.exists_proportional_orbit_lattice). |
| `grh-compact/src/Lib/Shimura/HeckeTower/GroupRingOperators.lean` | 50 | A | — | — | Spans in the group ring k[G]. elements sending K-fixed vectors to eigenvectors (spanOn.mul). |
| `grh-compact/src/Lib/Shimura/HeckeTower/WildType.lean` | 257 | B-direct | — | — | Central scalars, safe levels and split places use the specified imaginary-quadratic subfield. |
| `grh-compact/src/Lib/Shimura/IntegralModel/GroupBaseChange.lean` | 124 | A | — | — | PEL datum with theta group, Lagrangian and padding. good primes. class identities. Base change of group schemes with ring action: points, sections, homomorphisms (IsGroupBaseChange.exists_hom_baseChange). |
| `grh-compact/src/Lib/Shimura/IntegralModel/ModelExistence.lean` | 101 | B-direct | — | — | The asserted existence is for a model with designated d₀ and HasQuadSubfield d₀ E. |
| `grh-compact/src/Lib/Shimura/IntegralModel/NeatLevel.lean` | 338 | B-direct | — | — | Defines the imaginary-quadratic subfield, its prime splitting and the safe-place predicate for the level. |
| `grh-compact/src/Lib/Shimura/IntegralModel/UniversalPoints.lean` | 281 | B-direct | — | — | Mixed file. Hecke isogeny identities at safe places compare restrictions to QuadField d₀, alongside general universal-family geometry. |
| `grh-compact/src/Lib/Shimura/ThetaGroup/ComplexComparison.lean` | 92 | A | — | — | Sections over a valuation ring as theta functions. lifted translations, commutators, orbit lattices (exists_sections_of_translation_stable). |
| `grh-compact/src/Lib/Shimura/ThetaGroup/RigidFibres.lean` | 77 | A | — | — | Theta coordinates span the sections on fibres of a modelled abelian scheme (ThetaObject.TorusModel.isRigid_pullback). |
| `grh-compact/src/Lib/Shimura/ThetaGroup/SectionLifts.lean` | 187 | A | — | — | Quasi-finiteness from ample pull-backs. identities for the pairing: ⟨x+y, z⟩ + ⟨x−y, z⟩ = 2⟨x, z⟩, ⟨mx, y⟩ = m⟨x, y⟩ for natural m, symmetry, and compatibility… (IsSectionLift.injective). |
| `grh-compact/src/Lib/Shimura/ThetaGroup/ThetaStructure.lean` | 89 | A | — | — | Symmetric theta coordinates are unique. K(L) is killed by the order of the index set (IsThetaStructure.card_nsmul_eq_zero_of_lift). |
| `grh-compact/src/Lib/Shimura/ThetaModuli/CutOutIdeals.lean` | 125 | A | — | — | Flatness over a local ring from constant Hilbert ranks, by standard monomials and determinants (map_eq_and_flat_of_isCutOut). |
| `grh-compact/src/Lib/Shimura/ThetaModuli/FamilyFromPoints.lean` | 201 | A | — | — | Closure of theta points is an abelian scheme with action and theta structure (exists_thetaFamily_of_points). |
| `grh-compact/src/Lib/Shimura/ThetaModuli/FlatClosure.lean` | 148 | A | — | — | Schematic density of points passes to stalks and to fibre products (exists_flat_closure). |
| `grh-compact/src/Lib/Shimura/ThetaModuli/ThetaTorus.lean` | 312 | A | — | — | Projective embeddability passes to composites and to closed subschemes of finite products (thetaCoord_vector_ne_zero). |
| `grh-compact/src/Lib/Shimura/ThetaModuli/UniversalFamily.lean` | 237 | A | — | — | Analytic families immerse, finitely many meet every point. covers have only the expected points (nonempty_universalFamily). |
| `grh-compact/src/Lib/Shimura/ThetaNormality/NormalGeneration.lean` | 248 | A | — | — | Every point is centre of a rank-one valuation at a dense complex point (HasGoodReduction.thetaNorm_lt_iff_coords). |
| `grh-compact/src/Lib/Shimura/ThetaNormality/RiemannRelation.lean` | 167 | A | — | — | Riemann's theta relation. largest theta constants. reduction cut out by level points (_root_.paddingTuple). |
| `grh-compact/src/Lib/Shimura/TraceFormula/DefiniteTrace.lean` | 61 | A | — | — | Trace of a Hecke operator on definite algebraic modular forms as orbital sum (trace_definiteForms). |
| `grh-compact/src/Lib/Shimura/TraceFormula/MarkedEqDefinite.lean` | 120 | A | — | — | Non-elliptic terms vanish for a cuspidal type, so marked and definite counts agree (sum_countTerm_marked_eq_definite). |
| `grh-compact/src/Lib/Shimura/TraceFormula/TraceFormula.lean` | 35 | A | — | — | Trace of a (twisted) Hecke operator on algebraic forms as sum over representatives (trace_eq_weighted_sum). |
| `grh-compact/src/Lib/Shimura/Transfer/MarkedPairs.lean` | 60 | A | — | — | Conjugation invariance of the count. reflections commuting with a regular matrix (countTerm_mk). |
| `grh-compact/src/Lib/Shimura/Transfer/PELDataExistence.lean` | 321 | B-direct | — | — | The PEL construction controls weights using a fixed embedding of QuadField d₀ into E. |
| `grh-compact/src/Lib/Shimura/Uniformisation/AppellHumbert.lean` | 106 | A | — | — | Complex uniformisation of PEL abelian varieties, Appell–Humbert and finite class number (Uniformisation.appell_humbert). |
| `grh-compact/src/Lib/Shimura/Uniformisation/BallModel.lean` | 199 | A | — | — | Ball model for signature (1,n-1): periods, polarisation, linearised action at fixed points (exists_ball_family). |
| `grh-compact/src/Lib/Shimura/Uniformisation/Frames.lean` | 109 | A | — | — | Adelic unitary similitude group, torsion module, frames of hermitian forms, reflections, signatures (IsSignedFrame.mul). |
| `grh-compact/src/Lib/Shimura/Uniformisation/HolomorphicFamily.lean` | 276 | A | — | — | Valuation rings of ℂ, holomorphic families of points, jets, uniformisations, theta coordinates (Uniformisation.hasSignature_iff). |
| `grh-compact/src/Lib/Shimura/Uniformisation/LieExponential.lean` | 274 | A | — | — | Theta functions on complex tori, Riemann form, semicharacters, Heisenberg translations, basic API (exists_lie_exponential). |
| `grh-compact/src/Lib/Shimura/Uniformisation/LiftedIsogenies.lean` | 217 | A | — | — | Every full complex PEL abelian variety is uniformised by a frame and reflection (exists_lift_of_kills_ker). |
| `grh-compact/src/Lib/Shimura/Uniformisation/ModelAlongArc.lean` | 311 | A | — | — | Linear maps to the torsion module come from finite-adelic matrices (ThetaObject.TorusModel.exists_model_over_arc). |
| `grh-compact/src/Lib/Shimura/Uniformisation/ModuliPoint.lean` | 109 | A | — | — | Finite adelic vectors modulo integral ones give the torsion module (E/O)^n (ModuliPoint.IsLevelIso). |
| `grh-compact/src/Lib/Shimura/Uniformisation/PeriodLattice.lean` | 72 | A | — | — | Adelic frames give full lattices in (E⊗R)^n. density and compatibility lemmas (denseRange_toRealVectors). |
| `grh-compact/src/Lib/Shimura/Uniformisation/RiemannFormAdelic.lean` | 121 | B-direct | — | — | Mixed file. Alongside the Riemann form it defines the Model structure with HasQuadSubfield d₀ E. |
| `grh-compact/src/Lib/Shimura/Uniformisation/ThetaCoords.lean` | 141 | A | — | — | Rigid objects: theta coordinates span sections. theta law over local rings (riemannForm_eq_of_isFrame). |
| `grh-compact/src/Lib/Shimura/Uniformisation/UniformisationExists.lean` | 213 | A | — | — | Smooth is geometrically reduced. an abelian scheme over an algebraically closed field is integral (LineBundle.IsProjEmbedding.nonempty_uniformisation). |

### grh-compact/src/Lib/SiegelWeil

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/Lib/SiegelWeil/Formula/SiegelSets.lean` | 184 | A | — | — | Invariant functional small against the positive Eisenstein series vanishes, by one Hecke operator (exists_summable_zeroTerm_bound). |
| `grh-compact/src/Lib/SiegelWeil/Formula/SiegelWeilFormula.lean` | 109 | A | — | — | Siegel–Weil formula in the convergent range (siegel_weil). |
| `grh-compact/src/Lib/SiegelWeil/Formula/ZeroTermHeight.lean` | 194 | A | — | — | Lagrangians, their zero terms, torus action and integrable bound for the theta integral. Height bounds for zero terms under the parabolic and along the torus (exists_zeroTerm_normalisedTorus_le). |
| `grh-compact/src/Lib/SiegelWeil/Mass/MassRatio.lean` | 48 | A | — | — | Ratio of consecutive masses of unimodular hermitian lattices, explicit error uniform in field (abs_log_mass_ratio_sub_le). |
| `grh-compact/src/Lib/SiegelWeil/Mass/TorusMajorant.lean` | 150 | A | — | — | Scaled inverse different in self-adjoint finite adeles is a compact open subgroup (integrable_prod_inv_one_add_log_sq). |
| `grh-compact/src/Lib/SiegelWeil/OneVector/OneVector.lean` | 161 | A | — | — | Siegel's mean value formula for representing one number by a sum of norms (classSum_norm_eq). |
| `grh-compact/src/Lib/SiegelWeil/RallisInner/SharpData.lean` | 511 | A | — | — | Doubling: inner product of theta lifts as integral of matrix coefficients. dual datum (exists_hasSum_vacuumCoeff_at_place). |
| `grh-compact/src/Lib/SiegelWeil/SingularForms/AdaptedHom.lean` | 184 | A | — | — | Adelic Iwasawa decomposition for unitary parabolics. centre of radical and Fourier coefficients (isAdapted_homSource). |
| `grh-compact/src/Lib/SiegelWeil/SingularForms/SingularForms.lean` | 326 | A | — | — | Adapted hyperbolic splittings compose, reindex and factor in stages (freitag). |
| `grh-compact/src/Lib/SiegelWeil/StrongApproximation/EqualRankConstant.lean` | 63 | A | — | — | Automorphic function invariant at a split place, compact group and torus is constant (IsAutFunction.apply_eq_apply_one). |
| `grh-compact/src/Lib/SiegelWeil/Tower/ConstantTerm.lean` | 158 | A | — | — | Constant term of a theta integral along an isotropic line, unfolded over orbits (exists_unfold_constant_term). |
| `grh-compact/src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean` | 165 | A | — | — | Constant term of lifted character equals smaller lift times explicit Hecke L-value factor (exists_constant_term_thetaLarge). |
| `grh-compact/src/Lib/SiegelWeil/Tower/LineGaussSum.lean` | 59 | A | — | — | Finite part of isotropic-line term for standard ramified data is a Gauss sum (exists_lineTerm_localDatum). |

### grh-compact/src/Lib/Weil

| Source file | LOC | Class | Φ action | Tower | Reason |
|---|---:|---|---|---|---|
| `grh-compact/src/Lib/Weil/CompactLift/BranchingPeriod.lean` | 172 | A | — | — | Matrix of jets is an equivariant kernel for definite unitary theta lifts. Restriction period of algebraic forms as class sum through the unique branching map (integral_algFormCoeff_blockEmb). |
| `grh-compact/src/Lib/Weil/CompactLift/RallisFormula.lean` | 266 | A | — | — | Definite theta lift equals class-sum lift of algebraic forms. matching of parameters (rallis_inner_product_euler). |
| `grh-compact/src/Lib/Weil/Construction/AdelicHeisenberg.lean` | 24 | A | — | — | Adelic vacuum function and Heisenberg cocycle of the standard hermitian form (adelicHeis). |
| `grh-compact/src/Lib/Weil/Construction/ConjugateJetDefs.lean` | 45 | A | — | — | Definition of tight frames in the unimodular lattice, with multiplicities (Space.constantCoeff_jetSeries). |
| `grh-compact/src/Lib/Weil/Construction/DataProduct.lean` | 120 | A | — | — | Standard spaces, Taylor series of theta functions, jets along Schur matrix entries (Space.omega_boxProd). |
| `grh-compact/src/Lib/Weil/Construction/FiniteHeisenberg.lean` | 82 | A | — | — | Finite adelic Heisenberg group, self-dual lattice, additive character, semicharacter and vacuum (finHeis). |
| `grh-compact/src/Lib/Weil/Construction/FiniteMultiplier.lean` | 200 | A | — | — | Finite multiplier of the splitting through saturating matrices. multiplicativity, phase, lattice index (finMultiplier_eq_of_supportedOn). |
| `grh-compact/src/Lib/Weil/Construction/FinitePart.lean` | 71 | A | — | — | Finite part of the Weil representation: stable, smooth, vacuum characterised by lattice invariance (eventually_omega_eq_self). |
| `grh-compact/src/Lib/Weil/Construction/FiniteVacuum.lean` | 80 | A | — | — | Self-dual lattice gives a vacuum for the finite Heisenberg group (lattice model) (_root_.integral_psi₀_stdLattice). |
| `grh-compact/src/Lib/Weil/Construction/FockThetaFunctions.lean` | 112 | A | — | — | Entire canonical theta functions come from finite Weil vectors, with Schur orthogonality (Space.exists_entireTheta_eq). |
| `grh-compact/src/Lib/Weil/Construction/GaussSumSign.lean` | 24 | A | — | — | Sign of a Gauss sum fixed modulo 4 by orbits of order four (eq_one_of_orbits). |
| `grh-compact/src/Lib/Weil/Construction/Model.lean` | 239 | A | — | — | L¹ (Feichtinger) space of vacuum coefficients, Heisenberg representation, reproducing formula, Schur's lemma (integral_form_eq_mul_modelInner). |
| `grh-compact/src/Lib/Weil/Construction/OrthogonalSum.lean` | 121 | A | — | — | Tensor products of Heisenberg vacuum models. Wiener amalgam bound for coefficients (OrthogonalSum.heisOp_tmul). |
| `grh-compact/src/Lib/Weil/Construction/PairDefs.lean` | 301 | A | — | — | Space of data, Heisenberg and Weil operators, vacuum, theta functional, projections (pairTheta). |
| `grh-compact/src/Lib/Weil/Construction/Projections.lean` | 220 | A | — | — | Lattice vacuum projections at finite places and their interaction with the Weil action (omega_vacElem_sum). |
| `grh-compact/src/Lib/Weil/Construction/SubmoduleNormedSpace.lean` | 57 | A | — | — | Elementary identities for the Heisenberg bicharacter and the vacuum function (Heisenberg.Rep.moveBy_one). |
| `grh-compact/src/Lib/Weil/Construction/ThetaFunctional.lean` | 282 | A | — | — | The finite-adelic cocycle of the Weil operators written as a finite Gauss sum (injective_apply_heisOp). |
| `grh-compact/src/Lib/Weil/Construction/WeilOperators.lean` | 89 | A | — | — | Abstract Weil operators on vacuum coefficients: cocycle, unitarity, intertwining of Heisenberg action, continuity (continuous_weilRep). |
| `grh-compact/src/Lib/Weil/DualPair/DatumLevel.lean` | 19 | A | — | — | Finite vectors of the Weil representation are fixed by open subgroups (exists_level_pairWeil). |
| `grh-compact/src/Lib/Weil/DualPair/DescentsVanishDef.lean` | 13 | A | — | — | Predicate: all theta descents with data vacuum at given places vanish (DescentsVanish). |
| `grh-compact/src/Lib/Weil/DualPair/Flip.lean` | 89 | A | — | — | Adjoint map exchanges the two groups of a dual pair, up to a phase (realMap_flipCoords_polyVector). |
| `grh-compact/src/Lib/Weil/DualPair/FourierCoefficient.lean` | 175 | A | — | — | Real mixed model of an adapted splitting. slices factor into real and finite parts (centreCoeff_eq_integral_stabilizer). |
| `grh-compact/src/Lib/Weil/DualPair/KernelDecay.lean` | 148 | A | — | — | Rapid decay of theta kernels for data supported on full-rank maps at split places (pairTheta_decay_of_onto). |
| `grh-compact/src/Lib/Weil/DualPair/Kronecker.lean` | 30 | A | — | — | The Kronecker product map U(S)×U(T) → unitary group of Hom(S,T) (map_kronecker). |
| `grh-compact/src/Lib/Weil/DualPair/Lift.lean` | 120 | A | — | — | Moderate growth of theta kernels. lifts converge, are equivariant, adjoint to descents (integral_lift_eq_integral_descent). |
| `grh-compact/src/Lib/Weil/DualPair/ModularDataDecay.lean` | 67 | A | — | — | Operator norm of block diagonal matrices. block embeddings are proper maps. Rapid decay of theta kernels for data mod m supported on full-rank matrices (pairTheta_modDatum_decay). |
| `grh-compact/src/Lib/Weil/DualPair/PairReal.lean` | 112 | A | — | — | Real dual pair on Fock space. maximal compact subgroups act by substitution and character (pairWeil_integrated_all). |
| `grh-compact/src/Lib/Weil/DualPair/PairSplitting.lean` | 339 | A | — | — | Rational points of the unitary group fix the theta functional, by doubling (sourceTerm_radicalElt). |
| `grh-compact/src/Lib/Weil/DualPair/PairSumNegation.lean` | 250 | A | — | — | Finite-place action of a dual pair on data. explicit scalars at split places (pairWeil_boxProd_target). |
| `grh-compact/src/Lib/Weil/DualPair/ThetaIntegralLaws.lean` | 84 | A | — | — | Name for the real slice of a datum in the mixed model (ReadsAt.isTargetBounded). |
| `grh-compact/src/Lib/Weil/DualPair/TwoEdgesOnePair.lean` | 158 | A | — | — | Heisenberg group law and its normalisation by the dual pair, in rational coordinates (theta_tripleWeil_rat_mul). |
| `grh-compact/src/Lib/Weil/DualPair/TwoLineTerms.lean` | 227 | A | — | — | Rules for theta kernels with data mod m: twists, level action, sums, conjugation. Two mixed models along isotropic lines: Levi action and Poisson equality of sums (tsum_lineTerm). |
| `grh-compact/src/Lib/Weil/Fock/EntireTheta.lean` | 41 | A | — | — | Theta function of a real vacuum datum is entire and determines the datum (Space.differentiable_entireTheta). |
| `grh-compact/src/Lib/Weil/Fock/FockAction.lean` | 51 | A | — | — | Cocycle identity for U(p,q): oscillator representation splits, by a complex Gaussian determinant (realAction). |
| `grh-compact/src/Lib/Weil/Fock/FockHarmonicCoeff.lean` | 130 | A | — | — | Functional bounded by its small-shift differences decays as any power of the shift (fockMatrixCoeff_eq_realInner). |
| `grh-compact/src/Lib/Weil/Fock/FockTensor.lean` | 197 | A | — | — | L1 Fock space, polynomial vectors, derivative of the Heisenberg action on them (realBoxProd_polyVector). |
| `grh-compact/src/Lib/Weil/Fock/FockVacuum.lean` | 68 | A | — | — | Sign projections, real multiplier as conjugate determinant of negative block, its norm bound (exists_norm_eval_le_exp). |
| `grh-compact/src/Lib/Weil/Fock/MixedFockModel.lean` | 162 | A | — | — | Weighted moments on Fock data. polynomial vectors dense in all moment norms. Mixed Schrödinger–Fock model. rapid decay of mixed functions in weighted moment norms (MixedModel.isRapidDatum_slice). |
| `grh-compact/src/Lib/Weil/Fock/OscillatorPair.lean` | 153 | A | — | — | Derivative of oscillator representation on polynomial vectors is the quadratic creation-annihilation operator (principalMinor_kronecker_one). |
| `grh-compact/src/Lib/Weil/Fock/RealData.lean` | 21 | A | — | — | Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q) (theta_integrated). |
| `grh-compact/src/Lib/Weil/Fock/ReproducingFormula.lean` | 129 | A | — | — | Reproducing formula by theta lifts to large definite groups. holomorphic determinant vectors (reproducing_formula_modKernel). |
| `grh-compact/src/Lib/Weil/GaussSum/LocalHomUnit.lean` | 157 | A | — | — | Finite Fourier inversion on matrices. Gauss sums of primitive determinant characters (isUnit_of_mapMatrix). |
| `grh-compact/src/Lib/Weil/GaussSum/ShearInvariance.lean` | 174 | A | — | — | Cut-off ramified character: periodic, of norm one on units, locally constant (shear_invariant). |
| `grh-compact/src/Lib/Weil/Lift/Arrow.lean` | 89 | A | — | — | Theta lift on forms: equivariance, adjoint, matched real data lift types to types (inner_formLift_adjoint). |
| `grh-compact/src/Lib/Weil/Lift/Edge.lean` | 131 | A | — | — | Theta lifts with joint harmonic data carry discrete series forms to the corresponding type (ParamsCorrespond.isEdge_jointHarmonic). |
| `grh-compact/src/Lib/Weil/Lift/Staircase.lean` | 216 | A | — | — | Holomorphic Fock vectors and kernels. automorphic functions of a level, basic API (staircase_harmonic_highest). |
| `grh-compact/src/Lib/Weil/MixedModel/AdaptedSplitting.lean` | 98 | A | — | — | Zero term along an isotropic subspace taken in stages. independent of the frame (removePlanes). |
| `grh-compact/src/Lib/Weil/MixedModel/AdelicSum.lean` | 269 | A | — | — | Schwartz–Bruhat functions at split places, Schrödinger action, spanned by translates of the lattice indicator (mat_mulVec_adelicSum). |
| `grh-compact/src/Lib/Weil/MixedModel/EquivariantCoefficients.lean` | 210 | A | — | — | Archimedean Tate integral of slices of a rapid datum converges and is rapid (IsEquivariantLift.comp_mul_mem_ker). |
| `grh-compact/src/Lib/Weil/MixedModel/HyperbolicSpace.lean` | 69 | A | — | — | Framed hyperbolic space. matrices unitary at infinity and integral at finite places (IsOrthoIntegral.of_eq_submatrix_mul). |
| `grh-compact/src/Lib/Weil/MixedModel/HyperbolicSplitting.lean` | 12 | A | — | — | Standard polarisation of the hyperbolic space as a splitting (hyperbolicSplitting). |
| `grh-compact/src/Lib/Weil/MixedModel/MixedModelIntegrable.lean` | 25 | A | — | — | The mixed Schrödinger model function of a vector is continuous and integrable (integrable_mixedTerm). |
| `grh-compact/src/Lib/Weil/MixedModel/NameModulus.lean` | 187 | A | — | — | Moduli prime to their conjugate. theta kernel of a polynomial and function modulo m (name_char_eq_translate_projOn). |
| `grh-compact/src/Lib/Weil/MixedModel/NameWeilAction.lean` | 202 | A | — | — | Coordinate changes keeping the vacuum intertwine Heisenberg and Weil operators (negation, conjugation) (Space.ω_name_on). |
| `grh-compact/src/Lib/Weil/MixedModel/Names.lean` | 107 | A | — | — | Schrödinger model at split places embedded in the vacuum model: Heisenberg action, inner products (dataInner_name). |
| `grh-compact/src/Lib/Weil/MixedModel/RapidSections.lean` | 75 | A | — | — | For ξ rapid, τ smooth of compact support and u smooth with unitary values, the vectors τ(x)ω₀(u(x))ξ are the slices of one rapid vector (MixedModel.exists_section). |
| `grh-compact/src/Lib/Weil/MixedModel/ZeroTerm.lean` | 619 | A | — | — | Splittings along isotropic subspaces, Levi and unipotent radical of the parabolic, adapted points (IsAdapted.mixedTerm_omega_vacElem). |
| `grh-compact/src/Lib/Weil/MixedModel/ZeroTermLaw.lean` | 106 | A | — | — | Parabolic subgroup acts on the zero term by an explicit character of the determinant (zeroTerm_omega). |
| `grh-compact/src/Lib/Weil/Periods/BesselIntegral.lean` | 144 | A | — | — | Heisenberg cocycle and translations on Hom in rational coordinates. kernels and theta-lift predicate (integral_besselMeasure_eq_of_mean). |
| `grh-compact/src/Lib/Weil/Periods/DegreeAndUnipotent.lean` | 134 | A | — | — | Graded hermitian spaces: definite part plus string, unipotent and Bessel subgroups. Degree of graded matrices, adjoints, basic facts on the Bessel subgroup (inclX_mem_ratBessel). |
| `grh-compact/src/Lib/Weil/Periods/DegreeOfT.lean` | 43 | A | — | — | Minus the additive valuation, −ord_w, of a finite idele. The base point T: degree, invariance modulo degree zero, T*T equals the shift (Grading.formAdjoint_stringMap_mul_stringMap). |
| `grh-compact/src/Lib/Weil/Periods/FiniteBesselGroup.lean` | 172 | A | — | — | Base point of the surviving orbit, shift character, generic Bessel/Fourier-Jacobi functions (snd_mem_besselFin). |
| `grh-compact/src/Lib/Weil/Periods/UnfoldingStep.lean` | 390 | A | — | — | Surviving rational orbit by Witt's theorem, its stabiliser, twists killing other terms (integral_besselGroup_unfold). |
| `grh-compact/src/Lib/Weil/Unramified/HeckeGL.lean` | 197 | A | — | — | Cosets of minuscule Hecke operators of GL_n indexed by residue subspaces. local congruence groups (heckeGL_zero). |
| `grh-compact/src/Lib/Weil/Unramified/HeckeTransfer.lean` | 119 | A | — | — | Eichler commutation relation of Hecke polynomials through theta lifts at split places (isSphericalWith_formLift). |
| `grh-compact/src/Lib/Weil/Unramified/SphericalHecke.lean` | 258 | A | — | — | Spherical Hecke operators at split places commute, are adjoint, and are simultaneously diagonalisable (exists_heckeSplit_eq_smul). |
| `grh-compact/src/Lib/Weil/Unramified/UniformiserScalar.lean` | 11 | A | — | — | Scalar by which a uniformiser acts in the Weil representation (AutChar.frobValue). |
