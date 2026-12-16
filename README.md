# A Rational $H_4$-Symmetric Degree-32 Projective Surface with 12,600 Real Conical Ordinary Double Points

This repository provides a **fully machine-checked Lean 4.36.0 + Mathlib proof** (zero `sorry`, zero `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]` across all 35 audited theorems) of **existence, global completeness in true projective space $\mathbb{P}^3(\mathbb{C}) = (\mathbb{C}^4 \setminus \{0\})/\mathbb{C}^\times$, reducedness/absolute irreducibility over $\mathbb{C}$, and constructive $\mathbb{Q}$-rationalization** for an explicit $H_4$-symmetric homogeneous degree-32 (*dotriacontic*) algebraic surface $X_{32} = \{S_{32} = 0\} \subset \mathbb{P}^3(\mathbb{C})$ whose complete singular locus in all of $\mathbb{P}^3(\mathbb{C})$ consists of **exactly 12,600 pairwise projectively distinct real conical ordinary double points ($A_1$ nodes)** and **zero other singularities anywhere in $\mathbb{P}^3(\mathbb{C})$**.

This improves the previously best-known degree-32 lower bound $\mu_{\mathbb{R}}(32) \ge 12{,}586$ of Chmutov (1992) (realized over $\mathbb{R}$ by Breske, Labs, and van Straten, 2007; cf. also Escudero, 2016, 2026) by **+14 nodes**, establishing
$$12{,}600 \le \mu_{\mathbb{R}}(32) \le \mu(32) \le 13{,}667$$
($92.193\%$ of Miyaoka's Bogomolov–Miyaoka–Yau upper bound), with all 12,600 singularities real conical of Sylvester signature $(n_+, n_-) = (1, 2)$.

> **Hessian Signature Convention:** Throughout this repository, the paper, and all verifiers, signature $(n_+, n_-) = (1, 2)$ denotes **1 positive and 2 negative eigenvalues** (rank 3, $\det H_3 > 0$), certifying a **real conical $A_1$ double point** (locally $z_1^2 - z_2^2 - z_3^2 = 0$), distinct from an isolated real double point of definite signature $(3, 0)$ or $(0, 3)$ (and equivalent to $(2, 1)$ under negating the defining equation $-S_{32} = 0$).

## Explicit Equation & Constructive $\mathbb{Q}[u, v, w, t]$ Rational Model

Let $V_{60} \subset \mathbb{Q}(\sqrt{5})^4$ denote the 60 projective unit roots of the regular 600-cell, and set
$$I_2(x) = \sum_{j=1}^4 x_j^2, \qquad P_k(x) = \sum_{v \in V_{60}} (v \cdot x)^k \quad (k = 12, 20, 30).$$
In the original $H_4$ coordinates $(x_1, x_2, x_3, x_4)$, the surface $X_{32} \subset \mathbb{P}^3(\mathbb{C})$ is defined by
$$S_{32}(x) = P_{30}(x)\, I_2(x) + a_0\, P_{20}(x)\, P_{12}(x) + a_1\, P_{20}(x)\, I_2(x)^6 + a_2\, P_{12}(x)^2\, I_2(x)^4 + a_3\, P_{12}(x)\, I_2(x)^{10} + a_4\, I_2(x)^{16} = 0,$$
with exact rational invariant parameters $(a_0, \dots, a_4) \in \mathbb{Q}^5$:
- $a_0 = -\dfrac{26}{85}$
- $a_1 = -\dfrac{59\,380\,833\,057}{17 \cdot 2^{25}}$
- $a_2 = -\dfrac{229\,830\,679}{105 \cdot 2^{21}}$
- $a_3 = +\dfrac{104\,656\,766\,110\,600\,249}{2^{46}}$
- $a_4 = -\dfrac{26\,178\,764\,367\,203\,152\,626\,621\,135}{2^{73}}$

Because the 600-cell roots $V_{60}$ involve $\varphi = (1 + \sqrt{5})/2$, the expanded polynomial $S_{32}$ in the original $H_4$ coordinates lies in $\mathbb{Q}(\sqrt{5})[x_1, x_2, x_3, x_4]$ (while all 5 invariant parameters lie strictly in $\mathbb{Q}$).

### Exact Rational Model $R_{32} \in \mathbb{Q}[u, v, w, t]$
Under the real invertible linear coordinate change
$$\Phi(u, v, w, t) = (u + \sqrt{5}\, v,\; u - \sqrt{5}\, v,\; w,\; t), \qquad \det(\Phi) = -2\sqrt{5} \neq 0,$$
Galois conjugation $\sigma : \sqrt{5} \mapsto -\sqrt{5}$ swaps $x_1 \leftrightarrow x_2$, acting as a signed involution on all 60 roots $V_{60}$ (formally verified in Lean 4 as `galSwap_V60_Z5` with **zero axioms**). Hence every even power sum $P_{2m} \circ \Phi$ (and $I_2 \circ \Phi = 2u^2 + 10v^2 + w^2 + t^2$) is fixed by $\mathrm{Gal}(\mathbb{Q}(\sqrt{5})/\mathbb{Q})$, proving that
$$R_{32}(u, v, w, t) := S_{32}(u + \sqrt{5}\, v,\; u - \sqrt{5}\, v,\; w,\; t) \in \mathbb{Q}[u, v, w, t]$$
has **strictly rational coefficients**, **exact total degree 32**, **exact singular locus of 12,600 real conical $A_1$ nodes** of signature $(1, 2)$ in $\mathbb{P}^3(\mathbb{C})$, **zero other complex singularities**, and is **reduced and absolutely irreducible over $\mathbb{C}$**.

## Exact Decomposition of the 12,600 Real Conical $A_1$ Nodes

| Orbit | Representative in $\mathbb{P}^3(\mathbb{R})$ | $P_{12}(p)/I_2(p)^6$ | $\|\operatorname{Stab}_{2I \times 2I}([p])\|$ | Real Signature $(n_+, n_-)$ | Nodes in $\mathbb{P}^3(\mathbb{R})$ |
|---|---|---|---:|---:|---:|
| **$p_1$** | $(10,\, 3+\sqrt{5},\, 3-\sqrt{5},\, 0)$ | $\dfrac{129\,713\,955}{67\,108\,864}$ | $4$ | $(1, 2)$ | **3,600** |
| **$p_2$** | $(2,\, \sqrt{14},\, \sqrt{14},\, 0)$ | $\dfrac{8\,310\,268\,995}{4\,294\,967\,296}$ | $4$ | $(1, 2)$ | **3,600** |
| **$q_1$** | $(1,\, \sqrt{11 + 4\sqrt{5}},\, 0,\, 0)$ | $\dfrac{129\,734\,955}{67\,108\,864} + \dfrac{13\,125\sqrt{5}}{16\,777\,216}$ | $8$ | $(1, 2)$ | **1,800** |
| **$q_2$** | $(1,\, \sqrt{7},\, 0,\, 0)$ | $\dfrac{129\,498\,495}{67\,108\,864}$ | $8$ | $(1, 2)$ | **1,800** |
| **$q_3$** | $(1,\, \sqrt{11 - 4\sqrt{5}},\, 0,\, 0)$ | $\dfrac{129\,734\,955}{67\,108\,864} - \dfrac{13\,125\sqrt{5}}{16\,777\,216}$ | $8$ | $(1, 2)$ | **1,800** |
| **Total** | **Exact singular locus in $\mathbb{P}^3(\mathbb{C})$** | **5 distinct invariants** | — | **All conical $(1, 2)$** | **12,600** |

## Stack 1: Formal Verification (Lean 4.36.0 + Mathlib)

```bash
cd lean
lake exe cache get
lake build Dotriacontic12600
lake env lean check_axioms.lean
```

### Module Structure (`lean/Dotriacontic12600/`)
- `Q5.lean`: exact $\mathbb{Z}[\sqrt{5}]$ and $\mathbb{Z}[\sqrt{5}, \sqrt{14}]$ arithmetic, the 600-cell roots $V_{60}$, pure-kernel closure of $2I$ (order 120), and $H_3$ mirror transitivity.
- `Surface.lean`: exact $S_{32}$, homogeneity, analytic `HasDerivAt` first and second partial derivatives, $2I \times 2I$-invariance, coordinate-free `IsProjSingular`, `IsA1Node`, and real conical `IsRealConicalA1Node`.
- `H4Jacobian.lean`: Euler-identity elimination of all off-mirror points (including $\{I_2 = 0\}$) and Chevalley–Shephard–Todd reduction to $\{x_4 = 0\}$.
- `H3Poly.lean`: exact $H_3$ invariant reductions for $P_{12}, P_{20}, P_{30}, S_{32}$ and second normal/parallel partials, plus `det_J_H3_eq_zero_imp_mirror`.
- `Orbits.lean`: exact radical representatives for all 5 orbits, real conical $(1, 2)$ $A_1$ certification, exact stabilizer orders, pairwise disjointness, and `all12600Nodes_card = 12600`.
- `H3Cases.lean`: global completeness across Case 2A ($J_2 = 0$), Case 2B ($J_2 \neq 0, \det J_{H_3} \neq 0$, exact degree-15 sheared Euclidean eliminations), and Case 2C ($\det J_{H_3} = 0$, exact boundary factorization + nonzero discriminant of the degree-4 cofactor).
- `RationalModel.lean`: constructive $\mathbb{Q}[u,v,w,t]$ polynomial `R32_poly : MvPolynomial (Fin 4) ℚ` of exact total degree 32 (`galSwap_V60_Z5`, `R32_Q5_poly_conj_fixed`, `S32_Q5_Phi_b_eq_zero`, `R32_poly_eval_eq`, `R32_poly_totalDegree`), analytic `HasDerivAt` derivatives & Hessian transport under $\Phi$, true projective space `P3C := Projectivization ℂ C4`, and Sylvester resultant + Fundamental Theorem of Algebra proof of reducedness & absolute irreducibility over $\mathbb{C}$.
- `Main.lean`: exports the flagship theorems:
  - `dotriacontic_exact_12600_A1_nodes` (on `Proj3`)
  - `dotriacontic_P3C_exact_12600_A1_nodes` (on true projective space `Projectivization ℂ C4`)
  - `dotriacontic_rational_Q_exact_12600_A1_nodes` (strictly rational `R32_poly : MvPolynomial (Fin 4) ℚ` of degree 32)
  - `S32_irreducible_over_C`, `S32_squarefree_no_repeated_factor`, `R32_poly_irreducible_over_C`, `R32_poly_squarefree`

All 35 audited theorems in `lean/check_axioms.lean` depend strictly on `[propext, Classical.choice, Quot.sound]` (with `galSwap_V60_Z5` depending on **no axioms at all**).

### Scope of Formal Verification
- **Machine-checked in Lean 4.36.0 + Mathlib:** Exact 12,600 real conical $(1, 2)$ $A_1$ nodes, global completeness in true projective space $\mathbb{P}^3(\mathbb{C})$ (explicitly excluding $0$), the strictly rational $\mathbb{Q}[u, v, w, t]$ model $R_{32}$ of exact degree 32, and algebraic reducedness & absolute irreducibility over $\mathbb{C}$ (Theorems 1.1 and 1.2 of the manuscript, establishing $\mu_{\mathbb{R}}(32) \ge 12{,}600$).
- **Not formalized in Lean 4:** The companion structural rigidity analysis and computational remarks in Section 5 of the manuscript concerning degrees $d = 24$, $d = 30$ (including the global numerical Morse boundary-collision analysis), and the general $H_4$ parameter family $\mathcal{M}_{2\times 3600}(S, k, \beta)$ at $d = 32$.

## Stack 2: Independent Symbolic & 80-Digit Verification (`verify_12600.py`)

```bash
python3 verify_12600.py
```

Runs all 10 exact verification stages in ~20 seconds (using fast exact `Poly.resultant` over $\mathbb{Q}[J_6]$ and $\mathbb{Q}(\sqrt{5})[s]$): $2I$ group closure, all 5 orbits, 80-digit `mpmath` enumeration of all 12,600 pairwise distinct real projective points, exact $H_4$ and $H_3$ Jacobians, global completeness Cases 2A/2B/2C (including $\operatorname{disc}(C_4) = 2282194097105690571301080111513600 \neq 0$), and exact $\mathbb{Q}$-rationalization of $R_{32}(u,v,w,t) \in \mathbb{Q}[u,v,w,t]$.

## Stack 3: Reproducible 16,384-Bit Interval Krawczyk Verifier (`verify_krawczyk_16384.py`)

```bash
pip install python-flint
python3 verify_krawczyk_16384.py
```

Executes in ~0.20 seconds (and runs automatically on every CI build) using open-source `python-flint` (`flint.arb` directed-rounding ball arithmetic at `ctx.prec = 16384` bits $\approx 4{,}932$ decimal digits):
- Certifies rigorous 3D Krawczyk contraction on $\nabla_{\mathrm{aff}} S_{32} = 0$ for all 5 orbit representatives with enclosure radius $r = 2^{-16300} \approx 1.63 \times 10^{-4907} < 10^{-4900}$ and contraction factor $\|I - Y J(X)\|_\infty \le 3.30 \times 10^{-4891} \ll 1$;
- Certifies exact mirror incidence counts ($1/60$ for $p_1, p_2$; $2/60$ for $q_1, q_2, q_3$) and pivoted $LDL^\top$ Sylvester inertia signature $(1, 2)$ ($\det H_3 > 0$) across each entire Krawczyk box;
- Certifies vanishing, gradient, and preserved conical signature $(1, 2)$ for the pulled-back $\mathbb{Q}[u,v,w,t]$ model $R_{32}$ on $y = \Phi^{-1}(x)$.

## Paper & Figures

- **Preprint PDF:** [`paper/dotriacontic_12600_nodes.pdf`](paper/dotriacontic_12600_nodes.pdf) — *A Rational $H_4$-Symmetric Degree-32 Projective Surface with 12,600 Real Conical Ordinary Double Points* (LaTeX source: [`paper/dotriacontic_12600_nodes.tex`](paper/dotriacontic_12600_nodes.tex))
- **Vector Figures:**
  - [`paper/figures/fig1_h3_triangle_orbits.pdf`](paper/figures/fig1_h3_triangle_orbits.pdf) — Real $H_3$ fundamental chamber $\Delta_{H_3}$, nodal parabola, 5 nodal orbits, and Coxeter-plane projection of all 12,600 real nodes
  - [`paper/figures/fig2_boundary_profile.pdf`](paper/figures/fig2_boundary_profile.pdf) — Exact $A_1 \times A_1$ boundary profile $H_{32}(z) + a_4$ showing all three tangential double roots $z_1, z_2, z_3$
  - [`paper/figures/fig3_mu32_landscape.pdf`](paper/figures/fig3_mu32_landscape.pdf) — Updated bounds landscape for $\mu(d)$ ($5 \le d \le 32$) highlighting $H_4$ records ($d = 12, 20, 32$) and structural obstructions ($d = 24, 30$)

## Author

Ivan Bešević · Independent Researcher · ORCID `0009-0004-4124-1465` · `b.ivan.fr@gmail.com`
