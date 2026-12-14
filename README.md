# A Rational $H_4$-Symmetric Degree-32 Projective Surface with 12,600 Real Conical Ordinary Double Points

This repository provides a **fully machine-checked Lean 4.36.0 + Mathlib proof** (zero `sorry`, zero `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`) of **both existence and global completeness in $\mathbb{P}^3(\mathbb{C})$** for an explicit $H_4$-symmetric homogeneous degree-32 (*dotriacontic*) algebraic surface $X_{32} = \{S_{32} = 0\} \subset \mathbb{P}^3(\mathbb{C})$ with **exact dyadic rational coefficients over $\mathbb{Q}$** whose complete singular locus in all of $\mathbb{P}^3(\mathbb{C})$ consists of **exactly 12,600 pairwise projectively distinct real conical ordinary double points ($A_1$ nodes)** and **zero other singularities anywhere in $\mathbb{P}^3(\mathbb{C})$**.

This improves the previously best-known degree-32 lower bound $\mu_{\mathbb{R}}(32) \ge 12{,}586$ of Chmutov (1992) (realized over $\mathbb{R}$ by Breske, Labs, and van Straten, 2007) by **+14 nodes**, establishing
$$12{,}600 \le \mu_{\mathbb{R}}(32) \le \mu(32) \le 13{,}667$$
($92.193\%$ of Miyaoka's Bogomolov–Miyaoka–Yau upper bound), with all 12,600 singularities real conical of signature $(2, 1)$.

## Explicit Rational Equation

Let $V_{60} \subset \mathbb{Q}(\sqrt{5})^4$ denote the 60 projective unit roots of the regular 600-cell, and set
$$I_2(x) = \sum_{j=1}^4 x_j^2, \qquad P_k(x) = \sum_{v \in V_{60}} (v \cdot x)^k \quad (k = 12, 20, 30).$$
The surface $X_{32} \subset \mathbb{P}^3(\mathbb{C})$ is defined by
$$S_{32}(x) = P_{30}(x)\, I_2(x) + a_0\, P_{20}(x)\, P_{12}(x) + a_1\, P_{20}(x)\, I_2(x)^6 + a_2\, P_{12}(x)^2\, I_2(x)^4 + a_3\, P_{12}(x)\, I_2(x)^{10} + a_4\, I_2(x)^{16} = 0,$$
with exact rational parameters:
- $a_0 = -\dfrac{26}{85}$
- $a_1 = -\dfrac{59\,380\,833\,057}{17 \cdot 2^{25}}$
- $a_2 = -\dfrac{229\,830\,679}{105 \cdot 2^{21}}$
- $a_3 = +\dfrac{104\,656\,766\,110\,600\,249}{2^{46}}$
- $a_4 = -\dfrac{26\,178\,764\,367\,203\,152\,626\,621\,135}{2^{73}}$

## Exact Decomposition of the 12,600 Real Conical $A_1$ Nodes

| Orbit | Representative in $\mathbb{P}^3(\mathbb{R})$ | $P_{12}(p)/I_2(p)^6$ | $\|\operatorname{Stab}_{2I \times 2I}([p])\|$ | Real Signature | Nodes in $\mathbb{P}^3(\mathbb{R})$ |
|---|---|---|---:|---:|---:|
| **$p_1$** | $(10,\, 3+\sqrt{5},\, 3-\sqrt{5},\, 0)$ | $\dfrac{129\,713\,955}{67\,108\,864}$ | $4$ | $(2, 1)$ | **3,600** |
| **$p_2$** | $(2,\, \sqrt{14},\, \sqrt{14},\, 0)$ | $\dfrac{8\,310\,268\,995}{4\,294\,967\,296}$ | $4$ | $(2, 1)$ | **3,600** |
| **$q_1$** | $(1,\, \sqrt{11 + 4\sqrt{5}},\, 0,\, 0)$ | $\dfrac{129\,734\,955}{67\,108\,864} + \dfrac{13\,125\sqrt{5}}{16\,777\,216}$ | $8$ | $(2, 1)$ | **1,800** |
| **$q_2$** | $(1,\, \sqrt{7},\, 0,\, 0)$ | $\dfrac{129\,498\,495}{67\,108\,864}$ | $8$ | $(2, 1)$ | **1,800** |
| **$q_3$** | $(1,\, \sqrt{11 - 4\sqrt{5}},\, 0,\, 0)$ | $\dfrac{129\,734\,955}{67\,108\,864} - \dfrac{13\,125\sqrt{5}}{16\,777\,216}$ | $8$ | $(2, 1)$ | **1,800** |
| **Total** | **Exact singular locus in $\mathbb{P}^3(\mathbb{C})$** | **5 distinct invariants** | — | **All conical $A_1$** | **12,600** |

## Formal Verification (Lean 4.36.0 + Mathlib)

```bash
cd lean
lake exe cache get
lake build Dotriacontic12600
lake env lean check_axioms.lean
```

### Module Structure (`lean/Dotriacontic12600/`)
- `Q5.lean`: exact $\mathbb{Z}[\sqrt{5}]$ and $\mathbb{Z}[\sqrt{5}, \sqrt{14}]$ arithmetic, the 600-cell roots $V_{60}$, pure-kernel closure of $2I$ (order 120), and $H_3$ mirror transitivity.
- `Surface.lean`: exact rational $S_{32}$, homogeneity, analytic `HasDerivAt` first and second partial derivatives, $2I \times 2I$-invariance, coordinate-free `IsProjSingular`, `IsA1Node`, and real conical `IsRealConicalA1Node`.
- `H4Jacobian.lean`: Euler-identity elimination of all off-mirror points (including $\{I_2 = 0\}$) and Chevalley–Shephard–Todd reduction to $\{x_4 = 0\}$.
- `H3Poly.lean`: exact $H_3$ invariant reductions for $P_{12}, P_{20}, P_{30}, S_{32}$ and second normal/parallel partials, plus `det_J_H3_eq_zero_imp_mirror`.
- `Orbits.lean`: exact radical representatives for all 5 orbits, real conical `(2, 1)` $A_1$ certification, exact stabilizer orders, pairwise disjointness, and `all12600Nodes_card = 12600`.
- `H3Cases.lean`: global completeness across Case 2A ($J_2 = 0$), Case 2B ($J_2 \neq 0, \det J_{H_3} \neq 0$, exact degree-15 sheared Euclidean eliminations), and Case 2C ($\det J_{H_3} = 0$, exact boundary factorization + nonzero discriminant of the degree-4 cofactor).
- `Main.lean`: flagship theorem:

```lean
theorem dotriacontic_exact_12600_A1_nodes :
    ∃ pts : Finset Proj3,
      pts.card = 12600 ∧
      (∀ q ∈ pts, q.IsRealConicalA1Node) ∧
      (∀ x : C4, IsProjSingular x ↔ mkProj x ∈ pts)
```

Every exported theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.

## Independent Symbolic & 80-Digit Verification (Python)

```bash
python3 verify_12600.py
```

Independently verifies $2I$ group closure, all 5 orbits, 80-digit `mpmath` enumeration of all 12,600 pairwise distinct real projective points, exact $H_4$ and $H_3$ Jacobians, and every global completeness case.

## Paper & Figures

- **Preprint PDF:** [`paper/dotriacontic_12600_nodes.pdf`](paper/dotriacontic_12600_nodes.pdf) — *A Rational $H_4$-Symmetric Degree-32 Projective Surface with 12,600 Real Conical Ordinary Double Points* (19 pages; LaTeX source: [`paper/dotriacontic_12600_nodes.tex`](paper/dotriacontic_12600_nodes.tex))
- **Vector Figures:**
  - [`paper/figures/fig1_h3_triangle_orbits.pdf`](paper/figures/fig1_h3_triangle_orbits.pdf) — Real $H_3$ fundamental chamber $\Delta_{H_3}$, nodal parabola, 5 nodal orbits, and Coxeter-plane projection of all 12,600 real nodes
  - [`paper/figures/fig2_boundary_profile.pdf`](paper/figures/fig2_boundary_profile.pdf) — Exact $A_1 \times A_1$ boundary profile $H_{32}(z) + a_4$ showing all three tangential double roots $z_1, z_2, z_3$
  - [`paper/figures/fig3_mu32_landscape.pdf`](paper/figures/fig3_mu32_landscape.pdf) — Updated bounds landscape for $\mu(d)$ ($5 \le d \le 32$) highlighting $H_4$ records ($d = 12, 20, 32$) and structural obstructions ($d = 24, 30$)
  - [`paper/figures/fig4_verification_pipeline.pdf`](paper/figures/fig4_verification_pipeline.pdf) — Global completeness cascade and multi-stack formal verification architecture

## Author

Ivan Bešević · Independent Researcher · ORCID `0009-0004-4124-1465` · `b.ivan.fr@gmail.com`
