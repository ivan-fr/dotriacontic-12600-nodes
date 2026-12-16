import Dotriacontic12600.H4Jacobian
import Dotriacontic12600.H3Cases
import Dotriacontic12600.RationalModel

/-!
# Main Theorems: Exact 12,600 Real Conical Ordinary Double Points on the `H₄`-Symmetric Dotriacontic `X₃₂`

This module assembles:
1. `all12600Nodes = orbit_p1 ∪ orbit_p2 ∪ orbit_q1 ∪ orbit_q2 ∪ orbit_q3`
   (`3,600 + 3,600 + 1,800 + 1,800 + 1,800 = 12,600` pairwise projectively distinct real
   conical `A₁` nodes in `ℙ³(ℝ) ⊂ ℙ³(ℂ)`).
2. `proj_singular_iff_mem_all12600Nodes`: global completeness over all of `ℙ³(ℂ)` — a point
   `x ∈ ℂ⁴` is a projective singularity of `S₃₂` if and only if `[x] ∈ all12600Nodes`.
3. `dotriacontic_exact_12600_A1_nodes`: the flagship exactness theorem on `Proj3`.
4. `dotriacontic_P3C_exact_12600_A1_nodes`: the flagship exactness theorem directly on true
   complex projective space `P3C = Projectivization ℂ C4` (explicitly excluding `0 ∈ ℂ⁴`).
5. `dotriacontic_rational_Q_exact_12600_A1_nodes`: the exact rational `ℚ[u, v, w, t]` model
   `R32_poly(u, v, w, t) = S32(u + √5 v, u - √5 v, w, t)` of exact degree `32`, having strictly
   rational coefficients, `12,600` real conical `A₁` nodes in `ℙ³(ℂ)`, and zero other singularities.
6. `S32_squarefree_no_repeated_factor`, `S32_irreducible_over_C`, `R32_poly_squarefree`, and
   `R32_poly_irreducible_over_C`: algebraic reducedness and absolute irreducibility over `ℂ`.
-/

namespace Dotriacontic12600

set_option maxRecDepth 8192

open Complex

lemma orbitOf_closed_T_act {p : C4} (u v : Fin 120) {y : C4} (hy : mkProj y ∈ orbitOf p) :
    mkProj (T_act u v y) ∈ orbitOf p := by
  classical
  simp only [orbitOf, Finset.mem_image, Finset.mem_univ, true_and] at hy ⊢
  rcases hy with ⟨g, hg⟩
  have hpeq : ProjEq (T_act g.1 g.2 p) y := mkProj_eq_iff.mp hg
  refine ⟨(gmul u g.1, gmul v g.2), mkProj_eq_iff.mpr ?_⟩
  rw [← T_act_comp]
  exact ProjEq_T_act hpeq

lemma all12600Nodes_closed_T_act (u v : Fin 120) {y : C4} (hy : mkProj y ∈ all12600Nodes) :
    mkProj (T_act u v y) ∈ all12600Nodes := by
  classical
  simp only [all12600Nodes, orbit_p1, orbit_p2, orbit_q1, orbit_q2, orbit_q3,
    Finset.mem_union] at hy ⊢
  rcases hy with (((h1 | h2) | h3) | h4) | h5
  · exact Or.inl (Or.inl (Or.inl (Or.inl (orbitOf_closed_T_act u v h1))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (orbitOf_closed_T_act u v h2))))
  · exact Or.inl (Or.inl (Or.inr (orbitOf_closed_T_act u v h3)))
  · exact Or.inl (Or.inr (orbitOf_closed_T_act u v h4))
  · exact Or.inr (orbitOf_closed_T_act u v h5)

/-- **Global Completeness in `ℙ³(ℂ)`:** `x ∈ ℂ⁴` is a projective singularity of `S₃₂`
    if and only if `[x] ∈ all12600Nodes`. -/
theorem proj_singular_iff_mem_all12600Nodes (x : C4) :
    IsProjSingular x ↔ mkProj x ∈ all12600Nodes := by
  constructor
  · intro hx
    obtain ⟨u, hsing_u, hx4⟩ := singular_exists_T_x4_zero hx
    let y3 : C3 := fun j => T_act u idx_1 x ⟨j.val, by omega⟩
    have hy_eq : embed3 y3 = T_act u idx_1 x := by
      ext i; fin_cases i
      · rfl
      · rfl
      · rfl
      · exact hx4.symm
    have hmem_u : mkProj (T_act u idx_1 x) ∈ all12600Nodes := by
      rw [← hy_eq]
      exact singular_embed3_mem_all12600Nodes (hy_eq.symm ▸ hsing_u)
    have hback := all12600Nodes_closed_T_act (gconj u) (gconj idx_1) hmem_u
    rwa [T_act_inv] at hback
  · intro hmem
    have hnode : (mkProj x).IsRealConicalA1Node := all12600Nodes_isRealConicalA1Node _ hmem
    exact hnode.1.1

/-- Existence of 12,600 pairwise projectively distinct real conical `A₁` nodes on `X₃₂`. -/
theorem exists_12600_real_conical_A1_nodes :
    ∃ pts : Finset Proj3, pts.card = 12600 ∧ ∀ q ∈ pts, q.IsRealConicalA1Node :=
  ⟨all12600Nodes, all12600Nodes_card, all12600Nodes_isRealConicalA1Node⟩

/-- **Flagship Exactness Theorem:** the projective degree-32 (`H₄`-symmetric) dotriacontic surface
    `X₃₂ = {S₃₂ = 0} ⊂ ℙ³(ℂ)` has **exact** singular locus consisting of **12,600** pairwise
    projectively distinct **real conical ordinary double points (`A₁` nodes)**
    (`3,600 + 3,600 + 1,800 + 1,800 + 1,800`) and **zero other singularities anywhere in `ℙ³(ℂ)`**. -/
theorem dotriacontic_exact_12600_A1_nodes :
    ∃ pts : Finset Proj3,
      pts.card = 12600 ∧
      (∀ q ∈ pts, q.IsRealConicalA1Node) ∧
      (∀ x : C4, IsProjSingular x ↔ mkProj x ∈ pts) :=
  ⟨all12600Nodes, all12600Nodes_card, all12600Nodes_isRealConicalA1Node, proj_singular_iff_mem_all12600Nodes⟩

/-! ### True Projective Space `P3C = Projectivization ℂ C4` (Explicitly Excluding Zero) -/

private lemma all12600Nodes_rep_ne_zero (q : Proj3) (hq : q ∈ all12600Nodes) :
    (Quotient.out q : C4) ≠ 0 := by
  have hnode : q.IsRealConicalA1Node := all12600Nodes_isRealConicalA1Node q hq
  rw [← Quotient.out_eq q] at hnode
  exact hnode.1.1.1

/-- The exact 12,600-element singular locus of `S₃₂` inside true projective space `ℙ³(ℂ)`. -/
noncomputable def all12600Nodes_P3C : Finset P3C := by
  classical
  exact all12600Nodes.attach.image fun ⟨q, hq⟩ => mkP3C (Quotient.out q : C4) (all12600Nodes_rep_ne_zero q hq)

lemma all12600Nodes_P3C_card : all12600Nodes_P3C.card = 12600 := by
  classical
  unfold all12600Nodes_P3C
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_attach, all12600Nodes_card]
  · intro ⟨q1, hq1⟩ ⟨q2, hq2⟩ heq
    have hproj := congrArg P3C.toProj3 heq
    simp only [P3C.toProj3_mk] at hproj
    have h1 : mkProj (Quotient.out q1 : C4) = q1 := Quotient.out_eq q1
    have h2 : mkProj (Quotient.out q2 : C4) = q2 := Quotient.out_eq q2
    rw [h1, h2] at hproj
    exact Subtype.ext hproj

lemma mem_all12600Nodes_P3C_iff (p : P3C) :
    p ∈ all12600Nodes_P3C ↔ p.toProj3 ∈ all12600Nodes := by
  classical
  unfold all12600Nodes_P3C
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨q, hq⟩, _, rfl⟩
    rw [P3C.toProj3_mk]
    have hq' : mkProj (Quotient.out q : C4) = q := Quotient.out_eq q
    rwa [hq']
  · intro hp
    refine ⟨⟨p.toProj3, hp⟩, Finset.mem_attach _ _, ?_⟩
    apply P3C.toProj3_injective
    simp only [P3C.toProj3_mk]
    exact Quotient.out_eq p.toProj3

/-- **True Projective Space Exactness Theorem (`Projectivization ℂ C4`)**:
    In true complex projective 3-space `ℙ³(ℂ) = (ℂ⁴ \ {0}) / ℂˣ`, `X₃₂` has exact singular locus
    of cardinality `12,600`, every singular point is a real conical `A₁` node, and there are zero
    other singularities in `ℙ³(ℂ)`. -/
theorem dotriacontic_P3C_exact_12600_A1_nodes :
    ∃ pts : Finset P3C,
      pts.card = 12600 ∧
      (∀ q ∈ pts, q.IsRealConicalA1Node) ∧
      (∀ q : P3C, q.IsProjSingular ↔ q ∈ pts) := by
  refine ⟨all12600Nodes_P3C, all12600Nodes_P3C_card, ?_, ?_⟩
  · intro q hq
    have hmem : q.toProj3 ∈ all12600Nodes := (mem_all12600Nodes_P3C_iff q).mp hq
    rw [← Projectivization.mk_rep q] at hmem ⊢
    exact all12600Nodes_isRealConicalA1Node _ hmem
  · intro q
    rw [mem_all12600Nodes_P3C_iff, ← Projectivization.mk_rep q]
    exact proj_singular_iff_mem_all12600Nodes q.rep

/-! ### Exact Rational `ℚ[u, v, w, t]` Model Theorem -/

/-- **Constructive `ℚ`-Rationalization Flagship Theorem**:
    The pulled-back polynomial `R32_poly(u, v, w, t) = S32(u + √5 v, u - √5 v, w, t)` lies
    strictly in `ℚ[u, v, w, t]` (`MvPolynomial (Fin 4) ℚ`), is homogeneous of exact degree `32`,
    and defines a projective surface in `ℙ³(ℂ)` whose complete singular locus consists of
    exactly `12,600` real conical `A₁` nodes and zero other singularities anywhere in `ℙ³(ℂ)`. -/
theorem dotriacontic_rational_Q_exact_12600_A1_nodes :
    R32_poly.IsHomogeneous 32 ∧
    R32_poly.totalDegree = 32 ∧
    (∀ y : C4, MvPolynomial.eval₂ (algebraMap ℚ ℂ) y R32_poly = R32 y) ∧
    ∃ pts : Finset P3C,
      pts.card = 12600 ∧
      (∀ q ∈ pts, q.IsRealConicalA1NodeR32) ∧
      (∀ q : P3C, q.IsProjSingularR32 ↔ q ∈ pts) := by
  refine ⟨R32_poly_isHomogeneous, R32_poly_totalDegree, R32_poly_eval_eq, ?_⟩
  classical
  refine ⟨all12600Nodes_P3C.image P3C.PhiEquiv.symm, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ P3C.PhiEquiv.symm.injective, all12600Nodes_P3C_card]
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rw [P3C.IsRealConicalA1NodeR32_iff, Equiv.apply_symm_apply]
    have hmem : p.toProj3 ∈ all12600Nodes := (mem_all12600Nodes_P3C_iff p).mp hp
    rw [← Projectivization.mk_rep p] at hmem ⊢
    exact all12600Nodes_isRealConicalA1Node _ hmem
  · intro q
    rw [P3C.IsProjSingularR32_iff]
    constructor
    · intro hsing
      have hmem : P3C.PhiEquiv q ∈ all12600Nodes_P3C := by
        rw [mem_all12600Nodes_P3C_iff, ← Projectivization.mk_rep (P3C.PhiEquiv q)]
        rw [← Projectivization.mk_rep (P3C.PhiEquiv q)] at hsing
        exact (proj_singular_iff_mem_all12600Nodes (P3C.PhiEquiv q).rep).mp hsing
      exact Finset.mem_image.mpr ⟨P3C.PhiEquiv q, hmem, Equiv.symm_apply_apply _ _⟩
    · intro hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      rw [Equiv.apply_symm_apply]
      have hmem : p.toProj3 ∈ all12600Nodes := (mem_all12600Nodes_P3C_iff p).mp hp
      rw [← Projectivization.mk_rep p] at hmem ⊢
      exact (proj_singular_iff_mem_all12600Nodes p.rep).mpr hmem

/-! ### Reducedness and Absolute Irreducibility over `ℂ` -/

/-- **Absolute Irreducibility of `S₃₂` over `ℂ`**:
    `S₃₂` cannot factor as `A · B` for non-constant homogeneous complex polynomials `A, B`. -/
theorem S32_irreducible_over_C
    (A B : MvPolynomial (Fin 4) ℂ) (dA dB : ℕ)
    (hA : A.IsHomogeneous dA) (hB : B.IsHomogeneous dB)
    (hdA : 1 ≤ dA) (hdB : 1 ≤ dB)
    (hfac : ∀ x : C4, S32 x = MvPolynomial.eval x A * MvPolynomial.eval x B) : False :=
  S32_irreducible_over_C_of_finite_sing
    (fun x hx => (proj_singular_iff_mem_all12600Nodes x).mp hx)
    A B dA dB hA hB hdA hdB hfac

/-- **Reducedness (Squarefreeness) of `S₃₂` over `ℂ`**:
    `S₃₂` has no repeated non-constant homogeneous factor `f² ∣ S₃₂` over `ℂ`. -/
theorem S32_squarefree_no_repeated_factor
    (f g : MvPolynomial (Fin 4) ℂ) (df dg : ℕ)
    (hf : f.IsHomogeneous df) (hg : g.IsHomogeneous dg) (hdf : 1 ≤ df)
    (hfac : ∀ x : C4, S32 x = (MvPolynomial.eval x f) ^ 2 * MvPolynomial.eval x g) : False :=
  S32_squarefree_of_finite_sing
    (fun x hx => (proj_singular_iff_mem_all12600Nodes x).mp hx)
    f g df dg hf hg hdf hfac

/-- Pullback of a multivariate complex polynomial along `Φ⁻¹`. -/
private noncomputable def compPhiInv (f : MvPolynomial (Fin 4) ℂ) : MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    ![MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 0 + MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 1,
      MvPolynomial.C (1 / (2 * ((Real.sqrt 5 : ℝ) : ℂ))) * MvPolynomial.X 0
        - MvPolynomial.C (1 / (2 * ((Real.sqrt 5 : ℝ) : ℂ))) * MvPolynomial.X 1,
      MvPolynomial.X 2,
      MvPolynomial.X 3] f

private lemma eval_compPhiInv (f : MvPolynomial (Fin 4) ℂ) (x : C4) :
    MvPolynomial.eval x (compPhiInv f) = MvPolynomial.eval (PhiInvC x) f := by
  unfold compPhiInv
  change (MvPolynomial.eval x) (MvPolynomial.eval₂ MvPolynomial.C _ f) = _
  rw [MvPolynomial.hom_eval₂]
  have hcomp : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id ℂ := by ext; simp
  rw [hcomp]
  unfold MvPolynomial.eval
  congr 1
  funext i; fin_cases i
  · simp [PhiInvC]; ring
  · simp [PhiInvC]; ring
  · simp [PhiInvC]
  · simp [PhiInvC]

private lemma compPhiInv_isHomogeneous {f : MvPolynomial (Fin 4) ℂ} {d : ℕ}
    (hf : f.IsHomogeneous d) : (compPhiInv f).IsHomogeneous d := by
  have hX : ∀ j : Fin 4, (MvPolynomial.X j : MvPolynomial (Fin 4) ℂ).IsHomogeneous 1 :=
    fun j => MvPolynomial.isHomogeneous_X ℂ j
  have hC : ∀ c : ℂ, (MvPolynomial.C c : MvPolynomial (Fin 4) ℂ).IsHomogeneous 0 :=
    fun c => MvPolynomial.isHomogeneous_C (Fin 4) c
  let vec : Fin 4 → MvPolynomial (Fin 4) ℂ :=
    ![MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 0 + MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 1,
      MvPolynomial.C (1 / (2 * ((Real.sqrt 5 : ℝ) : ℂ))) * MvPolynomial.X 0
        - MvPolynomial.C (1 / (2 * ((Real.sqrt 5 : ℝ) : ℂ))) * MvPolynomial.X 1,
      MvPolynomial.X 2,
      MvPolynomial.X 3]
  have hL : ∀ j : Fin 4, (vec j).IsHomogeneous 1 := fun j => by
    fin_cases j
    · dsimp [vec]
      have t0 : (MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 0 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 1 := by
        simpa only [zero_add] using (hC _).mul (hX 0)
      have t1 : (MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 1 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 1 := by
        simpa only [zero_add] using (hC _).mul (hX 1)
      exact t0.add t1
    · dsimp [vec]
      have t0 : (MvPolynomial.C (1 / (2 * ((Real.sqrt 5 : ℝ) : ℂ))) * MvPolynomial.X 0 :
          MvPolynomial (Fin 4) ℂ).IsHomogeneous 1 := by
        simpa only [zero_add] using (hC _).mul (hX 0)
      have t1 : (MvPolynomial.C (1 / (2 * ((Real.sqrt 5 : ℝ) : ℂ))) * MvPolynomial.X 1 :
          MvPolynomial (Fin 4) ℂ).IsHomogeneous 1 := by
        simpa only [zero_add] using (hC _).mul (hX 1)
      exact t0.sub t1
    · exact hX 2
    · exact hX 3
  unfold compPhiInv
  change (MvPolynomial.eval₂Hom MvPolynomial.C vec f).IsHomogeneous d
  rw [f.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum f.support _ d fun m hm => ?_
  have hdeg : m 0 + m 1 + m 2 + m 3 = d := by
    have := hf (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_four] using this
  simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]
  have hp0 : (vec 0 ^ m 0).IsHomogeneous (1 * m 0) := (hL 0).pow (m 0)
  have hp1 : (vec 1 ^ m 1).IsHomogeneous (1 * m 1) := (hL 1).pow (m 1)
  have hp2 : (vec 2 ^ m 2).IsHomogeneous (1 * m 2) := (hL 2).pow (m 2)
  have hp3 : (vec 3 ^ m 3).IsHomogeneous (1 * m 3) := (hL 3).pow (m 3)
  have hall := ((((hC (f.coeff m)).mul hp0).mul hp1).mul hp2).mul hp3
  have heq : 0 + 1 * m 0 + 1 * m 1 + 1 * m 2 + 1 * m 3 = d := by omega
  rw [heq] at hall
  simpa only [mul_assoc] using hall

/-- **Absolute Irreducibility of the Rational Model `R32_poly ∈ ℚ[u, v, w, t]` over `ℂ`**. -/
theorem R32_poly_irreducible_over_C
    (A B : MvPolynomial (Fin 4) ℂ) (dA dB : ℕ)
    (hA : A.IsHomogeneous dA) (hB : B.IsHomogeneous dB)
    (hdA : 1 ≤ dA) (hdB : 1 ≤ dB)
    (hfac : ∀ y : C4, MvPolynomial.eval₂ (algebraMap ℚ ℂ) y R32_poly =
      MvPolynomial.eval y A * MvPolynomial.eval y B) : False :=
  S32_irreducible_over_C (compPhiInv A) (compPhiInv B) dA dB
    (compPhiInv_isHomogeneous hA) (compPhiInv_isHomogeneous hB) hdA hdB fun x => by
    rw [eval_compPhiInv, eval_compPhiInv, ← hfac (PhiInvC x), R32_poly_eval_eq, PhiC_PhiInvC]

/-- **Reducedness (Squarefreeness) of the Rational Model `R32_poly ∈ ℚ[u, v, w, t]` over `ℂ`**. -/
theorem R32_poly_squarefree
    (f g : MvPolynomial (Fin 4) ℂ) (df dg : ℕ)
    (hf : f.IsHomogeneous df) (hg : g.IsHomogeneous dg) (hdf : 1 ≤ df)
    (hfac : ∀ y : C4, MvPolynomial.eval₂ (algebraMap ℚ ℂ) y R32_poly =
      (MvPolynomial.eval y f) ^ 2 * MvPolynomial.eval y g) : False :=
  R32_poly_irreducible_over_C f (f * g) df (df + dg) hf (hf.mul hg) hdf (by omega)
    fun y => by rw [hfac y, map_mul]; ring

end Dotriacontic12600
