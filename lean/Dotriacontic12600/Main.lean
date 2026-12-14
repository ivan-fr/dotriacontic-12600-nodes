import Dotriacontic12600.H4Jacobian
import Dotriacontic12600.H3Cases

/-!
# Main Theorems: Exact 12,600 Real Conical Ordinary Double Points on the `H₄`-Symmetric Dotriacontic `X₃₂`

This module assembles:
1. `all12600Nodes = orbit_p1 ∪ orbit_p2 ∪ orbit_q1 ∪ orbit_q2 ∪ orbit_q3`
   (`3,600 + 3,600 + 1,800 + 1,800 + 1,800 = 12,600` pairwise projectively distinct real
   conical `A₁` nodes in `ℙ³(ℝ) ⊂ ℙ³(ℂ)`).
2. `proj_singular_iff_mem_all12600Nodes`: global completeness over all of `ℙ³(ℂ)` — a point
   `x ∈ ℂ⁴` is a projective singularity of `S₃₂` if and only if `[x] ∈ all12600Nodes`.
3. `dotriacontic_exact_12600_A1_nodes`: the combined flagship theorem certifying exact cardinality
   `12,600`, real conical `A₁` type at every node, and zero other singularities anywhere in `ℙ³(ℂ)`.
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

end Dotriacontic12600
