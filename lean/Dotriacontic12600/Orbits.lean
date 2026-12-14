import Dotriacontic12600.H3Poly
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-!
# The Five `2I × 2I`-Orbits: `3,600 + 3,600 + 1,800 + 1,800 + 1,800 = 12,600` Real Conical `A₁` Nodes

This module constructs and certifies all five nodal orbits of the `H₄`-symmetric degree-32
dotriacontic surface `X₃₂ = {S₃₂ = 0} ⊂ ℙ³(ℂ)`:
1. **Orbit `p1`** (`p1 = (10, 3 + √5, 3 - √5, 0) ∈ ℤ[√5]⁴`, `I2 = 128`): **3,600** real conical `A₁` nodes.
2. **Orbit `p2`** (`p2 = (2, √14, √14, 0) ∈ ℤ[√5, √14]⁴`, `I2 = 32`): **3,600** real conical `A₁` nodes.
3. **Orbits `q1, q2, q3`** on `{x₃ = x₄ = 0}`:
   - `q1 = (1, √(11 + 4√5), 0, 0)` (`z₁ = (17 - 5√5)/128`): **1,800** real conical `A₁` nodes,
   - `q2 = (1, √7, 0, 0)` (`z₂ = 7/64`): **1,800** real conical `A₁` nodes,
   - `q3 = (1, √(11 - 4√5), 0, 0)` (`z₃ = (17 + 5√5)/128`): **1,800** real conical `A₁` nodes.
4. **Exact Pairwise Disjointness & Total Count:**
   all 5 orbits have pairwise distinct `2I × 2I`-invariant ratios `P12 / I2^6 ∈ ℚ(√5)`,
   giving `all12600Nodes.card = 12600`.
-/

namespace Dotriacontic12600

set_option maxRecDepth 8192

open Complex Matrix BigOperators

/-! ### 1. General `H₃`-chain-rule real conical `A₁` node theorem for face-interior orbits -/

def embed3R (x : Fin 3 → ℝ) : R4
  | 0 => x 0
  | 1 => x 1
  | 2 => x 2
  | 3 => 0

lemma toC4_embed3R (x : Fin 3 → ℝ) :
    toC4 (embed3R x) = embed3 (fun j => (x j : ℂ)) := by
  ext i; fin_cases i <;> simp [toC4, embed3R, embed3]

noncomputable def R15_R (i : Fin 15) : Fin 3 → ℝ :=
  fun j => V60_R (R15_idx i) ⟨j.val, by omega⟩

def qdot3R (r x : Fin 3 → ℝ) : ℝ := r 0 * x 0 + r 1 * x 1 + r 2 * x 2

lemma qdot3R_toC (i : Fin 15) (x : Fin 3 → ℝ) :
    ((qdot3R (R15_R i) x : ℝ) : ℂ) = qdot3 (R15_C i) (fun j => (x j : ℂ)) := by
  unfold qdot3R qdot3 R15_R R15_C V60_R V60_C Q4Z5.toC4 toC4
  push_cast; rfl

noncomputable def J_H3_matR (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ
  | 0, j => 2 * x j
  | 1, j => 6 * ∑ i : Fin 15, (qdot3R (R15_R i) x) ^ 5 * R15_R i j
  | 2, j => 10 * ∑ i : Fin 15, (qdot3R (R15_R i) x) ^ 9 * R15_R i j

lemma J_H3_matR_toC (x : Fin 3 → ℝ) (a j : Fin 3) :
    ((J_H3_matR x a j : ℝ) : ℂ) = J_H3_mat (fun l => (x l : ℂ)) a j := by
  fin_cases a
  · simp [J_H3_matR, J_H3_mat, J2_3_d]
  · simp only [J_H3_matR, J_H3_mat, J6_3_d, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum,
      Complex.ofReal_pow, qdot3R_toC]
    rfl
  · simp only [J_H3_matR, J_H3_mat, J10_3_d, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum,
      Complex.ofReal_pow, qdot3R_toC]
    rfl

lemma J_H3_matR_det_toC (x : Fin 3 → ℝ) :
    (((J_H3_matR x).det : ℝ) : ℂ) = (J_H3_mat (fun l => (x l : ℂ))).det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  push_cast
  simp only [J_H3_matR_toC]

/-- Unified real conical `A₁` node certificate for face-interior orbits on `{x₄ = 0}`. -/
lemma face_interior_isRealConicalA1Node (xR : Fin 3 → ℝ)
    (hJ2_ne : J2_3 (fun j => (xR j : ℂ)) ≠ 0)
    (hS : S32_H3 (J2_3 (fun j => (xR j : ℂ))) (J6_3 (fun j => (xR j : ℂ))) (J10_3 (fun j => (xR j : ℂ))) = 0)
    (hd2 : S32_H3_d2 (J2_3 (fun j => (xR j : ℂ))) (J6_3 (fun j => (xR j : ℂ))) (J10_3 (fun j => (xR j : ℂ))) = 0)
    (hd6 : S32_H3_d6 (J2_3 (fun j => (xR j : ℂ))) (J6_3 (fun j => (xR j : ℂ))) (J10_3 (fun j => (xR j : ℂ))) = 0)
    (hd10 : S32_H3_d10 (J2_3 (fun j => (xR j : ℂ))) (J6_3 (fun j => (xR j : ℂ))) (J10_3 (fun j => (xR j : ℂ))) = 0)
    (hdetJ : (J_H3_mat (fun j => (xR j : ℂ))).det ≠ 0)
    (h11R h12R h22R t30R : ℝ)
    (hh11 : S32_H3_d66 (J2_3 (fun j => (xR j : ℂ))) (J6_3 (fun j => (xR j : ℂ))) (J10_3 (fun j => (xR j : ℂ))) = (h11R : ℂ))
    (hh12 : S32_H3_d610 (J2_3 (fun j => (xR j : ℂ))) (J6_3 (fun j => (xR j : ℂ))) (J10_3 (fun j => (xR j : ℂ))) = (h12R : ℂ))
    (hh22 : S32_H3_d1010 (J2_3 (fun j => (xR j : ℂ))) (J6_3 (fun j => (xR j : ℂ))) (J10_3 (fun j => (xR j : ℂ))) = (h22R : ℂ))
    (ht30 : T30_H3 (J2_3 (fun j => (xR j : ℂ))) (J6_3 (fun j => (xR j : ℂ))) (J10_3 (fun j => (xR j : ℂ))) = (t30R : ℂ))
    (hdet2 : h11R * h22R - h12R ^ 2 ≠ 0)
    (ht30_ne : t30R ≠ 0)
    (hsig : (h11R > 0 ∧ h11R * (h11R * h22R - h12R ^ 2) < 0 ∧ t30R < 0) ∨
            (h11R < 0 ∧ h11R * (h11R * h22R - h12R ^ 2) < 0 ∧ t30R > 0)) :
    IsRealConicalA1Node (embed3 (fun j => (xR j : ℂ))) := by
  let xC : C3 := fun j => (xR j : ℂ)
  let pC : C4 := embed3 xC
  let H : Matrix (Fin 3) (Fin 3) ℂ := H_S32_H3 (J2_3 xC) (J6_3 xC) (J10_3 xC)
  have hpC_ne : pC ≠ 0 := by
    intro h0; apply hJ2_ne
    have h0' : xC 0 = 0 := congrFun h0 0
    have h1' : xC 1 = 0 := congrFun h0 1
    have h2' : xC 2 = 0 := congrFun h0 2
    change xC 0 ^ 2 + xC 1 ^ 2 + xC 2 ^ 2 = 0
    rw [h0', h1', h2']; ring
  have hsing : IsProjSingular pC := by
    refine ⟨hpC_ne, ?_, ?_⟩
    · rw [S32_embed3]; exact hS
    · intro j; fin_cases j
      · have h := S32_d_embed3 xC 0; rw [hd2, hd6, hd10] at h; simpa [pC] using h
      · have h := S32_d_embed3 xC 1; rw [hd2, hd6, hd10] at h; simpa [pC] using h
      · have h := S32_d_embed3 xC 2; rw [hd2, hd6, hd10] at h; simpa [pC] using h
      · exact S32_d_3_zero_of_x3_zero (x := pC) rfl
  have hH_block : ∀ j l : Fin 3,
      S32_dd ⟨j.val, by omega⟩ ⟨l.val, by omega⟩ pC =
        ((J_H3_mat xC)ᵀ * H * J_H3_mat xC) j l := fun j l => by
    rw [S32_dd_parallel_of_crit hd2 hd6 hd10 j l]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    ring
  have hA1 : IsA1Node pC := by
    refine ⟨hsing, fun w hw => ?_⟩
    have hw3 : w 3 = 0 := by
      have h3 := congrFun hw 3
      simp only [Matrix.mulVec, dotProduct, Hess4, Fin.sum_univ_four, Pi.zero_apply] at h3
      have h30 : S32_dd 3 0 pC = 0 := by rw [S32_dd_symm]; exact S32_dd_j3_zero_of_x3_zero rfl 0 (by decide)
      have h31 : S32_dd 3 1 pC = 0 := by rw [S32_dd_symm]; exact S32_dd_j3_zero_of_x3_zero rfl 1 (by decide)
      have h32 : S32_dd 3 2 pC = 0 := by rw [S32_dd_symm]; exact S32_dd_j3_zero_of_x3_zero rfl 2 (by decide)
      have h33 : S32_dd 3 3 pC = (t30R : ℂ) := by rw [S32_dd_33_embed3]; exact ht30
      rw [h30, h31, h32, h33] at h3
      have hne : (t30R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht30_ne
      exact (mul_eq_zero.mp (by linear_combination h3)).resolve_left hne
    let w3 : C3 := fun j => w ⟨j.val, by omega⟩
    have hker_mat : ∀ v : C3, (∀ j : Fin 3, ∑ l : Fin 3, S32_dd ⟨j.val, by omega⟩ ⟨l.val, by omega⟩ pC * v l = 0) →
        H.mulVec ((J_H3_mat xC).mulVec v) = 0 := by
      intro v hv
      have hM : ((J_H3_mat xC)ᵀ * H * J_H3_mat xC).mulVec v = 0 := by
        ext j
        change ∑ l : Fin 3, ((J_H3_mat xC)ᵀ * H * J_H3_mat xC) j l * v l = 0
        simp_rw [← hH_block j]; exact hv j
      have hdetT : (J_H3_mat xC)ᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hdetJ
      have hinvT := isUnit_iff_ne_zero.mpr hdetT
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hM
      have h1 := congrArg ((J_H3_mat xC)ᵀ)⁻¹.mulVec hM
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hinvT, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    have hHw : H.mulVec ((J_H3_mat xC).mulVec w3) = 0 := hker_mat w3 fun j => by
      have hj := congrFun hw ⟨j.val, by omega⟩
      simp only [Matrix.mulVec, dotProduct, Hess4, Fin.sum_univ_four, Pi.zero_apply, hw3, mul_zero, add_zero] at hj
      simpa [Fin.sum_univ_three, w3] using hj
    have hHx : H.mulVec ((J_H3_mat xC).mulVec xC) = 0 := hker_mat xC fun j => by
      have hj := euler_S32_dd ⟨j.val, by omega⟩ pC
      rw [hsing.2.2 ⟨j.val, by omega⟩, mul_zero] at hj
      simp only [Fin.sum_univ_four] at hj
      have hp3 : pC 3 = 0 := rfl
      rw [hp3, mul_zero, add_zero] at hj
      simpa [Fin.sum_univ_three, pC, embed3] using hj
    have hJx0 : (J_H3_mat xC).mulVec xC 0 = 2 * J2_3 xC := by
      simp [Matrix.mulVec, dotProduct, J_H3_mat, J2_3_d, J2_3, Fin.sum_univ_three]; ring
    have hJx0_ne : (J_H3_mat xC).mulVec xC 0 ≠ 0 := by rw [hJx0]; exact mul_ne_zero (by norm_num) hJ2_ne
    set c : ℂ := (J_H3_mat xC).mulVec w3 0 / (J_H3_mat xC).mulVec xC 0
    let u : C3 := fun a => (J_H3_mat xC).mulVec w3 a - c * (J_H3_mat xC).mulVec xC a
    have hu0 : u 0 = 0 := by simp [u, c, div_mul_cancel₀ _ hJx0_ne]
    have hHu : H.mulVec u = 0 := by
      ext a
      have ha1 : ∑ b : Fin 3, H a b * (J_H3_mat xC).mulVec w3 b = 0 := congrFun hHw a
      have ha2 : ∑ b : Fin 3, H a b * (J_H3_mat xC).mulVec xC b = 0 := congrFun hHx a
      change ∑ b : Fin 3, H a b * u b = 0
      simp only [Fin.sum_univ_three] at ha1 ha2 ⊢
      dsimp only [u]; linear_combination ha1 - c * ha2
    have hHu1 : (h11R : ℂ) * u 1 + (h12R : ℂ) * u 2 = 0 := by
      have h : ∑ b : Fin 3, H 1 b * u b = 0 := congrFun hHu 1
      simp only [Fin.sum_univ_three, hu0, mul_zero, zero_add] at h
      change S32_H3_d66 (J2_3 xC) (J6_3 xC) (J10_3 xC) * u 1 +
             S32_H3_d610 (J2_3 xC) (J6_3 xC) (J10_3 xC) * u 2 = 0 at h
      rw [hh11, hh12] at h; exact h
    have hHu2 : (h12R : ℂ) * u 1 + (h22R : ℂ) * u 2 = 0 := by
      have h : ∑ b : Fin 3, H 2 b * u b = 0 := congrFun hHu 2
      simp only [Fin.sum_univ_three, hu0, mul_zero, zero_add] at h
      change S32_H3_d610 (J2_3 xC) (J6_3 xC) (J10_3 xC) * u 1 +
             S32_H3_d1010 (J2_3 xC) (J6_3 xC) (J10_3 xC) * u 2 = 0 at h
      rw [hh12, hh22] at h; exact h
    have hdet2C : (h11R : ℂ) * (h22R : ℂ) - (h12R : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hdet2
    have hu1 : u 1 = 0 := by
      have hmul : ((h11R : ℂ) * (h22R : ℂ) - (h12R : ℂ) ^ 2) * u 1 = 0 := by
        linear_combination (h22R : ℂ) * hHu1 - (h12R : ℂ) * hHu2
      exact (mul_eq_zero.mp hmul).resolve_left hdet2C
    have hu2 : u 2 = 0 := by
      have hmul : ((h11R : ℂ) * (h22R : ℂ) - (h12R : ℂ) ^ 2) * u 2 = 0 := by
        linear_combination -(h12R : ℂ) * hHu1 + (h11R : ℂ) * hHu2
      exact (mul_eq_zero.mp hmul).resolve_left hdet2C
    have hu_zero : u = 0 := by
      ext a; fin_cases a
      · exact hu0
      · exact hu1
      · exact hu2
    have hdiff : (J_H3_mat xC).mulVec (fun j => w3 j - c * xC j) = 0 := by
      ext a
      have ha := congrFun hu_zero a
      simp only [u, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply] at ha ⊢
      linear_combination ha
    have hinvJ := isUnit_iff_ne_zero.mpr hdetJ
    have hdiff0 := congrArg (J_H3_mat xC)⁻¹.mulVec hdiff
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hinvJ, Matrix.one_mulVec, Matrix.mulVec_zero] at hdiff0
    refine ⟨c, fun i => ?_⟩
    fin_cases i
    · exact sub_eq_zero.mp (congrFun hdiff0 0)
    · exact sub_eq_zero.mp (congrFun hdiff0 1)
    · exact sub_eq_zero.mp (congrFun hdiff0 2)
    · change w 3 = c * 0; rw [hw3, mul_zero]
  have hdetJR : (J_H3_matR xR).det ≠ 0 := by
    intro h0; apply hdetJ; rw [← J_H3_matR_det_toC, h0, Complex.ofReal_zero]
  have hinvJR := isUnit_iff_ne_zero.mpr hdetJR
  let wA : Fin 3 → ℝ := ![0, 1, 0]
  let wB : Fin 3 → ℝ := ![0, -h12R, h11R]
  let vA : R4 := embed3R ((J_H3_matR xR)⁻¹.mulVec wA)
  let vB : R4 := embed3R ((J_H3_matR xR)⁻¹.mulVec wB)
  let vE : R4 := ![0, 0, 0, 1]
  have hbilin_par : ∀ a b : Fin 3 → ℝ,
      hessBilinR (embed3R xR) (embed3R ((J_H3_matR xR)⁻¹.mulVec a)) (embed3R ((J_H3_matR xR)⁻¹.mulVec b)) =
        (∑ r : Fin 3, ∑ s : Fin 3, (a r : ℂ) * H_S32_H3 (J2_3 xC) (J6_3 xC) (J10_3 xC) r s * (b s : ℂ)).re := by
    intro a b
    unfold hessBilinR; rw [toC4_embed3R]; apply congrArg Complex.re
    let va : Fin 3 → ℝ := (J_H3_matR xR)⁻¹.mulVec a
    let vb : Fin 3 → ℝ := (J_H3_matR xR)⁻¹.mulVec b
    have hva : ∀ r : Fin 3, ∑ j : Fin 3, J_H3_mat xC r j * (va j : ℂ) = (a r : ℂ) := fun r => by
      have h1 : (J_H3_matR xR).mulVec va = a := by
        simp only [va, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hinvJR, Matrix.one_mulVec]
      have h2 := congrArg (fun t : ℝ => (t : ℂ)) (congrFun h1 r)
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Complex.ofReal_add, Complex.ofReal_mul,
        J_H3_matR_toC] at h2
      simpa [Fin.sum_univ_three] using h2
    have hvb : ∀ s : Fin 3, ∑ l : Fin 3, J_H3_mat xC s l * (vb l : ℂ) = (b s : ℂ) := fun s => by
      have h1 : (J_H3_matR xR).mulVec vb = b := by
        simp only [vb, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hinvJR, Matrix.one_mulVec]
      have h2 := congrArg (fun t : ℝ => (t : ℂ)) (congrFun h1 s)
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Complex.ofReal_add, Complex.ofReal_mul,
        J_H3_matR_toC] at h2
      simpa [Fin.sum_univ_three] using h2
    have hsum4 : (∑ i : Fin 4, ∑ j : Fin 4, (embed3R va i : ℂ) * S32_dd i j (embed3 xC) * (embed3R vb j : ℂ)) =
        ∑ i : Fin 3, ∑ j : Fin 3, (va i : ℂ) * S32_dd ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (embed3 xC) * (vb j : ℂ) := by
      simp [Fin.sum_univ_four, Fin.sum_univ_three, embed3R]
    change (∑ i : Fin 4, ∑ j : Fin 4, (embed3R va i : ℂ) * S32_dd i j (embed3 xC) * (embed3R vb j : ℂ)) = _
    rw [hsum4]
    have hdd_eq : ∀ i j : Fin 3,
        S32_dd ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (embed3 xC) =
          ∑ r : Fin 3, ∑ s : Fin 3, J_H3_mat xC r i * H_S32_H3 (J2_3 xC) (J6_3 xC) (J10_3 xC) r s * J_H3_mat xC s j :=
      fun i j => S32_dd_parallel_of_crit hd2 hd6 hd10 i j
    simp_rw [hdd_eq]
    have hrearr :
        (∑ i : Fin 3, ∑ j : Fin 3, (va i : ℂ) *
          (∑ r : Fin 3, ∑ s : Fin 3, J_H3_mat xC r i * H_S32_H3 (J2_3 xC) (J6_3 xC) (J10_3 xC) r s * J_H3_mat xC s j) * (vb j : ℂ)) =
        ∑ r : Fin 3, ∑ s : Fin 3,
          (∑ i : Fin 3, J_H3_mat xC r i * (va i : ℂ)) * H_S32_H3 (J2_3 xC) (J6_3 xC) (J10_3 xC) r s * (∑ j : Fin 3, J_H3_mat xC s j * (vb j : ℂ)) := by
      simp only [Fin.sum_univ_three]; ring
    rw [hrearr]; simp_rw [hva, hvb]
  have hAA : hessBilinR (embed3R xR) vA vA = h11R := by
    have h := hbilin_par wA wA
    simp only [Fin.sum_univ_three, wA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons,
      Complex.ofReal_zero, Complex.ofReal_one, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one] at h
    dsimp only [H_S32_H3] at h
    rw [hh11, Complex.ofReal_re] at h
    exact h
  have hBB : hessBilinR (embed3R xR) vB vB = h11R * (h11R * h22R - h12R ^ 2) := by
    have h := hbilin_par wB wB
    simp only [Fin.sum_univ_three, wB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons,
      Complex.ofReal_zero, Complex.ofReal_neg, zero_mul, mul_zero, zero_add] at h
    dsimp only [H_S32_H3] at h
    rw [hh11, hh12, hh22] at h
    have hcalc : (-(h12R : ℂ)) * (h11R : ℂ) * (-(h12R : ℂ))
      + (-(h12R : ℂ)) * (h12R : ℂ) * (h11R : ℂ)
      + ((h11R : ℂ) * (h12R : ℂ) * (-(h12R : ℂ))
      + (h11R : ℂ) * (h22R : ℂ) * (h11R : ℂ)) = ((h11R * (h11R * h22R - h12R ^ 2) : ℝ) : ℂ) := by push_cast; ring
    rw [hcalc, Complex.ofReal_re] at h
    exact h
  have hAB : hessBilinR (embed3R xR) vA vB = 0 := by
    have h := hbilin_par wA wB
    simp only [Fin.sum_univ_three, wA, wB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons,
      Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg, zero_mul, mul_zero, zero_add, add_zero, one_mul] at h
    dsimp only [H_S32_H3] at h
    rw [hh11, hh12] at h
    have hcalc : (h11R : ℂ) * -(h12R : ℂ) + (h12R : ℂ) * (h11R : ℂ) = 0 := by ring
    rw [hcalc, Complex.zero_re] at h
    exact h
  have hEE : hessBilinR (embed3R xR) vE vE = t30R := by
    unfold hessBilinR; rw [toC4_embed3R]
    simp [Fin.sum_univ_four, vE, S32_dd_33_embed3, ht30, Complex.ofReal_re]
  have hAE : hessBilinR (embed3R xR) vA vE = 0 := by
    unfold hessBilinR; rw [toC4_embed3R]
    have h0 : S32_dd 0 3 (embed3 fun j => (xR j : ℂ)) = 0 := S32_dd_j3_zero_of_x3_zero rfl 0 (by decide)
    have h1 : S32_dd 1 3 (embed3 fun j => (xR j : ℂ)) = 0 := S32_dd_j3_zero_of_x3_zero rfl 1 (by decide)
    have h2 : S32_dd 2 3 (embed3 fun j => (xR j : ℂ)) = 0 := S32_dd_j3_zero_of_x3_zero rfl 2 (by decide)
    simp [Fin.sum_univ_four, vA, vE, embed3R, h0, h1, h2]
  have hBE : hessBilinR (embed3R xR) vB vE = 0 := by
    unfold hessBilinR; rw [toC4_embed3R]
    have h0 : S32_dd 0 3 (embed3 fun j => (xR j : ℂ)) = 0 := S32_dd_j3_zero_of_x3_zero rfl 0 (by decide)
    have h1 : S32_dd 1 3 (embed3 fun j => (xR j : ℂ)) = 0 := S32_dd_j3_zero_of_x3_zero rfl 1 (by decide)
    have h2 : S32_dd 2 3 (embed3 fun j => (xR j : ℂ)) = 0 := S32_dd_j3_zero_of_x3_zero rfl 2 (by decide)
    simp [Fin.sum_univ_four, vB, vE, embed3R, h0, h1, h2]
  have hsym : ∀ a b : R4, hessBilinR (embed3R xR) a b = hessBilinR (embed3R xR) b a := fun a b => by
    unfold hessBilinR; apply congrArg Complex.re
    simp only [Fin.sum_univ_four, S32_dd_symm]; ring
  have hBA : hessBilinR (embed3R xR) vB vA = 0 := by rw [hsym]; exact hAB
  have hEA : hessBilinR (embed3R xR) vE vA = 0 := by rw [hsym]; exact hAE
  refine ⟨hA1, embed3R xR, by rw [toC4_embed3R]; exact ProjEq.refl pC, ?_⟩
  rcases hsig with ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩
  · exact ⟨vB, vE, vA, by rw [hBB]; exact hq, by rw [hEE]; exact hr, by rw [hAA]; exact hp, hBE, hBA, hEA⟩
  · exact ⟨vA, vB, vE, by rw [hAA]; exact hp, by rw [hBB]; exact hq, by rw [hEE]; exact hr, hAB, hAE, hBE⟩

/-! ### 2. Orbit `p1 = (10, 3 + √5, 3 - √5, 0)` (3,600 real conical `A₁` nodes) -/

noncomputable def p1_3R : Fin 3 → ℝ
  | 0 => 10
  | 1 => 3 + Real.sqrt 5
  | 2 => 3 - Real.sqrt 5

noncomputable def p1R : R4 := embed3R p1_3R
noncomputable def p1_3C : C3 := fun j => (p1_3R j : ℂ)
noncomputable def p1C : C4 := embed3 p1_3C

lemma p1_3C_val (j : Fin 3) : p1_3C j = match j with | 0 => 10 | 1 => 3 + s5C | 2 => 3 - s5C := by
  fin_cases j <;> simp [p1_3C, p1_3R, s5C]

lemma p1C_val (i : Fin 4) : p1C i = match i with | 0 => 10 | 1 => 3 + s5C | 2 => 3 - s5C | 3 => 0 := by
  fin_cases i <;> simp [p1C, embed3, p1_3C_val]

lemma J2_p1 : J2_3 p1_3C = 128 := by
  unfold J2_3; simp only [p1_3C_val]; linear_combination 2 * s5C_sq

lemma I2_p1 : I2 p1C = 128 := by unfold p1C; rw [I2_embed3, J2_p1]

lemma J6_p1 : J6_3 p1_3C = 4629760 := by
  rw [J6_3_eq_uvw]; unfold J6_uvw; simp only [p1_3C_val]
  linear_combination ((355 / 16 : ℂ) * s5C ^ 4 + (18175 / 8 : ℂ) * s5C ^ 2 + (3513295 / 16 : ℂ)) * s5C_sq

lemma J10_p1 : J10_3 p1_3C = 52038860800 := by
  rw [J10_3_eq_uvw]; unfold J10_uvw; simp only [p1_3C_val]
  linear_combination ((6115 / 64 : ℂ) * s5C ^ 8 + (11135 : ℂ) * s5C ^ 6 + (25714775 / 32 : ℂ) * s5C ^ 4 + (883456915 / 8 : ℂ) * s5C ^ 2 + (261227044375 / 64 : ℂ)) * s5C_sq

lemma P12_p1 : P12 p1C = (8500933754880) := by
  unfold p1C; rw [P12_embed3, J2_p1, J6_p1, J10_p1]; unfold P12_H3; norm_num

private def p1_dot_R15 (i : Fin 15) : Z5 :=
  let w := V60_Z5 (R15_idx i)
  Z5.smul 10 w.c0 + w.c1 * ⟨3, 1⟩ + w.c2 * ⟨3, -1⟩

private lemma p1_dot_R15_ne_zero (i : Fin 15) : p1_dot_R15 i ≠ 0 := by revert i; decide

private lemma p1_dot_R15_toC (i : Fin 15) : (p1_dot_R15 i).toC / 4 = qdot3 (R15_C i) p1_3C := by
  unfold p1_dot_R15 qdot3 R15_C V60_C
  simp only [p1_3C_val, Q4Z5.toC4_eq, Q4Z5.coord, Z5.toC_add, Z5.toC_mul, Z5.toC_smul]
  simp only [Z5.toC, Z5.toR, s5C]; push_cast; ring

lemma J_H3_det_p1_ne_zero : (J_H3_mat p1_3C).det ≠ 0 := by
  intro h0
  obtain ⟨i, hi⟩ := det_J_H3_eq_zero_imp_mirror h0
  rw [← p1_dot_R15_toC i] at hi
  exact p1_dot_R15_ne_zero i ((Z5.toC_eq_zero_iff _).mp (by linear_combination 4 * hi))

theorem p1_isRealConicalA1Node : IsRealConicalA1Node p1C := by
  apply face_interior_isRealConicalA1Node p1_3R
  · change J2_3 p1_3C ≠ 0; rw [J2_p1]; norm_num
  · change S32_H3 (J2_3 p1_3C) (J6_3 p1_3C) (J10_3 p1_3C) = 0
    rw [J2_p1, J6_p1, J10_p1]; unfold S32_H3 P30_H3 P20_H3 P12_H3 a0_val a1_val a2_val a3_val a4_val; norm_num
  · change S32_H3_d2 (J2_3 p1_3C) (J6_3 p1_3C) (J10_3 p1_3C) = 0
    rw [J2_p1, J6_p1, J10_p1]
    unfold S32_H3_d2 P30_H3 P20_H3 P12_H3 P30_H3_d2 P20_H3_d2 P12_H3_d2 a0_val a1_val a2_val a3_val a4_val; norm_num
  · change S32_H3_d6 (J2_3 p1_3C) (J6_3 p1_3C) (J10_3 p1_3C) = 0
    rw [J2_p1, J6_p1, J10_p1]
    unfold S32_H3_d6 P20_H3 P12_H3 P30_H3_d6 P20_H3_d6 P12_H3_d6 a0_val a1_val a2_val a3_val; norm_num
  · change S32_H3_d10 (J2_3 p1_3C) (J6_3 p1_3C) (J10_3 p1_3C) = 0
    rw [J2_p1, J6_p1, J10_p1]
    unfold S32_H3_d10 P20_H3 P12_H3 P30_H3_d10 P20_H3_d10 P12_H3_d10 a0_val a1_val a2_val a3_val; norm_num
  · exact J_H3_det_p1_ne_zero
  · show S32_H3_d66 (J2_3 p1_3C) (J6_3 p1_3C) (J10_3 p1_3C) = (((6482375444866793472 / 5) : ℝ) : ℂ)
    rw [J2_p1, J6_p1, J10_p1]; unfold S32_H3_d66; push_cast; norm_num
  · show S32_H3_d610 (J2_3 p1_3C) (J6_3 p1_3C) (J10_3 p1_3C) = (((-176198378323968 / 5) : ℝ) : ℂ)
    rw [J2_p1, J6_p1, J10_p1]; unfold S32_H3_d610; push_cast; norm_num
  · show S32_H3_d1010 (J2_3 p1_3C) (J6_3 p1_3C) (J10_3 p1_3C) = (((4723310592 / 5) : ℝ) : ℂ)
    rw [J2_p1, J6_p1, J10_p1]; unfold S32_H3_d1010; push_cast; norm_num
  · show T30_H3 (J2_3 p1_3C) (J6_3 p1_3C) (J10_3 p1_3C) = (((-53396094397617222451200000) : ℝ) : ℂ)
    rw [J2_p1, J6_p1, J10_p1]
    unfold T30_H3 P30_H3 P20_H3 P12_H3 Q10_H3 Q18_H3 Q28_H3 a0_val a1_val a2_val a3_val a4_val; push_cast; norm_num
  · norm_num
  · norm_num
  · left; norm_num

/-! ### 3. Orbit `p2 = (2, √14, √14, 0)` (3,600 real conical `A₁` nodes) -/

noncomputable def s14C : ℂ := (Real.sqrt 14 : ℂ)
lemma s14C_sq : s14C ^ 2 = 14 := Z5_14.sqrt14_sq_C

noncomputable def p2_3R : Fin 3 → ℝ
  | 0 => 2
  | 1 => Real.sqrt 14
  | 2 => Real.sqrt 14

noncomputable def p2R : R4 := embed3R p2_3R
noncomputable def p2_3C : C3 := fun j => (p2_3R j : ℂ)
noncomputable def p2C : C4 := embed3 p2_3C

lemma p2_3C_val (j : Fin 3) : p2_3C j = match j with | 0 => 2 | 1 => s14C | 2 => s14C := by
  fin_cases j <;> simp [p2_3C, p2_3R, s14C]

lemma p2C_val (i : Fin 4) : p2C i = match i with | 0 => 2 | 1 => s14C | 2 => s14C | 3 => 0 := by
  fin_cases i <;> simp [p2C, embed3, p2_3C_val]

lemma J2_p2 : J2_3 p2_3C = 32 := by
  unfold J2_3; simp only [p2_3C_val]; linear_combination 2 * s14C_sq

lemma I2_p2 : I2 p2C = 32 := by unfold p2C; rw [I2_embed3, J2_p2]

lemma J6_p2 : J6_3 p2_3C = 142205 / 2 := by
  rw [J6_3_eq_uvw]; simp only [p2_3C_val, s14C_sq]; unfold J6_uvw; ring

lemma J10_p2 : J10_3 p2_3C = 96072125 / 2 := by
  rw [J10_3_eq_uvw]; simp only [p2_3C_val, s14C_sq]; unfold J10_uvw; ring

lemma P12_p2 : P12 p2C = (8310268995 / 4) := by
  unfold p2C; rw [P12_embed3, J2_p2, J6_p2, J10_p2]; unfold P12_H3; norm_num

private def p2_dot_R15 (i : Fin 15) : Z5_14 :=
  let w := V60_Z5 (R15_idx i)
  Z5_14.smul 2 (Z5_14.ofZ5 w.c0) + Z5_14.ofZ5 w.c1 * ⟨0, 0, 1, 0⟩ + Z5_14.ofZ5 w.c2 * ⟨0, 0, 1, 0⟩

private lemma p2_dot_R15_ne_zero (i : Fin 15) : p2_dot_R15 i ≠ 0 := by revert i; decide

private lemma p2_dot_R15_toC (i : Fin 15) : (p2_dot_R15 i).toC / 4 = qdot3 (R15_C i) p2_3C := by
  unfold p2_dot_R15 qdot3 R15_C V60_C
  simp only [p2_3C_val, Q4Z5.toC4_eq, Q4Z5.coord, Z5_14.toC_add, Z5_14.toC_mul, Z5_14.toC_smul, Z5_14.toC_ofZ5]
  have hs14 : (⟨0, 0, 1, 0⟩ : Z5_14).toC = s14C := by simp [Z5_14.toC, Z5_14.toR, s14C]
  rw [hs14]; push_cast; ring

lemma J_H3_det_p2_ne_zero : (J_H3_mat p2_3C).det ≠ 0 := by
  intro h0
  obtain ⟨i, hi⟩ := det_J_H3_eq_zero_imp_mirror h0
  rw [← p2_dot_R15_toC i] at hi
  exact p2_dot_R15_ne_zero i ((Z5_14.toC_eq_zero_iff _).mp (by linear_combination 4 * hi))

theorem p2_isRealConicalA1Node : IsRealConicalA1Node p2C := by
  apply face_interior_isRealConicalA1Node p2_3R
  · change J2_3 p2_3C ≠ 0; rw [J2_p2]; norm_num
  · change S32_H3 (J2_3 p2_3C) (J6_3 p2_3C) (J10_3 p2_3C) = 0
    rw [J2_p2, J6_p2, J10_p2]; unfold S32_H3 P30_H3 P20_H3 P12_H3 a0_val a1_val a2_val a3_val a4_val; norm_num
  · change S32_H3_d2 (J2_3 p2_3C) (J6_3 p2_3C) (J10_3 p2_3C) = 0
    rw [J2_p2, J6_p2, J10_p2]
    unfold S32_H3_d2 P30_H3 P20_H3 P12_H3 P30_H3_d2 P20_H3_d2 P12_H3_d2 a0_val a1_val a2_val a3_val a4_val; norm_num
  · change S32_H3_d6 (J2_3 p2_3C) (J6_3 p2_3C) (J10_3 p2_3C) = 0
    rw [J2_p2, J6_p2, J10_p2]
    unfold S32_H3_d6 P20_H3 P12_H3 P30_H3_d6 P20_H3_d6 P12_H3_d6 a0_val a1_val a2_val a3_val; norm_num
  · change S32_H3_d10 (J2_3 p2_3C) (J6_3 p2_3C) (J10_3 p2_3C) = 0
    rw [J2_p2, J6_p2, J10_p2]
    unfold S32_H3_d10 P20_H3 P12_H3 P30_H3_d10 P20_H3_d10 P12_H3_d10 a0_val a1_val a2_val a3_val; norm_num
  · exact J_H3_det_p2_ne_zero
  · show S32_H3_d66 (J2_3 p2_3C) (J6_3 p2_3C) (J10_3 p2_3C) = (((-183191476366899 / 100) : ℝ) : ℂ)
    rw [J2_p2, J6_p2, J10_p2]; unfold S32_H3_d66; push_cast; norm_num
  · show S32_H3_d610 (J2_3 p2_3C) (J6_3 p2_3C) (J10_3 p2_3C) = (((38554979463 / 50) : ℝ) : ℂ)
    rw [J2_p2, J6_p2, J10_p2]; unfold S32_H3_d610; push_cast; norm_num
  · show S32_H3_d1010 (J2_3 p2_3C) (J6_3 p2_3C) (J10_3 p2_3C) = (((-32531499 / 100) : ℝ) : ℂ)
    rw [J2_p2, J6_p2, J10_p2]; unfold S32_H3_d1010; push_cast; norm_num
  · show T30_H3 (J2_3 p2_3C) (J6_3 p2_3C) (J10_3 p2_3C) = (((94738214467771875 / 8) : ℝ) : ℂ)
    rw [J2_p2, J6_p2, J10_p2]
    unfold T30_H3 P30_H3 P20_H3 P12_H3 Q10_H3 Q18_H3 Q28_H3 a0_val a1_val a2_val a3_val a4_val; push_cast; norm_num
  · norm_num
  · norm_num
  · right; norm_num

/-! ### 4. Exact line factorization on `{x₃ = x₄ = 0}` and boundary orbits `q1, q2, q3` -/

lemma euler_S32_d (x : C4) : ∑ j : Fin 4, S32_d j x * x j = 32 * S32 x := by
  have hI2 : ∑ j : Fin 4, I2_d j x * x j = 2 * I2 x := by
    simp [Fin.sum_univ_four, I2, I2_d, qnorm2C, qdotC]; ring
  have h12 : ∑ j : Fin 4, P12_d j x * x j = 12 * P12 x := euler_Pk_d 12 (by omega) x
  have h20 : ∑ j : Fin 4, P20_d j x * x j = 20 * P20 x := euler_Pk_d 20 (by omega) x
  have h30 : ∑ j : Fin 4, P30_d j x * x j = 30 * P30 x := euler_Pk_d 30 (by omega) x
  have hsplit : ∑ j : Fin 4, S32_d j x * x j =
      dS_I2 x * (∑ j : Fin 4, I2_d j x * x j)
      + dS_P12 x * (∑ j : Fin 4, P12_d j x * x j)
      + dS_P20 x * (∑ j : Fin 4, P20_d j x * x j)
      + dS_P30 x * (∑ j : Fin 4, P30_d j x * x j) := by
    unfold S32_d; simp only [Fin.sum_univ_four]; ring
  rw [hsplit, hI2, h12, h20, h30]
  unfold S32 dS_I2 dS_P12 dS_P20 dS_P30
  ring

theorem S32_line_factored (y : ℂ) :
    S32 (embed3 ![1, y, 0]) =
      (-225225 / 9444732965739290427392 : ℂ)
        * (y ^ 2 - 7) ^ 2 * (7 * y ^ 2 - 1) ^ 2
        * (y ^ 4 - 22 * y ^ 2 + 41) ^ 2 * (41 * y ^ 4 - 22 * y ^ 2 + 1) ^ 2
        * (59799 * y ^ 8 - 625060 * y ^ 6 + 1579402 * y ^ 4 - 625060 * y ^ 2 + 59799) := by
  rw [S32_embed3, J6_3_eq_uvw, J10_3_eq_uvw]
  unfold S32_H3 P30_H3 P20_H3 P12_H3 J2_3 J6_uvw J10_uvw a0_val a1_val a2_val a3_val a4_val
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  linear_combination ((-544717698525 / 72057594037927936 : ℂ) * y ^ 28 + (12297285 / 4398046511104 : ℂ) * s5C * y ^ 26 + (3299153052195 / 9007199254740992 : ℂ) * y ^ 26 + (-344999655 / 2199023255552 : ℂ) * s5C ^ 2 * y ^ 24 + (-172207035 / 1099511627776 : ℂ) * s5C * y ^ 24 + (-204287665486905 / 36028797018963968 : ℂ) * y ^ 24 + (675675 / 536870912 : ℂ) * s5C ^ 3 * y ^ 22 + (405405 / 67108864 : ℂ) * s5C ^ 2 * y ^ 22 + (9262107855 / 4398046511104 : ℂ) * s5C * y ^ 22 + (290877305653935 / 9007199254740992 : ℂ) * y ^ 22 + (-675675 / 134217728 : ℂ) * s5C ^ 3 * y ^ 20 + (-12939311385 / 549755813888 : ℂ) * s5C ^ 2 * y ^ 20 + (172207035 / 549755813888 : ℂ) * s5C * y ^ 20 + (-7357092961773555 / 72057594037927936 : ℂ) * y ^ 20 + (3378375 / 536870912 : ℂ) * s5C ^ 3 * y ^ 18 + (2837835 / 67108864 : ℂ) * s5C ^ 2 * y ^ 18 + (-13923904995 / 2199023255552 : ℂ) * s5C * y ^ 18 + (941162531043735 / 4503599627370496 : ℂ) * y ^ 18 + (-54172243125 / 1099511627776 : ℂ) * s5C ^ 2 * y ^ 16 + (-4822899577951455 / 18014398509481984 : ℂ) * y ^ 16 + (-3378375 / 536870912 : ℂ) * s5C ^ 3 * y ^ 14 + (2837835 / 67108864 : ℂ) * s5C ^ 2 * y ^ 14 + (13923904995 / 2199023255552 : ℂ) * s5C * y ^ 14 + (941162531043735 / 4503599627370496 : ℂ) * y ^ 14 + (675675 / 134217728 : ℂ) * s5C ^ 3 * y ^ 12 + (-12939311385 / 549755813888 : ℂ) * s5C ^ 2 * y ^ 12 + (-172207035 / 549755813888 : ℂ) * s5C * y ^ 12 + (-7357092961773555 / 72057594037927936 : ℂ) * y ^ 12 + (-675675 / 536870912 : ℂ) * s5C ^ 3 * y ^ 10 + (405405 / 67108864 : ℂ) * s5C ^ 2 * y ^ 10 + (-9262107855 / 4398046511104 : ℂ) * s5C * y ^ 10 + (290877305653935 / 9007199254740992 : ℂ) * y ^ 10 + (-344999655 / 2199023255552 : ℂ) * s5C ^ 2 * y ^ 8 + (172207035 / 1099511627776 : ℂ) * s5C * y ^ 8 + (-204287665486905 / 36028797018963968 : ℂ) * y ^ 8 + (-12297285 / 4398046511104 : ℂ) * s5C * y ^ 6 + (3299153052195 / 9007199254740992 : ℂ) * y ^ 6 + (-544717698525 / 72057594037927936 : ℂ) * y ^ 4) * s5C_sq

private noncomputable def F_line_poly (y : ℂ) : ℂ := (-1109364618336975 / 9444732965739290427392 : ℂ) * y ^ 0 + (4840405230085425 / 590295810358705651712 : ℂ) * y ^ 2 + (-271426927627080225 / 1180591620717411303424 : ℂ) * y ^ 4 + (2001826342768727475 / 590295810358705651712 : ℂ) * y ^ 6 + (-69054553535597454825 / 2361183241434822606848 : ℂ) * y ^ 8 + (91246111561478498625 / 590295810358705651712 : ℂ) * y ^ 10 + (-601695209222224892775 / 1180591620717411303424 : ℂ) * y ^ 12 + (619615679270649536475 / 590295810358705651712 : ℂ) * y ^ 14 + (-6324424852688845627725 / 4722366482869645213696 : ℂ) * y ^ 16 + (619615679270649536475 / 590295810358705651712 : ℂ) * y ^ 18 + (-601695209222224892775 / 1180591620717411303424 : ℂ) * y ^ 20 + (91246111561478498625 / 590295810358705651712 : ℂ) * y ^ 22 + (-69054553535597454825 / 2361183241434822606848 : ℂ) * y ^ 24 + (2001826342768727475 / 590295810358705651712 : ℂ) * y ^ 26 + (-271426927627080225 / 1180591620717411303424 : ℂ) * y ^ 28 + (4840405230085425 / 590295810358705651712 : ℂ) * y ^ 30 + (-1109364618336975 / 9444732965739290427392 : ℂ) * y ^ 32
private noncomputable def F_line_d_poly (y : ℂ) : ℂ := (4840405230085425 / 295147905179352825856 : ℂ) * y ^ 1 + (-271426927627080225 / 295147905179352825856 : ℂ) * y ^ 3 + (6005479028306182425 / 295147905179352825856 : ℂ) * y ^ 5 + (-69054553535597454825 / 295147905179352825856 : ℂ) * y ^ 7 + (456230557807392493125 / 295147905179352825856 : ℂ) * y ^ 9 + (-1805085627666674678325 / 295147905179352825856 : ℂ) * y ^ 11 + (4337309754894546755325 / 295147905179352825856 : ℂ) * y ^ 13 + (-6324424852688845627725 / 295147905179352825856 : ℂ) * y ^ 15 + (5576541113435845828275 / 295147905179352825856 : ℂ) * y ^ 17 + (-3008476046111124463875 / 295147905179352825856 : ℂ) * y ^ 19 + (1003707227176263484875 / 295147905179352825856 : ℂ) * y ^ 21 + (-207163660606792364475 / 295147905179352825856 : ℂ) * y ^ 23 + (26023742455993457175 / 295147905179352825856 : ℂ) * y ^ 25 + (-1899988493389561575 / 295147905179352825856 : ℂ) * y ^ 27 + (72606078451281375 / 295147905179352825856 : ℂ) * y ^ 29 + (-1109364618336975 / 295147905179352825856 : ℂ) * y ^ 31
private noncomputable def F_line_dd_poly (y : ℂ) : ℂ := (4840405230085425 / 295147905179352825856 : ℂ) * y ^ 0 + (-814280782881240675 / 295147905179352825856 : ℂ) * y ^ 2 + (30027395141530912125 / 295147905179352825856 : ℂ) * y ^ 4 + (-483381874749182183775 / 295147905179352825856 : ℂ) * y ^ 6 + (4106075020266532438125 / 295147905179352825856 : ℂ) * y ^ 8 + (-19855941904333421461575 / 295147905179352825856 : ℂ) * y ^ 10 + (56385026813629107819225 / 295147905179352825856 : ℂ) * y ^ 12 + (-94866372790332684415875 / 295147905179352825856 : ℂ) * y ^ 14 + (94801198928409379080675 / 295147905179352825856 : ℂ) * y ^ 16 + (-57161044876111364813625 / 295147905179352825856 : ℂ) * y ^ 18 + (21077851770701533182375 / 295147905179352825856 : ℂ) * y ^ 20 + (-4764764193956224382925 / 295147905179352825856 : ℂ) * y ^ 22 + (650593561399836429375 / 295147905179352825856 : ℂ) * y ^ 24 + (-51299689321518162525 / 295147905179352825856 : ℂ) * y ^ 26 + (2105576275087159875 / 295147905179352825856 : ℂ) * y ^ 28 + (-34390303168446225 / 295147905179352825856 : ℂ) * y ^ 30

private lemma S32_line_eq_poly (y : ℂ) : S32 (embed3 ![1, y, 0]) = F_line_poly y := by
  rw [S32_line_factored]; unfold F_line_poly; ring

private lemma hasDerivAt_c_pow (c : ℂ) (n : ℕ) (y : ℂ) :
    HasDerivAt (fun t : ℂ => c * t ^ n) (c * ((n : ℂ) * y ^ (n - 1))) y := by
  simpa [mul_assoc] using (hasDerivAt_pow' (hasDerivAt_id' y) n).const_mul c

private lemma hasDerivAt_F_line_poly (y : ℂ) : HasDerivAt F_line_poly (F_line_d_poly y) y := by
  have h :=
    ((((((((((((((((hasDerivAt_c_pow (-1109364618336975 / 9444732965739290427392 : ℂ) 0 y).add
      (hasDerivAt_c_pow (4840405230085425 / 590295810358705651712 : ℂ) 2 y)).add
      (hasDerivAt_c_pow (-271426927627080225 / 1180591620717411303424 : ℂ) 4 y)).add
      (hasDerivAt_c_pow (2001826342768727475 / 590295810358705651712 : ℂ) 6 y)).add
      (hasDerivAt_c_pow (-69054553535597454825 / 2361183241434822606848 : ℂ) 8 y)).add
      (hasDerivAt_c_pow (91246111561478498625 / 590295810358705651712 : ℂ) 10 y)).add
      (hasDerivAt_c_pow (-601695209222224892775 / 1180591620717411303424 : ℂ) 12 y)).add
      (hasDerivAt_c_pow (619615679270649536475 / 590295810358705651712 : ℂ) 14 y)).add
      (hasDerivAt_c_pow (-6324424852688845627725 / 4722366482869645213696 : ℂ) 16 y)).add
      (hasDerivAt_c_pow (619615679270649536475 / 590295810358705651712 : ℂ) 18 y)).add
      (hasDerivAt_c_pow (-601695209222224892775 / 1180591620717411303424 : ℂ) 20 y)).add
      (hasDerivAt_c_pow (91246111561478498625 / 590295810358705651712 : ℂ) 22 y)).add
      (hasDerivAt_c_pow (-69054553535597454825 / 2361183241434822606848 : ℂ) 24 y)).add
      (hasDerivAt_c_pow (2001826342768727475 / 590295810358705651712 : ℂ) 26 y)).add
      (hasDerivAt_c_pow (-271426927627080225 / 1180591620717411303424 : ℂ) 28 y)).add
      (hasDerivAt_c_pow (4840405230085425 / 590295810358705651712 : ℂ) 30 y)).add
      (hasDerivAt_c_pow (-1109364618336975 / 9444732965739290427392 : ℂ) 32 y)
  exact h.congr_deriv (by unfold F_line_d_poly; norm_num; ring)

private lemma hasDerivAt_F_line_d_poly (y : ℂ) : HasDerivAt F_line_d_poly (F_line_dd_poly y) y := by
  have h :=
    (((((((((((((((hasDerivAt_c_pow (4840405230085425 / 295147905179352825856 : ℂ) 1 y).add
      (hasDerivAt_c_pow (-271426927627080225 / 295147905179352825856 : ℂ) 3 y)).add
      (hasDerivAt_c_pow (6005479028306182425 / 295147905179352825856 : ℂ) 5 y)).add
      (hasDerivAt_c_pow (-69054553535597454825 / 295147905179352825856 : ℂ) 7 y)).add
      (hasDerivAt_c_pow (456230557807392493125 / 295147905179352825856 : ℂ) 9 y)).add
      (hasDerivAt_c_pow (-1805085627666674678325 / 295147905179352825856 : ℂ) 11 y)).add
      (hasDerivAt_c_pow (4337309754894546755325 / 295147905179352825856 : ℂ) 13 y)).add
      (hasDerivAt_c_pow (-6324424852688845627725 / 295147905179352825856 : ℂ) 15 y)).add
      (hasDerivAt_c_pow (5576541113435845828275 / 295147905179352825856 : ℂ) 17 y)).add
      (hasDerivAt_c_pow (-3008476046111124463875 / 295147905179352825856 : ℂ) 19 y)).add
      (hasDerivAt_c_pow (1003707227176263484875 / 295147905179352825856 : ℂ) 21 y)).add
      (hasDerivAt_c_pow (-207163660606792364475 / 295147905179352825856 : ℂ) 23 y)).add
      (hasDerivAt_c_pow (26023742455993457175 / 295147905179352825856 : ℂ) 25 y)).add
      (hasDerivAt_c_pow (-1899988493389561575 / 295147905179352825856 : ℂ) 27 y)).add
      (hasDerivAt_c_pow (72606078451281375 / 295147905179352825856 : ℂ) 29 y)).add
      (hasDerivAt_c_pow (-1109364618336975 / 295147905179352825856 : ℂ) 31 y)
  exact h.congr_deriv (by unfold F_line_dd_poly; norm_num; ring)

lemma S32_d_1_line (y : ℂ) : S32_d 1 (embed3 ![1, y, 0]) = F_line_d_poly y := by
  have hL := hasDerivAt_S32 (embed3 ![1, y, 0]) 1
  have hupd : (fun t => S32 (upd (embed3 ![1, y, 0]) 1 t)) = F_line_poly := funext fun t => by
    have : upd (embed3 ![1, y, 0]) 1 t = embed3 ![1, t, 0] := by
      ext i; fin_cases i <;> simp [upd, embed3, Function.update]
    rw [this, S32_line_eq_poly]
  have hy1 : embed3 ![1, y, 0] 1 = y := rfl
  rw [hupd, hy1] at hL
  exact hL.unique (hasDerivAt_F_line_poly y)

lemma S32_dd_11_line (y : ℂ) : S32_dd 1 1 (embed3 ![1, y, 0]) = F_line_dd_poly y := by
  have hL := hasDerivAt_S32_d (embed3 ![1, y, 0]) 1 1
  have hupd : (fun t => S32_d 1 (upd (embed3 ![1, y, 0]) 1 t)) = F_line_d_poly := funext fun t => by
    have : upd (embed3 ![1, y, 0]) 1 t = embed3 ![1, t, 0] := by
      ext i; fin_cases i <;> simp [upd, embed3, Function.update]
    rw [this, S32_d_1_line]
  have hy1 : embed3 ![1, y, 0] 1 = y := rfl
  rw [hupd, hy1] at hL
  exact hL.unique (hasDerivAt_F_line_d_poly y)

/-- Unified real conical `A₁` node certificate for boundary orbits `![1, yR, 0, 0]` on `{x₃ = x₄ = 0}`. -/
lemma line_isRealConicalA1Node (yR : ℝ)
    (hS : S32 (embed3 ![1, (yR : ℂ), 0]) = 0)
    (hd1 : S32_d 1 (embed3 ![1, (yR : ℂ), 0]) = 0)
    (h11R h22R h33R : ℝ)
    (hh11 : S32_dd 1 1 (embed3 ![1, (yR : ℂ), 0]) = (h11R : ℂ))
    (hh22 : S32_dd 2 2 (embed3 ![1, (yR : ℂ), 0]) = (h22R : ℂ))
    (hh33 : S32_dd 3 3 (embed3 ![1, (yR : ℂ), 0]) = (h33R : ℂ))
    (hsig : (h11R < 0 ∧ h22R < 0 ∧ h33R > 0) ∨ (h11R < 0 ∧ h22R > 0 ∧ h33R < 0)) :
    IsRealConicalA1Node (embed3 ![1, (yR : ℂ), 0]) := by
  let qR : R4 := ![1, yR, 0, 0]
  let qC : C4 := embed3 ![1, (yR : ℂ), 0]
  have hqC_eq : toC4 qR = qC := by ext i; fin_cases i <;> simp [toC4, qR, qC, embed3]
  have hd2 : S32_d 2 qC = 0 := S32_d_2_zero_of_x2_zero rfl
  have hd3 : S32_d 3 qC = 0 := S32_d_3_zero_of_x3_zero rfl
  have hd0 : S32_d 0 qC = 0 := by
    have he := euler_S32_d qC
    have hS' : S32 qC = 0 := hS
    have hd1' : S32_d 1 qC = 0 := hd1
    simp only [Fin.sum_univ_four, hd1', hd2, hd3, hS', zero_mul, mul_zero, add_zero] at he
    have hq0 : qC 0 = 1 := rfl
    linear_combination he - S32_d 0 qC * hq0
  have hsing : IsProjSingular qC := by
    refine ⟨fun h0 => by have := congrFun h0 0; simp [qC, embed3] at this, hS, fun j => ?_⟩
    fin_cases j
    · exact hd0
    · exact hd1
    · exact hd2
    · exact hd3
  have h12 : S32_dd 1 2 qC = 0 := S32_dd_j2_zero_of_x2_zero rfl 1 (by decide)
  have h21 : S32_dd 2 1 qC = 0 := by rw [S32_dd_symm]; exact h12
  have h13 : S32_dd 1 3 qC = 0 := S32_dd_j3_zero_of_x3_zero rfl 1 (by decide)
  have h31 : S32_dd 3 1 qC = 0 := by rw [S32_dd_symm]; exact h13
  have h23 : S32_dd 2 3 qC = 0 := S32_dd_j3_zero_of_x3_zero rfl 2 (by decide)
  have h32 : S32_dd 3 2 qC = 0 := by rw [S32_dd_symm]; exact h23
  have hdet : (affineHess3 0 qC).det ≠ 0 := by
    have hdet_eq : (affineHess3 0 qC).det = ((h11R * h22R * h33R : ℝ) : ℂ) := by
      rw [Matrix.det_fin_three]
      simp only [affineHess3, Hess4]
      have hs0 : (0 : Fin 4).succAbove 0 = 1 := rfl
      have hs1 : (0 : Fin 4).succAbove 1 = 2 := rfl
      have hs2 : (0 : Fin 4).succAbove 2 = 3 := rfl
      rw [hs0, hs1, hs2]
      have hh11' : S32_dd 1 1 qC = (h11R : ℂ) := hh11
      have hh22' : S32_dd 2 2 qC = (h22R : ℂ) := hh22
      have hh33' : S32_dd 3 3 qC = (h33R : ℂ) := hh33
      rw [hh11', h12, h13, h21, hh22', h23, h31, h32, hh33']
      push_cast; ring
    have hne : h11R * h22R * h33R ≠ 0 := by
      rcases hsig with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> exact mul_ne_zero (mul_ne_zero (ne_of_lt h1) (by linarith)) (by linarith)
    rw [hdet_eq]
    exact Complex.ofReal_ne_zero.mpr hne
  have hA1 : IsA1Node qC := IsA1Node_of_chart0 hsing (by simp [qC, embed3]) hdet
  let e1 : R4 := ![0, 1, 0, 0]
  let e2 : R4 := ![0, 0, 1, 0]
  let e3 : R4 := ![0, 0, 0, 1]
  have hb1 : hessBilinR qR e1 e1 = h11R := by
    unfold hessBilinR; rw [hqC_eq]; simp [Fin.sum_univ_four, e1]
    rw [show S32_dd 1 1 qC = (h11R : ℂ) from hh11, Complex.ofReal_re]
  have hb2 : hessBilinR qR e2 e2 = h22R := by
    unfold hessBilinR; rw [hqC_eq]; simp [Fin.sum_univ_four, e2]
    rw [show S32_dd 2 2 qC = (h22R : ℂ) from hh22, Complex.ofReal_re]
  have hb3 : hessBilinR qR e3 e3 = h33R := by
    unfold hessBilinR; rw [hqC_eq]; simp [Fin.sum_univ_four, e3]
    rw [show S32_dd 3 3 qC = (h33R : ℂ) from hh33, Complex.ofReal_re]
  have hb12 : hessBilinR qR e1 e2 = 0 := by unfold hessBilinR; rw [hqC_eq]; simp [Fin.sum_univ_four, e1, e2, h12]
  have hb13 : hessBilinR qR e1 e3 = 0 := by unfold hessBilinR; rw [hqC_eq]; simp [Fin.sum_univ_four, e1, e3, h13]
  have hb23 : hessBilinR qR e2 e3 = 0 := by unfold hessBilinR; rw [hqC_eq]; simp [Fin.sum_univ_four, e2, e3, h23]
  have hb32 : hessBilinR qR e3 e2 = 0 := by unfold hessBilinR; rw [hqC_eq]; simp [Fin.sum_univ_four, e3, e2, h32]
  refine ⟨hA1, qR, by rw [hqC_eq]; exact ProjEq.refl qC, ?_⟩
  rcases hsig with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact ⟨e1, e2, e3, by rw [hb1]; exact h1, by rw [hb2]; exact h2, by rw [hb3]; exact h3, hb12, hb13, hb23⟩
  · exact ⟨e1, e3, e2, by rw [hb1]; exact h1, by rw [hb3]; exact h3, by rw [hb2]; exact h2, hb13, hb12, hb32⟩

-- Concrete definitions for q1, q2, q3
noncomputable def y1R : ℝ := Real.sqrt (11 + 4 * Real.sqrt 5)
noncomputable def y2R : ℝ := Real.sqrt 7
noncomputable def y3R : ℝ := Real.sqrt (11 - 4 * Real.sqrt 5)

lemma y1R_sq : y1R ^ 2 = 11 + 4 * Real.sqrt 5 :=
  Real.sq_sqrt (by have : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5; linarith)
lemma y2R_sq : y2R ^ 2 = 7 := Real.sq_sqrt (by norm_num)
lemma y3R_sq : y3R ^ 2 = 11 - 4 * Real.sqrt 5 := by
  apply Real.sq_sqrt
  have h5 : Real.sqrt 5 ^ 2 = 5 := Z5.sqrt5_sq_R
  have hpos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  nlinarith

lemma y1C_sq : (y1R : ℂ) ^ 2 = 11 + 4 * s5C := by unfold s5C; exact_mod_cast y1R_sq
lemma y2C_sq : (y2R : ℂ) ^ 2 = 7 := by exact_mod_cast y2R_sq
lemma y3C_sq : (y3R : ℂ) ^ 2 = 11 - 4 * s5C := by unfold s5C; exact_mod_cast y3R_sq

noncomputable def q1C : C4 := embed3 ![1, (y1R : ℂ), 0]
noncomputable def q2C : C4 := embed3 ![1, (y2R : ℂ), 0]
noncomputable def q3C : C4 := embed3 ![1, (y3R : ℂ), 0]

lemma I2_q1 : I2 q1C = (12 : ℂ) + (4 : ℂ) * s5C := by
  unfold q1C; rw [I2_embed3]; unfold J2_3; simp [y1C_sq]; ring
lemma I2_q2 : I2 q2C = (8 : ℂ) := by
  unfold q2C; rw [I2_embed3]; unfold J2_3; simp [y2C_sq]; norm_num
lemma I2_q3 : I2 q3C = (12 : ℂ) + (-4 : ℂ) * s5C := by
  unfold q3C; rw [I2_embed3]; unfold J2_3; simp [y3C_sq]; ring

lemma J2_q1 : J2_3 ![1, (y1R : ℂ), 0] = (12 : ℂ) + (4 : ℂ) * s5C := by unfold J2_3; simp [y1C_sq]; ring
lemma J2_q2 : J2_3 ![1, (y2R : ℂ), 0] = (8 : ℂ) := by unfold J2_3; simp [y2C_sq]; norm_num
lemma J2_q3 : J2_3 ![1, (y3R : ℂ), 0] = (12 : ℂ) + (-4 : ℂ) * s5C := by unfold J2_3; simp [y3C_sq]; ring

lemma J6_q1 : J6_3 ![1, (y1R : ℂ), 0] = (39135 / 4 : ℂ) + (69565 / 16 : ℂ) * s5C := by
  rw [J6_3_eq_uvw]; unfold J6_uvw; simp [y1C_sq]
  linear_combination ((265 / 2 : ℂ) * s5C + (9705 / 8 : ℂ)) * s5C_sq

lemma J10_q1 : J10_3 ![1, (y1R : ℂ), 0] = (21301025 / 8 : ℂ) + (76198075 / 64 : ℂ) * s5C := by
  rw [J10_3_eq_uvw]; unfold J10_uvw; simp [y1C_sq]
  linear_combination ((1250 : ℂ) * s5C ^ 3 + (19355 : ℂ) * s5C ^ 2 + (502695 / 4 : ℂ) * s5C + (14843665 / 32 : ℂ)) * s5C_sq

lemma J6_q2 : J6_3 ![1, (y2R : ℂ), 0] = (4375 / 4 : ℂ) + (-315 / 16 : ℂ) * s5C := by
  rw [J6_3_eq_uvw]; unfold J6_uvw; simp [y2C_sq]; ring

lemma J10_q2 : J10_3 ![1, (y2R : ℂ), 0] = (701485 / 16 : ℂ) + (-192465 / 64 : ℂ) * s5C := by
  rw [J10_3_eq_uvw]; unfold J10_uvw; simp [y2C_sq]; ring

lemma J6_q3 : J6_3 ![1, (y3R : ℂ), 0] = (20355 / 2 : ℂ) + (-72415 / 16 : ℂ) * s5C := by
  rw [J6_3_eq_uvw]; unfold J6_uvw; simp [y3C_sq]
  linear_combination ((-295 / 2 : ℂ) * s5C + (10335 / 8 : ℂ)) * s5C_sq

lemma J10_q3 : J10_3 ![1, (y3R : ℂ), 0] = (49013125 / 16 : ℂ) + (-87669625 / 64 : ℂ) * s5C := by
  rw [J10_3_eq_uvw]; unfold J10_uvw; simp [y3C_sq]
  linear_combination ((-1790 : ℂ) * s5C ^ 3 + (25505 : ℂ) * s5C ^ 2 + (-618225 / 4 : ℂ) * s5C + (17408095 / 32 : ℂ)) * s5C_sq

lemma P12_q1 : P12 q1C = (20906227755 / 256 : ℂ) + (2337342315 / 64 : ℂ) * s5C := by
  unfold q1C; rw [P12_embed3, J2_q1, J6_q1, J10_q1]; unfold P12_H3
  linear_combination ((50204 : ℂ) * s5C ^ 4 + (903672 : ℂ) * s5C ^ 3 + (18667313 / 4 : ℂ) * s5C ^ 2 + (20233605 / 4 : ℂ) * s5C + (1075151007 / 256 : ℂ)) * s5C_sq

lemma P12_q2 : P12 q2C = (129498495 / 256 : ℂ) := by
  unfold q2C; rw [P12_embed3, J2_q2, J6_q2, J10_q2]; unfold P12_H3
  linear_combination ((138915 / 256 : ℂ)) * s5C_sq

lemma P12_q3 : P12 q3C = (20906227755 / 256 : ℂ) + (-2337342315 / 64 : ℂ) * s5C := by
  unfold q3C; rw [P12_embed3, J2_q3, J6_q3, J10_q3]; unfold P12_H3
  linear_combination ((50204 : ℂ) * s5C ^ 4 + (-903672 : ℂ) * s5C ^ 3 + (18280283 / 4 : ℂ) * s5C ^ 2 + (-15894795 / 4 : ℂ) * s5C + (548944767 / 256 : ℂ)) * s5C_sq

-- Helper: F_line_d_poly vanishes whenever (y^2 - 7) = 0 or (y^4 - 22 y^2 + 41) = 0!
private lemma F_line_d_eq_zero_of_quad {y : ℂ} (h : y ^ 4 - 22 * y ^ 2 + 41 = 0) :
    F_line_d_poly y = 0 := by
  have hfac : F_line_d_poly y =
      (y ^ 4 - 22 * y ^ 2 + 41) *
        (y * ((-225225 / 9444732965739290427392 : ℂ) * (y ^ 2 - 7) * (7 * y ^ 2 - 1) * (41 * y ^ 4 - 22 * y ^ 2 + 1) *
          (4 * (y ^ 2 - 7) * (7 * y ^ 2 - 1) * (41 * y ^ 4 - 22 * y ^ 2 + 1) * (2 * y ^ 2 - 22) *
            (59799 * y ^ 8 - 625060 * y ^ 6 + 1579402 * y ^ 4 - 625060 * y ^ 2 + 59799)
          + (y ^ 4 - 22 * y ^ 2 + 41) *
            (4 * (7 * y ^ 2 - 1) * (41 * y ^ 4 - 22 * y ^ 2 + 1) * (59799 * y ^ 8 - 625060 * y ^ 6 + 1579402 * y ^ 4 - 625060 * y ^ 2 + 59799)
            + 28 * (y ^ 2 - 7) * (41 * y ^ 4 - 22 * y ^ 2 + 1) * (59799 * y ^ 8 - 625060 * y ^ 6 + 1579402 * y ^ 4 - 625060 * y ^ 2 + 59799)
            + 4 * (y ^ 2 - 7) * (7 * y ^ 2 - 1) * (82 * y ^ 2 - 22) * (59799 * y ^ 8 - 625060 * y ^ 6 + 1579402 * y ^ 4 - 625060 * y ^ 2 + 59799)
            + (y ^ 2 - 7) * (7 * y ^ 2 - 1) * (41 * y ^ 4 - 22 * y ^ 2 + 1) * (478392 * y ^ 6 - 3750360 * y ^ 4 + 6317608 * y ^ 2 - 1250120))))) := by
    unfold F_line_d_poly; ring
  rw [hfac, h, zero_mul]

private lemma F_line_d_eq_zero_of_y2_7 {y : ℂ} (h : y ^ 2 = 7) : F_line_d_poly y = 0 := by
  have hfac : F_line_d_poly y =
      (y ^ 2 - 7) * (y * ((-225225 / 9444732965739290427392 : ℂ) * (7 * y ^ 2 - 1) * (y ^ 4 - 22 * y ^ 2 + 41) * (41 * y ^ 4 - 22 * y ^ 2 + 1) *
        (4 * (7 * y ^ 2 - 1) * (y ^ 4 - 22 * y ^ 2 + 41) * (41 * y ^ 4 - 22 * y ^ 2 + 1) *
          (59799 * y ^ 8 - 625060 * y ^ 6 + 1579402 * y ^ 4 - 625060 * y ^ 2 + 59799)
        + (y ^ 2 - 7) *
          (28 * (y ^ 4 - 22 * y ^ 2 + 41) * (41 * y ^ 4 - 22 * y ^ 2 + 1) * (59799 * y ^ 8 - 625060 * y ^ 6 + 1579402 * y ^ 4 - 625060 * y ^ 2 + 59799)
          + 4 * (7 * y ^ 2 - 1) * (2 * y ^ 2 - 22) * (41 * y ^ 4 - 22 * y ^ 2 + 1) * (59799 * y ^ 8 - 625060 * y ^ 6 + 1579402 * y ^ 4 - 625060 * y ^ 2 + 59799)
          + 4 * (7 * y ^ 2 - 1) * (y ^ 4 - 22 * y ^ 2 + 41) * (82 * y ^ 2 - 22) * (59799 * y ^ 8 - 625060 * y ^ 6 + 1579402 * y ^ 4 - 625060 * y ^ 2 + 59799)
          + (7 * y ^ 2 - 1) * (y ^ 4 - 22 * y ^ 2 + 41) * (41 * y ^ 4 - 22 * y ^ 2 + 1) * (478392 * y ^ 6 - 3750360 * y ^ 4 + 6317608 * y ^ 2 - 1250120))))) := by
    unfold F_line_d_poly; ring
  rw [hfac, h]; ring

private lemma F_line_dd_even (y : ℂ) :
    F_line_dd_poly y = (4840405230085425 / 295147905179352825856 : ℂ) * 1 + (-814280782881240675 / 295147905179352825856 : ℂ) * (y ^ 2) + (30027395141530912125 / 295147905179352825856 : ℂ) * ((y ^ 2)) ^ 2 + (-483381874749182183775 / 295147905179352825856 : ℂ) * ((y ^ 2)) ^ 3 + (4106075020266532438125 / 295147905179352825856 : ℂ) * ((y ^ 2)) ^ 4 + (-19855941904333421461575 / 295147905179352825856 : ℂ) * ((y ^ 2)) ^ 5 + (56385026813629107819225 / 295147905179352825856 : ℂ) * ((y ^ 2)) ^ 6 + (-94866372790332684415875 / 295147905179352825856 : ℂ) * ((y ^ 2)) ^ 7 + (94801198928409379080675 / 295147905179352825856 : ℂ) * ((y ^ 2)) ^ 8 + (-57161044876111364813625 / 295147905179352825856 : ℂ) * ((y ^ 2)) ^ 9 + (21077851770701533182375 / 295147905179352825856 : ℂ) * ((y ^ 2)) ^ 10 + (-4764764193956224382925 / 295147905179352825856 : ℂ) * ((y ^ 2)) ^ 11 + (650593561399836429375 / 295147905179352825856 : ℂ) * ((y ^ 2)) ^ 12 + (-51299689321518162525 / 295147905179352825856 : ℂ) * ((y ^ 2)) ^ 13 + (2105576275087159875 / 295147905179352825856 : ℂ) * ((y ^ 2)) ^ 14 + (-34390303168446225 / 295147905179352825856 : ℂ) * ((y ^ 2)) ^ 15 := by
  unfold F_line_dd_poly; ring

theorem q1_isRealConicalA1Node : IsRealConicalA1Node q1C := by
  have hquad : (y1R : ℂ) ^ 4 - 22 * (y1R : ℂ) ^ 2 + 41 = 0 := by
    have h4 : (y1R : ℂ) ^ 4 = ((y1R : ℂ) ^ 2) ^ 2 := by ring
    rw [h4, y1C_sq]; linear_combination 16 * s5C_sq
  refine line_isRealConicalA1Node y1R ?_ ?_
    ((-339135851918848359375 / 134217728 : ℝ) + (-151666163698971796875 / 134217728 : ℝ) * Real.sqrt 5)
    ((-112096987372861115625 / 2097152 : ℝ) + (-50131296767724046875 / 2097152 : ℝ) * Real.sqrt 5)
    ((12170754897785859375 / 2097152 : ℝ) + (5442927057771328125 / 2097152 : ℝ) * Real.sqrt 5)
    ?_ ?_ ?_ ?_
  · rw [S32_line_factored, hquad]; ring
  · rw [S32_d_1_line]; exact F_line_d_eq_zero_of_quad hquad
  · rw [S32_dd_11_line, F_line_dd_even, y1C_sq]; push_cast; change _ = (-339135851918848359375 / 134217728 : ℂ) + (-151666163698971796875 / 134217728 : ℂ) * s5C
    linear_combination ((-34390303168446225 / 274877906944 : ℂ) * s5C ^ 13 + (-1784411873853233625 / 549755813888 : ℂ) * s5C ^ 12 + (-10420060560417533025 / 274877906944 : ℂ) * s5C ^ 11 + (-36040680443249507025 / 137438953472 : ℂ) * s5C ^ 10 + (-40801537365458995125 / 34359738368 : ℂ) * s5C ^ 9 + (-2013176711834375212125 / 549755813888 : ℂ) * s5C ^ 8 + (-1060328342575197320625 / 137438953472 : ℂ) * s5C ^ 7 + (-185120767839964831875 / 17179869184 : ℂ) * s5C ^ 6 + (-2647331846399782166625 / 274877906944 : ℂ) * s5C ^ 5 + (-4766992318714769017875 / 549755813888 : ℂ) * s5C ^ 4 + (-6947341046960547358125 / 274877906944 : ℂ) * s5C ^ 3 + (-11559253731273577704375 / 137438953472 : ℂ) * s5C ^ 2 + (-30005543525701215346875 / 137438953472 : ℂ) * s5C + (-277008518370506732184375 / 549755813888 : ℂ)) * s5C_sq
  · rw [S32_dd_22_line, J2_q1, J6_q1, J10_q1, y1C_sq]
    unfold J6_xx_line J10_xx_line S32_H3_d2 S32_H3_d6 S32_H3_d10 P12_H3 P20_H3 P30_H3
      P12_H3_d2 P12_H3_d6 P12_H3_d10 P20_H3_d2 P20_H3_d6 P20_H3_d10 P30_H3_d2 P30_H3_d6 P30_H3_d10
      a0_val a1_val a2_val a3_val a4_val
    push_cast; change _ = (-112096987372861115625 / 2097152 : ℂ) + (-50131296767724046875 / 2097152 : ℂ) * s5C
    linear_combination ((242716233939410231 / 125829120 : ℂ) * s5C ^ 14 + (-2884677704096714472337391 / 61847529062400 : ℂ) * s5C ^ 13 + (-90960359715985057378169089 / 20615843020800 : ℂ) * s5C ^ 12 + (-2905787076877648955639180533 / 30923764531200 : ℂ) * s5C ^ 11 + (-9439014902186048679468051083 / 10307921510400 : ℂ) * s5C ^ 10 + (-83822585727261011056434159151 / 20615843020800 : ℂ) * s5C ^ 9 + (-39795802336978811742276428771 / 20615843020800 : ℂ) * s5C ^ 8 + (780426094609469245371206193421 / 15461882265600 : ℂ) * s5C ^ 7 + (245159465559384181141360841817 / 1717986918400 : ℂ) * s5C ^ 6 + (-6249965343860320533018263825129 / 61847529062400 : ℂ) * s5C ^ 5 + (-16952433247785285259853538397703 / 20615843020800 : ℂ) * s5C ^ 4 + (-300222258983069560352748525993 / 687194767360 : ℂ) * s5C ^ 3 + (998678655185505184515587829867 / 687194767360 : ℂ) * s5C ^ 2 + (339772071186636813716360806437 / 274877906944 : ℂ) * s5C + (-113218093578100849644181498623 / 274877906944 : ℂ)) * s5C_sq
  · rw [S32_dd_33_embed3, J2_q1, J6_q1, J10_q1]
    unfold T30_H3 P12_H3 P20_H3 P30_H3 Q10_H3 Q18_H3 Q28_H3 a0_val a1_val a2_val a3_val a4_val
    push_cast; change _ = (12170754897785859375 / 2097152 : ℂ) + (5442927057771328125 / 2097152 : ℂ) * s5C
    linear_combination ((-23763054604999407903412207 / 61847529062400 : ℂ) * s5C ^ 13 + (-23763054604999407903412207 / 1374389534720 : ℂ) * s5C ^ 12 + (-9537688365777872612112549749 / 30923764531200 : ℂ) * s5C ^ 11 + (-27236338857841667381645628811 / 10307921510400 : ℂ) * s5C ^ 10 + (-62677707296480068779148303141 / 6871947673600 : ℂ) * s5C ^ 9 + (99518951849507156208016886111 / 6871947673600 : ℂ) * s5C ^ 8 + (584103278455701609131259886153 / 3092376453120 : ℂ) * s5C ^ 7 + (472536003131043368218349408761 / 1717986918400 : ℂ) * s5C ^ 6 + (-62188122322293420722938239964393 / 61847529062400 : ℂ) * s5C ^ 5 + (-56108829801225606342393838060679 / 20615843020800 : ℂ) * s5C ^ 4 + (962290851221174216111571544343 / 687194767360 : ℂ) * s5C ^ 3 + (5417011491149740589024723104299 / 687194767360 : ℂ) * s5C ^ 2 + (327875386422524429265151315941 / 274877906944 : ℂ) * s5C + (-1727667153590450077350351381375 / 274877906944 : ℂ)) * s5C_sq
  · left
    have hpos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    refine ⟨by linarith, by linarith, by linarith⟩

theorem q2_isRealConicalA1Node : IsRealConicalA1Node q2C := by
  refine line_isRealConicalA1Node y2R ?_ ?_
    (-6575135992425 / 67108864 : ℝ)
    ((-179719537172175 / 1048576 : ℝ) + (-20367922199625 / 262144 : ℝ) * Real.sqrt 5)
    ((-179719537172175 / 1048576 : ℝ) + (20367922199625 / 262144 : ℝ) * Real.sqrt 5)
    ?_ ?_ ?_ ?_
  · rw [S32_line_factored, y2C_sq]; ring
  · rw [S32_d_1_line]; exact F_line_d_eq_zero_of_y2_7 y2C_sq
  · rw [S32_dd_11_line, F_line_dd_even, y2C_sq]; push_cast; norm_num
  · rw [S32_dd_22_line, J2_q2, J6_q2, J10_q2, y2C_sq]
    unfold J6_xx_line J10_xx_line S32_H3_d2 S32_H3_d6 S32_H3_d10 P12_H3 P20_H3 P30_H3
      P12_H3_d2 P12_H3_d6 P12_H3_d10 P20_H3_d2 P20_H3_d6 P20_H3_d10 P30_H3_d2 P30_H3_d6 P30_H3_d10
      a0_val a1_val a2_val a3_val a4_val
    push_cast; change _ = (-179719537172175 / 1048576 : ℂ) + (-20367922199625 / 262144 : ℂ) * s5C
    linear_combination ((-123390186744825 / 8388608 : ℂ) * s5C ^ 3 + (-1776905041606695 / 33554432 : ℂ) * s5C ^ 2 + (-397428742976265 / 8388608 : ℂ) * s5C + (382737379018995 / 8388608 : ℂ)) * s5C_sq
  · rw [S32_dd_33_embed3, J2_q2, J6_q2, J10_q2]
    unfold T30_H3 P12_H3 P20_H3 P30_H3 Q10_H3 Q18_H3 Q28_H3 a0_val a1_val a2_val a3_val a4_val
    push_cast; change _ = (-179719537172175 / 1048576 : ℂ) + (20367922199625 / 262144 : ℂ) * s5C
    linear_combination ((-85545273238425 / 8388608 : ℂ) * s5C ^ 3 + (-2651903470391175 / 33554432 : ℂ) * s5C ^ 2 + (-356833064923335 / 8388608 : ℂ) * s5C + (-633929178367485 / 8388608 : ℂ)) * s5C_sq
  · left
    have hpos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    have hsq : Real.sqrt 5 ^ 2 = 5 := Z5.sqrt5_sq_R
    refine ⟨by norm_num, by linarith, by nlinarith⟩

theorem q3_isRealConicalA1Node : IsRealConicalA1Node q3C := by
  have hquad : (y3R : ℂ) ^ 4 - 22 * (y3R : ℂ) ^ 2 + 41 = 0 := by
    have h4 : (y3R : ℂ) ^ 4 = ((y3R : ℂ) ^ 2) ^ 2 := by ring
    rw [h4, y3C_sq]; linear_combination 16 * s5C_sq
  refine line_isRealConicalA1Node y3R ?_ ?_
    ((-339135851918848359375 / 134217728 : ℝ) + (151666163698971796875 / 134217728 : ℝ) * Real.sqrt 5)
    ((12170754897785859375 / 2097152 : ℝ) + (-5442927057771328125 / 2097152 : ℝ) * Real.sqrt 5)
    ((-112096987372861115625 / 2097152 : ℝ) + (50131296767724046875 / 2097152 : ℝ) * Real.sqrt 5)
    ?_ ?_ ?_ ?_
  · rw [S32_line_factored, hquad]; ring
  · rw [S32_d_1_line]; exact F_line_d_eq_zero_of_quad hquad
  · rw [S32_dd_11_line, F_line_dd_even, y3C_sq]; push_cast; change _ = (-339135851918848359375 / 134217728 : ℂ) + (151666163698971796875 / 134217728 : ℂ) * s5C
    linear_combination ((34390303168446225 / 274877906944 : ℂ) * s5C ^ 13 + (-1784411873853233625 / 549755813888 : ℂ) * s5C ^ 12 + (10420060560417533025 / 274877906944 : ℂ) * s5C ^ 11 + (-36040680443249507025 / 137438953472 : ℂ) * s5C ^ 10 + (40801537365458995125 / 34359738368 : ℂ) * s5C ^ 9 + (-2013176711834375212125 / 549755813888 : ℂ) * s5C ^ 8 + (1060328342575197320625 / 137438953472 : ℂ) * s5C ^ 7 + (-185120767839964831875 / 17179869184 : ℂ) * s5C ^ 6 + (2647331846399782166625 / 274877906944 : ℂ) * s5C ^ 5 + (-4766992318714769017875 / 549755813888 : ℂ) * s5C ^ 4 + (6947341046960547358125 / 274877906944 : ℂ) * s5C ^ 3 + (-11559253731273577704375 / 137438953472 : ℂ) * s5C ^ 2 + (30005543525701215346875 / 137438953472 : ℂ) * s5C + (-277008518370506732184375 / 549755813888 : ℂ)) * s5C_sq
  · rw [S32_dd_22_line, J2_q3, J6_q3, J10_q3, y3C_sq]
    unfold J6_xx_line J10_xx_line S32_H3_d2 S32_H3_d6 S32_H3_d10 P12_H3 P20_H3 P30_H3
      P12_H3_d2 P12_H3_d6 P12_H3_d10 P20_H3_d2 P20_H3_d6 P20_H3_d10 P30_H3_d2 P30_H3_d6 P30_H3_d10
      a0_val a1_val a2_val a3_val a4_val
    push_cast; change _ = (12170754897785859375 / 2097152 : ℂ) + (-5442927057771328125 / 2097152 : ℂ) * s5C
    linear_combination ((-242716233939410231 / 125829120 : ℂ) * s5C ^ 14 + (14463083344734678594187247 / 61847529062400 : ℂ) * s5C ^ 13 + (-169635405728479702432950529 / 20615843020800 : ℂ) * s5C ^ 12 + (836058765411775452638812721 / 6184752906240 : ℂ) * s5C ^ 11 + (-11851105040754256420025013131 / 10307921510400 : ℂ) * s5C ^ 10 + (18596447705806295362737518819 / 4123168604160 : ℂ) * s5C ^ 9 + (1105056313451017551965852511 / 6871947673600 : ℂ) * s5C ^ 8 + (-956953523115965904739033925101 / 15461882265600 : ℂ) * s5C ^ 7 + (49956333297640190399404567141 / 343597383680 : ℂ) * s5C ^ 6 + (10957866795511377260997716190953 / 61847529062400 : ℂ) * s5C ^ 5 + (-3724123526351651757402144463387 / 4123168604160 : ℂ) * s5C ^ 4 + (124638387350165404257895890537 / 687194767360 : ℂ) * s5C ^ 3 + (1243727638274951984041995358251 / 687194767360 : ℂ) * s5C ^ 2 + (-232249651707556306129318073061 / 274877906944 : ℂ) * s5C + (-280823671001673010502953268607 / 274877906944 : ℂ)) * s5C_sq
  · rw [S32_dd_33_embed3, J2_q3, J6_q3, J10_q3]
    unfold T30_H3 P12_H3 P20_H3 P30_H3 Q10_H3 Q18_H3 Q28_H3 a0_val a1_val a2_val a3_val a4_val
    push_cast; change _ = (-112096987372861115625 / 2097152 : ℂ) + (50131296767724046875 / 2097152 : ℂ) * s5C
    linear_combination ((23763054604999407903412207 / 61847529062400 : ℂ) * s5C ^ 13 + (-23763054604999407903412207 / 1374389534720 : ℂ) * s5C ^ 12 + (9466002556404610030286581109 / 30923764531200 : ℂ) * s5C ^ 11 + (-26323288022666428181546449291 / 10307921510400 : ℂ) * s5C ^ 10 + (53747241903875481683823122021 / 6871947673600 : ℂ) * s5C ^ 9 + (158999154194311649363977262431 / 6871947673600 : ℂ) * s5C ^ 8 + (-642742354076655774538410895081 / 3092376453120 : ℂ) * s5C ^ 7 + (365220030299870469974901772121 / 1717986918400 : ℂ) * s5C ^ 6 + (84077230895633113878554357135593 / 61847529062400 : ℂ) * s5C ^ 5 + (-60298992989005621016345799058439 / 20615843020800 : ℂ) * s5C ^ 4 + (-1981331154949428305344728830423 / 687194767360 : ℂ) * s5C ^ 3 + (6904781093057113949532198007659 / 687194767360 : ℂ) * s5C ^ 2 + (153779429625301016567049638619 / 274877906944 : ℂ) * s5C + (-2720798612300659060319709534975 / 274877906944 : ℂ)) * s5C_sq
  · right
    have hpos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    have hsq : Real.sqrt 5 ^ 2 = 5 := Z5.sqrt5_sq_R
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-! ### 5. Exact Stabilizers in `2I × 2I` and Orbit-Stabilizer Cardinalities (`12,600`) -/

private lemma stab_proj_eq_imp {p : C4} {u v : Fin 120} (hI2 : I2 p ≠ 0)
    (h : ProjEq (T_act u v p) p) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      qmulC (qmulC (qconjC p) (G120_C u)) p = fun i => s * I2 p * G120_C v i := by
  rcases h with ⟨c, _, hc⟩
  have hfn : T_act u v p = fun i => c * p i := funext hc
  have hnorm : I2 (T_act u v p) = I2 p := I2_T_act u v p
  rw [hfn, I2_homog] at hnorm
  have hc2 : c ^ 2 = 1 := by
    have : (c ^ 2 - 1) * I2 p = 0 := by linear_combination hnorm
    have h0 := (mul_eq_zero.mp this).resolve_right hI2
    linear_combination h0
  have hcs : c = 1 ∨ c = -1 := by
    have : (c - 1) * (c + 1) = 0 := by linear_combination hc2
    rcases mul_eq_zero.mp this with h1 | h2
    · left; linear_combination h1
    · right; linear_combination h2
  refine ⟨c, hcs, ?_⟩
  have hv_mul := congrArg (fun z => qmulC z (G120_C v)) hfn
  unfold T_act at hv_mul
  have hv_cancel : qmulC (qmulC (qmulC (G120_C u) p) (qconjC (G120_C v))) (G120_C v) = qmulC (G120_C u) p := by
    have h := qmulC_qconj_right (qconjC (G120_C v))
      (by simp only [qnorm2C, qdotC, qconjC]; have hn := G120_qnorm2C v; unfold qnorm2C qdotC at hn; linear_combination hn)
      (qmulC (G120_C u) p)
    rw [qconjC_qconj] at h; exact h
  rw [hv_cancel, qmulC_smul_left] at hv_mul
  have hp_mul := congrArg (fun z => qmulC (qconjC p) z) hv_mul
  rw [← qmulC_assoc, qmulC_smul_right, ← qmulC_assoc] at hp_mul
  have hp_norm : qmulC (qconjC p) p = fun i => I2 p * G120_C idx_1 i := by
    rw [G120_C_idx_1]; ext i; fin_cases i <;> simp [qmulC, qconjC, I2, qnorm2C, qdotC] <;> ring
  rw [hp_norm, qmulC_smul_left, qmulC_idx_1_left] at hp_mul
  ext i; have hi := congrFun hp_mul i; linear_combination hi

-- 5A. Stabilizer of p1 in Z5: only u ∈ {idx_1, idx_neg1}, v ∈ {u, gneg u} (size 4 => 3,600)
private def q4z5_smul (k : ℤ) (a : Q4Z5) : Q4Z5 :=
  ⟨Z5.smul k a.c0, Z5.smul k a.c1, Z5.smul k a.c2, Z5.smul k a.c3⟩

private def p1_conj_Z5 (u : Fin 120) : Q4Z5 :=
  let p1Q : Q4Z5 := ⟨⟨10, 0⟩, ⟨3, 1⟩, ⟨3, -1⟩, ⟨0, 0⟩⟩
  let p1Qc : Q4Z5 := ⟨⟨10, 0⟩, ⟨-3, -1⟩, ⟨-3, 1⟩, ⟨0, 0⟩⟩
  (p1Qc.qmulRaw (G120_Z5 u)).qmulRaw p1Q

private def p1_conj_match_pos (u : Fin 120) : Bool :=
  (List.finRange 120).any fun v => p1_conj_Z5 u == q4z5_smul 128 (G120_Z5 v)

private def p1_conj_match_neg (u : Fin 120) : Bool :=
  (List.finRange 120).any fun v => p1_conj_Z5 u == q4z5_smul (-128) (G120_Z5 v)

private lemma p1_conj_match_iff (u : Fin 120) :
    (p1_conj_match_pos u = true ∨ p1_conj_match_neg u = true) ↔ (u = idx_1 ∨ u = idx_neg1) := by
  revert u; decide

private lemma p1_conj_Z5_toC (u : Fin 120) (i : Fin 4) :
    ((p1_conj_Z5 u).coord i).toC / 4 = qmulC (qmulC (qconjC p1C) (G120_C u)) p1C i := by
  have hraw : (fun k => ((p1_conj_Z5 u).coord k).toC) =
      fun k => 4 * qmulC (qmulC (qconjC p1C) (G120_C u)) p1C k := by
    have hqmul : ∀ a b : Q4Z5, (fun k => ((a.qmulRaw b).coord k).toC) =
        qmulC (fun k => (a.coord k).toC) (fun k => (b.coord k).toC) := fun a b => by
      ext k; fin_cases k <;> simp [Q4Z5.qmulRaw, Q4Z5.coord, qmulC, Z5.toC_add, Z5.toC_sub, Z5.toC_mul]
    unfold p1_conj_Z5
    rw [hqmul, hqmul]
    have hp1 : (fun k => ((⟨⟨10, 0⟩, ⟨3, 1⟩, ⟨3, -1⟩, ⟨0, 0⟩⟩ : Q4Z5).coord k).toC) = p1C := by
      ext k; fin_cases k <;> simp [Q4Z5.coord, p1C_val, Z5.toC, Z5.toR, s5C, sub_eq_add_neg]
    have hp1c : (fun k => ((⟨⟨10, 0⟩, ⟨-3, -1⟩, ⟨-3, 1⟩, ⟨0, 0⟩⟩ : Q4Z5).coord k).toC) = qconjC p1C := by
      ext k; fin_cases k <;> simp [Q4Z5.coord, qconjC, p1C_val, Z5.toC, Z5.toR, s5C] <;> ring
    have hu : (fun k => ((G120_Z5 u).coord k).toC) = fun k => 4 * G120_C u k := by
      ext k; fin_cases k <;> simp [G120_C, Q4Z5.toC4_eq, Q4Z5.coord] <;> ring
    rw [hp1, hp1c, hu, qmulC_smul_right, qmulC_smul_left]
  linear_combination (congrFun hraw i) / 4

private lemma T_act_pm1 (u v : Fin 120) (p : C4)
    (hu : u = idx_1 ∨ u = idx_neg1) (hv : v = u ∨ v = gneg u) :
    ProjEq (T_act u v p) p := by
  have hneg_act : ∀ a b : Fin 120, T_act a (gneg b) p = fun i => (-1 : ℂ) * T_act a b p i := fun a b => by
    unfold T_act; rw [G120_C_gneg]
    have hq : qconjC (qnegC (G120_C b)) = fun i => (-1 : ℂ) * qconjC (G120_C b) i := by
      ext i; fin_cases i <;> simp [qconjC, qnegC]
    rw [hq, qmulC_smul_right]
  have hneg1_id : T_act idx_neg1 idx_neg1 p = p := by
    unfold T_act; rw [G120_C_idx_neg1]
    ext i; fin_cases i <;> simp [qmulC, qconjC]
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · rw [T_act_id]; exact ProjEq.refl p
  · rw [hneg_act, T_act_id]; exact ⟨-1, by norm_num, fun _ => rfl⟩
  · rw [hneg1_id]; exact ProjEq.refl p
  · rw [hneg_act, hneg1_id]; exact ⟨-1, by norm_num, fun _ => rfl⟩

lemma stab_p1_iff (u v : Fin 120) :
    ProjEq (T_act u v p1C) p1C ↔ (u = idx_1 ∨ u = idx_neg1) ∧ (v = u ∨ v = gneg u) := by
  constructor
  · intro h
    obtain ⟨s, hs, hq⟩ := stab_proj_eq_imp (by rw [I2_p1]; norm_num) h
    have hZ : p1_conj_Z5 u = if s = 1 then q4z5_smul 128 (G120_Z5 v) else q4z5_smul (-128) (G120_Z5 v) := by
      have hc : ∀ i : Fin 4, (p1_conj_Z5 u).coord i =
          (if s = 1 then q4z5_smul 128 (G120_Z5 v) else q4z5_smul (-128) (G120_Z5 v)).coord i := fun i => by
        apply Z5.toC_injective
        have hi := congrFun hq i
        rw [← p1_conj_Z5_toC u i, I2_p1] at hi
        have hcoord : G120_C v i = ((G120_Z5 v).coord i).toC / 4 := by simp [G120_C, Q4Z5.toC4_eq]
        rw [hcoord] at hi
        rcases hs with rfl | rfl
        · simp only [↓reduceIte]
          fin_cases i <;> (simp [q4z5_smul, Q4Z5.coord, Z5.toC_smul] at hi ⊢; linear_combination 4 * hi)
        · have hne : (-1 : ℂ) ≠ 1 := by norm_num
          rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
          fin_cases i <;> (simp [q4z5_smul, Q4Z5.coord, Z5.toC_smul] at hi ⊢; linear_combination 4 * hi)
      ext
      · exact congrArg Z5.a (hc 0)
      · exact congrArg Z5.b (hc 0)
      · exact congrArg Z5.a (hc 1)
      · exact congrArg Z5.b (hc 1)
      · exact congrArg Z5.a (hc 2)
      · exact congrArg Z5.b (hc 2)
      · exact congrArg Z5.a (hc 3)
      · exact congrArg Z5.b (hc 3)
    have hmatch : p1_conj_match_pos u = true ∨ p1_conj_match_neg u = true := by
      rcases hs with rfl | rfl
      · left; simp only [↓reduceIte] at hZ
        unfold p1_conj_match_pos; rw [List.any_eq_true]
        exact ⟨v, List.mem_finRange v, by rw [hZ]; simp⟩
      · right
        have hne : (-1 : ℂ) ≠ 1 := by norm_num
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne)] at hZ
        unfold p1_conj_match_neg; rw [List.any_eq_true]
        exact ⟨v, List.mem_finRange v, by rw [hZ]; simp⟩
    have hu : u = idx_1 ∨ u = idx_neg1 := (p1_conj_match_iff u).mp hmatch
    refine ⟨hu, ?_⟩
    have hcomm : p1_conj_Z5 u = q4z5_smul 128 (G120_Z5 u) := by
      rcases hu with rfl | rfl <;> decide
    rw [hcomm] at hZ
    rcases hs with rfl | rfl
    · left; simp only [↓reduceIte] at hZ
      apply G120_Z5_injective
      have h1 : ∀ i : Fin 4, (q4z5_smul 128 (G120_Z5 u)).coord i = (q4z5_smul 128 (G120_Z5 v)).coord i := fun i => by rw [hZ]
      ext
      · have := congrArg Z5.a (h1 0); simp [q4z5_smul, Q4Z5.coord, Z5.smul] at this; omega
      · have := congrArg Z5.b (h1 0); simp [q4z5_smul, Q4Z5.coord, Z5.smul] at this; omega
      · have := congrArg Z5.a (h1 1); simp [q4z5_smul, Q4Z5.coord, Z5.smul] at this; omega
      · have := congrArg Z5.b (h1 1); simp [q4z5_smul, Q4Z5.coord, Z5.smul] at this; omega
      · have := congrArg Z5.a (h1 2); simp [q4z5_smul, Q4Z5.coord, Z5.smul] at this; omega
      · have := congrArg Z5.b (h1 2); simp [q4z5_smul, Q4Z5.coord, Z5.smul] at this; omega
      · have := congrArg Z5.a (h1 3); simp [q4z5_smul, Q4Z5.coord, Z5.smul] at this; omega
      · have := congrArg Z5.b (h1 3); simp [q4z5_smul, Q4Z5.coord, Z5.smul] at this; omega
    · right
      have hne : (-1 : ℂ) ≠ 1 := by norm_num
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne)] at hZ
      apply G120_C_injective; rw [G120_C_gneg]
      have h1 : ∀ i : Fin 4, (q4z5_smul 128 (G120_Z5 u)).coord i = (q4z5_smul (-128) (G120_Z5 v)).coord i := fun i => by rw [hZ]
      have hneg_c : ∀ i : Fin 4, (G120_Z5 v).coord i = -((G120_Z5 u).coord i) := fun i => by
        have hi := h1 i
        fin_cases i <;>
          (ext <;> [have := congrArg Z5.a hi; have := congrArg Z5.b hi] <;>
            simp only [q4z5_smul, Q4Z5.coord, Z5.smul] at this ⊢ <;>
            change _ = -_ <;> omega)
      ext i; simp only [G120_C, Q4Z5.toC4_eq, qnegC, hneg_c i, Z5.toC_neg]; ring
  · rintro ⟨hu, hv⟩; exact T_act_pm1 u v p1C hu hv

-- 5B. Stabilizer of p2 in Z5_14: only u ∈ {idx_1, idx_neg1}, v ∈ {u, gneg u} (size 4 => 3,600)
private structure Q4Z5_14 where
  c0 : Z5_14
  c1 : Z5_14
  c2 : Z5_14
  c3 : Z5_14
  deriving DecidableEq

private def Q4Z5_14.coord (a : Q4Z5_14) : Fin 4 → Z5_14
  | 0 => a.c0 | 1 => a.c1 | 2 => a.c2 | 3 => a.c3

private def Q4Z5_14.qmul (a b : Q4Z5_14) : Q4Z5_14 :=
  ⟨a.c0 * b.c0 - a.c1 * b.c1 - a.c2 * b.c2 - a.c3 * b.c3,
   a.c0 * b.c1 + a.c1 * b.c0 + a.c2 * b.c3 - a.c3 * b.c2,
   a.c0 * b.c2 - a.c1 * b.c3 + a.c2 * b.c0 + a.c3 * b.c1,
   a.c0 * b.c3 + a.c1 * b.c2 - a.c2 * b.c1 + a.c3 * b.c0⟩

private def Q4Z5_14.ofQ4Z5 (a : Q4Z5) : Q4Z5_14 :=
  ⟨Z5_14.ofZ5 a.c0, Z5_14.ofZ5 a.c1, Z5_14.ofZ5 a.c2, Z5_14.ofZ5 a.c3⟩

private def p2_conj_Z5_14 (u : Fin 120) : Q4Z5_14 :=
  let p2Q : Q4Z5_14 := ⟨⟨2, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩
  let p2Qc : Q4Z5_14 := ⟨⟨2, 0, 0, 0⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, 0, 0⟩⟩
  Q4Z5_14.qmul (Q4Z5_14.qmul p2Qc (Q4Z5_14.ofQ4Z5 (G120_Z5 u))) p2Q

private def noSqrt14_Z5_14 (x : Z5_14) : Bool := x.c == 0 && x.d == 0
private def noSqrt14_Q4 (q : Q4Z5_14) : Bool :=
  noSqrt14_Z5_14 q.c0 && noSqrt14_Z5_14 q.c1 && noSqrt14_Z5_14 q.c2 && noSqrt14_Z5_14 q.c3

private def p2_no14_match (u : Fin 120) : Bool :=
  noSqrt14_Q4 (p2_conj_Z5_14 u) &&
  ((List.finRange 120).any fun v =>
    let q := p2_conj_Z5_14 u
    let g := G120_Z5 v
    (q.c0 == Z5_14.smul 32 (Z5_14.ofZ5 g.c0) && q.c1 == Z5_14.smul 32 (Z5_14.ofZ5 g.c1) &&
     q.c2 == Z5_14.smul 32 (Z5_14.ofZ5 g.c2) && q.c3 == Z5_14.smul 32 (Z5_14.ofZ5 g.c3)) ||
    (q.c0 == Z5_14.smul (-32) (Z5_14.ofZ5 g.c0) && q.c1 == Z5_14.smul (-32) (Z5_14.ofZ5 g.c1) &&
     q.c2 == Z5_14.smul (-32) (Z5_14.ofZ5 g.c2) && q.c3 == Z5_14.smul (-32) (Z5_14.ofZ5 g.c3)))

private lemma p2_no14_match_iff (u : Fin 120) :
    p2_no14_match u = true ↔ (u = idx_1 ∨ u = idx_neg1) := by revert u; decide

private lemma Q4Z5_14_qmul_toC (a b : Q4Z5_14) :
    (fun i => ((Q4Z5_14.qmul a b).coord i).toC) = qmulC (fun i => (a.coord i).toC) (fun i => (b.coord i).toC) := by
  ext i
  fin_cases i <;> simp [Q4Z5_14.qmul, Q4Z5_14.coord, qmulC, Z5_14.toC_add, Z5_14.toC_sub, Z5_14.toC_mul]

private lemma p2_conj_Z5_14_toC (u : Fin 120) (i : Fin 4) :
    ((p2_conj_Z5_14 u).coord i).toC / 4 = qmulC (qmulC (qconjC p2C) (G120_C u)) p2C i := by
  have hraw : (fun k => ((p2_conj_Z5_14 u).coord k).toC) =
      fun k => 4 * qmulC (qmulC (qconjC p2C) (G120_C u)) p2C k := by
    unfold p2_conj_Z5_14
    rw [Q4Z5_14_qmul_toC, Q4Z5_14_qmul_toC]
    have hp2 : (fun k => ((⟨⟨2, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩ : Q4Z5_14).coord k).toC) = p2C := by
      ext k; fin_cases k <;> simp [Q4Z5_14.coord, p2C_val, Z5_14.toC, Z5_14.toR, s14C]
    have hp2c : (fun k => ((⟨⟨2, 0, 0, 0⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, 0, 0⟩⟩ : Q4Z5_14).coord k).toC) = qconjC p2C := by
      ext k; fin_cases k <;> simp [Q4Z5_14.coord, qconjC, p2C_val, Z5_14.toC, Z5_14.toR, s14C]
    have hu : (fun k => ((Q4Z5_14.ofQ4Z5 (G120_Z5 u)).coord k).toC) = fun k => 4 * G120_C u k := by
      ext k; fin_cases k <;>
        simp [Q4Z5_14.ofQ4Z5, Q4Z5_14.coord, G120_C, Q4Z5.toC4_eq, Q4Z5.coord, Z5_14.toC_ofZ5] <;> ring
    rw [hp2, hp2c, hu, qmulC_smul_right, qmulC_smul_left]
  linear_combination (congrFun hraw i) / 4

lemma stab_p2_iff (u v : Fin 120) :
    ProjEq (T_act u v p2C) p2C ↔ (u = idx_1 ∨ u = idx_neg1) ∧ (v = u ∨ v = gneg u) := by
  constructor
  · intro h
    obtain ⟨s, hs, hq⟩ := stab_proj_eq_imp (by rw [I2_p2]; norm_num) h
    have hZ : ∀ i : Fin 4, (p2_conj_Z5_14 u).coord i =
        if s = 1 then Z5_14.smul 32 (Z5_14.ofZ5 ((G120_Z5 v).coord i))
        else Z5_14.smul (-32) (Z5_14.ofZ5 ((G120_Z5 v).coord i)) := fun i => by
      apply Z5_14.toC_injective
      have hi := congrFun hq i
      rw [← p2_conj_Z5_14_toC u i, I2_p2] at hi
      have hcoord : G120_C v i = ((G120_Z5 v).coord i).toC / 4 := by simp [G120_C, Q4Z5.toC4_eq]
      rw [hcoord] at hi
      rcases hs with rfl | rfl
      · simp only [↓reduceIte, Z5_14.toC_smul, Z5_14.toC_ofZ5]; push_cast; linear_combination 4 * hi
      · have hne : (-1 : ℂ) ≠ 1 := by norm_num
        simp only [hne, ↓reduceIte, Z5_14.toC_smul, Z5_14.toC_ofZ5]; push_cast; linear_combination 4 * hi
    have hno14 : noSqrt14_Q4 (p2_conj_Z5_14 u) = true := by
      have hc : ∀ i : Fin 4, noSqrt14_Z5_14 ((p2_conj_Z5_14 u).coord i) = true := fun i => by
        rw [hZ i]; split_ifs <;> simp [noSqrt14_Z5_14, Z5_14.smul, Z5_14.ofZ5]
      simp only [noSqrt14_Q4, Bool.and_eq_true]
      exact ⟨⟨⟨hc 0, hc 1⟩, hc 2⟩, hc 3⟩
    have hm : p2_no14_match u = true := by
      unfold p2_no14_match; rw [Bool.and_eq_true]
      refine ⟨hno14, ?_⟩
      rw [List.any_eq_true]
      refine ⟨v, List.mem_finRange v, ?_⟩
      rcases hs with rfl | rfl
      · simp only [↓reduceIte] at hZ
        have h0 := hZ 0; have h1 := hZ 1; have h2 := hZ 2; have h3 := hZ 3
        simp [Q4Z5_14.coord, Q4Z5.coord] at h0 h1 h2 h3
        simp [h0, h1, h2, h3]
      · have hne : (-1 : ℂ) ≠ 1 := by norm_num
        have h0 := hZ 0; have h1 := hZ 1; have h2 := hZ 2; have h3 := hZ 3
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne)] at h0 h1 h2 h3
        simp [Q4Z5_14.coord, Q4Z5.coord] at h0 h1 h2 h3
        simp [h0, h1, h2, h3]
    have hu : u = idx_1 ∨ u = idx_neg1 := (p2_no14_match_iff u).mp hm
    refine ⟨hu, ?_⟩
    have hcomm : p2_conj_Z5_14 u =
        ⟨Z5_14.smul 32 (Z5_14.ofZ5 (G120_Z5 u).c0), Z5_14.smul 32 (Z5_14.ofZ5 (G120_Z5 u).c1),
         Z5_14.smul 32 (Z5_14.ofZ5 (G120_Z5 u).c2), Z5_14.smul 32 (Z5_14.ofZ5 (G120_Z5 u).c3)⟩ := by
      rcases hu with rfl | rfl <;> decide
    rcases hs with rfl | rfl
    · left
      apply G120_Z5_injective
      have hcoord_eq : ∀ i : Fin 4, (G120_Z5 v).coord i = (G120_Z5 u).coord i := fun i => by
        have h1 := hZ i; simp only [↓reduceIte] at h1
        have h2 : (p2_conj_Z5_14 u).coord i = Z5_14.smul 32 (Z5_14.ofZ5 ((G120_Z5 u).coord i)) := by
          rw [hcomm]; fin_cases i <;> rfl
        rw [h2] at h1
        ext
        · have := congrArg Z5_14.a h1; simp [Z5_14.smul, Z5_14.ofZ5] at this; omega
        · have := congrArg Z5_14.b h1; simp [Z5_14.smul, Z5_14.ofZ5] at this; omega
      ext
      · exact congrArg Z5.a (hcoord_eq 0)
      · exact congrArg Z5.b (hcoord_eq 0)
      · exact congrArg Z5.a (hcoord_eq 1)
      · exact congrArg Z5.b (hcoord_eq 1)
      · exact congrArg Z5.a (hcoord_eq 2)
      · exact congrArg Z5.b (hcoord_eq 2)
      · exact congrArg Z5.a (hcoord_eq 3)
      · exact congrArg Z5.b (hcoord_eq 3)
    · right
      apply G120_C_injective; rw [G120_C_gneg]
      have hcoord_eq : ∀ i : Fin 4, (G120_Z5 v).coord i = -((G120_Z5 u).coord i) := fun i => by
        have h1 := hZ i
        have hne : (-1 : ℂ) ≠ 1 := by norm_num
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne)] at h1
        have h2 : (p2_conj_Z5_14 u).coord i = Z5_14.smul 32 (Z5_14.ofZ5 ((G120_Z5 u).coord i)) := by
          rw [hcomm]; fin_cases i <;> rfl
        rw [h2] at h1
        ext
        · have := congrArg Z5_14.a h1
          simp [Z5_14.smul, Z5_14.ofZ5] at this
          change ((G120_Z5 v).coord i).a = -((G120_Z5 u).coord i).a; omega
        · have := congrArg Z5_14.b h1
          simp [Z5_14.smul, Z5_14.ofZ5] at this
          change ((G120_Z5 v).coord i).b = -((G120_Z5 u).coord i).b; omega
      ext i; simp only [G120_C, Q4Z5.toC4_eq, qnegC, hcoord_eq i, Z5.toC_neg]; ring
  · rintro ⟨hu, hv⟩; exact T_act_pm1 u v p2C hu hv

-- 5C. Unified Stabilizer for ALL boundary orbits q = ![1, y, 0, 0] with z = y^2/(1+y^2)^2 ∉ {0, 1/9, 1/5, 1/4}!
private def isBadLineRoot (w : Fin 60) : Bool :=
  if w.val == 0 || w.val == 1 then true
  else
    let q := V60_Z5 w
    let a2 := q.c0 * q.c0
    let b2 := q.c1 * q.c1
    let s := a2 + b2
    let p := a2 * b2
    let s2 := s * s
    (s != 0) && (p == 0 || Z5.smul 9 p == s2 || Z5.smul 5 p == s2 || Z5.smul 4 p == s2)

private lemma all_V60_line_roots_classified (w : Fin 60) : isBadLineRoot w = true := by revert w; decide

private lemma line_only_two_mirrors {y : ℂ} (hy0 : y ≠ 0) (_hy1 : 1 + y ^ 2 ≠ 0)
    (hz9 : 9 * y ^ 2 ≠ (1 + y ^ 2) ^ 2)
    (hz5 : 5 * y ^ 2 ≠ (1 + y ^ 2) ^ 2)
    (hz4 : 4 * y ^ 2 ≠ (1 + y ^ 2) ^ 2)
    (w : Fin 60) (hw0 : w.val ≠ 0) (hw1 : w.val ≠ 1) :
    qdotC (V60_C w) (embed3 ![1, y, 0]) ≠ 0 := by
  intro hdot
  have hcls := all_V60_line_roots_classified w
  unfold isBadLineRoot at hcls
  have hneq : (w.val == 0 || w.val == 1) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨hw0, hw1⟩
  rw [hneq] at hcls; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, beq_iff_eq] at hcls
  rcases hcls with ⟨hs_ne, hcases⟩
  set a : ℂ := ((V60_Z5 w).c0).toC
  set b : ℂ := ((V60_Z5 w).c1).toC
  have hlin : a + b * y = 0 := by
    have h0 : V60_C w 0 = a / 4 := by simp [V60_C, Q4Z5.toC4_eq, Q4Z5.coord, a]
    have h1 : V60_C w 1 = b / 4 := by simp [V60_C, Q4Z5.toC4_eq, Q4Z5.coord, b]
    unfold qdotC at hdot; simp only [embed3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, mul_zero, add_zero, mul_one] at hdot
    rw [h0, h1] at hdot; linear_combination 4 * hdot
  have hab_ne : a ^ 2 + b ^ 2 ≠ 0 := by
    intro h0; apply hs_ne
    have hZ : ((V60_Z5 w).c0 * (V60_Z5 w).c0 + (V60_Z5 w).c1 * (V60_Z5 w).c1).toC = 0 := by
      simp only [Z5.toC_add, Z5.toC_mul]; linear_combination h0
    exact (Z5.toC_eq_zero_iff _).mp hZ
  have hb_ne : b ≠ 0 := by
    intro hb0
    have ha0 : a = 0 := by rw [hb0, zero_mul, add_zero] at hlin; exact hlin
    apply hab_ne; rw [ha0, hb0]; ring
  have ha_eq : a = -b * y := by linear_combination hlin
  have hs_eq : a ^ 2 + b ^ 2 = b ^ 2 * (1 + y ^ 2) := by rw [ha_eq]; ring
  have hp_eq : a ^ 2 * b ^ 2 = b ^ 4 * y ^ 2 := by rw [ha_eq]; ring
  have hb4_ne : b ^ 4 ≠ 0 := pow_ne_zero 4 hb_ne
  rcases hcases with ((hp0 | hp9) | hp5) | hp4
  · have hC : a ^ 2 * b ^ 2 = 0 := by
      have := congrArg Z5.toC hp0; simp only [Z5.toC_mul, Z5.toC_zero] at this; linear_combination this
    rw [hp_eq] at hC
    exact hy0 (by
      have hsq : y ^ 2 = 0 := (mul_eq_zero.mp hC).resolve_left hb4_ne
      by_contra h; exact pow_ne_zero 2 h hsq)
  · have hC : 9 * (a ^ 2 * b ^ 2) = (a ^ 2 + b ^ 2) ^ 2 := by
      have := congrArg Z5.toC hp9; simp only [Z5.toC_smul, Z5.toC_mul, Z5.toC_add] at this; push_cast at this; linear_combination this
    rw [hp_eq, hs_eq] at hC
    apply hz9; exact mul_left_cancel₀ hb4_ne (by linear_combination hC)
  · have hC : 5 * (a ^ 2 * b ^ 2) = (a ^ 2 + b ^ 2) ^ 2 := by
      have := congrArg Z5.toC hp5; simp only [Z5.toC_smul, Z5.toC_mul, Z5.toC_add] at this; push_cast at this; linear_combination this
    rw [hp_eq, hs_eq] at hC
    apply hz5; exact mul_left_cancel₀ hb4_ne (by linear_combination hC)
  · have hC : 4 * (a ^ 2 * b ^ 2) = (a ^ 2 + b ^ 2) ^ 2 := by
      have := congrArg Z5.toC hp4; simp only [Z5.toC_smul, Z5.toC_mul, Z5.toC_add] at this; push_cast at this; linear_combination this
    rw [hp_eq, hs_eq] at hC
    apply hz4; exact mul_left_cancel₀ hb4_ne (by linear_combination hC)

private def stabLineU_list : List (Fin 120) :=
  [idx_1, idx_neg1, idx_i, ⟨74, by decide⟩]

private def plane32_list : List (Fin 120 × Fin 120) := [(⟨0, by decide⟩, ⟨60, by decide⟩), (⟨0, by decide⟩, ⟨0, by decide⟩), (⟨0, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨61, by decide⟩), (⟨1, by decide⟩, ⟨1, by decide⟩), (⟨1, by decide⟩, ⟨61, by decide⟩), (⟨1, by decide⟩, ⟨0, by decide⟩), (⟨1, by decide⟩, ⟨60, by decide⟩), (⟨14, by decide⟩, ⟨74, by decide⟩), (⟨14, by decide⟩, ⟨14, by decide⟩), (⟨14, by decide⟩, ⟨59, by decide⟩), (⟨14, by decide⟩, ⟨119, by decide⟩), (⟨59, by decide⟩, ⟨59, by decide⟩), (⟨59, by decide⟩, ⟨119, by decide⟩), (⟨59, by decide⟩, ⟨14, by decide⟩), (⟨59, by decide⟩, ⟨74, by decide⟩), (⟨60, by decide⟩, ⟨0, by decide⟩), (⟨60, by decide⟩, ⟨60, by decide⟩), (⟨60, by decide⟩, ⟨61, by decide⟩), (⟨60, by decide⟩, ⟨1, by decide⟩), (⟨61, by decide⟩, ⟨61, by decide⟩), (⟨61, by decide⟩, ⟨1, by decide⟩), (⟨61, by decide⟩, ⟨60, by decide⟩), (⟨61, by decide⟩, ⟨0, by decide⟩), (⟨74, by decide⟩, ⟨14, by decide⟩), (⟨74, by decide⟩, ⟨74, by decide⟩), (⟨74, by decide⟩, ⟨119, by decide⟩), (⟨74, by decide⟩, ⟨59, by decide⟩), (⟨119, by decide⟩, ⟨119, by decide⟩), (⟨119, by decide⟩, ⟨59, by decide⟩), (⟨119, by decide⟩, ⟨74, by decide⟩), (⟨119, by decide⟩, ⟨14, by decide⟩)]

private def isAxisJK (idx : Fin 120) : Bool :=
  idx == idx_k || idx == gneg idx_k || idx == idx_j || idx == gneg idx_j

private def axis8_list : List (Fin 120) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨14, by decide⟩, ⟨59, by decide⟩,
   ⟨60, by decide⟩, ⟨61, by decide⟩, ⟨74, by decide⟩, ⟨119, by decide⟩]

private def axisJK_tgt (t : Fin 4) : Fin 120 :=
  match t with | 0 => idx_k | 1 => gneg idx_k | 2 => idx_j | 3 => gneg idx_j

private def isAxis1I (idx : Fin 120) : Bool :=
  idx == idx_1 || idx == gneg idx_1 || idx == idx_i || idx == gneg idx_i

private def axisJK_mul_1I_bool : Bool :=
  (List.finRange 4).all fun t1 =>
    (List.finRange 4).all fun t2 =>
      isAxis1I (gmul (axisJK_tgt t2) (gconj (axisJK_tgt t1)))

private lemma axisJK_mul_1I_true : axisJK_mul_1I_bool = true := by decide

private def plane32_check_a_bool : Bool :=
  let jk : Fin 120 := gmul idx_j (gconj idx_k)
  (List.finRange 120).all fun a =>
    !isAxis1I (gmul (gmul (gconj a) jk) a) || axis8_list.contains a

private lemma plane32_check_a_true : plane32_check_a_bool = true := by decide

private lemma plane32_a_in_axis8 (u v : Fin 120)
    (hk : isAxisJK (gmul (gmul (gconj u) idx_k) v) = true)
    (hj : isAxisJK (gmul (gmul (gconj u) idx_j) v) = true) :
    u ∈ axis8_list := by
  have h1 : ∃ t1 : Fin 4, gmul (gmul (gconj u) idx_k) v = axisJK_tgt t1 := by
    unfold isAxisJK at hk; simp only [Bool.or_eq_true, beq_iff_eq] at hk
    rcases hk with ((h | h) | h) | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  have h2 : ∃ t2 : Fin 4, gmul (gmul (gconj u) idx_j) v = axisJK_tgt t2 := by
    unfold isAxisJK at hj; simp only [Bool.or_eq_true, beq_iff_eq] at hj
    rcases hj with ((h | h) | h) | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  rcases h1 with ⟨t1, ht1⟩; rcases h2 with ⟨t2, ht2⟩
  have h1I : isAxis1I (gmul (axisJK_tgt t2) (gconj (axisJK_tgt t1))) = true := by
    have ha := List.all_eq_true.mp axisJK_mul_1I_true t1 (List.mem_finRange t1)
    exact List.all_eq_true.mp ha t2 (List.mem_finRange t2)
  have hprod : gmul (axisJK_tgt t2) (gconj (axisJK_tgt t1)) = gmul (gmul (gconj u) (gmul idx_j (gconj idx_k))) u := by
    rw [← ht1, ← ht2, gconj_gmul, gconj_gmul, gconj_gconj]
    rw [gmul_assoc, ← gmul_assoc v (gconj v), gmul_gconj_right, gmul_idx_1_left]
    rw [← gmul_assoc, ← gmul_assoc, gmul_assoc (gconj u) idx_j (gconj idx_k)]
  rw [hprod] at h1I
  have hc := List.all_eq_true.mp plane32_check_a_true u (List.mem_finRange u)
  simp only [h1I, Bool.not_true, Bool.false_or, List.contains_eq_mem, decide_eq_true_eq] at hc
  exact hc

private def plane32_check_mem_bool : Bool :=
  axis8_list.all fun a =>
    (List.finRange 4).all fun t =>
      let b := gmul (gmul (gconj idx_k) a) (axisJK_tgt t)
      !isAxisJK (gmul (gmul (gconj a) idx_j) b) || plane32_list.contains (a, b)

private lemma plane32_check_mem_true : plane32_check_mem_bool = true := by decide

private lemma plane32_mem_of_axis8 (a : Fin 120) (ha : a ∈ axis8_list) (t : Fin 4)
    (h : isAxisJK (gmul (gmul (gconj a) idx_j) (gmul (gmul (gconj idx_k) a) (axisJK_tgt t))) = true) :
    (a, gmul (gmul (gconj idx_k) a) (axisJK_tgt t)) ∈ plane32_list := by
  have h1 := List.all_eq_true.mp plane32_check_mem_true a ha
  have h2 := List.all_eq_true.mp h1 t (List.mem_finRange t)
  simp only [h, Bool.not_true, Bool.false_or, List.contains_eq_mem, decide_eq_true_eq] at h2
  exact h2

private def plane32_rev_bool : Bool :=
  plane32_list.all fun p =>
    isAxisJK (gmul (gmul (gconj p.1) idx_k) p.2) && isAxisJK (gmul (gmul (gconj p.1) idx_j) p.2)

private lemma plane32_rev_true : plane32_rev_bool = true := by decide

private lemma plane32_iff (u v : Fin 120) :
    (isAxisJK (gmul (gmul (gconj u) idx_k) v) = true ∧
     isAxisJK (gmul (gmul (gconj u) idx_j) v) = true) ↔ (u, v) ∈ plane32_list := by
  constructor
  · rintro ⟨hk, hj⟩
    have hu8 : u ∈ axis8_list := plane32_a_in_axis8 u v hk hj
    have hv_eq : ∃ t : Fin 4, v = gmul (gmul (gconj idx_k) u) (axisJK_tgt t) := by
      unfold isAxisJK at hk
      simp only [Bool.or_eq_true, beq_iff_eq] at hk
      have solve_v : ∀ tgt : Fin 120, gmul (gmul (gconj u) idx_k) v = tgt → v = gmul (gmul (gconj idx_k) u) tgt := by
        intro tgt ht
        have h1 := congrArg (fun z => gmul (gmul (gconj idx_k) u) z) ht
        have hcancel : gmul (gmul (gconj idx_k) u) (gmul (gconj u) idx_k) = idx_1 := by
          rw [gmul_assoc, ← gmul_assoc u, gmul_gconj_right, gmul_idx_1_left, gmul_gconj_left]
        rw [← gmul_assoc, hcancel, gmul_idx_1_left] at h1
        exact h1
      rcases hk with ((h | h) | h) | h
      · exact ⟨0, solve_v _ h⟩
      · exact ⟨1, solve_v _ h⟩
      · exact ⟨2, solve_v _ h⟩
      · exact ⟨3, solve_v _ h⟩
    rcases hv_eq with ⟨t, hv⟩
    rw [hv] at hj ⊢
    exact plane32_mem_of_axis8 u hu8 t hj
  · intro hmem
    have h1 := List.all_eq_true.mp plane32_rev_true (u, v) hmem
    exact Bool.and_eq_true_iff.mp h1

private def plane32_spec_bool : Bool :=
  plane32_list.all fun p =>
    let e0 := gmul (gmul p.1 idx_1) (gconj p.2)
    let e1 := gmul (gmul p.1 idx_i) (gconj p.2)
    let cGood := !((e0 == idx_1 && e1 == idx_i) || (e0 == gneg idx_1 && e1 == gneg idx_i)) ||
      (stabLineU_list.contains p.1 && (p.2 == p.1 || p.2 == gneg p.1))
    let cP1 := !(e0 == idx_1 || e0 == gneg idx_1) || (e1 == idx_i || e1 == gneg idx_i)
    let cP2 := !(e0 == idx_i || e0 == gneg idx_i) || (e1 == idx_1 || e1 == gneg idx_1)
    let cE0 := e0 == idx_1 || e0 == gneg idx_1 || e0 == idx_i || e0 == gneg idx_i
    cGood && cP1 && cP2 && cE0

private lemma plane32_spec_true : plane32_spec_bool = true := by decide

private lemma plane32_good (p : Fin 120 × Fin 120) (hp : p ∈ plane32_list) :
    ((gmul (gmul p.1 idx_1) (gconj p.2) = idx_1 ∧ gmul (gmul p.1 idx_i) (gconj p.2) = idx_i) ∨
     (gmul (gmul p.1 idx_1) (gconj p.2) = gneg idx_1 ∧ gmul (gmul p.1 idx_i) (gconj p.2) = gneg idx_i)) →
      p.1 ∈ stabLineU_list ∧ (p.2 = p.1 ∨ p.2 = gneg p.1) := by
  have h := List.all_eq_true.mp plane32_spec_true p hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
  · rcases h.1.1.1 with ⟨hbad, _⟩ | hok
    · rcases hbad with hb | hb <;> [exact absurd h0 hb; exact absurd h1 hb]
    · exact hok
  · rcases h.1.1.1 with ⟨_, hbad⟩ | hok
    · rcases hbad with hb | hb <;> [exact absurd h0 hb; exact absurd h1 hb]
    · exact hok

private lemma plane32_pair1 (p : Fin 120 × Fin 120) (hp : p ∈ plane32_list) :
    (gmul (gmul p.1 idx_1) (gconj p.2) = idx_1 ∨ gmul (gmul p.1 idx_1) (gconj p.2) = gneg idx_1) →
      (gmul (gmul p.1 idx_i) (gconj p.2) = idx_i ∨ gmul (gmul p.1 idx_i) (gconj p.2) = gneg idx_i) := by
  have h := List.all_eq_true.mp plane32_spec_true p hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    beq_eq_false_iff_ne, beq_iff_eq] at h
  rintro (h0 | h0)
  · rcases h.1.1.2 with ⟨hb, _⟩ | hok
    · exact absurd h0 hb
    · exact hok
  · rcases h.1.1.2 with ⟨_, hb⟩ | hok
    · exact absurd h0 hb
    · exact hok

private lemma plane32_pair2 (p : Fin 120 × Fin 120) (hp : p ∈ plane32_list) :
    (gmul (gmul p.1 idx_1) (gconj p.2) = idx_i ∨ gmul (gmul p.1 idx_1) (gconj p.2) = gneg idx_i) →
      (gmul (gmul p.1 idx_i) (gconj p.2) = idx_1 ∨ gmul (gmul p.1 idx_i) (gconj p.2) = gneg idx_1) := by
  have h := List.all_eq_true.mp plane32_spec_true p hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    beq_eq_false_iff_ne, beq_iff_eq] at h
  rintro (h0 | h0)
  · rcases h.1.2 with ⟨hb, _⟩ | hok
    · exact absurd h0 hb
    · exact hok
  · rcases h.1.2 with ⟨_, hb⟩ | hok
    · exact absurd h0 hb
    · exact hok

private lemma plane32_e0_cases (p : Fin 120 × Fin 120) (hp : p ∈ plane32_list) :
    gmul (gmul p.1 idx_1) (gconj p.2) = idx_1 ∨ gmul (gmul p.1 idx_1) (gconj p.2) = gneg idx_1 ∨
    gmul (gmul p.1 idx_1) (gconj p.2) = idx_i ∨ gmul (gmul p.1 idx_1) (gconj p.2) = gneg idx_i := by
  have h := List.all_eq_true.mp plane32_spec_true p hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h.2 with ((h1 | h2) | h3) | h4
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr h4))

private lemma stabLineU_comm (u : Fin 120) (hu : u ∈ stabLineU_list) :
    gmul u idx_i = gmul idx_i u := by revert u; decide

lemma stab_line_iff {y : ℂ} (hy0 : y ≠ 0) (hy1 : 1 + y ^ 2 ≠ 0) (hy_sq1 : y ^ 2 ≠ 1)
    (hz9 : 9 * y ^ 2 ≠ (1 + y ^ 2) ^ 2)
    (hz5 : 5 * y ^ 2 ≠ (1 + y ^ 2) ^ 2)
    (hz4 : 4 * y ^ 2 ≠ (1 + y ^ 2) ^ 2)
    (u v : Fin 120) :
    ProjEq (T_act u v (embed3 ![1, y, 0])) (embed3 ![1, y, 0]) ↔
      u ∈ stabLineU_list ∧ (v = u ∨ v = gneg u) := by
  let q : C4 := embed3 ![1, y, 0]
  constructor
  · intro h
    rcases h with ⟨c, hc, hce⟩
    have hfn : T_act u v q = fun i => c * q i := funext hce
    -- Both T_act (gconj u) (gconj v) e_k and e_j are orthogonal to q, hence must lie in {±e_j, ±e_k}!
    have hmir_orth : ∀ idx : Fin 120, (idx = idx_k ∨ idx = idx_j) →
        isAxisJK (gmul (gmul (gconj u) idx) v) = true := by
      intro idx hidx
      let r : Fin 120 := gmul (gmul (gconj u) idx) v
      have hrC : G120_C r = T_act (gconj u) (gconj v) (G120_C idx) := by
        unfold T_act r; rw [G120_C_gmul, G120_C_gmul, G120_C_gconj, G120_C_gconj, qconjC_qconj]
      have hdot : qdotC (G120_C r) q = 0 := by
        rw [hrC, ← qdotC_T_act, hfn]
        have hd0 : qdotC (G120_C idx) q = 0 := by
          rcases hidx with rfl | rfl
          · rw [G120_C_idx_k]; simp [qdotC, q, embed3]
          · rw [G120_C_idx_j]; simp [qdotC, q, embed3]
        rw [qdotC_smul_right, hd0, mul_zero]
      -- r is either w < 60 or w + 60, corresponding to ±V60_C w!
      by_cases hr60 : r.val < 60
      · let w : Fin 60 := ⟨r.val, hr60⟩
        have hwC : G120_C r = V60_C w := by simp [G120_C, G120_Z5, V60_C, hr60, w]
        rw [hwC] at hdot
        by_cases hw0 : w.val = 0
        · have hr_eq : r = idx_k := Fin.ext hw0
          change isAxisJK r = true; rw [hr_eq]; decide
        · by_cases hw1 : w.val = 1
          · have hr_eq : r = idx_j := Fin.ext hw1
            change isAxisJK r = true; rw [hr_eq]; decide
          · exact absurd hdot (line_only_two_mirrors hy0 hy1 hz9 hz5 hz4 w hw0 hw1)
      · let w : Fin 60 := ⟨r.val - 60, by omega⟩
        have hwC : G120_C r = qnegC (V60_C w) := by
          unfold G120_C G120_Z5 V60_C; simp only [hr60, ↓reduceDIte, Q4Z5.toC4_qneg, w]
        rw [hwC] at hdot
        have hdot' : qdotC (V60_C w) q = 0 := by
          unfold qdotC at hdot ⊢; simp only [qnegC] at hdot; linear_combination -hdot
        by_cases hw0 : w.val = 0
        · have hr_eq : r = gneg idx_k := Fin.ext (by change r.val = 60; dsimp [w] at hw0; omega)
          change isAxisJK r = true; rw [hr_eq]; decide
        · by_cases hw1 : w.val = 1
          · have hr_eq : r = gneg idx_j := Fin.ext (by change r.val = 61; dsimp [w] at hw1; omega)
            change isAxisJK r = true; rw [hr_eq]; decide
          · exact absurd hdot' (line_only_two_mirrors hy0 hy1 hz9 hz5 hz4 w hw0 hw1)
    have hmem : (u, v) ∈ plane32_list :=
      (plane32_iff u v).mp ⟨hmir_orth idx_k (Or.inl rfl), hmir_orth idx_j (Or.inr rfl)⟩
    have hgood := plane32_good (u, v) hmem
    have hpair1 := plane32_pair1 (u, v) hmem
    have hpair2 := plane32_pair2 (u, v) hmem
    have he0_cases := plane32_e0_cases (u, v) hmem
    -- Express T_act u v q = T_act u v e0 + y * T_act u v e1!
    have hq_decomp : q = fun i => G120_C idx_1 i + y * G120_C idx_i i := by
      rw [G120_C_idx_1, G120_C_idx_i]; ext i; fin_cases i <;> simp [q, embed3]
    have hTe0 : T_act u v (G120_C idx_1) = G120_C (gmul (gmul u idx_1) (gconj v)) := by
      unfold T_act; rw [G120_C_gmul, G120_C_gmul, G120_C_gconj]
    have hTe1 : T_act u v (G120_C idx_i) = G120_C (gmul (gmul u idx_i) (gconj v)) := by
      unfold T_act; rw [G120_C_gmul, G120_C_gmul, G120_C_gconj]
    have hTlin : T_act u v q = fun i =>
        G120_C (gmul (gmul u idx_1) (gconj v)) i + y * G120_C (gmul (gmul u idx_i) (gconj v)) i := by
      rw [hq_decomp, T_act_add, T_act_smul, hTe0, hTe1]
    have h0 := congrFun (hTlin.symm.trans hfn) 0
    have h1 := congrFun (hTlin.symm.trans hfn) 1
    simp only [q, embed3, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hG74 : G120_C (gneg idx_i) = fun i => if i = 1 then -1 else 0 := by
      rw [G120_C_gneg, G120_C_idx_i]; ext i; fin_cases i <;> simp [qnegC]
    have hG119 : G120_C (gneg idx_1) = fun i => if i = 0 then -1 else 0 := by
      rw [G120_C_gneg, G120_C_idx_1]; ext i; fin_cases i <;> simp [qnegC]
    rcases he0_cases with he0 | he0 | he0 | he0
    · rcases hpair1 (Or.inl he0) with he1 | he1
      · exact hgood (Or.inl ⟨he0, he1⟩)
      · rw [he0, he1, G120_C_idx_1, hG74] at h0 h1; simp at h0 h1
        have : 2 * y = 0 := by linear_combination y * h0 - h1
        exact absurd (by linear_combination this / 2 : y = 0) hy0
    · rcases hpair1 (Or.inr he0) with he1 | he1
      · rw [he0, he1, hG119, G120_C_idx_i] at h0 h1; simp at h0 h1
        have : 2 * y = 0 := by linear_combination h1 - y * h0
        exact absurd (by linear_combination this / 2 : y = 0) hy0
      · exact hgood (Or.inr ⟨he0, he1⟩)
    · rcases hpair2 (Or.inl he0) with he1 | he1
      · rw [he0, he1, G120_C_idx_i, G120_C_idx_1] at h0 h1; simp at h0 h1
        exact absurd (by linear_combination y * h0 - h1 : y ^ 2 = 1) hy_sq1
      · rw [he0, he1, G120_C_idx_i, hG119] at h0 h1; simp at h0 h1
        exact absurd (by linear_combination h1 - y * h0 : 1 + y ^ 2 = 0) hy1
    · rcases hpair2 (Or.inr he0) with he1 | he1
      · rw [he0, he1, hG74, G120_C_idx_1] at h0 h1; simp at h0 h1
        exact absurd (by linear_combination -h1 + y * h0 : 1 + y ^ 2 = 0) hy1
      · rw [he0, he1, hG74, hG119] at h0 h1; simp at h0 h1
        exact absurd (by linear_combination -y * h0 + h1 : y ^ 2 = 1) hy_sq1
  · rintro ⟨hu, hv⟩
    have hq_decomp : q = fun i => G120_C idx_1 i + y * G120_C idx_i i := by
      rw [G120_C_idx_1, G120_C_idx_i]; ext i; fin_cases i <;> simp [q, embed3]
    have hcomm : gmul u idx_i = gmul idx_i u := stabLineU_comm u hu
    have hT_uu : T_act u u q = q := by
      rw [hq_decomp, T_act_add, T_act_smul]
      have h1 : T_act u u (G120_C idx_1) = G120_C idx_1 := by
        unfold T_act; rw [qmulC_idx_1_right, ← G120_C_gconj, ← G120_C_gmul, gmul_gconj_right]
      have h2 : T_act u u (G120_C idx_i) = G120_C idx_i := by
        unfold T_act; rw [← G120_C_gmul, hcomm, G120_C_gmul, qmulC_qconj_right (G120_C u) (G120_qnorm2C u)]
      rw [h1, h2]
    rcases hv with rfl | rfl
    · rw [hT_uu]; exact ProjEq.refl q
    · have hneg_act : T_act u (gneg u) q = fun i => (-1 : ℂ) * T_act u u q i := by
        unfold T_act; rw [G120_C_gneg]
        have hq : qconjC (qnegC (G120_C u)) = fun i => (-1 : ℂ) * qconjC (G120_C u) i := by
          ext i; fin_cases i <;> simp [qconjC, qnegC]
        rw [hq, qmulC_smul_right]
      rw [hneg_act, hT_uu]; exact ⟨-1, by norm_num, fun _ => rfl⟩

/-! ### 6. Orbit-stabilizer cardinalities, disjointness, and total `12,600` -/

open Classical in
noncomputable def orbitOf (p : C4) : Finset Proj3 :=
  (Finset.univ : Finset (Fin 120 × Fin 120)).image (fun g => mkProj (T_act g.1 g.2 p))

open Classical in
lemma orbitOf_card_mul_stab {p : C4} {k : ℕ}
    (hstab : ((Finset.univ : Finset (Fin 120 × Fin 120)).filter
      (fun g : Fin 120 × Fin 120 => ProjEq (T_act g.1 g.2 p) p)).card = k) :
    (orbitOf p).card * k = 14400 := by
  classical
  let f : Fin 120 × Fin 120 → Proj3 := fun g => mkProj (T_act g.1 g.2 p)
  have hfib : ∀ q ∈ orbitOf p,
      ((Finset.univ : Finset (Fin 120 × Fin 120)).filter (fun g => f g = q)).card = k := by
    intro q hq
    simp only [orbitOf, Finset.mem_image, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨⟨u0, v0⟩, rfl⟩
    rw [← hstab]
    refine Finset.card_bij (fun (g : Fin 120 × Fin 120) _ => (gmul (gconj u0) g.1, gmul (gconj v0) g.2)) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, mkProj_eq_iff] at hg ⊢
      have h1 := ProjEq_T_act (u := gconj u0) (v := gconj v0) hg
      rwa [T_act_comp, T_act_inv] at h1
    · intro g1 _ g2 _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext ((gmul_left_bijective (gconj u0)).1 heq.1) ((gmul_left_bijective (gconj v0)).1 heq.2)
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
      refine ⟨(gmul u0 h.1, gmul v0 h.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, mkProj_eq_iff]
        have h1 := ProjEq_T_act (u := u0) (v := v0) hh
        rwa [T_act_comp] at h1
      · ext
        · dsimp; rw [← gmul_assoc, gmul_gconj_left, gmul_idx_1_left]
        · dsimp; rw [← gmul_assoc, gmul_gconj_left, gmul_idx_1_left]
  have htot := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin 120 × Fin 120)))
    (t := orbitOf p)
    (f := f)
    (fun g _ => Finset.mem_image_of_mem f (Finset.mem_univ g))
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at htot
  have hcardG : (Finset.univ : Finset (Fin 120 × Fin 120)).card = 14400 := by simp [Fintype.card_prod]
  rw [hcardG] at htot
  exact htot.symm

noncomputable def orbit_p1 : Finset Proj3 := orbitOf p1C
noncomputable def orbit_p2 : Finset Proj3 := orbitOf p2C
noncomputable def orbit_q1 : Finset Proj3 := orbitOf q1C
noncomputable def orbit_q2 : Finset Proj3 := orbitOf q2C
noncomputable def orbit_q3 : Finset Proj3 := orbitOf q3C

private lemma gneg_ne_self (u : Fin 120) : gneg u ≠ u := by revert u; decide

open Classical in
private lemma stab_card_of_list {p : C4} (L : List (Fin 120))
    (hiff : ∀ u v : Fin 120, ProjEq (T_act u v p) p ↔ u ∈ L ∧ (v = u ∨ v = gneg u)) :
    ((Finset.univ : Finset (Fin 120 × Fin 120)).filter
      (fun g : Fin 120 × Fin 120 => ProjEq (T_act g.1 g.2 p) p)).card = 2 * L.toFinset.card := by
  classical
  have hset : (Finset.univ : Finset (Fin 120 × Fin 120)).filter
      (fun g : Fin 120 × Fin 120 => ProjEq (T_act g.1 g.2 p) p) =
      (L.toFinset).biUnion (fun u => {(u, u), (u, gneg u)}) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff,
      Finset.mem_biUnion, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hu, hv | hv⟩
      · exact ⟨u, hu, Or.inl ⟨rfl, hv⟩⟩
      · exact ⟨u, hu, Or.inr ⟨rfl, hv⟩⟩
    · rintro ⟨w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨hw, Or.inl rfl⟩
      · exact ⟨hw, Or.inr rfl⟩
  rw [hset, Finset.card_biUnion]
  · have h2 : ∀ u ∈ L.toFinset, ({(u, u), (u, gneg u)} : Finset (Fin 120 × Fin 120)).card = 2 := by
      intro u _
      rw [Finset.card_pair]
      intro h; exact gneg_ne_self u (congrArg Prod.snd h).symm
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]; omega
  · intro u1 _ u2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> exact hne (congrArg Prod.fst h)

theorem orbit_p1_card : orbit_p1.card = 3600 := by
  classical
  have hstab : ((Finset.univ : Finset (Fin 120 × Fin 120)).filter
      (fun g => ProjEq (T_act g.1 g.2 p1C) p1C)).card = 4 := by
    have h := stab_card_of_list [idx_1, idx_neg1] (fun u v => by simpa using stab_p1_iff u v)
    have h2 : ([idx_1, idx_neg1] : List (Fin 120)).toFinset.card = 2 := by decide
    omega
  have hmul := orbitOf_card_mul_stab hstab
  unfold orbit_p1; omega

theorem orbit_p2_card : orbit_p2.card = 3600 := by
  classical
  have hstab : ((Finset.univ : Finset (Fin 120 × Fin 120)).filter
      (fun g => ProjEq (T_act g.1 g.2 p2C) p2C)).card = 4 := by
    have h := stab_card_of_list [idx_1, idx_neg1] (fun u v => by simpa using stab_p2_iff u v)
    have h2 : ([idx_1, idx_neg1] : List (Fin 120)).toFinset.card = 2 := by decide
    omega
  have hmul := orbitOf_card_mul_stab hstab
  unfold orbit_p2; omega

private lemma s5C_ne_rat (a b : ℚ) (hb : b ≠ 0) : (a : ℂ) + (b : ℂ) * s5C ≠ 0 := by
  intro h
  have hZ : (⟨a.num * b.den, b.num * a.den⟩ : Z5).toC = 0 := by
    unfold Z5.toC Z5.toR
    have ha : (a : ℂ) = (a.num : ℂ) / (a.den : ℂ) := by exact_mod_cast (Rat.num_div_den a).symm
    have hbr : (b : ℂ) = (b.num : ℂ) / (b.den : ℂ) := by exact_mod_cast (Rat.num_div_den b).symm
    have had : (a.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have hbd : (b.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    rw [ha, hbr] at h
    push_cast
    have hmul : ((a.num : ℂ) * (b.den : ℂ) + (b.num : ℂ) * (a.den : ℂ) * s5C) =
        ((a.den : ℂ) * (b.den : ℂ)) * ((a.num : ℂ) / (a.den : ℂ) + (b.num : ℂ) / (b.den : ℂ) * s5C) := by
      field_simp [had, hbd]
    simpa [s5C] using hmul.trans (by rw [h, mul_zero])
  have h0 := (Z5.toC_eq_zero_iff _).mp hZ
  have hbn : b.num * a.den = 0 := congrArg Z5.b h0
  have hbn0 : b.num = 0 := (mul_eq_zero.mp hbn).resolve_right (by exact_mod_cast a.den_nz)
  exact hb (Rat.num_eq_zero.mp hbn0)

theorem orbit_q1_card : orbit_q1.card = 1800 := by
  classical
  have hy0 : (y1R : ℂ) ≠ 0 := by
    intro h0; have h := y1C_sq; rw [h0] at h
    exact s5C_ne_rat 11 4 (by norm_num) (by push_cast; linear_combination -h)
  have hy1 : 1 + (y1R : ℂ) ^ 2 ≠ 0 := by
    rw [y1C_sq]; intro h; exact s5C_ne_rat 12 4 (by norm_num) (by push_cast; linear_combination h)
  have hy_sq1 : (y1R : ℂ) ^ 2 ≠ 1 := by
    rw [y1C_sq]; intro h; exact s5C_ne_rat 10 4 (by norm_num) (by push_cast; linear_combination h)
  have hz9 : 9 * (y1R : ℂ) ^ 2 ≠ (1 + (y1R : ℂ) ^ 2) ^ 2 := by
    rw [y1C_sq]; intro h
    exact s5C_ne_rat (-125) (-60) (by norm_num) (by push_cast; linear_combination h + 16 * s5C_sq)
  have hz5 : 5 * (y1R : ℂ) ^ 2 ≠ (1 + (y1R : ℂ) ^ 2) ^ 2 := by
    rw [y1C_sq]; intro h
    exact s5C_ne_rat (-169) (-76) (by norm_num) (by push_cast; linear_combination h + 16 * s5C_sq)
  have hz4 : 4 * (y1R : ℂ) ^ 2 ≠ (1 + (y1R : ℂ) ^ 2) ^ 2 := by
    rw [y1C_sq]; intro h
    exact s5C_ne_rat (-180) (-80) (by norm_num) (by push_cast; linear_combination h + 16 * s5C_sq)
  have hstab : ((Finset.univ : Finset (Fin 120 × Fin 120)).filter
      (fun g : Fin 120 × Fin 120 => ProjEq (T_act g.1 g.2 q1C) q1C)).card = 8 := by
    have h := stab_card_of_list (p := q1C) stabLineU_list (stab_line_iff hy0 hy1 hy_sq1 hz9 hz5 hz4)
    have h4 : stabLineU_list.toFinset.card = 4 := by decide
    omega
  have hmul := orbitOf_card_mul_stab hstab
  unfold orbit_q1; omega

theorem orbit_q2_card : orbit_q2.card = 1800 := by
  classical
  have hy0 : (y2R : ℂ) ≠ 0 := by intro h0; have h := y2C_sq; rw [h0] at h; norm_num at h
  have hy1 : 1 + (y2R : ℂ) ^ 2 ≠ 0 := by rw [y2C_sq]; norm_num
  have hy_sq1 : (y2R : ℂ) ^ 2 ≠ 1 := by rw [y2C_sq]; norm_num
  have hz9 : 9 * (y2R : ℂ) ^ 2 ≠ (1 + (y2R : ℂ) ^ 2) ^ 2 := by rw [y2C_sq]; norm_num
  have hz5 : 5 * (y2R : ℂ) ^ 2 ≠ (1 + (y2R : ℂ) ^ 2) ^ 2 := by rw [y2C_sq]; norm_num
  have hz4 : 4 * (y2R : ℂ) ^ 2 ≠ (1 + (y2R : ℂ) ^ 2) ^ 2 := by rw [y2C_sq]; norm_num
  have hstab : ((Finset.univ : Finset (Fin 120 × Fin 120)).filter
      (fun g : Fin 120 × Fin 120 => ProjEq (T_act g.1 g.2 q2C) q2C)).card = 8 := by
    have h := stab_card_of_list (p := q2C) stabLineU_list (stab_line_iff hy0 hy1 hy_sq1 hz9 hz5 hz4)
    have h4 : stabLineU_list.toFinset.card = 4 := by decide
    omega
  have hmul := orbitOf_card_mul_stab hstab
  unfold orbit_q2; omega

theorem orbit_q3_card : orbit_q3.card = 1800 := by
  classical
  have hy0 : (y3R : ℂ) ≠ 0 := by
    intro h0; have h := y3C_sq; rw [h0] at h
    exact s5C_ne_rat 11 (-4) (by norm_num) (by push_cast; linear_combination -h)
  have hy1 : 1 + (y3R : ℂ) ^ 2 ≠ 0 := by
    rw [y3C_sq]; intro h; exact s5C_ne_rat 12 (-4) (by norm_num) (by push_cast; linear_combination h)
  have hy_sq1 : (y3R : ℂ) ^ 2 ≠ 1 := by
    rw [y3C_sq]; intro h; exact s5C_ne_rat 10 (-4) (by norm_num) (by push_cast; linear_combination h)
  have hz9 : 9 * (y3R : ℂ) ^ 2 ≠ (1 + (y3R : ℂ) ^ 2) ^ 2 := by
    rw [y3C_sq]; intro h
    exact s5C_ne_rat (-125) 60 (by norm_num) (by push_cast; linear_combination h + 16 * s5C_sq)
  have hz5 : 5 * (y3R : ℂ) ^ 2 ≠ (1 + (y3R : ℂ) ^ 2) ^ 2 := by
    rw [y3C_sq]; intro h
    exact s5C_ne_rat (-169) 76 (by norm_num) (by push_cast; linear_combination h + 16 * s5C_sq)
  have hz4 : 4 * (y3R : ℂ) ^ 2 ≠ (1 + (y3R : ℂ) ^ 2) ^ 2 := by
    rw [y3C_sq]; intro h
    exact s5C_ne_rat (-180) 80 (by norm_num) (by push_cast; linear_combination h + 16 * s5C_sq)
  have hstab : ((Finset.univ : Finset (Fin 120 × Fin 120)).filter
      (fun g : Fin 120 × Fin 120 => ProjEq (T_act g.1 g.2 q3C) q3C)).card = 8 := by
    have h := stab_card_of_list (p := q3C) stabLineU_list (stab_line_iff hy0 hy1 hy_sq1 hz9 hz5 hz4)
    have h4 : stabLineU_list.toFinset.card = 4 := by decide
    omega
  have hmul := orbitOf_card_mul_stab hstab
  unfold orbit_q3; omega

-- Pairwise disjointness via exact H4-invariant ratio P12 / I2^6!
private lemma orbit_disjoint_of_ratio_ne {a b : C4} {ra rb : ℂ}
    (ha : P12 a = ra * (I2 a) ^ 6) (hb : P12 b = rb * (I2 b) ^ 6)
    (_hI2a : I2 a ≠ 0) (hI2b : I2 b ≠ 0) (hne : ra ≠ rb) :
    Disjoint (orbitOf a) (orbitOf b) := by
  classical
  rw [Finset.disjoint_left]
  intro q hqa hqb
  simp only [orbitOf, Finset.mem_image, Finset.mem_univ, true_and] at hqa hqb
  rcases hqa with ⟨g1, rfl⟩; rcases hqb with ⟨g2, hEq⟩
  rw [mkProj_eq_iff] at hEq
  rcases hEq with ⟨c, _, hce⟩
  have hfn : T_act g2.1 g2.2 b = fun i => c * T_act g1.1 g1.2 a i := funext hce
  have hI2 : I2 b = c ^ 2 * I2 a := by
    calc I2 b = I2 (T_act g2.1 g2.2 b) := (I2_T_act _ _ _).symm
      _ = I2 (fun i => c * T_act g1.1 g1.2 a i) := by rw [hfn]
      _ = c ^ 2 * I2 (T_act g1.1 g1.2 a) := I2_homog c _
      _ = c ^ 2 * I2 a := by rw [I2_T_act]
  have hP12 : P12 b = c ^ 12 * P12 a := by
    calc P12 b = P12 (T_act g2.1 g2.2 b) := (P12_T_act _ _ _).symm
      _ = P12 (fun i => c * T_act g1.1 g1.2 a i) := by rw [hfn]
      _ = c ^ 12 * P12 (T_act g1.1 g1.2 a) := P12_homog c _
      _ = c ^ 12 * P12 a := by rw [P12_T_act]
  have hcross : ra * (I2 b) ^ 6 = rb * (I2 b) ^ 6 := by
    calc ra * (I2 b) ^ 6 = ra * (c ^ 2 * I2 a) ^ 6 := by rw [hI2]
      _ = c ^ 12 * (ra * (I2 a) ^ 6) := by ring
      _ = c ^ 12 * P12 a := by rw [← ha]
      _ = P12 b := hP12.symm
      _ = rb * (I2 b) ^ 6 := hb
  exact hne (mul_right_cancel₀ (pow_ne_zero 6 hI2b) hcross)

private lemma ratio_p1 : P12 p1C = (129713955 / 67108864 : ℂ) * (I2 p1C) ^ 6 := by
  rw [P12_p1, I2_p1]; norm_num
private lemma ratio_p2 : P12 p2C = (8310268995 / 4294967296 : ℂ) * (I2 p2C) ^ 6 := by
  rw [P12_p2, I2_p2]; norm_num
private lemma ratio_q1 : P12 q1C = ((129734955 / 67108864 : ℂ) + (13125 / 16777216 : ℂ) * s5C) * (I2 q1C) ^ 6 := by
  rw [P12_q1, I2_q1]; linear_combination ((-13125 / 4096 : ℂ) * s5C ^ 5 + (-130679955 / 16384 : ℂ) * s5C ^ 4 + (-1171289595 / 8192 : ℂ) * s5C ^ 3 + (-4548992175 / 4096 : ℂ) * s5C ^ 2 + (-40916779575 / 8192 : ℂ) * s5C + (-248684358825 / 16384 : ℂ)) * s5C_sq
private lemma ratio_q2 : P12 q2C = ((129498495 / 67108864 : ℂ)) * (I2 q2C) ^ 6 := by
  rw [P12_q2, I2_q2]; norm_num
private lemma ratio_q3 : P12 q3C = ((129734955 / 67108864 : ℂ) + (-13125 / 16777216 : ℂ) * s5C) * (I2 q3C) ^ 6 := by
  rw [P12_q3, I2_q3]; linear_combination ((13125 / 4096 : ℂ) * s5C ^ 5 + (-130679955 / 16384 : ℂ) * s5C ^ 4 + (1171289595 / 8192 : ℂ) * s5C ^ 3 + (-4548992175 / 4096 : ℂ) * s5C ^ 2 + (40916779575 / 8192 : ℂ) * s5C + (-248684358825 / 16384 : ℂ)) * s5C_sq

private lemma I2_p1_ne : I2 p1C ≠ 0 := by rw [I2_p1]; norm_num
private lemma I2_p2_ne : I2 p2C ≠ 0 := by rw [I2_p2]; norm_num
private lemma I2_q1_ne : I2 q1C ≠ 0 := by
  rw [I2_q1]; exact s5C_ne_rat 12 4 (by norm_num)
private lemma I2_q2_ne : I2 q2C ≠ 0 := by rw [I2_q2]; norm_num
private lemma I2_q3_ne : I2 q3C ≠ 0 := by
  rw [I2_q3]; exact s5C_ne_rat 12 (-4) (by norm_num)

theorem orbits_pairwise_disjoint :
    Disjoint orbit_p1 orbit_p2 ∧
    Disjoint orbit_p1 orbit_q1 ∧ Disjoint orbit_p1 orbit_q2 ∧ Disjoint orbit_p1 orbit_q3 ∧
    Disjoint orbit_p2 orbit_q1 ∧ Disjoint orbit_p2 orbit_q2 ∧ Disjoint orbit_p2 orbit_q3 ∧
    Disjoint orbit_q1 orbit_q2 ∧ Disjoint orbit_q1 orbit_q3 ∧ Disjoint orbit_q2 orbit_q3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact orbit_disjoint_of_ratio_ne ratio_p1 ratio_p2 I2_p1_ne I2_p2_ne (by norm_num)
  · exact orbit_disjoint_of_ratio_ne ratio_p1 ratio_q1 I2_p1_ne I2_q1_ne fun h =>
      s5C_ne_rat (129734955/67108864 - 129713955/67108864) (13125/16777216) (by norm_num) (by push_cast; linear_combination -h)
  · exact orbit_disjoint_of_ratio_ne ratio_p1 ratio_q2 I2_p1_ne I2_q2_ne (by norm_num)
  · exact orbit_disjoint_of_ratio_ne ratio_p1 ratio_q3 I2_p1_ne I2_q3_ne fun h =>
      s5C_ne_rat (129734955/67108864 - 129713955/67108864) (-13125/16777216) (by norm_num) (by push_cast; linear_combination -h)
  · exact orbit_disjoint_of_ratio_ne ratio_p2 ratio_q1 I2_p2_ne I2_q1_ne fun h =>
      s5C_ne_rat (129734955/67108864 - 8310268995/4294967296) (13125/16777216) (by norm_num) (by push_cast; linear_combination -h)
  · exact orbit_disjoint_of_ratio_ne ratio_p2 ratio_q2 I2_p2_ne I2_q2_ne (by norm_num)
  · exact orbit_disjoint_of_ratio_ne ratio_p2 ratio_q3 I2_p2_ne I2_q3_ne fun h =>
      s5C_ne_rat (129734955/67108864 - 8310268995/4294967296) (-13125/16777216) (by norm_num) (by push_cast; linear_combination -h)
  · exact orbit_disjoint_of_ratio_ne ratio_q1 ratio_q2 I2_q1_ne I2_q2_ne fun h =>
      s5C_ne_rat (129734955/67108864 - 129498495/67108864) (13125/16777216) (by norm_num) (by push_cast; linear_combination h)
  · exact orbit_disjoint_of_ratio_ne ratio_q1 ratio_q3 I2_q1_ne I2_q3_ne fun h =>
      s5C_ne_rat 0 (2 * 13125 / 16777216) (by norm_num) (by push_cast; linear_combination h)
  · exact orbit_disjoint_of_ratio_ne ratio_q2 ratio_q3 I2_q2_ne I2_q3_ne fun h =>
      s5C_ne_rat (129734955/67108864 - 129498495/67108864) (-13125/16777216) (by norm_num) (by push_cast; linear_combination -h)

open Classical in
noncomputable def all12600Nodes : Finset Proj3 :=
  orbit_p1 ∪ orbit_p2 ∪ orbit_q1 ∪ orbit_q2 ∪ orbit_q3

theorem all12600Nodes_card : all12600Nodes.card = 12600 := by
  classical
  obtain ⟨d12, d13, d14, d15, d23, d24, d25, d34, d35, d45⟩ := orbits_pairwise_disjoint
  unfold all12600Nodes
  have du1 : Disjoint (orbit_p1 ∪ orbit_p2) orbit_q1 := Finset.disjoint_union_left.mpr ⟨d13, d23⟩
  have du2 : Disjoint (orbit_p1 ∪ orbit_p2 ∪ orbit_q1) orbit_q2 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨d14, d24⟩, d34⟩
  have du3 : Disjoint (orbit_p1 ∪ orbit_p2 ∪ orbit_q1 ∪ orbit_q2) orbit_q3 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨d15, d25⟩, d35⟩, d45⟩
  rw [Finset.card_union_of_disjoint du3, Finset.card_union_of_disjoint du2,
      Finset.card_union_of_disjoint du1, Finset.card_union_of_disjoint d12,
      orbit_p1_card, orbit_p2_card, orbit_q1_card, orbit_q2_card, orbit_q3_card]

theorem all12600Nodes_isRealConicalA1Node :
    ∀ q ∈ all12600Nodes, q.IsRealConicalA1Node := by
  classical
  intro q hq
  simp only [all12600Nodes, Finset.mem_union, orbit_p1, orbit_p2, orbit_q1, orbit_q2, orbit_q3,
    orbitOf, Finset.mem_image, Finset.mem_univ, true_and] at hq
  rcases hq with (((⟨g, rfl⟩ | ⟨g, rfl⟩) | ⟨g, rfl⟩) | ⟨g, rfl⟩) | ⟨g, rfl⟩
  · exact IsRealConicalA1Node_T_act g.1 g.2 p1_isRealConicalA1Node
  · exact IsRealConicalA1Node_T_act g.1 g.2 p2_isRealConicalA1Node
  · exact IsRealConicalA1Node_T_act g.1 g.2 q1_isRealConicalA1Node
  · exact IsRealConicalA1Node_T_act g.1 g.2 q2_isRealConicalA1Node
  · exact IsRealConicalA1Node_T_act g.1 g.2 q3_isRealConicalA1Node

end Dotriacontic12600
