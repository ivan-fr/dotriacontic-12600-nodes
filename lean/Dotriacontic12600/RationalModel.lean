import Dotriacontic12600.H4Jacobian
import Dotriacontic12600.H3Cases
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Exact Rational `ℚ[u, v, w, t]` Model, True Projective Space `ℙ³(ℂ)`, and Absolute Irreducibility

This module establishes four structural results complementing the global `12,600`-node theorem:

1. **Exact `ℚ`-Rationalization (`R32_poly : MvPolynomial (Fin 4) ℚ`)**:
   Under the real invertible linear coordinate change
   `Φ(u, v, w, t) = (u + √5 · v, u - √5 · v, w, t)` (`det Φ = -2√5 ≠ 0`),
   the Galois conjugation `σ : √5 ↦ -√5` swaps `x₁ ↔ x₂` and acts as a signed involution on the
   60 projective 600-cell roots `V₆₀`. Consequently every even power-sum invariant
   `P₂ₘ ∘ Φ`—and hence `R₃₂(u, v, w, t) = S₃₂(Φ(u, v, w, t))`—is fixed by `Gal(ℚ(√5)/ℚ)`
   and lies strictly in `ℚ[u, v, w, t]` as a homogeneous polynomial of exact total degree `32`.
2. **Analytic & Geometric Transport under `Φ`**:
   `Φ` induces a real projective automorphism preserving vanishing, analytic first and second
   partial derivatives (`HasDerivAt`), ordinary double point non-degeneracy (`IsA1Node`), and
   real conical Hessian signature `(1, 2)` (one positive, two negative eigenvalues; rank 3).
3. **True Projective Space `P3C := Projectivization ℂ C4`**:
   Eliminates the zero-vector class from the carrier type by bridging `Proj3` injectively to
   Mathlib's `Projectivization ℂ C4` (`{x : C4 // x ≠ 0} / ℂˣ`).
4. **Reducedness and Absolute Irreducibility over `ℂ`**:
   Using `Polynomial.resultant` and the Fundamental Theorem of Algebra (`Complex.exists_root`),
   any factorization `S₃₂ = A · B` into non-constant homogeneous complex polynomials forces an
   infinite family of projective common zeros inside `Sing(S₃₂)`, contradicting `|Sing(S₃₂)| = 12,600`.
-/

namespace Dotriacontic12600

set_option maxRecDepth 8192

open Complex Matrix BigOperators

/-! ### 1. Exact `ℚ(√5)` arithmetic and Galois-swap involution on `V₆₀` -/

@[ext]
structure Q5 where
  a : ℚ
  b : ℚ
  deriving DecidableEq, Repr

namespace Q5

def zero : Q5 := ⟨0, 0⟩
def one : Q5 := ⟨1, 0⟩
def sqrt5 : Q5 := ⟨0, 1⟩
def ofZ5 (z : Z5) : Q5 := ⟨(z.a : ℚ), (z.b : ℚ)⟩
def add (x y : Q5) : Q5 := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : Q5) : Q5 := ⟨x.a - y.a, x.b - y.b⟩
def neg (x : Q5) : Q5 := ⟨-x.a, -x.b⟩
def mul (x y : Q5) : Q5 := ⟨x.a * y.a + 5 * x.b * y.b, x.a * y.b + x.b * y.a⟩

instance : Zero Q5 := ⟨zero⟩
instance : One Q5 := ⟨one⟩
instance : Add Q5 := ⟨add⟩
instance : Sub Q5 := ⟨sub⟩
instance : Neg Q5 := ⟨neg⟩
instance : Mul Q5 := ⟨mul⟩

@[simp] lemma zero_a : (0 : Q5).a = 0 := rfl
@[simp] lemma zero_b : (0 : Q5).b = 0 := rfl
@[simp] lemma one_a : (1 : Q5).a = 1 := rfl
@[simp] lemma one_b : (1 : Q5).b = 0 := rfl
@[simp] lemma sqrt5_a : sqrt5.a = 0 := rfl
@[simp] lemma sqrt5_b : sqrt5.b = 1 := rfl
@[simp] lemma add_a (x y : Q5) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : Q5) : (x + y).b = x.b + y.b := rfl
@[simp] lemma sub_a (x y : Q5) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_b (x y : Q5) : (x - y).b = x.b - y.b := rfl
@[simp] lemma neg_a (x : Q5) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : Q5) : (-x).b = -x.b := rfl
@[simp] lemma mul_a (x y : Q5) : (x * y).a = x.a * y.a + 5 * x.b * y.b := rfl
@[simp] lemma mul_b (x y : Q5) : (x * y).b = x.a * y.b + x.b * y.a := rfl
@[simp] lemma ofZ5_a (z : Z5) : (ofZ5 z).a = (z.a : ℚ) := rfl
@[simp] lemma ofZ5_b (z : Z5) : (ofZ5 z).b = (z.b : ℚ) := rfl

instance : CommRing Q5 where
  add := (· + ·)
  add_assoc x y z := by ext <;> simp <;> ring
  zero := 0
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := nsmulRec
  add_comm x y := by ext <;> simp <;> ring
  neg := (- ·)
  zsmul := zsmulRec
  neg_add_cancel x := by ext <;> simp
  sub := (· - ·)
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  mul := (· * ·)
  mul_assoc x y z := by ext <;> simp <;> ring
  one := 1
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_comm x y := by ext <;> simp <;> ring

/-- Canonical embedding `ℚ →+* ℚ(√5)`. -/
def ofRat : ℚ →+* Q5 where
  toFun q := ⟨q, 0⟩
  map_one' := rfl
  map_mul' x y := by ext <;> simp
  map_zero' := rfl
  map_add' x y := by ext <;> simp

@[simp] lemma ofRat_a (q : ℚ) : (ofRat q).a = q := rfl
@[simp] lemma ofRat_b (q : ℚ) : (ofRat q).b = 0 := rfl

/-- Galois conjugation `σ : a + b√5 ↦ a - b√5` on `ℚ(√5)`. -/
def conj : Q5 →+* Q5 where
  toFun x := ⟨x.a, -x.b⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp; ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp; ring

@[simp] lemma conj_a (x : Q5) : (conj x).a = x.a := rfl
@[simp] lemma conj_b (x : Q5) : (conj x).b = -x.b := rfl

lemma conj_ofRat (q : ℚ) : conj (ofRat q) = ofRat q := by ext <;> simp

lemma conj_sqrt5 : conj sqrt5 = -sqrt5 := by ext <;> simp

lemma conj_eq_self_iff (x : Q5) : conj x = x ↔ x.b = 0 := by
  constructor
  · intro h
    have hb : -x.b = x.b := congrArg Q5.b h
    linarith
  · intro hb
    ext
    · rfl
    · simp [hb]

/-- Ring homomorphism `ℚ(√5) →+* ℂ` sending `a + b√5 ↦ a + b√5 ∈ ℝ ⊂ ℂ`. -/
noncomputable def toC : Q5 →+* ℂ where
  toFun x := (x.a : ℂ) + (x.b : ℂ) * ((Real.sqrt 5 : ℝ) : ℂ)
  map_one' := by simp
  map_mul' x y := by
    simp only [mul_a, mul_b]
    have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := Z5.sqrt5_sq_C
    push_cast
    linear_combination -(x.b : ℂ) * (y.b : ℂ) * h5
  map_zero' := by simp
  map_add' x y := by simp only [add_a, add_b]; push_cast; ring

lemma toC_apply (x : Q5) : toC x = (x.a : ℂ) + (x.b : ℂ) * ((Real.sqrt 5 : ℝ) : ℂ) := rfl

lemma toC_ofRat (q : ℚ) : toC (ofRat q) = (q : ℂ) := by simp [toC_apply]

lemma toC_sqrt5 : toC sqrt5 = ((Real.sqrt 5 : ℝ) : ℂ) := by simp [toC_apply]

lemma toC_ofZ5 (z : Z5) : toC (ofZ5 z) = z.toC := by
  simp [toC_apply, Z5.toC, Z5.toR]

lemma toC_comp_ofRat : toC.comp ofRat = algebraMap ℚ ℂ := by
  ext q
  change toC (ofRat q) = (q : ℂ)
  exact toC_ofRat q

end Q5

/-- Galois conjugation on `Z5`: `a + b√5 ↦ a - b√5`. -/
def Z5.conj (z : Z5) : Z5 := ⟨z.a, -z.b⟩

/-- Galois conjugation combined with swapping coordinates `0` and `1` on `Q4Z5`. -/
def Q4Z5.galSwap (q : Q4Z5) : Q4Z5 :=
  ⟨q.c1.conj, q.c0.conj, q.c2.conj, q.c3.conj⟩

/-- Explicit involution on `Fin 60` realizing `Q4Z5.galSwap` on `V60_Z5`. -/
def galSwapIdxArr : Array Nat := #[
  0, 1, 53, 54, 51, 52, 38, 37, 36, 35,
  20, 19, 22, 21, 59, 15, 16, 45, 46, 11,
  10, 13, 12, 28, 27, 26, 25, 24, 23, 32,
  31, 30, 29, 58, 57, 9, 8, 7, 6, 47,
  48, 41, 42, 43, 44, 17, 18, 39, 40, 49,
  50, 4, 5, 2, 3, 56, 55, 34, 33, 14
]

/-- Sign bits (`true` = negate) for `Q4Z5.galSwap` on `V60_Z5`. -/
def galSwapNegArr : Array Bool := #[
  false, false, true, true, true, true, false, false, false, false,
  true, true, true, true, false, false, false, true, true, true,
  true, true, true, false, false, true, true, false, false, true,
  true, true, true, false, false, false, false, false, false, true,
  true, false, false, false, false, true, true, true, true, false,
  false, true, true, true, true, true, true, false, false, false
]

lemma galSwapIdxArr_lt : ∀ i : Fin 60, galSwapIdxArr[i.val]'(by
    change i.val < 60; exact i.isLt) < 60 := by decide

def galSwapIdx (i : Fin 60) : Fin 60 :=
  ⟨galSwapIdxArr[i.val]'(by change i.val < 60; exact i.isLt), galSwapIdxArr_lt i⟩

def galSwapNeg (i : Fin 60) : Bool :=
  galSwapNegArr[i.val]'(by change i.val < 60; exact i.isLt)

lemma galSwapIdx_invol : ∀ i : Fin 60, galSwapIdx (galSwapIdx i) = i := by decide

/-- Bijection (involution) on `Fin 60` induced by Galois conjugation + coordinate swap `x₁ ↔ x₂`. -/
def galSwapEquiv : Fin 60 ≃ Fin 60 where
  toFun := galSwapIdx
  invFun := galSwapIdx
  left_inv := galSwapIdx_invol
  right_inv := galSwapIdx_invol

/-- Pure-kernel verification that Galois conjugation + `(x₁ ↔ x₂)` permutes `V₆₀` up to sign. -/
theorem galSwap_V60_Z5 : ∀ i : Fin 60,
    (V60_Z5 i).galSwap = if galSwapNeg i then (V60_Z5 (galSwapIdx i)).qneg else V60_Z5 (galSwapIdx i) := by
  decide

/-- The `i`-th 600-cell root in `ℚ(√5)⁴`. -/
def V60_Q5 (i : Fin 60) (j : Fin 4) : Q5 :=
  Q5.ofZ5 ((V60_Z5 i).coord j) * Q5.ofRat (1 / 4)

lemma V60_Q5_toC (i : Fin 60) (j : Fin 4) : Q5.toC (V60_Q5 i j) = V60_C i j := by
  unfold V60_Q5 V60_C
  rw [map_mul, Q5.toC_ofZ5, Q5.toC_ofRat, Q4Z5.toC4_eq]
  push_cast
  ring

private lemma Q5_conj_ofZ5 (z : Z5) : Q5.conj (Q5.ofZ5 z) = Q5.ofZ5 z.conj := by
  ext <;> simp [Z5.conj]

private lemma Q5_ofZ5_neg (z : Z5) : Q5.ofZ5 (-z) = -(Q5.ofZ5 z) := by
  ext
  · change (((-z.a : ℤ) : ℚ)) = -(z.a : ℚ); push_cast; rfl
  · change (((-z.b : ℤ) : ℚ)) = -(z.b : ℚ); push_cast; rfl

lemma galSwap_V60_Q5 (i : Fin 60) :
    let j := galSwapIdx i
    let s : Q5 := if galSwapNeg i then -1 else 1
    Q5.conj (V60_Q5 i 1) = s * V60_Q5 j 0 ∧
    Q5.conj (V60_Q5 i 0) = s * V60_Q5 j 1 ∧
    Q5.conj (V60_Q5 i 2) = s * V60_Q5 j 2 ∧
    Q5.conj (V60_Q5 i 3) = s * V60_Q5 j 3 := by
  have h := galSwap_V60_Z5 i
  have h0 := congrArg Q4Z5.c0 h
  have h1 := congrArg Q4Z5.c1 h
  have h2 := congrArg Q4Z5.c2 h
  have h3 := congrArg Q4Z5.c3 h
  dsimp only [Q4Z5.galSwap] at h0 h1 h2 h3
  cases hb : galSwapNeg i <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at h0 h1 h2 h3 ⊢
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [V60_Q5, Q4Z5.coord, map_mul, Q5.conj_ofRat, Q5_conj_ofZ5, h0, one_mul]
    · simp only [V60_Q5, Q4Z5.coord, map_mul, Q5.conj_ofRat, Q5_conj_ofZ5, h1, one_mul]
    · simp only [V60_Q5, Q4Z5.coord, map_mul, Q5.conj_ofRat, Q5_conj_ofZ5, h2, one_mul]
    · simp only [V60_Q5, Q4Z5.coord, map_mul, Q5.conj_ofRat, Q5_conj_ofZ5, h3, one_mul]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [V60_Q5, Q4Z5.coord, map_mul, Q5.conj_ofRat, Q5_conj_ofZ5, h0, Q4Z5.qneg,
        Q5_ofZ5_neg]; ring
    · simp only [V60_Q5, Q4Z5.coord, map_mul, Q5.conj_ofRat, Q5_conj_ofZ5, h1, Q4Z5.qneg,
        Q5_ofZ5_neg]; ring
    · simp only [V60_Q5, Q4Z5.coord, map_mul, Q5.conj_ofRat, Q5_conj_ofZ5, h2, Q4Z5.qneg,
        Q5_ofZ5_neg]; ring
    · simp only [V60_Q5, Q4Z5.coord, map_mul, Q5.conj_ofRat, Q5_conj_ofZ5, h3, Q4Z5.qneg,
        Q5_ofZ5_neg]; ring

/-! ### 2. Invertible real linear coordinate change `Φ(u, v, w, t) = (u + √5 v, u - √5 v, w, t)` -/

/-- Exact rational parameters of `S₃₂` in `ℚ`. -/
def a0_Q : ℚ := -26 / 85
def a1_Q : ℚ := -59380833057 / 570425344
def a2_Q : ℚ := -229830679 / 220200960
def a3_Q : ℚ := 104656766110600249 / 70368744177664
def a4_Q : ℚ := -26178764367203152626621135 / 9444732965739290427392

lemma a0_Q_cast : (a0_Q : ℂ) = a0_val := by unfold a0_Q a0_val; push_cast; rfl
lemma a1_Q_cast : (a1_Q : ℂ) = a1_val := by unfold a1_Q a1_val; push_cast; rfl
lemma a2_Q_cast : (a2_Q : ℂ) = a2_val := by unfold a2_Q a2_val; push_cast; rfl
lemma a3_Q_cast : (a3_Q : ℂ) = a3_val := by unfold a3_Q a3_val; push_cast; rfl
lemma a4_Q_cast : (a4_Q : ℂ) = a4_val := by unfold a4_Q a4_val; push_cast; rfl

/-- Real coordinate change `Φ(u, v, w, t) = (u + √5 v, u - √5 v, w, t)`. -/
noncomputable def PhiR (y : R4) : R4 :=
  ![y 0 + Real.sqrt 5 * y 1, y 0 - Real.sqrt 5 * y 1, y 2, y 3]

/-- Inverse real coordinate change `Φ⁻¹(x₁, x₂, x₃, x₄) = ((x₁+x₂)/2, (x₁-x₂)/(2√5), x₃, x₄)`. -/
noncomputable def PhiInvR (x : R4) : R4 :=
  ![(x 0 + x 1) / 2, (x 0 - x 1) / (2 * Real.sqrt 5), x 2, x 3]

/-- Complexified coordinate change `Φ : ℂ⁴ → ℂ⁴`. -/
noncomputable def PhiC (y : C4) : C4 :=
  ![y 0 + ((Real.sqrt 5 : ℝ) : ℂ) * y 1, y 0 - ((Real.sqrt 5 : ℝ) : ℂ) * y 1, y 2, y 3]

/-- Complexified inverse `Φ⁻¹ : ℂ⁴ → ℂ⁴`. -/
noncomputable def PhiInvC (x : C4) : C4 :=
  ![(x 0 + x 1) / 2, (x 0 - x 1) / (2 * ((Real.sqrt 5 : ℝ) : ℂ)), x 2, x 3]

/-- Explicit `4 × 4` matrix of `Φ` over `ℂ`. -/
noncomputable def PhiMat : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, ((Real.sqrt 5 : ℝ) : ℂ), 0, 0;
     1, -((Real.sqrt 5 : ℝ) : ℂ), 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

/-- Explicit `4 × 4` inverse matrix `Φ⁻¹` over `ℂ`. -/
noncomputable def PhiMatInv : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1 / 2, 1 / 2, 0, 0;
     1 / (2 * ((Real.sqrt 5 : ℝ) : ℂ)), -1 / (2 * ((Real.sqrt 5 : ℝ) : ℂ)), 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

lemma sqrt5_R_ne_zero : Real.sqrt 5 ≠ 0 :=
  ne_of_gt (Real.sqrt_pos.mpr (by norm_num))

lemma sqrt5_C_ne_zero : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr sqrt5_R_ne_zero

lemma PhiMat_det : PhiMat.det = -2 * ((Real.sqrt 5 : ℝ) : ℂ) := by
  rw [Matrix.det_succ_row_zero (n := 3)]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, PhiMat, Fin.succAbove]
  ring

theorem PhiMat_det_ne_zero : PhiMat.det ≠ 0 := by
  rw [PhiMat_det]
  exact mul_ne_zero (by norm_num) sqrt5_C_ne_zero

lemma PhiMat_mul_inv : PhiMat * PhiMatInv = 1 := by
  have hs := sqrt5_C_ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [PhiMat, PhiMatInv, Matrix.mul_apply, Fin.sum_univ_four] <;>
    (field_simp [hs]; ring)

lemma PhiMatInv_mul : PhiMatInv * PhiMat = 1 := by
  have hs := sqrt5_C_ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [PhiMat, PhiMatInv, Matrix.mul_apply, Fin.sum_univ_four] <;>
    (field_simp [hs]; ring)

lemma PhiC_eq_mulVec (y : C4) : PhiC y = PhiMat.mulVec y := by
  ext i; fin_cases i
  · simp [PhiC, PhiMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · simp [PhiC, PhiMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  · simp [PhiC, PhiMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · simp [PhiC, PhiMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

lemma PhiInvC_eq_mulVec (x : C4) : PhiInvC x = PhiMatInv.mulVec x := by
  have hs := sqrt5_C_ne_zero
  ext i; fin_cases i
  · simp [PhiInvC, PhiMatInv, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  · simp [PhiInvC, PhiMatInv, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; field_simp [hs]; ring
  · simp [PhiInvC, PhiMatInv, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · simp [PhiInvC, PhiMatInv, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

lemma PhiC_PhiInvC (x : C4) : PhiC (PhiInvC x) = x := by
  rw [PhiC_eq_mulVec, PhiInvC_eq_mulVec, Matrix.mulVec_mulVec, PhiMat_mul_inv, Matrix.one_mulVec]

lemma PhiInvC_PhiC (y : C4) : PhiInvC (PhiC y) = y := by
  rw [PhiInvC_eq_mulVec, PhiC_eq_mulVec, Matrix.mulVec_mulVec, PhiMatInv_mul, Matrix.one_mulVec]

lemma PhiC_bijective : Function.Bijective PhiC :=
  Function.bijective_iff_has_inverse.mpr ⟨PhiInvC, PhiInvC_PhiC, PhiC_PhiInvC⟩

lemma PhiR_PhiInvR (x : R4) : PhiR (PhiInvR x) = x := by
  have hs := sqrt5_R_ne_zero
  ext i; fin_cases i
  · simp [PhiR, PhiInvR]; field_simp [hs]; ring
  · simp [PhiR, PhiInvR]; field_simp [hs]; ring
  · simp [PhiR, PhiInvR]
  · simp [PhiR, PhiInvR]

lemma PhiInvR_PhiR (y : R4) : PhiInvR (PhiR y) = y := by
  have hs := sqrt5_R_ne_zero
  ext i; fin_cases i
  · simp [PhiR, PhiInvR]
  · simp [PhiR, PhiInvR]; field_simp [hs]; ring
  · simp [PhiR, PhiInvR]
  · simp [PhiR, PhiInvR]

lemma PhiC_toC4 (y : R4) : PhiC (toC4 y) = toC4 (PhiR y) := by
  ext i; fin_cases i <;> simp [PhiC, PhiR, toC4]

lemma PhiInvC_toC4 (x : R4) : PhiInvC (toC4 x) = toC4 (PhiInvR x) := by
  ext i; fin_cases i <;> simp [PhiInvC, PhiInvR, toC4]

lemma PhiC_zero : PhiC 0 = 0 := by
  ext i; fin_cases i <;> simp [PhiC]

lemma PhiInvC_zero : PhiInvC 0 = 0 := by
  ext i; fin_cases i <;> simp [PhiInvC]

lemma PhiC_eq_zero_iff (y : C4) : PhiC y = 0 ↔ y = 0 := by
  constructor
  · intro h; have := congrArg PhiInvC h; rwa [PhiInvC_PhiC, PhiInvC_zero] at this
  · rintro rfl; exact PhiC_zero

lemma PhiC_smul (c : ℂ) (y : C4) : PhiC (fun i => c * y i) = fun i => c * PhiC y i := by
  ext i; fin_cases i
  · simp [PhiC]; ring
  · simp [PhiC]; ring
  · simp [PhiC]
  · simp [PhiC]

lemma PhiInvC_smul (c : ℂ) (x : C4) : PhiInvC (fun i => c * x i) = fun i => c * PhiInvC x i := by
  ext i; fin_cases i
  · simp [PhiInvC]; ring
  · simp [PhiInvC]; ring
  · simp [PhiInvC]
  · simp [PhiInvC]

lemma ProjEq_PhiC_iff {y₁ y₂ : C4} : ProjEq (PhiC y₁) (PhiC y₂) ↔ ProjEq y₁ y₂ := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun i => ?_⟩
    have hfn : PhiC y₁ = fun k => c * PhiC y₂ k := funext h
    have := congrFun (congrArg PhiInvC hfn) i
    rwa [PhiInvC_PhiC, PhiInvC_smul, PhiInvC_PhiC] at this
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun i => ?_⟩
    have hfn : y₁ = fun k => c * y₂ k := funext h
    rw [hfn, PhiC_smul]

/-! ### 3. Pointwise and formal `ℚ[u, v, w, t]` polynomial model `R32_poly` -/

/-- Coordinate change `Φ` evaluated on rational inputs `(u, v, w, t) ∈ ℚ⁴` inside `ℚ(√5)⁴`. -/
def PhiQ5 (u v w t : ℚ) : Fin 4 → Q5 :=
  ![⟨u, v⟩, ⟨u, -v⟩, ⟨w, 0⟩, ⟨t, 0⟩]

/-- Dot product in `ℚ(√5)⁴`. -/
def qdotQ5 (a b : Fin 4 → Q5) : Q5 :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3

def I2_Q5 (x : Fin 4 → Q5) : Q5 := qdotQ5 x x
def Pk_Q5 (k : ℕ) (x : Fin 4 → Q5) : Q5 := ∑ i : Fin 60, (qdotQ5 (V60_Q5 i) x) ^ k

/-- Pointwise evaluation of `S₃₂` over `ℚ(√5)⁴`. -/
def S32_Q5 (x : Fin 4 → Q5) : Q5 :=
  Pk_Q5 30 x * I2_Q5 x
    + Q5.ofRat a0_Q * Pk_Q5 20 x * Pk_Q5 12 x
    + Q5.ofRat a1_Q * Pk_Q5 20 x * (I2_Q5 x) ^ 6
    + Q5.ofRat a2_Q * (Pk_Q5 12 x) ^ 2 * (I2_Q5 x) ^ 4
    + Q5.ofRat a3_Q * Pk_Q5 12 x * (I2_Q5 x) ^ 10
    + Q5.ofRat a4_Q * (I2_Q5 x) ^ 16

/-- Formal linear form `rᵢ · Φ(X₀, X₁, X₂, X₃)` in `MvPolynomial (Fin 4) Q5`. -/
noncomputable def linForm_Phi_Q5 (i : Fin 60) : MvPolynomial (Fin 4) Q5 :=
  MvPolynomial.C (V60_Q5 i 0 + V60_Q5 i 1) * MvPolynomial.X 0
    + MvPolynomial.C ((V60_Q5 i 0 - V60_Q5 i 1) * Q5.sqrt5) * MvPolynomial.X 1
    + MvPolynomial.C (V60_Q5 i 2) * MvPolynomial.X 2
    + MvPolynomial.C (V60_Q5 i 3) * MvPolynomial.X 3

/-- Formal pulled-back `I₂ ∘ Φ = 2u² + 10v² + w² + t²` in `MvPolynomial (Fin 4) Q5`. -/
noncomputable def I2_Phi_Q5 : MvPolynomial (Fin 4) Q5 :=
  MvPolynomial.C (Q5.ofRat 2) * MvPolynomial.X 0 ^ 2
    + MvPolynomial.C (Q5.ofRat 10) * MvPolynomial.X 1 ^ 2
    + MvPolynomial.X 2 ^ 2
    + MvPolynomial.X 3 ^ 2

/-- Formal pulled-back power-sum invariant `Pₖ ∘ Φ` in `MvPolynomial (Fin 4) Q5`. -/
noncomputable def Pk_Phi_Q5 (k : ℕ) : MvPolynomial (Fin 4) Q5 :=
  ∑ i : Fin 60, (linForm_Phi_Q5 i) ^ k

/-- Formal pulled-back dotriacontic `S₃₂ ∘ Φ` in `MvPolynomial (Fin 4) Q5`. -/
noncomputable def R32_Q5_poly : MvPolynomial (Fin 4) Q5 :=
  Pk_Phi_Q5 30 * I2_Phi_Q5
    + MvPolynomial.C (Q5.ofRat a0_Q) * Pk_Phi_Q5 20 * Pk_Phi_Q5 12
    + MvPolynomial.C (Q5.ofRat a1_Q) * Pk_Phi_Q5 20 * I2_Phi_Q5 ^ 6
    + MvPolynomial.C (Q5.ofRat a2_Q) * Pk_Phi_Q5 12 ^ 2 * I2_Phi_Q5 ^ 4
    + MvPolynomial.C (Q5.ofRat a3_Q) * Pk_Phi_Q5 12 * I2_Phi_Q5 ^ 10
    + MvPolynomial.C (Q5.ofRat a4_Q) * I2_Phi_Q5 ^ 16

lemma map_conj_linForm_Phi_Q5 (i : Fin 60) :
    MvPolynomial.map Q5.conj (linForm_Phi_Q5 i) =
      (if galSwapNeg i then -1 else 1) * linForm_Phi_Q5 (galSwapIdx i) := by
  have ⟨h0, h1, h2, h3⟩ := galSwap_V60_Q5 i
  unfold linForm_Phi_Q5
  simp only [map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, map_sub, Q5.conj_sqrt5]
  rw [h0, h1, h2, h3]
  cases galSwapNeg i <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul,
    map_neg] <;> ring

lemma map_conj_Pk_Phi_Q5_even (m : ℕ) :
    MvPolynomial.map Q5.conj (Pk_Phi_Q5 (2 * m)) = Pk_Phi_Q5 (2 * m) := by
  unfold Pk_Phi_Q5
  rw [map_sum]
  refine Finset.sum_equiv galSwapEquiv (fun _ => by simp) fun i _ => ?_
  rw [map_pow, map_conj_linForm_Phi_Q5, mul_pow]
  have hsign : ((if galSwapNeg i then (-1 : MvPolynomial (Fin 4) Q5) else 1)) ^ (2 * m) = 1 := by
    cases galSwapNeg i <;> simp [pow_mul]
  rw [hsign, one_mul]
  rfl

lemma map_conj_I2_Phi_Q5 : MvPolynomial.map Q5.conj I2_Phi_Q5 = I2_Phi_Q5 := by
  unfold I2_Phi_Q5
  simp [Q5.conj_ofRat]

/-- Formal Galois invariance: every coefficient of `R32_Q5_poly` is fixed by `Gal(ℚ(√5)/ℚ)`. -/
theorem R32_Q5_poly_conj_fixed : MvPolynomial.map Q5.conj R32_Q5_poly = R32_Q5_poly := by
  unfold R32_Q5_poly
  simp only [map_add, map_mul, map_pow, MvPolynomial.map_C, Q5.conj_ofRat,
    map_conj_I2_Phi_Q5]
  have h30 := map_conj_Pk_Phi_Q5_even 15
  have h20 := map_conj_Pk_Phi_Q5_even 10
  have h12 := map_conj_Pk_Phi_Q5_even 6
  rw [h30, h20, h12]

/-- Every coefficient of `R32_Q5_poly` has zero `√5`-component. -/
theorem R32_Q5_poly_coeff_b_eq_zero (d : Fin 4 →₀ ℕ) : (R32_Q5_poly.coeff d).b = 0 := by
  have h := congrArg (fun p : MvPolynomial (Fin 4) Q5 => p.coeff d) R32_Q5_poly_conj_fixed
  rw [MvPolynomial.coeff_map] at h
  exact (Q5.conj_eq_self_iff _).mp h

/-- The exact rational dotriacontic polynomial `R₃₂(u, v, w, t) ∈ ℚ[u, v, w, t]`. -/
noncomputable def R32_poly : MvPolynomial (Fin 4) ℚ :=
  ∑ d ∈ R32_Q5_poly.support, MvPolynomial.monomial d (R32_Q5_poly.coeff d).a

lemma R32_poly_coeff (d : Fin 4 →₀ ℕ) : R32_poly.coeff d = (R32_Q5_poly.coeff d).a := by
  unfold R32_poly
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hd : d ∈ R32_Q5_poly.support
  · rw [Finset.sum_eq_single d]
    · simp
    · intro b _ hbd; simp [hbd]
    · intro h; exact absurd hd h
  · rw [Finset.sum_eq_zero]
    · have h0 : R32_Q5_poly.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
      simp [h0]
    · intro b hb; simp [show b ≠ d from fun h => hd (h ▸ hb)]

/-- Embedding `R32_poly ∈ ℚ[u, v, w, t]` into `ℚ(√5)[u, v, w, t]` recovers `R32_Q5_poly` identically. -/
theorem R32_poly_map_ofRat : MvPolynomial.map Q5.ofRat R32_poly = R32_Q5_poly := by
  apply MvPolynomial.ext
  intro d
  rw [MvPolynomial.coeff_map, R32_poly_coeff]
  exact Q5.ext rfl (R32_Q5_poly_coeff_b_eq_zero d).symm

lemma eval₂_linForm_Phi_Q5 (y : C4) (i : Fin 60) :
    MvPolynomial.eval₂Hom Q5.toC y (linForm_Phi_Q5 i) = qdotC (V60_C i) (PhiC y) := by
  unfold linForm_Phi_Q5 qdotC PhiC
  simp only [map_add, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', map_sub,
    V60_Q5_toC, Q5.toC_sqrt5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma eval₂_Pk_Phi_Q5 (k : ℕ) (y : C4) :
    MvPolynomial.eval₂Hom Q5.toC y (Pk_Phi_Q5 k) = Pk k (PhiC y) := by
  unfold Pk_Phi_Q5 Pk
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, eval₂_linForm_Phi_Q5]

lemma eval₂_I2_Phi_Q5 (y : C4) :
    MvPolynomial.eval₂Hom Q5.toC y I2_Phi_Q5 = I2 (PhiC y) := by
  unfold I2_Phi_Q5 I2 qnorm2C qdotC PhiC
  simp only [map_add, map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
    Q5.toC_ofRat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := Z5.sqrt5_sq_C
  push_cast
  linear_combination -2 * (y 1) ^ 2 * h5

/-- Exact evaluation identity: `R32_poly ∈ ℚ[u, v, w, t]` evaluates identically to `S32 ∘ Φ` on `ℂ⁴`. -/
theorem R32_poly_eval_eq (y : C4) :
    MvPolynomial.eval₂ (algebraMap ℚ ℂ) y R32_poly = S32 (PhiC y) := by
  have hmap : MvPolynomial.eval₂ (algebraMap ℚ ℂ) y R32_poly =
      MvPolynomial.eval₂Hom Q5.toC y R32_Q5_poly := by
    change MvPolynomial.eval₂ (algebraMap ℚ ℂ) y R32_poly = MvPolynomial.eval₂ Q5.toC y R32_Q5_poly
    rw [← R32_poly_map_ofRat, MvPolynomial.eval₂_map, Q5.toC_comp_ofRat]
  rw [hmap]
  unfold R32_Q5_poly S32 P30 P20 P12
  simp only [map_add, map_mul, map_pow, MvPolynomial.eval₂Hom_C, Q5.toC_ofRat,
    eval₂_Pk_Phi_Q5, eval₂_I2_Phi_Q5,
    a0_Q_cast, a1_Q_cast, a2_Q_cast, a3_Q_cast, a4_Q_cast]

/-- Pointwise evaluation of `R32_Q5_poly` on `ℚ⁴` matches `S32_Q5 ∘ PhiQ5`. -/
lemma eval_R32_Q5_poly_eq_S32_Q5 (u v w t : ℚ) :
    MvPolynomial.eval (fun j : Fin 4 => Q5.ofRat (![u, v, w, t] j)) R32_Q5_poly =
      S32_Q5 (PhiQ5 u v w t) := by
  have hlin : ∀ i : Fin 60,
      MvPolynomial.eval (fun j : Fin 4 => Q5.ofRat (![u, v, w, t] j)) (linForm_Phi_Q5 i) =
        qdotQ5 (V60_Q5 i) (PhiQ5 u v w t) := fun i => by
    unfold linForm_Phi_Q5 qdotQ5 PhiQ5
    simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h0 : (⟨u, v⟩ : Q5) = Q5.ofRat u + Q5.sqrt5 * Q5.ofRat v := by ext <;> simp
    have h1 : (⟨u, -v⟩ : Q5) = Q5.ofRat u - Q5.sqrt5 * Q5.ofRat v := by ext <;> simp
    have h2 : (⟨w, 0⟩ : Q5) = Q5.ofRat w := rfl
    have h3 : (⟨t, 0⟩ : Q5) = Q5.ofRat t := rfl
    rw [h0, h1, h2, h3]; ring
  have hPk : ∀ k : ℕ,
      MvPolynomial.eval (fun j : Fin 4 => Q5.ofRat (![u, v, w, t] j)) (Pk_Phi_Q5 k) =
        Pk_Q5 k (PhiQ5 u v w t) := fun k => by
    unfold Pk_Phi_Q5 Pk_Q5
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_pow, hlin]
  have hI2 : MvPolynomial.eval (fun j : Fin 4 => Q5.ofRat (![u, v, w, t] j)) I2_Phi_Q5 =
      I2_Q5 (PhiQ5 u v w t) := by
    unfold I2_Phi_Q5 I2_Q5 qdotQ5 PhiQ5
    simp only [map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ext <;> simp [sq] <;> ring
  unfold R32_Q5_poly S32_Q5
  simp only [map_add, map_mul, map_pow, MvPolynomial.eval_C, hPk, hI2]

/-- Pointwise Galois rationality: for all `(u, v, w, t) ∈ ℚ⁴`, the `√5`-component of
    `S₃₂(u + √5 v, u - √5 v, w, t)` vanishes identically. -/
theorem S32_Q5_Phi_b_eq_zero (u v w t : ℚ) : (S32_Q5 (PhiQ5 u v w t)).b = 0 := by
  rw [← eval_R32_Q5_poly_eq_S32_Q5, ← R32_poly_map_ofRat]
  have h : MvPolynomial.eval (fun j : Fin 4 => Q5.ofRat (![u, v, w, t] j))
      (MvPolynomial.map Q5.ofRat R32_poly) =
      Q5.ofRat (MvPolynomial.eval ![u, v, w, t] R32_poly) := by
    rw [MvPolynomial.eval_map]
    exact (MvPolynomial.hom_eval₂ R32_poly (RingHom.id ℚ) Q5.ofRat ![u, v, w, t]).symm
  rw [h]
  rfl

/-- Exact rational value on `ℚ⁴`: `S₃₂(Φ(u,v,w,t))` equals the cast of the rational part in `ℂ`. -/
theorem S32_Q5_Phi_toC (u v w t : ℚ) :
    ((S32_Q5 (PhiQ5 u v w t)).a : ℂ) = S32 (PhiC ![(u : ℂ), (v : ℂ), (w : ℂ), (t : ℂ)]) := by
  have hb := S32_Q5_Phi_b_eq_zero u v w t
  have hq : Q5.ofRat (S32_Q5 (PhiQ5 u v w t)).a = S32_Q5 (PhiQ5 u v w t) :=
    Q5.ext rfl (by simp [hb])
  rw [← Q5.toC_ofRat, hq, ← eval_R32_Q5_poly_eq_S32_Q5, ← R32_poly_eval_eq,
    ← R32_poly_map_ofRat, MvPolynomial.eval_map]
  have hcomp : Q5.toC (MvPolynomial.eval₂ Q5.ofRat (fun j : Fin 4 => Q5.ofRat (![u, v, w, t] j)) R32_poly) =
      MvPolynomial.eval₂ (Q5.toC.comp Q5.ofRat)
        (fun j : Fin 4 => Q5.toC (Q5.ofRat (![u, v, w, t] j))) R32_poly :=
    MvPolynomial.hom_eval₂ R32_poly Q5.ofRat Q5.toC _
  rw [hcomp, Q5.toC_comp_ofRat]
  congr 1
  ext j; fin_cases j <;> simp [Q5.toC_ofRat]

/-- Homogeneity of `R32_Q5_poly` of degree `32`. -/
lemma R32_Q5_poly_isHomogeneous : R32_Q5_poly.IsHomogeneous 32 := by
  have hX : ∀ j : Fin 4, (MvPolynomial.X j : MvPolynomial (Fin 4) Q5).IsHomogeneous 1 :=
    fun j => MvPolynomial.isHomogeneous_X Q5 j
  have hC : ∀ c : Q5, (MvPolynomial.C c : MvPolynomial (Fin 4) Q5).IsHomogeneous 0 :=
    fun c => MvPolynomial.isHomogeneous_C (Fin 4) c
  have hlin : ∀ i : Fin 60, (linForm_Phi_Q5 i).IsHomogeneous 1 := fun i => by
    unfold linForm_Phi_Q5
    have ht0 : (MvPolynomial.C (V60_Q5 i 0 + V60_Q5 i 1) * MvPolynomial.X 0 :
        MvPolynomial (Fin 4) Q5).IsHomogeneous 1 := by
      simpa only [zero_add] using (hC (V60_Q5 i 0 + V60_Q5 i 1)).mul (hX 0)
    have ht1 : (MvPolynomial.C ((V60_Q5 i 0 - V60_Q5 i 1) * Q5.sqrt5) * MvPolynomial.X 1 :
        MvPolynomial (Fin 4) Q5).IsHomogeneous 1 := by
      simpa only [zero_add] using (hC ((V60_Q5 i 0 - V60_Q5 i 1) * Q5.sqrt5)).mul (hX 1)
    have ht2 : (MvPolynomial.C (V60_Q5 i 2) * MvPolynomial.X 2 :
        MvPolynomial (Fin 4) Q5).IsHomogeneous 1 := by
      simpa only [zero_add] using (hC (V60_Q5 i 2)).mul (hX 2)
    have ht3 : (MvPolynomial.C (V60_Q5 i 3) * MvPolynomial.X 3 :
        MvPolynomial (Fin 4) Q5).IsHomogeneous 1 := by
      simpa only [zero_add] using (hC (V60_Q5 i 3)).mul (hX 3)
    exact ((ht0.add ht1).add ht2).add ht3
  have hPk : ∀ k : ℕ, (Pk_Phi_Q5 k).IsHomogeneous k := fun k => by
    unfold Pk_Phi_Q5
    exact MvPolynomial.IsHomogeneous.sum Finset.univ _ k fun i _ => by
      simpa using (hlin i).pow k
  have hI2 : I2_Phi_Q5.IsHomogeneous 2 := by
    unfold I2_Phi_Q5
    have hX2 : ∀ j : Fin 4, ((MvPolynomial.X j : MvPolynomial (Fin 4) Q5) ^ 2).IsHomogeneous 2 :=
      fun j => by simpa using (hX j).pow 2
    have ht0 : (MvPolynomial.C (Q5.ofRat 2) * MvPolynomial.X 0 ^ 2 :
        MvPolynomial (Fin 4) Q5).IsHomogeneous 2 := by
      simpa only [zero_add] using (hC (Q5.ofRat 2)).mul (hX2 0)
    have ht1 : (MvPolynomial.C (Q5.ofRat 10) * MvPolynomial.X 1 ^ 2 :
        MvPolynomial (Fin 4) Q5).IsHomogeneous 2 := by
      simpa only [zero_add] using (hC (Q5.ofRat 10)).mul (hX2 1)
    exact ((ht0.add ht1).add (hX2 2)).add (hX2 3)
  unfold R32_Q5_poly
  have t1 : (Pk_Phi_Q5 30 * I2_Phi_Q5).IsHomogeneous 32 := (hPk 30).mul hI2
  have t2 : (MvPolynomial.C (Q5.ofRat a0_Q) * Pk_Phi_Q5 20 * Pk_Phi_Q5 12).IsHomogeneous 32 := by
    simpa only [zero_add] using ((hC _).mul (hPk 20)).mul (hPk 12)
  have t3 : (MvPolynomial.C (Q5.ofRat a1_Q) * Pk_Phi_Q5 20 * I2_Phi_Q5 ^ 6).IsHomogeneous 32 := by
    simpa only [zero_add] using ((hC _).mul (hPk 20)).mul (hI2.pow 6)
  have t4 : (MvPolynomial.C (Q5.ofRat a2_Q) * Pk_Phi_Q5 12 ^ 2 * I2_Phi_Q5 ^ 4).IsHomogeneous 32 := by
    simpa only [zero_add] using ((hC _).mul ((hPk 12).pow 2)).mul (hI2.pow 4)
  have t5 : (MvPolynomial.C (Q5.ofRat a3_Q) * Pk_Phi_Q5 12 * I2_Phi_Q5 ^ 10).IsHomogeneous 32 := by
    simpa only [zero_add] using ((hC _).mul (hPk 12)).mul (hI2.pow 10)
  have t6 : (MvPolynomial.C (Q5.ofRat a4_Q) * I2_Phi_Q5 ^ 16).IsHomogeneous 32 := by
    simpa only [zero_add] using (hC _).mul (hI2.pow 16)
  exact ((((t1.add t2).add t3).add t4).add t5).add t6

/-- `R32_poly ∈ ℚ[u, v, w, t]` is homogeneous of degree `32`. -/
theorem R32_poly_isHomogeneous : R32_poly.IsHomogeneous 32 := by
  intro d hd
  have hd' : R32_Q5_poly.coeff d ≠ 0 := by
    intro h0
    apply hd
    rw [R32_poly_coeff, h0, Q5.zero_a]
  exact R32_Q5_poly_isHomogeneous hd'

/-- Explicit non-vanishing of `S₃₂` at the vertex `e₀ = (1, 0, 0, 0)`. -/
lemma S32_e0_ne_zero : S32 ![1, 0, 0, 0] ≠ 0 := by
  have heq : (![1, 0, 0, 0] : C4) = embed3 ![1, 0, 0] := by
    ext i; fin_cases i <;> simp [embed3]
  rw [heq, S32_line_factored]
  norm_num

/-- `R32_poly` is nonzero in `ℚ[u, v, w, t]`. -/
theorem R32_poly_ne_zero : R32_poly ≠ 0 := by
  intro h0
  have h := R32_poly_eval_eq (PhiInvC ![1, 0, 0, 0])
  rw [h0, MvPolynomial.eval₂_zero, PhiC_PhiInvC] at h
  exact S32_e0_ne_zero h.symm

/-- `R32_poly ∈ ℚ[u, v, w, t]` has exact total degree `32`. -/
theorem R32_poly_totalDegree : R32_poly.totalDegree = 32 :=
  R32_poly_isHomogeneous.totalDegree R32_poly_ne_zero

/-! ### 4. Pulled-back surface `R32 = S32 ∘ Φ`, analytic derivatives, and Hessian transport -/

/-- Pulled-back surface function `R₃₂(y) = S₃₂(Φ(y))` on `ℂ⁴`. -/
noncomputable def R32 (y : C4) : ℂ := S32 (PhiC y)

/-- First partial derivative `∂R₃₂/∂y_j = ∑_a Φ_{a,j} · (∂S₃₂/∂x_a)(Φ(y))`. -/
noncomputable def R32_d (j : Fin 4) (y : C4) : ℂ :=
  ∑ a : Fin 4, PhiMat a j * S32_d a (PhiC y)

/-- Second partial derivative `∂²R₃₂/(∂y_j ∂y_l) = ∑_{a,b} Φ_{a,j} · (∂²S₃₂/∂x_a ∂x_b)(Φ(y)) · Φ_{b,l}`. -/
noncomputable def R32_dd (j l : Fin 4) (y : C4) : ℂ :=
  ∑ a : Fin 4, ∑ b : Fin 4, PhiMat a j * S32_dd a b (PhiC y) * PhiMat b l

/-- The `4 × 4` Hessian matrix of `R₃₂`. -/
noncomputable def Hess4R32 (y : C4) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun j l => R32_dd j l y

lemma Hess4R32_eq (y : C4) : Hess4R32 y = PhiMatᵀ * Hess4 (PhiC y) * PhiMat := by
  ext j l
  simp only [Hess4R32, R32_dd, Hess4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  ring

private lemma hasDerivAt_coord_line (x v : C4) (t0 : ℂ) (a : Fin 4) :
    HasDerivAt (fun t : ℂ => x a + (t - t0) * v a) (v a) t0 := by
  have h1 : HasDerivAt (fun _ : ℂ => x a) 0 t0 := hasDerivAt_const t0 (x a)
  have h2 : HasDerivAt (fun t : ℂ => (t - t0) * v a) (1 * v a) t0 :=
    ((hasDerivAt_id' t0).sub_const t0).mul_const (v a)
  simpa using hasDerivAt_add' h1 h2

private lemma hasDerivAt_qdot_line (x v : C4) (t0 : ℂ) (i : Fin 60) :
    HasDerivAt (fun t : ℂ => qdotC (V60_C i) (fun a => x a + (t - t0) * v a))
      (qdotC (V60_C i) v) t0 := by
  unfold qdotC
  have h0 := (hasDerivAt_coord_line x v t0 0).const_mul (V60_C i 0)
  have h1 := (hasDerivAt_coord_line x v t0 1).const_mul (V60_C i 1)
  have h2 := (hasDerivAt_coord_line x v t0 2).const_mul (V60_C i 2)
  have h3 := (hasDerivAt_coord_line x v t0 3).const_mul (V60_C i 3)
  exact hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' h0 h1) h2) h3

private lemma hasDerivAt_I2_line (x v : C4) (t0 : ℂ) :
    HasDerivAt (fun t : ℂ => I2 (fun a => x a + (t - t0) * v a))
      (∑ a : Fin 4, v a * I2_d a x) t0 := by
  unfold I2 qnorm2C qdotC I2_d
  have h0 := hasDerivAt_mul' (hasDerivAt_coord_line x v t0 0) (hasDerivAt_coord_line x v t0 0)
  have h1 := hasDerivAt_mul' (hasDerivAt_coord_line x v t0 1) (hasDerivAt_coord_line x v t0 1)
  have h2 := hasDerivAt_mul' (hasDerivAt_coord_line x v t0 2) (hasDerivAt_coord_line x v t0 2)
  have h3 := hasDerivAt_mul' (hasDerivAt_coord_line x v t0 3) (hasDerivAt_coord_line x v t0 3)
  refine (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' h0 h1) h2) h3).congr_deriv ?_
  simp [Fin.sum_univ_four]; ring

private lemma hasDerivAt_Pk_line (x v : C4) (t0 : ℂ) (k : ℕ) (_hk : 1 ≤ k) :
    HasDerivAt (fun t : ℂ => Pk k (fun a => x a + (t - t0) * v a))
      (∑ a : Fin 4, v a * Pk_d k a x) t0 := by
  unfold Pk Pk_d
  have hterm : ∀ i : Fin 60,
      HasDerivAt (fun t : ℂ => (qdotC (V60_C i) (fun a => x a + (t - t0) * v a)) ^ k)
        ((k : ℂ) * (qdotC (V60_C i) x) ^ (k - 1) * qdotC (V60_C i) v) t0 := fun i => by
    refine (hasDerivAt_pow' (hasDerivAt_qdot_line x v t0 i) k).congr_deriv ?_
    have h0 : qdotC (V60_C i) (fun a => x a + (t0 - t0) * v a) = qdotC (V60_C i) x := by
      simp [qdotC]
    rw [h0]
  refine (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)).congr_deriv ?_
  simp only [Fin.sum_univ_four, qdotC, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma hasDerivAt_Pk_d_line (x v : C4) (t0 : ℂ) (a : Fin 4) (k : ℕ) (hk : 2 ≤ k) :
    HasDerivAt (fun t : ℂ => Pk_d k a (fun b => x b + (t - t0) * v b))
      (∑ b : Fin 4, v b * Pk_dd k a b x) t0 := by
  unfold Pk_d Pk_dd
  have hterm : ∀ i : Fin 60,
      HasDerivAt (fun t : ℂ => (qdotC (V60_C i) (fun b => x b + (t - t0) * v b)) ^ (k - 1) * V60_C i a)
        (((k - 1 : ℕ) : ℂ) * (qdotC (V60_C i) x) ^ (k - 2) * qdotC (V60_C i) v * V60_C i a) t0 := fun i => by
    refine ((hasDerivAt_pow' (hasDerivAt_qdot_line x v t0 i) (k - 1)).mul_const (V60_C i a)).congr_deriv ?_
    have h0 : qdotC (V60_C i) (fun b => x b + (t0 - t0) * v b) = qdotC (V60_C i) x := by
      simp [qdotC]
    have hsub : k - 1 - 1 = k - 2 := by omega
    rw [h0, hsub]
  refine ((HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)).const_mul (k : ℂ)).congr_deriv ?_
  simp only [Fin.sum_univ_four, qdotC, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by push_cast; ring

private lemma hasDerivAt_S32_along_line (x v : C4) (t0 : ℂ) :
    HasDerivAt (fun t : ℂ => S32 (fun i => x i + (t - t0) * v i))
      (∑ a : Fin 4, v a * S32_d a x) t0 := by
  have hI2 := hasDerivAt_I2_line x v t0
  have h30 : HasDerivAt (fun t : ℂ => P30 (fun a => x a + (t - t0) * v a)) (∑ a : Fin 4, v a * P30_d a x) t0 :=
    hasDerivAt_Pk_line x v t0 30 (by omega)
  have h20 : HasDerivAt (fun t : ℂ => P20 (fun a => x a + (t - t0) * v a)) (∑ a : Fin 4, v a * P20_d a x) t0 :=
    hasDerivAt_Pk_line x v t0 20 (by omega)
  have h12 : HasDerivAt (fun t : ℂ => P12 (fun a => x a + (t - t0) * v a)) (∑ a : Fin 4, v a * P12_d a x) t0 :=
    hasDerivAt_Pk_line x v t0 12 (by omega)
  have h0eq : (fun i : Fin 4 => x i + (t0 - t0) * v i) = x := by ext i; simp
  unfold S32
  have ht1 := hasDerivAt_mul' h30 hI2
  have ht2 := hasDerivAt_mul' (h20.const_mul a0_val) h12
  have ht3 := hasDerivAt_mul' (h20.const_mul a1_val) (hasDerivAt_pow' hI2 6)
  have ht4 := hasDerivAt_mul' ((hasDerivAt_pow' h12 2).const_mul a2_val) (hasDerivAt_pow' hI2 4)
  have ht5 := hasDerivAt_mul' (h12.const_mul a3_val) (hasDerivAt_pow' hI2 10)
  have ht6 := (hasDerivAt_pow' hI2 16).const_mul a4_val
  have hall := hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' ht1 ht2) ht3) ht4) ht5) ht6
  refine hall.congr_deriv ?_
  rw [h0eq]
  unfold S32_d dS_I2 dS_P12 dS_P20 dS_P30
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => by ring

private lemma hasDerivAt_S32_d_along_line (x v : C4) (t0 : ℂ) (a : Fin 4) :
    HasDerivAt (fun t : ℂ => S32_d a (fun i => x i + (t - t0) * v i))
      (∑ b : Fin 4, v b * S32_dd a b x) t0 := by
  have h0eq : (fun i : Fin 4 => x i + (t0 - t0) * v i) = x := by ext i; simp
  have hI2 := hasDerivAt_I2_line x v t0
  have hI2_d : HasDerivAt (fun t : ℂ => I2_d a (fun b => x b + (t - t0) * v b)) (2 * v a) t0 := by
    unfold I2_d; exact (hasDerivAt_coord_line x v t0 a).const_mul 2
  have h30 : HasDerivAt (fun t : ℂ => P30 (fun b => x b + (t - t0) * v b)) (∑ b : Fin 4, v b * P30_d b x) t0 :=
    hasDerivAt_Pk_line x v t0 30 (by omega)
  have h20 : HasDerivAt (fun t : ℂ => P20 (fun b => x b + (t - t0) * v b)) (∑ b : Fin 4, v b * P20_d b x) t0 :=
    hasDerivAt_Pk_line x v t0 20 (by omega)
  have h12 : HasDerivAt (fun t : ℂ => P12 (fun b => x b + (t - t0) * v b)) (∑ b : Fin 4, v b * P12_d b x) t0 :=
    hasDerivAt_Pk_line x v t0 12 (by omega)
  have h30d : HasDerivAt (fun t : ℂ => P30_d a (fun b => x b + (t - t0) * v b)) (∑ b : Fin 4, v b * P30_dd a b x) t0 :=
    hasDerivAt_Pk_d_line x v t0 a 30 (by omega)
  have h20d : HasDerivAt (fun t : ℂ => P20_d a (fun b => x b + (t - t0) * v b)) (∑ b : Fin 4, v b * P20_dd a b x) t0 :=
    hasDerivAt_Pk_d_line x v t0 a 20 (by omega)
  have h12d : HasDerivAt (fun t : ℂ => P12_d a (fun b => x b + (t - t0) * v b)) (∑ b : Fin 4, v b * P12_dd a b x) t0 :=
    hasDerivAt_Pk_d_line x v t0 a 12 (by omega)
  set gI2 := ∑ b : Fin 4, v b * I2_d b x
  set g12 := ∑ b : Fin 4, v b * P12_d b x
  set g20 := ∑ b : Fin 4, v b * P20_d b x
  set g30 := ∑ b : Fin 4, v b * P30_d b x
  have hdS_I2 : HasDerivAt (fun t : ℂ => dS_I2 (fun b => x b + (t - t0) * v b))
      (g30 + d2S_II x * gI2 + d2S_I12 x * g12 + d2S_I20 x * g20) t0 := by
    unfold dS_I2
    have s1 := h30
    have s2 := hasDerivAt_mul' (h20.const_mul (6 * a1_val)) (hasDerivAt_pow' hI2 5)
    have s3 := hasDerivAt_mul' ((hasDerivAt_pow' h12 2).const_mul (4 * a2_val)) (hasDerivAt_pow' hI2 3)
    have s4 := hasDerivAt_mul' (h12.const_mul (10 * a3_val)) (hasDerivAt_pow' hI2 9)
    have s5 := (hasDerivAt_pow' hI2 15).const_mul (16 * a4_val)
    have hall := hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' s1 s2) s3) s4) s5
    refine hall.congr_deriv ?_
    rw [h0eq]
    unfold d2S_II d2S_I12 d2S_I20
    ring
  have hdS_P12 : HasDerivAt (fun t : ℂ => dS_P12 (fun b => x b + (t - t0) * v b))
      (a0_val * g20 + d2S_1212 x * g12 + d2S_I12 x * gI2) t0 := by
    unfold dS_P12
    have s1 := h20.const_mul a0_val
    have s2 := hasDerivAt_mul' (h12.const_mul (2 * a2_val)) (hasDerivAt_pow' hI2 4)
    have s3 := (hasDerivAt_pow' hI2 10).const_mul a3_val
    have hall := hasDerivAt_add' (hasDerivAt_add' s1 s2) s3
    refine hall.congr_deriv ?_
    rw [h0eq]
    unfold d2S_1212 d2S_I12
    ring
  have hdS_P20 : HasDerivAt (fun t : ℂ => dS_P20 (fun b => x b + (t - t0) * v b))
      (a0_val * g12 + d2S_I20 x * gI2) t0 := by
    unfold dS_P20
    have s1 := h12.const_mul a0_val
    have s2 := (hasDerivAt_pow' hI2 6).const_mul a1_val
    have hall := hasDerivAt_add' s1 s2
    refine hall.congr_deriv ?_
    rw [h0eq]
    unfold d2S_I20
    ring
  have hdS_P30 : HasDerivAt (fun t : ℂ => dS_P30 (fun b => x b + (t - t0) * v b)) gI2 t0 := hI2
  unfold S32_d
  have u1 := hasDerivAt_mul' hdS_I2 hI2_d
  have u2 := hasDerivAt_mul' hdS_P12 h12d
  have u3 := hasDerivAt_mul' hdS_P20 h20d
  have u4 := hasDerivAt_mul' hdS_P30 h30d
  have hall := hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' u1 u2) u3) u4
  refine hall.congr_deriv ?_
  rw [h0eq]
  have hδ : ∑ b : Fin 4, v b * (dS_I2 x * (2 * (if a = b then (1 : ℂ) else 0))) =
      dS_I2 x * (2 * v a) := by
    rw [Finset.sum_eq_single a]
    · simp; ring
    · intro b _ hba; simp [Ne.symm hba]
    · intro h; exact absurd (Finset.mem_univ a) h
  unfold S32_dd
  have hsplit : ∑ b : Fin 4, v b *
      (dS_I2 x * (2 * (if a = b then (1 : ℂ) else 0))
        + dS_P12 x * P12_dd a b x + dS_P20 x * P20_dd a b x + dS_P30 x * P30_dd a b x
        + d2S_II x * I2_d a x * I2_d b x
        + d2S_I12 x * (I2_d a x * P12_d b x + P12_d a x * I2_d b x)
        + d2S_I20 x * (I2_d a x * P20_d b x + P20_d a x * I2_d b x)
        + (I2_d a x * P30_d b x + P30_d a x * I2_d b x)
        + d2S_1212 x * P12_d a x * P12_d b x
        + a0_val * (P12_d a x * P20_d b x + P20_d a x * P12_d b x)) =
      (∑ b : Fin 4, v b * (dS_I2 x * (2 * (if a = b then (1 : ℂ) else 0))))
      + dS_P12 x * (∑ b : Fin 4, v b * P12_dd a b x)
      + dS_P20 x * (∑ b : Fin 4, v b * P20_dd a b x)
      + dS_P30 x * (∑ b : Fin 4, v b * P30_dd a b x)
      + d2S_II x * I2_d a x * gI2
      + d2S_I12 x * (I2_d a x * g12 + P12_d a x * gI2)
      + d2S_I20 x * (I2_d a x * g20 + P20_d a x * gI2)
      + (I2_d a x * g30 + P30_d a x * gI2)
      + d2S_1212 x * P12_d a x * g12
      + a0_val * (P12_d a x * g20 + P20_d a x * g12) := by
    simp only [gI2, g12, g20, g30, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hsplit, hδ]
  ring

private lemma PhiC_upd_eq (y : C4) (j : Fin 4) (t : ℂ) :
    PhiC (upd y j t) = fun i => PhiC y i + (t - y j) * PhiMat i j := by
  ext i
  fin_cases i <;> fin_cases j <;> simp [PhiC, PhiMat, upd, Function.update] <;> ring

/-- Analytic verification of all 4 first partial derivatives of the rational model `R₃₂`. -/
theorem hasDerivAt_R32 (y : C4) (j : Fin 4) :
    HasDerivAt (fun t => R32 (upd y j t)) (R32_d j y) (y j) := by
  have hfun : (fun t => R32 (upd y j t)) =
      (fun t => S32 (fun a => PhiC y a + (t - y j) * PhiMat a j)) :=
    funext fun t => congrArg S32 (PhiC_upd_eq y j t)
  rw [hfun]
  exact hasDerivAt_S32_along_line (PhiC y) (fun a => PhiMat a j) (y j)

/-- Analytic verification of all 16 second partial derivatives of the rational model `R₃₂`. -/
theorem hasDerivAt_R32_d (y : C4) (j l : Fin 4) :
    HasDerivAt (fun t => R32_d j (upd y l t)) (R32_dd j l y) (y l) := by
  have hterm : ∀ a : Fin 4,
      HasDerivAt (fun t => PhiMat a j * S32_d a (PhiC (upd y l t)))
        (PhiMat a j * ∑ b : Fin 4, PhiMat b l * S32_dd a b (PhiC y)) (y l) := fun a => by
    have hfun : (fun t => PhiMat a j * S32_d a (PhiC (upd y l t))) =
        (fun t => PhiMat a j * S32_d a (fun b => PhiC y b + (t - y l) * PhiMat b l)) :=
      funext fun t => by rw [PhiC_upd_eq]
    rw [hfun]
    exact (hasDerivAt_S32_d_along_line (PhiC y) (fun b => PhiMat b l) (y l) a).const_mul (PhiMat a j)
  unfold R32_d R32_dd
  refine (HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => hterm a)).congr_deriv ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Projective singularity of `R₃₂`. -/
def IsProjSingularR32 (y : C4) : Prop :=
  y ≠ 0 ∧ R32 y = 0 ∧ ∀ j : Fin 4, R32_d j y = 0

/-- Ordinary double point (`A₁` node) of `R₃₂`: singular and `ker(Hess4R32 y) = span {y}`. -/
def IsA1NodeR32 (y : C4) : Prop :=
  IsProjSingularR32 y ∧ ∀ w : C4, (Hess4R32 y).mulVec w = 0 → ∃ c : ℂ, ∀ i, w i = c * y i

/-- Real Hessian bilinear form of `R₃₂`. -/
noncomputable def hessBilinR_R32 (pR v1 v2 : R4) : ℝ :=
  (∑ i : Fin 4, ∑ j : Fin 4, (v1 i : ℂ) * R32_dd i j (toC4 pR) * (v2 j : ℂ)).re

/-- Real conical `A₁` node of `R₃₂` (signature `(1, 2)`: one positive, two negative directions). -/
def IsRealConicalA1NodeR32 (y : C4) : Prop :=
  IsA1NodeR32 y ∧ ∃ pR : R4, ProjEq y (toC4 pR) ∧
    ∃ v1 v2 v3 : R4,
      hessBilinR_R32 pR v1 v1 < 0 ∧ hessBilinR_R32 pR v2 v2 < 0 ∧ hessBilinR_R32 pR v3 v3 > 0 ∧
      hessBilinR_R32 pR v1 v2 = 0 ∧ hessBilinR_R32 pR v1 v3 = 0 ∧ hessBilinR_R32 pR v2 v3 = 0

lemma R32_d_eq_mulVec (y : C4) : (fun j => R32_d j y) = PhiMatᵀ.mulVec (fun a => S32_d a (PhiC y)) := by
  ext j; simp [R32_d, Matrix.mulVec, dotProduct, Matrix.transpose_apply]

lemma IsProjSingularR32_iff (y : C4) : IsProjSingularR32 y ↔ IsProjSingular (PhiC y) := by
  unfold IsProjSingularR32 IsProjSingular R32
  constructor
  · rintro ⟨hy, hR, hRd⟩
    refine ⟨mt (PhiC_eq_zero_iff y).mp hy, hR, fun a => ?_⟩
    have hmul : PhiMatᵀ.mulVec (fun b => S32_d b (PhiC y)) = 0 := by
      rw [← R32_d_eq_mulVec]; ext j; exact hRd j
    have hinv : PhiMatInvᵀ * PhiMatᵀ = 1 := by
      rw [← Matrix.transpose_mul, PhiMat_mul_inv, Matrix.transpose_one]
    have h0 := congrArg (PhiMatInvᵀ.mulVec) hmul
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at h0
    exact congrFun h0 a
  · rintro ⟨hPx, hS, hSd⟩
    refine ⟨mt (PhiC_eq_zero_iff y).mpr hPx, hS, fun j => ?_⟩
    unfold R32_d; simp [hSd]

lemma IsA1NodeR32_iff (y : C4) : IsA1NodeR32 y ↔ IsA1Node (PhiC y) := by
  unfold IsA1NodeR32 IsA1Node
  rw [IsProjSingularR32_iff]
  constructor
  · rintro ⟨hs, hker⟩
    refine ⟨hs, fun w hw => ?_⟩
    have hw' : (Hess4R32 y).mulVec (PhiInvC w) = 0 := by
      rw [Hess4R32_eq, PhiInvC_eq_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        Matrix.mul_assoc, PhiMat_mul_inv, Matrix.mul_one, ← Matrix.mulVec_mulVec,
        hw, Matrix.mulVec_zero]
    obtain ⟨c, hc⟩ := hker (PhiInvC w) hw'
    refine ⟨c, fun i => ?_⟩
    have hfn : PhiInvC w = fun k => c * y k := funext hc
    have := congrFun (congrArg PhiC hfn) i
    rwa [PhiC_PhiInvC, PhiC_smul] at this
  · rintro ⟨hs, hker⟩
    refine ⟨hs, fun w hw => ?_⟩
    rw [Hess4R32_eq] at hw
    have hinv : PhiMatInvᵀ * PhiMatᵀ = 1 := by
      rw [← Matrix.transpose_mul, PhiMat_mul_inv, Matrix.transpose_one]
    have h0 := congrArg PhiMatInvᵀ.mulVec hw
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv, Matrix.one_mul,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_zero, ← PhiC_eq_mulVec] at h0
    obtain ⟨c, hc⟩ := hker (PhiC w) h0
    refine ⟨c, fun i => ?_⟩
    have hfn : PhiC w = fun k => c * PhiC y k := funext hc
    have := congrFun (congrArg PhiInvC hfn) i
    rwa [PhiInvC_PhiC, PhiInvC_smul, PhiInvC_PhiC] at this

lemma hessBilinR_R32_eq (pR v1 v2 : R4) :
    hessBilinR_R32 pR v1 v2 = hessBilinR (PhiR pR) (PhiR v1) (PhiR v2) := by
  unfold hessBilinR_R32 hessBilinR
  apply congrArg Complex.re
  rw [← PhiC_toC4 pR]
  simp [R32_dd, PhiR, PhiMat, Fin.sum_univ_four]
  ring

lemma IsRealConicalA1NodeR32_iff (y : C4) :
    IsRealConicalA1NodeR32 y ↔ IsRealConicalA1Node (PhiC y) := by
  unfold IsRealConicalA1NodeR32 IsRealConicalA1Node
  rw [IsA1NodeR32_iff]
  constructor
  · rintro ⟨ha1, pR, hpR, v1, v2, v3, hv⟩
    refine ⟨ha1, PhiR pR, ?_, PhiR v1, PhiR v2, PhiR v3, ?_⟩
    · rw [← PhiC_toC4]; exact ProjEq_PhiC_iff.mpr hpR
    · simpa only [hessBilinR_R32_eq] using hv
  · rintro ⟨ha1, qR, hqR, u1, u2, u3, hu⟩
    refine ⟨ha1, PhiInvR qR, ?_, PhiInvR u1, PhiInvR u2, PhiInvR u3, ?_⟩
    · apply ProjEq_PhiC_iff.mp
      rw [PhiC_toC4, PhiR_PhiInvR]; exact hqR
    · simp only [hessBilinR_R32_eq, PhiR_PhiInvR]; exact hu

lemma IsProjSingularR32_of_ProjEq {y₁ y₂ : C4} (h : ProjEq y₁ y₂) (hy : IsProjSingularR32 y₁) :
    IsProjSingularR32 y₂ :=
  (IsProjSingularR32_iff y₂).mpr
    (IsProjSingular_of_ProjEq (ProjEq_PhiC_iff.mpr h) ((IsProjSingularR32_iff y₁).mp hy))

lemma IsA1NodeR32_of_ProjEq {y₁ y₂ : C4} (h : ProjEq y₁ y₂) (hy : IsA1NodeR32 y₁) :
    IsA1NodeR32 y₂ :=
  (IsA1NodeR32_iff y₂).mpr
    (IsA1Node_of_ProjEq (ProjEq_PhiC_iff.mpr h) ((IsA1NodeR32_iff y₁).mp hy))

lemma IsRealConicalA1NodeR32_of_ProjEq {y₁ y₂ : C4} (h : ProjEq y₁ y₂) (hy : IsRealConicalA1NodeR32 y₁) :
    IsRealConicalA1NodeR32 y₂ :=
  (IsRealConicalA1NodeR32_iff y₂).mpr
    (IsRealConicalA1Node_of_ProjEq (ProjEq_PhiC_iff.mpr h) ((IsRealConicalA1NodeR32_iff y₁).mp hy))

/-! ### 5. True Projective Space `P3C := Projectivization ℂ C4` (Explicitly Excluding `0`) -/

/-- True complex projective 3-space `ℙ³(ℂ) = (ℂ⁴ \ {0}) / ℂˣ`. -/
abbrev P3C := Projectivization ℂ C4

/-- Construct a projective point in `ℙ³(ℂ)` from a nonzero vector in `ℂ⁴`. -/
noncomputable def mkP3C (x : C4) (hx : x ≠ 0) : P3C := Projectivization.mk ℂ x hx

lemma projEq_of_smul {a b : C4} (ha : a ≠ 0) {t : ℂ} (h : a = t • b) : ProjEq a b := by
  have ht : t ≠ 0 := by
    intro h0; apply ha; rw [h, h0, zero_smul]
  exact ⟨t, ht, fun i => congrFun h i⟩

/-- Canonical injection `ℙ³(ℂ) ↪ Proj3`. -/
noncomputable def P3C.toProj3 : P3C → Proj3 :=
  Projectivization.lift (fun v => mkProj v.1) fun a _ _ h =>
    mkProj_eq_iff.mpr (projEq_of_smul a.2 h)

@[simp] lemma P3C.toProj3_mk (x : C4) (hx : x ≠ 0) :
    P3C.toProj3 (mkP3C x hx) = mkProj x := rfl

lemma P3C.toProj3_injective : Function.Injective P3C.toProj3 := by
  intro p q hpq
  rw [← Projectivization.mk_rep p, ← Projectivization.mk_rep q] at hpq ⊢
  change mkProj p.rep = mkProj q.rep at hpq
  rcases mkProj_eq_iff.mp hpq with ⟨c, _, h⟩
  exact (Projectivization.mk_eq_mk_iff' ℂ p.rep q.rep p.rep_ne_zero q.rep_ne_zero).mpr
    ⟨c, funext fun i => (h i).symm⟩

/-- Well-defined predicates on true projective space `ℙ³(ℂ)` for `S₃₂` and `R₃₂`. -/
def P3C.IsProjSingular : P3C → Prop :=
  Projectivization.lift (fun v => Dotriacontic12600.IsProjSingular v.1) fun a _ _ h =>
    propext ⟨IsProjSingular_of_ProjEq (projEq_of_smul a.2 h),
             IsProjSingular_of_ProjEq (projEq_of_smul a.2 h).symm⟩

def P3C.IsA1Node : P3C → Prop :=
  Projectivization.lift (fun v => Dotriacontic12600.IsA1Node v.1) fun a _ _ h =>
    propext ⟨IsA1Node_of_ProjEq (projEq_of_smul a.2 h),
             IsA1Node_of_ProjEq (projEq_of_smul a.2 h).symm⟩

def P3C.IsRealConicalA1Node : P3C → Prop :=
  Projectivization.lift (fun v => Dotriacontic12600.IsRealConicalA1Node v.1) fun a _ _ h =>
    propext ⟨IsRealConicalA1Node_of_ProjEq (projEq_of_smul a.2 h),
             IsRealConicalA1Node_of_ProjEq (projEq_of_smul a.2 h).symm⟩

def P3C.IsProjSingularR32 : P3C → Prop :=
  Projectivization.lift (fun v => Dotriacontic12600.IsProjSingularR32 v.1) fun a _ _ h =>
    propext ⟨IsProjSingularR32_of_ProjEq (projEq_of_smul a.2 h),
             IsProjSingularR32_of_ProjEq (projEq_of_smul a.2 h).symm⟩

def P3C.IsA1NodeR32 : P3C → Prop :=
  Projectivization.lift (fun v => Dotriacontic12600.IsA1NodeR32 v.1) fun a _ _ h =>
    propext ⟨IsA1NodeR32_of_ProjEq (projEq_of_smul a.2 h),
             IsA1NodeR32_of_ProjEq (projEq_of_smul a.2 h).symm⟩

def P3C.IsRealConicalA1NodeR32 : P3C → Prop :=
  Projectivization.lift (fun v => Dotriacontic12600.IsRealConicalA1NodeR32 v.1) fun a _ _ h =>
    propext ⟨IsRealConicalA1NodeR32_of_ProjEq (projEq_of_smul a.2 h),
             IsRealConicalA1NodeR32_of_ProjEq (projEq_of_smul a.2 h).symm⟩

/-- Projective automorphism of `ℙ³(ℂ)` induced by `Φ`. -/
noncomputable def P3C.mapPhi : P3C → P3C :=
  Projectivization.lift (fun v => mkP3C (PhiC v.1) (mt (PhiC_eq_zero_iff v.1).mp v.2))
    fun a b t h => by
      exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨t, by
        have hfn : a.1 = fun i => t * b.1 i := h
        rw [hfn, PhiC_smul]; rfl⟩

/-- Inverse projective automorphism of `ℙ³(ℂ)` induced by `Φ⁻¹`. -/
noncomputable def P3C.mapPhiInv : P3C → P3C :=
  Projectivization.lift (fun v => mkP3C (PhiInvC v.1) (fun h0 => v.2 (by
      have := congrArg PhiC h0; rwa [PhiC_PhiInvC, PhiC_zero] at this)))
    fun a b t h => by
      exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨t, by
        have hfn : a.1 = fun i => t * b.1 i := h
        rw [hfn, PhiInvC_smul]; rfl⟩

lemma P3C.mapPhi_mapPhiInv (p : P3C) : P3C.mapPhi (P3C.mapPhiInv p) = p := by
  rw [← Projectivization.mk_rep p]
  change mkP3C (PhiC (PhiInvC p.rep)) _ = mkP3C p.rep p.rep_ne_zero
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, by simp [PhiC_PhiInvC]⟩

lemma P3C.mapPhiInv_mapPhi (p : P3C) : P3C.mapPhiInv (P3C.mapPhi p) = p := by
  rw [← Projectivization.mk_rep p]
  change mkP3C (PhiInvC (PhiC p.rep)) _ = mkP3C p.rep p.rep_ne_zero
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, by simp [PhiInvC_PhiC]⟩

/-- Projective automorphism equivalence `Φ : ℙ³(ℂ) ≃ ℙ³(ℂ)`. -/
noncomputable def P3C.PhiEquiv : P3C ≃ P3C where
  toFun := P3C.mapPhi
  invFun := P3C.mapPhiInv
  left_inv := P3C.mapPhiInv_mapPhi
  right_inv := P3C.mapPhi_mapPhiInv

lemma P3C.IsProjSingularR32_iff (p : P3C) :
    p.IsProjSingularR32 ↔ (P3C.PhiEquiv p).IsProjSingular := by
  rw [← Projectivization.mk_rep p]
  exact Dotriacontic12600.IsProjSingularR32_iff p.rep

lemma P3C.IsRealConicalA1NodeR32_iff (p : P3C) :
    p.IsRealConicalA1NodeR32 ↔ (P3C.PhiEquiv p).IsRealConicalA1Node := by
  rw [← Projectivization.mk_rep p]
  exact Dotriacontic12600.IsRealConicalA1NodeR32_iff p.rep

/-! ### 6. Reducedness and Absolute Irreducibility over `ℂ` via Resultant + FTA -/

/-- Any polynomial `f ∈ ℂ[x₀, x₁, x₂, x₃]` is differentiable along each coordinate. -/
private lemma hasDerivAt_mvPoly_upd (f : MvPolynomial (Fin 4) ℂ) (x : C4) (j : Fin 4) :
    ∃ f' : ℂ, HasDerivAt (fun t => MvPolynomial.eval (upd x j t) f) f' (x j) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    exact ⟨0, by simpa using hasDerivAt_const (x j) c⟩
  | add p q hp hq =>
    rcases hp with ⟨p', hp'⟩
    rcases hq with ⟨q', hq'⟩
    exact ⟨p' + q', by simpa only [map_add] using hasDerivAt_add' hp' hq'⟩
  | mul_X p k hp =>
    rcases hp with ⟨p', hp'⟩
    have hX : ∃ x', HasDerivAt (fun t => upd x j t k) x' (x j) := by
      by_cases h : k = j
      · subst h; exact ⟨1, by simpa [upd] using hasDerivAt_id' (x k)⟩
      · exact ⟨0, by simpa [upd, Function.update_of_ne h] using hasDerivAt_const (x j) (x k)⟩
    rcases hX with ⟨x', hx'⟩
    refine ⟨p' * upd x j (x j) k + MvPolynomial.eval (upd x j (x j)) p * x', ?_⟩
    simpa only [map_mul, MvPolynomial.eval_X] using hasDerivAt_mul' hp' hx'

/-- If `S₃₂ = A · B` on `ℂ⁴`, then every common nonzero zero of `A` and `B` is a singularity of `S₃₂`. -/
private lemma isProjSingular_of_common_zero
    {A B : MvPolynomial (Fin 4) ℂ}
    (hfac : ∀ x : C4, S32 x = MvPolynomial.eval x A * MvPolynomial.eval x B)
    {x : C4} (hx : x ≠ 0) (hA : MvPolynomial.eval x A = 0) (hB : MvPolynomial.eval x B = 0) :
    IsProjSingular x := by
  refine ⟨hx, by rw [hfac, hA, zero_mul], fun j => ?_⟩
  obtain ⟨a', ha'⟩ := hasDerivAt_mvPoly_upd A x j
  obtain ⟨b', hb'⟩ := hasDerivAt_mvPoly_upd B x j
  have hprod := hasDerivAt_mul' ha' hb'
  have hfun : (fun t => S32 (upd x j t)) =
      (fun t => MvPolynomial.eval (upd x j t) A * MvPolynomial.eval (upd x j t) B) :=
    funext fun t => hfac (upd x j t)
  have hS := hasDerivAt_S32 x j
  rw [hfun] at hS
  have heq := hS.unique hprod
  rw [upd_self, hA, hB] at heq
  simpa using heq

/-- For a homogeneous `f` of degree `d`, restrict `f` along `(T, v, u + v·α, u·λ)` as a polynomial in `T`. -/
private noncomputable def linePolyT (f : MvPolynomial (Fin 4) ℂ) (α lam u v : ℂ) : Polynomial ℂ :=
  MvPolynomial.eval₂Hom Polynomial.C
    (![Polynomial.X, Polynomial.C v, Polynomial.C (u + v * α), Polynomial.C (u * lam)]) f

private lemma eval_linePolyT (f : MvPolynomial (Fin 4) ℂ) (α lam u v t : ℂ) :
    (linePolyT f α lam u v).eval t = MvPolynomial.eval ![t, v, u + v * α, u * lam] f := by
  unfold linePolyT
  change (Polynomial.evalRingHom t)
    (MvPolynomial.eval₂ Polynomial.C
      ![Polynomial.X, Polynomial.C v, Polynomial.C (u + v * α), Polynomial.C (u * lam)] f) = _
  rw [MvPolynomial.hom_eval₂]
  have hcomp : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ := by ext; simp
  rw [hcomp]
  unfold MvPolynomial.eval
  congr 1
  ext i; fin_cases i <;> simp

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  exact map_sum (Polynomial.lcoeff ℂ k) f s

/-- Homogeneity of `linePolyT` under scaling `(u, v) ↦ (c·u, c·v)`:
    its `k`-th coefficient scales by `c^(d - k)`. -/
private lemma coeff_linePolyT_scale {f : MvPolynomial (Fin 4) ℂ} {d : ℕ}
    (hf : f.IsHomogeneous d) (α lam u v c : ℂ) (k : ℕ) :
    (linePolyT f α lam (c * u) (c * v)).coeff k =
      c ^ (d - k) * (linePolyT f α lam u v).coeff k := by
  have hmon : ∀ m ∈ f.support,
      (MvPolynomial.eval₂Hom Polynomial.C
        ![Polynomial.X, Polynomial.C (c * v), Polynomial.C (c * u + c * v * α), Polynomial.C (c * u * lam)]
        (MvPolynomial.monomial m (f.coeff m))).coeff k =
      c ^ (d - k) *
      (MvPolynomial.eval₂Hom Polynomial.C
        ![Polynomial.X, Polynomial.C v, Polynomial.C (u + v * α), Polynomial.C (u * lam)]
        (MvPolynomial.monomial m (f.coeff m))).coeff k := by
    intro m hm
    have hdeg : m 0 + m 1 + m 2 + m 3 = d := by
      have := hf (MvPolynomial.mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_four] using this
    simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hL : Polynomial.C (f.coeff m) *
        (Polynomial.X ^ m 0 * Polynomial.C (c * v) ^ m 1 *
          Polynomial.C (c * u + c * v * α) ^ m 2 * Polynomial.C (c * u * lam) ^ m 3) =
        Polynomial.C (f.coeff m * (c * v) ^ m 1 * (c * u + c * v * α) ^ m 2 * (c * u * lam) ^ m 3) *
          Polynomial.X ^ m 0 := by
      simp only [map_mul, map_pow]; ring
    have hR : Polynomial.C (f.coeff m) *
        (Polynomial.X ^ m 0 * Polynomial.C v ^ m 1 *
          Polynomial.C (u + v * α) ^ m 2 * Polynomial.C (u * lam) ^ m 3) =
        Polynomial.C (f.coeff m * v ^ m 1 * (u + v * α) ^ m 2 * (u * lam) ^ m 3) *
          Polynomial.X ^ m 0 := by
      simp only [map_mul, map_pow]; ring
    rw [hL, hR, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k = m 0
    · subst hk
      simp only [↓reduceIte]
      have hexp : m 1 + m 2 + m 3 = d - m 0 := by omega
      have hfac1 : c * u + c * v * α = c * (u + v * α) := by ring
      have hfac2 : c * u * lam = c * (u * lam) := by ring
      rw [hfac1, hfac2, mul_pow, mul_pow, mul_pow, ← hexp]
      ring
    · simp [hk]
  unfold linePolyT
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  rw [map_sum, map_sum, coeff_finset_sum, coeff_finset_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl hmon

/-- For homogeneous `f` of degree `d`, `linePolyT` has degree `≤ d` and `d`-th coefficient `f(e₀)`. -/
private lemma linePolyT_coeff_top {f : MvPolynomial (Fin 4) ℂ} {d : ℕ}
    (hf : f.IsHomogeneous d) (α lam u v : ℂ) :
    (linePolyT f α lam u v).coeff d = MvPolynomial.eval ![1, 0, 0, 0] f ∧
    ∀ k > d, (linePolyT f α lam u v).coeff k = 0 := by
  have hterm : ∀ m ∈ f.support,
      (MvPolynomial.eval₂Hom Polynomial.C
        ![Polynomial.X, Polynomial.C v, Polynomial.C (u + v * α), Polynomial.C (u * lam)]
        (MvPolynomial.monomial m (f.coeff m))).coeff d =
      MvPolynomial.eval ![1, 0, 0, 0] (MvPolynomial.monomial m (f.coeff m)) ∧
      ∀ k > d, (MvPolynomial.eval₂Hom Polynomial.C
        ![Polynomial.X, Polynomial.C v, Polynomial.C (u + v * α), Polynomial.C (u * lam)]
        (MvPolynomial.monomial m (f.coeff m))).coeff k = 0 := by
    intro m hm
    have hdeg : m 0 + m 1 + m 2 + m 3 = d := by
      have := hf (MvPolynomial.mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_four] using this
    simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hR : Polynomial.C (f.coeff m) *
        (Polynomial.X ^ m 0 * Polynomial.C v ^ m 1 *
          Polynomial.C (u + v * α) ^ m 2 * Polynomial.C (u * lam) ^ m 3) =
        Polynomial.C (f.coeff m * v ^ m 1 * (u + v * α) ^ m 2 * (u * lam) ^ m 3) *
          Polynomial.X ^ m 0 := by
      simp only [map_mul, map_pow]; ring
    rw [hR]
    constructor
    · rw [Polynomial.coeff_C_mul_X_pow]
      by_cases h0 : d = m 0
      · have h1 : m 1 = 0 := by omega
        have h2 : m 2 = 0 := by omega
        have h3 : m 3 = 0 := by omega
        simp [h0, h1, h2, h3]
      · simp only [h0, ↓reduceIte]
        have hpos : m 1 ≠ 0 ∨ m 2 ≠ 0 ∨ m 3 ≠ 0 := by omega
        rcases hpos with h1 | h2 | h3
        · simp [zero_pow h1]
        · simp [zero_pow h2]
        · simp [zero_pow h3]
    · intro k hk
      rw [Polynomial.coeff_C_mul_X_pow]
      have hne : k ≠ m 0 := by omega
      simp [hne]
  constructor
  · unfold linePolyT
    conv_lhs => rw [f.as_sum]
    conv_rhs => rw [f.as_sum]
    rw [map_sum, map_sum, coeff_finset_sum]
    exact Finset.sum_congr rfl fun m hm => (hterm m hm).1
  · intro k hk
    unfold linePolyT
    rw [f.as_sum, map_sum, coeff_finset_sum]
    exact Finset.sum_eq_zero fun m hm => (hterm m hm).2 k hk

private lemma linePolyT_natDegree {f : MvPolynomial (Fin 4) ℂ} {d : ℕ}
    (hf : f.IsHomogeneous d) (he0 : MvPolynomial.eval ![1, 0, 0, 0] f ≠ 0) (α lam u v : ℂ) :
    (linePolyT f α lam u v).natDegree = d := by
  have ⟨htop, hgt⟩ := linePolyT_coeff_top hf α lam u v
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    exact hgt
  · rwa [htop]

/-- Scaling homogeneity of the Sylvester resultant `Res_T(A_{cu,cv}, B_{cu,cv}) = c^(dA·dB) Res_T(A_{u,v}, B_{u,v})`. -/
private lemma resultant_linePolyT_scale
    {A B : MvPolynomial (Fin 4) ℂ} {dA dB : ℕ}
    (hA : A.IsHomogeneous dA) (hB : B.IsHomogeneous dB) (α lam u v c : ℂ) :
    Polynomial.resultant (linePolyT A α lam (c * u) (c * v))
      (linePolyT B α lam (c * u) (c * v)) dA dB =
    c ^ (dA * dB) *
      Polynomial.resultant (linePolyT A α lam u v) (linePolyT B α lam u v) dA dB := by
  unfold Polynomial.resultant
  rw [Matrix.det_apply, Matrix.det_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
  let M1 := (linePolyT A α lam (c * u) (c * v)).sylvester (linePolyT B α lam (c * u) (c * v)) dA dB
  let M0 := (linePolyT A α lam u v).sylvester (linePolyT B α lam u v) dA dB
  suffices hprod : (∏ i : Fin (dA + dB), M1 (σ i) i) = c ^ (dA * dB) * (∏ i : Fin (dA + dB), M0 (σ i) i) by
    rw [hprod]; ring
  by_cases hzero : ∃ i : Fin (dA + dB), M0 (σ i) i = 0
  · rcases hzero with ⟨i0, hi0⟩
    have hR0 : (∏ i : Fin (dA + dB), M0 (σ i) i) = 0 :=
      Finset.prod_eq_zero (f := fun i => M0 (σ i) i) (Finset.mem_univ i0) hi0
    have hL0 : M1 (σ i0) i0 = 0 := by
      dsimp only [M1, M0] at hi0 ⊢
      unfold Polynomial.sylvester at hi0 ⊢
      simp only [Matrix.of_apply] at hi0 ⊢
      induction i0 using Fin.addCases with
      | left j1 =>
        simp only [Fin.addCases_left] at hi0 ⊢
        split_ifs at hi0 ⊢
        · rw [coeff_linePolyT_scale hB, hi0, mul_zero]
        · rfl
      | right j2 =>
        simp only [Fin.addCases_right] at hi0 ⊢
        split_ifs at hi0 ⊢
        · rw [coeff_linePolyT_scale hA, hi0, mul_zero]
        · rfl
    have hLprod : (∏ i : Fin (dA + dB), M1 (σ i) i) = 0 :=
      Finset.prod_eq_zero (f := fun i => M1 (σ i) i) (Finset.mem_univ i0) hL0
    rw [hLprod, hR0, mul_zero]
  · push Not at hzero
    let expOf (i : Fin (dA + dB)) : ℕ :=
      i.addCases (fun j1 => dB + j1.val - (σ i).val) (fun j2 => dA + j2.val - (σ i).val)
    have hfactor : ∀ i : Fin (dA + dB), M1 (σ i) i = c ^ expOf i * M0 (σ i) i := by
      intro i
      have hi := hzero i
      dsimp only [M1, M0] at hi ⊢
      unfold Polynomial.sylvester at hi ⊢
      simp only [Matrix.of_apply] at hi ⊢
      induction i using Fin.addCases with
      | left j1 =>
        simp only [Fin.addCases_left, expOf] at hi ⊢
        split_ifs at hi ⊢ with hmem
        · rw [coeff_linePolyT_scale hB]
          have hle1 : j1.val ≤ (σ (Fin.castAdd dB j1)).val := hmem.1
          have hle2 : (σ (Fin.castAdd dB j1)).val ≤ j1.val + dB := hmem.2
          have hexp : dB - ((σ (Fin.castAdd dB j1)).val - j1.val) =
              dB + j1.val - (σ (Fin.castAdd dB j1)).val := by omega
          rw [hexp]
        · exact absurd rfl hi
      | right j2 =>
        simp only [Fin.addCases_right, expOf] at hi ⊢
        split_ifs at hi ⊢ with hmem
        · rw [coeff_linePolyT_scale hA]
          have hle1 : j2.val ≤ (σ (Fin.natAdd dA j2)).val := hmem.1
          have hle2 : (σ (Fin.natAdd dA j2)).val ≤ j2.val + dA := hmem.2
          have hexp : dA - ((σ (Fin.natAdd dA j2)).val - j2.val) =
              dA + j2.val - (σ (Fin.natAdd dA j2)).val := by omega
          rw [hexp]
        · exact absurd rfl hi
    simp_rw [hfactor]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    have hinband : ∀ i : Fin (dA + dB),
        expOf i + (σ i).val = i.addCases (fun j1 => dB + j1.val) (fun j2 => dA + j2.val) := by
      intro i
      have hi := hzero i
      dsimp only [M0] at hi
      unfold Polynomial.sylvester at hi
      simp only [Matrix.of_apply] at hi
      induction i using Fin.addCases with
      | left j1 =>
        simp only [Fin.addCases_left, expOf] at hi ⊢
        split_ifs at hi with hmem
        · have hle2 : (σ (Fin.castAdd dB j1)).val ≤ j1.val + dB := hmem.2; omega
        · exact absurd rfl hi
      | right j2 =>
        simp only [Fin.addCases_right, expOf] at hi ⊢
        split_ifs at hi with hmem
        · have hle2 : (σ (Fin.natAdd dA j2)).val ≤ j2.val + dA := hmem.2; omega
        · exact absurd rfl hi
    have hsum_add : (∑ i : Fin (dA + dB), expOf i) + (∑ i : Fin (dA + dB), (σ i).val) =
        ∑ i : Fin (dA + dB), i.addCases (fun j1 => dB + j1.val) (fun j2 => dA + j2.val) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => hinband i
    have hsum_σ : (∑ i : Fin (dA + dB), (σ i).val) = ∑ i : Fin (dA + dB), i.val :=
      Equiv.sum_comp σ (fun i : Fin (dA + dB) => i.val)
    have hsum_L : (∑ i : Fin (dA + dB), i.addCases (fun j1 => dB + j1.val) (fun j2 => dA + j2.val)) =
        (∑ j1 : Fin dA, (dB + j1.val)) + (∑ j2 : Fin dB, (dA + j2.val)) := by
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun j1 _ => by simp
      · refine Finset.sum_congr rfl fun j2 _ => by simp
    have hsum_R : (∑ i : Fin (dA + dB), i.val) =
        (∑ j1 : Fin dA, j1.val) + (∑ j2 : Fin dB, (dA + j2.val)) := by
      rw [Fin.sum_univ_add]
      congr 1
    have hsum_dB : (∑ j1 : Fin dA, (dB + j1.val)) = dA * dB + ∑ j1 : Fin dA, j1.val := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hsum_σ, hsum_L, hsum_R, hsum_dB] at hsum_add
    have hexp_eq : ∑ i : Fin (dA + dB), expOf i = dA * dB := by omega
    rw [hexp_eq]

/-- Bivariate `T`-polynomial over `ℂ[s]` evaluating at `s = v` to `linePolyT f α lam 1 v`. -/
private noncomputable def linePolyT_overV (f : MvPolynomial (Fin 4) ℂ) (α lam : ℂ) :
    Polynomial (Polynomial ℂ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    ![Polynomial.X,
      Polynomial.C Polynomial.X,
      Polynomial.C (Polynomial.C 1 + Polynomial.C α * Polynomial.X),
      Polynomial.C (Polynomial.C lam)] f

/-- Bivariate `T`-polynomial over `ℂ[s]` evaluating at `s = u` to `linePolyT f α lam u 1`. -/
private noncomputable def linePolyT_overU (f : MvPolynomial (Fin 4) ℂ) (α lam : ℂ) :
    Polynomial (Polynomial ℂ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    ![Polynomial.X,
      Polynomial.C (Polynomial.C 1),
      Polynomial.C (Polynomial.X + Polynomial.C α),
      Polynomial.C (Polynomial.C lam * Polynomial.X)] f

private lemma map_eval_linePolyT_overV (f : MvPolynomial (Fin 4) ℂ) (α lam v : ℂ) :
    (linePolyT_overV f α lam).map (Polynomial.evalRingHom v) = linePolyT f α lam 1 v := by
  unfold linePolyT_overV linePolyT
  change (Polynomial.mapRingHom (Polynomial.evalRingHom v))
    (MvPolynomial.eval₂ (Polynomial.C.comp Polynomial.C) _ f) = _
  rw [MvPolynomial.hom_eval₂]
  have hcomp : (Polynomial.mapRingHom (Polynomial.evalRingHom v)).comp
      (Polynomial.C.comp Polynomial.C) = Polynomial.C := by ext c; simp
  rw [hcomp]
  change MvPolynomial.eval₂ Polynomial.C _ f = MvPolynomial.eval₂ Polynomial.C _ f
  congr 1
  funext i; fin_cases i
  · simp
  · simp
  · change Polynomial.map (Polynomial.evalRingHom v) (Polynomial.C (Polynomial.C 1 + Polynomial.C α * Polynomial.X)) =
      Polynomial.C (1 + v * α)
    rw [Polynomial.map_C]
    congr 1
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    ring
  · simp

private lemma map_eval_linePolyT_overU (f : MvPolynomial (Fin 4) ℂ) (α lam u : ℂ) :
    (linePolyT_overU f α lam).map (Polynomial.evalRingHom u) = linePolyT f α lam u 1 := by
  unfold linePolyT_overU linePolyT
  change (Polynomial.mapRingHom (Polynomial.evalRingHom u))
    (MvPolynomial.eval₂ (Polynomial.C.comp Polynomial.C) _ f) = _
  rw [MvPolynomial.hom_eval₂]
  have hcomp : (Polynomial.mapRingHom (Polynomial.evalRingHom u)).comp
      (Polynomial.C.comp Polynomial.C) = Polynomial.C := by ext c; simp
  rw [hcomp]
  change MvPolynomial.eval₂ Polynomial.C _ f = MvPolynomial.eval₂ Polynomial.C _ f
  congr 1
  funext i; fin_cases i
  · simp
  · simp
  · simp
  · change Polynomial.map (Polynomial.evalRingHom u) (Polynomial.C (Polynomial.C lam * Polynomial.X)) =
      Polynomial.C (u * lam)
    rw [Polynomial.map_C]
    congr 1
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring

/-- Common root over `ℂ` of two polynomials whose resultant vanishes. -/
private lemma exists_common_root_of_resultant_eq_zero {p q : Polynomial ℂ}
    (hp : 0 < p.natDegree) (_hq : 0 < q.natDegree)
    (hres : Polynomial.resultant p q p.natDegree q.natDegree = 0) :
    ∃ t : ℂ, p.eval t = 0 ∧ q.eval t = 0 := by
  have hnotcop : ¬ IsCoprime p q := (Polynomial.resultant_eq_zero_iff.mp hres).2
  let g := EuclideanDomain.gcd p q
  have hg_dvd_p : g ∣ p := EuclideanDomain.gcd_dvd_left p q
  have hg_dvd_q : g ∣ q := EuclideanDomain.gcd_dvd_right p q
  have hg_not_unit : ¬ IsUnit g := by
    intro hu
    apply hnotcop
    obtain ⟨u, hu_eq⟩ := hu
    refine ⟨EuclideanDomain.gcdA p q * (u⁻¹ : (Polynomial ℂ)ˣ).1,
            EuclideanDomain.gcdB p q * (u⁻¹ : (Polynomial ℂ)ˣ).1, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab p q
    calc EuclideanDomain.gcdA p q * (u⁻¹ : (Polynomial ℂ)ˣ).1 * p +
          EuclideanDomain.gcdB p q * (u⁻¹ : (Polynomial ℂ)ˣ).1 * q
        = (p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q) * (u⁻¹ : (Polynomial ℂ)ˣ).1 := by ring
      _ = g * (u⁻¹ : (Polynomial ℂ)ˣ).1 := by rw [← hbez]
      _ = (u : Polynomial ℂ) * (u⁻¹ : (Polynomial ℂ)ˣ).1 := by rw [hu_eq]
      _ = 1 := Units.mul_inv u
  have hg_ne_zero : g ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hg_dvd_p
    rw [hg_dvd_p, Polynomial.natDegree_zero] at hp
    omega
  have hg_deg : 0 < g.degree := by
    by_contra hle
    push Not at hle
    have hnd : g.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hle
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hnd
    have hc0 : g.coeff 0 ≠ 0 := by
      intro hc; apply hg_ne_zero; rw [hC, hc, map_zero]
    apply hg_not_unit
    rw [hC]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
  obtain ⟨t, ht⟩ := Complex.exists_root hg_deg
  have ht_eval : g.eval t = 0 := ht
  rcases hg_dvd_p with ⟨rp, hrp⟩
  rcases hg_dvd_q with ⟨rq, hrq⟩
  exact ⟨t, by rw [hrp, Polynomial.eval_mul, ht_eval, zero_mul],
            by rw [hrq, Polynomial.eval_mul, ht_eval, zero_mul]⟩

/-- **Absolute Irreducibility Theorem (parameterized by finite singular locus)**:
    `S₃₂` cannot be factored as `A · B` for non-constant homogeneous complex polynomials `A, B`. -/
theorem S32_irreducible_over_C_of_finite_sing
    (hfin : ∀ x : C4, IsProjSingular x → mkProj x ∈ all12600Nodes)
    (A B : MvPolynomial (Fin 4) ℂ) (dA dB : ℕ)
    (hA : A.IsHomogeneous dA) (hB : B.IsHomogeneous dB)
    (hdA : 1 ≤ dA) (hdB : 1 ≤ dB)
    (hfac : ∀ x : C4, S32 x = MvPolynomial.eval x A * MvPolynomial.eval x B) : False := by
  classical
  -- Step 1: `A(e₀) ≠ 0` and `B(e₀) ≠ 0` since `S₃₂(e₀) ≠ 0`.
  have hS0 : S32 ![1, 0, 0, 0] ≠ 0 := S32_e0_ne_zero
  rw [hfac] at hS0
  have hAe0 : MvPolynomial.eval ![1, 0, 0, 0] A ≠ 0 := left_ne_zero_of_mul hS0
  have hBe0 : MvPolynomial.eval ![1, 0, 0, 0] B ≠ 0 := right_ne_zero_of_mul hS0
  -- Step 2: Choose `α₀ ∈ ℂ` avoiding `{p 2 / p 1 | [p] ∈ all12600Nodes, p 1 ≠ 0}`.
  let badAlphas : Finset ℂ :=
    all12600Nodes.image fun q => ((Quotient.out q : C4) 2) / ((Quotient.out q : C4) 1)
  obtain ⟨α₀, hα₀⟩ := Infinite.exists_notMem_finset badAlphas
  -- Verify no point `(t, 1, α₀, 0)` is singular on `S₃₂`.
  have hline_nonsing : ∀ t : ℂ, ¬ IsProjSingular ![t, 1, α₀, 0] := by
    intro t hsing
    have hmem := hfin ![t, 1, α₀, 0] hsing
    have hout : ProjEq (Quotient.out (mkProj ![t, 1, α₀, 0]) : C4) ![t, 1, α₀, 0] :=
      mkProj_eq_iff.mp (Quotient.out_eq _)
    rcases hout with ⟨c, hc, hcoord⟩
    have h1 : (Quotient.out (mkProj ![t, 1, α₀, 0]) : C4) 1 = c := by simpa using hcoord 1
    have h2 : (Quotient.out (mkProj ![t, 1, α₀, 0]) : C4) 2 = c * α₀ := by simpa using hcoord 2
    apply hα₀
    refine Finset.mem_image.mpr ⟨mkProj ![t, 1, α₀, 0], hmem, ?_⟩
    rw [h1, h2, mul_div_cancel_left₀ _ hc]
  -- Step 3: For every `λ ∈ ℂ`, construct a singular point `x_λ` with invariant ratio `λ`.
  have hexists : ∀ lam : ℂ, ∃ x : C4, IsProjSingular x ∧
      x 2 - α₀ * x 1 = 1 ∧ x 3 = lam := by
    intro lam
    let RV : Polynomial ℂ :=
      Polynomial.resultant (linePolyT_overV A α₀ lam) (linePolyT_overV B α₀ lam) dA dB
    let RU : Polynomial ℂ :=
      Polynomial.resultant (linePolyT_overU A α₀ lam) (linePolyT_overU B α₀ lam) dA dB
    have hRV_eval : ∀ v : ℂ, RV.eval v =
        Polynomial.resultant (linePolyT A α₀ lam 1 v) (linePolyT B α₀ lam 1 v) dA dB := fun v => by
      dsimp only [RV]
      rw [← Polynomial.coe_evalRingHom, ← Polynomial.resultant_map_map,
        map_eval_linePolyT_overV, map_eval_linePolyT_overV]
    have hRU_eval : ∀ u : ℂ, RU.eval u =
        Polynomial.resultant (linePolyT A α₀ lam u 1) (linePolyT B α₀ lam u 1) dA dB := fun u => by
      dsimp only [RU]
      rw [← Polynomial.coe_evalRingHom, ← Polynomial.resultant_map_map,
        map_eval_linePolyT_overU, map_eval_linePolyT_overU]
    have hRU0 : RU.eval 0 ≠ 0 := by
      rw [hRU_eval 0]
      intro hres0
      have hdA_eq := linePolyT_natDegree hA hAe0 α₀ lam 0 1
      have hdB_eq := linePolyT_natDegree hB hBe0 α₀ lam 0 1
      rw [← hdA_eq, ← hdB_eq] at hres0
      obtain ⟨t0, htA, htB⟩ := exists_common_root_of_resultant_eq_zero
        (by omega) (by omega) hres0
      rw [eval_linePolyT] at htA htB
      simp only [zero_add, one_mul, zero_mul] at htA htB
      have hne : (![t0, 1, α₀, 0] : C4) ≠ 0 := fun h0 => by
        have := congrFun h0 1; norm_num at this
      exact hline_nonsing t0 (isProjSingular_of_common_zero hfac hne htA htB)
    have hRV_deg : 0 < RV.degree := by
      by_contra hle
      push Not at hle
      have hC := Polynomial.eq_C_of_natDegree_eq_zero
        (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hle)
      set r := RV.coeff 0
      have hagree : ∀ u : ℂ, u ≠ 0 → RU.eval u = (Polynomial.C r * Polynomial.X ^ (dA * dB)).eval u := by
        intro u hu
        rw [hRU_eval u, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        have hsc := resultant_linePolyT_scale hA hB α₀ lam 1 u⁻¹ u
        rw [mul_one, mul_inv_cancel₀ hu] at hsc
        rw [hsc, ← hRV_eval u⁻¹, hC, Polynomial.eval_C]
        ring
      have hpoly_eq : RU = Polynomial.C r * Polynomial.X ^ (dA * dB) := by
        by_contra hne
        have hsub_ne : RU - Polynomial.C r * Polynomial.X ^ (dA * dB) ≠ 0 := sub_ne_zero.mpr hne
        have hfin_roots : ({u : ℂ | u ≠ 0} : Set ℂ).Finite := by
          refine Set.Finite.subset (RU - Polynomial.C r * Polynomial.X ^ (dA * dB)).roots.toFinset.finite_toSet ?_
          intro u hu
          simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne,
            Polynomial.IsRoot.def, Polynomial.eval_sub, hagree u hu, sub_self]
        have hseteq : ({u : ℂ | u ≠ 0} : Set ℂ) = Set.univ \ {0} := by ext u; simp
        have hinf : ({u : ℂ | u ≠ 0} : Set ℂ).Infinite := by
          rw [hseteq]
          exact Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))
        exact hinf hfin_roots
      apply hRU0
      rw [hpoly_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        zero_pow (Nat.mul_ne_zero (by omega) (by omega)), mul_zero]
    obtain ⟨v0, hv0⟩ := Complex.exists_root hRV_deg
    have hres0 : Polynomial.resultant (linePolyT A α₀ lam 1 v0) (linePolyT B α₀ lam 1 v0) dA dB = 0 := by
      rw [← hRV_eval v0]; exact hv0
    have hdA_eq := linePolyT_natDegree hA hAe0 α₀ lam 1 v0
    have hdB_eq := linePolyT_natDegree hB hBe0 α₀ lam 1 v0
    rw [← hdA_eq, ← hdB_eq] at hres0
    obtain ⟨t0, htA, htB⟩ := exists_common_root_of_resultant_eq_zero
      (by omega) (by omega) hres0
    rw [eval_linePolyT] at htA htB
    simp only [one_mul] at htA htB
    refine ⟨![t0, v0, 1 + v0 * α₀, lam], ?_, by simp; ring, by simp⟩
    have hne : (![t0, v0, 1 + v0 * α₀, lam] : C4) ≠ 0 := by
      intro h0
      have h1 := congrFun h0 1
      have h2 := congrFun h0 2
      simp only [Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] at h1 h2
      rw [h1, zero_mul, add_zero] at h2
      exact one_ne_zero h2
    exact isProjSingular_of_common_zero hfac hne htA htB
  -- Step 4: Obtain an injection `ℂ ↪ all12600Nodes`, contradicting finiteness.
  choose xOf hxSing hx2 hx3 using hexists
  have hinj : Function.Injective (fun lam : ℂ => mkProj (xOf lam)) := by
    intro l1 l2 heq
    rcases mkProj_eq_iff.mp heq with ⟨c, _, hcoord⟩
    have hc1 : c = 1 := by
      have h1 := hx2 l1
      have h2 := hx2 l2
      rw [hcoord 2, hcoord 1] at h1
      have hfact : c * (xOf l2 2 - α₀ * xOf l2 1) = 1 := by linear_combination h1
      rw [h2, mul_one] at hfact
      exact hfact
    have h3 := hcoord 3
    rw [hc1, one_mul, hx3 l1, hx3 l2] at h3
    exact h3
  have hinf : (Set.range fun lam : ℂ => mkProj (xOf lam)).Infinite :=
    Set.infinite_range_of_injective hinj
  have hsub : Set.range (fun lam : ℂ => mkProj (xOf lam)) ⊆ (all12600Nodes : Set Proj3) := by
    rintro _ ⟨lam, rfl⟩
    exact hfin (xOf lam) (hxSing lam)
  exact hinf (all12600Nodes.finite_toSet.subset hsub)

/-- **Reducedness (Squarefreeness) Theorem**:
    `S₃₂` has no repeated non-constant homogeneous factor `f² ∣ S₃₂` over `ℂ`. -/
theorem S32_squarefree_of_finite_sing
    (hfin : ∀ x : C4, IsProjSingular x → mkProj x ∈ all12600Nodes)
    (f g : MvPolynomial (Fin 4) ℂ) (df dg : ℕ)
    (hf : f.IsHomogeneous df) (hg : g.IsHomogeneous dg) (hdf : 1 ≤ df)
    (hfac : ∀ x : C4, S32 x = (MvPolynomial.eval x f) ^ 2 * MvPolynomial.eval x g) : False := by
  have hfg : (f * g).IsHomogeneous (df + dg) := hf.mul hg
  exact S32_irreducible_over_C_of_finite_sing hfin f (f * g) df (df + dg) hf hfg hdf (by omega)
    fun x => by rw [hfac x, map_mul]; ring

end Dotriacontic12600
