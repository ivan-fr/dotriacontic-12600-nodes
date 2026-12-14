import Dotriacontic12600.Surface
import Mathlib.Algebra.Polynomial.Roots

/-!
# Step 2 (Part A): Exact `H₃` Invariant Reduction on `{x₄ = 0}` and `H₃` Jacobian Mirror Theorem

This module proves:
1. Exact `H₃` polynomial identities on `embed3 x = (x₀, x₁, x₂, 0)`:
   - `J6_3 x = J6_uvw (x 0 ^ 2) (x 1 ^ 2) (x 2 ^ 2)`
   - `J10_3 x = J10_uvw (x 0 ^ 2) (x 1 ^ 2) (x 2 ^ 2)`
   - `P12 (embed3 x) = P12_H3 (J2_3 x) (J6_3 x) (J10_3 x)`
   - `P20 (embed3 x) = P20_H3 (J2_3 x) (J6_3 x) (J10_3 x)`
   - `S32 (embed3 x) = S32_H3 (J2_3 x) (J6_3 x) (J10_3 x)`
   using the exact sign-flip multinomial formula and pure-kernel `Z5` polynomial convolution (`decide`).
2. Analytic 3D gradient chain rule via `HasDerivAt.unique`:
   `S32_d j (embed3 x) = S32_H3_d2 * J2_3_d j x + S32_H3_d6 * J6_3_d j x + S32_H3_d10 * J10_3_d j x`.
3. `H₃` Chevalley–Shephard–Todd mirror theorem:
   `(J_H3_mat x).det = 0 → ∃ i : Fin 15, qdot3 (R15_C i) x = 0`.
-/

namespace Dotriacontic12600

set_option maxRecDepth 8192

open Complex Matrix Polynomial BigOperators

abbrev C3 := Fin 3 → ℂ

def embed3 (x : C3) : C4
  | 0 => x 0
  | 1 => x 1
  | 2 => x 2
  | 3 => 0

noncomputable def s5C : ℂ := (Real.sqrt 5 : ℂ)

lemma s5C_sq : s5C ^ 2 = 5 := Z5.sqrt5_sq_C

def qdot3 (r x : C3) : ℂ := r 0 * x 0 + r 1 * x 1 + r 2 * x 2

noncomputable def R15_C (i : Fin 15) : C3 := fun j => V60_C (R15_idx i) ⟨j.val, by omega⟩

lemma R15_qnorm2 (i : Fin 15) : qdot3 (R15_C i) (R15_C i) = 1 := by
  have h := V60_qnorm2C (R15_idx i)
  have h3 := R15_C_coord3_zero i
  unfold qnorm2C qdotC at h
  rw [h3] at h
  unfold qdot3 R15_C
  change V60_C (R15_idx i) 0 * V60_C (R15_idx i) 0 +
    V60_C (R15_idx i) 1 * V60_C (R15_idx i) 1 +
    V60_C (R15_idx i) 2 * V60_C (R15_idx i) 2 = 1
  linear_combination h

lemma qdotC_V60_embed3 (i : Fin 60) (x : C3) :
    qdotC (V60_C i) (embed3 x) = V60_C i 0 * x 0 + V60_C i 1 * x 1 + V60_C i 2 * x 2 := by
  simp [qdotC, embed3]

lemma qdot3_R15_eq_qdotC (i : Fin 15) (x : C3) :
    qdot3 (R15_C i) x = qdotC (V60_C (R15_idx i)) (embed3 x) := by
  simp [qdot3, R15_C, qdotC, embed3]

/-! ### 1. Basic `H₃` invariants `J₂, J₆, J₁₀` and explicit polynomial formulas -/

def J2_3 (x : C3) : ℂ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

noncomputable def J6_3 (x : C3) : ℂ := ∑ i : Fin 15, (qdot3 (R15_C i) x) ^ 6
noncomputable def J10_3 (x : C3) : ℂ := ∑ i : Fin 15, (qdot3 (R15_C i) x) ^ 10

lemma I2_embed3 (x : C3) : I2 (embed3 x) = J2_3 x := by
  unfold I2 qnorm2C qdotC J2_3 embed3; ring

noncomputable def J6_uvw (u v w : ℂ) : ℂ :=
  (35 / 16 : ℂ) * (u ^ 3 + v ^ 3 + w ^ 3)
  + ((195 + 15 * s5C) / 32) * (u ^ 2 * v + v ^ 2 * w + w ^ 2 * u)
  + ((195 - 15 * s5C) / 32) * (u * v ^ 2 + v * w ^ 2 + w * u ^ 2)
  + (135 / 8 : ℂ) * u * v * w

noncomputable def J10_uvw (u v w : ℂ) : ℂ :=
  (95 / 64 : ℂ) * (u ^ 5 + v ^ 5 + w ^ 5)
  + ((765 + 135 * s5C) / 128) * (u ^ 4 * v + v ^ 4 * w + w ^ 4 * u)
  + ((765 - 135 * s5C) / 128) * (u * v ^ 4 + v * w ^ 4 + w * u ^ 4)
  + ((735 + 105 * s5C) / 64) * (u ^ 3 * v ^ 2 + v ^ 3 * w ^ 2 + w ^ 3 * u ^ 2)
  + ((735 - 105 * s5C) / 64) * (u ^ 2 * v ^ 3 + v ^ 2 * w ^ 3 + w ^ 2 * u ^ 3)
  + (315 / 8 : ℂ) * (u ^ 3 * v * w + v ^ 3 * w * u + w ^ 3 * u * v)
  + (1575 / 32 : ℂ) * (u ^ 2 * v ^ 2 * w + v ^ 2 * w ^ 2 * u + w ^ 2 * u ^ 2 * v)

lemma J6_uvw_cyc (u v w : ℂ) : J6_uvw v w u = J6_uvw u v w := by unfold J6_uvw; ring
lemma J10_uvw_cyc (u v w : ℂ) : J10_uvw v w u = J10_uvw u v w := by unfold J10_uvw; ring

noncomputable def P12_H3 (j2 j6 j10 : ℂ) : ℂ :=
  (12551 / 1024 : ℂ) * j2 ^ 6 - (679 / 80 : ℂ) * j2 ^ 3 * j6
    + (7 / 5 : ℂ) * j6 ^ 2 + (21 / 20 : ℂ) * j2 * j10

noncomputable def P20_H3 (j2 j6 j10 : ℂ) : ℂ :=
  (900754129 / 5898240 : ℂ) * j2 ^ 10 - (4827881 / 38400 : ℂ) * j2 ^ 7 * j6
    + (166447 / 8000 : ℂ) * j2 ^ 4 * j6 ^ 2 + (187 / 900 : ℂ) * j2 * j6 ^ 3
    + (113781 / 6400 : ℂ) * j2 ^ 5 * j10 - (1683 / 1000 : ℂ) * j2 ^ 2 * j6 * j10
    + (187 / 500 : ℂ) * j10 ^ 2

noncomputable def P30_H3 (j2 j6 j10 : ℂ) : ℂ :=
  (4676713030621 / 4026531840 : ℂ) * j2 ^ 15
    - (1928334300893 / 1258291200 : ℂ) * j2 ^ 12 * j6
    + (256158816823 / 393216000 : ℂ) * j2 ^ 9 * j6 ^ 2
    - (13075859251 / 122880000 : ℂ) * j2 ^ 6 * j6 ^ 3
    + (15697409 / 1536000 : ℂ) * j2 ^ 3 * j6 ^ 4
    + (1001 / 30000 : ℂ) * j6 ^ 5
    + (22271165917 / 52428800 : ℂ) * j2 ^ 10 * j10
    - (2263625637 / 8192000 : ℂ) * j2 ^ 7 * j6 * j10
    + (86106657 / 5120000 : ℂ) * j2 ^ 4 * j6 ^ 2 * j10
    + (1001 / 16000 : ℂ) * j2 * j6 ^ 3 * j10
    + (11766573 / 256000 : ℂ) * j2 ^ 5 * j10 ^ 2
    - (81081 / 160000 : ℂ) * j2 ^ 2 * j6 * j10 ^ 2
    + (3003 / 40000 : ℂ) * j10 ^ 3

noncomputable def Q10_H3 (j2 j6 j10 : ℂ) : ℂ :=
  -(441 / 1024 : ℂ) * j2 ^ 5 + (63 / 160 : ℂ) * j2 ^ 2 * j6 - (7 / 40 : ℂ) * j10

noncomputable def Q18_H3 (j2 j6 j10 : ℂ) : ℂ :=
  (1917311 / 5898240 : ℂ) * j2 ^ 9 - (16711 / 19200 : ℂ) * j2 ^ 6 * j6
    + (2669 / 4800 : ℂ) * j2 ^ 3 * j6 ^ 2 - (187 / 9000 : ℂ) * j6 ^ 3
    - (7191 / 12800 : ℂ) * j2 ^ 4 * j10

noncomputable def Q28_H3 (j2 j6 j10 : ℂ) : ℂ :=
  (33408812873 / 4026531840 : ℂ) * j2 ^ 14
    - (1064156093 / 104857600 : ℂ) * j2 ^ 11 * j6
    + (529521811 / 131072000 : ℂ) * j2 ^ 8 * j6 ^ 2
    - (7127393 / 12288000 : ℂ) * j2 ^ 5 * j6 ^ 3
    + (158431 / 2560000 : ℂ) * j2 ^ 2 * j6 ^ 4
    - (2091089 / 4915200 : ℂ) * j2 ^ 9 * j10
    + (2129309 / 4096000 : ℂ) * j2 ^ 6 * j6 * j10
    - (5187 / 16000 : ℂ) * j2 ^ 3 * j6 ^ 2 * j10
    + (1001 / 240000 : ℂ) * j6 ^ 3 * j10
    + (190827 / 1024000 : ℂ) * j2 ^ 4 * j10 ^ 2

noncomputable def S32_H3 (j2 j6 j10 : ℂ) : ℂ :=
  P30_H3 j2 j6 j10 * j2
    + a0_val * P20_H3 j2 j6 j10 * P12_H3 j2 j6 j10
    + a1_val * P20_H3 j2 j6 j10 * j2 ^ 6
    + a2_val * (P12_H3 j2 j6 j10) ^ 2 * j2 ^ 4
    + a3_val * P12_H3 j2 j6 j10 * j2 ^ 10
    + a4_val * j2 ^ 16

/-- Exact transverse normal second derivative `∂²S₃₂/∂x₄²` on `{x₄ = 0}` as an `H₃`-invariant. -/
noncomputable def T30_H3 (j2 j6 j10 : ℂ) : ℂ :=
  let p12 := P12_H3 j2 j6 j10
  let p20 := P20_H3 j2 j6 j10
  let p30 := P30_H3 j2 j6 j10
  let dI2 := p30 + 6 * a1_val * p20 * j2 ^ 5 + 4 * a2_val * p12 ^ 2 * j2 ^ 3
    + 10 * a3_val * p12 * j2 ^ 9 + 16 * a4_val * j2 ^ 15
  let dP12 := a0_val * p20 + 2 * a2_val * p12 * j2 ^ 4 + a3_val * j2 ^ 10
  let dP20 := a0_val * p12 + a1_val * j2 ^ 6
  2 * dI2 + 132 * Q10_H3 j2 j6 j10 * dP12 + 380 * Q18_H3 j2 j6 j10 * dP20 + 870 * Q28_H3 j2 j6 j10 * j2

-- First partials of P12_H3, P20_H3, P30_H3, and S32_H3 wrt (j2, j6, j10)
noncomputable def P12_H3_d2 (j2 j6 j10 : ℂ) : ℂ :=
  6 * (12551 / 1024 : ℂ) * j2 ^ 5 - 3 * (679 / 80 : ℂ) * j2 ^ 2 * j6 + (21 / 20 : ℂ) * j10
noncomputable def P12_H3_d6 (j2 j6 _j10 : ℂ) : ℂ :=
  -(679 / 80 : ℂ) * j2 ^ 3 + 2 * (7 / 5 : ℂ) * j6
noncomputable def P12_H3_d10 (j2 _j6 _j10 : ℂ) : ℂ :=
  (21 / 20 : ℂ) * j2

noncomputable def P20_H3_d2 (j2 j6 j10 : ℂ) : ℂ :=
  10 * (900754129 / 5898240 : ℂ) * j2 ^ 9 - 7 * (4827881 / 38400 : ℂ) * j2 ^ 6 * j6
    + 4 * (166447 / 8000 : ℂ) * j2 ^ 3 * j6 ^ 2 + (187 / 900 : ℂ) * j6 ^ 3
    + 5 * (113781 / 6400 : ℂ) * j2 ^ 4 * j10 - 2 * (1683 / 1000 : ℂ) * j2 * j6 * j10
noncomputable def P20_H3_d6 (j2 j6 j10 : ℂ) : ℂ :=
  -(4827881 / 38400 : ℂ) * j2 ^ 7 + 2 * (166447 / 8000 : ℂ) * j2 ^ 4 * j6
    + 3 * (187 / 900 : ℂ) * j2 * j6 ^ 2 - (1683 / 1000 : ℂ) * j2 ^ 2 * j10
noncomputable def P20_H3_d10 (j2 j6 j10 : ℂ) : ℂ :=
  (113781 / 6400 : ℂ) * j2 ^ 5 - (1683 / 1000 : ℂ) * j2 ^ 2 * j6 + 2 * (187 / 500 : ℂ) * j10

noncomputable def P30_H3_d2 (j2 j6 j10 : ℂ) : ℂ :=
  15 * (4676713030621 / 4026531840 : ℂ) * j2 ^ 14
    - 12 * (1928334300893 / 1258291200 : ℂ) * j2 ^ 11 * j6
    + 9 * (256158816823 / 393216000 : ℂ) * j2 ^ 8 * j6 ^ 2
    - 6 * (13075859251 / 122880000 : ℂ) * j2 ^ 5 * j6 ^ 3
    + 3 * (15697409 / 1536000 : ℂ) * j2 ^ 2 * j6 ^ 4
    + 10 * (22271165917 / 52428800 : ℂ) * j2 ^ 9 * j10
    - 7 * (2263625637 / 8192000 : ℂ) * j2 ^ 6 * j6 * j10
    + 4 * (86106657 / 5120000 : ℂ) * j2 ^ 3 * j6 ^ 2 * j10
    + (1001 / 16000 : ℂ) * j6 ^ 3 * j10
    + 5 * (11766573 / 256000 : ℂ) * j2 ^ 4 * j10 ^ 2
    - 2 * (81081 / 160000 : ℂ) * j2 * j6 * j10 ^ 2
noncomputable def P30_H3_d6 (j2 j6 j10 : ℂ) : ℂ :=
  -(1928334300893 / 1258291200 : ℂ) * j2 ^ 12
    + 2 * (256158816823 / 393216000 : ℂ) * j2 ^ 9 * j6
    - 3 * (13075859251 / 122880000 : ℂ) * j2 ^ 6 * j6 ^ 2
    + 4 * (15697409 / 1536000 : ℂ) * j2 ^ 3 * j6 ^ 3
    + 5 * (1001 / 30000 : ℂ) * j6 ^ 4
    - (2263625637 / 8192000 : ℂ) * j2 ^ 7 * j10
    + 2 * (86106657 / 5120000 : ℂ) * j2 ^ 4 * j6 * j10
    + 3 * (1001 / 16000 : ℂ) * j2 * j6 ^ 2 * j10
    - (81081 / 160000 : ℂ) * j2 ^ 2 * j10 ^ 2
noncomputable def P30_H3_d10 (j2 j6 j10 : ℂ) : ℂ :=
  (22271165917 / 52428800 : ℂ) * j2 ^ 10
    - (2263625637 / 8192000 : ℂ) * j2 ^ 7 * j6
    + (86106657 / 5120000 : ℂ) * j2 ^ 4 * j6 ^ 2
    + (1001 / 16000 : ℂ) * j2 * j6 ^ 3
    + 2 * (11766573 / 256000 : ℂ) * j2 ^ 5 * j10
    - 2 * (81081 / 160000 : ℂ) * j2 ^ 2 * j6 * j10
    + 3 * (3003 / 40000 : ℂ) * j10 ^ 2

noncomputable def S32_H3_d2 (j2 j6 j10 : ℂ) : ℂ :=
  let p12 := P12_H3 j2 j6 j10
  let p20 := P20_H3 j2 j6 j10
  let p30 := P30_H3 j2 j6 j10
  (p30 + 6 * a1_val * p20 * j2 ^ 5 + 4 * a2_val * p12 ^ 2 * j2 ^ 3
    + 10 * a3_val * p12 * j2 ^ 9 + 16 * a4_val * j2 ^ 15)
  + (a0_val * p20 + 2 * a2_val * p12 * j2 ^ 4 + a3_val * j2 ^ 10) * P12_H3_d2 j2 j6 j10
  + (a0_val * p12 + a1_val * j2 ^ 6) * P20_H3_d2 j2 j6 j10
  + j2 * P30_H3_d2 j2 j6 j10

noncomputable def S32_H3_d6 (j2 j6 j10 : ℂ) : ℂ :=
  let p12 := P12_H3 j2 j6 j10
  let p20 := P20_H3 j2 j6 j10
  (a0_val * p20 + 2 * a2_val * p12 * j2 ^ 4 + a3_val * j2 ^ 10) * P12_H3_d6 j2 j6 j10
  + (a0_val * p12 + a1_val * j2 ^ 6) * P20_H3_d6 j2 j6 j10
  + j2 * P30_H3_d6 j2 j6 j10

noncomputable def S32_H3_d10 (j2 j6 j10 : ℂ) : ℂ :=
  let p12 := P12_H3 j2 j6 j10
  let p20 := P20_H3 j2 j6 j10
  (a0_val * p20 + 2 * a2_val * p12 * j2 ^ 4 + a3_val * j2 ^ 10) * P12_H3_d10 j2 j6 j10
  + (a0_val * p12 + a1_val * j2 ^ 6) * P20_H3_d10 j2 j6 j10
  + j2 * P30_H3_d10 j2 j6 j10

noncomputable def S32_H3_d22 (j2 j6 j10 : ℂ) : ℂ :=
  (-17270029867754093018091503 / 8854437155380584775680 : ℂ) * j2 ^ 14 + (285648739142764746749 / 105553116266496000 : ℂ) * j2 ^ 11 * j6 + (-7963110871900443259 / 10555311626649600 : ℂ) * j2 ^ 9 * j10 + (-5177564254050681493 / 4398046511104000 : ℂ) * j2 ^ 8 * j6 ^ 2 + (12127301983797 / 20971520000 : ℂ) * j2 ^ 6 * j6 * j10 + (101474742928559 / 629145600000 : ℂ) * j2 ^ 5 * j6 ^ 3 + (-310242749817 / 8388608000 : ℂ) * j2 ^ 4 * j10 ^ 2 + (-64433345977 / 655360000 : ℂ) * j2 ^ 3 * j6 ^ 2 * j10 + (-11585833259 / 4915200000 : ℂ) * j2 ^ 2 * j6 ^ 4 + (2411409 / 400000 : ℂ) * j2 * j6 * j10 ^ 2 + (859859 / 600000 : ℂ) * j6 ^ 3 * j10

noncomputable def S32_H3_d26 (j2 j6 j10 : ℂ) : ℂ :=
  (285648739142764746749 / 1266637395197952000 : ℂ) * j2 ^ 12 + (-5177564254050681493 / 19791209299968000 : ℂ) * j2 ^ 9 * j6 + (1732471711971 / 20971520000 : ℂ) * j2 ^ 7 * j10 + (101474742928559 / 1258291200000 : ℂ) * j2 ^ 6 * j6 ^ 2 + (-64433345977 / 1310720000 : ℂ) * j2 ^ 4 * j6 * j10 + (-11585833259 / 3686400000 : ℂ) * j2 ^ 3 * j6 ^ 3 + (2411409 / 800000 : ℂ) * j2 ^ 2 * j10 ^ 2 + (859859 / 200000 : ℂ) * j2 * j6 ^ 2 * j10 + (-1001 / 3600 : ℂ) * j6 ^ 4

noncomputable def S32_H3_d210 (j2 j6 j10 : ℂ) : ℂ :=
  (-7963110871900443259 / 105553116266496000 : ℂ) * j2 ^ 10 + (1732471711971 / 20971520000 : ℂ) * j2 ^ 7 * j6 + (-310242749817 / 20971520000 : ℂ) * j2 ^ 5 * j10 + (-64433345977 / 2621440000 : ℂ) * j2 ^ 4 * j6 ^ 2 + (2411409 / 400000 : ℂ) * j2 ^ 2 * j6 * j10 + (859859 / 600000 : ℂ) * j2 * j6 ^ 3 + (-27027 / 200000 : ℂ) * j10 ^ 2

noncomputable def S32_H3_d66 (j2 j6 j10 : ℂ) : ℂ :=
  (-5177564254050681493 / 197912092999680000 : ℂ) * j2 ^ 10 + (14496391846937 / 629145600000 : ℂ) * j2 ^ 7 * j6 + (-64433345977 / 6553600000 : ℂ) * j2 ^ 5 * j10 + (-11585833259 / 4915200000 : ℂ) * j2 ^ 4 * j6 ^ 2 + (859859 / 200000 : ℂ) * j2 ^ 2 * j6 * j10 + (-1001 / 900 : ℂ) * j2 * j6 ^ 3 + (-1001 / 3125 : ℂ) * j10 ^ 2

noncomputable def S32_H3_d610 (j2 j6 j10 : ℂ) : ℂ :=
  (1732471711971 / 167772160000 : ℂ) * j2 ^ 8 + (-64433345977 / 6553600000 : ℂ) * j2 ^ 5 * j6 + (803803 / 400000 : ℂ) * j2 ^ 3 * j10 + (859859 / 400000 : ℂ) * j2 ^ 2 * j6 ^ 2 + (-2002 / 3125 : ℂ) * j6 * j10

noncomputable def S32_H3_d1010 (j2 j6 j10 : ℂ) : ℂ :=
  (-103414249939 / 41943040000 : ℂ) * j2 ^ 6 + (803803 / 400000 : ℂ) * j2 ^ 3 * j6 + (-27027 / 100000 : ℂ) * j2 * j10 + (-1001 / 3125 : ℂ) * j6 ^ 2

noncomputable def H_S32_H3 (j2 j6 j10 : ℂ) : Matrix (Fin 3) (Fin 3) ℂ
  | 0, 0 => S32_H3_d22 j2 j6 j10
  | 0, 1 => S32_H3_d26 j2 j6 j10
  | 0, 2 => S32_H3_d210 j2 j6 j10
  | 1, 0 => S32_H3_d26 j2 j6 j10
  | 1, 1 => S32_H3_d66 j2 j6 j10
  | 1, 2 => S32_H3_d610 j2 j6 j10
  | 2, 0 => S32_H3_d210 j2 j6 j10
  | 2, 1 => S32_H3_d610 j2 j6 j10
  | 2, 2 => S32_H3_d1010 j2 j6 j10

/-! ### 2. Sign-flip trinomial expansion and exact `Z5` convolution engine -/

lemma even_binomial_sum (m : ℕ) (p q : ℂ) :
    (p + q) ^ (2 * m) + (p - q) ^ (2 * m) =
      2 * ∑ k ∈ Finset.range (m + 1),
        (Nat.choose (2 * m) (2 * k) : ℂ) * (p ^ 2) ^ k * (q ^ 2) ^ (m - k) := by
  rw [add_pow, sub_eq_add_neg, add_pow, ← Finset.sum_add_distrib]
  have hterm : ∀ r : ℕ,
      p ^ r * q ^ (2 * m - r) * (Nat.choose (2 * m) r : ℂ) +
      p ^ r * (-q) ^ (2 * m - r) * (Nat.choose (2 * m) r : ℂ) =
      if r % 2 = 0 then 2 * ((Nat.choose (2 * m) r : ℂ) * p ^ r * q ^ (2 * m - r)) else 0 := by
    intro r
    by_cases hr : r % 2 = 0
    · simp only [hr, ↓reduceIte]
      have hev : Even (2 * m - r) := by
        rcases Nat.even_iff.mpr hr with ⟨k, hk⟩
        exact ⟨m - k, by omega⟩
      rw [Even.neg_pow hev]; ring
    · simp only [hr, ↓reduceIte]
      by_cases hle : r ≤ 2 * m
      · have hodd : Odd (2 * m - r) := Nat.odd_iff.mpr (by omega)
        rw [Odd.neg_pow hodd]; ring
      · have hch : Nat.choose (2 * m) r = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hch]
  simp_rw [hterm]
  rw [Finset.mul_sum, ← Finset.sum_filter]
  refine Finset.sum_bij (fun r _ => r / 2) ?_ ?_ ?_ ?_
  · intro r hr; simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢; omega
  · intro r1 hr1 r2 hr2 h; simp only [Finset.mem_filter, Finset.mem_range] at hr1 hr2; omega
  · intro k hk
    simp only [Finset.mem_range] at hk
    refine ⟨2 * k, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]; omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    have h2 : 2 * (r / 2) = r := by omega
    have hsub : 2 * m - r = 2 * (m - r / 2) := by omega
    rw [hsub]
    have hp : p ^ r = (p ^ 2) ^ (r / 2) := by rw [← pow_mul, h2]
    have hq : q ^ (2 * (m - r / 2)) = (q ^ 2) ^ (m - r / 2) := by rw [← pow_mul]
    rw [hp, hq, h2]

lemma even_trinomial_sum (n : ℕ) (a b c : ℂ) :
    (a + b + c) ^ (2 * n) + (a + b - c) ^ (2 * n)
      + (a - b + c) ^ (2 * n) + (a - b - c) ^ (2 * n) =
    4 * ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
      ((Nat.choose (2 * n) (2 * k) * Nat.choose (2 * k) (2 * i) : ℕ) : ℂ) *
        (a ^ 2) ^ i * (b ^ 2) ^ (k - i) * (c ^ 2) ^ (n - k) := by
  have h1 := even_binomial_sum n (a + b) c
  have h2 := even_binomial_sum n (a - b) c
  have hsum : (a + b + c) ^ (2 * n) + (a + b - c) ^ (2 * n)
      + ((a - b + c) ^ (2 * n) + (a - b - c) ^ (2 * n)) =
      2 * ∑ k ∈ Finset.range (n + 1),
        (Nat.choose (2 * n) (2 * k) : ℂ) *
          (((a + b) ^ 2) ^ k + ((a - b) ^ 2) ^ k) * (c ^ 2) ^ (n - k) := by
    rw [h1, h2, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ => by ring
  have hgroup : (a + b + c) ^ (2 * n) + (a + b - c) ^ (2 * n)
      + (a - b + c) ^ (2 * n) + (a - b - c) ^ (2 * n) =
      (a + b + c) ^ (2 * n) + (a + b - c) ^ (2 * n)
      + ((a - b + c) ^ (2 * n) + (a - b - c) ^ (2 * n)) := by ring
  rw [hgroup, hsum]
  have hinner : ∀ k : ℕ, ((a + b) ^ 2) ^ k + ((a - b) ^ 2) ^ k =
      2 * ∑ i ∈ Finset.range (k + 1),
        (Nat.choose (2 * k) (2 * i) : ℂ) * (a ^ 2) ^ i * (b ^ 2) ^ (k - i) := fun k => by
    rw [← pow_mul, ← pow_mul]
    exact even_binomial_sum k a b
  simp_rw [hinner]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast; ring

-- Fast decide lemmas for the 8 signed basis quaternions {±1, ±i, ±j, ±k}
private lemma G120_Z5_60 : G120_Z5 ⟨60, by decide⟩ = ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-4, 0⟩⟩ := by decide
private lemma G120_Z5_61 : G120_Z5 ⟨61, by decide⟩ = ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨-4, 0⟩, ⟨0, 0⟩⟩ := by decide
private lemma G120_Z5_74 : G120_Z5 ⟨74, by decide⟩ = ⟨⟨0, 0⟩, ⟨-4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩ := by decide

private lemma G120_C_60 : G120_C ⟨60, by decide⟩ = fun i => if i = 3 then -1 else 0 := by
  ext i; unfold G120_C; rw [G120_Z5_60]
  fin_cases i <;> simp [Q4Z5.toC4_eq, Q4Z5.coord, Z5.toC, Z5.toR]
private lemma G120_C_61 : G120_C ⟨61, by decide⟩ = fun i => if i = 2 then -1 else 0 := by
  ext i; unfold G120_C; rw [G120_Z5_61]
  fin_cases i <;> simp [Q4Z5.toC4_eq, Q4Z5.coord, Z5.toC, Z5.toR]
private lemma G120_C_74 : G120_C ⟨74, by decide⟩ = fun i => if i = 1 then -1 else 0 := by
  ext i; unfold G120_C; rw [G120_Z5_74]
  fin_cases i <;> simp [Q4Z5.toC4_eq, Q4Z5.coord, Z5.toC, Z5.toR]

lemma T_act_signFlip (b1 b2 b3 : Bool) (x : C3) :
    let g := signFlip_pair b1 b2 b3
    T_act g.1 g.2 (embed3 x) =
      embed3 (fun j => match j with
        | 0 => if b1 then -x 0 else x 0
        | 1 => if b2 then -x 1 else x 1
        | 2 => if b3 then -x 2 else x 2) := by
  have h59 : G120_C 59 = fun i => if i = 0 then 1 else 0 := G120_C_idx_1
  have h119 : G120_C 119 = fun i => if i = 0 then -1 else 0 := G120_C_idx_neg1
  have h14 : G120_C 14 = fun i => if i = 1 then 1 else 0 := G120_C_idx_i
  have h1 : G120_C 1 = fun i => if i = 2 then 1 else 0 := G120_C_idx_j
  have h0 : G120_C 0 = fun i => if i = 3 then 1 else 0 := G120_C_idx_k
  have h60 : G120_C 60 = fun i => if i = 3 then -1 else 0 := G120_C_60
  have h61 : G120_C 61 = fun i => if i = 2 then -1 else 0 := G120_C_61
  have h74 : G120_C 74 = fun i => if i = 1 then -1 else 0 := G120_C_74
  cases b1 <;> cases b2 <;> cases b3 <;>
    (dsimp only [signFlip_pair]; unfold T_act;
     ext j; fin_cases j <;>
       simp [h59, h119, h14, h1, h0, h60, h61, h74,
         qmulC, qconjC, embed3])

private def r15_neg1_perm_arr : Array (Fin 15) := #[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨14, by decide⟩]
private def r15_neg1_neg_arr : Array Bool := #[false, true, false, false, false, false, false, false, false, false, false, false, false, false, false]
private def r15_neg2_perm_arr : Array (Fin 15) := #[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩, ⟨9, by decide⟩, ⟨8, by decide⟩, ⟨11, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩]
private def r15_neg2_neg_arr : Array Bool := #[true, false, false, false, false, false, false, false, false, false, false, false, false, false, false]

private lemma r15_neg1_perm_arr_size : r15_neg1_perm_arr.size = 15 := rfl
private lemma r15_neg1_neg_arr_size : r15_neg1_neg_arr.size = 15 := rfl
private lemma r15_neg2_perm_arr_size : r15_neg2_perm_arr.size = 15 := rfl
private lemma r15_neg2_neg_arr_size : r15_neg2_neg_arr.size = 15 := rfl

private def r15_neg1_perm (i : Fin 15) : Fin 15 := r15_neg1_perm_arr[i.val]'(by rw [r15_neg1_perm_arr_size]; exact i.isLt)
private def r15_neg1_neg (i : Fin 15) : Bool := r15_neg1_neg_arr[i.val]'(by rw [r15_neg1_neg_arr_size]; exact i.isLt)
private def r15_neg2_perm (i : Fin 15) : Fin 15 := r15_neg2_perm_arr[i.val]'(by rw [r15_neg2_perm_arr_size]; exact i.isLt)
private def r15_neg2_neg (i : Fin 15) : Bool := r15_neg2_neg_arr[i.val]'(by rw [r15_neg2_neg_arr_size]; exact i.isLt)

private lemma r15_neg1_invol (i : Fin 15) : r15_neg1_perm (r15_neg1_perm i) = i := by revert i; decide
private lemma r15_neg2_invol (i : Fin 15) : r15_neg2_perm (r15_neg2_perm i) = i := by revert i; decide

private lemma r15_neg1_spec (i : Fin 15) :
    let a := V60_Z5 (R15_idx i)
    let b := V60_Z5 (R15_idx (r15_neg1_perm i))
    let b' := if r15_neg1_neg i then b.qneg else b
    a.c0 = b'.c0 ∧ -a.c1 = b'.c1 ∧ a.c2 = b'.c2 := by revert i; decide

private lemma r15_neg2_spec (i : Fin 15) :
    let a := V60_Z5 (R15_idx i)
    let b := V60_Z5 (R15_idx (r15_neg2_perm i))
    let b' := if r15_neg2_neg i then b.qneg else b
    a.c0 = b'.c0 ∧ a.c1 = b'.c1 ∧ -a.c2 = b'.c2 := by revert i; decide

private lemma Jk_3_neg1 (m : ℕ) (x : C3) :
    (∑ i : Fin 15, (qdot3 (R15_C i) (fun j => match j with | 0 => x 0 | 1 => -x 1 | 2 => x 2)) ^ (2 * m)) =
    ∑ i : Fin 15, (qdot3 (R15_C i) x) ^ (2 * m) := by
  let e : Fin 15 ≃ Fin 15 :=
    ⟨r15_neg1_perm, r15_neg1_perm, r15_neg1_invol, r15_neg1_invol⟩
  refine Fintype.sum_equiv e _ _ fun i => ?_
  have hs := r15_neg1_spec i
  dsimp only at hs
  have hdot : qdot3 (R15_C i) (fun j => match j with | 0 => x 0 | 1 => -x 1 | 2 => x 2) =
      if r15_neg1_neg i then -qdot3 (R15_C (e i)) x else qdot3 (R15_C (e i)) x := by
    cases hb : r15_neg1_neg i <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hs ⊢
    · rcases hs with ⟨h0, h1, h2⟩
      unfold qdot3 R15_C V60_C
      simp only [Q4Z5.toC4_eq, Q4Z5.coord]
      have hc0 : (V60_Z5 (R15_idx i)).c0.toC = (V60_Z5 (R15_idx (e i))).c0.toC := congrArg Z5.toC h0
      have hc1 : (-(V60_Z5 (R15_idx i)).c1).toC = (V60_Z5 (R15_idx (e i))).c1.toC := congrArg Z5.toC h1
      have hc2 : (V60_Z5 (R15_idx i)).c2.toC = (V60_Z5 (R15_idx (e i))).c2.toC := congrArg Z5.toC h2
      rw [Z5.toC_neg] at hc1
      linear_combination (hc0 * x 0 + hc1 * x 1 + hc2 * x 2) / 4
    · rcases hs with ⟨h0, h1, h2⟩
      unfold qdot3 R15_C V60_C
      simp only [Q4Z5.toC4_eq, Q4Z5.coord]
      have hc0 : (V60_Z5 (R15_idx i)).c0.toC = (-(V60_Z5 (R15_idx (e i))).c0).toC := congrArg Z5.toC h0
      have hc1 : (-(V60_Z5 (R15_idx i)).c1).toC = (-(V60_Z5 (R15_idx (e i))).c1).toC := congrArg Z5.toC h1
      have hc2 : (V60_Z5 (R15_idx i)).c2.toC = (-(V60_Z5 (R15_idx (e i))).c2).toC := congrArg Z5.toC h2
      simp only [Z5.toC_neg] at hc0 hc1 hc2
      linear_combination (hc0 * x 0 + hc1 * x 1 + hc2 * x 2) / 4
  rw [hdot]
  split_ifs
  · exact Even.neg_pow (even_two_mul m) _
  · rfl

private lemma Jk_3_neg2 (m : ℕ) (x : C3) :
    (∑ i : Fin 15, (qdot3 (R15_C i) (fun j => match j with | 0 => x 0 | 1 => x 1 | 2 => -x 2)) ^ (2 * m)) =
    ∑ i : Fin 15, (qdot3 (R15_C i) x) ^ (2 * m) := by
  let e : Fin 15 ≃ Fin 15 :=
    ⟨r15_neg2_perm, r15_neg2_perm, r15_neg2_invol, r15_neg2_invol⟩
  refine Fintype.sum_equiv e _ _ fun i => ?_
  have hs := r15_neg2_spec i
  dsimp only at hs
  have hdot : qdot3 (R15_C i) (fun j => match j with | 0 => x 0 | 1 => x 1 | 2 => -x 2) =
      if r15_neg2_neg i then -qdot3 (R15_C (e i)) x else qdot3 (R15_C (e i)) x := by
    cases hb : r15_neg2_neg i <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hs ⊢
    · rcases hs with ⟨h0, h1, h2⟩
      unfold qdot3 R15_C V60_C
      simp only [Q4Z5.toC4_eq, Q4Z5.coord]
      have hc0 : (V60_Z5 (R15_idx i)).c0.toC = (V60_Z5 (R15_idx (e i))).c0.toC := congrArg Z5.toC h0
      have hc1 : (V60_Z5 (R15_idx i)).c1.toC = (V60_Z5 (R15_idx (e i))).c1.toC := congrArg Z5.toC h1
      have hc2 : (-(V60_Z5 (R15_idx i)).c2).toC = (V60_Z5 (R15_idx (e i))).c2.toC := congrArg Z5.toC h2
      rw [Z5.toC_neg] at hc2
      linear_combination (hc0 * x 0 + hc1 * x 1 + hc2 * x 2) / 4
    · rcases hs with ⟨h0, h1, h2⟩
      unfold qdot3 R15_C V60_C
      simp only [Q4Z5.toC4_eq, Q4Z5.coord]
      have hc0 : (V60_Z5 (R15_idx i)).c0.toC = (-(V60_Z5 (R15_idx (e i))).c0).toC := congrArg Z5.toC h0
      have hc1 : (V60_Z5 (R15_idx i)).c1.toC = (-(V60_Z5 (R15_idx (e i))).c1).toC := congrArg Z5.toC h1
      have hc2 : (-(V60_Z5 (R15_idx i)).c2).toC = (-(V60_Z5 (R15_idx (e i))).c2).toC := congrArg Z5.toC h2
      simp only [Z5.toC_neg] at hc0 hc1 hc2
      linear_combination (hc0 * x 0 + hc1 * x 1 + hc2 * x 2) / 4
  rw [hdot]
  split_ifs
  · exact Even.neg_pow (even_two_mul m) _
  · rfl

/-! ### 3. Pure-kernel homogeneous 3-variable `Z5` polynomial convolution -/

/-- Homogeneous polynomial of degree `d` in `(u, v, w)` stored as `p k i` for `u^i v^(k-i) w^(d-k)`. -/
def Hom3Z5 := ℕ → ℕ → Z5

noncomputable def evalHom3 (d : ℕ) (p : Hom3Z5) (u v w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (k + 1),
    (p k i).toC * u ^ i * v ^ (k - i) * w ^ (d - k)

def addHom3 (p q : Hom3Z5) : Hom3Z5 := fun k i => p k i + q k i
def smulHom3 (c : ℤ) (p : Hom3Z5) : Hom3Z5 := fun k i => Z5.smul c (p k i)

def mulHom3 (d1 d2 : ℕ) (p q : Hom3Z5) : Hom3Z5 := fun k i =>
  (List.range (d1 + 1)).foldl (fun acc k1 =>
    if k1 ≤ k ∧ k - k1 ≤ d2 then
      (List.range (k1 + 1)).foldl (fun acc2 i1 =>
        if i1 ≤ i ∧ i - i1 ≤ k - k1 then
          acc2 + p k1 i1 * q (k - k1) (i - i1)
        else acc2) acc
    else acc) 0

private lemma evalHom3_add (d : ℕ) (p q : Hom3Z5) (u v w : ℂ) :
    evalHom3 d (addHom3 p q) u v w = evalHom3 d p u v w + evalHom3 d q u v w := by
  unfold evalHom3 addHom3
  simp_rw [Z5.toC_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma evalHom3_smul (d : ℕ) (c : ℤ) (p : Hom3Z5) (u v w : ℂ) :
    evalHom3 d (smulHom3 c p) u v w = (c : ℂ) * evalHom3 d p u v w := by
  unfold evalHom3 smulHom3
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Z5.toC_smul]; ring

private lemma list_range_map_sum (n : ℕ) (f : ℕ → ℂ) :
    ((List.range n).map f).sum = ∑ r ∈ Finset.range n, f r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Finset.sum_range_succ]

private lemma evalHom3_mul (d1 d2 : ℕ) (p q : Hom3Z5) (u v w : ℂ) :
    evalHom3 (d1 + d2) (mulHom3 d1 d2 p q) u v w =
      evalHom3 d1 p u v w * evalHom3 d2 q u v w := by
  have hcoeff : ∀ k i : ℕ,
      (mulHom3 d1 d2 p q k i).toC =
        ∑ k1 ∈ Finset.range (d1 + 1), ∑ i1 ∈ Finset.range (k1 + 1),
          if k1 ≤ k ∧ k - k1 ≤ d2 ∧ i1 ≤ i ∧ i - i1 ≤ k - k1 then
            (p k1 i1).toC * (q (k - k1) (i - i1)).toC
          else 0 := by
    intro k i
    unfold mulHom3
    have hfold_inner : ∀ (l : List ℕ) (z : Z5) (k1 : ℕ),
        (l.foldl (fun acc2 i1 => if i1 ≤ i ∧ i - i1 ≤ k - k1 then acc2 + p k1 i1 * q (k - k1) (i - i1) else acc2) z).toC =
          z.toC + (l.map (fun i1 => if i1 ≤ i ∧ i - i1 ≤ k - k1 then (p k1 i1).toC * (q (k - k1) (i - i1)).toC else 0)).sum := by
      intro l
      induction l with
      | nil => intro z k1; simp
      | cons hd tl ih =>
        intro z k1
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        split_ifs with h
        · rw [ih, Z5.toC_add, Z5.toC_mul]; ring
        · rw [ih]; ring
    have hfold_outer : ∀ (l : List ℕ) (z : Z5),
        (l.foldl (fun acc k1 =>
          if k1 ≤ k ∧ k - k1 ≤ d2 then
            (List.range (k1 + 1)).foldl (fun acc2 i1 =>
              if i1 ≤ i ∧ i - i1 ≤ k - k1 then acc2 + p k1 i1 * q (k - k1) (i - i1) else acc2) acc
          else acc) z).toC =
        z.toC + (l.map (fun k1 =>
          if k1 ≤ k ∧ k - k1 ≤ d2 then
            ∑ i1 ∈ Finset.range (k1 + 1),
              if i1 ≤ i ∧ i - i1 ≤ k - k1 then (p k1 i1).toC * (q (k - k1) (i - i1)).toC else 0
          else 0)).sum := by
      intro l
      induction l with
      | nil => intro z; simp
      | cons hd tl ih =>
        intro z
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        split_ifs with h
        · rw [ih, hfold_inner]
          have hsum : ((List.range (hd + 1)).map (fun i1 =>
              if i1 ≤ i ∧ i - i1 ≤ k - hd then (p hd i1).toC * (q (k - hd) (i - i1)).toC else 0)).sum =
              ∑ i1 ∈ Finset.range (hd + 1),
                if i1 ≤ i ∧ i - i1 ≤ k - hd then (p hd i1).toC * (q (k - hd) (i - i1)).toC else 0 := by
            exact list_range_map_sum (hd + 1) _
          rw [hsum]; ring
        · rw [ih]; ring
    rw [hfold_outer, Z5.toC_zero, zero_add, list_range_map_sum]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    by_cases hk : k1 ≤ k ∧ k - k1 ≤ d2
    · simp only [hk, true_and, ↓reduceIte]
    · have hneg : ∀ i1, ¬(k1 ≤ k ∧ k - k1 ≤ d2 ∧ i1 ≤ i ∧ i - i1 ≤ k - k1) :=
        fun _ h => hk ⟨h.1, h.2.1⟩
      simp only [hk, hneg, ↓reduceIte, Finset.sum_const_zero]
  unfold evalHom3
  simp_rw [hcoeff]
  have hswap1 :
      (∑ x ∈ Finset.range (d1 + 1), ∑ k ∈ Finset.range (d1 + d2 + 1), ∑ i ∈ Finset.range (k + 1),
        ∑ i1 ∈ Finset.range (x + 1),
          (if x ≤ k ∧ k - x ≤ d2 ∧ i1 ≤ i ∧ i - i1 ≤ k - x then
            (p x i1).toC * (q (k - x) (i - i1)).toC else 0) * u ^ i * v ^ (k - i) * w ^ (d1 + d2 - k)) =
      ∑ k1 ∈ Finset.range (d1 + 1), ∑ i1 ∈ Finset.range (k1 + 1),
        ((p k1 i1).toC * u ^ i1 * v ^ (k1 - i1) * w ^ (d1 - k1)) *
        (∑ k2 ∈ Finset.range (d2 + 1), ∑ i2 ∈ Finset.range (k2 + 1),
          (q k2 i2).toC * u ^ i2 * v ^ (k2 - i2) * w ^ (d2 - k2)) := by
    refine Finset.sum_congr rfl fun k1 hk1 => ?_
    simp only [Finset.mem_range] at hk1
    -- Swap sums so i1 is outside k and i
    have hcomm_i1' :
        (∑ k ∈ Finset.range (d1 + d2 + 1), ∑ i ∈ Finset.range (k + 1), ∑ i1 ∈ Finset.range (k1 + 1),
          (if k1 ≤ k ∧ k - k1 ≤ d2 ∧ i1 ≤ i ∧ i - i1 ≤ k - k1 then
            (p k1 i1).toC * (q (k - k1) (i - i1)).toC else 0) * u ^ i * v ^ (k - i) * w ^ (d1 + d2 - k)) =
        ∑ i1 ∈ Finset.range (k1 + 1), ∑ k ∈ Finset.range (d1 + d2 + 1), ∑ i ∈ Finset.range (k + 1),
          (if k1 ≤ k ∧ k - k1 ≤ d2 ∧ i1 ≤ i ∧ i - i1 ≤ k - k1 then
            (p k1 i1).toC * (q (k - k1) (i - i1)).toC else 0) * u ^ i * v ^ (k - i) * w ^ (d1 + d2 - k) := by
      have h1 : ∀ k ∈ Finset.range (d1 + d2 + 1),
          (∑ i ∈ Finset.range (k + 1), ∑ i1 ∈ Finset.range (k1 + 1),
            (if k1 ≤ k ∧ k - k1 ≤ d2 ∧ i1 ≤ i ∧ i - i1 ≤ k - k1 then
              (p k1 i1).toC * (q (k - k1) (i - i1)).toC else 0) * u ^ i * v ^ (k - i) * w ^ (d1 + d2 - k)) =
          ∑ i1 ∈ Finset.range (k1 + 1), ∑ i ∈ Finset.range (k + 1),
            (if k1 ≤ k ∧ k - k1 ≤ d2 ∧ i1 ≤ i ∧ i - i1 ≤ k - k1 then
              (p k1 i1).toC * (q (k - k1) (i - i1)).toC else 0) * u ^ i * v ^ (k - i) * w ^ (d1 + d2 - k) :=
        fun k _ => Finset.sum_comm
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rw [hcomm_i1']
    refine Finset.sum_congr rfl fun i1 hi1 => ?_
    simp only [Finset.mem_range] at hi1
    rw [Finset.mul_sum]
    -- Reindex k = k1 + k2 and i = i1 + i2!
    have hk_filt :
        (∑ k ∈ Finset.range (d1 + d2 + 1), ∑ i ∈ Finset.range (k + 1),
          (if k1 ≤ k ∧ k - k1 ≤ d2 ∧ i1 ≤ i ∧ i - i1 ≤ k - k1 then
            (p k1 i1).toC * (q (k - k1) (i - i1)).toC else 0) * u ^ i * v ^ (k - i) * w ^ (d1 + d2 - k)) =
        ∑ k ∈ (Finset.range (d1 + d2 + 1)).filter (fun k => k1 ≤ k ∧ k - k1 ≤ d2),
          ∑ i ∈ Finset.range (k + 1),
            (if i1 ≤ i ∧ i - i1 ≤ k - k1 then
              (p k1 i1).toC * (q (k - k1) (i - i1)).toC else 0) * u ^ i * v ^ (k - i) * w ^ (d1 + d2 - k) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hkk : k1 ≤ k ∧ k - k1 ≤ d2
      · simp only [hkk.1, hkk.2, true_and, ↓reduceIte]
      · have hneg : ∀ i, ¬(k1 ≤ k ∧ k - k1 ≤ d2 ∧ i1 ≤ i ∧ i - i1 ≤ k - k1) :=
          fun _ h => hkk ⟨h.1, h.2.1⟩
        simp only [hkk, hneg, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    rw [hk_filt]
    refine Finset.sum_bij (fun k _ => k - k1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
    · intro a ha b hb hab; simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
    · intro k2 hk2
      simp only [Finset.mem_range] at hk2
      refine ⟨k1 + k2, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]; omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      rw [Finset.mul_sum]
      have hi_filt :
          (∑ i ∈ Finset.range (k + 1),
            (if i1 ≤ i ∧ i - i1 ≤ k - k1 then
              (p k1 i1).toC * (q (k - k1) (i - i1)).toC else 0) * u ^ i * v ^ (k - i) * w ^ (d1 + d2 - k)) =
          ∑ i ∈ (Finset.range (k + 1)).filter (fun i => i1 ≤ i ∧ i - i1 ≤ k - k1),
            (p k1 i1).toC * (q (k - k1) (i - i1)).toC * u ^ i * v ^ (k - i) * w ^ (d1 + d2 - k) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      rw [hi_filt]
      refine Finset.sum_bij (fun i _ => i - i1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
      · intro i2 hi2
        simp only [Finset.mem_range] at hi2
        refine ⟨i1 + i2, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range]; omega
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        have hu : u ^ i = u ^ i1 * u ^ (i - i1) := by rw [← pow_add, Nat.add_sub_cancel' hi.2.1]
        have hv : v ^ (k - i) = v ^ (k1 - i1) * v ^ ((k - k1) - (i - i1)) := by
          rw [← pow_add]; congr 1; omega
        have hw : w ^ (d1 + d2 - k) = w ^ (d1 - k1) * w ^ (d2 - (k - k1)) := by
          rw [← pow_add]; congr 1; omega
        rw [hu, hv, hw]; ring
  have hL :
      (∑ x ∈ Finset.range (d1 + d2 + 1), ∑ x_1 ∈ Finset.range (x + 1),
        (∑ k1 ∈ Finset.range (d1 + 1), ∑ i1 ∈ Finset.range (k1 + 1),
          if k1 ≤ x ∧ x - k1 ≤ d2 ∧ i1 ≤ x_1 ∧ x_1 - i1 ≤ x - k1 then
            (p k1 i1).toC * (q (x - k1) (x_1 - i1)).toC
          else 0) * u ^ x_1 * v ^ (x - x_1) * w ^ (d1 + d2 - x)) =
      ∑ k1 ∈ Finset.range (d1 + 1), ∑ k ∈ Finset.range (d1 + d2 + 1), ∑ i ∈ Finset.range (k + 1),
        ∑ i1 ∈ Finset.range (k1 + 1),
          (if k1 ≤ k ∧ k - k1 ≤ d2 ∧ i1 ≤ i ∧ i - i1 ≤ k - k1 then
            (p k1 i1).toC * (q (k - k1) (i - i1)).toC else 0) * u ^ i * v ^ (k - i) * w ^ (d1 + d2 - k) := by
    have hpull : ∀ k ∈ Finset.range (d1 + d2 + 1),
        (∑ i ∈ Finset.range (k + 1),
          (∑ k1 ∈ Finset.range (d1 + 1), ∑ i1 ∈ Finset.range (k1 + 1),
            if k1 ≤ k ∧ k - k1 ≤ d2 ∧ i1 ≤ i ∧ i - i1 ≤ k - k1 then
              (p k1 i1).toC * (q (k - k1) (i - i1)).toC else 0) * u ^ i * v ^ (k - i) * w ^ (d1 + d2 - k)) =
        ∑ k1 ∈ Finset.range (d1 + 1), ∑ i ∈ Finset.range (k + 1), ∑ i1 ∈ Finset.range (k1 + 1),
          (if k1 ≤ k ∧ k - k1 ≤ d2 ∧ i1 ≤ i ∧ i - i1 ≤ k - k1 then
            (p k1 i1).toC * (q (k - k1) (i - i1)).toC else 0) * u ^ i * v ^ (k - i) * w ^ (d1 + d2 - k) := by
      intro k _
      have hin : ∀ i ∈ Finset.range (k + 1),
          (∑ k1 ∈ Finset.range (d1 + 1), ∑ i1 ∈ Finset.range (k1 + 1),
            if k1 ≤ k ∧ k - k1 ≤ d2 ∧ i1 ≤ i ∧ i - i1 ≤ k - k1 then
              (p k1 i1).toC * (q (k - k1) (i - i1)).toC else 0) * u ^ i * v ^ (k - i) * w ^ (d1 + d2 - k) =
          ∑ k1 ∈ Finset.range (d1 + 1), ∑ i1 ∈ Finset.range (k1 + 1),
            (if k1 ≤ k ∧ k - k1 ≤ d2 ∧ i1 ≤ i ∧ i - i1 ≤ k - k1 then
              (p k1 i1).toC * (q (k - k1) (i - i1)).toC else 0) * u ^ i * v ^ (k - i) * w ^ (d1 + d2 - k) := by
        intro i _; simp only [Finset.sum_mul]
      rw [Finset.sum_congr rfl hin, Finset.sum_comm]
    rw [Finset.sum_congr rfl hpull, Finset.sum_comm]
  rw [hL, hswap1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k1 _ => ?_
  rw [Finset.sum_mul]

private lemma evalHom3_congr (d : ℕ) (p q : Hom3Z5)
    (h : ∀ k : Fin (d + 1), ∀ i : Fin (k.val + 1), p k.val i.val = q k.val i.val)
    (u v w : ℂ) : evalHom3 d p u v w = evalHom3 d q u v w := by
  unfold evalHom3
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_range] at hk
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_range] at hi
  rw [h ⟨k, hk⟩ ⟨i, hi⟩]

/-! ### 4. Exact `Z5` verification of `J6, J10, P12, P20, S20` on `{x₄ = 0}` -/

private def J2_hom : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨1, 0⟩
  | 1, 0 => ⟨1, 0⟩
  | 1, 1 => ⟨1, 0⟩
  | _, _ => 0

private lemma evalHom3_J2 (u v w : ℂ) : evalHom3 1 J2_hom u v w = u + v + w := by
  unfold evalHom3 J2_hom
  simp [Finset.sum_range_succ, Z5.toC, Z5.toR]; ring

private def J6_32_hom : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨70, 0⟩
  | 1, 0 => ⟨195, -15⟩
  | 1, 1 => ⟨195, 15⟩
  | 2, 0 => ⟨195, 15⟩
  | 2, 1 => ⟨540, 0⟩
  | 2, 2 => ⟨195, -15⟩
  | 3, 0 => ⟨70, 0⟩
  | 3, 1 => ⟨195, -15⟩
  | 3, 2 => ⟨195, 15⟩
  | 3, 3 => ⟨70, 0⟩
  | _, _ => 0

private lemma evalHom3_J6_32 (u v w : ℂ) : evalHom3 3 J6_32_hom u v w = 32 * J6_uvw u v w := by
  unfold evalHom3 J6_32_hom J6_uvw s5C
  simp [Finset.sum_range_succ, Z5.toC, Z5.toR]; ring

private def J10_128_hom : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨190, 0⟩
  | 1, 0 => ⟨765, -135⟩
  | 1, 1 => ⟨765, 135⟩
  | 2, 0 => ⟨1470, -210⟩
  | 2, 1 => ⟨5040, 0⟩
  | 2, 2 => ⟨1470, 210⟩
  | 3, 0 => ⟨1470, 210⟩
  | 3, 1 => ⟨6300, 0⟩
  | 3, 2 => ⟨6300, 0⟩
  | 3, 3 => ⟨1470, -210⟩
  | 4, 0 => ⟨765, 135⟩
  | 4, 1 => ⟨5040, 0⟩
  | 4, 2 => ⟨6300, 0⟩
  | 4, 3 => ⟨5040, 0⟩
  | 4, 4 => ⟨765, -135⟩
  | 5, 0 => ⟨190, 0⟩
  | 5, 1 => ⟨765, -135⟩
  | 5, 2 => ⟨1470, -210⟩
  | 5, 3 => ⟨1470, 210⟩
  | 5, 4 => ⟨765, 135⟩
  | 5, 5 => ⟨190, 0⟩
  | _, _ => 0

private lemma evalHom3_J10_128 (u v w : ℂ) : evalHom3 5 J10_128_hom u v w = 128 * J10_uvw u v w := by
  unfold evalHom3 J10_128_hom J10_uvw s5C
  simp [Finset.sum_range_succ, Z5.toC, Z5.toR]; ring

private def R15_raw_hom (n : ℕ) : Hom3Z5 := fun k i =>
  let coeff : ℤ := (Nat.choose (2 * n) (2 * k) * Nat.choose (2 * k) (2 * i) : ℕ)
  Z5.smul coeff ((List.finRange 15).foldl (fun acc idx =>
    let q := V60_Z5 (R15_idx idx)
    acc + (q.c0 * q.c0).pow i * (q.c1 * q.c1).pow (k - i) * (q.c2 * q.c2).pow (n - k)) 0)

private def V60_raw_hom (n : ℕ) : Hom3Z5 := fun k i =>
  let coeff : ℤ := (Nat.choose (2 * n) (2 * k) * Nat.choose (2 * k) (2 * i) : ℕ)
  Z5.smul coeff ((List.finRange 60).foldl (fun acc idx =>
    let q := V60_Z5 idx
    acc + (q.c0 * q.c0).pow i * (q.c1 * q.c1).pow (k - i) * (q.c2 * q.c2).pow (n - k)) 0)

private lemma evalHom3_R15_raw (n : ℕ) (x : C3) :
    evalHom3 n (R15_raw_hom n) (x 0 ^ 2) (x 1 ^ 2) (x 2 ^ 2) =
      (4 : ℂ) ^ (2 * n) * ∑ i : Fin 15, (qdot3 (R15_C i) x) ^ (2 * n) := by
  have hinv : (4 : ℂ) * ∑ i : Fin 15, (qdot3 (R15_C i) x) ^ (2 * n) =
      ∑ i : Fin 15,
        ((R15_C i 0 * x 0 + R15_C i 1 * x 1 + R15_C i 2 * x 2) ^ (2 * n)
         + (R15_C i 0 * x 0 + R15_C i 1 * x 1 - R15_C i 2 * x 2) ^ (2 * n)
         + (R15_C i 0 * x 0 - R15_C i 1 * x 1 + R15_C i 2 * x 2) ^ (2 * n)
         + (R15_C i 0 * x 0 - R15_C i 1 * x 1 - R15_C i 2 * x 2) ^ (2 * n)) := by
    have h1 := Jk_3_neg2 n x
    have h2 := Jk_3_neg1 n x
    have h3 := Jk_3_neg2 n (fun j => match j with | 0 => x 0 | 1 => -x 1 | 2 => x 2)
    rw [h2] at h3
    have hsum : (4 : ℂ) * ∑ i : Fin 15, (qdot3 (R15_C i) x) ^ (2 * n) =
        (∑ i : Fin 15, (qdot3 (R15_C i) x) ^ (2 * n))
        + (∑ i : Fin 15, (qdot3 (R15_C i) (fun j => match j with | 0 => x 0 | 1 => x 1 | 2 => -x 2)) ^ (2 * n))
        + (∑ i : Fin 15, (qdot3 (R15_C i) (fun j => match j with | 0 => x 0 | 1 => -x 1 | 2 => x 2)) ^ (2 * n))
        + (∑ i : Fin 15, (qdot3 (R15_C i) (fun j => match j with | 0 => x 0 | 1 => -x 1 | 2 => -x 2)) ^ (2 * n)) := by
      rw [h1, h2]; have h3' : (fun j : Fin 3 => match j with | 0 => x 0 | 1 => -x 1 | 2 => -x 2) =
        (fun j : Fin 3 => match j with
          | 0 => (fun l : Fin 3 => match l with | 0 => x 0 | 1 => -x 1 | 2 => x 2) 0
          | 1 => (fun l : Fin 3 => match l with | 0 => x 0 | 1 => -x 1 | 2 => x 2) 1
          | 2 => -(fun l : Fin 3 => match l with | 0 => x 0 | 1 => -x 1 | 2 => x 2) 2) := by
        ext j; fin_cases j <;> rfl
      rw [h3', h3]; ring
    rw [hsum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by simp [qdot3]; ring
  simp_rw [even_trinomial_sum] at hinv
  rw [← Finset.mul_sum] at hinv
  have hdiv : ∑ i : Fin 15, (qdot3 (R15_C i) x) ^ (2 * n) =
      ∑ idx : Fin 15, ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
        ((Nat.choose (2 * n) (2 * k) * Nat.choose (2 * k) (2 * i) : ℕ) : ℂ) *
          ((R15_C idx 0 * x 0) ^ 2) ^ i * ((R15_C idx 1 * x 1) ^ 2) ^ (k - i) * ((R15_C idx 2 * x 2) ^ 2) ^ (n - k) := by
    linear_combination hinv / 4
  rw [hdiv]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold evalHom3 R15_raw_hom
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_range] at hk
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_range] at hi
  rw [Z5.toC_smul]
  have hfold : ∀ (l : List (Fin 15)) (init : Z5),
      (l.foldl (fun acc idx => acc +
        ((V60_Z5 (R15_idx idx)).c0 * (V60_Z5 (R15_idx idx)).c0).pow i *
        ((V60_Z5 (R15_idx idx)).c1 * (V60_Z5 (R15_idx idx)).c1).pow (k - i) *
        ((V60_Z5 (R15_idx idx)).c2 * (V60_Z5 (R15_idx idx)).c2).pow (n - k)) init).toC =
      init.toC + (l.map (fun idx =>
        (((V60_Z5 (R15_idx idx)).c0 * (V60_Z5 (R15_idx idx)).c0).pow i *
         ((V60_Z5 (R15_idx idx)).c1 * (V60_Z5 (R15_idx idx)).c1).pow (k - i) *
         ((V60_Z5 (R15_idx idx)).c2 * (V60_Z5 (R15_idx idx)).c2).pow (n - k)).toC)).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons hd tl ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Z5.toC_add]; ring
  rw [hfold, Z5.toC_zero, zero_add, ← Fin.sum_univ_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun idx _ => ?_
  simp only [Z5.toC_mul, Z5.toC_pow]
  have h0 : (V60_Z5 (R15_idx idx)).c0.toC = 4 * R15_C idx 0 := by rw [R15_C, V60_C, Q4Z5.toC4_eq]; simp [Q4Z5.coord]; ring
  have h1 : (V60_Z5 (R15_idx idx)).c1.toC = 4 * R15_C idx 1 := by rw [R15_C, V60_C, Q4Z5.toC4_eq]; simp [Q4Z5.coord]; ring
  have h2 : (V60_Z5 (R15_idx idx)).c2.toC = 4 * R15_C idx 2 := by rw [R15_C, V60_C, Q4Z5.toC4_eq]; simp [Q4Z5.coord]; ring
  rw [h0, h1, h2]
  have hpow4 : (4 : ℂ) ^ (2 * n) = ((4 : ℂ) ^ 2) ^ i * ((4 : ℂ) ^ 2) ^ (k - i) * ((4 : ℂ) ^ 2) ^ (n - k) := by
    rw [← pow_add, ← pow_add, ← pow_mul]
    congr 1; omega
  rw [hpow4]; push_cast; ring

private lemma evalHom3_V60_raw (n : ℕ) (x : C3) :
    evalHom3 n (V60_raw_hom n) (x 0 ^ 2) (x 1 ^ 2) (x 2 ^ 2) =
      (4 : ℂ) ^ (2 * n) * Pk (2 * n) (embed3 x) := by
  have hsf : ∀ b2 b3 : Bool,
      Pk (2 * n) (embed3 (fun j => match j with
        | 0 => x 0 | 1 => if b2 then -x 1 else x 1 | 2 => if b3 then -x 2 else x 2)) =
      Pk (2 * n) (embed3 x) := fun b2 b3 => by
    have h := T_act_signFlip false b2 b3 x
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [← h, Pk_even_T_act]
  have hinv : (4 : ℂ) * Pk (2 * n) (embed3 x) =
      ∑ i : Fin 60,
        ((V60_C i 0 * x 0 + V60_C i 1 * x 1 + V60_C i 2 * x 2) ^ (2 * n)
         + (V60_C i 0 * x 0 + V60_C i 1 * x 1 - V60_C i 2 * x 2) ^ (2 * n)
         + (V60_C i 0 * x 0 - V60_C i 1 * x 1 + V60_C i 2 * x 2) ^ (2 * n)
         + (V60_C i 0 * x 0 - V60_C i 1 * x 1 - V60_C i 2 * x 2) ^ (2 * n)) := by
    have hsum : (4 : ℂ) * Pk (2 * n) (embed3 x) =
        Pk (2 * n) (embed3 x)
        + Pk (2 * n) (embed3 (fun j => match j with | 0 => x 0 | 1 => x 1 | 2 => -x 2))
        + Pk (2 * n) (embed3 (fun j => match j with | 0 => x 0 | 1 => -x 1 | 2 => x 2))
        + Pk (2 * n) (embed3 (fun j => match j with | 0 => x 0 | 1 => -x 1 | 2 => -x 2)) := by
      have hft := hsf false true; have htf := hsf true false; have htt := hsf true true
      simp only [Bool.false_eq_true, ↓reduceIte] at hft htf htt
      rw [hft, htf, htt]; ring
    rw [hsum]; unfold Pk
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by simp [qdotC_V60_embed3]; ring
  simp_rw [even_trinomial_sum] at hinv
  rw [← Finset.mul_sum] at hinv
  have hdiv : Pk (2 * n) (embed3 x) =
      ∑ idx : Fin 60, ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
        ((Nat.choose (2 * n) (2 * k) * Nat.choose (2 * k) (2 * i) : ℕ) : ℂ) *
          ((V60_C idx 0 * x 0) ^ 2) ^ i * ((V60_C idx 1 * x 1) ^ 2) ^ (k - i) * ((V60_C idx 2 * x 2) ^ 2) ^ (n - k) := by
    linear_combination hinv / 4
  rw [hdiv]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold evalHom3 V60_raw_hom
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_range] at hk
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_range] at hi
  rw [Z5.toC_smul]
  have hfold : ∀ (l : List (Fin 60)) (init : Z5),
      (l.foldl (fun acc idx => acc +
        ((V60_Z5 idx).c0 * (V60_Z5 idx).c0).pow i *
        ((V60_Z5 idx).c1 * (V60_Z5 idx).c1).pow (k - i) *
        ((V60_Z5 idx).c2 * (V60_Z5 idx).c2).pow (n - k)) init).toC =
      init.toC + (l.map (fun idx =>
        (((V60_Z5 idx).c0 * (V60_Z5 idx).c0).pow i *
         ((V60_Z5 idx).c1 * (V60_Z5 idx).c1).pow (k - i) *
         ((V60_Z5 idx).c2 * (V60_Z5 idx).c2).pow (n - k)).toC)).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons hd tl ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Z5.toC_add]; ring
  rw [hfold, Z5.toC_zero, zero_add, ← Fin.sum_univ_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun idx _ => ?_
  simp only [Z5.toC_mul, Z5.toC_pow]
  have h0 : (V60_Z5 idx).c0.toC = 4 * V60_C idx 0 := by rw [V60_C, Q4Z5.toC4_eq]; simp [Q4Z5.coord]; ring
  have h1 : (V60_Z5 idx).c1.toC = 4 * V60_C idx 1 := by rw [V60_C, Q4Z5.toC4_eq]; simp [Q4Z5.coord]; ring
  have h2 : (V60_Z5 idx).c2.toC = 4 * V60_C idx 2 := by rw [V60_C, Q4Z5.toC4_eq]; simp [Q4Z5.coord]; ring
  rw [h0, h1, h2]
  have hpow4 : (4 : ℂ) ^ (2 * n) = ((4 : ℂ) ^ 2) ^ i * ((4 : ℂ) ^ 2) ^ (k - i) * ((4 : ℂ) ^ 2) ^ (n - k) := by
    rw [← pow_add, ← pow_add, ← pow_mul]; congr 1; omega
  rw [hpow4]; push_cast; ring

-- Pure-kernel decide checks for J6, J10, P12, P20!
private lemma J6_raw_eq : ∀ k : Fin 4, ∀ i : Fin (k.val + 1),
    R15_raw_hom 3 k.val i.val = smulHom3 128 J6_32_hom k.val i.val := by decide

private lemma J10_raw_eq : ∀ k : Fin 6, ∀ i : Fin (k.val + 1),
    R15_raw_hom 5 k.val i.val = smulHom3 8192 J10_128_hom k.val i.val := by decide

theorem J6_3_eq_uvw (x : C3) : J6_3 x = J6_uvw (x 0 ^ 2) (x 1 ^ 2) (x 2 ^ 2) := by
  have h1 := evalHom3_R15_raw 3 x
  have h2 := evalHom3_congr 3 (R15_raw_hom 3) (smulHom3 128 J6_32_hom) J6_raw_eq (x 0 ^ 2) (x 1 ^ 2) (x 2 ^ 2)
  rw [h2, evalHom3_smul, evalHom3_J6_32] at h1
  unfold J6_3
  linear_combination -h1 / (4 : ℂ) ^ 6

theorem J10_3_eq_uvw (x : C3) : J10_3 x = J10_uvw (x 0 ^ 2) (x 1 ^ 2) (x 2 ^ 2) := by
  have h1 := evalHom3_R15_raw 5 x
  have h2 := evalHom3_congr 5 (R15_raw_hom 5) (smulHom3 8192 J10_128_hom) J10_raw_eq (x 0 ^ 2) (x 1 ^ 2) (x 2 ^ 2)
  rw [h2, evalHom3_smul, evalHom3_J10_128] at h1
  unfold J10_3
  linear_combination -h1 / (4 : ℂ) ^ 10

-- Flat precomputed literal tables for intermediate powers of J2 and 32*J6 (O(1) lookup in kernel)
private def J2_2_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨1, 0⟩
  | 1, 0 => ⟨2, 0⟩
  | 1, 1 => ⟨2, 0⟩
  | 2, 0 => ⟨1, 0⟩
  | 2, 1 => ⟨2, 0⟩
  | 2, 2 => ⟨1, 0⟩
  | _, _ => 0

private def J2_3_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨1, 0⟩
  | 1, 0 => ⟨3, 0⟩
  | 1, 1 => ⟨3, 0⟩
  | 2, 0 => ⟨3, 0⟩
  | 2, 1 => ⟨6, 0⟩
  | 2, 2 => ⟨3, 0⟩
  | 3, 0 => ⟨1, 0⟩
  | 3, 1 => ⟨3, 0⟩
  | 3, 2 => ⟨3, 0⟩
  | 3, 3 => ⟨1, 0⟩
  | _, _ => 0

private def J2_4_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨1, 0⟩
  | 1, 0 => ⟨4, 0⟩
  | 1, 1 => ⟨4, 0⟩
  | 2, 0 => ⟨6, 0⟩
  | 2, 1 => ⟨12, 0⟩
  | 2, 2 => ⟨6, 0⟩
  | 3, 0 => ⟨4, 0⟩
  | 3, 1 => ⟨12, 0⟩
  | 3, 2 => ⟨12, 0⟩
  | 3, 3 => ⟨4, 0⟩
  | 4, 0 => ⟨1, 0⟩
  | 4, 1 => ⟨4, 0⟩
  | 4, 2 => ⟨6, 0⟩
  | 4, 3 => ⟨4, 0⟩
  | 4, 4 => ⟨1, 0⟩
  | _, _ => 0

private def J2_5_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨1, 0⟩
  | 1, 0 => ⟨5, 0⟩
  | 1, 1 => ⟨5, 0⟩
  | 2, 0 => ⟨10, 0⟩
  | 2, 1 => ⟨20, 0⟩
  | 2, 2 => ⟨10, 0⟩
  | 3, 0 => ⟨10, 0⟩
  | 3, 1 => ⟨30, 0⟩
  | 3, 2 => ⟨30, 0⟩
  | 3, 3 => ⟨10, 0⟩
  | 4, 0 => ⟨5, 0⟩
  | 4, 1 => ⟨20, 0⟩
  | 4, 2 => ⟨30, 0⟩
  | 4, 3 => ⟨20, 0⟩
  | 4, 4 => ⟨5, 0⟩
  | 5, 0 => ⟨1, 0⟩
  | 5, 1 => ⟨5, 0⟩
  | 5, 2 => ⟨10, 0⟩
  | 5, 3 => ⟨10, 0⟩
  | 5, 4 => ⟨5, 0⟩
  | 5, 5 => ⟨1, 0⟩
  | _, _ => 0

private def J2_6_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨1, 0⟩
  | 1, 0 => ⟨6, 0⟩
  | 1, 1 => ⟨6, 0⟩
  | 2, 0 => ⟨15, 0⟩
  | 2, 1 => ⟨30, 0⟩
  | 2, 2 => ⟨15, 0⟩
  | 3, 0 => ⟨20, 0⟩
  | 3, 1 => ⟨60, 0⟩
  | 3, 2 => ⟨60, 0⟩
  | 3, 3 => ⟨20, 0⟩
  | 4, 0 => ⟨15, 0⟩
  | 4, 1 => ⟨60, 0⟩
  | 4, 2 => ⟨90, 0⟩
  | 4, 3 => ⟨60, 0⟩
  | 4, 4 => ⟨15, 0⟩
  | 5, 0 => ⟨6, 0⟩
  | 5, 1 => ⟨30, 0⟩
  | 5, 2 => ⟨60, 0⟩
  | 5, 3 => ⟨60, 0⟩
  | 5, 4 => ⟨30, 0⟩
  | 5, 5 => ⟨6, 0⟩
  | 6, 0 => ⟨1, 0⟩
  | 6, 1 => ⟨6, 0⟩
  | 6, 2 => ⟨15, 0⟩
  | 6, 3 => ⟨20, 0⟩
  | 6, 4 => ⟨15, 0⟩
  | 6, 5 => ⟨6, 0⟩
  | 6, 6 => ⟨1, 0⟩
  | _, _ => 0

private def J2_7_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨1, 0⟩
  | 1, 0 => ⟨7, 0⟩
  | 1, 1 => ⟨7, 0⟩
  | 2, 0 => ⟨21, 0⟩
  | 2, 1 => ⟨42, 0⟩
  | 2, 2 => ⟨21, 0⟩
  | 3, 0 => ⟨35, 0⟩
  | 3, 1 => ⟨105, 0⟩
  | 3, 2 => ⟨105, 0⟩
  | 3, 3 => ⟨35, 0⟩
  | 4, 0 => ⟨35, 0⟩
  | 4, 1 => ⟨140, 0⟩
  | 4, 2 => ⟨210, 0⟩
  | 4, 3 => ⟨140, 0⟩
  | 4, 4 => ⟨35, 0⟩
  | 5, 0 => ⟨21, 0⟩
  | 5, 1 => ⟨105, 0⟩
  | 5, 2 => ⟨210, 0⟩
  | 5, 3 => ⟨210, 0⟩
  | 5, 4 => ⟨105, 0⟩
  | 5, 5 => ⟨21, 0⟩
  | 6, 0 => ⟨7, 0⟩
  | 6, 1 => ⟨42, 0⟩
  | 6, 2 => ⟨105, 0⟩
  | 6, 3 => ⟨140, 0⟩
  | 6, 4 => ⟨105, 0⟩
  | 6, 5 => ⟨42, 0⟩
  | 6, 6 => ⟨7, 0⟩
  | 7, 0 => ⟨1, 0⟩
  | 7, 1 => ⟨7, 0⟩
  | 7, 2 => ⟨21, 0⟩
  | 7, 3 => ⟨35, 0⟩
  | 7, 4 => ⟨35, 0⟩
  | 7, 5 => ⟨21, 0⟩
  | 7, 6 => ⟨7, 0⟩
  | 7, 7 => ⟨1, 0⟩
  | _, _ => 0

private def J2_10_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨1, 0⟩
  | 1, 0 => ⟨10, 0⟩
  | 1, 1 => ⟨10, 0⟩
  | 2, 0 => ⟨45, 0⟩
  | 2, 1 => ⟨90, 0⟩
  | 2, 2 => ⟨45, 0⟩
  | 3, 0 => ⟨120, 0⟩
  | 3, 1 => ⟨360, 0⟩
  | 3, 2 => ⟨360, 0⟩
  | 3, 3 => ⟨120, 0⟩
  | 4, 0 => ⟨210, 0⟩
  | 4, 1 => ⟨840, 0⟩
  | 4, 2 => ⟨1260, 0⟩
  | 4, 3 => ⟨840, 0⟩
  | 4, 4 => ⟨210, 0⟩
  | 5, 0 => ⟨252, 0⟩
  | 5, 1 => ⟨1260, 0⟩
  | 5, 2 => ⟨2520, 0⟩
  | 5, 3 => ⟨2520, 0⟩
  | 5, 4 => ⟨1260, 0⟩
  | 5, 5 => ⟨252, 0⟩
  | 6, 0 => ⟨210, 0⟩
  | 6, 1 => ⟨1260, 0⟩
  | 6, 2 => ⟨3150, 0⟩
  | 6, 3 => ⟨4200, 0⟩
  | 6, 4 => ⟨3150, 0⟩
  | 6, 5 => ⟨1260, 0⟩
  | 6, 6 => ⟨210, 0⟩
  | 7, 0 => ⟨120, 0⟩
  | 7, 1 => ⟨840, 0⟩
  | 7, 2 => ⟨2520, 0⟩
  | 7, 3 => ⟨4200, 0⟩
  | 7, 4 => ⟨4200, 0⟩
  | 7, 5 => ⟨2520, 0⟩
  | 7, 6 => ⟨840, 0⟩
  | 7, 7 => ⟨120, 0⟩
  | 8, 0 => ⟨45, 0⟩
  | 8, 1 => ⟨360, 0⟩
  | 8, 2 => ⟨1260, 0⟩
  | 8, 3 => ⟨2520, 0⟩
  | 8, 4 => ⟨3150, 0⟩
  | 8, 5 => ⟨2520, 0⟩
  | 8, 6 => ⟨1260, 0⟩
  | 8, 7 => ⟨360, 0⟩
  | 8, 8 => ⟨45, 0⟩
  | 9, 0 => ⟨10, 0⟩
  | 9, 1 => ⟨90, 0⟩
  | 9, 2 => ⟨360, 0⟩
  | 9, 3 => ⟨840, 0⟩
  | 9, 4 => ⟨1260, 0⟩
  | 9, 5 => ⟨1260, 0⟩
  | 9, 6 => ⟨840, 0⟩
  | 9, 7 => ⟨360, 0⟩
  | 9, 8 => ⟨90, 0⟩
  | 9, 9 => ⟨10, 0⟩
  | 10, 0 => ⟨1, 0⟩
  | 10, 1 => ⟨10, 0⟩
  | 10, 2 => ⟨45, 0⟩
  | 10, 3 => ⟨120, 0⟩
  | 10, 4 => ⟨210, 0⟩
  | 10, 5 => ⟨252, 0⟩
  | 10, 6 => ⟨210, 0⟩
  | 10, 7 => ⟨120, 0⟩
  | 10, 8 => ⟨45, 0⟩
  | 10, 9 => ⟨10, 0⟩
  | 10, 10 => ⟨1, 0⟩
  | _, _ => 0

private def J6_2_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨4900, 0⟩
  | 1, 0 => ⟨27300, -2100⟩
  | 1, 1 => ⟨27300, 2100⟩
  | 2, 0 => ⟨66450, -3750⟩
  | 2, 1 => ⟨149400, 0⟩
  | 2, 2 => ⟨66450, 3750⟩
  | 3, 0 => ⟨83600, 0⟩
  | 3, 1 => ⟨316200, -6600⟩
  | 3, 2 => ⟨316200, 6600⟩
  | 3, 3 => ⟨83600, 0⟩
  | 4, 0 => ⟨66450, 3750⟩
  | 4, 1 => ⟨316200, 6600⟩
  | 4, 2 => ⟨513000, 0⟩
  | 4, 3 => ⟨316200, -6600⟩
  | 4, 4 => ⟨66450, -3750⟩
  | 5, 0 => ⟨27300, 2100⟩
  | 5, 1 => ⟨149400, 0⟩
  | 5, 2 => ⟨316200, -6600⟩
  | 5, 3 => ⟨316200, 6600⟩
  | 5, 4 => ⟨149400, 0⟩
  | 5, 5 => ⟨27300, -2100⟩
  | 6, 0 => ⟨4900, 0⟩
  | 6, 1 => ⟨27300, -2100⟩
  | 6, 2 => ⟨66450, -3750⟩
  | 6, 3 => ⟨83600, 0⟩
  | 6, 4 => ⟨66450, 3750⟩
  | 6, 5 => ⟨27300, 2100⟩
  | 6, 6 => ⟨4900, 0⟩
  | _, _ => 0

private def J6_3_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨343000, 0⟩
  | 1, 0 => ⟨2866500, -220500⟩
  | 1, 1 => ⟨2866500, 220500⟩
  | 2, 0 => ⟨11088000, -1008000⟩
  | 2, 1 => ⟨23436000, 0⟩
  | 2, 2 => ⟨11088000, 1008000⟩
  | 3, 0 => ⟨24600000, -1728000⟩
  | 3, 1 => ⟨85122000, -2826000⟩
  | 3, 2 => ⟨85122000, 2826000⟩
  | 3, 3 => ⟨24600000, 1728000⟩
  | 4, 0 => ⟨35541000, -873000⟩
  | 4, 1 => ⟨172998000, -4770000⟩
  | 4, 2 => ⟨275724000, 0⟩
  | 4, 3 => ⟨172998000, 4770000⟩
  | 4, 4 => ⟨35541000, 873000⟩
  | 5, 0 => ⟨35541000, 873000⟩
  | 5, 1 => ⟨214866000, 0⟩
  | 5, 2 => ⟨479988000, -2628000⟩
  | 5, 3 => ⟨479988000, 2628000⟩
  | 5, 4 => ⟨214866000, 0⟩
  | 5, 5 => ⟨35541000, -873000⟩
  | 6, 0 => ⟨24600000, 1728000⟩
  | 6, 1 => ⟨172998000, 4770000⟩
  | 6, 2 => ⟨479988000, 2628000⟩
  | 6, 3 => ⟨661560000, 0⟩
  | 6, 4 => ⟨479988000, -2628000⟩
  | 6, 5 => ⟨172998000, -4770000⟩
  | 6, 6 => ⟨24600000, -1728000⟩
  | 7, 0 => ⟨11088000, 1008000⟩
  | 7, 1 => ⟨85122000, 2826000⟩
  | 7, 2 => ⟨275724000, 0⟩
  | 7, 3 => ⟨479988000, -2628000⟩
  | 7, 4 => ⟨479988000, 2628000⟩
  | 7, 5 => ⟨275724000, 0⟩
  | 7, 6 => ⟨85122000, -2826000⟩
  | 7, 7 => ⟨11088000, -1008000⟩
  | 8, 0 => ⟨2866500, 220500⟩
  | 8, 1 => ⟨23436000, 0⟩
  | 8, 2 => ⟨85122000, -2826000⟩
  | 8, 3 => ⟨172998000, -4770000⟩
  | 8, 4 => ⟨214866000, 0⟩
  | 8, 5 => ⟨172998000, 4770000⟩
  | 8, 6 => ⟨85122000, 2826000⟩
  | 8, 7 => ⟨23436000, 0⟩
  | 8, 8 => ⟨2866500, -220500⟩
  | 9, 0 => ⟨343000, 0⟩
  | 9, 1 => ⟨2866500, -220500⟩
  | 9, 2 => ⟨11088000, -1008000⟩
  | 9, 3 => ⟨24600000, -1728000⟩
  | 9, 4 => ⟨35541000, -873000⟩
  | 9, 5 => ⟨35541000, 873000⟩
  | 9, 6 => ⟨24600000, 1728000⟩
  | 9, 7 => ⟨11088000, 1008000⟩
  | 9, 8 => ⟨2866500, 220500⟩
  | 9, 9 => ⟨343000, 0⟩
  | _, _ => 0

private def J2_2_J6_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨70, 0⟩
  | 1, 0 => ⟨335, -15⟩
  | 1, 1 => ⟨335, 15⟩
  | 2, 0 => ⟨655, -15⟩
  | 2, 1 => ⟨1460, 0⟩
  | 2, 2 => ⟨655, 15⟩
  | 3, 0 => ⟨655, 15⟩
  | 3, 1 => ⟨2250, 0⟩
  | 3, 2 => ⟨2250, 0⟩
  | 3, 3 => ⟨655, -15⟩
  | 4, 0 => ⟨335, 15⟩
  | 4, 1 => ⟨1460, 0⟩
  | 4, 2 => ⟨2250, 0⟩
  | 4, 3 => ⟨1460, 0⟩
  | 4, 4 => ⟨335, -15⟩
  | 5, 0 => ⟨70, 0⟩
  | 5, 1 => ⟨335, -15⟩
  | 5, 2 => ⟨655, -15⟩
  | 5, 3 => ⟨655, 15⟩
  | 5, 4 => ⟨335, 15⟩
  | 5, 5 => ⟨70, 0⟩
  | _, _ => 0


private def V60_w3sq_raw_hom (n : ℕ) : Hom3Z5 := fun k i =>
  let coeff : ℤ := (Nat.choose (2 * n) (2 * k) * Nat.choose (2 * k) (2 * i) : ℕ)
  Z5.smul coeff ((List.finRange 60).foldl (fun acc idx =>
    let q := V60_Z5 idx
    acc + (q.c3 * q.c3) * (q.c0 * q.c0).pow i * (q.c1 * q.c1).pow (k - i) * (q.c2 * q.c2).pow (n - k)) 0)

private lemma T_mat_signFlip_row3 (b2 b3 : Bool) :
    let g := signFlip_pair false b2 b3
    (T_mat g.1 g.2 3 0 = 0 ∧ T_mat g.1 g.2 3 1 = 0 ∧ T_mat g.1 g.2 3 2 = 0 ∧
      (T_mat g.1 g.2 3 3 = 1 ∨ T_mat g.1 g.2 3 3 = -1)) := by
  have h59 : G120_C 59 = fun i => if i = 0 then 1 else 0 := G120_C_idx_1
  have h14 : G120_C 14 = fun i => if i = 1 then 1 else 0 := G120_C_idx_i
  have h1 : G120_C 1 = fun i => if i = 2 then 1 else 0 := G120_C_idx_j
  have h0 : G120_C 0 = fun i => if i = 3 then 1 else 0 := G120_C_idx_k
  cases b2 <;> cases b3 <;>
    (dsimp only [signFlip_pair]; unfold T_mat T_act;
     refine ⟨?_, ?_, ?_, ?_⟩ <;>
     simp [h59, h14, h1, h0, qmulC, qconjC, stdBasis])

private lemma evalHom3_V60_w3sq_raw (n : ℕ) (x : C3) :
    evalHom3 n (V60_w3sq_raw_hom n) (x 0 ^ 2) (x 1 ^ 2) (x 2 ^ 2) =
      (4 : ℂ) ^ (2 * n + 2) *
        ∑ idx : Fin 60, (qdotC (V60_C idx) (embed3 x)) ^ (2 * n) * V60_C idx 3 * V60_C idx 3 := by
  have hsf : ∀ b2 b3 : Bool,
      ∑ idx : Fin 60,
        (qdotC (V60_C idx) (embed3 (fun j => match j with
          | 0 => x 0 | 1 => if b2 then -x 1 else x 1 | 2 => if b3 then -x 2 else x 2))) ^ (2 * n)
        * V60_C idx 3 * V60_C idx 3 =
      ∑ idx : Fin 60, (qdotC (V60_C idx) (embed3 x)) ^ (2 * n) * V60_C idx 3 * V60_C idx 3 := by
    intro b2 b3
    have h := T_act_signFlip false b2 b3 x
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hdd := Pk_dd_even_T_act (n + 1) (by omega) (signFlip_pair false b2 b3).1 (signFlip_pair false b2 b3).2 (embed3 x) 3 3
    rw [h] at hdd
    obtain ⟨h30, h31, h32, h33⟩ := T_mat_signFlip_row3 b2 b3
    simp only [Fin.sum_univ_four, h30, h31, h32, zero_mul, mul_zero, zero_add, add_zero] at hdd
    have hsq : T_mat (signFlip_pair false b2 b3).1 (signFlip_pair false b2 b3).2 3 3 *
        T_mat (signFlip_pair false b2 b3).1 (signFlip_pair false b2 b3).2 3 3 = 1 := by
      rcases h33 with h1 | h1 <;> rw [h1] <;> norm_num
    have hdd' : Pk_dd (2 * (n + 1)) 3 3 (embed3 (fun j => match j with
        | 0 => x 0 | 1 => if b2 then -x 1 else x 1 | 2 => if b3 then -x 2 else x 2)) =
        Pk_dd (2 * (n + 1)) 3 3 (embed3 x) := by
      linear_combination hdd + Pk_dd (2 * (n + 1)) 3 3 (embed3 x) * hsq
    unfold Pk_dd at hdd'
    have hsub : 2 * (n + 1) - 2 = 2 * n := by omega
    rw [hsub] at hdd'
    have hne : (((2 * (n + 1)) * (2 * (n + 1) - 1) : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.mul_ne_zero (by omega) (by omega)
    exact mul_left_cancel₀ hne hdd'
  have hinv : (4 : ℂ) * ∑ idx : Fin 60, (qdotC (V60_C idx) (embed3 x)) ^ (2 * n) * V60_C idx 3 * V60_C idx 3 =
      ∑ idx : Fin 60, (V60_C idx 3 * V60_C idx 3) *
        ((V60_C idx 0 * x 0 + V60_C idx 1 * x 1 + V60_C idx 2 * x 2) ^ (2 * n)
         + (V60_C idx 0 * x 0 + V60_C idx 1 * x 1 - V60_C idx 2 * x 2) ^ (2 * n)
         + (V60_C idx 0 * x 0 - V60_C idx 1 * x 1 + V60_C idx 2 * x 2) ^ (2 * n)
         + (V60_C idx 0 * x 0 - V60_C idx 1 * x 1 - V60_C idx 2 * x 2) ^ (2 * n)) := by
    have hft := hsf false true; have htf := hsf true false; have htt := hsf true true
    simp only [Bool.false_eq_true, ↓reduceIte] at hft htf htt
    have hsum : (4 : ℂ) * ∑ idx : Fin 60, (qdotC (V60_C idx) (embed3 x)) ^ (2 * n) * V60_C idx 3 * V60_C idx 3 =
        (∑ idx : Fin 60, (qdotC (V60_C idx) (embed3 x)) ^ (2 * n) * V60_C idx 3 * V60_C idx 3)
        + (∑ idx : Fin 60, (qdotC (V60_C idx) (embed3 (fun j => match j with | 0 => x 0 | 1 => x 1 | 2 => -x 2))) ^ (2 * n) * V60_C idx 3 * V60_C idx 3)
        + (∑ idx : Fin 60, (qdotC (V60_C idx) (embed3 (fun j => match j with | 0 => x 0 | 1 => -x 1 | 2 => x 2))) ^ (2 * n) * V60_C idx 3 * V60_C idx 3)
        + (∑ idx : Fin 60, (qdotC (V60_C idx) (embed3 (fun j => match j with | 0 => x 0 | 1 => -x 1 | 2 => -x 2))) ^ (2 * n) * V60_C idx 3 * V60_C idx 3) := by
      rw [hft, htf, htt]; ring
    rw [hsum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx _ => by simp [qdotC_V60_embed3]; ring
  simp_rw [even_trinomial_sum] at hinv
  have hdiv : ∑ idx : Fin 60, (qdotC (V60_C idx) (embed3 x)) ^ (2 * n) * V60_C idx 3 * V60_C idx 3 =
      ∑ idx : Fin 60, ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
        ((Nat.choose (2 * n) (2 * k) * Nat.choose (2 * k) (2 * i) : ℕ) : ℂ) *
          (V60_C idx 3 * V60_C idx 3) *
          ((V60_C idx 0 * x 0) ^ 2) ^ i * ((V60_C idx 1 * x 1) ^ 2) ^ (k - i) * ((V60_C idx 2 * x 2) ^ 2) ^ (n - k) := by
    have h4 : ∑ idx : Fin 60, (V60_C idx 3 * V60_C idx 3) *
        (4 * ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
          ((Nat.choose (2 * n) (2 * k) * Nat.choose (2 * k) (2 * i) : ℕ) : ℂ) *
            ((V60_C idx 0 * x 0) ^ 2) ^ i * ((V60_C idx 1 * x 1) ^ 2) ^ (k - i) * ((V60_C idx 2 * x 2) ^ 2) ^ (n - k)) =
        4 * ∑ idx : Fin 60, ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
          ((Nat.choose (2 * n) (2 * k) * Nat.choose (2 * k) (2 * i) : ℕ) : ℂ) *
            (V60_C idx 3 * V60_C idx 3) *
            ((V60_C idx 0 * x 0) ^ 2) ^ i * ((V60_C idx 1 * x 1) ^ 2) ^ (k - i) * ((V60_C idx 2 * x 2) ^ 2) ^ (n - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h4] at hinv
    linear_combination hinv / 4
  rw [hdiv]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold evalHom3 V60_w3sq_raw_hom
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_range] at hk
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_range] at hi
  rw [Z5.toC_smul]
  have hfold : ∀ (l : List (Fin 60)) (init : Z5),
      (l.foldl (fun acc idx => acc +
        ((V60_Z5 idx).c3 * (V60_Z5 idx).c3) *
        ((V60_Z5 idx).c0 * (V60_Z5 idx).c0).pow i *
        ((V60_Z5 idx).c1 * (V60_Z5 idx).c1).pow (k - i) *
        ((V60_Z5 idx).c2 * (V60_Z5 idx).c2).pow (n - k)) init).toC =
      init.toC + (l.map (fun idx =>
        (((V60_Z5 idx).c3 * (V60_Z5 idx).c3) *
         ((V60_Z5 idx).c0 * (V60_Z5 idx).c0).pow i *
         ((V60_Z5 idx).c1 * (V60_Z5 idx).c1).pow (k - i) *
         ((V60_Z5 idx).c2 * (V60_Z5 idx).c2).pow (n - k)).toC)).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons hd tl ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Z5.toC_add]; ring
  rw [hfold, Z5.toC_zero, zero_add, ← Fin.sum_univ_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun idx _ => ?_
  simp only [Z5.toC_mul, Z5.toC_pow]
  have h0 : (V60_Z5 idx).c0.toC = 4 * V60_C idx 0 := by rw [V60_C, Q4Z5.toC4_eq]; simp [Q4Z5.coord]; ring
  have h1 : (V60_Z5 idx).c1.toC = 4 * V60_C idx 1 := by rw [V60_C, Q4Z5.toC4_eq]; simp [Q4Z5.coord]; ring
  have h2 : (V60_Z5 idx).c2.toC = 4 * V60_C idx 2 := by rw [V60_C, Q4Z5.toC4_eq]; simp [Q4Z5.coord]; ring
  have h3 : (V60_Z5 idx).c3.toC = 4 * V60_C idx 3 := by rw [V60_C, Q4Z5.toC4_eq]; simp [Q4Z5.coord]; ring
  rw [h0, h1, h2, h3]
  have hpow4 : (4 : ℂ) ^ (2 * n + 2) =
      (4 : ℂ) ^ 2 * ((4 : ℂ) ^ 2) ^ i * ((4 : ℂ) ^ 2) ^ (k - i) * ((4 : ℂ) ^ 2) ^ (n - k) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  rw [hpow4]; push_cast; ring

private def J2_8_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨1, 0⟩
  | 1, 0 => ⟨8, 0⟩
  | 1, 1 => ⟨8, 0⟩
  | 2, 0 => ⟨28, 0⟩
  | 2, 1 => ⟨56, 0⟩
  | 2, 2 => ⟨28, 0⟩
  | 3, 0 => ⟨56, 0⟩
  | 3, 1 => ⟨168, 0⟩
  | 3, 2 => ⟨168, 0⟩
  | 3, 3 => ⟨56, 0⟩
  | 4, 0 => ⟨70, 0⟩
  | 4, 1 => ⟨280, 0⟩
  | 4, 2 => ⟨420, 0⟩
  | 4, 3 => ⟨280, 0⟩
  | 4, 4 => ⟨70, 0⟩
  | 5, 0 => ⟨56, 0⟩
  | 5, 1 => ⟨280, 0⟩
  | 5, 2 => ⟨560, 0⟩
  | 5, 3 => ⟨560, 0⟩
  | 5, 4 => ⟨280, 0⟩
  | 5, 5 => ⟨56, 0⟩
  | 6, 0 => ⟨28, 0⟩
  | 6, 1 => ⟨168, 0⟩
  | 6, 2 => ⟨420, 0⟩
  | 6, 3 => ⟨560, 0⟩
  | 6, 4 => ⟨420, 0⟩
  | 6, 5 => ⟨168, 0⟩
  | 6, 6 => ⟨28, 0⟩
  | 7, 0 => ⟨8, 0⟩
  | 7, 1 => ⟨56, 0⟩
  | 7, 2 => ⟨168, 0⟩
  | 7, 3 => ⟨280, 0⟩
  | 7, 4 => ⟨280, 0⟩
  | 7, 5 => ⟨168, 0⟩
  | 7, 6 => ⟨56, 0⟩
  | 7, 7 => ⟨8, 0⟩
  | 8, 0 => ⟨1, 0⟩
  | 8, 1 => ⟨8, 0⟩
  | 8, 2 => ⟨28, 0⟩
  | 8, 3 => ⟨56, 0⟩
  | 8, 4 => ⟨70, 0⟩
  | 8, 5 => ⟨56, 0⟩
  | 8, 6 => ⟨28, 0⟩
  | 8, 7 => ⟨8, 0⟩
  | 8, 8 => ⟨1, 0⟩
  | _, _ => 0

private def J2_9_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨1, 0⟩
  | 1, 0 => ⟨9, 0⟩
  | 1, 1 => ⟨9, 0⟩
  | 2, 0 => ⟨36, 0⟩
  | 2, 1 => ⟨72, 0⟩
  | 2, 2 => ⟨36, 0⟩
  | 3, 0 => ⟨84, 0⟩
  | 3, 1 => ⟨252, 0⟩
  | 3, 2 => ⟨252, 0⟩
  | 3, 3 => ⟨84, 0⟩
  | 4, 0 => ⟨126, 0⟩
  | 4, 1 => ⟨504, 0⟩
  | 4, 2 => ⟨756, 0⟩
  | 4, 3 => ⟨504, 0⟩
  | 4, 4 => ⟨126, 0⟩
  | 5, 0 => ⟨126, 0⟩
  | 5, 1 => ⟨630, 0⟩
  | 5, 2 => ⟨1260, 0⟩
  | 5, 3 => ⟨1260, 0⟩
  | 5, 4 => ⟨630, 0⟩
  | 5, 5 => ⟨126, 0⟩
  | 6, 0 => ⟨84, 0⟩
  | 6, 1 => ⟨504, 0⟩
  | 6, 2 => ⟨1260, 0⟩
  | 6, 3 => ⟨1680, 0⟩
  | 6, 4 => ⟨1260, 0⟩
  | 6, 5 => ⟨504, 0⟩
  | 6, 6 => ⟨84, 0⟩
  | 7, 0 => ⟨36, 0⟩
  | 7, 1 => ⟨252, 0⟩
  | 7, 2 => ⟨756, 0⟩
  | 7, 3 => ⟨1260, 0⟩
  | 7, 4 => ⟨1260, 0⟩
  | 7, 5 => ⟨756, 0⟩
  | 7, 6 => ⟨252, 0⟩
  | 7, 7 => ⟨36, 0⟩
  | 8, 0 => ⟨9, 0⟩
  | 8, 1 => ⟨72, 0⟩
  | 8, 2 => ⟨252, 0⟩
  | 8, 3 => ⟨504, 0⟩
  | 8, 4 => ⟨630, 0⟩
  | 8, 5 => ⟨504, 0⟩
  | 8, 6 => ⟨252, 0⟩
  | 8, 7 => ⟨72, 0⟩
  | 8, 8 => ⟨9, 0⟩
  | 9, 0 => ⟨1, 0⟩
  | 9, 1 => ⟨9, 0⟩
  | 9, 2 => ⟨36, 0⟩
  | 9, 3 => ⟨84, 0⟩
  | 9, 4 => ⟨126, 0⟩
  | 9, 5 => ⟨126, 0⟩
  | 9, 6 => ⟨84, 0⟩
  | 9, 7 => ⟨36, 0⟩
  | 9, 8 => ⟨9, 0⟩
  | 9, 9 => ⟨1, 0⟩
  | _, _ => 0

private def J2_11_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨1, 0⟩
  | 1, 0 => ⟨11, 0⟩
  | 1, 1 => ⟨11, 0⟩
  | 2, 0 => ⟨55, 0⟩
  | 2, 1 => ⟨110, 0⟩
  | 2, 2 => ⟨55, 0⟩
  | 3, 0 => ⟨165, 0⟩
  | 3, 1 => ⟨495, 0⟩
  | 3, 2 => ⟨495, 0⟩
  | 3, 3 => ⟨165, 0⟩
  | 4, 0 => ⟨330, 0⟩
  | 4, 1 => ⟨1320, 0⟩
  | 4, 2 => ⟨1980, 0⟩
  | 4, 3 => ⟨1320, 0⟩
  | 4, 4 => ⟨330, 0⟩
  | 5, 0 => ⟨462, 0⟩
  | 5, 1 => ⟨2310, 0⟩
  | 5, 2 => ⟨4620, 0⟩
  | 5, 3 => ⟨4620, 0⟩
  | 5, 4 => ⟨2310, 0⟩
  | 5, 5 => ⟨462, 0⟩
  | 6, 0 => ⟨462, 0⟩
  | 6, 1 => ⟨2772, 0⟩
  | 6, 2 => ⟨6930, 0⟩
  | 6, 3 => ⟨9240, 0⟩
  | 6, 4 => ⟨6930, 0⟩
  | 6, 5 => ⟨2772, 0⟩
  | 6, 6 => ⟨462, 0⟩
  | 7, 0 => ⟨330, 0⟩
  | 7, 1 => ⟨2310, 0⟩
  | 7, 2 => ⟨6930, 0⟩
  | 7, 3 => ⟨11550, 0⟩
  | 7, 4 => ⟨11550, 0⟩
  | 7, 5 => ⟨6930, 0⟩
  | 7, 6 => ⟨2310, 0⟩
  | 7, 7 => ⟨330, 0⟩
  | 8, 0 => ⟨165, 0⟩
  | 8, 1 => ⟨1320, 0⟩
  | 8, 2 => ⟨4620, 0⟩
  | 8, 3 => ⟨9240, 0⟩
  | 8, 4 => ⟨11550, 0⟩
  | 8, 5 => ⟨9240, 0⟩
  | 8, 6 => ⟨4620, 0⟩
  | 8, 7 => ⟨1320, 0⟩
  | 8, 8 => ⟨165, 0⟩
  | 9, 0 => ⟨55, 0⟩
  | 9, 1 => ⟨495, 0⟩
  | 9, 2 => ⟨1980, 0⟩
  | 9, 3 => ⟨4620, 0⟩
  | 9, 4 => ⟨6930, 0⟩
  | 9, 5 => ⟨6930, 0⟩
  | 9, 6 => ⟨4620, 0⟩
  | 9, 7 => ⟨1980, 0⟩
  | 9, 8 => ⟨495, 0⟩
  | 9, 9 => ⟨55, 0⟩
  | 10, 0 => ⟨11, 0⟩
  | 10, 1 => ⟨110, 0⟩
  | 10, 2 => ⟨495, 0⟩
  | 10, 3 => ⟨1320, 0⟩
  | 10, 4 => ⟨2310, 0⟩
  | 10, 5 => ⟨2772, 0⟩
  | 10, 6 => ⟨2310, 0⟩
  | 10, 7 => ⟨1320, 0⟩
  | 10, 8 => ⟨495, 0⟩
  | 10, 9 => ⟨110, 0⟩
  | 10, 10 => ⟨11, 0⟩
  | 11, 0 => ⟨1, 0⟩
  | 11, 1 => ⟨11, 0⟩
  | 11, 2 => ⟨55, 0⟩
  | 11, 3 => ⟨165, 0⟩
  | 11, 4 => ⟨330, 0⟩
  | 11, 5 => ⟨462, 0⟩
  | 11, 6 => ⟨462, 0⟩
  | 11, 7 => ⟨330, 0⟩
  | 11, 8 => ⟨165, 0⟩
  | 11, 9 => ⟨55, 0⟩
  | 11, 10 => ⟨11, 0⟩
  | 11, 11 => ⟨1, 0⟩
  | _, _ => 0

private def J2_12_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨1, 0⟩
  | 1, 0 => ⟨12, 0⟩
  | 1, 1 => ⟨12, 0⟩
  | 2, 0 => ⟨66, 0⟩
  | 2, 1 => ⟨132, 0⟩
  | 2, 2 => ⟨66, 0⟩
  | 3, 0 => ⟨220, 0⟩
  | 3, 1 => ⟨660, 0⟩
  | 3, 2 => ⟨660, 0⟩
  | 3, 3 => ⟨220, 0⟩
  | 4, 0 => ⟨495, 0⟩
  | 4, 1 => ⟨1980, 0⟩
  | 4, 2 => ⟨2970, 0⟩
  | 4, 3 => ⟨1980, 0⟩
  | 4, 4 => ⟨495, 0⟩
  | 5, 0 => ⟨792, 0⟩
  | 5, 1 => ⟨3960, 0⟩
  | 5, 2 => ⟨7920, 0⟩
  | 5, 3 => ⟨7920, 0⟩
  | 5, 4 => ⟨3960, 0⟩
  | 5, 5 => ⟨792, 0⟩
  | 6, 0 => ⟨924, 0⟩
  | 6, 1 => ⟨5544, 0⟩
  | 6, 2 => ⟨13860, 0⟩
  | 6, 3 => ⟨18480, 0⟩
  | 6, 4 => ⟨13860, 0⟩
  | 6, 5 => ⟨5544, 0⟩
  | 6, 6 => ⟨924, 0⟩
  | 7, 0 => ⟨792, 0⟩
  | 7, 1 => ⟨5544, 0⟩
  | 7, 2 => ⟨16632, 0⟩
  | 7, 3 => ⟨27720, 0⟩
  | 7, 4 => ⟨27720, 0⟩
  | 7, 5 => ⟨16632, 0⟩
  | 7, 6 => ⟨5544, 0⟩
  | 7, 7 => ⟨792, 0⟩
  | 8, 0 => ⟨495, 0⟩
  | 8, 1 => ⟨3960, 0⟩
  | 8, 2 => ⟨13860, 0⟩
  | 8, 3 => ⟨27720, 0⟩
  | 8, 4 => ⟨34650, 0⟩
  | 8, 5 => ⟨27720, 0⟩
  | 8, 6 => ⟨13860, 0⟩
  | 8, 7 => ⟨3960, 0⟩
  | 8, 8 => ⟨495, 0⟩
  | 9, 0 => ⟨220, 0⟩
  | 9, 1 => ⟨1980, 0⟩
  | 9, 2 => ⟨7920, 0⟩
  | 9, 3 => ⟨18480, 0⟩
  | 9, 4 => ⟨27720, 0⟩
  | 9, 5 => ⟨27720, 0⟩
  | 9, 6 => ⟨18480, 0⟩
  | 9, 7 => ⟨7920, 0⟩
  | 9, 8 => ⟨1980, 0⟩
  | 9, 9 => ⟨220, 0⟩
  | 10, 0 => ⟨66, 0⟩
  | 10, 1 => ⟨660, 0⟩
  | 10, 2 => ⟨2970, 0⟩
  | 10, 3 => ⟨7920, 0⟩
  | 10, 4 => ⟨13860, 0⟩
  | 10, 5 => ⟨16632, 0⟩
  | 10, 6 => ⟨13860, 0⟩
  | 10, 7 => ⟨7920, 0⟩
  | 10, 8 => ⟨2970, 0⟩
  | 10, 9 => ⟨660, 0⟩
  | 10, 10 => ⟨66, 0⟩
  | 11, 0 => ⟨12, 0⟩
  | 11, 1 => ⟨132, 0⟩
  | 11, 2 => ⟨660, 0⟩
  | 11, 3 => ⟨1980, 0⟩
  | 11, 4 => ⟨3960, 0⟩
  | 11, 5 => ⟨5544, 0⟩
  | 11, 6 => ⟨5544, 0⟩
  | 11, 7 => ⟨3960, 0⟩
  | 11, 8 => ⟨1980, 0⟩
  | 11, 9 => ⟨660, 0⟩
  | 11, 10 => ⟨132, 0⟩
  | 11, 11 => ⟨12, 0⟩
  | 12, 0 => ⟨1, 0⟩
  | 12, 1 => ⟨12, 0⟩
  | 12, 2 => ⟨66, 0⟩
  | 12, 3 => ⟨220, 0⟩
  | 12, 4 => ⟨495, 0⟩
  | 12, 5 => ⟨792, 0⟩
  | 12, 6 => ⟨924, 0⟩
  | 12, 7 => ⟨792, 0⟩
  | 12, 8 => ⟨495, 0⟩
  | 12, 9 => ⟨220, 0⟩
  | 12, 10 => ⟨66, 0⟩
  | 12, 11 => ⟨12, 0⟩
  | 12, 12 => ⟨1, 0⟩
  | _, _ => 0

private def J2_14_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨1, 0⟩
  | 1, 0 => ⟨14, 0⟩
  | 1, 1 => ⟨14, 0⟩
  | 2, 0 => ⟨91, 0⟩
  | 2, 1 => ⟨182, 0⟩
  | 2, 2 => ⟨91, 0⟩
  | 3, 0 => ⟨364, 0⟩
  | 3, 1 => ⟨1092, 0⟩
  | 3, 2 => ⟨1092, 0⟩
  | 3, 3 => ⟨364, 0⟩
  | 4, 0 => ⟨1001, 0⟩
  | 4, 1 => ⟨4004, 0⟩
  | 4, 2 => ⟨6006, 0⟩
  | 4, 3 => ⟨4004, 0⟩
  | 4, 4 => ⟨1001, 0⟩
  | 5, 0 => ⟨2002, 0⟩
  | 5, 1 => ⟨10010, 0⟩
  | 5, 2 => ⟨20020, 0⟩
  | 5, 3 => ⟨20020, 0⟩
  | 5, 4 => ⟨10010, 0⟩
  | 5, 5 => ⟨2002, 0⟩
  | 6, 0 => ⟨3003, 0⟩
  | 6, 1 => ⟨18018, 0⟩
  | 6, 2 => ⟨45045, 0⟩
  | 6, 3 => ⟨60060, 0⟩
  | 6, 4 => ⟨45045, 0⟩
  | 6, 5 => ⟨18018, 0⟩
  | 6, 6 => ⟨3003, 0⟩
  | 7, 0 => ⟨3432, 0⟩
  | 7, 1 => ⟨24024, 0⟩
  | 7, 2 => ⟨72072, 0⟩
  | 7, 3 => ⟨120120, 0⟩
  | 7, 4 => ⟨120120, 0⟩
  | 7, 5 => ⟨72072, 0⟩
  | 7, 6 => ⟨24024, 0⟩
  | 7, 7 => ⟨3432, 0⟩
  | 8, 0 => ⟨3003, 0⟩
  | 8, 1 => ⟨24024, 0⟩
  | 8, 2 => ⟨84084, 0⟩
  | 8, 3 => ⟨168168, 0⟩
  | 8, 4 => ⟨210210, 0⟩
  | 8, 5 => ⟨168168, 0⟩
  | 8, 6 => ⟨84084, 0⟩
  | 8, 7 => ⟨24024, 0⟩
  | 8, 8 => ⟨3003, 0⟩
  | 9, 0 => ⟨2002, 0⟩
  | 9, 1 => ⟨18018, 0⟩
  | 9, 2 => ⟨72072, 0⟩
  | 9, 3 => ⟨168168, 0⟩
  | 9, 4 => ⟨252252, 0⟩
  | 9, 5 => ⟨252252, 0⟩
  | 9, 6 => ⟨168168, 0⟩
  | 9, 7 => ⟨72072, 0⟩
  | 9, 8 => ⟨18018, 0⟩
  | 9, 9 => ⟨2002, 0⟩
  | 10, 0 => ⟨1001, 0⟩
  | 10, 1 => ⟨10010, 0⟩
  | 10, 2 => ⟨45045, 0⟩
  | 10, 3 => ⟨120120, 0⟩
  | 10, 4 => ⟨210210, 0⟩
  | 10, 5 => ⟨252252, 0⟩
  | 10, 6 => ⟨210210, 0⟩
  | 10, 7 => ⟨120120, 0⟩
  | 10, 8 => ⟨45045, 0⟩
  | 10, 9 => ⟨10010, 0⟩
  | 10, 10 => ⟨1001, 0⟩
  | 11, 0 => ⟨364, 0⟩
  | 11, 1 => ⟨4004, 0⟩
  | 11, 2 => ⟨20020, 0⟩
  | 11, 3 => ⟨60060, 0⟩
  | 11, 4 => ⟨120120, 0⟩
  | 11, 5 => ⟨168168, 0⟩
  | 11, 6 => ⟨168168, 0⟩
  | 11, 7 => ⟨120120, 0⟩
  | 11, 8 => ⟨60060, 0⟩
  | 11, 9 => ⟨20020, 0⟩
  | 11, 10 => ⟨4004, 0⟩
  | 11, 11 => ⟨364, 0⟩
  | 12, 0 => ⟨91, 0⟩
  | 12, 1 => ⟨1092, 0⟩
  | 12, 2 => ⟨6006, 0⟩
  | 12, 3 => ⟨20020, 0⟩
  | 12, 4 => ⟨45045, 0⟩
  | 12, 5 => ⟨72072, 0⟩
  | 12, 6 => ⟨84084, 0⟩
  | 12, 7 => ⟨72072, 0⟩
  | 12, 8 => ⟨45045, 0⟩
  | 12, 9 => ⟨20020, 0⟩
  | 12, 10 => ⟨6006, 0⟩
  | 12, 11 => ⟨1092, 0⟩
  | 12, 12 => ⟨91, 0⟩
  | 13, 0 => ⟨14, 0⟩
  | 13, 1 => ⟨182, 0⟩
  | 13, 2 => ⟨1092, 0⟩
  | 13, 3 => ⟨4004, 0⟩
  | 13, 4 => ⟨10010, 0⟩
  | 13, 5 => ⟨18018, 0⟩
  | 13, 6 => ⟨24024, 0⟩
  | 13, 7 => ⟨24024, 0⟩
  | 13, 8 => ⟨18018, 0⟩
  | 13, 9 => ⟨10010, 0⟩
  | 13, 10 => ⟨4004, 0⟩
  | 13, 11 => ⟨1092, 0⟩
  | 13, 12 => ⟨182, 0⟩
  | 13, 13 => ⟨14, 0⟩
  | 14, 0 => ⟨1, 0⟩
  | 14, 1 => ⟨14, 0⟩
  | 14, 2 => ⟨91, 0⟩
  | 14, 3 => ⟨364, 0⟩
  | 14, 4 => ⟨1001, 0⟩
  | 14, 5 => ⟨2002, 0⟩
  | 14, 6 => ⟨3003, 0⟩
  | 14, 7 => ⟨3432, 0⟩
  | 14, 8 => ⟨3003, 0⟩
  | 14, 9 => ⟨2002, 0⟩
  | 14, 10 => ⟨1001, 0⟩
  | 14, 11 => ⟨364, 0⟩
  | 14, 12 => ⟨91, 0⟩
  | 14, 13 => ⟨14, 0⟩
  | 14, 14 => ⟨1, 0⟩
  | _, _ => 0

private def J2_15_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨1, 0⟩
  | 1, 0 => ⟨15, 0⟩
  | 1, 1 => ⟨15, 0⟩
  | 2, 0 => ⟨105, 0⟩
  | 2, 1 => ⟨210, 0⟩
  | 2, 2 => ⟨105, 0⟩
  | 3, 0 => ⟨455, 0⟩
  | 3, 1 => ⟨1365, 0⟩
  | 3, 2 => ⟨1365, 0⟩
  | 3, 3 => ⟨455, 0⟩
  | 4, 0 => ⟨1365, 0⟩
  | 4, 1 => ⟨5460, 0⟩
  | 4, 2 => ⟨8190, 0⟩
  | 4, 3 => ⟨5460, 0⟩
  | 4, 4 => ⟨1365, 0⟩
  | 5, 0 => ⟨3003, 0⟩
  | 5, 1 => ⟨15015, 0⟩
  | 5, 2 => ⟨30030, 0⟩
  | 5, 3 => ⟨30030, 0⟩
  | 5, 4 => ⟨15015, 0⟩
  | 5, 5 => ⟨3003, 0⟩
  | 6, 0 => ⟨5005, 0⟩
  | 6, 1 => ⟨30030, 0⟩
  | 6, 2 => ⟨75075, 0⟩
  | 6, 3 => ⟨100100, 0⟩
  | 6, 4 => ⟨75075, 0⟩
  | 6, 5 => ⟨30030, 0⟩
  | 6, 6 => ⟨5005, 0⟩
  | 7, 0 => ⟨6435, 0⟩
  | 7, 1 => ⟨45045, 0⟩
  | 7, 2 => ⟨135135, 0⟩
  | 7, 3 => ⟨225225, 0⟩
  | 7, 4 => ⟨225225, 0⟩
  | 7, 5 => ⟨135135, 0⟩
  | 7, 6 => ⟨45045, 0⟩
  | 7, 7 => ⟨6435, 0⟩
  | 8, 0 => ⟨6435, 0⟩
  | 8, 1 => ⟨51480, 0⟩
  | 8, 2 => ⟨180180, 0⟩
  | 8, 3 => ⟨360360, 0⟩
  | 8, 4 => ⟨450450, 0⟩
  | 8, 5 => ⟨360360, 0⟩
  | 8, 6 => ⟨180180, 0⟩
  | 8, 7 => ⟨51480, 0⟩
  | 8, 8 => ⟨6435, 0⟩
  | 9, 0 => ⟨5005, 0⟩
  | 9, 1 => ⟨45045, 0⟩
  | 9, 2 => ⟨180180, 0⟩
  | 9, 3 => ⟨420420, 0⟩
  | 9, 4 => ⟨630630, 0⟩
  | 9, 5 => ⟨630630, 0⟩
  | 9, 6 => ⟨420420, 0⟩
  | 9, 7 => ⟨180180, 0⟩
  | 9, 8 => ⟨45045, 0⟩
  | 9, 9 => ⟨5005, 0⟩
  | 10, 0 => ⟨3003, 0⟩
  | 10, 1 => ⟨30030, 0⟩
  | 10, 2 => ⟨135135, 0⟩
  | 10, 3 => ⟨360360, 0⟩
  | 10, 4 => ⟨630630, 0⟩
  | 10, 5 => ⟨756756, 0⟩
  | 10, 6 => ⟨630630, 0⟩
  | 10, 7 => ⟨360360, 0⟩
  | 10, 8 => ⟨135135, 0⟩
  | 10, 9 => ⟨30030, 0⟩
  | 10, 10 => ⟨3003, 0⟩
  | 11, 0 => ⟨1365, 0⟩
  | 11, 1 => ⟨15015, 0⟩
  | 11, 2 => ⟨75075, 0⟩
  | 11, 3 => ⟨225225, 0⟩
  | 11, 4 => ⟨450450, 0⟩
  | 11, 5 => ⟨630630, 0⟩
  | 11, 6 => ⟨630630, 0⟩
  | 11, 7 => ⟨450450, 0⟩
  | 11, 8 => ⟨225225, 0⟩
  | 11, 9 => ⟨75075, 0⟩
  | 11, 10 => ⟨15015, 0⟩
  | 11, 11 => ⟨1365, 0⟩
  | 12, 0 => ⟨455, 0⟩
  | 12, 1 => ⟨5460, 0⟩
  | 12, 2 => ⟨30030, 0⟩
  | 12, 3 => ⟨100100, 0⟩
  | 12, 4 => ⟨225225, 0⟩
  | 12, 5 => ⟨360360, 0⟩
  | 12, 6 => ⟨420420, 0⟩
  | 12, 7 => ⟨360360, 0⟩
  | 12, 8 => ⟨225225, 0⟩
  | 12, 9 => ⟨100100, 0⟩
  | 12, 10 => ⟨30030, 0⟩
  | 12, 11 => ⟨5460, 0⟩
  | 12, 12 => ⟨455, 0⟩
  | 13, 0 => ⟨105, 0⟩
  | 13, 1 => ⟨1365, 0⟩
  | 13, 2 => ⟨8190, 0⟩
  | 13, 3 => ⟨30030, 0⟩
  | 13, 4 => ⟨75075, 0⟩
  | 13, 5 => ⟨135135, 0⟩
  | 13, 6 => ⟨180180, 0⟩
  | 13, 7 => ⟨180180, 0⟩
  | 13, 8 => ⟨135135, 0⟩
  | 13, 9 => ⟨75075, 0⟩
  | 13, 10 => ⟨30030, 0⟩
  | 13, 11 => ⟨8190, 0⟩
  | 13, 12 => ⟨1365, 0⟩
  | 13, 13 => ⟨105, 0⟩
  | 14, 0 => ⟨15, 0⟩
  | 14, 1 => ⟨210, 0⟩
  | 14, 2 => ⟨1365, 0⟩
  | 14, 3 => ⟨5460, 0⟩
  | 14, 4 => ⟨15015, 0⟩
  | 14, 5 => ⟨30030, 0⟩
  | 14, 6 => ⟨45045, 0⟩
  | 14, 7 => ⟨51480, 0⟩
  | 14, 8 => ⟨45045, 0⟩
  | 14, 9 => ⟨30030, 0⟩
  | 14, 10 => ⟨15015, 0⟩
  | 14, 11 => ⟨5460, 0⟩
  | 14, 12 => ⟨1365, 0⟩
  | 14, 13 => ⟨210, 0⟩
  | 14, 14 => ⟨15, 0⟩
  | 15, 0 => ⟨1, 0⟩
  | 15, 1 => ⟨15, 0⟩
  | 15, 2 => ⟨105, 0⟩
  | 15, 3 => ⟨455, 0⟩
  | 15, 4 => ⟨1365, 0⟩
  | 15, 5 => ⟨3003, 0⟩
  | 15, 6 => ⟨5005, 0⟩
  | 15, 7 => ⟨6435, 0⟩
  | 15, 8 => ⟨6435, 0⟩
  | 15, 9 => ⟨5005, 0⟩
  | 15, 10 => ⟨3003, 0⟩
  | 15, 11 => ⟨1365, 0⟩
  | 15, 12 => ⟨455, 0⟩
  | 15, 13 => ⟨105, 0⟩
  | 15, 14 => ⟨15, 0⟩
  | 15, 15 => ⟨1, 0⟩
  | _, _ => 0

private def J6_4_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨24010000, 0⟩
  | 1, 0 => ⟨267540000, -20580000⟩
  | 1, 1 => ⟨267540000, 20580000⟩
  | 2, 0 => ⟨1418550000, -151410000⟩
  | 2, 1 => ⟨2910600000, 0⟩
  | 2, 2 => ⟨1418550000, 151410000⟩
  | 3, 0 => ⟨4526200000, -483840000⟩
  | 3, 1 => ⟨14805420000, -617820000⟩
  | 3, 2 => ⟨14805420000, 617820000⟩
  | 3, 3 => ⟨4526200000, 483840000⟩
  | 4, 0 => ⟨9701685000, -812745000⟩
  | 4, 1 => ⟨44921700000, -2393100000⟩
  | 4, 2 => ⟨70290180000, 0⟩
  | 4, 3 => ⟨44921700000, 2393100000⟩
  | 4, 4 => ⟨9701685000, 812745000⟩
  | 5, 0 => ⟨14927400000, -680760000⟩
  | 5, 1 => ⟨89547120000, -3732480000⟩
  | 5, 2 => ⟨195878160000, -3370320000⟩
  | 5, 3 => ⟨195878160000, 3370320000⟩
  | 5, 4 => ⟨89547120000, 3732480000⟩
  | 5, 5 => ⟨14927400000, 680760000⟩
  | 6, 0 => ⟨17174040000, 0⟩
  | 6, 1 => ⟨124458840000, -1896120000⟩
  | 6, 2 => ⟨350910540000, -5046660000⟩
  | 6, 3 => ⟨486403680000, 0⟩
  | 6, 4 => ⟨350910540000, 5046660000⟩
  | 6, 5 => ⟨124458840000, 1896120000⟩
  | 6, 6 => ⟨17174040000, 0⟩
  | 7, 0 => ⟨14927400000, 680760000⟩
  | 7, 1 => ⟨124458840000, 1896120000⟩
  | 7, 2 => ⟨423344880000, 0⟩
  | 7, 3 => ⟨753026040000, -1523160000⟩
  | 7, 4 => ⟨753026040000, 1523160000⟩
  | 7, 5 => ⟨423344880000, 0⟩
  | 7, 6 => ⟨124458840000, -1896120000⟩
  | 7, 7 => ⟨14927400000, -680760000⟩
  | 8, 0 => ⟨9701685000, 812745000⟩
  | 8, 1 => ⟨89547120000, 3732480000⟩
  | 8, 2 => ⟨350910540000, 5046660000⟩
  | 8, 3 => ⟨753026040000, 1523160000⟩
  | 8, 4 => ⟨962767620000, 0⟩
  | 8, 5 => ⟨753026040000, -1523160000⟩
  | 8, 6 => ⟨350910540000, -5046660000⟩
  | 8, 7 => ⟨89547120000, -3732480000⟩
  | 8, 8 => ⟨9701685000, -812745000⟩
  | 9, 0 => ⟨4526200000, 483840000⟩
  | 9, 1 => ⟨44921700000, 2393100000⟩
  | 9, 2 => ⟨195878160000, 3370320000⟩
  | 9, 3 => ⟨486403680000, 0⟩
  | 9, 4 => ⟨753026040000, -1523160000⟩
  | 9, 5 => ⟨753026040000, 1523160000⟩
  | 9, 6 => ⟨486403680000, 0⟩
  | 9, 7 => ⟨195878160000, -3370320000⟩
  | 9, 8 => ⟨44921700000, -2393100000⟩
  | 9, 9 => ⟨4526200000, -483840000⟩
  | 10, 0 => ⟨1418550000, 151410000⟩
  | 10, 1 => ⟨14805420000, 617820000⟩
  | 10, 2 => ⟨70290180000, 0⟩
  | 10, 3 => ⟨195878160000, -3370320000⟩
  | 10, 4 => ⟨350910540000, -5046660000⟩
  | 10, 5 => ⟨423344880000, 0⟩
  | 10, 6 => ⟨350910540000, 5046660000⟩
  | 10, 7 => ⟨195878160000, 3370320000⟩
  | 10, 8 => ⟨70290180000, 0⟩
  | 10, 9 => ⟨14805420000, -617820000⟩
  | 10, 10 => ⟨1418550000, -151410000⟩
  | 11, 0 => ⟨267540000, 20580000⟩
  | 11, 1 => ⟨2910600000, 0⟩
  | 11, 2 => ⟨14805420000, -617820000⟩
  | 11, 3 => ⟨44921700000, -2393100000⟩
  | 11, 4 => ⟨89547120000, -3732480000⟩
  | 11, 5 => ⟨124458840000, -1896120000⟩
  | 11, 6 => ⟨124458840000, 1896120000⟩
  | 11, 7 => ⟨89547120000, 3732480000⟩
  | 11, 8 => ⟨44921700000, 2393100000⟩
  | 11, 9 => ⟨14805420000, 617820000⟩
  | 11, 10 => ⟨2910600000, 0⟩
  | 11, 11 => ⟨267540000, -20580000⟩
  | 12, 0 => ⟨24010000, 0⟩
  | 12, 1 => ⟨267540000, -20580000⟩
  | 12, 2 => ⟨1418550000, -151410000⟩
  | 12, 3 => ⟨4526200000, -483840000⟩
  | 12, 4 => ⟨9701685000, -812745000⟩
  | 12, 5 => ⟨14927400000, -680760000⟩
  | 12, 6 => ⟨17174040000, 0⟩
  | 12, 7 => ⟨14927400000, 680760000⟩
  | 12, 8 => ⟨9701685000, 812745000⟩
  | 12, 9 => ⟨4526200000, 483840000⟩
  | 12, 10 => ⟨1418550000, 151410000⟩
  | 12, 11 => ⟨267540000, 20580000⟩
  | 12, 12 => ⟨24010000, 0⟩
  | _, _ => 0

private def J6_5_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨1680700000, 0⟩
  | 1, 0 => ⟨23409750000, -1800750000⟩
  | 1, 1 => ⟨23409750000, 1800750000⟩
  | 2, 0 => ⟨157694250000, -18264750000⟩
  | 2, 1 => ⟨317961000000, 0⟩
  | 2, 2 => ⟨157694250000, 18264750000⟩
  | 3, 0 => ⟨657114500000, -84672000000⟩
  | 3, 1 => ⟨2072075250000, -98600250000⟩
  | 3, 2 => ⟨2072075250000, 98600250000⟩
  | 3, 3 => ⟨657114500000, 84672000000⟩
  | 4, 0 => ⟨1882004250000, -228821250000⟩
  | 4, 1 => ⟨8330259000000, -581217000000⟩
  | 4, 2 => ⟨12850677000000, 0⟩
  | 4, 3 => ⟨8330259000000, 581217000000⟩
  | 4, 4 => ⟨1882004250000, 228821250000⟩
  | 5, 0 => ⟨3943321950000, -388718250000⟩
  | 5, 1 => ⟨22814968500000, -1625184000000⟩
  | 5, 2 => ⟨48777649500000, -1277719500000⟩
  | 5, 3 => ⟨48777649500000, 1277719500000⟩
  | 5, 4 => ⟨22814968500000, 1625184000000⟩
  | 5, 5 => ⟨3943321950000, 388718250000⟩
  | 6, 0 => ⟨6311789500000, -403488000000⟩
  | 6, 1 => ⟨45087964500000, -2549806500000⟩
  | 6, 2 => ⟨124927686750000, -4200974250000⟩
  | 6, 3 => ⟨172085426000000, 0⟩
  | 6, 4 => ⟨124927686750000, 4200974250000⟩
  | 6, 5 => ⟨45087964500000, 2549806500000⟩
  | 6, 6 => ⟨6311789500000, 403488000000⟩
  | 7, 0 => ⟨7932759750000, -175686750000⟩
  | 7, 1 => ⟨66812591250000, -2070051750000⟩
  | 7, 2 => ⟨227518672500000, -5995296000000⟩
  | 7, 3 => ⟨403684913250000, -4155302250000⟩
  | 7, 4 => ⟨403684913250000, 4155302250000⟩
  | 7, 5 => ⟨227518672500000, 5995296000000⟩
  | 7, 6 => ⟨66812591250000, 2070051750000⟩
  | 7, 7 => ⟨7932759750000, 175686750000⟩
  | 8, 0 => ⟨7932759750000, 175686750000⟩
  | 8, 1 => ⟨75988908000000, 0⟩
  | 8, 2 => ⟨304446321000000, -2978037000000⟩
  | 8, 3 => ⟨661357638000000, -5593122000000⟩
  | 8, 4 => ⟨849539043000000, 0⟩
  | 8, 5 => ⟨661357638000000, 5593122000000⟩
  | 8, 6 => ⟨304446321000000, 2978037000000⟩
  | 8, 7 => ⟨75988908000000, 0⟩
  | 8, 8 => ⟨7932759750000, -175686750000⟩
  | 9, 0 => ⟨6311789500000, 403488000000⟩
  | 9, 1 => ⟨66812591250000, 2070051750000⟩
  | 9, 2 => ⟨304446321000000, 2978037000000⟩
  | 9, 3 => ⟨777223254000000, 0⟩
  | 9, 4 => ⟨1219720081500000, -1331959500000⟩
  | 9, 5 => ⟨1219720081500000, 1331959500000⟩
  | 9, 6 => ⟨777223254000000, 0⟩
  | 9, 7 => ⟨304446321000000, -2978037000000⟩
  | 9, 8 => ⟨66812591250000, -2070051750000⟩
  | 9, 9 => ⟨6311789500000, -403488000000⟩
  | 10, 0 => ⟨3943321950000, 388718250000⟩
  | 10, 1 => ⟨45087964500000, 2549806500000⟩
  | 10, 2 => ⟨227518672500000, 5995296000000⟩
  | 10, 3 => ⟨661357638000000, 5593122000000⟩
  | 10, 4 => ⟨1219720081500000, 1331959500000⟩
  | 10, 5 => ⟨1489151984400000, 0⟩
  | 10, 6 => ⟨1219720081500000, -1331959500000⟩
  | 10, 7 => ⟨661357638000000, -5593122000000⟩
  | 10, 8 => ⟨227518672500000, -5995296000000⟩
  | 10, 9 => ⟨45087964500000, -2549806500000⟩
  | 10, 10 => ⟨3943321950000, -388718250000⟩
  | 11, 0 => ⟨1882004250000, 228821250000⟩
  | 11, 1 => ⟨22814968500000, 1625184000000⟩
  | 11, 2 => ⟨124927686750000, 4200974250000⟩
  | 11, 3 => ⟨403684913250000, 4155302250000⟩
  | 11, 4 => ⟨849539043000000, 0⟩
  | 11, 5 => ⟨1219720081500000, -1331959500000⟩
  | 11, 6 => ⟨1219720081500000, 1331959500000⟩
  | 11, 7 => ⟨849539043000000, 0⟩
  | 11, 8 => ⟨403684913250000, -4155302250000⟩
  | 11, 9 => ⟨124927686750000, -4200974250000⟩
  | 11, 10 => ⟨22814968500000, -1625184000000⟩
  | 11, 11 => ⟨1882004250000, -228821250000⟩
  | 12, 0 => ⟨657114500000, 84672000000⟩
  | 12, 1 => ⟨8330259000000, 581217000000⟩
  | 12, 2 => ⟨48777649500000, 1277719500000⟩
  | 12, 3 => ⟨172085426000000, 0⟩
  | 12, 4 => ⟨403684913250000, -4155302250000⟩
  | 12, 5 => ⟨661357638000000, -5593122000000⟩
  | 12, 6 => ⟨777223254000000, 0⟩
  | 12, 7 => ⟨661357638000000, 5593122000000⟩
  | 12, 8 => ⟨403684913250000, 4155302250000⟩
  | 12, 9 => ⟨172085426000000, 0⟩
  | 12, 10 => ⟨48777649500000, -1277719500000⟩
  | 12, 11 => ⟨8330259000000, -581217000000⟩
  | 12, 12 => ⟨657114500000, -84672000000⟩
  | 13, 0 => ⟨157694250000, 18264750000⟩
  | 13, 1 => ⟨2072075250000, 98600250000⟩
  | 13, 2 => ⟨12850677000000, 0⟩
  | 13, 3 => ⟨48777649500000, -1277719500000⟩
  | 13, 4 => ⟨124927686750000, -4200974250000⟩
  | 13, 5 => ⟨227518672500000, -5995296000000⟩
  | 13, 6 => ⟨304446321000000, -2978037000000⟩
  | 13, 7 => ⟨304446321000000, 2978037000000⟩
  | 13, 8 => ⟨227518672500000, 5995296000000⟩
  | 13, 9 => ⟨124927686750000, 4200974250000⟩
  | 13, 10 => ⟨48777649500000, 1277719500000⟩
  | 13, 11 => ⟨12850677000000, 0⟩
  | 13, 12 => ⟨2072075250000, -98600250000⟩
  | 13, 13 => ⟨157694250000, -18264750000⟩
  | 14, 0 => ⟨23409750000, 1800750000⟩
  | 14, 1 => ⟨317961000000, 0⟩
  | 14, 2 => ⟨2072075250000, -98600250000⟩
  | 14, 3 => ⟨8330259000000, -581217000000⟩
  | 14, 4 => ⟨22814968500000, -1625184000000⟩
  | 14, 5 => ⟨45087964500000, -2549806500000⟩
  | 14, 6 => ⟨66812591250000, -2070051750000⟩
  | 14, 7 => ⟨75988908000000, 0⟩
  | 14, 8 => ⟨66812591250000, 2070051750000⟩
  | 14, 9 => ⟨45087964500000, 2549806500000⟩
  | 14, 10 => ⟨22814968500000, 1625184000000⟩
  | 14, 11 => ⟨8330259000000, 581217000000⟩
  | 14, 12 => ⟨2072075250000, 98600250000⟩
  | 14, 13 => ⟨317961000000, 0⟩
  | 14, 14 => ⟨23409750000, -1800750000⟩
  | 15, 0 => ⟨1680700000, 0⟩
  | 15, 1 => ⟨23409750000, -1800750000⟩
  | 15, 2 => ⟨157694250000, -18264750000⟩
  | 15, 3 => ⟨657114500000, -84672000000⟩
  | 15, 4 => ⟨1882004250000, -228821250000⟩
  | 15, 5 => ⟨3943321950000, -388718250000⟩
  | 15, 6 => ⟨6311789500000, -403488000000⟩
  | 15, 7 => ⟨7932759750000, -175686750000⟩
  | 15, 8 => ⟨7932759750000, 175686750000⟩
  | 15, 9 => ⟨6311789500000, 403488000000⟩
  | 15, 10 => ⟨3943321950000, 388718250000⟩
  | 15, 11 => ⟨1882004250000, 228821250000⟩
  | 15, 12 => ⟨657114500000, 84672000000⟩
  | 15, 13 => ⟨157694250000, 18264750000⟩
  | 15, 14 => ⟨23409750000, 1800750000⟩
  | 15, 15 => ⟨1680700000, 0⟩
  | _, _ => 0

private def J10_2_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨36100, 0⟩
  | 1, 0 => ⟨290700, -51300⟩
  | 1, 1 => ⟨290700, 51300⟩
  | 2, 0 => ⟨1234950, -286350⟩
  | 2, 1 => ⟨2903400, 0⟩
  | 2, 2 => ⟨1234950, 286350⟩
  | 3, 0 => ⟨3091200, -638400⟩
  | 3, 1 => ⟨12070800, -1285200⟩
  | 3, 2 => ⟨12070800, 1285200⟩
  | 3, 3 => ⟨3091200, 638400⟩
  | 4, 0 => ⟨4637700, -641700⟩
  | 4, 1 => ⟨28904400, -3099600⟩
  | 4, 2 => ⟨50954400, 0⟩
  | 4, 3 => ⟨28904400, 3099600⟩
  | 4, 4 => ⟨4637700, 641700⟩
  | 5, 0 => ⟨4941200, 0⟩
  | 5, 1 => ⟨42694200, -1528200⟩
  | 5, 2 => ⟨104697600, -1831200⟩
  | 5, 3 => ⟨104697600, 1831200⟩
  | 5, 4 => ⟨42694200, 1528200⟩
  | 5, 5 => ⟨4941200, 0⟩
  | 6, 0 => ⟨4637700, 641700⟩
  | 6, 1 => ⟨42694200, 1528200⟩
  | 6, 2 => ⟨133590600, 0⟩
  | 6, 3 => ⟨180331200, 0⟩
  | 6, 4 => ⟨133590600, 0⟩
  | 6, 5 => ⟨42694200, -1528200⟩
  | 6, 6 => ⟨4637700, -641700⟩
  | 7, 0 => ⟨3091200, 638400⟩
  | 7, 1 => ⟨28904400, 3099600⟩
  | 7, 2 => ⟨104697600, 1831200⟩
  | 7, 3 => ⟨180331200, 0⟩
  | 7, 4 => ⟨180331200, 0⟩
  | 7, 5 => ⟨104697600, -1831200⟩
  | 7, 6 => ⟨28904400, -3099600⟩
  | 7, 7 => ⟨3091200, -638400⟩
  | 8, 0 => ⟨1234950, 286350⟩
  | 8, 1 => ⟨12070800, 1285200⟩
  | 8, 2 => ⟨50954400, 0⟩
  | 8, 3 => ⟨104697600, -1831200⟩
  | 8, 4 => ⟨133590600, 0⟩
  | 8, 5 => ⟨104697600, 1831200⟩
  | 8, 6 => ⟨50954400, 0⟩
  | 8, 7 => ⟨12070800, -1285200⟩
  | 8, 8 => ⟨1234950, -286350⟩
  | 9, 0 => ⟨290700, 51300⟩
  | 9, 1 => ⟨2903400, 0⟩
  | 9, 2 => ⟨12070800, -1285200⟩
  | 9, 3 => ⟨28904400, -3099600⟩
  | 9, 4 => ⟨42694200, -1528200⟩
  | 9, 5 => ⟨42694200, 1528200⟩
  | 9, 6 => ⟨28904400, 3099600⟩
  | 9, 7 => ⟨12070800, 1285200⟩
  | 9, 8 => ⟨2903400, 0⟩
  | 9, 9 => ⟨290700, -51300⟩
  | 10, 0 => ⟨36100, 0⟩
  | 10, 1 => ⟨290700, -51300⟩
  | 10, 2 => ⟨1234950, -286350⟩
  | 10, 3 => ⟨3091200, -638400⟩
  | 10, 4 => ⟨4637700, -641700⟩
  | 10, 5 => ⟨4941200, 0⟩
  | 10, 6 => ⟨4637700, 641700⟩
  | 10, 7 => ⟨3091200, 638400⟩
  | 10, 8 => ⟨1234950, 286350⟩
  | 10, 9 => ⟨290700, 51300⟩
  | 10, 10 => ⟨36100, 0⟩
  | _, _ => 0

private def J10_3_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨6859000, 0⟩
  | 1, 0 => ⟨82849500, -14620500⟩
  | 1, 1 => ⟨82849500, 14620500⟩
  | 2, 0 => ⟨544720500, -140476500⟩
  | 2, 1 => ⟨1109106000, 0⟩
  | 2, 2 => ⟨544720500, 140476500⟩
  | 3, 0 => ⟨2259612000, -635949000⟩
  | 3, 1 => ⟨7332025500, -932674500⟩
  | 3, 2 => ⟨7332025500, 932674500⟩
  | 3, 3 => ⟨2259612000, 635949000⟩
  | 4, 0 => ⟨6193975500, -1717375500⟩
  | 4, 1 => ⟨30514050000, -5512374000⟩
  | 4, 2 => ⟨47967444000, 0⟩
  | 4, 3 => ⟨30514050000, 5512374000⟩
  | 4, 4 => ⟨6193975500, 1717375500⟩
  | 5, 0 => ⟨11843526000, -2866185000⟩
  | 5, 1 => ⟨83901811500, -15449332500⟩
  | 5, 2 => ⟨191534742000, -14304150000⟩
  | 5, 3 => ⟨191534742000, 14304150000⟩
  | 5, 4 => ⟨83901811500, 15449332500⟩
  | 5, 5 => ⟨11843526000, 2866185000⟩
  | 6, 0 => ⟨16832812500, -2813737500⟩
  | 6, 1 => ⟨159329241000, -24332157000⟩
  | 6, 2 => ⟨503900676000, -46481445000⟩
  | 6, 3 => ⟨721265580000, 0⟩
  | 6, 4 => ⟨503900676000, 46481445000⟩
  | 6, 5 => ⟨159329241000, 24332157000⟩
  | 6, 6 => ⟨16832812500, 2813737500⟩
  | 7, 0 => ⟨19277707500, -1146397500⟩
  | 7, 1 => ⟨224459451000, -19587096000⟩
  | 7, 2 => ⟨915255562500, -63871033500⟩
  | 7, 3 => ⟨1733365642500, -43583062500⟩
  | 7, 4 => ⟨1733365642500, 43583062500⟩
  | 7, 5 => ⟨915255562500, 63871033500⟩
  | 7, 6 => ⟨224459451000, 19587096000⟩
  | 7, 7 => ⟨19277707500, 1146397500⟩
  | 8, 0 => ⟨19277707500, 1146397500⟩
  | 8, 1 => ⟨250406856000, 0⟩
  | 8, 2 => ⟨1215362232000, -31969728000⟩
  | 8, 3 => ⟨2851991604000, -55065276000⟩
  | 8, 4 => ⟨3707822466000, 0⟩
  | 8, 5 => ⟨2851991604000, 55065276000⟩
  | 8, 6 => ⟨1215362232000, 31969728000⟩
  | 8, 7 => ⟨250406856000, 0⟩
  | 8, 8 => ⟨19277707500, -1146397500⟩
  | 9, 0 => ⟨16832812500, 2813737500⟩
  | 9, 1 => ⟨224459451000, 19587096000⟩
  | 9, 2 => ⟨1215362232000, 31969728000⟩
  | 9, 3 => ⟨3345375600000, 0⟩
  | 9, 4 => ⟨5332267557000, -11652687000⟩
  | 9, 5 => ⟨5332267557000, 11652687000⟩
  | 9, 6 => ⟨3345375600000, 0⟩
  | 9, 7 => ⟨1215362232000, -31969728000⟩
  | 9, 8 => ⟨224459451000, -19587096000⟩
  | 9, 9 => ⟨16832812500, -2813737500⟩
  | 10, 0 => ⟨11843526000, 2866185000⟩
  | 10, 1 => ⟨159329241000, 24332157000⟩
  | 10, 2 => ⟨915255562500, 63871033500⟩
  | 10, 3 => ⟨2851991604000, 55065276000⟩
  | 10, 4 => ⟨5332267557000, 11652687000⟩
  | 10, 5 => ⟨6532639476000, 0⟩
  | 10, 6 => ⟨5332267557000, -11652687000⟩
  | 10, 7 => ⟨2851991604000, -55065276000⟩
  | 10, 8 => ⟨915255562500, -63871033500⟩
  | 10, 9 => ⟨159329241000, -24332157000⟩
  | 10, 10 => ⟨11843526000, -2866185000⟩
  | 11, 0 => ⟨6193975500, 1717375500⟩
  | 11, 1 => ⟨83901811500, 15449332500⟩
  | 11, 2 => ⟨503900676000, 46481445000⟩
  | 11, 3 => ⟨1733365642500, 43583062500⟩
  | 11, 4 => ⟨3707822466000, 0⟩
  | 11, 5 => ⟨5332267557000, -11652687000⟩
  | 11, 6 => ⟨5332267557000, 11652687000⟩
  | 11, 7 => ⟨3707822466000, 0⟩
  | 11, 8 => ⟨1733365642500, -43583062500⟩
  | 11, 9 => ⟨503900676000, -46481445000⟩
  | 11, 10 => ⟨83901811500, -15449332500⟩
  | 11, 11 => ⟨6193975500, -1717375500⟩
  | 12, 0 => ⟨2259612000, 635949000⟩
  | 12, 1 => ⟨30514050000, 5512374000⟩
  | 12, 2 => ⟨191534742000, 14304150000⟩
  | 12, 3 => ⟨721265580000, 0⟩
  | 12, 4 => ⟨1733365642500, -43583062500⟩
  | 12, 5 => ⟨2851991604000, -55065276000⟩
  | 12, 6 => ⟨3345375600000, 0⟩
  | 12, 7 => ⟨2851991604000, 55065276000⟩
  | 12, 8 => ⟨1733365642500, 43583062500⟩
  | 12, 9 => ⟨721265580000, 0⟩
  | 12, 10 => ⟨191534742000, -14304150000⟩
  | 12, 11 => ⟨30514050000, -5512374000⟩
  | 12, 12 => ⟨2259612000, -635949000⟩
  | 13, 0 => ⟨544720500, 140476500⟩
  | 13, 1 => ⟨7332025500, 932674500⟩
  | 13, 2 => ⟨47967444000, 0⟩
  | 13, 3 => ⟨191534742000, -14304150000⟩
  | 13, 4 => ⟨503900676000, -46481445000⟩
  | 13, 5 => ⟨915255562500, -63871033500⟩
  | 13, 6 => ⟨1215362232000, -31969728000⟩
  | 13, 7 => ⟨1215362232000, 31969728000⟩
  | 13, 8 => ⟨915255562500, 63871033500⟩
  | 13, 9 => ⟨503900676000, 46481445000⟩
  | 13, 10 => ⟨191534742000, 14304150000⟩
  | 13, 11 => ⟨47967444000, 0⟩
  | 13, 12 => ⟨7332025500, -932674500⟩
  | 13, 13 => ⟨544720500, -140476500⟩
  | 14, 0 => ⟨82849500, 14620500⟩
  | 14, 1 => ⟨1109106000, 0⟩
  | 14, 2 => ⟨7332025500, -932674500⟩
  | 14, 3 => ⟨30514050000, -5512374000⟩
  | 14, 4 => ⟨83901811500, -15449332500⟩
  | 14, 5 => ⟨159329241000, -24332157000⟩
  | 14, 6 => ⟨224459451000, -19587096000⟩
  | 14, 7 => ⟨250406856000, 0⟩
  | 14, 8 => ⟨224459451000, 19587096000⟩
  | 14, 9 => ⟨159329241000, 24332157000⟩
  | 14, 10 => ⟨83901811500, 15449332500⟩
  | 14, 11 => ⟨30514050000, 5512374000⟩
  | 14, 12 => ⟨7332025500, 932674500⟩
  | 14, 13 => ⟨1109106000, 0⟩
  | 14, 14 => ⟨82849500, -14620500⟩
  | 15, 0 => ⟨6859000, 0⟩
  | 15, 1 => ⟨82849500, -14620500⟩
  | 15, 2 => ⟨544720500, -140476500⟩
  | 15, 3 => ⟨2259612000, -635949000⟩
  | 15, 4 => ⟨6193975500, -1717375500⟩
  | 15, 5 => ⟨11843526000, -2866185000⟩
  | 15, 6 => ⟨16832812500, -2813737500⟩
  | 15, 7 => ⟨19277707500, -1146397500⟩
  | 15, 8 => ⟨19277707500, 1146397500⟩
  | 15, 9 => ⟨16832812500, 2813737500⟩
  | 15, 10 => ⟨11843526000, 2866185000⟩
  | 15, 11 => ⟨6193975500, 1717375500⟩
  | 15, 12 => ⟨2259612000, 635949000⟩
  | 15, 13 => ⟨544720500, 140476500⟩
  | 15, 14 => ⟨82849500, 14620500⟩
  | 15, 15 => ⟨6859000, 0⟩
  | _, _ => 0

private def J2_7_J6_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨70, 0⟩
  | 1, 0 => ⟨685, -15⟩
  | 1, 1 => ⟨685, 15⟩
  | 2, 0 => ⟨3030, -90⟩
  | 2, 1 => ⟨6210, 0⟩
  | 2, 2 => ⟨3030, 90⟩
  | 3, 0 => ⟨7980, -210⟩
  | 3, 1 => ⟨24975, -225⟩
  | 3, 2 => ⟨24975, 225⟩
  | 3, 3 => ⟨7980, 210⟩
  | 4, 0 => ⟨13860, -210⟩
  | 4, 1 => ⟨58485, -525⟩
  | 4, 2 => ⟨89250, 0⟩
  | 4, 3 => ⟨58485, 525⟩
  | 4, 4 => ⟨13860, 210⟩
  | 5, 0 => ⟨16590, 0⟩
  | 5, 1 => ⟨87885, -315⟩
  | 5, 2 => ⟨180705, -315⟩
  | 5, 3 => ⟨180705, 315⟩
  | 5, 4 => ⟨87885, 315⟩
  | 5, 5 => ⟨16590, 0⟩
  | 6, 0 => ⟨13860, 210⟩
  | 6, 1 => ⟨87885, 315⟩
  | 6, 2 => ⟨226800, 0⟩
  | 6, 3 => ⟨305550, 0⟩
  | 6, 4 => ⟨226800, 0⟩
  | 6, 5 => ⟨87885, -315⟩
  | 6, 6 => ⟨13860, -210⟩
  | 7, 0 => ⟨7980, 210⟩
  | 7, 1 => ⟨58485, 525⟩
  | 7, 2 => ⟨180705, 315⟩
  | 7, 3 => ⟨305550, 0⟩
  | 7, 4 => ⟨305550, 0⟩
  | 7, 5 => ⟨180705, -315⟩
  | 7, 6 => ⟨58485, -525⟩
  | 7, 7 => ⟨7980, -210⟩
  | 8, 0 => ⟨3030, 90⟩
  | 8, 1 => ⟨24975, 225⟩
  | 8, 2 => ⟨89250, 0⟩
  | 8, 3 => ⟨180705, -315⟩
  | 8, 4 => ⟨226800, 0⟩
  | 8, 5 => ⟨180705, 315⟩
  | 8, 6 => ⟨89250, 0⟩
  | 8, 7 => ⟨24975, -225⟩
  | 8, 8 => ⟨3030, -90⟩
  | 9, 0 => ⟨685, 15⟩
  | 9, 1 => ⟨6210, 0⟩
  | 9, 2 => ⟨24975, -225⟩
  | 9, 3 => ⟨58485, -525⟩
  | 9, 4 => ⟨87885, -315⟩
  | 9, 5 => ⟨87885, 315⟩
  | 9, 6 => ⟨58485, 525⟩
  | 9, 7 => ⟨24975, 225⟩
  | 9, 8 => ⟨6210, 0⟩
  | 9, 9 => ⟨685, -15⟩
  | 10, 0 => ⟨70, 0⟩
  | 10, 1 => ⟨685, -15⟩
  | 10, 2 => ⟨3030, -90⟩
  | 10, 3 => ⟨7980, -210⟩
  | 10, 4 => ⟨13860, -210⟩
  | 10, 5 => ⟨16590, 0⟩
  | 10, 6 => ⟨13860, 210⟩
  | 10, 7 => ⟨7980, 210⟩
  | 10, 8 => ⟨3030, 90⟩
  | 10, 9 => ⟨685, 15⟩
  | 10, 10 => ⟨70, 0⟩
  | _, _ => 0

private def J2_4_J6_2_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨4900, 0⟩
  | 1, 0 => ⟨46900, -2100⟩
  | 1, 1 => ⟨46900, 2100⟩
  | 2, 0 => ⟨205050, -12150⟩
  | 2, 1 => ⟨426600, 0⟩
  | 2, 2 => ⟨205050, 12150⟩
  | 3, 0 => ⟨532800, -27600⟩
  | 3, 1 => ⟨1729800, -34200⟩
  | 3, 2 => ⟨1729800, 34200⟩
  | 3, 3 => ⟨532800, 27600⟩
  | 4, 0 => ⟨913650, -27150⟩
  | 4, 1 => ⟨4065600, -81600⟩
  | 4, 2 => ⟨6317400, 0⟩
  | 4, 3 => ⟨4065600, 81600⟩
  | 4, 4 => ⟨913650, 27150⟩
  | 5, 0 => ⟨1087800, 0⟩
  | 5, 1 => ⟨6111900, -49500⟩
  | 5, 2 => ⟨12955200, -54000⟩
  | 5, 3 => ⟨12955200, 54000⟩
  | 5, 4 => ⟨6111900, 49500⟩
  | 5, 5 => ⟨1087800, 0⟩
  | 6, 0 => ⟨913650, 27150⟩
  | 6, 1 => ⟨6111900, 49500⟩
  | 6, 2 => ⟨16325100, 0⟩
  | 6, 3 => ⟨22249200, 0⟩
  | 6, 4 => ⟨16325100, 0⟩
  | 6, 5 => ⟨6111900, -49500⟩
  | 6, 6 => ⟨913650, -27150⟩
  | 7, 0 => ⟨532800, 27600⟩
  | 7, 1 => ⟨4065600, 81600⟩
  | 7, 2 => ⟨12955200, 54000⟩
  | 7, 3 => ⟨22249200, 0⟩
  | 7, 4 => ⟨22249200, 0⟩
  | 7, 5 => ⟨12955200, -54000⟩
  | 7, 6 => ⟨4065600, -81600⟩
  | 7, 7 => ⟨532800, -27600⟩
  | 8, 0 => ⟨205050, 12150⟩
  | 8, 1 => ⟨1729800, 34200⟩
  | 8, 2 => ⟨6317400, 0⟩
  | 8, 3 => ⟨12955200, -54000⟩
  | 8, 4 => ⟨16325100, 0⟩
  | 8, 5 => ⟨12955200, 54000⟩
  | 8, 6 => ⟨6317400, 0⟩
  | 8, 7 => ⟨1729800, -34200⟩
  | 8, 8 => ⟨205050, -12150⟩
  | 9, 0 => ⟨46900, 2100⟩
  | 9, 1 => ⟨426600, 0⟩
  | 9, 2 => ⟨1729800, -34200⟩
  | 9, 3 => ⟨4065600, -81600⟩
  | 9, 4 => ⟨6111900, -49500⟩
  | 9, 5 => ⟨6111900, 49500⟩
  | 9, 6 => ⟨4065600, 81600⟩
  | 9, 7 => ⟨1729800, 34200⟩
  | 9, 8 => ⟨426600, 0⟩
  | 9, 9 => ⟨46900, -2100⟩
  | 10, 0 => ⟨4900, 0⟩
  | 10, 1 => ⟨46900, -2100⟩
  | 10, 2 => ⟨205050, -12150⟩
  | 10, 3 => ⟨532800, -27600⟩
  | 10, 4 => ⟨913650, -27150⟩
  | 10, 5 => ⟨1087800, 0⟩
  | 10, 6 => ⟨913650, 27150⟩
  | 10, 7 => ⟨532800, 27600⟩
  | 10, 8 => ⟨205050, 12150⟩
  | 10, 9 => ⟨46900, 2100⟩
  | 10, 10 => ⟨4900, 0⟩
  | _, _ => 0

private def J2_1_J6_3_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨343000, 0⟩
  | 1, 0 => ⟨3209500, -220500⟩
  | 1, 1 => ⟨3209500, 220500⟩
  | 2, 0 => ⟨13954500, -1228500⟩
  | 2, 1 => ⟨29169000, 0⟩
  | 2, 2 => ⟨13954500, 1228500⟩
  | 3, 0 => ⟨35688000, -2736000⟩
  | 3, 1 => ⟨119646000, -3834000⟩
  | 3, 2 => ⟨119646000, 3834000⟩
  | 3, 3 => ⟨35688000, 2736000⟩
  | 4, 0 => ⟨60141000, -2601000⟩
  | 4, 1 => ⟨282720000, -9324000⟩
  | 4, 2 => ⟨445968000, 0⟩
  | 4, 3 => ⟨282720000, 9324000⟩
  | 4, 4 => ⟨60141000, 2601000⟩
  | 5, 0 => ⟨71082000, 0⟩
  | 5, 1 => ⟨423405000, -5643000⟩
  | 5, 2 => ⟨928710000, -7398000⟩
  | 5, 3 => ⟨928710000, 7398000⟩
  | 5, 4 => ⟨423405000, 5643000⟩
  | 5, 5 => ⟨71082000, 0⟩
  | 6, 0 => ⟨60141000, 2601000⟩
  | 6, 1 => ⟨423405000, 5643000⟩
  | 6, 2 => ⟨1174842000, 0⟩
  | 6, 3 => ⟨1621536000, 0⟩
  | 6, 4 => ⟨1174842000, 0⟩
  | 6, 5 => ⟨423405000, -5643000⟩
  | 6, 6 => ⟨60141000, -2601000⟩
  | 7, 0 => ⟨35688000, 2736000⟩
  | 7, 1 => ⟨282720000, 9324000⟩
  | 7, 2 => ⟨928710000, 7398000⟩
  | 7, 3 => ⟨1621536000, 0⟩
  | 7, 4 => ⟨1621536000, 0⟩
  | 7, 5 => ⟨928710000, -7398000⟩
  | 7, 6 => ⟨282720000, -9324000⟩
  | 7, 7 => ⟨35688000, -2736000⟩
  | 8, 0 => ⟨13954500, 1228500⟩
  | 8, 1 => ⟨119646000, 3834000⟩
  | 8, 2 => ⟨445968000, 0⟩
  | 8, 3 => ⟨928710000, -7398000⟩
  | 8, 4 => ⟨1174842000, 0⟩
  | 8, 5 => ⟨928710000, 7398000⟩
  | 8, 6 => ⟨445968000, 0⟩
  | 8, 7 => ⟨119646000, -3834000⟩
  | 8, 8 => ⟨13954500, -1228500⟩
  | 9, 0 => ⟨3209500, 220500⟩
  | 9, 1 => ⟨29169000, 0⟩
  | 9, 2 => ⟨119646000, -3834000⟩
  | 9, 3 => ⟨282720000, -9324000⟩
  | 9, 4 => ⟨423405000, -5643000⟩
  | 9, 5 => ⟨423405000, 5643000⟩
  | 9, 6 => ⟨282720000, 9324000⟩
  | 9, 7 => ⟨119646000, 3834000⟩
  | 9, 8 => ⟨29169000, 0⟩
  | 9, 9 => ⟨3209500, -220500⟩
  | 10, 0 => ⟨343000, 0⟩
  | 10, 1 => ⟨3209500, -220500⟩
  | 10, 2 => ⟨13954500, -1228500⟩
  | 10, 3 => ⟨35688000, -2736000⟩
  | 10, 4 => ⟨60141000, -2601000⟩
  | 10, 5 => ⟨71082000, 0⟩
  | 10, 6 => ⟨60141000, 2601000⟩
  | 10, 7 => ⟨35688000, 2736000⟩
  | 10, 8 => ⟨13954500, 1228500⟩
  | 10, 9 => ⟨3209500, 220500⟩
  | 10, 10 => ⟨343000, 0⟩
  | _, _ => 0

private def J2_6_J6_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨70, 0⟩
  | 1, 0 => ⟨615, -15⟩
  | 1, 1 => ⟨615, 15⟩
  | 2, 0 => ⟨2415, -75⟩
  | 2, 1 => ⟨4980, 0⟩
  | 2, 2 => ⟨2415, 75⟩
  | 3, 0 => ⟨5565, -135⟩
  | 3, 1 => ⟨17580, -150⟩
  | 3, 2 => ⟨17580, 150⟩
  | 3, 3 => ⟨5565, 135⟩
  | 4, 0 => ⟨8295, -75⟩
  | 4, 1 => ⟨35340, -240⟩
  | 4, 2 => ⟨54090, 0⟩
  | 4, 3 => ⟨35340, 240⟩
  | 4, 4 => ⟨8295, 75⟩
  | 5, 0 => ⟨8295, 75⟩
  | 5, 1 => ⟨44250, 0⟩
  | 5, 2 => ⟨91275, -75⟩
  | 5, 3 => ⟨91275, 75⟩
  | 5, 4 => ⟨44250, 0⟩
  | 5, 5 => ⟨8295, -75⟩
  | 6, 0 => ⟨5565, 135⟩
  | 6, 1 => ⟨35340, 240⟩
  | 6, 2 => ⟨91275, 75⟩
  | 6, 3 => ⟨123000, 0⟩
  | 6, 4 => ⟨91275, -75⟩
  | 6, 5 => ⟨35340, -240⟩
  | 6, 6 => ⟨5565, -135⟩
  | 7, 0 => ⟨2415, 75⟩
  | 7, 1 => ⟨17580, 150⟩
  | 7, 2 => ⟨54090, 0⟩
  | 7, 3 => ⟨91275, -75⟩
  | 7, 4 => ⟨91275, 75⟩
  | 7, 5 => ⟨54090, 0⟩
  | 7, 6 => ⟨17580, -150⟩
  | 7, 7 => ⟨2415, -75⟩
  | 8, 0 => ⟨615, 15⟩
  | 8, 1 => ⟨4980, 0⟩
  | 8, 2 => ⟨17580, -150⟩
  | 8, 3 => ⟨35340, -240⟩
  | 8, 4 => ⟨44250, 0⟩
  | 8, 5 => ⟨35340, 240⟩
  | 8, 6 => ⟨17580, 150⟩
  | 8, 7 => ⟨4980, 0⟩
  | 8, 8 => ⟨615, -15⟩
  | 9, 0 => ⟨70, 0⟩
  | 9, 1 => ⟨615, -15⟩
  | 9, 2 => ⟨2415, -75⟩
  | 9, 3 => ⟨5565, -135⟩
  | 9, 4 => ⟨8295, -75⟩
  | 9, 5 => ⟨8295, 75⟩
  | 9, 6 => ⟨5565, 135⟩
  | 9, 7 => ⟨2415, 75⟩
  | 9, 8 => ⟨615, 15⟩
  | 9, 9 => ⟨70, 0⟩
  | _, _ => 0

private def J2_3_J6_2_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨4900, 0⟩
  | 1, 0 => ⟨42000, -2100⟩
  | 1, 1 => ⟨42000, 2100⟩
  | 2, 0 => ⟨163050, -10050⟩
  | 2, 1 => ⟨342600, 0⟩
  | 2, 2 => ⟨163050, 10050⟩
  | 3, 0 => ⟨369750, -17550⟩
  | 3, 1 => ⟨1224150, -24150⟩
  | 3, 2 => ⟨1224150, 24150⟩
  | 3, 3 => ⟨369750, 17550⟩
  | 4, 0 => ⟨543900, -9600⟩
  | 4, 1 => ⟨2471700, -39900⟩
  | 4, 2 => ⟨3869100, 0⟩
  | 4, 3 => ⟨2471700, 39900⟩
  | 4, 4 => ⟨543900, 9600⟩
  | 5, 0 => ⟨543900, 9600⟩
  | 5, 1 => ⟨3096300, 0⟩
  | 5, 2 => ⟨6614400, -14100⟩
  | 5, 3 => ⟨6614400, 14100⟩
  | 5, 4 => ⟨3096300, 0⟩
  | 5, 5 => ⟨543900, -9600⟩
  | 6, 0 => ⟨369750, 17550⟩
  | 6, 1 => ⟨2471700, 39900⟩
  | 6, 2 => ⟨6614400, 14100⟩
  | 6, 3 => ⟨9020400, 0⟩
  | 6, 4 => ⟨6614400, -14100⟩
  | 6, 5 => ⟨2471700, -39900⟩
  | 6, 6 => ⟨369750, -17550⟩
  | 7, 0 => ⟨163050, 10050⟩
  | 7, 1 => ⟨1224150, 24150⟩
  | 7, 2 => ⟨3869100, 0⟩
  | 7, 3 => ⟨6614400, -14100⟩
  | 7, 4 => ⟨6614400, 14100⟩
  | 7, 5 => ⟨3869100, 0⟩
  | 7, 6 => ⟨1224150, -24150⟩
  | 7, 7 => ⟨163050, -10050⟩
  | 8, 0 => ⟨42000, 2100⟩
  | 8, 1 => ⟨342600, 0⟩
  | 8, 2 => ⟨1224150, -24150⟩
  | 8, 3 => ⟨2471700, -39900⟩
  | 8, 4 => ⟨3096300, 0⟩
  | 8, 5 => ⟨2471700, 39900⟩
  | 8, 6 => ⟨1224150, 24150⟩
  | 8, 7 => ⟨342600, 0⟩
  | 8, 8 => ⟨42000, -2100⟩
  | 9, 0 => ⟨4900, 0⟩
  | 9, 1 => ⟨42000, -2100⟩
  | 9, 2 => ⟨163050, -10050⟩
  | 9, 3 => ⟨369750, -17550⟩
  | 9, 4 => ⟨543900, -9600⟩
  | 9, 5 => ⟨543900, 9600⟩
  | 9, 6 => ⟨369750, 17550⟩
  | 9, 7 => ⟨163050, 10050⟩
  | 9, 8 => ⟨42000, 2100⟩
  | 9, 9 => ⟨4900, 0⟩
  | _, _ => 0

private lemma J2_2_lit_eq : ∀ k : Fin 3, ∀ i : Fin (k.val + 1), J2_2_lit k.val i.val = mulHom3 1 1 J2_hom J2_hom k.val i.val := by decide
private lemma J2_3_lit_eq : ∀ k : Fin 4, ∀ i : Fin (k.val + 1), J2_3_lit k.val i.val = mulHom3 2 1 J2_2_lit J2_hom k.val i.val := by decide
private lemma J2_4_lit_eq : ∀ k : Fin 5, ∀ i : Fin (k.val + 1), J2_4_lit k.val i.val = mulHom3 2 2 J2_2_lit J2_2_lit k.val i.val := by decide
private lemma J2_5_lit_eq : ∀ k : Fin 6, ∀ i : Fin (k.val + 1), J2_5_lit k.val i.val = mulHom3 4 1 J2_4_lit J2_hom k.val i.val := by decide
private lemma J2_6_lit_eq : ∀ k : Fin 7, ∀ i : Fin (k.val + 1), J2_6_lit k.val i.val = mulHom3 3 3 J2_3_lit J2_3_lit k.val i.val := by decide
private lemma J2_7_lit_eq : ∀ k : Fin 8, ∀ i : Fin (k.val + 1), J2_7_lit k.val i.val = mulHom3 5 2 J2_5_lit J2_2_lit k.val i.val := by decide
private lemma J2_10_lit_eq : ∀ k : Fin 11, ∀ i : Fin (k.val + 1), J2_10_lit k.val i.val = mulHom3 5 5 J2_5_lit J2_5_lit k.val i.val := by decide
private lemma J6_2_lit_eq : ∀ k : Fin 7, ∀ i : Fin (k.val + 1), J6_2_lit k.val i.val = mulHom3 3 3 J6_32_hom J6_32_hom k.val i.val := by decide
private lemma J6_3_lit_eq : ∀ k : Fin 10, ∀ i : Fin (k.val + 1), J6_3_lit k.val i.val = mulHom3 6 3 J6_2_lit J6_32_hom k.val i.val := by decide
private lemma J2_2_J6_lit_eq : ∀ k : Fin 6, ∀ i : Fin (k.val + 1), J2_2_J6_lit k.val i.val = mulHom3 2 3 J2_2_lit J6_32_hom k.val i.val := by decide

private lemma evalHom3_mul_eq (d d1 d2 : ℕ) (hd : d = d1 + d2) (p q : Hom3Z5) (u v w : ℂ) :
    evalHom3 d (mulHom3 d1 d2 p q) u v w = evalHom3 d1 p u v w * evalHom3 d2 q u v w := by
  subst hd; exact evalHom3_mul d1 d2 p q u v w

private lemma evalHom3_J2_2 (u v w : ℂ) : evalHom3 2 J2_2_lit u v w = (u + v + w) ^ 2 := by
  rw [evalHom3_congr 2 J2_2_lit _ J2_2_lit_eq, evalHom3_mul_eq 2 1 1 rfl, evalHom3_J2]; ring
private lemma evalHom3_J2_3 (u v w : ℂ) : evalHom3 3 J2_3_lit u v w = (u + v + w) ^ 3 := by
  rw [evalHom3_congr 3 J2_3_lit _ J2_3_lit_eq, evalHom3_mul_eq 3 2 1 rfl, evalHom3_J2_2, evalHom3_J2]; ring
private lemma evalHom3_J2_4 (u v w : ℂ) : evalHom3 4 J2_4_lit u v w = (u + v + w) ^ 4 := by
  rw [evalHom3_congr 4 J2_4_lit _ J2_4_lit_eq, evalHom3_mul_eq 4 2 2 rfl, evalHom3_J2_2]; ring
private lemma evalHom3_J2_5 (u v w : ℂ) : evalHom3 5 J2_5_lit u v w = (u + v + w) ^ 5 := by
  rw [evalHom3_congr 5 J2_5_lit _ J2_5_lit_eq, evalHom3_mul_eq 5 4 1 rfl, evalHom3_J2_4, evalHom3_J2]; ring
private lemma evalHom3_J2_6 (u v w : ℂ) : evalHom3 6 J2_6_lit u v w = (u + v + w) ^ 6 := by
  rw [evalHom3_congr 6 J2_6_lit _ J2_6_lit_eq, evalHom3_mul_eq 6 3 3 rfl, evalHom3_J2_3]; ring
private lemma evalHom3_J2_7 (u v w : ℂ) : evalHom3 7 J2_7_lit u v w = (u + v + w) ^ 7 := by
  rw [evalHom3_congr 7 J2_7_lit _ J2_7_lit_eq, evalHom3_mul_eq 7 5 2 rfl, evalHom3_J2_5, evalHom3_J2_2]; ring
private lemma evalHom3_J2_10 (u v w : ℂ) : evalHom3 10 J2_10_lit u v w = (u + v + w) ^ 10 := by
  rw [evalHom3_congr 10 J2_10_lit _ J2_10_lit_eq, evalHom3_mul_eq 10 5 5 rfl, evalHom3_J2_5]; ring
private lemma evalHom3_J6_2 (u v w : ℂ) : evalHom3 6 J6_2_lit u v w = (32 * J6_uvw u v w) ^ 2 := by
  rw [evalHom3_congr 6 J6_2_lit _ J6_2_lit_eq, evalHom3_mul_eq 6 3 3 rfl, evalHom3_J6_32]; ring
private lemma evalHom3_J6_3 (u v w : ℂ) : evalHom3 9 J6_3_lit u v w = (32 * J6_uvw u v w) ^ 3 := by
  rw [evalHom3_congr 9 J6_3_lit _ J6_3_lit_eq, evalHom3_mul_eq 9 6 3 rfl, evalHom3_J6_2, evalHom3_J6_32]; ring
private lemma evalHom3_J2_2_J6 (u v w : ℂ) : evalHom3 5 J2_2_J6_lit u v w = (u + v + w) ^ 2 * (32 * J6_uvw u v w) := by
  rw [evalHom3_congr 5 J2_2_J6_lit _ J2_2_J6_lit_eq, evalHom3_mul_eq 5 2 3 rfl, evalHom3_J2_2, evalHom3_J6_32]


private lemma J2_8_lit_eq : ∀ k : Fin 9, ∀ i : Fin (k.val + 1), J2_8_lit k.val i.val = mulHom3 4 4 J2_4_lit J2_4_lit k.val i.val := by decide
private lemma J2_9_lit_eq : ∀ k : Fin 10, ∀ i : Fin (k.val + 1), J2_9_lit k.val i.val = mulHom3 5 4 J2_5_lit J2_4_lit k.val i.val := by decide
private lemma J2_11_lit_eq : ∀ k : Fin 12, ∀ i : Fin (k.val + 1), J2_11_lit k.val i.val = mulHom3 6 5 J2_6_lit J2_5_lit k.val i.val := by decide
private lemma J2_12_lit_eq : ∀ k : Fin 13, ∀ i : Fin (k.val + 1), J2_12_lit k.val i.val = mulHom3 6 6 J2_6_lit J2_6_lit k.val i.val := by decide
private lemma J2_14_lit_eq : ∀ k : Fin 15, ∀ i : Fin (k.val + 1), J2_14_lit k.val i.val = mulHom3 7 7 J2_7_lit J2_7_lit k.val i.val := by decide
private lemma J2_15_lit_eq : ∀ k : Fin 16, ∀ i : Fin (k.val + 1), J2_15_lit k.val i.val = mulHom3 10 5 J2_10_lit J2_5_lit k.val i.val := by decide
private lemma J6_4_lit_eq : ∀ k : Fin 13, ∀ i : Fin (k.val + 1), J6_4_lit k.val i.val = mulHom3 6 6 J6_2_lit J6_2_lit k.val i.val := by decide
private lemma J6_5_lit_eq : ∀ k : Fin 16, ∀ i : Fin (k.val + 1), J6_5_lit k.val i.val = mulHom3 9 6 J6_3_lit J6_2_lit k.val i.val := by decide
private lemma J10_2_lit_eq : ∀ k : Fin 11, ∀ i : Fin (k.val + 1), J10_2_lit k.val i.val = mulHom3 5 5 J10_128_hom J10_128_hom k.val i.val := by decide
private lemma J10_3_lit_eq : ∀ k : Fin 16, ∀ i : Fin (k.val + 1), J10_3_lit k.val i.val = mulHom3 10 5 J10_2_lit J10_128_hom k.val i.val := by decide
private lemma J2_7_J6_lit_eq : ∀ k : Fin 11, ∀ i : Fin (k.val + 1), J2_7_J6_lit k.val i.val = mulHom3 7 3 J2_7_lit J6_32_hom k.val i.val := by decide
private lemma J2_4_J6_2_lit_eq : ∀ k : Fin 11, ∀ i : Fin (k.val + 1), J2_4_J6_2_lit k.val i.val = mulHom3 4 6 J2_4_lit J6_2_lit k.val i.val := by decide
private lemma J2_1_J6_3_lit_eq : ∀ k : Fin 11, ∀ i : Fin (k.val + 1), J2_1_J6_3_lit k.val i.val = mulHom3 1 9 J2_hom J6_3_lit k.val i.val := by decide
private lemma J2_6_J6_lit_eq : ∀ k : Fin 10, ∀ i : Fin (k.val + 1), J2_6_J6_lit k.val i.val = mulHom3 6 3 J2_6_lit J6_32_hom k.val i.val := by decide
private lemma J2_3_J6_2_lit_eq : ∀ k : Fin 10, ∀ i : Fin (k.val + 1), J2_3_J6_2_lit k.val i.val = mulHom3 3 6 J2_3_lit J6_2_lit k.val i.val := by decide

private lemma evalHom3_J2_8 (u v w : ℂ) : evalHom3 8 J2_8_lit u v w = (u + v + w) ^ 8 := by
  rw [evalHom3_congr 8 J2_8_lit _ J2_8_lit_eq, evalHom3_mul_eq 8 4 4 rfl, evalHom3_J2_4]; ring
private lemma evalHom3_J2_9 (u v w : ℂ) : evalHom3 9 J2_9_lit u v w = (u + v + w) ^ 9 := by
  rw [evalHom3_congr 9 J2_9_lit _ J2_9_lit_eq, evalHom3_mul_eq 9 5 4 rfl, evalHom3_J2_5, evalHom3_J2_4]; ring
private lemma evalHom3_J2_11 (u v w : ℂ) : evalHom3 11 J2_11_lit u v w = (u + v + w) ^ 11 := by
  rw [evalHom3_congr 11 J2_11_lit _ J2_11_lit_eq, evalHom3_mul_eq 11 6 5 rfl, evalHom3_J2_6, evalHom3_J2_5]; ring
private lemma evalHom3_J2_12 (u v w : ℂ) : evalHom3 12 J2_12_lit u v w = (u + v + w) ^ 12 := by
  rw [evalHom3_congr 12 J2_12_lit _ J2_12_lit_eq, evalHom3_mul_eq 12 6 6 rfl, evalHom3_J2_6]; ring
private lemma evalHom3_J2_14 (u v w : ℂ) : evalHom3 14 J2_14_lit u v w = (u + v + w) ^ 14 := by
  rw [evalHom3_congr 14 J2_14_lit _ J2_14_lit_eq, evalHom3_mul_eq 14 7 7 rfl, evalHom3_J2_7]; ring
private lemma evalHom3_J2_15 (u v w : ℂ) : evalHom3 15 J2_15_lit u v w = (u + v + w) ^ 15 := by
  rw [evalHom3_congr 15 J2_15_lit _ J2_15_lit_eq, evalHom3_mul_eq 15 10 5 rfl, evalHom3_J2_10, evalHom3_J2_5]; ring
private lemma evalHom3_J6_4 (u v w : ℂ) : evalHom3 12 J6_4_lit u v w = (32 * J6_uvw u v w) ^ 4 := by
  rw [evalHom3_congr 12 J6_4_lit _ J6_4_lit_eq, evalHom3_mul_eq 12 6 6 rfl, evalHom3_J6_2]; ring
private lemma evalHom3_J6_5 (u v w : ℂ) : evalHom3 15 J6_5_lit u v w = (32 * J6_uvw u v w) ^ 5 := by
  rw [evalHom3_congr 15 J6_5_lit _ J6_5_lit_eq, evalHom3_mul_eq 15 9 6 rfl, evalHom3_J6_3, evalHom3_J6_2]; ring
private lemma evalHom3_J10_2 (u v w : ℂ) : evalHom3 10 J10_2_lit u v w = (128 * J10_uvw u v w) ^ 2 := by
  rw [evalHom3_congr 10 J10_2_lit _ J10_2_lit_eq, evalHom3_mul_eq 10 5 5 rfl, evalHom3_J10_128]; ring
private lemma evalHom3_J10_3 (u v w : ℂ) : evalHom3 15 J10_3_lit u v w = (128 * J10_uvw u v w) ^ 3 := by
  rw [evalHom3_congr 15 J10_3_lit _ J10_3_lit_eq, evalHom3_mul_eq 15 10 5 rfl, evalHom3_J10_2, evalHom3_J10_128]; ring
private lemma evalHom3_J2_7_J6 (u v w : ℂ) : evalHom3 10 J2_7_J6_lit u v w = (u + v + w) ^ 7 * (32 * J6_uvw u v w) := by
  rw [evalHom3_congr 10 J2_7_J6_lit _ J2_7_J6_lit_eq, evalHom3_mul_eq 10 7 3 rfl, evalHom3_J2_7, evalHom3_J6_32]
private lemma evalHom3_J2_4_J6_2 (u v w : ℂ) : evalHom3 10 J2_4_J6_2_lit u v w = (u + v + w) ^ 4 * (32 * J6_uvw u v w) ^ 2 := by
  rw [evalHom3_congr 10 J2_4_J6_2_lit _ J2_4_J6_2_lit_eq, evalHom3_mul_eq 10 4 6 rfl, evalHom3_J2_4, evalHom3_J6_2]
private lemma evalHom3_J2_1_J6_3 (u v w : ℂ) : evalHom3 10 J2_1_J6_3_lit u v w = (u + v + w) * (32 * J6_uvw u v w) ^ 3 := by
  rw [evalHom3_congr 10 J2_1_J6_3_lit _ J2_1_J6_3_lit_eq, evalHom3_mul_eq 10 1 9 rfl, evalHom3_J2, evalHom3_J6_3]
private lemma evalHom3_J2_6_J6 (u v w : ℂ) : evalHom3 9 J2_6_J6_lit u v w = (u + v + w) ^ 6 * (32 * J6_uvw u v w) := by
  rw [evalHom3_congr 9 J2_6_J6_lit _ J2_6_J6_lit_eq, evalHom3_mul_eq 9 6 3 rfl, evalHom3_J2_6, evalHom3_J6_32]
private lemma evalHom3_J2_3_J6_2 (u v w : ℂ) : evalHom3 9 J2_3_J6_2_lit u v w = (u + v + w) ^ 3 * (32 * J6_uvw u v w) ^ 2 := by
  rw [evalHom3_congr 9 J2_3_J6_2_lit _ J2_3_J6_2_lit_eq, evalHom3_mul_eq 9 3 6 rfl, evalHom3_J2_3, evalHom3_J6_2]

private def P12_H3_hom : Hom3Z5 :=
  addHom3
    (addHom3 (smulHom3 1028177920 J2_6_lit) (smulHom3 (-22249472) (mulHom3 3 3 J2_3_lit J6_32_hom)))
    (addHom3 (smulHom3 114688 J6_2_lit) (smulHom3 688128 (mulHom3 1 5 J2_hom J10_128_hom)))

private def P20_H3_hom : Hom3Z5 :=
  addHom3
    (addHom3
      (addHom3 (smulHom3 188901832314060800 J2_10_lit)
               (smulHom3 (-4859904141557760) (mulHom3 7 3 J2_7_lit J6_32_hom)))
      (addHom3 (smulHom3 25132655443968 (mulHom3 4 6 J2_4_lit J6_2_lit))
               (smulHom3 7843348480 (mulHom3 1 9 J2_hom J6_3_lit))))
    (addHom3
      (addHom3 (smulHom3 171803557232640 (mulHom3 5 5 J2_5_lit J10_128_hom))
               (smulHom3 (-508248981504) (mulHom3 5 5 J2_2_J6_lit J10_128_hom)))
      (smulHom3 28236054528 (mulHom3 5 5 J10_128_hom J10_128_hom)))

private lemma P12_raw_eq : ∀ k : Fin 7, ∀ i : Fin (k.val + 1),
    smulHom3 5 (V60_raw_hom 6) k.val i.val = P12_H3_hom k.val i.val := by decide

private lemma P20_raw_eq : ∀ k : Fin 11, ∀ i : Fin (k.val + 1),
    smulHom3 1125 (V60_raw_hom 10) k.val i.val = P20_H3_hom k.val i.val := by decide

theorem P12_embed3 (x : C3) :
    P12 (embed3 x) = P12_H3 (J2_3 x) (J6_3 x) (J10_3 x) := by
  have h1 := evalHom3_V60_raw 6 x
  have h2 := evalHom3_congr 6 (smulHom3 5 (V60_raw_hom 6)) P12_H3_hom P12_raw_eq (x 0 ^ 2) (x 1 ^ 2) (x 2 ^ 2)
  rw [evalHom3_smul, h1] at h2
  unfold P12_H3_hom at h2
  simp only [evalHom3_add, evalHom3_smul, evalHom3_mul_eq 6 3 3 rfl,
    evalHom3_mul_eq 6 1 5 rfl, evalHom3_J2, evalHom3_J6_32, evalHom3_J10_128,
    evalHom3_J2_6, evalHom3_J2_3, evalHom3_J6_2] at h2
  rw [← J6_3_eq_uvw, ← J10_3_eq_uvw] at h2
  have hJ2 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = J2_3 x := rfl
  rw [hJ2] at h2
  unfold P12 P12_H3
  push_cast at h2
  linear_combination h2 / (5 * (4 : ℂ) ^ 12)

theorem P20_embed3 (x : C3) :
    P20 (embed3 x) = P20_H3 (J2_3 x) (J6_3 x) (J10_3 x) := by
  have h1 := evalHom3_V60_raw 10 x
  have h2 := evalHom3_congr 10 (smulHom3 1125 (V60_raw_hom 10)) P20_H3_hom P20_raw_eq (x 0 ^ 2) (x 1 ^ 2) (x 2 ^ 2)
  rw [evalHom3_smul, h1] at h2
  unfold P20_H3_hom at h2
  simp only [evalHom3_add, evalHom3_smul,
    evalHom3_mul_eq 10 7 3 rfl, evalHom3_mul_eq 10 4 6 rfl,
    evalHom3_mul_eq 10 1 9 rfl, evalHom3_mul_eq 10 5 5 rfl,
    evalHom3_J2, evalHom3_J6_32, evalHom3_J10_128,
    evalHom3_J2_10, evalHom3_J2_7, evalHom3_J2_4, evalHom3_J6_2, evalHom3_J6_3,
    evalHom3_J2_5, evalHom3_J2_2_J6] at h2
  rw [← J6_3_eq_uvw, ← J10_3_eq_uvw] at h2
  have hJ2 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = J2_3 x := rfl
  rw [hJ2] at h2
  unfold P20 P20_H3
  push_cast at h2
  linear_combination h2 / (1125 * (4 : ℂ) ^ 20)

private def P30_H3_hom : Hom3Z5 :=
  addHom3
    (addHom3
      (addHom3
        (addHom3 (smulHom3 2510791189911780196352000 J2_15_lit)
                 (smulHom3 (-103526659476130732441600) (mulHom3 12 3 J2_12_lit J6_32_hom)))
        (addHom3 (smulHom3 1375242176046049525760 (mulHom3 9 6 J2_9_lit J6_2_lit))
                 (smulHom3 (-7020048481268006912) (mulHom3 6 9 J2_6_lit J6_3_lit))))
      (addHom3
        (addHom3 (smulHom3 21068705714667520 (mulHom3 3 12 J2_3_lit J6_4_lit))
                 (smulHom3 2149631131648 J6_5_lit))
        (addHom3 (smulHom3 7174044694297863782400 (mulHom3 10 5 J2_10_lit J10_128_hom))
                 (smulHom3 (-145832971219532513280) (mulHom3 10 5 J2_7_J6_lit J10_128_hom)))))
    (addHom3
      (addHom3 (smulHom3 277368956837167104 (mulHom3 10 5 J2_4_J6_2_lit J10_128_hom))
               (smulHom3 32244466974720 (mulHom3 10 5 J2_1_J6_3_lit J10_128_hom)))
      (addHom3
        (addHom3 (smulHom3 6064445546519592960 (mulHom3 5 10 J2_5_lit J10_2_lit))
                 (smulHom3 (-2089441459961856) (mulHom3 5 10 J2_2_J6_lit J10_2_lit)))
        (smulHom3 77386720739328 J10_3_lit)))

set_option maxHeartbeats 4000000 in
private lemma P30_raw_eq : ∀ k : Fin 16, ∀ i : Fin (k.val + 1),
    smulHom3 1875 (V60_raw_hom 15) k.val i.val = P30_H3_hom k.val i.val := by decide

theorem P30_embed3 (x : C3) :
    P30 (embed3 x) = P30_H3 (J2_3 x) (J6_3 x) (J10_3 x) := by
  have h1 := evalHom3_V60_raw 15 x
  have h2 := evalHom3_congr 15 (smulHom3 1875 (V60_raw_hom 15)) P30_H3_hom P30_raw_eq (x 0 ^ 2) (x 1 ^ 2) (x 2 ^ 2)
  rw [evalHom3_smul, h1] at h2
  unfold P30_H3_hom at h2
  simp only [evalHom3_add, evalHom3_smul,
    evalHom3_mul_eq 15 12 3 rfl, evalHom3_mul_eq 15 9 6 rfl,
    evalHom3_mul_eq 15 6 9 rfl, evalHom3_mul_eq 15 3 12 rfl,
    evalHom3_mul_eq 15 10 5 rfl, evalHom3_mul_eq 15 5 10 rfl,
    evalHom3_J6_32, evalHom3_J10_128,
    evalHom3_J2_15, evalHom3_J2_12, evalHom3_J2_9, evalHom3_J2_6, evalHom3_J2_3,
    evalHom3_J2_10, evalHom3_J2_5, evalHom3_J6_2, evalHom3_J6_3, evalHom3_J6_4, evalHom3_J6_5,
    evalHom3_J10_2, evalHom3_J10_3,
    evalHom3_J2_7_J6, evalHom3_J2_4_J6_2, evalHom3_J2_1_J6_3, evalHom3_J2_2_J6] at h2
  rw [← J6_3_eq_uvw, ← J10_3_eq_uvw] at h2
  have hJ2 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = J2_3 x := rfl
  rw [hJ2] at h2
  unfold P30 P30_H3
  push_cast at h2
  linear_combination h2 / (1875 * (4 : ℂ) ^ 30)

theorem S32_embed3 (x : C3) :
    S32 (embed3 x) = S32_H3 (J2_3 x) (J6_3 x) (J10_3 x) := by
  unfold S32 S32_H3
  rw [P30_embed3, P20_embed3, P12_embed3, I2_embed3]

private def Q10_H3_hom : Hom3Z5 :=
  addHom3
    (addHom3 (smulHom3 (-36126720) J2_5_lit)
             (smulHom3 1032192 J2_2_J6_lit))
    (smulHom3 (-114688) J10_128_hom)

private def Q18_H3_hom : Hom3Z5 :=
  addHom3
    (addHom3
      (addHom3 (smulHom3 402089259827200 J2_9_lit)
               (smulHom3 (-33643686789120) J2_6_J6_lit))
      (addHom3 (smulHom3 671675842560 J2_3_J6_2_lit)
               (smulHom3 (-784334848) J6_3_lit)))
    (smulHom3 (-5429023211520) (mulHom3 4 5 J2_4_lit J10_128_hom))

private def Q28_H3_hom : Hom3Z5 :=
  addHom3
    (addHom3
      (addHom3
        (addHom3 (smulHom3 17936219835964850176000 J2_14_lit)
                 (smulHom3 (-685577342591120179200) (mulHom3 11 3 J2_11_lit J6_32_hom)))
        (addHom3 (smulHom3 8528545727863848960 (mulHom3 8 6 J2_8_lit J6_2_lit))
                 (smulHom3 (-38264899800924160) (mulHom3 5 9 J2_5_lit J6_3_lit))))
      (addHom3
        (smulHom3 127585493188608 (mulHom3 2 12 J2_2_lit J6_4_lit))
        (smulHom3 (-7184927094420275200) (mulHom3 9 5 J2_9_lit J10_128_hom))))
    (addHom3
      (addHom3 (smulHom3 274359375542353920 (mulHom3 9 5 J2_6_J6_lit J10_128_hom))
               (smulHom3 (-5346718887444480) (mulHom3 9 5 J2_3_J6_2_lit J10_128_hom)))
      (addHom3 (smulHom3 2149631131648 (mulHom3 9 5 J6_3_lit J10_128_hom))
               (smulHom3 24587871725813760 (mulHom3 4 10 J2_4_lit J10_2_lit))))

private lemma Q10_raw_eq : ∀ k : Fin 6, ∀ i : Fin (k.val + 1),
    smulHom3 5 (V60_w3sq_raw_hom 5) k.val i.val = Q10_H3_hom k.val i.val := by decide

private lemma Q18_raw_eq : ∀ k : Fin 10, ∀ i : Fin (k.val + 1),
    smulHom3 1125 (V60_w3sq_raw_hom 9) k.val i.val = Q18_H3_hom k.val i.val := by decide

set_option maxHeartbeats 4000000 in
private lemma Q28_raw_eq : ∀ k : Fin 15, ∀ i : Fin (k.val + 1),
    smulHom3 1875 (V60_w3sq_raw_hom 14) k.val i.val = Q28_H3_hom k.val i.val := by decide

theorem P12_dd_33_embed3 (x : C3) :
    P12_dd 3 3 (embed3 x) = 132 * Q10_H3 (J2_3 x) (J6_3 x) (J10_3 x) := by
  have h1 := evalHom3_V60_w3sq_raw 5 x
  have h2 := evalHom3_congr 5 (smulHom3 5 (V60_w3sq_raw_hom 5)) Q10_H3_hom Q10_raw_eq (x 0 ^ 2) (x 1 ^ 2) (x 2 ^ 2)
  rw [evalHom3_smul, h1] at h2
  unfold Q10_H3_hom at h2
  simp only [evalHom3_add, evalHom3_smul, evalHom3_J2_5, evalHom3_J2_2_J6, evalHom3_J10_128] at h2
  rw [← J6_3_eq_uvw, ← J10_3_eq_uvw] at h2
  have hJ2 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = J2_3 x := rfl
  rw [hJ2] at h2
  unfold P12_dd Pk_dd Q10_H3
  push_cast at h2 ⊢
  linear_combination 132 * h2 / (5 * (4 : ℂ) ^ 12)

theorem P20_dd_33_embed3 (x : C3) :
    P20_dd 3 3 (embed3 x) = 380 * Q18_H3 (J2_3 x) (J6_3 x) (J10_3 x) := by
  have h1 := evalHom3_V60_w3sq_raw 9 x
  have h2 := evalHom3_congr 9 (smulHom3 1125 (V60_w3sq_raw_hom 9)) Q18_H3_hom Q18_raw_eq (x 0 ^ 2) (x 1 ^ 2) (x 2 ^ 2)
  rw [evalHom3_smul, h1] at h2
  unfold Q18_H3_hom at h2
  simp only [evalHom3_add, evalHom3_smul, evalHom3_mul_eq 9 4 5 rfl,
    evalHom3_J2_9, evalHom3_J2_6_J6, evalHom3_J2_3_J6_2, evalHom3_J6_3,
    evalHom3_J2_4, evalHom3_J10_128] at h2
  rw [← J6_3_eq_uvw, ← J10_3_eq_uvw] at h2
  have hJ2 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = J2_3 x := rfl
  rw [hJ2] at h2
  unfold P20_dd Pk_dd Q18_H3
  push_cast at h2 ⊢
  linear_combination 380 * h2 / (1125 * (4 : ℂ) ^ 20)

theorem P30_dd_33_embed3 (x : C3) :
    P30_dd 3 3 (embed3 x) = 870 * Q28_H3 (J2_3 x) (J6_3 x) (J10_3 x) := by
  have h1 := evalHom3_V60_w3sq_raw 14 x
  have h2 := evalHom3_congr 14 (smulHom3 1875 (V60_w3sq_raw_hom 14)) Q28_H3_hom Q28_raw_eq (x 0 ^ 2) (x 1 ^ 2) (x 2 ^ 2)
  rw [evalHom3_smul, h1] at h2
  unfold Q28_H3_hom at h2
  simp only [evalHom3_add, evalHom3_smul,
    evalHom3_mul_eq 14 11 3 rfl, evalHom3_mul_eq 14 8 6 rfl,
    evalHom3_mul_eq 14 5 9 rfl, evalHom3_mul_eq 14 2 12 rfl,
    evalHom3_mul_eq 14 9 5 rfl, evalHom3_mul_eq 14 4 10 rfl,
    evalHom3_J2_14, evalHom3_J2_11, evalHom3_J2_8, evalHom3_J2_5, evalHom3_J2_2,
    evalHom3_J2_9, evalHom3_J2_4, evalHom3_J6_32, evalHom3_J6_2, evalHom3_J6_3, evalHom3_J6_4,
    evalHom3_J10_128, evalHom3_J10_2, evalHom3_J2_6_J6, evalHom3_J2_3_J6_2] at h2
  rw [← J6_3_eq_uvw, ← J10_3_eq_uvw] at h2
  have hJ2 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = J2_3 x := rfl
  rw [hJ2] at h2
  unfold P30_dd Pk_dd Q28_H3
  push_cast at h2 ⊢
  linear_combination 870 * h2 / (1875 * (4 : ℂ) ^ 30)

theorem S32_dd_33_embed3 (x : C3) :
    S32_dd 3 3 (embed3 x) = T30_H3 (J2_3 x) (J6_3 x) (J10_3 x) := by
  have hx3 : embed3 x 3 = 0 := rfl
  unfold S32_dd dS_I2 dS_P12 dS_P20 dS_P30 I2_d P12_d P20_d P30_d
  rw [hx3, Pk_d_even_zero_of_x3_zero 6 (by omega) hx3,
    Pk_d_even_zero_of_x3_zero 10 (by omega) hx3,
    Pk_d_even_zero_of_x3_zero 15 (by omega) hx3,
    P12_dd_33_embed3, P20_dd_33_embed3, P30_dd_33_embed3,
    I2_embed3, P12_embed3, P20_embed3, P30_embed3]
  unfold T30_H3
  simp only [↓reduceIte]
  ring

/-! ### 5. Analytic 3D gradient chain rule via `HasDerivAt.unique` -/

def upd3 (x : C3) (j : Fin 3) (t : ℂ) : C3 := Function.update x j t

lemma embed3_upd3 (x : C3) (j : Fin 3) (t : ℂ) :
    embed3 (upd3 x j t) = upd (embed3 x) ⟨j.val, by omega⟩ t := by
  ext i; fin_cases j <;> fin_cases i <;> simp [embed3, upd3, upd, Function.update]

def J2_3_d (j : Fin 3) (x : C3) : ℂ := 2 * x j
noncomputable def J6_3_d (j : Fin 3) (x : C3) : ℂ :=
  6 * ∑ i : Fin 15, (qdot3 (R15_C i) x) ^ 5 * R15_C i j
noncomputable def J10_3_d (j : Fin 3) (x : C3) : ℂ :=
  10 * ∑ i : Fin 15, (qdot3 (R15_C i) x) ^ 9 * R15_C i j

private lemma hasDerivAt_upd3_coord (x : C3) (j l : Fin 3) :
    HasDerivAt (fun t => upd3 x j t l) (if l = j then 1 else 0) (x j) := by
  by_cases h : l = j
  · subst h; simp [upd3]; exact hasDerivAt_id' (x l)
  · simp [upd3, h]; exact hasDerivAt_const (x j) (x l)

private lemma hasDerivAt_qdot3_upd3 (r x : C3) (j : Fin 3) :
    HasDerivAt (fun t => qdot3 r (upd3 x j t)) (r j) (x j) := by
  unfold qdot3
  have h0 := (hasDerivAt_upd3_coord x j 0).const_mul (r 0)
  have h1 := (hasDerivAt_upd3_coord x j 1).const_mul (r 1)
  have h2 := (hasDerivAt_upd3_coord x j 2).const_mul (r 2)
  convert (h0.add h1).add h2 using 1
  fin_cases j <;> simp

lemma hasDerivAt_J2_3 (x : C3) (j : Fin 3) :
    HasDerivAt (fun t => J2_3 (upd3 x j t)) (J2_3_d j x) (x j) := by
  unfold J2_3 J2_3_d
  have h0 := hasDerivAt_pow' (hasDerivAt_upd3_coord x j 0) 2
  have h1 := hasDerivAt_pow' (hasDerivAt_upd3_coord x j 1) 2
  have h2 := hasDerivAt_pow' (hasDerivAt_upd3_coord x j 2) 2
  convert hasDerivAt_add' (hasDerivAt_add' h0 h1) h2 using 1
  fin_cases j <;> simp [upd3]

lemma hasDerivAt_J6_3 (x : C3) (j : Fin 3) :
    HasDerivAt (fun t => J6_3 (upd3 x j t)) (J6_3_d j x) (x j) := by
  unfold J6_3 J6_3_d
  have hterm : ∀ i : Fin 15,
      HasDerivAt (fun t => (qdot3 (R15_C i) (upd3 x j t)) ^ 6)
        (6 * (qdot3 (R15_C i) x) ^ 5 * R15_C i j) (x j) := fun i => by
    have h := hasDerivAt_pow' (hasDerivAt_qdot3_upd3 (R15_C i) x j) 6
    simpa [upd3, Function.update_eq_self] using h
  convert HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i) using 1
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring

lemma hasDerivAt_J10_3 (x : C3) (j : Fin 3) :
    HasDerivAt (fun t => J10_3 (upd3 x j t)) (J10_3_d j x) (x j) := by
  unfold J10_3 J10_3_d
  have hterm : ∀ i : Fin 15,
      HasDerivAt (fun t => (qdot3 (R15_C i) (upd3 x j t)) ^ 10)
        (10 * (qdot3 (R15_C i) x) ^ 9 * R15_C i j) (x j) := fun i => by
    have h := hasDerivAt_pow' (hasDerivAt_qdot3_upd3 (R15_C i) x j) 10
    simpa [upd3, Function.update_eq_self] using h
  convert HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i) using 1
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring


private lemma hasDerivAt_m3 {f2 f6 f10 : ℂ → ℂ} {d2 d6 d10 t0 : ℂ}
    (h2 : HasDerivAt f2 d2 t0) (h6 : HasDerivAt f6 d6 t0) (h10 : HasDerivAt f10 d10 t0)
    (c : ℂ) (a b k : ℕ) :
    HasDerivAt (fun t => c * f2 t ^ a * f6 t ^ b * f10 t ^ k)
      (c * ((a : ℂ) * f2 t0 ^ (a - 1) * f6 t0 ^ b * f10 t0 ^ k * d2
          + (b : ℂ) * f2 t0 ^ a * f6 t0 ^ (b - 1) * f10 t0 ^ k * d6
          + (k : ℂ) * f2 t0 ^ a * f6 t0 ^ b * f10 t0 ^ (k - 1) * d10)) t0 := by
  have ha := (hasDerivAt_pow' h2 a).const_mul c
  have hab := hasDerivAt_mul' ha (hasDerivAt_pow' h6 b)
  have habk := hasDerivAt_mul' hab (hasDerivAt_pow' h10 k)
  convert habk using 1
  ring

private lemma hasDerivAt_P12_H3 {f2 f6 f10 : ℂ → ℂ} {d2 d6 d10 t0 : ℂ}
    (h2 : HasDerivAt f2 d2 t0) (h6 : HasDerivAt f6 d6 t0) (h10 : HasDerivAt f10 d10 t0) :
    HasDerivAt (fun t => P12_H3 (f2 t) (f6 t) (f10 t))
      (P12_H3_d2 (f2 t0) (f6 t0) (f10 t0) * d2
        + P12_H3_d6 (f2 t0) (f6 t0) (f10 t0) * d6
        + P12_H3_d10 (f2 t0) (f6 t0) (f10 t0) * d10) t0 := by
  unfold P12_H3 P12_H3_d2 P12_H3_d6 P12_H3_d10
  have t1 := (hasDerivAt_pow' h2 6).const_mul (12551 / 1024 : ℂ)
  have t2 := hasDerivAt_mul' ((hasDerivAt_pow' h2 3).const_mul (679 / 80 : ℂ)) h6
  have t3 := (hasDerivAt_pow' h6 2).const_mul (7 / 5 : ℂ)
  have t4 := hasDerivAt_mul' (h2.const_mul (21 / 20 : ℂ)) h10
  convert hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_sub' t1 t2) t3) t4 using 1
  ring

private lemma hasDerivAt_P20_H3 {f2 f6 f10 : ℂ → ℂ} {d2 d6 d10 t0 : ℂ}
    (h2 : HasDerivAt f2 d2 t0) (h6 : HasDerivAt f6 d6 t0) (h10 : HasDerivAt f10 d10 t0) :
    HasDerivAt (fun t => P20_H3 (f2 t) (f6 t) (f10 t))
      (P20_H3_d2 (f2 t0) (f6 t0) (f10 t0) * d2
        + P20_H3_d6 (f2 t0) (f6 t0) (f10 t0) * d6
        + P20_H3_d10 (f2 t0) (f6 t0) (f10 t0) * d10) t0 := by
  unfold P20_H3 P20_H3_d2 P20_H3_d6 P20_H3_d10
  have t1 := (hasDerivAt_pow' h2 10).const_mul (900754129 / 5898240 : ℂ)
  have t2 := hasDerivAt_mul' ((hasDerivAt_pow' h2 7).const_mul (4827881 / 38400 : ℂ)) h6
  have t3 := hasDerivAt_mul' ((hasDerivAt_pow' h2 4).const_mul (166447 / 8000 : ℂ)) (hasDerivAt_pow' h6 2)
  have t4 := hasDerivAt_mul' (h2.const_mul (187 / 900 : ℂ)) (hasDerivAt_pow' h6 3)
  have t5 := hasDerivAt_mul' ((hasDerivAt_pow' h2 5).const_mul (113781 / 6400 : ℂ)) h10
  have t6 := hasDerivAt_mul' (hasDerivAt_mul' ((hasDerivAt_pow' h2 2).const_mul (1683 / 1000 : ℂ)) h6) h10
  have t7 := (hasDerivAt_pow' h10 2).const_mul (187 / 500 : ℂ)
  convert hasDerivAt_add' (hasDerivAt_sub' (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_sub' t1 t2) t3) t4) t5) t6) t7 using 1
  ring

private lemma hasDerivAt_P30_H3 {f2 f6 f10 : ℂ → ℂ} {d2 d6 d10 t0 : ℂ}
    (h2 : HasDerivAt f2 d2 t0) (h6 : HasDerivAt f6 d6 t0) (h10 : HasDerivAt f10 d10 t0) :
    HasDerivAt (fun t => P30_H3 (f2 t) (f6 t) (f10 t))
      (P30_H3_d2 (f2 t0) (f6 t0) (f10 t0) * d2
        + P30_H3_d6 (f2 t0) (f6 t0) (f10 t0) * d6
        + P30_H3_d10 (f2 t0) (f6 t0) (f10 t0) * d10) t0 := by
  unfold P30_H3 P30_H3_d2 P30_H3_d6 P30_H3_d10
  have t1 := (hasDerivAt_pow' h2 15).const_mul (4676713030621 / 4026531840 : ℂ)
  have t2 := hasDerivAt_mul' ((hasDerivAt_pow' h2 12).const_mul (1928334300893 / 1258291200 : ℂ)) h6
  have t3 := hasDerivAt_mul' ((hasDerivAt_pow' h2 9).const_mul (256158816823 / 393216000 : ℂ)) (hasDerivAt_pow' h6 2)
  have t4 := hasDerivAt_mul' ((hasDerivAt_pow' h2 6).const_mul (13075859251 / 122880000 : ℂ)) (hasDerivAt_pow' h6 3)
  have t5 := hasDerivAt_mul' ((hasDerivAt_pow' h2 3).const_mul (15697409 / 1536000 : ℂ)) (hasDerivAt_pow' h6 4)
  have t6 := (hasDerivAt_pow' h6 5).const_mul (1001 / 30000 : ℂ)
  have t7 := hasDerivAt_mul' ((hasDerivAt_pow' h2 10).const_mul (22271165917 / 52428800 : ℂ)) h10
  have t8 := hasDerivAt_mul' (hasDerivAt_mul' ((hasDerivAt_pow' h2 7).const_mul (2263625637 / 8192000 : ℂ)) h6) h10
  have t9 := hasDerivAt_mul' (hasDerivAt_mul' ((hasDerivAt_pow' h2 4).const_mul (86106657 / 5120000 : ℂ)) (hasDerivAt_pow' h6 2)) h10
  have t10 := hasDerivAt_mul' (hasDerivAt_mul' (h2.const_mul (1001 / 16000 : ℂ)) (hasDerivAt_pow' h6 3)) h10
  have t11 := hasDerivAt_mul' ((hasDerivAt_pow' h2 5).const_mul (11766573 / 256000 : ℂ)) (hasDerivAt_pow' h10 2)
  have t12 := hasDerivAt_mul' (hasDerivAt_mul' ((hasDerivAt_pow' h2 2).const_mul (81081 / 160000 : ℂ)) h6) (hasDerivAt_pow' h10 2)
  have t13 := (hasDerivAt_pow' h10 3).const_mul (3003 / 40000 : ℂ)
  have hall := hasDerivAt_add' (hasDerivAt_sub' (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_sub'
    (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_sub' (hasDerivAt_add' (hasDerivAt_sub' t1 t2) t3) t4) t5) t6) t7) t8) t9) t10) t11) t12) t13
  convert hall using 1
  ring

private lemma hasDerivAt_S32_H3 {f2 f6 f10 : ℂ → ℂ} {d2 d6 d10 t0 : ℂ}
    (h2 : HasDerivAt f2 d2 t0) (h6 : HasDerivAt f6 d6 t0) (h10 : HasDerivAt f10 d10 t0) :
    HasDerivAt (fun t => S32_H3 (f2 t) (f6 t) (f10 t))
      (S32_H3_d2 (f2 t0) (f6 t0) (f10 t0) * d2
        + S32_H3_d6 (f2 t0) (f6 t0) (f10 t0) * d6
        + S32_H3_d10 (f2 t0) (f6 t0) (f10 t0) * d10) t0 := by
  unfold S32_H3 S32_H3_d2 S32_H3_d6 S32_H3_d10
  have hp12 := hasDerivAt_P12_H3 h2 h6 h10
  have hp20 := hasDerivAt_P20_H3 h2 h6 h10
  have hp30 := hasDerivAt_P30_H3 h2 h6 h10
  have t1 := hasDerivAt_mul' hp30 h2
  have t2 := hasDerivAt_mul' (hp20.const_mul a0_val) hp12
  have t3 := hasDerivAt_mul' (hp20.const_mul a1_val) (hasDerivAt_pow' h2 6)
  have t4 := hasDerivAt_mul' ((hasDerivAt_pow' hp12 2).const_mul a2_val) (hasDerivAt_pow' h2 4)
  have t5 := hasDerivAt_mul' (hp12.const_mul a3_val) (hasDerivAt_pow' h2 10)
  have t6 := (hasDerivAt_pow' h2 16).const_mul a4_val
  convert hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' t1 t2) t3) t4) t5) t6 using 1
  ring

/-- Exact 3D chain rule for `S32_d j (embed3 x)` obtained analytically via `HasDerivAt.unique`. -/
theorem S32_d_embed3 (x : C3) (j : Fin 3) :
    S32_d ⟨j.val, by omega⟩ (embed3 x) =
      S32_H3_d2 (J2_3 x) (J6_3 x) (J10_3 x) * J2_3_d j x
      + S32_H3_d6 (J2_3 x) (J6_3 x) (J10_3 x) * J6_3_d j x
      + S32_H3_d10 (J2_3 x) (J6_3 x) (J10_3 x) * J10_3_d j x := by
  have hL : HasDerivAt (fun t => S32 (embed3 (upd3 x j t))) (S32_d ⟨j.val, by omega⟩ (embed3 x)) (x j) := by
    have h := hasDerivAt_S32 (embed3 x) ⟨j.val, by omega⟩
    have hx : embed3 x ⟨j.val, by omega⟩ = x j := by fin_cases j <;> rfl
    rw [hx] at h
    convert h using 1
    ext t; rw [embed3_upd3]
  have hR := hasDerivAt_S32_H3 (hasDerivAt_J2_3 x j) (hasDerivAt_J6_3 x j) (hasDerivAt_J10_3 x j)
  simp only [upd3, Function.update_eq_self] at hR
  have hfun : (fun t => S32 (embed3 (upd3 x j t))) =
      fun t => S32_H3 (J2_3 (upd3 x j t)) (J6_3 (upd3 x j t)) (J10_3 (upd3 x j t)) := by
    ext t; exact S32_embed3 _
  rw [hfun] at hL
  exact hL.unique hR

-- Differentiability of J2_3_d, J6_3_d, J10_3_d and exact 2nd-order chain rule on {x4 = 0}
lemma hasDerivAt_J2_3_d (x : C3) (j l : Fin 3) :
    HasDerivAt (fun t => J2_3_d j (upd3 x l t)) (2 * (if j = l then 1 else 0)) (x l) := by
  unfold J2_3_d; convert (hasDerivAt_upd3_coord x l j).const_mul 2 using 1

lemma hasDerivAt_J6_3_d (x : C3) (j l : Fin 3) :
    ∃ D : ℂ, HasDerivAt (fun t => J6_3_d j (upd3 x l t)) D (x l) := by
  unfold J6_3_d
  refine ⟨6 * ∑ i : Fin 15, (5 * (qdot3 (R15_C i) x) ^ 4 * R15_C i l) * R15_C i j, ?_⟩
  have hterm : ∀ i : Fin 15,
      HasDerivAt (fun t => (qdot3 (R15_C i) (upd3 x l t)) ^ 5 * R15_C i j)
        ((5 * (qdot3 (R15_C i) x) ^ 4 * R15_C i l) * R15_C i j) (x l) := fun i => by
    have h := (hasDerivAt_pow' (hasDerivAt_qdot3_upd3 (R15_C i) x l) 5).mul_const (R15_C i j)
    simpa [upd3, Function.update_eq_self] using h
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)).const_mul 6

lemma hasDerivAt_J10_3_d (x : C3) (j l : Fin 3) :
    ∃ D : ℂ, HasDerivAt (fun t => J10_3_d j (upd3 x l t)) D (x l) := by
  unfold J10_3_d
  refine ⟨10 * ∑ i : Fin 15, (9 * (qdot3 (R15_C i) x) ^ 8 * R15_C i l) * R15_C i j, ?_⟩
  have hterm : ∀ i : Fin 15,
      HasDerivAt (fun t => (qdot3 (R15_C i) (upd3 x l t)) ^ 9 * R15_C i j)
        ((9 * (qdot3 (R15_C i) x) ^ 8 * R15_C i l) * R15_C i j) (x l) := fun i => by
    have h := (hasDerivAt_pow' (hasDerivAt_qdot3_upd3 (R15_C i) x l) 9).mul_const (R15_C i j)
    simpa [upd3, Function.update_eq_self] using h
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)).const_mul 10

private noncomputable def S32_H3_d2_poly (a b c : ℂ) : ℂ :=
  (-17270029867754093018091503 / 132816557330708771635200 : ℂ) * a ^ 15 * b ^ 0 * c ^ 0 + (285648739142764746749 / 1266637395197952000 : ℂ) * a ^ 12 * b ^ 1 * c ^ 0 + (-7963110871900443259 / 105553116266496000 : ℂ) * a ^ 10 * b ^ 0 * c ^ 1 + (-5177564254050681493 / 39582418599936000 : ℂ) * a ^ 9 * b ^ 2 * c ^ 0 + (1732471711971 / 20971520000 : ℂ) * a ^ 7 * b ^ 1 * c ^ 1 + (101474742928559 / 3774873600000 : ℂ) * a ^ 6 * b ^ 3 * c ^ 0 + (-310242749817 / 41943040000 : ℂ) * a ^ 5 * b ^ 0 * c ^ 2 + (-64433345977 / 2621440000 : ℂ) * a ^ 4 * b ^ 2 * c ^ 1 + (-11585833259 / 14745600000 : ℂ) * a ^ 3 * b ^ 4 * c ^ 0 + (2411409 / 800000 : ℂ) * a ^ 2 * b ^ 1 * c ^ 2 + (859859 / 600000 : ℂ) * a ^ 1 * b ^ 3 * c ^ 1 + (-1001 / 18000 : ℂ) * a ^ 0 * b ^ 5 * c ^ 0 + (-9009 / 200000 : ℂ) * a ^ 0 * b ^ 0 * c ^ 3

private lemma S32_H3_d2_eq_poly (a b c : ℂ) : S32_H3_d2 a b c = S32_H3_d2_poly a b c := by
  unfold S32_H3_d2 S32_H3_d2_poly P12_H3 P20_H3 P30_H3 P12_H3_d2 P20_H3_d2 P30_H3_d2 a0_val a1_val a2_val a3_val a4_val; ring

private lemma hasDerivAt_S32_H3_d2 {f2 f6 f10 : ℂ → ℂ} {d2 d6 d10 t0 : ℂ}
    (h2 : HasDerivAt f2 d2 t0) (h6 : HasDerivAt f6 d6 t0) (h10 : HasDerivAt f10 d10 t0) :
    HasDerivAt (fun t => S32_H3_d2 (f2 t) (f6 t) (f10 t))
      (S32_H3_d22 (f2 t0) (f6 t0) (f10 t0) * d2
        + S32_H3_d26 (f2 t0) (f6 t0) (f10 t0) * d6
        + S32_H3_d210 (f2 t0) (f6 t0) (f10 t0) * d10) t0 := by
  simp_rw [S32_H3_d2_eq_poly, S32_H3_d2_poly]
  have ht0 := hasDerivAt_m3 h2 h6 h10 (-17270029867754093018091503 / 132816557330708771635200 : ℂ) 15 0 0
  have ht1 := hasDerivAt_m3 h2 h6 h10 (285648739142764746749 / 1266637395197952000 : ℂ) 12 1 0
  have ht2 := hasDerivAt_m3 h2 h6 h10 (-7963110871900443259 / 105553116266496000 : ℂ) 10 0 1
  have ht3 := hasDerivAt_m3 h2 h6 h10 (-5177564254050681493 / 39582418599936000 : ℂ) 9 2 0
  have ht4 := hasDerivAt_m3 h2 h6 h10 (1732471711971 / 20971520000 : ℂ) 7 1 1
  have ht5 := hasDerivAt_m3 h2 h6 h10 (101474742928559 / 3774873600000 : ℂ) 6 3 0
  have ht6 := hasDerivAt_m3 h2 h6 h10 (-310242749817 / 41943040000 : ℂ) 5 0 2
  have ht7 := hasDerivAt_m3 h2 h6 h10 (-64433345977 / 2621440000 : ℂ) 4 2 1
  have ht8 := hasDerivAt_m3 h2 h6 h10 (-11585833259 / 14745600000 : ℂ) 3 4 0
  have ht9 := hasDerivAt_m3 h2 h6 h10 (2411409 / 800000 : ℂ) 2 1 2
  have ht10 := hasDerivAt_m3 h2 h6 h10 (859859 / 600000 : ℂ) 1 3 1
  have ht11 := hasDerivAt_m3 h2 h6 h10 (-1001 / 18000 : ℂ) 0 5 0
  have ht12 := hasDerivAt_m3 h2 h6 h10 (-9009 / 200000 : ℂ) 0 0 3
  convert hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' (ht0) ht1) ht2) ht3) ht4) ht5) ht6) ht7) ht8) ht9) ht10) ht11) ht12 using 1
  unfold S32_H3_d22 S32_H3_d26 S32_H3_d210; ring

private noncomputable def S32_H3_d6_poly (a b c : ℂ) : ℂ :=
  (21972979934058826673 / 1266637395197952000 : ℂ) * a ^ 13 * b ^ 0 * c ^ 0 + (-5177564254050681493 / 197912092999680000 : ℂ) * a ^ 10 * b ^ 1 * c ^ 0 + (1732471711971 / 167772160000 : ℂ) * a ^ 8 * b ^ 0 * c ^ 1 + (14496391846937 / 1258291200000 : ℂ) * a ^ 7 * b ^ 2 * c ^ 0 + (-64433345977 / 6553600000 : ℂ) * a ^ 5 * b ^ 1 * c ^ 1 + (-11585833259 / 14745600000 : ℂ) * a ^ 4 * b ^ 3 * c ^ 0 + (803803 / 800000 : ℂ) * a ^ 3 * b ^ 0 * c ^ 2 + (859859 / 400000 : ℂ) * a ^ 2 * b ^ 2 * c ^ 1 + (-1001 / 3600 : ℂ) * a ^ 1 * b ^ 4 * c ^ 0 + (-1001 / 3125 : ℂ) * a ^ 0 * b ^ 1 * c ^ 2

private lemma S32_H3_d6_eq_poly (a b c : ℂ) : S32_H3_d6 a b c = S32_H3_d6_poly a b c := by
  unfold S32_H3_d6 S32_H3_d6_poly P12_H3 P20_H3 P12_H3_d6 P20_H3_d6 P30_H3_d6 a0_val a1_val a2_val a3_val; ring

private lemma hasDerivAt_S32_H3_d6 {f2 f6 f10 : ℂ → ℂ} {d2 d6 d10 t0 : ℂ}
    (h2 : HasDerivAt f2 d2 t0) (h6 : HasDerivAt f6 d6 t0) (h10 : HasDerivAt f10 d10 t0) :
    HasDerivAt (fun t => S32_H3_d6 (f2 t) (f6 t) (f10 t))
      (S32_H3_d26 (f2 t0) (f6 t0) (f10 t0) * d2
        + S32_H3_d66 (f2 t0) (f6 t0) (f10 t0) * d6
        + S32_H3_d610 (f2 t0) (f6 t0) (f10 t0) * d10) t0 := by
  simp_rw [S32_H3_d6_eq_poly, S32_H3_d6_poly]
  have ht0 := hasDerivAt_m3 h2 h6 h10 (21972979934058826673 / 1266637395197952000 : ℂ) 13 0 0
  have ht1 := hasDerivAt_m3 h2 h6 h10 (-5177564254050681493 / 197912092999680000 : ℂ) 10 1 0
  have ht2 := hasDerivAt_m3 h2 h6 h10 (1732471711971 / 167772160000 : ℂ) 8 0 1
  have ht3 := hasDerivAt_m3 h2 h6 h10 (14496391846937 / 1258291200000 : ℂ) 7 2 0
  have ht4 := hasDerivAt_m3 h2 h6 h10 (-64433345977 / 6553600000 : ℂ) 5 1 1
  have ht5 := hasDerivAt_m3 h2 h6 h10 (-11585833259 / 14745600000 : ℂ) 4 3 0
  have ht6 := hasDerivAt_m3 h2 h6 h10 (803803 / 800000 : ℂ) 3 0 2
  have ht7 := hasDerivAt_m3 h2 h6 h10 (859859 / 400000 : ℂ) 2 2 1
  have ht8 := hasDerivAt_m3 h2 h6 h10 (-1001 / 3600 : ℂ) 1 4 0
  have ht9 := hasDerivAt_m3 h2 h6 h10 (-1001 / 3125 : ℂ) 0 1 2
  convert hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' (ht0) ht1) ht2) ht3) ht4) ht5) ht6) ht7) ht8) ht9 using 1
  unfold S32_H3_d26 S32_H3_d66 S32_H3_d610; ring

private noncomputable def S32_H3_d10_poly (a b c : ℂ) : ℂ :=
  (-723919170172767569 / 105553116266496000 : ℂ) * a ^ 11 * b ^ 0 * c ^ 0 + (1732471711971 / 167772160000 : ℂ) * a ^ 8 * b ^ 1 * c ^ 0 + (-103414249939 / 41943040000 : ℂ) * a ^ 6 * b ^ 0 * c ^ 1 + (-64433345977 / 13107200000 : ℂ) * a ^ 5 * b ^ 2 * c ^ 0 + (803803 / 400000 : ℂ) * a ^ 3 * b ^ 1 * c ^ 1 + (859859 / 1200000 : ℂ) * a ^ 2 * b ^ 3 * c ^ 0 + (-27027 / 200000 : ℂ) * a ^ 1 * b ^ 0 * c ^ 2 + (-1001 / 3125 : ℂ) * a ^ 0 * b ^ 2 * c ^ 1

private lemma S32_H3_d10_eq_poly (a b c : ℂ) : S32_H3_d10 a b c = S32_H3_d10_poly a b c := by
  unfold S32_H3_d10 S32_H3_d10_poly P12_H3 P20_H3 P12_H3_d10 P20_H3_d10 P30_H3_d10 a0_val a1_val a2_val a3_val; ring

private lemma hasDerivAt_S32_H3_d10 {f2 f6 f10 : ℂ → ℂ} {d2 d6 d10 t0 : ℂ}
    (h2 : HasDerivAt f2 d2 t0) (h6 : HasDerivAt f6 d6 t0) (h10 : HasDerivAt f10 d10 t0) :
    HasDerivAt (fun t => S32_H3_d10 (f2 t) (f6 t) (f10 t))
      (S32_H3_d210 (f2 t0) (f6 t0) (f10 t0) * d2
        + S32_H3_d610 (f2 t0) (f6 t0) (f10 t0) * d6
        + S32_H3_d1010 (f2 t0) (f6 t0) (f10 t0) * d10) t0 := by
  simp_rw [S32_H3_d10_eq_poly, S32_H3_d10_poly]
  have ht0 := hasDerivAt_m3 h2 h6 h10 (-723919170172767569 / 105553116266496000 : ℂ) 11 0 0
  have ht1 := hasDerivAt_m3 h2 h6 h10 (1732471711971 / 167772160000 : ℂ) 8 1 0
  have ht2 := hasDerivAt_m3 h2 h6 h10 (-103414249939 / 41943040000 : ℂ) 6 0 1
  have ht3 := hasDerivAt_m3 h2 h6 h10 (-64433345977 / 13107200000 : ℂ) 5 2 0
  have ht4 := hasDerivAt_m3 h2 h6 h10 (803803 / 400000 : ℂ) 3 1 1
  have ht5 := hasDerivAt_m3 h2 h6 h10 (859859 / 1200000 : ℂ) 2 3 0
  have ht6 := hasDerivAt_m3 h2 h6 h10 (-27027 / 200000 : ℂ) 1 0 2
  have ht7 := hasDerivAt_m3 h2 h6 h10 (-1001 / 3125 : ℂ) 0 2 1
  convert hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' (ht0) ht1) ht2) ht3) ht4) ht5) ht6) ht7 using 1
  unfold S32_H3_d210 S32_H3_d610 S32_H3_d1010; ring

/-! ### 6. `H₃` Chevalley–Shephard–Todd mirror theorem -/

noncomputable def J_H3_mat (x : C3) : Matrix (Fin 3) (Fin 3) ℂ
  | 0, j => J2_3_d j x
  | 1, j => J6_3_d j x
  | 2, j => J10_3_d j x

noncomputable def refl3 (i : Fin 15) (x : C3) : C3 :=
  fun j => x j - 2 * qdot3 (R15_C i) x * R15_C i j

noncomputable def refl3Mat (i : Fin 15) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun j l => (if j = l then 1 else 0) - 2 * R15_C i j * R15_C i l

lemma refl3_eq_mulVec (i : Fin 15) (x : C3) (j : Fin 3) :
    refl3 i x j = ∑ l : Fin 3, refl3Mat i j l * x l := by
  unfold refl3 refl3Mat qdot3
  fin_cases j <;> simp [Fin.sum_univ_three] <;> ring

lemma refl3Mat_det (i : Fin 15) : (refl3Mat i).det = -1 := by
  have hr := R15_qnorm2 i
  unfold qdot3 at hr
  rw [Matrix.det_fin_three]
  simp only [refl3Mat, Fin.reduceEq, ↓reduceIte]
  linear_combination -2 * hr

lemma refl3_on_mirror (i : Fin 15) (x : C3) (h : qdot3 (R15_C i) x = 0) :
    refl3 i x = x := by
  ext j; simp [refl3, h]

lemma qdot3_refl3 (i : Fin 15) (a x : C3) :
    qdot3 a (refl3 i x) = qdot3 (refl3 i a) x := by
  unfold refl3 qdot3; ring

lemma refl3_invol (i : Fin 15) (x : C3) : refl3 i (refl3 i x) = x := by
  have hr := R15_qnorm2 i
  unfold qdot3 at hr
  ext j; fin_cases j
  · simp [refl3, qdot3]; linear_combination 4 * (R15_C i 0 * x 0 + R15_C i 1 * x 1 + R15_C i 2 * x 2) * R15_C i 0 * hr
  · simp [refl3, qdot3]; linear_combination 4 * (R15_C i 0 * x 0 + R15_C i 1 * x 1 + R15_C i 2 * x 2) * R15_C i 1 * hr
  · simp [refl3, qdot3]; linear_combination 4 * (R15_C i 0 * x 0 + R15_C i 1 * x 1 + R15_C i 2 * x 2) * R15_C i 2 * hr

private def r15_refl_perm_arr : Array (Array (Fin 15)) := #[
  #[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩, ⟨9, by decide⟩, ⟨8, by decide⟩, ⟨11, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩],
  #[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨14, by decide⟩],
  #[⟨3, by decide⟩, ⟨6, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨4, by decide⟩, ⟨11, by decide⟩, ⟨5, by decide⟩, ⟨9, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨13, by decide⟩],
  #[⟨2, by decide⟩, ⟨7, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨11, by decide⟩, ⟨9, by decide⟩, ⟨6, by decide⟩, ⟨1, by decide⟩, ⟨10, by decide⟩, ⟨5, by decide⟩, ⟨8, by decide⟩, ⟨4, by decide⟩, ⟨14, by decide⟩, ⟨13, by decide⟩, ⟨12, by decide⟩],
  #[⟨5, by decide⟩, ⟨8, by decide⟩, ⟨6, by decide⟩, ⟨12, by decide⟩, ⟨4, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨13, by decide⟩, ⟨1, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨14, by decide⟩, ⟨3, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩],
  #[⟨4, by decide⟩, ⟨9, by decide⟩, ⟨13, by decide⟩, ⟨7, by decide⟩, ⟨0, by decide⟩, ⟨5, by decide⟩, ⟨12, by decide⟩, ⟨3, by decide⟩, ⟨8, by decide⟩, ⟨1, by decide⟩, ⟨14, by decide⟩, ⟨11, by decide⟩, ⟨6, by decide⟩, ⟨2, by decide⟩, ⟨10, by decide⟩],
  #[⟨10, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨12, by decide⟩, ⟨6, by decide⟩, ⟨11, by decide⟩, ⟨2, by decide⟩, ⟨14, by decide⟩, ⟨0, by decide⟩, ⟨7, by decide⟩, ⟨5, by decide⟩, ⟨13, by decide⟩, ⟨9, by decide⟩],
  #[⟨11, by decide⟩, ⟨5, by decide⟩, ⟨2, by decide⟩, ⟨9, by decide⟩, ⟨13, by decide⟩, ⟨1, by decide⟩, ⟨10, by decide⟩, ⟨7, by decide⟩, ⟨14, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨0, by decide⟩, ⟨12, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩],
  #[⟨12, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨10, by decide⟩, ⟨6, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩, ⟨14, by decide⟩, ⟨8, by decide⟩, ⟨13, by decide⟩, ⟨3, by decide⟩, ⟨11, by decide⟩, ⟨0, by decide⟩, ⟨9, by decide⟩, ⟨7, by decide⟩],
  #[⟨13, by decide⟩, ⟨3, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨14, by decide⟩, ⟨5, by decide⟩, ⟨12, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨2, by decide⟩, ⟨8, by decide⟩, ⟨0, by decide⟩, ⟨6, by decide⟩],
  #[⟨7, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨8, by decide⟩, ⟨4, by decide⟩, ⟨13, by decide⟩, ⟨11, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨6, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨2, by decide⟩],
  #[⟨6, by decide⟩, ⟨13, by decide⟩, ⟨9, by decide⟩, ⟨14, by decide⟩, ⟨12, by decide⟩, ⟨5, by decide⟩, ⟨0, by decide⟩, ⟨10, by decide⟩, ⟨8, by decide⟩, ⟨2, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩, ⟨4, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩],
  #[⟨9, by decide⟩, ⟨10, by decide⟩, ⟨2, by decide⟩, ⟨11, by decide⟩, ⟨14, by decide⟩, ⟨6, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨13, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨12, by decide⟩, ⟨8, by decide⟩, ⟨4, by decide⟩],
  #[⟨8, by decide⟩, ⟨11, by decide⟩, ⟨10, by decide⟩, ⟨3, by decide⟩, ⟨7, by decide⟩, ⟨14, by decide⟩, ⟨6, by decide⟩, ⟨4, by decide⟩, ⟨0, by decide⟩, ⟨12, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨9, by decide⟩, ⟨13, by decide⟩, ⟨5, by decide⟩],
  #[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨9, by decide⟩, ⟨8, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩, ⟨13, by decide⟩, ⟨12, by decide⟩, ⟨11, by decide⟩, ⟨10, by decide⟩, ⟨14, by decide⟩]
]
private def r15_refl_neg_arr : Array (Array Bool) := #[
  #[true, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, true, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  #[true, false, true, true, false, false, false, false, false, false, false, false, false, false, false],
  #[false, true, false, false, true, false, false, false, true, false, false, false, false, false, false],
  #[true, true, false, false, true, true, false, false, false, true, false, false, false, false, false],
  #[false, false, true, false, false, false, true, false, true, false, false, false, false, false, false],
  #[true, false, false, true, false, false, false, true, false, true, false, true, false, false, false],
  #[false, true, true, false, true, false, true, false, true, false, false, false, false, false, false],
  #[true, true, false, true, false, true, false, true, false, true, false, false, false, true, false],
  #[false, false, true, true, false, false, true, false, true, false, true, true, false, false, true],
  #[true, false, true, true, false, false, true, true, false, true, true, true, false, false, true],
  #[false, true, false, false, true, true, true, false, true, false, true, false, true, true, true],
  #[true, true, false, false, true, true, false, true, true, true, false, true, true, true, true],
  #[false, false, true, true, true, true, true, true, true, true, true, true, true, true, true]
]

private lemma r15_refl_perm_arr_size : r15_refl_perm_arr.size = 15 := rfl
private lemma r15_refl_neg_arr_size : r15_refl_neg_arr.size = 15 := rfl

private def r15_refl_perm (i j : Fin 15) : Fin 15 :=
  (r15_refl_perm_arr[i.val]'(by rw [r15_refl_perm_arr_size]; exact i.isLt))[j.val]'(by
    have h : ∀ a : Fin 15, (r15_refl_perm_arr[a.val]'(by rw [r15_refl_perm_arr_size]; exact a.isLt)).size = 15 := by decide
    rw [h i]; exact j.isLt)

private def r15_refl_neg (i j : Fin 15) : Bool :=
  (r15_refl_neg_arr[i.val]'(by rw [r15_refl_neg_arr_size]; exact i.isLt))[j.val]'(by
    have h : ∀ a : Fin 15, (r15_refl_neg_arr[a.val]'(by rw [r15_refl_neg_arr_size]; exact a.isLt)).size = 15 := by decide
    rw [h i]; exact j.isLt)

private lemma r15_refl_invol (i j : Fin 15) : r15_refl_perm i (r15_refl_perm i j) = j := by
  revert i j; decide

private lemma r15_refl_spec (i j : Fin 15) :
    let r := V60_Z5 (R15_idx i)
    let q := V60_Z5 (R15_idx j)
    let d := r.c0 * q.c0 + r.c1 * q.c1 + r.c2 * q.c2
    let t := V60_Z5 (R15_idx (r15_refl_perm i j))
    let t' := if r15_refl_neg i j then t.qneg else t
    Z5.smul 8 q.c0 - d * r.c0 = Z5.smul 8 t'.c0 ∧
    Z5.smul 8 q.c1 - d * r.c1 = Z5.smul 8 t'.c1 ∧
    Z5.smul 8 q.c2 - d * r.c2 = Z5.smul 8 t'.c2 := by
  revert i j; decide

private lemma refl3_R15_C (i j : Fin 15) :
    refl3 i (R15_C j) =
      if r15_refl_neg i j then fun l => -R15_C (r15_refl_perm i j) l
      else R15_C (r15_refl_perm i j) := by
  have hs := r15_refl_spec i j
  dsimp only at hs
  have hcoord : ∀ l : Fin 3, ((V60_Z5 (R15_idx i)).coord ⟨l.val, by omega⟩).toC = 4 * R15_C i l := fun l => by
    rw [R15_C, V60_C, Q4Z5.toC4_eq]; ring
  have hcoord_j : ∀ l : Fin 3, ((V60_Z5 (R15_idx j)).coord ⟨l.val, by omega⟩).toC = 4 * R15_C j l := fun l => by
    rw [R15_C, V60_C, Q4Z5.toC4_eq]; ring
  have hcoord_t : ∀ l : Fin 3, ((V60_Z5 (R15_idx (r15_refl_perm i j))).coord ⟨l.val, by omega⟩).toC = 4 * R15_C (r15_refl_perm i j) l := fun l => by
    rw [R15_C, V60_C, Q4Z5.toC4_eq]; ring
  cases hb : r15_refl_neg i j <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hs ⊢
  · rcases hs with ⟨h0, h1, h2⟩
    ext l
    have hl : (Z5.smul 8 ((V60_Z5 (R15_idx j)).coord ⟨l.val, by omega⟩)
        - ((V60_Z5 (R15_idx i)).c0 * (V60_Z5 (R15_idx j)).c0
          + (V60_Z5 (R15_idx i)).c1 * (V60_Z5 (R15_idx j)).c1
          + (V60_Z5 (R15_idx i)).c2 * (V60_Z5 (R15_idx j)).c2) * (V60_Z5 (R15_idx i)).coord ⟨l.val, by omega⟩).toC =
        (Z5.smul 8 ((V60_Z5 (R15_idx (r15_refl_perm i j))).coord ⟨l.val, by omega⟩)).toC := by
      fin_cases l
      · exact congrArg Z5.toC h0
      · exact congrArg Z5.toC h1
      · exact congrArg Z5.toC h2
    simp only [Z5.toC_sub, Z5.toC_smul, Z5.toC_mul, Z5.toC_add] at hl
    have hc0i := hcoord 0; have hc1i := hcoord 1; have hc2i := hcoord 2
    have hc0j := hcoord_j 0; have hc1j := hcoord_j 1; have hc2j := hcoord_j 2
    have hcli := hcoord l; have hclj := hcoord_j l; have hclt := hcoord_t l
    simp only [Q4Z5.coord] at hc0i hc1i hc2i hc0j hc1j hc2j
    rw [hc0i, hc1i, hc2i, hc0j, hc1j, hc2j, hcli, hclj, hclt] at hl
    unfold refl3 qdot3; push_cast at hl
    linear_combination hl / 32
  · rcases hs with ⟨h0, h1, h2⟩
    ext l
    have hl : (Z5.smul 8 ((V60_Z5 (R15_idx j)).coord ⟨l.val, by omega⟩)
        - ((V60_Z5 (R15_idx i)).c0 * (V60_Z5 (R15_idx j)).c0
          + (V60_Z5 (R15_idx i)).c1 * (V60_Z5 (R15_idx j)).c1
          + (V60_Z5 (R15_idx i)).c2 * (V60_Z5 (R15_idx j)).c2) * (V60_Z5 (R15_idx i)).coord ⟨l.val, by omega⟩).toC =
        (Z5.smul 8 (-((V60_Z5 (R15_idx (r15_refl_perm i j))).coord ⟨l.val, by omega⟩))).toC := by
      fin_cases l
      · exact congrArg Z5.toC h0
      · exact congrArg Z5.toC h1
      · exact congrArg Z5.toC h2
    simp only [Z5.toC_sub, Z5.toC_smul, Z5.toC_mul, Z5.toC_add, Z5.toC_neg] at hl
    have hc0i := hcoord 0; have hc1i := hcoord 1; have hc2i := hcoord 2
    have hc0j := hcoord_j 0; have hc1j := hcoord_j 1; have hc2j := hcoord_j 2
    have hcli := hcoord l; have hclj := hcoord_j l; have hclt := hcoord_t l
    simp only [Q4Z5.coord] at hc0i hc1i hc2i hc0j hc1j hc2j
    rw [hc0i, hc1i, hc2i, hc0j, hc1j, hc2j, hcli, hclj, hclt] at hl
    unfold refl3 qdot3; push_cast at hl
    linear_combination hl / 32

private lemma Jk_3_d_refl3 (m : ℕ) (hm : 1 ≤ m) (i : Fin 15) (x : C3) (j : Fin 3) :
    (∑ a : Fin 15, (qdot3 (R15_C a) (refl3 i x)) ^ (2 * m - 1) * R15_C a j) =
      ∑ l : Fin 3, refl3Mat i j l * (∑ a : Fin 15, (qdot3 (R15_C a) x) ^ (2 * m - 1) * R15_C a l) := by
  let e : Fin 15 ≃ Fin 15 := ⟨r15_refl_perm i, r15_refl_perm i, r15_refl_invol i, r15_refl_invol i⟩
  have hsum : (∑ a : Fin 15, (qdot3 (R15_C a) (refl3 i x)) ^ (2 * m - 1) * R15_C a j) =
      ∑ a : Fin 15, (qdot3 (R15_C a) x) ^ (2 * m - 1) * refl3 i (R15_C a) j := by
    refine Fintype.sum_equiv e _ _ fun a => ?_
    rw [qdot3_refl3, refl3_R15_C i a]
    have hodd : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
    cases hb : r15_refl_neg i a <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have hback : refl3 i (R15_C (r15_refl_perm i a)) = R15_C a := by
        have h1 := congrArg (refl3 i) (refl3_R15_C i a)
        rw [refl3_invol, hb] at h1; simpa using h1.symm
      change (qdot3 (R15_C (r15_refl_perm i a)) x) ^ (2 * m - 1) * R15_C a j =
        (qdot3 (R15_C (r15_refl_perm i a)) x) ^ (2 * m - 1) * refl3 i (R15_C (r15_refl_perm i a)) j
      rw [hback]
    · have hback : refl3 i (R15_C (r15_refl_perm i a)) = fun l => -R15_C a l := by
        have h1 := congrArg (refl3 i) (refl3_R15_C i a)
        rw [refl3_invol, hb] at h1
        have hneg : refl3 i (fun l => -R15_C (r15_refl_perm i a) l) = fun l => -refl3 i (R15_C (r15_refl_perm i a)) l := by
          ext l; unfold refl3 qdot3; ring
        simp only [↓reduceIte, hneg] at h1
        ext l; have := congrFun h1 l; linear_combination this
      have hdn : qdot3 (fun l => -R15_C (r15_refl_perm i a) l) x = -qdot3 (R15_C (r15_refl_perm i a)) x := by unfold qdot3; ring
      change (qdot3 (fun l => -R15_C (r15_refl_perm i a) l) x) ^ (2 * m - 1) * R15_C a j =
        (qdot3 (R15_C (r15_refl_perm i a)) x) ^ (2 * m - 1) * refl3 i (R15_C (r15_refl_perm i a)) j
      rw [hdn, Odd.neg_pow hodd, hback]; ring
  rw [hsum]
  simp_rw [refl3_eq_mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine Finset.sum_congr rfl fun a _ => by ring

lemma J_H3_det_refl3 (i : Fin 15) (x : C3) :
    (J_H3_mat (refl3 i x)).det = -(J_H3_mat x).det := by
  have hmat : J_H3_mat (refl3 i x) = J_H3_mat x * (refl3Mat i)ᵀ := by
    ext r j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    fin_cases r
    · simp only [J_H3_mat, J2_3_d]
      rw [refl3_eq_mulVec, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    · simp only [J_H3_mat, J6_3_d]
      rw [Jk_3_d_refl3 3 (by omega), Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    · simp only [J_H3_mat, J10_3_d]
      rw [Jk_3_d_refl3 5 (by omega), Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
  rw [hmat, Matrix.det_mul, Matrix.det_transpose, refl3Mat_det]; ring

lemma J_H3_det_eq_zero_of_mirror (i : Fin 15) (x : C3) (h : qdot3 (R15_C i) x = 0) :
    (J_H3_mat x).det = 0 := by
  have h1 := J_H3_det_refl3 i x
  rw [refl3_on_mirror i x h] at h1
  linear_combination h1 / 2

lemma J_H3_det_smul (c : ℂ) (x : C3) :
    (J_H3_mat (fun j => c * x j)).det = c ^ 15 * (J_H3_mat x).det := by
  let scale : Fin 3 → ℂ := ![c, c ^ 5, c ^ 9]
  have hrow : J_H3_mat (fun j => c * x j) = Matrix.diagonal scale * J_H3_mat x := by
    ext r j
    rw [Matrix.diagonal_mul]
    fin_cases r
    · simp [J_H3_mat, scale, J2_3_d]; ring
    · change J6_3_d j (fun l => c * x l) = c ^ 5 * J6_3_d j x
      unfold J6_3_d
      have hterm : ∀ i : Fin 15, (qdot3 (R15_C i) (fun l => c * x l)) ^ 5 * R15_C i j =
          c ^ 5 * ((qdot3 (R15_C i) x) ^ 5 * R15_C i j) := fun i => by unfold qdot3; ring
      simp_rw [hterm, ← Finset.mul_sum]; ring
    · change J10_3_d j (fun l => c * x l) = c ^ 9 * J10_3_d j x
      unfold J10_3_d
      have hterm : ∀ i : Fin 15, (qdot3 (R15_C i) (fun l => c * x l)) ^ 9 * R15_C i j =
          c ^ 9 * ((qdot3 (R15_C i) x) ^ 9 * R15_C i j) := fun i => by unfold qdot3; ring
      simp_rw [hterm, ← Finset.mul_sum]; ring
  rw [hrow, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three]
  dsimp [scale]
  ring

-- 1-point evaluation at y0_3 = (1, 2, 3) in Z5
def y0_3C : C3
  | 0 => 1
  | 1 => 2
  | 2 => 3

private def y0_3_dot_Z5 (i : Fin 15) : Z5 :=
  let w := V60_Z5 (R15_idx i)
  w.c0 + Z5.smul 2 w.c1 + Z5.smul 3 w.c2

private lemma y0_3_dot_Z5_toC (i : Fin 15) :
    (y0_3_dot_Z5 i).toC / 4 = qdot3 (R15_C i) y0_3C := by
  unfold y0_3_dot_Z5 qdot3 R15_C V60_C y0_3C
  simp only [Q4Z5.toC4_eq, Q4Z5.coord, Z5.toC_add, Z5.toC_smul]
  push_cast; ring

private lemma y0_3_dot_ne_zero (i : Fin 15) : y0_3_dot_Z5 i ≠ 0 := by revert i; decide

lemma y0_3_mirror_ne_zero (i : Fin 15) : qdot3 (R15_C i) y0_3C ≠ 0 := by
  rw [← y0_3_dot_Z5_toC]
  intro h
  exact y0_3_dot_ne_zero i ((Z5.toC_eq_zero_iff _).mp (by linear_combination 4 * h))

private def sum3_pow_d_Z5 (k : ℕ) (j : Fin 3) : Z5 :=
  (List.finRange 15).foldl (fun acc i => acc + (y0_3_dot_Z5 i).pow (k - 1) * (V60_Z5 (R15_idx i)).coord ⟨j.val, by omega⟩) 0

private lemma sum3_pow_d_Z5_toC (k : ℕ) (hk : 1 ≤ k) (j : Fin 3) :
    (sum3_pow_d_Z5 k j).toC = (4 : ℂ) ^ k * ∑ i : Fin 15, (qdot3 (R15_C i) y0_3C) ^ (k - 1) * R15_C i j := by
  have hfold : ∀ (l : List (Fin 15)) (init : Z5),
      (l.foldl (fun acc i => acc + (y0_3_dot_Z5 i).pow (k - 1) * (V60_Z5 (R15_idx i)).coord ⟨j.val, by omega⟩) init).toC =
        init.toC + (l.map (fun i => ((y0_3_dot_Z5 i).pow (k - 1) * (V60_Z5 (R15_idx i)).coord ⟨j.val, by omega⟩).toC)).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons hd tl ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Z5.toC_add]; ring
  unfold sum3_pow_d_Z5
  rw [hfold, Z5.toC_zero, zero_add, ← Fin.sum_univ_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Z5.toC_mul, Z5.toC_pow, ← y0_3_dot_Z5_toC i]
  have hcoord : ((V60_Z5 (R15_idx i)).coord ⟨j.val, by omega⟩).toC = 4 * R15_C i j := by
    rw [R15_C, V60_C, Q4Z5.toC4_eq]; ring
  rw [hcoord, div_pow]
  have hk1 : (4 : ℂ) ^ k = (4 : ℂ) ^ (k - 1) * 4 := by conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  rw [hk1]
  have h4ne : (4 : ℂ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [h4ne]

private def J_H3_y0_Z5 (r j : Fin 3) : Z5 :=
  match r with
  | 0 => match j with | 0 => ⟨2, 0⟩ | 1 => ⟨4, 0⟩ | 2 => ⟨6, 0⟩
  | 1 => Z5.smul 6 (sum3_pow_d_Z5 6 j)
  | 2 => Z5.smul 10 (sum3_pow_d_Z5 10 j)

private def det3_Z5 (M : Fin 3 → Fin 3 → Z5) : Z5 :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1)
  - M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0)
  + M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

private lemma det3_Z5_y0_ne_zero : det3_Z5 J_H3_y0_Z5 ≠ 0 := by decide

lemma J_H3_det_y0_ne_zero : (J_H3_mat y0_3C).det ≠ 0 := by
  have hdet_toC : (det3_Z5 J_H3_y0_Z5).toC = (4 : ℂ) ^ 16 * (J_H3_mat y0_3C).det := by
    have hr0 : ∀ j : Fin 3, (J_H3_y0_Z5 0 j).toC = J_H3_mat y0_3C 0 j := fun j => by
      fin_cases j <;> simp [J_H3_y0_Z5, J_H3_mat, J2_3_d, y0_3C, Z5.toC, Z5.toR] <;> norm_num
    have hr1 : ∀ j : Fin 3, (J_H3_y0_Z5 1 j).toC = (4 : ℂ) ^ 6 * J_H3_mat y0_3C 1 j := fun j => by
      simp only [J_H3_y0_Z5, J_H3_mat, J6_3_d, Z5.toC_smul, sum3_pow_d_Z5_toC 6 (by omega)]
      push_cast; ring
    have hr2 : ∀ j : Fin 3, (J_H3_y0_Z5 2 j).toC = (4 : ℂ) ^ 10 * J_H3_mat y0_3C 2 j := fun j => by
      simp only [J_H3_y0_Z5, J_H3_mat, J10_3_d, Z5.toC_smul, sum3_pow_d_Z5_toC 10 (by omega)]
      push_cast; ring
    rw [Matrix.det_fin_three]
    unfold det3_Z5
    simp only [Z5.toC_add, Z5.toC_sub, Z5.toC_mul, hr0, hr1, hr2]
    ring
  intro h0
  rw [h0, mul_zero] at hdet_toC
  exact det3_Z5_y0_ne_zero ((Z5.toC_eq_zero_iff _).mp hdet_toC)

private lemma R15_pairwise_noncollinear :
    ∀ i j : Fin 15, i ≠ j → ¬ (∃ c : ℂ, ∀ k : Fin 3, R15_C i k = c * R15_C j k) := by
  intro i j hij ⟨c, hc⟩
  have hidx_ne : R15_idx i ≠ R15_idx j := by
    have hinj : ∀ a b : Fin 15, R15_idx a = R15_idx b → a = b := by decide
    exact fun h => hij (hinj i j h)
  apply V60_pairwise_noncollinear (R15_idx i) (R15_idx j) hidx_ne
  refine ⟨c, fun k => ?_⟩
  fin_cases k
  · exact hc 0
  · exact hc 1
  · exact hc 2
  · change V60_C (R15_idx i) 3 = c * V60_C (R15_idx j) 3
    rw [R15_C_coord3_zero i, R15_C_coord3_zero j, mul_zero]

noncomputable def J_H3_mat_poly (p : Fin 3 → Polynomial ℂ) : Matrix (Fin 3) (Fin 3) (Polynomial ℂ)
  | 0, j => C 2 * p j
  | 1, j => C 6 * ∑ i : Fin 15, (∑ m : Fin 3, C (R15_C i m) * p m) ^ 5 * C (R15_C i j)
  | 2, j => C 10 * ∑ i : Fin 15, (∑ m : Fin 3, C (R15_C i m) * p m) ^ 9 * C (R15_C i j)

private lemma eval_finset_sum_poly3 {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (t : ℂ) :
    (∑ i ∈ s, f i).eval t = ∑ i ∈ s, (f i).eval t := by
  change (Polynomial.evalRingHom t) (∑ i ∈ s, f i) = ∑ i ∈ s, (Polynomial.evalRingHom t) (f i)
  exact map_sum (Polynomial.evalRingHom t) f s

private lemma eval_J_H3_mat_poly (p : Fin 3 → Polynomial ℂ) (t : ℂ) :
    (J_H3_mat_poly p).det.eval t = (J_H3_mat (fun i => (p i).eval t)).det := by
  have hmap : (J_H3_mat_poly p).det.eval t = ((J_H3_mat_poly p).map (Polynomial.evalRingHom t)).det :=
    RingHom.map_det (Polynomial.evalRingHom t) (J_H3_mat_poly p)
  rw [hmap]
  congr 1; ext r j
  fin_cases r <;> simp [J_H3_mat_poly, J_H3_mat, J2_3_d, J6_3_d, J10_3_d, qdot3, Fin.sum_univ_three, eval_finset_sum_poly3]

private lemma natDegree_linear3_le_one (a b r : C3) :
    (∑ m : Fin 3, C (r m) * (C (a m) + C (b m) * X)).natDegree ≤ 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ => ?_
  calc (C (r m) * (C (a m) + C (b m) * X)).natDegree
      ≤ (C (r m)).natDegree + (C (a m) + C (b m) * X).natDegree := Polynomial.natDegree_mul_le
    _ ≤ 0 + ((C (a m)).natDegree ⊔ (C (b m) * X).natDegree) := by
        simp
    _ ≤ 1 := by
        simp only [zero_add, natDegree_C]
        exact max_le (by omega) (le_trans Polynomial.natDegree_mul_le (by simp))

private lemma natDegree_J_H3_line_le (a b : C3) :
    (J_H3_mat_poly (fun m => C (a m) + C (b m) * X)).det.natDegree ≤ 15 := by
  let p : Fin 3 → Polynomial ℂ := fun m => C (a m) + C (b m) * X
  have hp : ∀ m, (p m).natDegree ≤ 1 := fun m =>
    le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (le_trans Polynomial.natDegree_mul_le (by simp)))
  have hrow : ∀ r j : Fin 3, (J_H3_mat_poly p r j).natDegree ≤ ![1, 5, 9] r := by
    intro r j; fin_cases r
    · change (J_H3_mat_poly p 0 j).natDegree ≤ 1
      simp only [J_H3_mat_poly]
      exact le_trans Polynomial.natDegree_mul_le (by simpa using hp j)
    · change (J_H3_mat_poly p 1 j).natDegree ≤ 5
      simp only [J_H3_mat_poly]
      refine le_trans Polynomial.natDegree_mul_le ?_; simp only [natDegree_C, zero_add]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      refine le_trans Polynomial.natDegree_mul_le ?_; simp only [natDegree_C, add_zero]
      exact le_trans Polynomial.natDegree_pow_le (by dsimp only [p]; have := natDegree_linear3_le_one a b (R15_C i); omega)
    · change (J_H3_mat_poly p 2 j).natDegree ≤ 9
      simp only [J_H3_mat_poly]
      refine le_trans Polynomial.natDegree_mul_le ?_; simp only [natDegree_C, zero_add]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      refine le_trans Polynomial.natDegree_mul_le ?_; simp only [natDegree_C, add_zero]
      exact le_trans Polynomial.natDegree_pow_le (by dsimp only [p]; have := natDegree_linear3_le_one a b (R15_C i); omega)
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  calc (Equiv.Perm.sign σ • ∏ r : Fin 3, J_H3_mat_poly p (σ r) r).natDegree
      ≤ (∏ r : Fin 3, J_H3_mat_poly p (σ r) r).natDegree := by
        cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
        | inl h => simp [h]
        | inr h => simp [h]
    _ ≤ ∑ r : Fin 3, (J_H3_mat_poly p (σ r) r).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ r : Fin 3, (![1, 5, 9] : Fin 3 → ℕ) (σ r) := Finset.sum_le_sum fun r _ => hrow (σ r) r
    _ = ∑ r : Fin 3, (![1, 5, 9] : Fin 3 → ℕ) r := Equiv.sum_comp σ _
    _ = 15 := by decide

private noncomputable def yCurve3Poly : Fin 3 → Polynomial ℂ
  | 0 => C (y0_3C 0) + X
  | 1 => C (y0_3C 1) + X ^ 2
  | 2 => C (y0_3C 2) + X ^ 3

private lemma yCurve3Poly_eval_zero (m : Fin 3) : (yCurve3Poly m).eval 0 = y0_3C m := by
  fin_cases m <;> simp [yCurve3Poly]

private lemma coeff_yCurve3Poly_linear (v : C3) (j : Fin 3) :
    (∑ m : Fin 3, C (v m) * yCurve3Poly m).coeff (j.val + 1) = v j := by
  fin_cases j <;>
    simp [Fin.sum_univ_three, yCurve3Poly, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]

/-- **Chevalley–Shephard–Todd Theorem for `H₃`:** vanishing of `det J(J₂, J₆, J₁₀)`
    forces `x ∈ ℂ³` onto at least one of the 15 `H₃` reflection mirrors `r · x = 0`. -/
theorem det_J_H3_eq_zero_imp_mirror {x : C3} (hdet : (J_H3_mat x).det = 0) :
    ∃ i : Fin 15, qdot3 (R15_C i) x = 0 := by
  by_contra hno
  push Not at hno
  let P_det : Polynomial ℂ := (J_H3_mat_poly yCurve3Poly).det
  have hP_det_ne : P_det ≠ 0 := by
    intro h0
    have he := congrArg (fun q => Polynomial.eval 0 q) h0
    rw [eval_J_H3_mat_poly] at he
    have hy : (fun i => (yCurve3Poly i).eval 0) = y0_3C := funext yCurve3Poly_eval_zero
    rw [hy, eval_zero] at he
    exact J_H3_det_y0_ne_zero he
  let P_mir : Fin 15 → Polynomial ℂ := fun w => ∑ m : Fin 3, C (R15_C w m) * yCurve3Poly m
  have hP_mir_ne : ∀ w : Fin 15, P_mir w ≠ 0 := fun w h0 => by
    have he := congrArg (fun q => Polynomial.eval 0 q) h0
    simp only [P_mir, eval_finset_sum_poly3, eval_mul, eval_C, yCurve3Poly_eval_zero, eval_zero] at he
    have hq : ∑ m : Fin 3, R15_C w m * y0_3C m = qdot3 (R15_C w) y0_3C := by simp [Fin.sum_univ_three, qdot3]
    rw [hq] at he
    exact y0_3_mirror_ne_zero w he
  let P_pair : Fin 15 → Fin 15 → Polynomial ℂ := fun w1 w2 =>
    ∑ m : Fin 3, C (qdot3 (R15_C w1) x * R15_C w2 m - qdot3 (R15_C w2) x * R15_C w1 m) * yCurve3Poly m
  have hP_pair_ne : ∀ w1 w2 : Fin 15, w1 ≠ w2 → P_pair w1 w2 ≠ 0 := by
    intro w1 w2 hne h0
    have hcoeff : ∀ j : Fin 3,
        qdot3 (R15_C w1) x * R15_C w2 j - qdot3 (R15_C w2) x * R15_C w1 j = 0 := by
      intro j
      have hc := congrArg (fun q : Polynomial ℂ => q.coeff (j.val + 1)) h0
      rw [coeff_yCurve3Poly_linear, coeff_zero] at hc
      exact hc
    apply R15_pairwise_noncollinear w2 w1 hne.symm
    refine ⟨qdot3 (R15_C w2) x / qdot3 (R15_C w1) x, fun j => ?_⟩
    have hj := hcoeff j; have h1ne := hno w1
    field_simp [h1ne]; linear_combination hj
  have : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  let badFinset : Finset ℂ :=
    P_det.roots.toFinset
      ∪ Finset.univ.biUnion (fun w : Fin 15 => (P_mir w).roots.toFinset)
      ∪ Finset.univ.biUnion (fun p : Fin 15 × Fin 15 =>
          if p.1 ≠ p.2 then (P_pair p.1 p.2).roots.toFinset else ∅)
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset badFinset
  have hs_det : P_det.eval s ≠ 0 := by
    intro h0; apply hs
    simp only [badFinset, Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hP_det_ne]
    left; left; exact h0
  have hs_mir : ∀ w : Fin 15, (P_mir w).eval s ≠ 0 := by
    intro w h0; apply hs
    simp only [badFinset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Multiset.mem_toFinset]
    left; right; exact ⟨w, (Polynomial.mem_roots (hP_mir_ne w)).mpr h0⟩
  have hs_pair : ∀ w1 w2 : Fin 15, w1 ≠ w2 → (P_pair w1 w2).eval s ≠ 0 := by
    intro w1 w2 hne h0; apply hs
    simp only [badFinset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    right; refine ⟨(w1, w2), ?_⟩
    simp [hne, Multiset.mem_toFinset, Polynomial.mem_roots (hP_pair_ne w1 w2 hne), h0]
  let y : C3 := fun m => (yCurve3Poly m).eval s
  have hy_det : (J_H3_mat y).det ≠ 0 := by simpa [P_det, eval_J_H3_mat_poly, y] using hs_det
  have hy_mir : ∀ w : Fin 15, qdot3 (R15_C w) y ≠ 0 := fun w => by
    simpa [P_mir, eval_finset_sum_poly3, y, qdot3, Fin.sum_univ_three] using hs_mir w
  have hy_pair : ∀ w1 w2 : Fin 15, w1 ≠ w2 →
      qdot3 (R15_C w1) x * qdot3 (R15_C w2) y ≠ qdot3 (R15_C w2) x * qdot3 (R15_C w1) y := by
    intro w1 w2 hne heq
    apply hs_pair w1 w2 hne
    simp only [P_pair, eval_finset_sum_poly3, eval_mul, eval_C]
    have hexp : ∑ m : Fin 3,
        (qdot3 (R15_C w1) x * R15_C w2 m - qdot3 (R15_C w2) x * R15_C w1 m) * y m =
        qdot3 (R15_C w1) x * qdot3 (R15_C w2) y - qdot3 (R15_C w2) x * qdot3 (R15_C w1) y := by
      simp [Fin.sum_univ_three, qdot3]; ring
    change ∑ m : Fin 3,
        (qdot3 (R15_C w1) x * R15_C w2 m - qdot3 (R15_C w2) x * R15_C w1 m) * y m = 0
    rw [hexp, heq, sub_self]
  let Q : Polynomial ℂ := (J_H3_mat_poly (fun m => C (x m) + C (y m) * X)).det
  have hQ_eval : ∀ u : ℂ, Q.eval u = (J_H3_mat (fun m => x m + u * y m)).det := fun u => by
    rw [eval_J_H3_mat_poly]
    exact congrArg (fun z => (J_H3_mat z).det) (funext fun m => by simp only [eval_add, eval_mul, eval_C, eval_X]; ring)
  have hQ_deg : Q.natDegree ≤ 15 := natDegree_J_H3_line_le x y
  let uRoot : Fin 15 → ℂ := fun w => -qdot3 (R15_C w) x / qdot3 (R15_C w) y
  have huRoot_ne0 : ∀ w : Fin 15, uRoot w ≠ 0 := fun w =>
    div_ne_zero (neg_ne_zero.mpr (hno w)) (hy_mir w)
  have huRoot_inj : Function.Injective uRoot := by
    intro w1 w2 h; by_contra hne; apply hy_pair w1 w2 hne
    have hcross := (div_eq_div_iff (hy_mir w1) (hy_mir w2)).mp h
    linear_combination -hcross
  have hQ_root_0 : Q.eval 0 = 0 := by rw [hQ_eval]; simpa using hdet
  have hQ_root_w : ∀ w : Fin 15, Q.eval (uRoot w) = 0 := fun w => by
    rw [hQ_eval]
    apply J_H3_det_eq_zero_of_mirror w
    have hlin : qdot3 (R15_C w) (fun m => x m + uRoot w * y m) =
        qdot3 (R15_C w) x + uRoot w * qdot3 (R15_C w) y := by simp [qdot3]; ring
    rw [hlin]; unfold uRoot; rw [div_mul_cancel₀ _ (hy_mir w)]; ring
  have hQ_zero : Q = 0 := by
    by_contra hQne
    let R : Finset ℂ := insert 0 (Finset.univ.image uRoot)
    have hR_card : R.card = 16 := by
      rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ huRoot_inj, Finset.card_fin]
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun w h => huRoot_ne0 w h
    have hR_sub : R ⊆ Q.roots.toFinset := by
      intro r hr
      simp only [Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot]
      simp only [R, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hr
      rcases hr with rfl | ⟨w, rfl⟩
      · exact hQ_root_0
      · exact hQ_root_w w
    have hle1 : R.card ≤ Q.roots.toFinset.card := Finset.card_le_card hR_sub
    have hle2 : Q.roots.toFinset.card ≤ Q.roots.card := Multiset.toFinset_card_le _
    have hle3 : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
    omega
  let P : Polynomial ℂ := (J_H3_mat_poly (fun m => C (y m) + C (x m) * X)).det
  have hP_eval : ∀ t : ℂ, P.eval t = (J_H3_mat (fun m => y m + t * x m)).det := fun t => by
    rw [eval_J_H3_mat_poly]
    exact congrArg (fun z => (J_H3_mat z).det) (funext fun m => by simp only [eval_add, eval_mul, eval_C, eval_X]; ring)
  have hP_vanish : ∀ t : ℂ, t ≠ 0 → P.eval t = 0 := fun t ht => by
    rw [hP_eval]
    have hscale : (fun m => y m + t * x m) = fun m => t * (x m + t⁻¹ * y m) := by
      ext m; rw [mul_add, ← mul_assoc, mul_inv_cancel₀ ht, one_mul, add_comm]
    rw [hscale, J_H3_det_smul, ← hQ_eval t⁻¹, hQ_zero, eval_zero, mul_zero]
  have hP_zero : P = 0 := by
    by_contra hPne
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (insert (0 : ℂ) P.roots.toFinset)
    simp only [Finset.mem_insert, Multiset.mem_toFinset, Polynomial.mem_roots hPne,
      Polynomial.IsRoot, not_or] at ht
    exact ht.2 (hP_vanish t ht.1)
  have hP0 := congrArg (fun q => Polynomial.eval 0 q) hP_zero
  rw [hP_eval, eval_zero] at hP0
  exact hy_det (by simpa using hP0)


/-- Exact 2nd-order chain rule on `{x₄ = 0}` at any face-interior critical point where
    `S32_H3_d2 = S32_H3_d6 = S32_H3_d10 = 0`:
    `S32_dd j l (embed3 x) = (J_H3(x)ᵀ * H_S32_H3(J2, J6, J10) * J_H3(x))_{j,l}`. -/
theorem S32_dd_parallel_of_crit {x : C3}
    (hd2 : S32_H3_d2 (J2_3 x) (J6_3 x) (J10_3 x) = 0)
    (hd6 : S32_H3_d6 (J2_3 x) (J6_3 x) (J10_3 x) = 0)
    (hd10 : S32_H3_d10 (J2_3 x) (J6_3 x) (J10_3 x) = 0)
    (j l : Fin 3) :
    S32_dd ⟨j.val, by omega⟩ ⟨l.val, by omega⟩ (embed3 x) =
      ∑ a : Fin 3, ∑ b : Fin 3,
        J_H3_mat x a j * H_S32_H3 (J2_3 x) (J6_3 x) (J10_3 x) a b * J_H3_mat x b l := by
  have hL : HasDerivAt (fun t => S32_d ⟨j.val, by omega⟩ (embed3 (upd3 x l t)))
      (S32_dd ⟨j.val, by omega⟩ ⟨l.val, by omega⟩ (embed3 x)) (x l) := by
    have h := hasDerivAt_S32_d (embed3 x) ⟨j.val, by omega⟩ ⟨l.val, by omega⟩
    have hx : embed3 x ⟨l.val, by omega⟩ = x l := by fin_cases l <;> rfl
    rw [hx] at h
    convert h using 1
    ext t; rw [embed3_upd3]
  have hfun : (fun t => S32_d ⟨j.val, by omega⟩ (embed3 (upd3 x l t))) =
      fun t =>
        S32_H3_d2 (J2_3 (upd3 x l t)) (J6_3 (upd3 x l t)) (J10_3 (upd3 x l t)) * J2_3_d j (upd3 x l t)
        + S32_H3_d6 (J2_3 (upd3 x l t)) (J6_3 (upd3 x l t)) (J10_3 (upd3 x l t)) * J6_3_d j (upd3 x l t)
        + S32_H3_d10 (J2_3 (upd3 x l t)) (J6_3 (upd3 x l t)) (J10_3 (upd3 x l t)) * J10_3_d j (upd3 x l t) := by
    ext t; exact S32_d_embed3 (upd3 x l t) j
  rw [hfun] at hL
  have hJ2 := hasDerivAt_J2_3 x l
  have hJ6 := hasDerivAt_J6_3 x l
  have hJ10 := hasDerivAt_J10_3 x l
  have hsd2 := hasDerivAt_S32_H3_d2 hJ2 hJ6 hJ10
  have hsd6 := hasDerivAt_S32_H3_d6 hJ2 hJ6 hJ10
  have hsd10 := hasDerivAt_S32_H3_d10 hJ2 hJ6 hJ10
  have h2d := hasDerivAt_J2_3_d x j l
  obtain ⟨D6, h6d⟩ := hasDerivAt_J6_3_d x j l
  obtain ⟨D10, h10d⟩ := hasDerivAt_J10_3_d x j l
  have hR := hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_mul' hsd2 h2d) (hasDerivAt_mul' hsd6 h6d)) (hasDerivAt_mul' hsd10 h10d)
  simp only [upd3, Function.update_eq_self, hd2, hd6, hd10] at hR
  have heq := hL.unique hR
  rw [heq]
  simp only [Fin.sum_univ_three, J_H3_mat, H_S32_H3]
  ring

/-- Exact `∂²S₃₂/∂x₃²` on the line `![1, y, 0]` (`{x₃ = x₄ = 0}`). -/
noncomputable def J6_xx_line (t : ℂ) : ℂ :=
  ((195 + 15 * s5C) / 16) * t ^ 2 + (135 / 4 : ℂ) * t + ((195 - 15 * s5C) / 16)

noncomputable def J10_xx_line (t : ℂ) : ℂ :=
  ((765 + 135 * s5C) / 64) * t ^ 4 + (315 / 4 : ℂ) * t ^ 3
    + (1575 / 16 : ℂ) * t ^ 2 + (315 / 4 : ℂ) * t + ((765 - 135 * s5C) / 64)

theorem S32_dd_22_line (y : ℂ) :
    let x : C3 := ![1, y, 0]
    S32_dd 2 2 (embed3 x) =
      2 * S32_H3_d2 (J2_3 x) (J6_3 x) (J10_3 x)
      + J6_xx_line (y ^ 2) * S32_H3_d6 (J2_3 x) (J6_3 x) (J10_3 x)
      + J10_xx_line (y ^ 2) * S32_H3_d10 (J2_3 x) (J6_3 x) (J10_3 x) := by
  intro x
  have hL : HasDerivAt (fun s => S32_d 2 (embed3 (upd3 x 2 s))) (S32_dd 2 2 (embed3 x)) 0 := by
    have h := hasDerivAt_S32_d (embed3 x) 2 2
    have hx : embed3 x 2 = 0 := rfl
    rw [hx] at h
    have hupd : ∀ s : ℂ, embed3 (upd3 x 2 s) = upd (embed3 x) 2 s := fun s => by
      ext i; fin_cases i <;> simp [embed3, upd3, upd, Function.update]
    simp_rw [hupd]; exact h
  have hfun : (fun s => S32_d 2 (embed3 (upd3 x 2 s))) =
      fun s =>
        S32_H3_d2 (J2_3 (upd3 x 2 s)) (J6_3 (upd3 x 2 s)) (J10_3 (upd3 x 2 s)) * J2_3_d 2 (upd3 x 2 s)
        + S32_H3_d6 (J2_3 (upd3 x 2 s)) (J6_3 (upd3 x 2 s)) (J10_3 (upd3 x 2 s)) * J6_3_d 2 (upd3 x 2 s)
        + S32_H3_d10 (J2_3 (upd3 x 2 s)) (J6_3 (upd3 x 2 s)) (J10_3 (upd3 x 2 s)) * J10_3_d 2 (upd3 x 2 s) := by
    ext s; exact S32_d_embed3 (upd3 x 2 s) 2
  rw [hfun] at hL
  have hJ6_d_eq : ∀ s : ℂ, J6_3_d 2 (upd3 x 2 s) =
      (105 / 8 : ℂ) * s ^ 5
      + (((195 + 15 * s5C) / 8) + ((195 - 15 * s5C) / 8) * y ^ 2) * s ^ 3
      + J6_xx_line (y ^ 2) * s := by
    intro s
    have h1 := hasDerivAt_J6_3 (upd3 x 2 s) 2
    have hupd : ∀ t : ℂ, upd3 (upd3 x 2 s) 2 t = ![1, y, t] := fun t => by
      ext i; fin_cases i <;> simp [upd3, x, Function.update]
    have hEq : (fun t => J6_3 (upd3 (upd3 x 2 s) 2 t)) =
        fun t => ((35 / 16 : ℂ) * t ^ 6
          + (((195 + 15 * s5C) / 32) + ((195 - 15 * s5C) / 32) * y ^ 2) * t ^ 4
          + (J6_xx_line (y ^ 2) / 2) * t ^ 2
          + J6_uvw 1 (y ^ 2) 0) := funext fun t => by
      rw [hupd t, J6_3_eq_uvw]; simp [J6_uvw, J6_xx_line]; ring
    have hs : upd3 x 2 s 2 = s := by simp [upd3]
    rw [hEq, hs] at h1
    have hid := hasDerivAt_id' s
    have h2 : HasDerivAt (fun t : ℂ => (35 / 16 : ℂ) * t ^ 6
          + (((195 + 15 * s5C) / 32) + ((195 - 15 * s5C) / 32) * y ^ 2) * t ^ 4
          + (J6_xx_line (y ^ 2) / 2) * t ^ 2
          + J6_uvw 1 (y ^ 2) 0)
        ((105 / 8 : ℂ) * s ^ 5
          + (((195 + 15 * s5C) / 8) + ((195 - 15 * s5C) / 8) * y ^ 2) * s ^ 3
          + J6_xx_line (y ^ 2) * s) s := by
      have p1 := (hasDerivAt_pow' hid 6).const_mul (35 / 16 : ℂ)
      have p2 := (hasDerivAt_pow' hid 4).const_mul (((195 + 15 * s5C) / 32) + ((195 - 15 * s5C) / 32) * y ^ 2)
      have p3 := (hasDerivAt_pow' hid 2).const_mul (J6_xx_line (y ^ 2) / 2)
      convert (hasDerivAt_add' (hasDerivAt_add' p1 p2) p3).add_const (J6_uvw 1 (y ^ 2) 0) using 1
      ring
    exact h1.unique h2
  have hJ10_d_eq : ∀ s : ℂ, J10_3_d 2 (upd3 x 2 s) =
      (475 / 32 : ℂ) * s ^ 9
      + (((765 + 135 * s5C) / 16) + ((765 - 135 * s5C) / 16) * y ^ 2) * s ^ 7
      + (3 * ((735 + 105 * s5C) / 32) + 3 * ((735 - 105 * s5C) / 32) * y ^ 4 + (945 / 4 : ℂ) * y ^ 2) * s ^ 5
      + (2 * ((735 + 105 * s5C) / 32) * y ^ 6 + 2 * ((735 - 105 * s5C) / 32) + (1575 / 8 : ℂ) * (y ^ 4 + y ^ 2)) * s ^ 3
      + J10_xx_line (y ^ 2) * s := by
    intro s
    have h1 := hasDerivAt_J10_3 (upd3 x 2 s) 2
    have hupd : ∀ t : ℂ, upd3 (upd3 x 2 s) 2 t = ![1, y, t] := fun t => by
      ext i; fin_cases i <;> simp [upd3, x, Function.update]
    have hEq : (fun t => J10_3 (upd3 (upd3 x 2 s) 2 t)) =
        fun t => ((95 / 64 : ℂ) * t ^ 10
          + (((765 + 135 * s5C) / 128) + ((765 - 135 * s5C) / 128) * y ^ 2) * t ^ 8
          + (((735 + 105 * s5C) / 64) + ((735 - 105 * s5C) / 64) * y ^ 4 + (315 / 8 : ℂ) * y ^ 2) * t ^ 6
          + (((735 + 105 * s5C) / 64) * y ^ 6 + ((735 - 105 * s5C) / 64) + (1575 / 32 : ℂ) * (y ^ 4 + y ^ 2)) * t ^ 4
          + (J10_xx_line (y ^ 2) / 2) * t ^ 2
          + J10_uvw 1 (y ^ 2) 0) := funext fun t => by
      rw [hupd t, J10_3_eq_uvw]; simp [J10_uvw, J10_xx_line]; ring
    have hs : upd3 x 2 s 2 = s := by simp [upd3]
    rw [hEq, hs] at h1
    have hid := hasDerivAt_id' s
    have h2 : HasDerivAt (fun t : ℂ => (95 / 64 : ℂ) * t ^ 10
          + (((765 + 135 * s5C) / 128) + ((765 - 135 * s5C) / 128) * y ^ 2) * t ^ 8
          + (((735 + 105 * s5C) / 64) + ((735 - 105 * s5C) / 64) * y ^ 4 + (315 / 8 : ℂ) * y ^ 2) * t ^ 6
          + (((735 + 105 * s5C) / 64) * y ^ 6 + ((735 - 105 * s5C) / 64) + (1575 / 32 : ℂ) * (y ^ 4 + y ^ 2)) * t ^ 4
          + (J10_xx_line (y ^ 2) / 2) * t ^ 2
          + J10_uvw 1 (y ^ 2) 0)
        ((475 / 32 : ℂ) * s ^ 9
          + (((765 + 135 * s5C) / 16) + ((765 - 135 * s5C) / 16) * y ^ 2) * s ^ 7
          + (3 * ((735 + 105 * s5C) / 32) + 3 * ((735 - 105 * s5C) / 32) * y ^ 4 + (945 / 4 : ℂ) * y ^ 2) * s ^ 5
          + (2 * ((735 + 105 * s5C) / 32) * y ^ 6 + 2 * ((735 - 105 * s5C) / 32) + (1575 / 8 : ℂ) * (y ^ 4 + y ^ 2)) * s ^ 3
          + J10_xx_line (y ^ 2) * s) s := by
      have p1 := (hasDerivAt_pow' hid 10).const_mul (95 / 64 : ℂ)
      have p2 := (hasDerivAt_pow' hid 8).const_mul (((765 + 135 * s5C) / 128) + ((765 - 135 * s5C) / 128) * y ^ 2)
      have p3 := (hasDerivAt_pow' hid 6).const_mul (((735 + 105 * s5C) / 64) + ((735 - 105 * s5C) / 64) * y ^ 4 + (315 / 8 : ℂ) * y ^ 2)
      have p4 := (hasDerivAt_pow' hid 4).const_mul (((735 + 105 * s5C) / 64) * y ^ 6 + ((735 - 105 * s5C) / 64) + (1575 / 32 : ℂ) * (y ^ 4 + y ^ 2))
      have p5 := (hasDerivAt_pow' hid 2).const_mul (J10_xx_line (y ^ 2) / 2)
      convert (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' p1 p2) p3) p4) p5).add_const (J10_uvw 1 (y ^ 2) 0) using 1
      ring
    exact h1.unique h2
  have h2d0 : HasDerivAt (fun s => J2_3_d 2 (upd3 x 2 s)) 2 0 := by
    have h := hasDerivAt_J2_3_d x 2 2
    simpa [x] using h
  have h6d0 : HasDerivAt (fun s => J6_3_d 2 (upd3 x 2 s)) (J6_xx_line (y ^ 2)) 0 := by
    simp_rw [hJ6_d_eq]
    have hs := hasDerivAt_id' (0 : ℂ)
    have p1 := (hasDerivAt_pow' hs 5).const_mul (105 / 8 : ℂ)
    have p2 := (hasDerivAt_pow' hs 3).const_mul (((195 + 15 * s5C) / 8) + ((195 - 15 * s5C) / 8) * y ^ 2)
    have p3 := hs.const_mul (J6_xx_line (y ^ 2))
    convert hasDerivAt_add' (hasDerivAt_add' p1 p2) p3 using 1
    ring
  have h10d0 : HasDerivAt (fun s => J10_3_d 2 (upd3 x 2 s)) (J10_xx_line (y ^ 2)) 0 := by
    simp_rw [hJ10_d_eq]
    have hs := hasDerivAt_id' (0 : ℂ)
    have p1 := (hasDerivAt_pow' hs 9).const_mul (475 / 32 : ℂ)
    have p2 := (hasDerivAt_pow' hs 7).const_mul (((765 + 135 * s5C) / 16) + ((765 - 135 * s5C) / 16) * y ^ 2)
    have p3 := (hasDerivAt_pow' hs 5).const_mul (3 * ((735 + 105 * s5C) / 32) + 3 * ((735 - 105 * s5C) / 32) * y ^ 4 + (945 / 4 : ℂ) * y ^ 2)
    have p4 := (hasDerivAt_pow' hs 3).const_mul (2 * ((735 + 105 * s5C) / 32) * y ^ 6 + 2 * ((735 - 105 * s5C) / 32) + (1575 / 8 : ℂ) * (y ^ 4 + y ^ 2))
    have p5 := hs.const_mul (J10_xx_line (y ^ 2))
    convert hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' p1 p2) p3) p4) p5 using 1
    ring
  have hJ2 := hasDerivAt_J2_3 x 2
  have hJ6 := hasDerivAt_J6_3 x 2
  have hJ10 := hasDerivAt_J10_3 x 2
  have hx2 : x 2 = 0 := rfl
  rw [hx2] at hJ2 hJ6 hJ10
  have hsd2 := hasDerivAt_S32_H3_d2 hJ2 hJ6 hJ10
  have hsd6 := hasDerivAt_S32_H3_d6 hJ2 hJ6 hJ10
  have hsd10 := hasDerivAt_S32_H3_d10 hJ2 hJ6 hJ10
  have hR := hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_mul' hsd2 h2d0) (hasDerivAt_mul' hsd6 h6d0)) (hasDerivAt_mul' hsd10 h10d0)
  have hupd0 : upd3 x 2 0 = x := by ext i; fin_cases i <;> simp [upd3, x, Function.update]
  have hj20 : J2_3_d 2 x = 0 := by simp [J2_3_d, x]
  have hj60 : J6_3_d 2 x = 0 := by
    have := hJ6_d_eq 0; rw [hupd0] at this; simpa using this
  have hj100 : J10_3_d 2 x = 0 := by
    have := hJ10_d_eq 0; rw [hupd0] at this; simpa using this
  rw [hupd0, hj20, hj60, hj100] at hR
  have heq := hL.unique hR
  rw [heq]; ring


end Dotriacontic12600
