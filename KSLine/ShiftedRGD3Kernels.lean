/-
Copyright (c) 2026 Root Bit Estimation Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Root Bit Estimation Contributors
-/
import Foundation.PostEdgeLadderAllD
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Pure First-Year Calculus `d = 3` Shifted-RG Kernel Bounds (Self-Contained, Zero `TriModel`)

Pure real-algebra and first-year calculus kernel theorems for the ternary (`d = 3`) Shifted-RG
proof, extracted cleanly on top of `Foundation.PostEdgeLadderAllD`'s shared `mergeD`, `mergeX`, `kernQ2`,
`kernQ3`, `kernQ4` definitions. Used by `TricriticalUpperCurvatureD3.lean` to prove:
1. Exact ternary closed-KS-segment non-estimability (`not_estimableD_ks_closed_segment_d3`) and
   boundary continuity at `q₃*` (`continuousAt_pCritD_qStarD_d3`) inside `DTreeModel`;
2. Off-KS Phase-1 global trapping and exact tricritical quadratic takeoff curvature
   `C_tri^(3) = (27 + 9 √3) / 16` (`pCritD_tricritical_curvature_limit_d3`).
-/

namespace CataloguedProofsAllD.ShiftedRGD3Kernels

open CataloguedProofsAllD.PostEdgeLadderAllD

lemma sq_sqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma cube_sqrt3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
  rw [pow_succ, sq_sqrt3]

lemma pow4_sqrt3 : Real.sqrt 3 ^ 4 = 9 := by
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_sqrt3]; norm_num


/-- 1-line proof that `0 ≤ 1 + t a - a^2` and `0 ≤ 1 + t b - b^2` imply `-1 ≤ a b`. -/
lemma prod_ge_neg_one_of_quad {t a b : ℝ}
    (ha : 0 ≤ 1 + t * a - a ^ 2) (hb : 0 ≤ 1 + t * b - b ^ 2) : -1 ≤ a * b := by
  rcases le_or_gt 0 a with ha0 | ha0 <;> rcases le_or_gt 0 b with hb0 | hb0
  · nlinarith [mul_nonneg ha0 hb0]
  · set c := -b
    have hc : 0 < c := by linarith
    have hcb : 0 ≤ 1 - t * c - c ^ 2 := by dsimp [c]; linarith
    have hid : c * (1 + t * a - a ^ 2) + a * (1 - t * c - c ^ 2) = (a + c) * (1 - a * c) := by
      ring
    have hnn : 0 ≤ (a + c) * (1 - a * c) := by rw [← hid]; nlinarith
    have hac : 0 < a + c := by linarith
    have h1 : 0 ≤ 1 - a * c := nonneg_of_mul_nonneg_right hnn hac
    dsimp [c] at h1; linarith
  · set c := -a
    have hc : 0 < c := by linarith
    have hca : 0 ≤ 1 - t * c - c ^ 2 := by dsimp [c]; linarith
    have hid : c * (1 + t * b - b ^ 2) + b * (1 - t * c - c ^ 2) = (b + c) * (1 - b * c) := by
      ring
    have hnn : 0 ≤ (b + c) * (1 - b * c) := by rw [← hid]; nlinarith
    have hbc : 0 < b + c := by linarith
    have h1 : 0 ≤ 1 - b * c := nonneg_of_mul_nonneg_right hnn hbc
    dsimp [c] at h1; linarith
  · nlinarith [mul_pos_of_neg_of_neg ha0 hb0]

/-- Post-edge box bounds from `0 ≤ 1/3 + (t/√3) x - x^2` and `0 ≤ t`, `t^2 ≤ 2`. -/
lemma abs_le_six_fifths_of_q3 {t x : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 1 / 3 + t / Real.sqrt 3 * x - x ^ 2) :
    -(3 / 5 : ℝ) ≤ x ∧ |x| ≤ 6 / 5 := by
  have h3 := sq_sqrt3
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hlo : -(3 / 5 : ℝ) ≤ x := by
    by_contra hlt
    push Not at hlt
    have htx : t / Real.sqrt 3 * x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg ht0 (le_of_lt h3_pos)) (by linarith)
    nlinarith
  have habs : |x| ≤ 6 / 5 := by
    by_contra hgt
    push Not at hgt
    have hx2 : (6 / 5 : ℝ) ^ 2 < x ^ 2 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
    have hle : x ^ 2 - 1 / 3 ≤ t / Real.sqrt 3 * x := by linarith
    have hnn : 0 ≤ x ^ 2 - 1 / 3 := by linarith
    have hsq1 : (x ^ 2 - 1 / 3) ^ 2 ≤ (t / Real.sqrt 3 * x) ^ 2 := by nlinarith
    have hsq2 : (t / Real.sqrt 3 * x) ^ 2 ≤ (2 / 3 : ℝ) * x ^ 2 := by
      rw [mul_pow, div_pow, h3]
      nlinarith [sq_nonneg x]
    have hid : (x ^ 2 - 1 / 3) ^ 2 - (2 / 3 : ℝ) * x ^ 2 =
        (x ^ 2 - (6 / 5 : ℝ) ^ 2) * (x ^ 2 + 8 / 75) + 1489 / 5625 := by ring
    nlinarith
  exact ⟨hlo, habs⟩

/-- Pre-edge quadratic positivity `0 ≤ 1 + t x - x^2` from `0 ≤ 1/3 + (t/√3) x - x^2`. -/
lemma pre_quad_of_q3 {t x : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 1 / 3 + t / Real.sqrt 3 * x - x ^ 2) : 0 ≤ 1 + t * x - x ^ 2 := by
  have ⟨hlo, _⟩ := abs_le_six_fifths_of_q3 ht0 ht2 hx
  have h3 := sq_sqrt3
  have h3_ge1 : (1 : ℝ) ≤ Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have h3_le2 : Real.sqrt 3 ≤ 2 := by nlinarith [Real.sqrt_nonneg 3]
  have ht_le : t ≤ 3 / 2 := by nlinarith
  have hinv_le1 : 1 / Real.sqrt 3 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact h3_ge1
  have hinv_ge : 1 / 2 ≤ 1 / Real.sqrt 3 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have h1m : 0 ≤ 1 - 1 / Real.sqrt 3 := by linarith
  have h1m_le : 1 - 1 / Real.sqrt 3 ≤ 1 / 2 := by linarith
  have hdiff : 1 + t * x - x ^ 2 =
      (1 / 3 + t / Real.sqrt 3 * x - x ^ 2) + 2 / 3 + (1 - 1 / Real.sqrt 3) * t * x := by ring
  rw [hdiff]
  rcases le_or_gt 0 x with hx0 | hx0
  · have : 0 ≤ (1 - 1 / Real.sqrt 3) * t * x := by positivity
    linarith
  · have htx : -(9 / 20 : ℝ) ≤ (1 - 1 / Real.sqrt 3) * t * x := by
      have h1 : (1 - 1 / Real.sqrt 3) * t ≤ 3 / 4 := by nlinarith
      nlinarith
    linarith

/-- Product lower bound `-1/3 ≤ x₁ x₂` (hence `2/3 ≤ D₂(x₁, x₂)`) on post-edge support. -/
lemma mergeD_ge_two_thirds_of_q3 {t x y : ℝ}
    (hx : 0 ≤ 1 / 3 + t / Real.sqrt 3 * x - x ^ 2)
    (hy : 0 ≤ 1 / 3 + t / Real.sqrt 3 * y - y ^ 2) : 2 / 3 ≤ mergeD x y := by
  have h3 := sq_sqrt3
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hwx : 0 ≤ 1 + t * (Real.sqrt 3 * x) - (Real.sqrt 3 * x) ^ 2 := by
    have : 1 + t * (Real.sqrt 3 * x) - (Real.sqrt 3 * x) ^ 2 =
        3 * (1 / 3 + t / Real.sqrt 3 * x - x ^ 2) := by
      field_simp [ne_of_gt h3_pos]; ring_nf; simp only [sq_sqrt3, cube_sqrt3]; ring
    linarith
  have hwy : 0 ≤ 1 + t * (Real.sqrt 3 * y) - (Real.sqrt 3 * y) ^ 2 := by
    have : 1 + t * (Real.sqrt 3 * y) - (Real.sqrt 3 * y) ^ 2 =
        3 * (1 / 3 + t / Real.sqrt 3 * y - y ^ 2) := by
      field_simp [ne_of_gt h3_pos]; ring_nf; simp only [sq_sqrt3, cube_sqrt3]; ring
    linarith
  have hprod := prod_ge_neg_one_of_quad hwx hwy
  have heq : (Real.sqrt 3 * x) * (Real.sqrt 3 * y) = 3 * (x * y) := by
    calc (Real.sqrt 3 * x) * (Real.sqrt 3 * y) = Real.sqrt 3 ^ 2 * (x * y) := by ring
      _ = 3 * (x * y) := by rw [h3]
  rw [heq] at hprod
  unfold mergeD; linarith

/-- Product lower bound `2/5 ≤ D₂(x̃, y)` on `0 ≤ 1 + t x̃ - x̃^2` and
`0 ≤ 1/3 + (t/√3) y - y^2`. -/
lemma mergeD_mid_ge_two_fifths {t x y : ℝ}
    (hx : 0 ≤ 1 + t * x - x ^ 2)
    (hy : 0 ≤ 1 / 3 + t / Real.sqrt 3 * y - y ^ 2) : 2 / 5 ≤ mergeD x y := by
  have h3 := sq_sqrt3
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hwy : 0 ≤ 1 + t * (Real.sqrt 3 * y) - (Real.sqrt 3 * y) ^ 2 := by
    have : 1 + t * (Real.sqrt 3 * y) - (Real.sqrt 3 * y) ^ 2 =
        3 * (1 / 3 + t / Real.sqrt 3 * y - y ^ 2) := by
      field_simp [ne_of_gt h3_pos]; ring_nf; simp only [sq_sqrt3, cube_sqrt3]; ring
    linarith
  have hprod := prod_ge_neg_one_of_quad hx hwy
  have h3_ge : (5 / 3 : ℝ) ≤ Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have hxy : -(3 / 5 : ℝ) ≤ x * y := by
    have : -1 ≤ Real.sqrt 3 * (x * y) := by linarith
    rcases le_or_gt 0 (x * y) with hnn | hneg
    · linarith
    · nlinarith
  unfold mergeD; linarith


/-- Exact monotonicity of `mergeX` in each argument on `0 ≤ 1 + t x - x^2`. -/
lemma mergeX_mono_left {t x1 x1' x2 : ℝ}
    (hD1 : 0 < 1 + x1 * x2) (hD1' : 0 < 1 + x1' * x2)
    (hx2 : 0 ≤ 1 + t * x2 - x2 ^ 2) (hle : x1 ≤ x1') :
    mergeX t x1 x2 ≤ mergeX t x1' x2 := by
  unfold mergeX
  have hdiff : (x1' + x2 + t * x1' * x2) / (1 + x1' * x2) -
      (x1 + x2 + t * x1 * x2) / (1 + x1 * x2) =
      (x1' - x1) * (1 + t * x2 - x2 ^ 2) / ((1 + x1' * x2) * (1 + x1 * x2)) := by
    rw [div_sub_div _ _ (ne_of_gt hD1') (ne_of_gt hD1)]; ring
  have hnn : 0 ≤ (x1' - x1) * (1 + t * x2 - x2 ^ 2) / ((1 + x1' * x2) * (1 + x1 * x2)) :=
    div_nonneg (mul_nonneg (by linarith) hx2) (mul_pos hD1' hD1).le
  linarith

lemma mergeX_comm (t x1 x2 : ℝ) : mergeX t x1 x2 = mergeX t x2 x1 := by
  unfold mergeX; ring


/-! ### Part III: 4-Case Chalkboard Proof of Inequality (I) & Linear Shift Range -/

/-- **Inequality (I) — Exact 4-Line Chalkboard Proof for Pre-Edge 2-Child Merges:**
For ALL `x, y` with `1 + t x - x^2 ≥ 0`, `1 + t y - y^2 ≥ 0`, `t^2 ≤ 2`, and `1 + x y > 0`,
`kernQ2 t x y ≤ -2 t (x + y) + 2 (x^2 + y^2)`. Works uniformly for BOTH `e ⋆ e` AND `ẽ ⋆ e`! -/
theorem ineq_I_merge2 {t x y : ℝ} (ht2 : t ^ 2 ≤ 2) (hD : 0 < 1 + x * y)
    (hx : 0 ≤ 1 + t * x - x ^ 2) (hy : 0 ≤ 1 + t * y - y ^ 2) :
    kernQ2 t x y ≤ -2 * t * (x + y) + 2 * (x ^ 2 + y ^ 2) := by
  unfold kernQ2
  rw [div_le_iff₀ hD]
  set D := 1 + x * y
  set v := t - (x + y)
  set gxy := (1 + t * x - x ^ 2) * (1 + t * y - y ^ 2)
  have hgxy : 0 ≤ gxy := mul_nonneg hx hy
  have hnum_vD : (-2 * t * (x + y) + 2 * (x ^ 2 + y ^ 2)) * D -
      (t ^ 2 - 2 * t * x - 2 * t * y + x ^ 2 + y ^ 2 - 2) =
      2 * D * (3 - 2 * D) - 2 * D * t * v + (2 * D - 1) * v ^ 2 := by
    dsimp [D, v]; ring
  have hgxy_vD : gxy = D ^ 2 + D * t * v - v ^ 2 := by dsimp [gxy, D, v]; ring
  suffices h : 0 ≤ 2 * D * (3 - 2 * D) - 2 * D * t * v + (2 * D - 1) * v ^ 2 by linarith
  rcases le_or_gt 1 D with hD1 | hD1
  · -- Case 1: D ≥ 1 (x y ≥ 0)
    have hid : 2 * D * (3 - 2 * D) - 2 * D * t * v + (2 * D - 1) * v ^ 2 =
        (2 - t ^ 2) * D + (x - y) ^ 2 * D + (D - 1) * v ^ 2 := by dsimp [D, v]; ring
    rw [hid]
    have h1 : 0 ≤ (2 - t ^ 2) * D := mul_nonneg (by linarith) hD.le
    have h2 : 0 ≤ (x - y) ^ 2 * D := mul_nonneg (sq_nonneg _) hD.le
    have h3 : 0 ≤ (D - 1) * v ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  · rcases le_or_gt (3 / 4 : ℝ) D with hD34 | hD34
    · -- Case 2: 3/4 ≤ D < 1
      have hpos : 0 < 2 * D - 1 := by linarith
      have hid : (2 * D - 1) * (2 * D * (3 - 2 * D) - 2 * D * t * v + (2 * D - 1) * v ^ 2) =
          ((2 * D - 1) * v - D * t) ^ 2 + D ^ 2 * (2 - t ^ 2) +
          2 * D * (1 - D) * (4 * D - 3) := by ring
      have hrhs : 0 ≤ ((2 * D - 1) * v - D * t) ^ 2 + D ^ 2 * (2 - t ^ 2) +
          2 * D * (1 - D) * (4 * D - 3) := by
        have h1 : 0 ≤ D ^ 2 * (2 - t ^ 2) := mul_nonneg (sq_nonneg _) (by linarith)
        have h2 : 0 ≤ 2 * D * (1 - D) * (4 * D - 3) := by
          have : 0 ≤ 1 - D := by linarith
          have : 0 ≤ 4 * D - 3 := by linarith
          positivity
        nlinarith [sq_nonneg ((2 * D - 1) * v - D * t)]
      nlinarith
    · rcases le_or_gt (1 / 2 : ℝ) D with hD12 | hD12
      · -- Case 3: 1/2 ≤ D < 3/4
        have hpos : 0 < 4 * D - 1 := by linarith
        have hid : 2 * (4 * D - 1) *
            ((2 * D * (3 - 2 * D) - 2 * D * t * v + (2 * D - 1) * v ^ 2) - (1 / 2) * gxy) =
            ((4 * D - 1) * v - (5 / 2) * D * t) ^ 2 + (25 / 4) * D ^ 2 * (2 - t ^ 2) +
            (1 / 2) * D * (72 * (D - 1 / 2) * (3 / 4 - D) + (3 / 4 - D) + 9 / 4) := by
          rw [hgxy_vD]; ring
        have hrhs : 0 ≤ ((4 * D - 1) * v - (5 / 2) * D * t) ^ 2 +
            (25 / 4) * D ^ 2 * (2 - t ^ 2) +
            (1 / 2) * D * (72 * (D - 1 / 2) * (3 / 4 - D) + (3 / 4 - D) + 9 / 4) := by
          have h1 : 0 ≤ (25 / 4) * D ^ 2 * (2 - t ^ 2) := by
            have : 0 ≤ 2 - t ^ 2 := by linarith only [ht2]
            positivity
          have h2 : 0 ≤ 72 * (D - 1 / 2) * (3 / 4 - D) + (3 / 4 - D) + 9 / 4 := by
            have ha : 0 ≤ D - 1 / 2 := by linarith only [hD12]
            have hb : 0 ≤ 3 / 4 - D := by linarith only [hD34]
            nlinarith only [ha, hb]
          have h3 : 0 ≤ (1 / 2) * D *
              (72 * (D - 1 / 2) * (3 / 4 - D) + (3 / 4 - D) + 9 / 4) := by positivity
          nlinarith only [sq_nonneg ((4 * D - 1) * v - (5 / 2) * D * t), h1, h3]
        nlinarith only [hid, hrhs, hpos, hgxy]
      · -- Case 4: 0 < D < 1/2
        have hid : 2 * D * (3 - 2 * D) - 2 * D * t * v + (2 * D - 1) * v ^ 2 =
            gxy + D * ((3 / 2) * (v - t) ^ 2 + (1 / 2) * v ^ 2 +
              (3 / 2) * (2 - t ^ 2) + (3 - 5 * D)) := by
          rw [hgxy_vD]; ring
        rw [hid]
        have h1 : 0 ≤ (3 / 2) * (v - t) ^ 2 + (1 / 2) * v ^ 2 +
            (3 / 2) * (2 - t ^ 2) + (3 - 5 * D) := by
          nlinarith [sq_nonneg (v - t), sq_nonneg v]
        nlinarith [mul_nonneg hD.le h1]


/-! ### Part III: Hölder-Conjugate Inequality (I) at `r = 3`, Shift Bounds, and Calculus Toolkit -/

lemma sqrt3_lo : (1732 / 1000 : ℝ) ≤ Real.sqrt 3 := by
  nlinarith only [sq_sqrt3, Real.sqrt_nonneg 3]

lemma sqrt3_hi : Real.sqrt 3 ≤ (17321 / 10000 : ℝ) := by
  nlinarith only [sq_sqrt3, Real.sqrt_nonneg 3]

lemma sq_sqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma sqrt2_lo : (14142 / 10000 : ℝ) ≤ Real.sqrt 2 := by
  nlinarith only [sq_sqrt2, Real.sqrt_nonneg 2]

lemma sqrt2_hi : Real.sqrt 2 ≤ (14143 / 10000 : ℝ) := by
  nlinarith only [sq_sqrt2, Real.sqrt_nonneg 2]

private lemma t_le_sqrt2 {t : ℝ} (ht2 : t ^ 2 ≤ 2) : t ≤ Real.sqrt 2 := by
  nlinarith only [ht2, sq_sqrt2, Real.sqrt_nonneg 2]

/-- **Hölder-Conjugate Inequality (I) at `r = 3` (`κ_x = 4/3, κ_y = 4`):**
For every `t ∈ [0, √2]`, intermediate merge score `x` (`4/5 + t x - x^2 ≥ 0`), and third child
score `y` (`1/3 + (t/√3) y - y^2 ≥ 0`),
`kernQ2 t x y ≤ -2 t (x + y) + (4/3) x^2 + 4 y^2`.
Reducing `κ_x` from `2` to `4/3` cuts the Step-2 quartic cascade onto Step 1 from `+(2/3) D₁,₄`
to `+(4/9) D₁,₄`, unlocking the exact 4-term resonant weights `(c₂, c₄) = (22/3, 3)`. -/
theorem ineq_I_merge2_holder_r3 {t x y : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 4 / 5 + t * x - x ^ 2) (hy : 0 ≤ 1 / 3 + t / Real.sqrt 3 * y - y ^ 2) :
    kernQ2 t x y ≤ -2 * t * (x + y) + (4 / 3 : ℝ) * x ^ 2 + 4 * y ^ 2 := by
  have hx_pre : 0 ≤ 1 + t * x - x ^ 2 := by linarith only [hx]
  have hD_ge := mergeD_mid_ge_two_fifths hx_pre hy
  have hD_pos : 0 < 1 + x * y := by unfold mergeD at hD_ge; linarith only [hD_ge]
  unfold kernQ2
  rw [div_le_iff₀ hD_pos]
  suffices h : 0 ≤ 3 * ((-2 * t * (x + y) + (4 / 3 : ℝ) * x ^ 2 + 4 * y ^ 2) * (1 + x * y) -
      (t ^ 2 - 2 * t * x - 2 * t * y + x ^ 2 + y ^ 2 - 2)) by linarith only [h]
  rcases le_or_gt 0 (x * y) with hxy | hxy
  · -- Case 1: `x * y ≥ 0` — exact 1-line sum of three nonnegative terms!
    have hid : 3 * ((-2 * t * (x + y) + (4 / 3 : ℝ) * x ^ 2 + 4 * y ^ 2) * (1 + x * y) -
        (t ^ 2 - 2 * t * x - 2 * t * y + x ^ 2 + y ^ 2 - 2)) =
        3 * (2 - t ^ 2) * (1 + x * y) + (1 + x * y) * (x - 3 * y) ^ 2 +
        3 * (x * y) * (t - x - y) ^ 2 := by ring
    rw [hid]
    have h1 : 0 ≤ 3 * (2 - t ^ 2) * (1 + x * y) := by nlinarith only [ht2, hD_pos]
    have h2 : 0 ≤ (1 + x * y) * (x - 3 * y) ^ 2 := mul_nonneg hD_pos.le (sq_nonneg _)
    have h3 : 0 ≤ 3 * (x * y) * (t - x - y) ^ 2 :=
      mul_nonneg (by linarith only [hxy]) (sq_nonneg _)
    linarith only [h1, h2, h3]
  · -- Case 2: `x * y < 0`
    have hid : 3 * ((-2 * t * (x + y) + (4 / 3 : ℝ) * x ^ 2 + 4 * y ^ 2) * (1 + x * y) -
        (t ^ 2 - 2 * t * x - 2 * t * y + x ^ 2 + y ^ 2 - 2)) =
        3 * (2 - t ^ 2) * (1 + x * y) + (1 + x * y) * (x + 3 * y) ^ 2 +
        (-3 * (x * y)) * ((4 / 5 + t * x - x ^ 2) + (1 / 3 + t / Real.sqrt 3 * y - y ^ 2) +
          (43 / 15 - t ^ 2 + 2 * x * y + t * x + (2 - 1 / Real.sqrt 3) * t * y)) := by ring
    rw [hid]
    have h1 : 0 ≤ 3 * (2 - t ^ 2) * (1 + x * y) := by nlinarith only [ht2, hD_pos]
    have h2 : 0 ≤ (1 + x * y) * (x + 3 * y) ^ 2 := mul_nonneg hD_pos.le (sq_nonneg _)
    have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h3_lo := sqrt3_lo
    have h3_hi := sqrt3_hi
    set r3 : ℝ := 1 / Real.sqrt 3
    have hr3_pos : 0 < r3 := div_pos one_pos h3_pos
    have hr3_sq : r3 ^ 2 = 1 / 3 := by dsimp [r3]; rw [div_pow, one_pow, sq_sqrt3]
    have hr3_lo : (5773 / 10000 : ℝ) ≤ r3 := by
      dsimp [r3]; rw [le_div_iff₀ h3_pos]; linarith only [h3_hi]
    have hr3_hi : r3 ≤ (5774 / 10000 : ℝ) := by
      dsimp [r3]; rw [div_le_iff₀ h3_pos]; linarith only [h3_lo]
    have hy' : 0 ≤ 1 / 3 + t * r3 * y - y ^ 2 := by
      have : t / Real.sqrt 3 * y = t * r3 * y := by dsimp [r3]; ring
      linarith only [hy, this]
    have hrem : 0 ≤ 43 / 15 - t ^ 2 + 2 * x * y + t * x + (2 - r3) * t * y := by
      rcases lt_or_ge 0 x with hx_pos | hx_le
      · -- Subcase 2a: `x > 0`, hence `y < 0`
        have hy_neg : y < 0 := by nlinarith only [hxy, hx_pos]
        have hy_sq : y ^ 2 ≤ 1 / 3 := by
          have : t * r3 * y ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht0 hr3_pos.le) hy_neg.le
          linarith only [hy', this]
        have hny_le : -y ≤ r3 := by nlinarith only [hy_sq, hr3_sq, hy_neg, hr3_pos]
        have htny : t * (-y) ≤ r3 := by
          have h1' : (t * r3) * (-y) ≤ 1 / 3 := by nlinarith only [hy', sq_nonneg y]
          have h2' : r3 * (t * (-y)) ≤ r3 * r3 := by nlinarith only [h1', hr3_sq]
          exact le_of_mul_le_mul_left h2' hr3_pos
        rcases le_or_gt 0 (t + 2 * y) with ht2y | ht2y
        · have hx_term : 0 ≤ x * (t + 2 * y) := mul_nonneg hx_pos.le ht2y
          have hty_b : (2 - r3) * (t * (-y)) ≤ (2 - r3) * r3 :=
            mul_le_mul_of_nonneg_left htny (by linarith only [hr3_hi])
          nlinarith only [ht2, hx_term, hty_b, hr3_lo, hr3_hi]
        · have ht_le : t ≤ 2 * r3 := by linarith only [ht2y, hny_le]
          have hx_le17 : x ≤ 17 / 10 := by
            have hq : x ^ 2 ≤ 4 / 5 + 2 * r3 * x := by nlinarith only [hx, ht_le, hx_pos]
            nlinarith only [hq, hr3_hi, hx_pos]
          have hx_term : (17 / 10 : ℝ) * (t + 2 * y) ≤ x * (t + 2 * y) := by
            nlinarith only [hx_le17, ht2y]
          have hty_term : (2 - r3) * t * (-r3) ≤ (2 - r3) * t * y := by
            have : 0 ≤ (2 - r3) * t := by nlinarith only [ht0, hr3_hi]
            nlinarith only [this, hny_le]
          have ht2_lin : t ^ 2 ≤ 2 * r3 * t := by nlinarith only [ht0, ht_le]
          nlinarith only [hx_term, hty_term, hny_le, ht0, ht_le, ht2_lin, hr3_lo, hr3_hi]
      · -- Subcase 2b: `x < 0`, hence `y > 0`
        have hx_neg : x < 0 := lt_of_le_of_ne hx_le (by rintro rfl; simp at hxy)
        have hy_pos : 0 < y := by nlinarith only [hxy, hx_neg]
        have htnx : t * (-x) ≤ 4 / 5 := by nlinarith only [hx, sq_nonneg x]
        rcases le_or_gt 0 ((2 - r3) * t + 2 * x) with hcoeff | hcoeff
        · have hy_term : 0 ≤ y * ((2 - r3) * t + 2 * x) := mul_nonneg hy_pos.le hcoeff
          linarith only [ht2, htnx, hy_term]
        · have hnx_gt : (71 / 100 : ℝ) * t ≤ -x := by nlinarith only [hcoeff, ht0, hr3_hi]
          have ht2_small : t ^ 2 ≤ 2 / 3 := by
            have h1' : (-x) ^ 2 + t * (-x) ≤ 4 / 5 := by linarith only [hx]
            nlinarith only [h1', hnx_gt, ht0]
          have hy_le910 : y ≤ 9 / 10 := by
            have ht_le : t ≤ 82 / 100 := by nlinarith only [ht2_small, ht0]
            have htr3 : t * r3 ≤ (82 / 100 : ℝ) * (5774 / 10000) :=
              mul_le_mul ht_le hr3_hi hr3_pos.le (by norm_num)
            have hq : y ^ 2 ≤ 1 / 3 + (82 / 100 : ℝ) * (5774 / 10000) * y := by
              nlinarith only [hy', htr3, hy_pos]
            nlinarith only [hq, hy_pos]
          have hy_term : (9 / 10 : ℝ) * ((2 - r3) * t + 2 * x) ≤
              y * ((2 - r3) * t + 2 * x) := by nlinarith only [hy_le910, hcoeff]
          have htx_b : x ^ 2 - 4 / 5 ≤ t * x := by linarith only [hx]
          have hsq : 0 ≤ (x + 9 / 10) ^ 2 := sq_nonneg _
          have ht_lin : 0 ≤ (9 / 10 : ℝ) * (2 - r3) * t := by nlinarith only [ht0, hr3_hi]
          nlinarith only [hy_term, htx_b, hsq, ht2_small, ht_lin]
    have hrem' : 0 ≤ 43 / 15 - t ^ 2 + 2 * x * y + t * x + (2 - 1 / Real.sqrt 3) * t * y := hrem
    have h3 : 0 ≤ (-3 * (x * y)) * ((4 / 5 + t * x - x ^ 2) +
        (1 / 3 + t / Real.sqrt 3 * y - y ^ 2) +
        (43 / 15 - t ^ 2 + 2 * x * y + t * x + (2 - 1 / Real.sqrt 3) * t * y)) :=
      mul_nonneg (by linarith only [hxy]) (by linarith only [hx, hy, hrem'])
    linarith only [h1, h2, h3]

/-- Exact linear-shift range `-t^2 / 4 ≤ 4 x^2 - 2 t x ≤ 19 / 10` on the ternary post-edge support
`1/3 + (t/√3) x - x^2 ≥ 0` for `t ∈ [0, √2]`. -/
theorem shift_quad_bounds_r3 {t x : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 1 / 3 + t / Real.sqrt 3 * x - x ^ 2) :
    -(t ^ 2 / 4) ≤ 4 * x ^ 2 - 2 * t * x ∧ 4 * x ^ 2 - 2 * t * x ≤ 19 / 10 := by
  constructor
  · have hid : 4 * x ^ 2 - 2 * t * x + t ^ 2 / 4 = (2 * x - t / 2) ^ 2 := by ring
    linarith only [hid, sq_nonneg (2 * x - t / 2)]
  · have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h3_hi := sqrt3_hi
    set r3 : ℝ := 1 / Real.sqrt 3
    have hr3_pos : 0 < r3 := div_pos one_pos h3_pos
    have hr3_sq : r3 ^ 2 = 1 / 3 := by dsimp [r3]; rw [div_pow, one_pow, sq_sqrt3]
    have hc_pos : 0 < 4 * r3 - 2 := by
      have : 4 * r3 = 4 / Real.sqrt 3 := by dsimp [r3]; ring
      rw [this, sub_pos, lt_div_iff₀ h3_pos]; linarith only [h3_hi]
    have hx' : 0 ≤ 1 / 3 + t * r3 * x - x ^ 2 := by
      have : t / Real.sqrt 3 * x = t * r3 * x := by dsimp [r3]; ring
      linarith only [hx, this]
    have hdecomp : 4 * x ^ 2 - 2 * t * x =
        4 / 3 - 4 * (1 / 3 + t * r3 * x - x ^ 2) + (4 * r3 - 2) * (t * x) := by ring
    rcases le_or_gt x 0 with hx0 | hx0
    · have : (4 * r3 - 2) * (t * x) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hc_pos.le (mul_nonpos_of_nonneg_of_nonpos ht0 hx0)
      linarith only [hdecomp, hx', this]
    · have ht_le : t ≤ Real.sqrt 2 := t_le_sqrt2 ht2
      have hx_le : x ≤ (Real.sqrt 2 * r3 + Real.sqrt 2) / 2 := by
        have h1 : (x - t * r3 / 2) ^ 2 ≤ t ^ 2 / 12 + 1 / 3 := by
          have hid : (x - t * r3 / 2) ^ 2 = x ^ 2 - t * r3 * x + (t ^ 2 / 4) * r3 ^ 2 := by ring
          rw [hid, hr3_sq]; linarith only [hx']
        have h2 : t ^ 2 / 12 + 1 / 3 ≤ (Real.sqrt 2 / 2) ^ 2 := by
          rw [div_pow, sq_sqrt2]; linarith only [ht2]
        have h3' : x - t * r3 / 2 ≤ Real.sqrt 2 / 2 := by
          nlinarith only [h1, h2, Real.sqrt_nonneg 2]
        have h4 : t * r3 / 2 ≤ Real.sqrt 2 * r3 / 2 := by nlinarith only [ht_le, hr3_pos]
        linarith only [h3', h4]
      have htx_le : t * x ≤ 1 + r3 := by
        have h1 : t * x ≤ Real.sqrt 2 * ((Real.sqrt 2 * r3 + Real.sqrt 2) / 2) :=
          mul_le_mul ht_le hx_le hx0.le (Real.sqrt_nonneg 2)
        have h2 : Real.sqrt 2 * ((Real.sqrt 2 * r3 + Real.sqrt 2) / 2) = 1 + r3 := by
          have hid : Real.sqrt 2 * ((Real.sqrt 2 * r3 + Real.sqrt 2) / 2) =
              Real.sqrt 2 ^ 2 * (r3 + 1) / 2 := by ring
          rw [hid, sq_sqrt2]; ring
        linarith only [h1, h2]
      have hval : 4 / 3 + (4 * r3 - 2) * (1 + r3) = 2 / 3 + 2 * r3 := by
        have hid : 4 / 3 + (4 * r3 - 2) * (1 + r3) = -2 / 3 + 2 * r3 + 4 * r3 ^ 2 := by ring
        rw [hid, hr3_sq]; ring
      have hfinal : 2 / 3 + 2 * r3 ≤ 19 / 10 := by
        have : r3 ≤ 5774 / 10000 := by
          dsimp [r3]; rw [div_le_iff₀ h3_pos]; linarith only [sqrt3_lo]
        linarith only [this]
      have hmul := mul_le_mul_of_nonneg_left htx_le hc_pos.le
      linarith only [hdecomp, hx', hmul, hval, hfinal]

/-! #### Elementary First-Year Calculus Toolkit (`SignMono`, Monotonicity, Convexity) -/

/-- Sign-monotonicity (`+` then `-`) on `[a, b]`: once `g` becomes strictly negative, it remains
non-positive everywhere to the right. -/
private def SignMono (g : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x y, a ≤ x → x ≤ y → y ≤ b → g x < 0 → g y ≤ 0

/-- If `HasDerivAt f (f' x) x` and `0 ≤ f' x` on `[a, b]`, then `f a ≤ f x` for all `x ∈ [a, b]`. -/
private lemma le_of_hasDeriv_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ f' x) :
    ∀ x ∈ Set.Icc a b, f a ≤ f x := by
  have hmono : MonotoneOn f (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hd x hx').deriv]
      exact hnn x hx'
  intro x hx
  exact hmono ⟨le_rfl, le_trans hx.1 hx.2⟩ hx hx.1

/-- If `HasDerivAt f (f' x) x` and `f' x ≤ 0` on `[a, b]`, then `f b ≤ f x` for all `x ∈ [a, b]`. -/
private lemma le_of_hasDeriv_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hnp : ∀ x ∈ Set.Icc a b, f' x ≤ 0) :
    ∀ x ∈ Set.Icc a b, f b ≤ f x := by
  have hanti : AntitoneOn f (Set.Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hd x hx').deriv]
      exact hnp x hx'
  intro x hx
  exact hanti hx ⟨le_trans hx.1 hx.2, le_rfl⟩ hx.2

/-- Antitone derivative implies `SignMono`. -/
private lemma signMono_of_hasDeriv_nonpos {g g' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x)
    (hnp : ∀ x ∈ Set.Icc a b, g' x ≤ 0) :
    SignMono g a b := by
  have hanti : AntitoneOn g (Set.Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hd x hx').deriv]
      exact hnp x hx'
  intro x y hax hxy hyb hgx
  have hle : g y ≤ g x := hanti ⟨hax, le_trans hxy hyb⟩ ⟨le_trans hax hxy, hyb⟩ hxy
  linarith only [hle, hgx]

/-- **Core Inductive Calculus Lemma (`SignMono` propagates down one derivative order):**
If `SignMono g' a b` and `0 ≤ g a`, then `SignMono g a b`. -/
private lemma signMono_of_hasDeriv_signMono {g g' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x)
    (hsm : SignMono g' a b) (hga : 0 ≤ g a) :
    SignMono g a b := by
  intro x y hax hxy hyb hgx
  have hax_lt : a < x := lt_of_le_of_ne hax (by rintro rfl; linarith only [hga, hgx])
  have hcont : ContinuousOn g (Set.Icc a x) := fun w hw =>
    (hd w ⟨hw.1, le_trans hw.2 (le_trans hxy hyb)⟩).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (Set.Ioo a x) := fun w hw =>
    (hd w ⟨hw.1.le, le_trans hw.2.le (le_trans hxy hyb)⟩).differentiableAt.differentiableWithinAt
  obtain ⟨z, hz, hslope⟩ := exists_deriv_eq_slope g hax_lt hcont hdiff
  have hz_mem : z ∈ Set.Icc a b := ⟨hz.1.le, le_trans hz.2.le (le_trans hxy hyb)⟩
  have hgz_neg : g' z < 0 := by
    rw [← (hd z hz_mem).deriv, hslope]
    exact div_neg_of_neg_of_pos (by linarith only [hgx, hga]) (by linarith only [hax_lt])
  have hanti : AntitoneOn g (Set.Icc x y) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc x y) ?_ ?_ ?_
    · exact fun w hw =>
        (hd w ⟨le_trans hax hw.1, le_trans hw.2 hyb⟩).continuousAt.continuousWithinAt
    · exact fun w hw =>
        (hd w ⟨le_trans hax (interior_subset hw).1,
          le_trans (interior_subset hw).2 hyb⟩).differentiableAt.differentiableWithinAt
    · intro w hw
      have hw' := interior_subset hw
      have hw_mem : w ∈ Set.Icc a b := ⟨le_trans hax hw'.1, le_trans hw'.2 hyb⟩
      rw [(hd w hw_mem).deriv]
      exact hsm z w hz.1.le (le_trans hz.2.le hw'.1) hw_mem.2 hgz_neg
  have hle : g y ≤ g x := hanti ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
  linarith only [hle, hgx]

/-- **Single-Peak Endpoint Theorem:** If `SignMono f' a b`, then `f` achieves its minimum on
`[a, b]` at an endpoint: `min (f a) (f b) ≤ f x` for all `x ∈ [a, b]`. -/
private lemma min_at_endpoints_of_signMono_hasDeriv {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hsm : SignMono f' a b) :
    ∀ x ∈ Set.Icc a b, min (f a) (f b) ≤ f x := by
  intro x hx
  rcases le_or_gt (f a) (f x) with hfa | hfa
  · exact le_trans (min_le_left _ _) hfa
  · have hax_lt : a < x := lt_of_le_of_ne hx.1 (by rintro rfl; linarith only [hfa])
    have hcont : ContinuousOn f (Set.Icc a x) := fun w hw =>
      (hd w ⟨hw.1, le_trans hw.2 hx.2⟩).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ f (Set.Ioo a x) := fun w hw =>
      (hd w ⟨hw.1.le, le_trans hw.2.le hx.2⟩).differentiableAt.differentiableWithinAt
    obtain ⟨z, hz, hslope⟩ := exists_deriv_eq_slope f hax_lt hcont hdiff
    have hz_mem : z ∈ Set.Icc a b := ⟨hz.1.le, le_trans hz.2.le hx.2⟩
    have hfz_neg : f' z < 0 := by
      rw [← (hd z hz_mem).deriv, hslope]
      exact div_neg_of_neg_of_pos (by linarith only [hfa]) (by linarith only [hax_lt])
    have hanti : AntitoneOn f (Set.Icc x b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc x b) ?_ ?_ ?_
      · exact fun w hw =>
          (hd w ⟨le_trans hx.1 hw.1, hw.2⟩).continuousAt.continuousWithinAt
      · exact fun w hw =>
          (hd w ⟨le_trans hx.1 (interior_subset hw).1,
            (interior_subset hw).2⟩).differentiableAt.differentiableWithinAt
      · intro w hw
        have hw' := interior_subset hw
        have hw_mem : w ∈ Set.Icc a b := ⟨le_trans hx.1 hw'.1, hw'.2⟩
        rw [(hd w hw_mem).deriv]
        exact hsm z w hz.1.le (le_trans hz.2.le hw'.1) hw_mem.2 hfz_neg
    have hfb : f b ≤ f x := hanti ⟨le_rfl, hx.2⟩ ⟨hx.2, le_rfl⟩ hx.2
    exact le_trans (min_le_right _ _) hfb

/-- Order-3 corollary: if `0 ≤ f a`, `0 ≤ f b`, `0 ≤ f' a`, and `f''' ≤ 0` on `[a, b]`, then
`0 ≤ f x` for all `x ∈ [a, b]`. -/
private lemma nonneg_of_third_deriv_nonpos {f f' f'' f''' : ℝ → ℝ} {a b : ℝ}
    (hd1 : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hd2 : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hd3 : ∀ x ∈ Set.Icc a b, HasDerivAt f'' (f''' x) x)
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b) (hf1a : 0 ≤ f' a)
    (hf3 : ∀ x ∈ Set.Icc a b, f''' x ≤ 0) :
    ∀ x ∈ Set.Icc a b, 0 ≤ f x := by
  have hsm2 : SignMono f'' a b := signMono_of_hasDeriv_nonpos hd3 hf3
  have hsm1 : SignMono f' a b := signMono_of_hasDeriv_signMono hd2 hsm2 hf1a
  intro x hx
  exact le_trans (le_min hfa hfb) (min_at_endpoints_of_signMono_hasDeriv hd1 hsm1 x hx)

/-- Order-5 corollary (for Step 2 Subcase 1B): if `0 ≤ f a`, `0 ≤ f b`, `0 ≤ f' a`, `0 ≤ f'' a`,
`f^(5) ≤ 0` on `[a, b]`, and EITHER `f^(4) a ≤ 0` OR `0 ≤ f''' a`, then `0 ≤ f x` on `[a, b]`. -/
private lemma nonneg_of_fifth_deriv_nonpos {f f1 f2 f3 f4 f5 : ℝ → ℝ} {a b : ℝ}
    (hd1 : ∀ x ∈ Set.Icc a b, HasDerivAt f (f1 x) x)
    (hd2 : ∀ x ∈ Set.Icc a b, HasDerivAt f1 (f2 x) x)
    (hd3 : ∀ x ∈ Set.Icc a b, HasDerivAt f2 (f3 x) x)
    (hd4 : ∀ x ∈ Set.Icc a b, HasDerivAt f3 (f4 x) x)
    (hd5 : ∀ x ∈ Set.Icc a b, HasDerivAt f4 (f5 x) x)
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b) (hf1a : 0 ≤ f1 a) (hf2a : 0 ≤ f2 a)
    (h34 : f4 a ≤ 0 ∨ 0 ≤ f3 a)
    (hf5 : ∀ x ∈ Set.Icc a b, f5 x ≤ 0) :
    ∀ x ∈ Set.Icc a b, 0 ≤ f x := by
  have hsm3 : SignMono f3 a b := by
    rcases h34 with hf4a | hf3a
    · have hf4_le : ∀ x ∈ Set.Icc a b, f4 x ≤ 0 := fun x hx => by
        have hanti : AntitoneOn f4 (Set.Icc a b) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
          · exact fun w hw => (hd5 w hw).continuousAt.continuousWithinAt
          · exact fun w hw =>
              (hd5 w (interior_subset hw)).differentiableAt.differentiableWithinAt
          · intro w hw
            have hw' := interior_subset hw
            rw [(hd5 w hw').deriv]
            exact hf5 w hw'
        exact le_trans (hanti ⟨le_rfl, le_trans hx.1 hx.2⟩ hx hx.1) hf4a
      exact signMono_of_hasDeriv_nonpos hd4 hf4_le
    · have hsm4 : SignMono f4 a b := signMono_of_hasDeriv_nonpos hd5 hf5
      exact signMono_of_hasDeriv_signMono hd4 hsm4 hf3a
  have hsm2 : SignMono f2 a b := signMono_of_hasDeriv_signMono hd3 hsm3 hf2a
  have hsm1 : SignMono f1 a b := signMono_of_hasDeriv_signMono hd2 hsm2 hf1a
  intro x hx
  exact le_trans (le_min hfa hfb) (min_at_endpoints_of_signMono_hasDeriv hd1 hsm1 x hx)

/-- Handy polynomial derivative helper: `HasDerivAt` for any polynomial of degree ≤ 6. -/
private lemma hasDerivAt_poly6 (c0 c1 c2 c3 c4 c5 c6 x : ℝ) :
    HasDerivAt
      (fun u => c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4 + c5 * u ^ 5 + c6 * u ^ 6)
      (c1 + 2 * c2 * x + 3 * c3 * x ^ 2 + 4 * c4 * x ^ 3 + 5 * c5 * x ^ 4 + 6 * c6 * x ^ 5) x := by
  have h1 : HasDerivAt (fun u : ℝ => c0) 0 x := hasDerivAt_const x c0
  have h2 : HasDerivAt (fun u : ℝ => c1 * u) c1 x := by
    simpa using (hasDerivAt_id x).const_mul c1
  have h3 : HasDerivAt (fun u : ℝ => c2 * u ^ 2) (c2 * (2 * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_mul c2
  have h4 : HasDerivAt (fun u : ℝ => c3 * u ^ 3) (c3 * (3 * x ^ (3 - 1))) x :=
    (hasDerivAt_pow 3 x).const_mul c3
  have h5 : HasDerivAt (fun u : ℝ => c4 * u ^ 4) (c4 * (4 * x ^ (4 - 1))) x :=
    (hasDerivAt_pow 4 x).const_mul c4
  have h6 : HasDerivAt (fun u : ℝ => c5 * u ^ 5) (c5 * (5 * x ^ (5 - 1))) x :=
    (hasDerivAt_pow 5 x).const_mul c5
  have h7 : HasDerivAt (fun u : ℝ => c6 * u ^ 6) (c6 * (6 * x ^ (6 - 1))) x :=
    (hasDerivAt_pow 6 x).const_mul c6
  convert (((((h1.add h2).add h3).add h4).add h5).add h6).add h7 using 1
  norm_num; ring

/-- Handy derivative helper for polynomials of degree ≤ 4. -/
private lemma hasDerivAt_poly4 (c0 c1 c2 c3 c4 x : ℝ) :
    HasDerivAt (fun u => c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4)
      (c1 + 2 * c2 * x + 3 * c3 * x ^ 2 + 4 * c4 * x ^ 3) x := by
  simpa using hasDerivAt_poly6 c0 c1 c2 c3 c4 0 0 x

/-- Handy derivative helper for polynomials of degree ≤ 3. -/
private lemma hasDerivAt_poly3 (c0 c1 c2 c3 x : ℝ) :
    HasDerivAt (fun u => c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3)
      (c1 + 2 * c2 * x + 3 * c3 * x ^ 2) x := by
  simpa using hasDerivAt_poly6 c0 c1 c2 c3 0 0 0 x

/-- Handy derivative helper for polynomials of degree ≤ 2. -/
private lemma hasDerivAt_poly2 (c0 c1 c2 x : ℝ) :
    HasDerivAt (fun u => c0 + c1 * u + c2 * u ^ 2) (c1 + 2 * c2 * x) x := by
  simpa using hasDerivAt_poly6 c0 c1 c2 0 0 0 0 x

/-- Handy derivative helper for linear functions. -/
private lemma hasDerivAt_poly1 (c0 c1 x : ℝ) :
    HasDerivAt (fun u => c0 + c1 * u) c1 x := by
  simpa using hasDerivAt_poly6 c0 c1 0 0 0 0 0 x

/-! ### Part IV: Pure First-Year Calculus Proof of Step 2 (`c₂ = 22/3, c₄ = 3`) -/

/-- Exact 4-term pure-rational Step-2 polynomial `P_s2(v, D, t)` at `(c₂, c₄) = (22/3, 3)`:
literal `d = 3` mirror of the `d = 2` 4-term polynomial `P₃(v, D, t)` (zero `√3`, zero `t v`,
zero `t^2 v^2`). -/
noncomputable def step2Poly (v D t : ℝ) : ℝ :=
  2 * D ^ 3 * (22 / 3 - 3 * D) + D ^ 2 * (12 * D - 22 / 3) * v ^ 2 +
    2 * D * (2 * D + 1) * t * v ^ 3 - (3 * D ^ 2 + 2 * D + 1) * v ^ 4

/-- **Exact Zero-`√3` Step-2 Four-Term Mirror Collapse:**
At `(c₂, c₄) = (22/3, 3)`, clearing the denominator `D^3 = (1 + x y)^3` from the Step-2 kernel
`(22/9) Q₂ - (2/3) t Q₃ + (1/3) Q₄` collapses identically to `3 * step2Poly (t - x - y) (1 + x y) t`
with zero `√3` dependence. -/
theorem step2_fourterm_identity (t x y : ℝ) (hD : 1 + x * y ≠ 0) :
    -9 * (1 + x * y) ^ 3 *
        ((22 / 9 : ℝ) * kernQ2 t x y - (2 / 3 : ℝ) * t * kernQ3 t x y +
          (1 / 3 : ℝ) * kernQ4 t x y) =
      3 * step2Poly (t - (x + y)) (1 + x * y) t := by
  unfold kernQ2 kernQ3 kernQ4 step2Poly
  field_simp [hD]; ring

/-- **Single-Peak Theorem in `v ≥ 0` (for `D ≥ 11/18`):**
On `[0, U]`, `step2Poly v D t ≥ min (step2Poly 0 D t) (step2Poly U D t)`. -/
private lemma step2_single_peak_pos {D t v U : ℝ} (hD : 11 / 18 ≤ D)
    (hv0 : 0 ≤ v) (hvU : v ≤ U) :
    min (step2Poly 0 D t) (step2Poly U D t) ≤ step2Poly v D t := by
  set c0 := 2 * D ^ 3 * (22 / 3 - 3 * D)
  set c2c := D ^ 2 * (12 * D - 22 / 3)
  set c3c := 2 * D * (2 * D + 1) * t
  set c4c := 3 * D ^ 2 + 2 * D + 1
  have hc2 : 0 ≤ c2c := mul_nonneg (sq_nonneg D) (by linarith only [hD])
  have hc4 : 0 < c4c := by dsimp [c4c]; nlinarith only [hD]
  let f : ℝ → ℝ := fun u => c0 + 0 * u + c2c * u ^ 2 + c3c * u ^ 3 + (-c4c) * u ^ 4
  let f' : ℝ → ℝ := fun u => 0 + 2 * c2c * u + 3 * c3c * u ^ 2 + 4 * (-c4c) * u ^ 3
  have hfeq : ∀ u, step2Poly u D t = f u := fun u => by
    unfold step2Poly; dsimp [f, c0, c2c, c3c, c4c]; ring
  have hd : ∀ u ∈ Set.Icc (0 : ℝ) U, HasDerivAt f (f' u) u := fun u _ =>
    hasDerivAt_poly4 c0 0 c2c c3c (-c4c) u
  have hsm : SignMono f' 0 U := by
    intro x y hx0 hxy _ hfx
    have hfx_pos : 0 < x := lt_of_le_of_ne hx0 (by rintro rfl; simp [f'] at hfx)
    have hgx : 2 * c2c + 3 * c3c * x - 4 * c4c * x ^ 2 < 0 := by
      have hid : f' x = x * (2 * c2c + 3 * c3c * x - 4 * c4c * x ^ 2) := by dsimp [f']; ring
      rw [hid] at hfx; nlinarith only [hfx, hfx_pos]
    have hgy_rel : y * (2 * c2c + 3 * c3c * x - 4 * c4c * x ^ 2) -
        x * (2 * c2c + 3 * c3c * y - 4 * c4c * y ^ 2) =
        (2 * c2c + 4 * c4c * x * y) * (y - x) := by ring
    have hy0 : 0 < y := lt_of_lt_of_le hfx_pos hxy
    have hgy : 2 * c2c + 3 * c3c * y - 4 * c4c * y ^ 2 < 0 := by
      have hpos : 0 ≤ (2 * c2c + 4 * c4c * x * y) * (y - x) := by
        have : 0 ≤ 2 * c2c + 4 * c4c * x * y := by positivity
        exact mul_nonneg this (by linarith only [hxy])
      nlinarith only [hgy_rel, hgx, hpos, hfx_pos, hy0]
    have hfy_id : f' y = y * (2 * c2c + 3 * c3c * y - 4 * c4c * y ^ 2) := by dsimp [f']; ring
    rw [hfy_id]; nlinarith only [hgy, hy0]
  have hmin := min_at_endpoints_of_signMono_hasDeriv hd hsm v ⟨hv0, hvU⟩
  simpa [hfeq] using hmin

/-- **Single-Peak Theorem in `w = -v ≥ 0` (for `D ≥ 11/18`):**
On `[wlo, whi] ⊆ [0, ∞)`, `step2Poly (-w) D t` achieves its minimum at `wlo` or `whi`. -/
private lemma step2_single_peak_neg {D t w wlo whi : ℝ} (hD : 11 / 18 ≤ D)
    (hwlo0 : 0 ≤ wlo) (hlo : wlo ≤ w) (hhi : w ≤ whi) :
    min (step2Poly (-wlo) D t) (step2Poly (-whi) D t) ≤ step2Poly (-w) D t := by
  set c0 := 2 * D ^ 3 * (22 / 3 - 3 * D)
  set c2c := D ^ 2 * (12 * D - 22 / 3)
  set c3c := 2 * D * (2 * D + 1) * t
  set c4c := 3 * D ^ 2 + 2 * D + 1
  have hc2 : 0 ≤ c2c := mul_nonneg (sq_nonneg D) (by linarith only [hD])
  have hc4 : 0 < c4c := by dsimp [c4c]; nlinarith only [hD]
  let f : ℝ → ℝ := fun u => c0 + 0 * u + c2c * u ^ 2 + (-c3c) * u ^ 3 + (-c4c) * u ^ 4
  let f' : ℝ → ℝ := fun u => 0 + 2 * c2c * u + 3 * (-c3c) * u ^ 2 + 4 * (-c4c) * u ^ 3
  have hfeq : ∀ u, step2Poly (-u) D t = f u := fun u => by
    unfold step2Poly; dsimp [f, c0, c2c, c3c, c4c]; ring
  have hd : ∀ u ∈ Set.Icc wlo whi, HasDerivAt f (f' u) u := fun u _ =>
    hasDerivAt_poly4 c0 0 c2c (-c3c) (-c4c) u
  have hsm : SignMono f' wlo whi := by
    intro x y hax hxy _ hfx
    have hx0 : 0 ≤ x := le_trans hwlo0 hax
    have hfx_pos : 0 < x := lt_of_le_of_ne hx0 (by rintro rfl; simp [f'] at hfx)
    have hgx : 2 * c2c - 3 * c3c * x - 4 * c4c * x ^ 2 < 0 := by
      have hid : f' x = x * (2 * c2c - 3 * c3c * x - 4 * c4c * x ^ 2) := by dsimp [f']; ring
      rw [hid] at hfx; nlinarith only [hfx, hfx_pos]
    have hgy_rel : y * (2 * c2c - 3 * c3c * x - 4 * c4c * x ^ 2) -
        x * (2 * c2c - 3 * c3c * y - 4 * c4c * y ^ 2) =
        (2 * c2c + 4 * c4c * x * y) * (y - x) := by ring
    have hy0 : 0 < y := lt_of_lt_of_le hfx_pos hxy
    have hgy : 2 * c2c - 3 * c3c * y - 4 * c4c * y ^ 2 < 0 := by
      have hpos : 0 ≤ (2 * c2c + 4 * c4c * x * y) * (y - x) := by
        have : 0 ≤ 2 * c2c + 4 * c4c * x * y := by positivity
        exact mul_nonneg this (by linarith only [hxy])
      nlinarith only [hgy_rel, hgx, hpos, hfx_pos, hy0]
    have hfy_id : f' y = y * (2 * c2c - 3 * c3c * y - 4 * c4c * y ^ 2) := by dsimp [f']; ring
    rw [hfy_id]; nlinarith only [hgy, hy0]
  have hmin := min_at_endpoints_of_signMono_hasDeriv hd hsm w ⟨hlo, hhi⟩
  simpa [hfeq] using hmin

/-! #### Exact Support Roots & Elementary Squaring Envelopes for Step 2 -/

private noncomputable def sx (t : ℝ) : ℝ := Real.sqrt (t ^ 2 + 16 / 5)
private noncomputable def sy (t : ℝ) : ℝ := Real.sqrt (t ^ 2 / 3 + 4 / 3)
private noncomputable def xlo (t : ℝ) : ℝ := (t - sx t) / 2
private noncomputable def xhi (t : ℝ) : ℝ := (t + sx t) / 2
private noncomputable def ylo (t : ℝ) : ℝ := (t / Real.sqrt 3 - sy t) / 2
private noncomputable def yhi (t : ℝ) : ℝ := (t / Real.sqrt 3 + sy t) / 2
private noncomputable def U2 (t : ℝ) : ℝ := t - xlo t - ylo t
private noncomputable def Dcap (t : ℝ) : ℝ := 1 + xlo t * ylo t

private lemma sx_sq (t : ℝ) : sx t ^ 2 = t ^ 2 + 16 / 5 := Real.sq_sqrt (by positivity)
private lemma sy_sq (t : ℝ) : sy t ^ 2 = t ^ 2 / 3 + 4 / 3 := Real.sq_sqrt (by positivity)
private lemma sx_pos (t : ℝ) : 0 < sx t := Real.sqrt_pos.mpr (by positivity)
private lemma sy_pos (t : ℝ) : 0 < sy t := Real.sqrt_pos.mpr (by positivity)

private lemma xlo_mul_xhi (t : ℝ) : xlo t * xhi t = -(4 / 5 : ℝ) := by
  unfold xlo xhi
  have h := sx_sq t
  nlinarith only [h]

private lemma xlo_neg (t : ℝ) : xlo t < 0 := by
  unfold xlo; have h := sx_sq t; have hp := sx_pos t
  nlinarith only [h, hp]

private lemma xhi_pos (t : ℝ) : 0 < xhi t := by
  have h1 := xlo_mul_xhi t; have h2 := xlo_neg t; nlinarith only [h1, h2]

private lemma ylo_neg (t : ℝ) : ylo t < 0 := by
  unfold ylo; have h := sy_sq t; have hp := sy_pos t
  have h3 : (t / Real.sqrt 3) ^ 2 = t ^ 2 / 3 := by rw [div_pow, sq_sqrt3]
  nlinarith only [h, hp, h3]

private lemma yhi_pos (t : ℝ) : 0 < yhi t := by
  unfold yhi; have h := sy_sq t; have hp := sy_pos t
  have h3 : (t / Real.sqrt 3) ^ 2 = t ^ 2 / 3 := by rw [div_pow, sq_sqrt3]
  nlinarith only [h, hp, h3]

private lemma x_bounds_of_qmid {t x : ℝ} (hx : 0 ≤ 4 / 5 + t * x - x ^ 2) :
    xlo t ≤ x ∧ x ≤ xhi t := by
  have hsq : (x - t / 2) ^ 2 ≤ (sx t / 2) ^ 2 := by
    rw [div_pow, sx_sq t]; linarith only [hx]
  have hp := sx_pos t
  constructor
  · unfold xlo; nlinarith only [hsq, hp]
  · unfold xhi; nlinarith only [hsq, hp]

private lemma y_bounds_of_q3 {t y : ℝ} (hy : 0 ≤ 1 / 3 + t / Real.sqrt 3 * y - y ^ 2) :
    ylo t ≤ y ∧ y ≤ yhi t := by
  have h3 : (t / (2 * Real.sqrt 3)) ^ 2 = t ^ 2 / 12 := by
    rw [div_pow, mul_pow, sq_sqrt3]; ring
  have hsq : (y - t / (2 * Real.sqrt 3)) ^ 2 ≤ (sy t / 2) ^ 2 := by
    have hexp : (y - t / (2 * Real.sqrt 3)) ^ 2 =
        y ^ 2 - (t / Real.sqrt 3) * y + (t / (2 * Real.sqrt 3)) ^ 2 := by ring
    rw [hexp, h3, div_pow, sy_sq t]; linarith only [hy]
  have hp := sy_pos t
  have heq : t / (2 * Real.sqrt 3) = t / Real.sqrt 3 / 2 := by ring
  constructor
  · unfold ylo; nlinarith only [hsq, hp, heq]
  · unfold yhi; nlinarith only [hsq, hp, heq]

private lemma qmid_of_q3 {t y : ℝ} (ht0 : 0 ≤ t)
    (hy : 0 ≤ 1 / 3 + t / Real.sqrt 3 * y - y ^ 2) :
    0 ≤ 4 / 5 + t * y - y ^ 2 := by
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr3_hi : 1 / Real.sqrt 3 ≤ (5774 / 10000 : ℝ) := by
    rw [div_le_iff₀ h3_pos]; linarith only [sqrt3_lo]
  have h1m : 0 ≤ 1 - 1 / Real.sqrt 3 := by linarith only [hr3_hi]
  have hdecomp : 4 / 5 + t * y - y ^ 2 =
      (1 / 3 + t / Real.sqrt 3 * y - y ^ 2) + 7 / 15 + (1 - 1 / Real.sqrt 3) * (t * y) := by ring
  rcases le_or_gt 0 y with hy0 | hy0
  · have : 0 ≤ (1 - 1 / Real.sqrt 3) * (t * y) := mul_nonneg h1m (mul_nonneg ht0 hy0)
    linarith only [hdecomp, hy, this]
  · have hty : t * (-y) ≤ 1 / Real.sqrt 3 := by
      have h1 : (t / Real.sqrt 3) * (-y) ≤ 1 / 3 := by nlinarith only [hy, sq_nonneg y]
      have h2 : t * (-y) = Real.sqrt 3 * ((t / Real.sqrt 3) * (-y)) := by
        field_simp [ne_of_gt h3_pos]
      have h3 : Real.sqrt 3 * (1 / 3 : ℝ) = 1 / Real.sqrt 3 := by
        field_simp [ne_of_gt h3_pos]; rw [sq_sqrt3]
      nlinarith only [h1, h2, h3, h3_pos]
    have hmul : (1 - 1 / Real.sqrt 3) * (t * (-y)) ≤ (1 - 1 / Real.sqrt 3) * (1 / Real.sqrt 3) :=
      mul_le_mul_of_nonneg_left hty h1m
    have hval : (1 - 1 / Real.sqrt 3) * (1 / Real.sqrt 3) ≤ 7 / 15 := by
      have : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, sq_sqrt3]
      nlinarith only [this, hr3_hi]
    nlinarith only [hdecomp, hy, hmul, hval]

/-- Exact linear right-edge bound `v = t - x - y ≤ (5/4) xhi(t) (D - 1/5)` on Step 2. -/
private lemma step2_U1_bound {t x y : ℝ} (ht0 : 0 ≤ t)
    (hx : 0 ≤ 4 / 5 + t * x - x ^ 2) (hy : 0 ≤ 1 / 3 + t / Real.sqrt 3 * y - y ^ 2) :
    t - (x + y) ≤ (5 / 4 : ℝ) * xhi t * (1 + x * y - 1 / 5) := by
  have hx_lo := (x_bounds_of_qmid hx).1
  have hy_lo := (x_bounds_of_qmid (qmid_of_q3 ht0 hy)).1
  have hprod : 0 ≤ (x - xlo t) * (y - xlo t) :=
    mul_nonneg (by linarith only [hx_lo]) (by linarith only [hy_lo])
  have hquad : xlo t ^ 2 = 4 / 5 + t * xlo t := by
    unfold xlo; have h := sx_sq t; nlinarith only [h]
  have hineq : (-xlo t) * (t - (x + y)) ≤ 1 + x * y - 1 / 5 := by
    have hid : 1 + x * y - 1 / 5 - (-xlo t) * (t - (x + y)) =
        (x - xlo t) * (y - xlo t) + (4 / 5 + t * xlo t - xlo t ^ 2) := by ring
    linarith only [hid, hprod, hquad]
  have hxhi_p := xhi_pos t
  have hmul := mul_le_mul_of_nonneg_left hineq (by positivity : (0 : ℝ) ≤ (5 / 4) * xhi t)
  have hcancel : (5 / 4 : ℝ) * xhi t * ((-xlo t) * (t - (x + y))) = t - (x + y) := by
    have h := xlo_mul_xhi t; linear_combination -(5 / 4) * (t - (x + y)) * h
  linarith only [hmul, hcancel]

/-- Exact linear left-edge bound `w = x + y - t ≤ (5/4)(-xlo(t))(D - 1/5)` on Step 2. -/
private lemma step2_W1_bound {t x y : ℝ} (ht0 : 0 ≤ t)
    (hx : 0 ≤ 4 / 5 + t * x - x ^ 2) (hy : 0 ≤ 1 / 3 + t / Real.sqrt 3 * y - y ^ 2) :
    x + y - t ≤ (5 / 4 : ℝ) * (-xlo t) * (1 + x * y - 1 / 5) := by
  have hx_hi := (x_bounds_of_qmid hx).2
  have hy_hi := (x_bounds_of_qmid (qmid_of_q3 ht0 hy)).2
  have hprod : 0 ≤ (xhi t - x) * (xhi t - y) :=
    mul_nonneg (by linarith only [hx_hi]) (by linarith only [hy_hi])
  have hquad : xhi t ^ 2 = 4 / 5 + t * xhi t := by
    unfold xhi; have h := sx_sq t; nlinarith only [h]
  have hineq : xhi t * (x + y - t) ≤ 1 + x * y - 1 / 5 := by
    have hid : 1 + x * y - 1 / 5 - xhi t * (x + y - t) =
        (xhi t - x) * (xhi t - y) + (4 / 5 + t * xhi t - xhi t ^ 2) := by ring
    linarith only [hid, hprod, hquad]
  have hnx_pos : 0 < -xlo t := by linarith only [xlo_neg t]
  have hmul := mul_le_mul_of_nonneg_left hineq (by positivity : (0 : ℝ) ≤ (5 / 4) * (-xlo t))
  have hcancel : (5 / 4 : ℝ) * (-xlo t) * (xhi t * (x + y - t)) = x + y - t := by
    have h := xlo_mul_xhi t; linear_combination -(5 / 4) * (x + y - t) * h
  linarith only [hmul, hcancel]

/-- Universal upper bound `W2(t) = xhi(t) + yhi(t) - t ≤ 31/20` for all `t ∈ [0, √2]`. -/
private lemma step2_W2_le {t x y : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 4 / 5 + t * x - x ^ 2) (hy : 0 ≤ 1 / 3 + t / Real.sqrt 3 * y - y ^ 2) :
    x + y - t ≤ 31 / 20 := by
  have hx_hi := (x_bounds_of_qmid hx).2
  have hy_hi := (y_bounds_of_q3 hy).2
  have ht_le : t ≤ Real.sqrt 2 := t_le_sqrt2 ht2
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr3_hi : 1 / Real.sqrt 3 ≤ (5774 / 10000 : ℝ) := by
    rw [div_le_iff₀ h3_pos]; linarith only [sqrt3_lo]
  have hsx_le : sx t ≤ 1789 / 1000 + (348 / 1000) * t := by
    have hsq : sx t ^ 2 ≤ (1789 / 1000 + (348 / 1000) * t) ^ 2 := by
      rw [sx_sq t]
      have hconc : (1789 / 1000 + (348 / 1000) * t) ^ 2 - (t ^ 2 + 16 / 5) =
          (1789 / 1000) ^ 2 - 16 / 5 +
          2 * (1789 / 1000) * (348 / 1000) * t - (1 - (348 / 1000) ^ 2) * t ^ 2 := by ring
      have ht_sq_lin : t ^ 2 ≤ (14143 / 10000 : ℝ) * t := by
        nlinarith only [ht0, ht_le, sqrt2_hi]
      nlinarith only [hconc, ht0, ht_sq_lin]
    nlinarith only [hsq, sx_pos t, ht0]
  have hsy_le : sy t ≤ 1155 / 1000 + (184 / 1000) * t := by
    have hsq : sy t ^ 2 ≤ (1155 / 1000 + (184 / 1000) * t) ^ 2 := by
      rw [sy_sq t]
      have hconc : (1155 / 1000 + (184 / 1000) * t) ^ 2 - (t ^ 2 / 3 + 4 / 3) =
          (1155 / 1000) ^ 2 - 4 / 3 +
          2 * (1155 / 1000) * (184 / 1000) * t - (1 / 3 - (184 / 1000) ^ 2) * t ^ 2 := by ring
      have ht_sq_lin : t ^ 2 ≤ (14143 / 10000 : ℝ) * t := by
        nlinarith only [ht0, ht_le, sqrt2_hi]
      nlinarith only [hconc, ht0, ht_sq_lin]
    nlinarith only [hsq, sy_pos t, ht0]
  have htr3 : t / Real.sqrt 3 ≤ (5774 / 10000 : ℝ) * t := by
    have := mul_le_mul_of_nonneg_left hr3_hi ht0
    linarith only [this, show t / Real.sqrt 3 = t * (1 / Real.sqrt 3) by ring]
  have ht_hi : t ≤ 14143 / 10000 := le_trans ht_le sqrt2_hi
  unfold xhi at hx_hi; unfold yhi at hy_hi
  linarith only [hx_hi, hy_hi, hsx_le, hsy_le, htr3, ht_hi]

/-- Universal upper bound `D = 1 + x y ≤ 31 / 10` on Step 2. -/
private lemma step2_D_le {t x y : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 4 / 5 + t * x - x ^ 2) (hy : 0 ≤ 1 / 3 + t / Real.sqrt 3 * y - y ^ 2) :
    1 + x * y ≤ 31 / 10 := by
  have ⟨hx_lo, hx_hi⟩ := x_bounds_of_qmid hx
  have ⟨hy_lo, hy_hi⟩ := y_bounds_of_q3 hy
  have ht_le : t ≤ 14143 / 10000 := le_trans (t_le_sqrt2 ht2) sqrt2_hi
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr3_hi : 1 / Real.sqrt 3 ≤ (5774 / 10000 : ℝ) := by
    rw [div_le_iff₀ h3_pos]; linarith only [sqrt3_lo]
  have hsx_hi : sx t ≤ 2281 / 1000 := by
    have : sx t ^ 2 ≤ (2281 / 1000 : ℝ) ^ 2 := by rw [sx_sq t]; linarith only [ht2]
    nlinarith only [this, sx_pos t]
  have hsy_hi : sy t ≤ 1415 / 1000 := by
    have : sy t ^ 2 ≤ (1415 / 1000 : ℝ) ^ 2 := by rw [sy_sq t]; linarith only [ht2]
    nlinarith only [this, sy_pos t]
  have hx_abs : |x| ≤ 185 / 100 := by
    rw [abs_le]; unfold xlo at hx_lo; unfold xhi at hx_hi
    constructor <;> linarith only [hx_lo, hx_hi, hsx_hi, ht0, ht_le]
  have hy_abs : |y| ≤ 112 / 100 := by
    rw [abs_le]; unfold ylo at hy_lo; unfold yhi at hy_hi
    have htr3 : t / Real.sqrt 3 ≤ (14143 / 10000 : ℝ) * (5774 / 10000) := by
      have h1 : t / Real.sqrt 3 = t * (1 / Real.sqrt 3) := by ring
      rw [h1]
      exact mul_le_mul ht_le hr3_hi (div_nonneg zero_le_one h3_pos.le) (by norm_num)
    have htr3_nn : 0 ≤ t / Real.sqrt 3 := div_nonneg ht0 h3_pos.le
    constructor <;> linarith only [hy_lo, hy_hi, hsy_hi, htr3, htr3_nn]
  have hprod : x * y ≤ |x| * |y| := by
    calc x * y ≤ |x * y| := le_abs_self _
      _ = |x| * |y| := abs_mul x y
  have hmul : |x| * |y| ≤ (185 / 100 : ℝ) * (112 / 100) :=
    mul_le_mul hx_abs hy_abs (abs_nonneg y) (by norm_num)
  linarith only [hprod, hmul]

/-- Lower bound `w = x + y - t ≥ (4/5) D - 51/50` when `v < 0` and `2 ≤ D ≤ 31/10`. -/
private lemma step2_wlo_rat {t x y : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hv_neg : t - (x + y) < 0) (hD_lo : 2 ≤ 1 + x * y) (hD_hi : 1 + x * y ≤ 31 / 10) :
    (4 / 5 : ℝ) * (1 + x * y) - 51 / 50 ≤ x + y - t := by
  set D := 1 + x * y
  have hsum_pos : 0 < x + y := by linarith only [ht0, hv_neg]
  have hsq : 4 * (D - 1) ≤ (x + y) ^ 2 := by
    dsimp [D]; nlinarith only [sq_nonneg (x - y)]
  have hrat_le : ((4 / 5 : ℝ) * D - 51 / 50 + Real.sqrt 2) ^ 2 ≤ 4 * (D - 1) := by
    have hs2 := sqrt2_hi
    have hlin : (4 / 5 : ℝ) * D - 51 / 50 + Real.sqrt 2 ≤ (4 / 5 : ℝ) * D + 3943 / 10000 := by
      linarith only [hs2]
    have hnn : 0 ≤ (4 / 5 : ℝ) * D - 51 / 50 + Real.sqrt 2 := by
      linarith only [hD_lo, sqrt2_lo]
    have hsq1 : ((4 / 5 : ℝ) * D - 51 / 50 + Real.sqrt 2) ^ 2 ≤
        ((4 / 5 : ℝ) * D + 3943 / 10000) ^ 2 := by nlinarith only [hlin, hnn]
    -- `4(D - 1) - (0.8 D + 0.3943)^2` is a concave quadratic in `D`, positive at `2` and `3.1`!
    have hq : ((4 / 5 : ℝ) * D + 3943 / 10000) ^ 2 ≤ 4 * (D - 1) := by
      have hid : (11 / 10 : ℝ) * (4 * (D - 1) - ((4 / 5 : ℝ) * D + 3943 / 10000) ^ 2) =
          (31 / 10 - D) * (D - 2) * (88 / 125) +
          (D - 2) * (13839951 / 100000000) + (31 / 10 - D) * (2276751 / 100000000) := by ring
      have h1 : 0 ≤ (31 / 10 - D) * (D - 2) * (88 / 125) := by nlinarith only [hD_lo, hD_hi]
      nlinarith only [hid, h1, hD_lo, hD_hi]
    linarith only [hsq1, hq]
  have hxy_ge : (4 / 5 : ℝ) * D - 51 / 50 + Real.sqrt 2 ≤ x + y := by
    nlinarith only [hsq, hrat_le, hsum_pos, hD_lo, sqrt2_lo]
  have ht_le := t_le_sqrt2 ht2
  linarith only [hxy_ge, ht_le]

/-! #### Step 2A: Low-`D` Corner (`2/5 ≤ D ≤ 11/18`) -/

private lemma step2_low_D {t x y : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 4 / 5 + t * x - x ^ 2) (hy : 0 ≤ 1 / 3 + t / Real.sqrt 3 * y - y ^ 2)
    (hD_lo : 2 / 5 ≤ 1 + x * y) (hD_hi : 1 + x * y ≤ 11 / 18) :
    0 ≤ step2Poly (t - (x + y)) (1 + x * y) t := by
  set D := 1 + x * y
  set v := t - (x + y)
  have hD_nn : 0 ≤ D := by linarith only [hD_lo]
  have hD_sub : 0 ≤ D - 1 / 5 := by linarith only [hD_lo]
  have hc2_np : D ^ 2 * (12 * D - 22 / 3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg D) (by linarith only [hD_hi])
  have hc4_pos : 0 < 3 * D ^ 2 + 2 * D + 1 := by nlinarith only [hD_lo]
  -- Helper: evaluate `step2Poly (a * (D - 1/5)) D t0` as a deg-6 poly in `u = D - 2/5 ∈ [0, 19/90]`
  rcases lt_or_ge v 0 with hv_neg | hv_nn
  · -- Case `v < 0`: `w = -v ≤ (9/8)(D - 1/5)`, `t ≤ 14143/10000`, all `w`-terms ≤ 0!
    set w := -v
    have hw_pos : 0 < w := by dsimp [w]; linarith only [hv_neg]
    have hw_le : w ≤ (9 / 8 : ℝ) * (D - 1 / 5) := by
      have hW1 := step2_W1_bound ht0 hx hy
      have hnx : -xlo t ≤ 9 / 10 := by
        unfold xlo
        have : sx t ≤ t + 9 / 5 := by
          have hsq : sx t ^ 2 ≤ (t + 9 / 5) ^ 2 := by rw [sx_sq t]; nlinarith only [ht0]
          nlinarith only [hsq, sx_pos t, ht0]
        linarith only [this]
      have hmul : (5 / 4 : ℝ) * (-xlo t) * (D - 1 / 5) ≤ (9 / 8 : ℝ) * (D - 1 / 5) := by
        nlinarith only [hnx, hD_sub]
      dsimp [w, v, D] at *; linarith only [hW1, hmul]
    set W := (9 / 8 : ℝ) * (D - 1 / 5)
    have ht_hi : t ≤ 14143 / 10000 := le_trans (t_le_sqrt2 ht2) sqrt2_hi
    have hstep : step2Poly (-W) D (14143 / 10000) ≤ step2Poly v D t := by
      have hv_eq : v = -w := by dsimp [w]; ring
      rw [hv_eq]; unfold step2Poly
      have h2 : W ^ 2 ≥ w ^ 2 := by nlinarith only [hw_pos, hw_le]
      have h3 : W ^ 3 ≥ w ^ 3 := by nlinarith only [hw_pos, hw_le, h2]
      have h4 : W ^ 4 ≥ w ^ 4 := by nlinarith only [hw_pos, hw_le, h2]
      have ht2_le : D ^ 2 * (12 * D - 22 / 3) * W ^ 2 ≤ D ^ 2 * (12 * D - 22 / 3) * w ^ 2 :=
        mul_le_mul_of_nonpos_left h2 hc2_np
      have ht3_le : -(2 * D * (2 * D + 1) * (14143 / 10000) * W ^ 3) ≤
          -(2 * D * (2 * D + 1) * t * w ^ 3) := by
        have hc3 : 0 ≤ 2 * D * (2 * D + 1) := by positivity
        have : t * w ^ 3 ≤ (14143 / 10000) * W ^ 3 :=
          mul_le_mul ht_hi h3 (by positivity) (by norm_num)
        nlinarith only [hc3, this]
      have ht4_le : -(3 * D ^ 2 + 2 * D + 1) * W ^ 4 ≤ -(3 * D ^ 2 + 2 * D + 1) * w ^ 4 := by
        nlinarith only [hc4_pos, h4]
      have hneg3 : (-w) ^ 3 = -(w ^ 3) := by ring
      have hnegW3 : (-W) ^ 3 = -(W ^ 3) := by ring
      have hneg2 : (-w) ^ 2 = w ^ 2 := by ring
      have hnegW2 : (-W) ^ 2 = W ^ 2 := by ring
      have hneg4 : (-w) ^ 4 = w ^ 4 := by ring
      have hnegW4 : (-W) ^ 4 = W ^ 4 := by ring
      rw [hneg2, hneg3, hneg4, hnegW2, hnegW3, hnegW4]
      linarith only [ht2_le, ht3_le, ht4_le]
    -- Show `u ↦ step2Poly (-(9/8)(u + 1/5)) (u + 2/5) (14143/10000)` is increasing on `[0, 19/90]`!
    let f : ℝ → ℝ := fun u =>
      step2Poly (-((9 / 8 : ℝ) * (u + 1 / 5))) (u + 2 / 5) (14143 / 10000)
    -- Expand `f` explicitly in powers of `u`:
    set c0 : ℝ := 17652125287 / 24000000000
    set c1 : ℝ := 7573622201 / 1600000000
    set c2' : ℝ := 238725241 / 32000000
    set c3' : ℝ := -(1113496183 / 192000000)
    set c4' : ℝ := -(53533767 / 3200000)
    set c5' : ℝ := -(1203093 / 320000)
    set c6' : ℝ := -(19683 / 4096)
    let p : ℝ → ℝ := fun u =>
      c0 + c1 * u + c2' * u ^ 2 + c3' * u ^ 3 + c4' * u ^ 4 + c5' * u ^ 5 + c6' * u ^ 6
    let p' : ℝ → ℝ := fun u =>
      c1 + 2 * c2' * u + 3 * c3' * u ^ 2 + 4 * c4' * u ^ 3 + 5 * c5' * u ^ 4 + 6 * c6' * u ^ 5
    have hpeq : ∀ u, f u = p u := fun u => by
      dsimp [f, p, c0, c1, c2', c3', c4', c5', c6']; unfold step2Poly; ring
    have hd : ∀ u ∈ Set.Icc (0 : ℝ) (19 / 90), HasDerivAt p (p' u) u := fun u _ =>
      hasDerivAt_poly6 c0 c1 c2' c3' c4' c5' c6' u
    have hnn : ∀ u ∈ Set.Icc (0 : ℝ) (19 / 90), 0 ≤ p' u := fun u hu => by
      have hu0 : 0 ≤ u := hu.1
      have hu1 : u ≤ 19 / 90 := hu.2
      have hu2 : u ^ 2 ≤ (19 / 90 : ℝ) ^ 2 := by nlinarith only [hu0, hu1]
      have hu3 : u ^ 3 ≤ (19 / 90 : ℝ) ^ 3 := by nlinarith only [hu0, hu1, hu2]
      have hu4 : u ^ 4 ≤ (19 / 90 : ℝ) ^ 4 := by nlinarith only [hu0, hu1, hu3]
      have hu5 : u ^ 5 ≤ (19 / 90 : ℝ) ^ 5 := by nlinarith only [hu0, hu1, hu4]
      dsimp [p', c1, c2', c3', c4', c5', c6']
      nlinarith only [hu0, hu2, hu3, hu4, hu5]
    have hmono := le_of_hasDeriv_nonneg hd hnn (D - 2 / 5)
      ⟨by linarith only [hD_lo], by linarith only [hD_hi]⟩
    have hf_eq : f (D - 2 / 5) = step2Poly (-W) D (14143 / 10000) := by
      dsimp [f, W]; congr 1 <;> ring
    have hp0 : 0 ≤ p 0 := by dsimp [p, c0]; norm_num
    linarith only [hstep, hf_eq, hpeq (D - 2 / 5), hmono, hp0]
  · -- Case `v ≥ 0`: split at `t = 3/4`
    rcases le_or_gt t (3 / 4 : ℝ) with ht34 | ht34
    · -- Subcase `t ≤ 3/4`: `v ≤ (7/4)(D - 1/5)` and drop `+c3 t v^3 ≥ 0`!
      have hv_le : v ≤ (7 / 4 : ℝ) * (D - 1 / 5) := by
        have hU1 := step2_U1_bound ht0 hx hy
        have hxhi_le : xhi t ≤ 7 / 5 := by
          unfold xhi
          have hsx_le : sx t ≤ 205 / 100 := by
            have hsq : sx t ^ 2 ≤ (205 / 100 : ℝ) ^ 2 := by
              rw [sx_sq t]; nlinarith only [ht0, ht34]
            nlinarith only [hsq, sx_pos t]
          linarith only [ht34, hsx_le]
        have hmul : (5 / 4 : ℝ) * xhi t * (D - 1 / 5) ≤ (7 / 4 : ℝ) * (D - 1 / 5) := by
          nlinarith only [hxhi_le, hD_sub]
        dsimp [v, D] at *; linarith only [hU1, hmul]
      set U := (7 / 4 : ℝ) * (D - 1 / 5)
      have hstep : step2Poly U D 0 ≤ step2Poly v D t := by
        unfold step2Poly
        have h2 : v ^ 2 ≤ U ^ 2 := by nlinarith only [hv_nn, hv_le]
        have h4 : v ^ 4 ≤ U ^ 4 := by nlinarith only [hv_nn, hv_le, h2]
        have h3_nn : 0 ≤ 2 * D * (2 * D + 1) * t * v ^ 3 := by positivity
        have ht2_le := mul_le_mul_of_nonpos_left h2 hc2_np
        have ht4_le : -(3 * D ^ 2 + 2 * D + 1) * U ^ 4 ≤ -(3 * D ^ 2 + 2 * D + 1) * v ^ 4 := by
          nlinarith only [hc4_pos, h4]
        linarith only [h3_nn, ht2_le, ht4_le]
      -- `u ↦ step2Poly ((7/4)(u + 1/5)) (u + 2/5) 0` is increasing on `[0, 19/90]`!
      let f : ℝ → ℝ := fun u => step2Poly ((7 / 4 : ℝ) * (u + 1 / 5)) (u + 2 / 5) 0
      set c0 : ℝ := 8414389 / 12000000
      set c1 : ℝ := 339527 / 80000
      set c2' : ℝ := 2321261 / 480000
      set c3' : ℝ := -(313079 / 24000)
      set c4' : ℝ := -(591529 / 19200)
      set c5' : ℝ := -(17297 / 640)
      set c6' : ℝ := -(7203 / 256)
      let p : ℝ → ℝ := fun u =>
        c0 + c1 * u + c2' * u ^ 2 + c3' * u ^ 3 + c4' * u ^ 4 + c5' * u ^ 5 + c6' * u ^ 6
      let p' : ℝ → ℝ := fun u =>
        c1 + 2 * c2' * u + 3 * c3' * u ^ 2 + 4 * c4' * u ^ 3 + 5 * c5' * u ^ 4 + 6 * c6' * u ^ 5
      have hpeq : ∀ u, f u = p u := fun u => by
        dsimp [f, p, c0, c1, c2', c3', c4', c5', c6']; unfold step2Poly; ring
      have hd : ∀ u ∈ Set.Icc (0 : ℝ) (19 / 90), HasDerivAt p (p' u) u := fun u _ =>
        hasDerivAt_poly6 c0 c1 c2' c3' c4' c5' c6' u
      have hnn : ∀ u ∈ Set.Icc (0 : ℝ) (19 / 90), 0 ≤ p' u := fun u hu => by
        have hu0 : 0 ≤ u := hu.1
        have hu1 : u ≤ 19 / 90 := hu.2
        have hu2 : u ^ 2 ≤ (19 / 90 : ℝ) ^ 2 := by nlinarith only [hu0, hu1]
        have hu3 : u ^ 3 ≤ (19 / 90 : ℝ) ^ 3 := by nlinarith only [hu0, hu1, hu2]
        have hu4 : u ^ 4 ≤ (19 / 90 : ℝ) ^ 4 := by nlinarith only [hu0, hu1, hu3]
        have hu5 : u ^ 5 ≤ (19 / 90 : ℝ) ^ 5 := by nlinarith only [hu0, hu1, hu4]
        dsimp [p', c1, c2', c3', c4', c5', c6']
        nlinarith only [hu0, hu2, hu3, hu4, hu5]
      have hmono := le_of_hasDeriv_nonneg hd hnn (D - 2 / 5)
        ⟨by linarith only [hD_lo], by linarith only [hD_hi]⟩
      have hf_eq : f (D - 2 / 5) = step2Poly U D 0 := by
        dsimp [f, U]; congr 1 <;> ring
      have hp0 : 0 ≤ p 0 := by dsimp [p, c0]; norm_num
      linarith only [hstep, hf_eq, hpeq (D - 2 / 5), hmono, hp0]
    · -- Subcase `t > 3/4`: `v ≤ (58/25)(D - 1/5)`, concave quadratic `g(v) ≥ min(g(0), g(U))`!
      have hv_le : v ≤ (58 / 25 : ℝ) * (D - 1 / 5) := by
        have hU1 := step2_U1_bound ht0 hx hy
        have hxhi_le : xhi t ≤ 232 / 125 := by
          unfold xhi
          have ht_le : t ≤ 14143 / 10000 := le_trans (t_le_sqrt2 ht2) sqrt2_hi
          have hsx_le : sx t ≤ 2281 / 1000 := by
            have hsq : sx t ^ 2 ≤ (2281 / 1000 : ℝ) ^ 2 := by rw [sx_sq t]; linarith only [ht2]
            nlinarith only [hsq, sx_pos t]
          linarith only [ht_le, hsx_le]
        have hmul : (5 / 4 : ℝ) * xhi t * (D - 1 / 5) ≤ (58 / 25 : ℝ) * (D - 1 / 5) := by
          nlinarith only [hxhi_le, hD_sub]
        dsimp [v, D] at *; linarith only [hU1, hmul]
      set U := (58 / 25 : ℝ) * (D - 1 / 5)
      set c2c := D ^ 2 * (12 * D - 22 / 3)
      set c3c := 2 * D * (2 * D + 1) * (3 / 4 : ℝ)
      set c4c := 3 * D ^ 2 + 2 * D + 1
      have hg_conc : min c2c (c2c + c3c * U - c4c * U ^ 2) ≤ c2c + c3c * v - c4c * v ^ 2 := by
        have hU_pos : 0 < U := by dsimp [U]; linarith only [hD_lo]
        have hid : U * (c2c + c3c * v - c4c * v ^ 2) =
            (U - v) * c2c + v * (c2c + c3c * U - c4c * U ^ 2) + c4c * U * v * (U - v) := by ring
        have h1 : (U - v) * min c2c (c2c + c3c * U - c4c * U ^ 2) ≤ (U - v) * c2c :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith only [hv_le])
        have h2 : v * min c2c (c2c + c3c * U - c4c * U ^ 2) ≤
            v * (c2c + c3c * U - c4c * U ^ 2) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hv_nn
        have h3 : 0 ≤ c4c * U * v * (U - v) := by
          have : 0 ≤ U - v := by linarith only [hv_le]
          positivity
        nlinarith only [hid, h1, h2, h3, hU_pos]
      have hP_ge : 2 * D ^ 3 * (22 / 3 - 3 * D) +
          U ^ 2 * min c2c (c2c + c3c * U - c4c * U ^ 2) ≤ step2Poly v D t := by
        have ht_step : 2 * D ^ 3 * (22 / 3 - 3 * D) + v ^ 2 * (c2c + c3c * v - c4c * v ^ 2) ≤
            step2Poly v D t := by
          unfold step2Poly; dsimp [c2c, c3c, c4c]
          have : 2 * D * (2 * D + 1) * (3 / 4 : ℝ) * v ^ 3 ≤ 2 * D * (2 * D + 1) * t * v ^ 3 := by
            have : 0 ≤ 2 * D * (2 * D + 1) * v ^ 3 := by positivity
            nlinarith only [this, ht34]
          linarith only [this]
        have hmin_le0 : min c2c (c2c + c3c * U - c4c * U ^ 2) ≤ 0 :=
          le_trans (min_le_left _ _) hc2_np
        have hv2_le : v ^ 2 ≤ U ^ 2 := by nlinarith only [hv_nn, hv_le]
        have h1 : U ^ 2 * min c2c (c2c + c3c * U - c4c * U ^ 2) ≤
            v ^ 2 * min c2c (c2c + c3c * U - c4c * U ^ 2) :=
          mul_le_mul_of_nonpos_right hv2_le hmin_le0
        have h2 : v ^ 2 * min c2c (c2c + c3c * U - c4c * U ^ 2) ≤
            v ^ 2 * (c2c + c3c * v - c4c * v ^ 2) :=
          mul_le_mul_of_nonneg_left hg_conc (sq_nonneg v)
        linarith only [ht_step, h1, h2]
      -- Check BOTH branches (`c0 + U^2 * c2c ≥ 0` and `step2Poly U D (3/4) ≥ 0`) on `[2/5, 11/18]`!
      have hbr1 : 0 ≤ 2 * D ^ 3 * (22 / 3 - 3 * D) + U ^ 2 * c2c := by
        -- `2 D^3(22/3 - 3 D) + (58/25)^2 (D - 1/5)^2 D^2 (12 D - 22/3) = D^2 * (...)`
        have hid : 2 * D ^ 3 * (22 / 3 - 3 * D) + U ^ 2 * c2c =
            D ^ 2 * (2 * D * (22 / 3 - 3 * D) +
              (58 / 25 : ℝ) ^ 2 * (D - 1 / 5) ^ 2 * (12 * D - 22 / 3)) := by
          dsimp [U, c2c]; ring
        rw [hid]; refine mul_nonneg (sq_nonneg D) ?_
        -- On `[2/5, 11/18]`, `D - 1/5 ≤ 37/90`, `12 D - 22/3 ≥ 12*(2/5) - 22/3 = -38/15`,
        -- and `2 D(22/3 - 3 D) ≥ 2*(2/5)*(22/3 - 6/5) = 184/75 > 2.45`, while
        -- `(58/25)^2 * (37/90)^2 * (38/15) < 2.31`! Wait: check tighter at `u = D - 2/5`:
        have hq1 : (D - 1 / 5) ^ 2 ≤ (37 / 90 : ℝ) ^ 2 := by nlinarith only [hD_lo, hD_hi]
        have hq2 : -(38 / 15 : ℝ) ≤ 12 * D - 22 / 3 := by linarith only [hD_lo]
        have hq3 : (58 / 25 : ℝ) ^ 2 * (37 / 90 : ℝ) ^ 2 * (-(38 / 15 : ℝ)) ≤
            (58 / 25 : ℝ) ^ 2 * (D - 1 / 5) ^ 2 * (12 * D - 22 / 3) := by
          have ha : 0 ≤ (58 / 25 : ℝ) ^ 2 * (D - 1 / 5) ^ 2 := by positivity
          nlinarith only [hq1, hq2, ha, hD_hi]
        have hq4 : 2 * (2 / 5 : ℝ) * (22 / 3 - 3 * (2 / 5)) ≤ 2 * D * (22 / 3 - 3 * D) := by
          nlinarith only [hD_lo, hD_hi]
        linarith only [hq3, hq4]
      have hbr2 : 0 ≤ 2 * D ^ 3 * (22 / 3 - 3 * D) + U ^ 2 * (c2c + c3c * U - c4c * U ^ 2) := by
        have hEq : 2 * D ^ 3 * (22 / 3 - 3 * D) + U ^ 2 * (c2c + c3c * U - c4c * U ^ 2) =
            step2Poly U D (3 / 4) := by unfold step2Poly; dsimp [c2c, c3c, c4c]; ring
        rw [hEq]
        let f : ℝ → ℝ := fun u => step2Poly ((58 / 25 : ℝ) * (u + 1 / 5)) (u + 2 / 5) (3 / 4)
        set k0 : ℝ := 12817488184 / 18310546875
        set k1 : ℝ := 41979364 / 9765625
        set k2 : ℝ := 3746269196 / 732421875
        set k3 : ℝ := -(2449740536 / 146484375)
        set k4 : ℝ := -(1753063294 / 29296875)
        set k5 : ℝ := -(185443864 / 1953125)
        set k6 : ℝ := -(33949488 / 390625)
        let p : ℝ → ℝ := fun u =>
          k0 + k1 * u + k2 * u ^ 2 + k3 * u ^ 3 + k4 * u ^ 4 + k5 * u ^ 5 + k6 * u ^ 6
        let p' : ℝ → ℝ := fun u =>
          k1 + 2 * k2 * u + 3 * k3 * u ^ 2 + 4 * k4 * u ^ 3 + 5 * k5 * u ^ 4 + 6 * k6 * u ^ 5
        have hpeq : ∀ u, f u = p u := fun u => by
          dsimp [f, p, k0, k1, k2, k3, k4, k5, k6]; unfold step2Poly; ring
        have hd : ∀ u ∈ Set.Icc (0 : ℝ) (19 / 90), HasDerivAt p (p' u) u := fun u _ =>
          hasDerivAt_poly6 k0 k1 k2 k3 k4 k5 k6 u
        have hnn : ∀ u ∈ Set.Icc (0 : ℝ) (19 / 90), 0 ≤ p' u := fun u hu => by
          have hu0 : 0 ≤ u := hu.1
          have hu1 : u ≤ 19 / 90 := hu.2
          have hu2 : u ^ 2 ≤ (19 / 90 : ℝ) * u := by nlinarith only [hu0, hu1]
          have hu3 : u ^ 3 ≤ (19 / 90 : ℝ) ^ 2 * u := by nlinarith only [hu0, hu1, hu2]
          have hu4 : u ^ 4 ≤ (19 / 90 : ℝ) ^ 3 * u := by nlinarith only [hu0, hu1, hu3]
          have hu5 : u ^ 5 ≤ (19 / 90 : ℝ) ^ 4 * u := by nlinarith only [hu0, hu1, hu4]
          dsimp [p', k1, k2, k3, k4, k5, k6]
          nlinarith only [hu0, hu1, hu2, hu3, hu4, hu5]
        have hmono := le_of_hasDeriv_nonneg hd hnn (D - 2 / 5)
          ⟨by linarith only [hD_lo], by linarith only [hD_hi]⟩
        have hf_eq : f (D - 2 / 5) = step2Poly U D (3 / 4) := by
          dsimp [f, U]; congr 1 <;> ring
        have hp0 : 0 ≤ p 0 := by dsimp [p, k0]; norm_num
        linarith only [hf_eq, hpeq (D - 2 / 5), hmono, hp0]
      rcases le_total c2c (c2c + c3c * U - c4c * U ^ 2) with hmin | hmin
      · rw [min_eq_left hmin] at hP_ge; linarith only [hP_ge, hbr1]
      · rw [min_eq_right hmin] at hP_ge; linarith only [hP_ge, hbr2]

/-! #### Step 2B: High-`D` Negative Branch (`11/18 ≤ D ≤ 31/10`, `v < 0`) -/

/-- Reusable degree-6 `SignMono` certificate: if `0 ≤ p(0)`, `0 ≤ p(L)`, `0 ≤ c1`, `c3 ≤ 0`,
and `24 c4 + 120 c5 u + 360 c6 u^2 ≤ 0` on `[0, L]`, then `0 ≤ p(u)` on `[0, L]`. -/
private lemma poly6_nonneg_of_fourth_nonpos (c0 c1 c2 c3 c4 c5 c6 L u : ℝ)
    (hu0 : 0 ≤ u) (huL : u ≤ L)
    (hp0 : 0 ≤ c0)
    (hpL : 0 ≤ c0 + c1 * L + c2 * L ^ 2 + c3 * L ^ 3 + c4 * L ^ 4 + c5 * L ^ 5 + c6 * L ^ 6)
    (hc1 : 0 ≤ c1) (hc3 : c3 ≤ 0)
    (hf4 : ∀ z ∈ Set.Icc (0 : ℝ) L, 24 * c4 + 120 * c5 * z + 360 * c6 * z ^ 2 ≤ 0) :
    0 ≤ c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4 + c5 * u ^ 5 + c6 * u ^ 6 := by
  let p : ℝ → ℝ := fun z =>
    c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3 + c4 * z ^ 4 + c5 * z ^ 5 + c6 * z ^ 6
  let p1 : ℝ → ℝ := fun z =>
    c1 + 2 * c2 * z + 3 * c3 * z ^ 2 + 4 * c4 * z ^ 3 + 5 * c5 * z ^ 4 + 6 * c6 * z ^ 5
  let p2 : ℝ → ℝ := fun z =>
    2 * c2 + 6 * c3 * z + 12 * c4 * z ^ 2 + 20 * c5 * z ^ 3 + 30 * c6 * z ^ 4
  let p3 : ℝ → ℝ := fun z =>
    6 * c3 + 24 * c4 * z + 60 * c5 * z ^ 2 + 120 * c6 * z ^ 3
  let p4 : ℝ → ℝ := fun z => 24 * c4 + 120 * c5 * z + 360 * c6 * z ^ 2
  have hd1 : ∀ z ∈ Set.Icc (0 : ℝ) L, HasDerivAt p (p1 z) z := fun z _ =>
    hasDerivAt_poly6 c0 c1 c2 c3 c4 c5 c6 z
  have hd2 : ∀ z ∈ Set.Icc (0 : ℝ) L, HasDerivAt p1 (p2 z) z := fun z _ => by
    have h := hasDerivAt_poly6 c1 (2 * c2) (3 * c3) (4 * c4) (5 * c5) (6 * c6) 0 z
    have hf : (fun u => c1 + 2 * c2 * u + 3 * c3 * u ^ 2 + 4 * c4 * u ^ 3 +
        5 * c5 * u ^ 4 + 6 * c6 * u ^ 5 + 0 * u ^ 6) = p1 := by funext w; dsimp [p1]; ring
    rw [hf] at h
    convert h using 1; dsimp [p2]; ring
  have hd3 : ∀ z ∈ Set.Icc (0 : ℝ) L, HasDerivAt p2 (p3 z) z := fun z _ => by
    have h := hasDerivAt_poly4 (2 * c2) (6 * c3) (12 * c4) (20 * c5) (30 * c6) z
    convert h using 1; dsimp [p3]; ring
  have hd4 : ∀ z ∈ Set.Icc (0 : ℝ) L, HasDerivAt p3 (p4 z) z := fun z _ => by
    have h := hasDerivAt_poly3 (6 * c3) (24 * c4) (60 * c5) (120 * c6) z
    convert h using 1; dsimp [p4]; ring
  have hp3_le : ∀ z ∈ Set.Icc (0 : ℝ) L, p3 z ≤ 0 := fun z hz => by
    have hanti : AntitoneOn p3 (Set.Icc (0 : ℝ) L) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 L) ?_ ?_ ?_
      · exact fun w hw => (hd4 w hw).continuousAt.continuousWithinAt
      · exact fun w hw => (hd4 w (interior_subset hw)).differentiableAt.differentiableWithinAt
      · intro w hw
        have hw' := interior_subset hw
        rw [(hd4 w hw').deriv]
        exact hf4 w hw'
    have hle := hanti ⟨le_rfl, le_trans hz.1 hz.2⟩ hz hz.1
    have hp30 : p3 0 ≤ 0 := by dsimp [p3]; linarith only [hc3]
    linarith only [hle, hp30]
  exact nonneg_of_third_deriv_nonpos hd1 hd2 hd3
    (by dsimp [p]; linarith only [hp0]) hpL (by dsimp [p1]; linarith only [hc1]) hp3_le u ⟨hu0, huL⟩

/-- Monotone-increasing degree-4 certificate on `[0, L]`. -/
private lemma poly4_nonneg_of_deriv_nonneg (c0 c1 c2 c3 c4 L u : ℝ)
    (hu0 : 0 ≤ u) (huL : u ≤ L) (hp0 : 0 ≤ c0)
    (hd_nn : ∀ z ∈ Set.Icc (0 : ℝ) L, 0 ≤ c1 + 2 * c2 * z + 3 * c3 * z ^ 2 + 4 * c4 * z ^ 3) :
    0 ≤ c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4 := by
  let p : ℝ → ℝ := fun z => c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3 + c4 * z ^ 4
  let p1 : ℝ → ℝ := fun z => c1 + 2 * c2 * z + 3 * c3 * z ^ 2 + 4 * c4 * z ^ 3
  have hd : ∀ z ∈ Set.Icc (0 : ℝ) L, HasDerivAt p (p1 z) z := fun z _ =>
    hasDerivAt_poly4 c0 c1 c2 c3 c4 z
  have hmono := le_of_hasDeriv_nonneg hd hd_nn u ⟨hu0, huL⟩
  dsimp [p] at hmono; linarith only [hmono, hp0]

/-- Step 2B (`11/18 ≤ D ≤ 31/10`, `v < 0`): Single-Peak Theorem reduces to lower endpoint `wlo`
and 3-piece upper endpoint `whi = min(α_i (D - 1/5), 31/20)`. -/
private lemma step2_high_D_vneg {t x y : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 4 / 5 + t * x - x ^ 2) (hy : 0 ≤ 1 / 3 + t / Real.sqrt 3 * y - y ^ 2)
    (hD_lo : 11 / 18 ≤ 1 + x * y) (hv_neg : t - (x + y) < 0) :
    0 ≤ step2Poly (t - (x + y)) (1 + x * y) t := by
  set D := 1 + x * y
  set w := x + y - t
  have hw_pos : 0 < w := by dsimp [w]; linarith only [hv_neg]
  have hD_hi : D ≤ 31 / 10 := step2_D_le ht0 ht2 hx hy
  have hD_sub : 0 ≤ D - 1 / 5 := by linarith only [hD_lo]
  have hW1_ex := step2_W1_bound ht0 hx hy
  have hW2_ex : w ≤ 31 / 20 := step2_W2_le ht0 ht2 hx hy
  -- Helper: `step2Poly (-w0) D t1 ≤ step2Poly (-w0) D t` whenever `0 ≤ w0` and `t ≤ t1`.
  have ht_mono : ∀ (w0 t1 : ℝ), 0 ≤ w0 → t ≤ t1 →
      step2Poly (-w0) D t1 ≤ step2Poly (-w0) D t := fun w0 t1 hw0 htt => by
    unfold step2Poly
    have hD_nn : 0 ≤ D := by linarith only [hD_lo]
    have hc3 : 0 ≤ 2 * D * (2 * D + 1) * w0 ^ 3 := by positivity
    have hneg : (-w0) ^ 3 = -(w0 ^ 3) := by ring
    rw [hneg]; nlinarith only [hc3, htt]
  -- (1) Lower endpoint `wlo`: `0` when `D ≤ 22/9`, and `(4/5) D - 51/50` when `D ≥ 2`.
  have h_wlo : ∃ wlo : ℝ, 0 ≤ wlo ∧ wlo ≤ w ∧ 0 ≤ step2Poly (-wlo) D t := by
    rcases le_or_gt D (22 / 9 : ℝ) with hD22 | hD22
    · refine ⟨0, le_rfl, hw_pos.le, ?_⟩
      unfold step2Poly
      have hD_nn : 0 ≤ D := by linarith only [hD_lo]
      have : 0 ≤ 2 * D ^ 3 * (22 / 3 - 3 * D) :=
        mul_nonneg (by positivity) (by linarith only [hD22])
      linarith only [this]
    · have hD2 : 2 ≤ D := by linarith only [hD22]
      refine ⟨(4 / 5 : ℝ) * D - 51 / 50, by linarith only [hD2],
        step2_wlo_rat ht0 ht2 hv_neg hD2 hD_hi, ?_⟩
      have ht_hi : t ≤ 14143 / 10000 := le_trans (t_le_sqrt2 ht2) sqrt2_hi
      have hmono_t := ht_mono ((4 / 5 : ℝ) * D - 51 / 50) (14143 / 10000)
        (by linarith only [hD2]) ht_hi
      set c0 : ℝ := 2269828603 / 62500000
      set c1 : ℝ := 83321441071 / 1875000000
      set c2' : ℝ := 9573166203 / 312500000
      set c3' : ℝ := 129299931 / 7812500
      set c4' : ℝ := -(327736 / 1171875)
      set c5' : ℝ := -(352688 / 78125)
      set c6' : ℝ := -(768 / 625)
      let p : ℝ → ℝ := fun u =>
        c0 + c1 * u + c2' * u ^ 2 + c3' * u ^ 3 + c4' * u ^ 4 + c5' * u ^ 5 + c6' * u ^ 6
      let p' : ℝ → ℝ := fun u =>
        c1 + 2 * c2' * u + 3 * c3' * u ^ 2 + 4 * c4' * u ^ 3 + 5 * c5' * u ^ 4 + 6 * c6' * u ^ 5
      have hpeq : ∀ u, step2Poly (-((4 / 5 : ℝ) * (2 + u) - 51 / 50)) (2 + u) (14143 / 10000) =
          p u := fun u => by
        unfold step2Poly; dsimp [p, c0, c1, c2', c3', c4', c5', c6']; ring
      have hd : ∀ u ∈ Set.Icc (0 : ℝ) (11 / 10), HasDerivAt p (p' u) u := fun u _ =>
        hasDerivAt_poly6 c0 c1 c2' c3' c4' c5' c6' u
      have hnn : ∀ u ∈ Set.Icc (0 : ℝ) (11 / 10), 0 ≤ p' u := fun u hu => by
        have hu0 : 0 ≤ u := hu.1; have hu1 : u ≤ 11 / 10 := hu.2
        have hu2 : u ^ 2 ≤ (11 / 10 : ℝ) * u := by nlinarith only [hu0, hu1]
        have hu3 : u ^ 3 ≤ (11 / 10 : ℝ) ^ 2 * u := by nlinarith only [hu0, hu1, hu2]
        have hu4 : u ^ 4 ≤ (11 / 10 : ℝ) ^ 3 * u := by nlinarith only [hu0, hu1, hu3]
        have hu5 : u ^ 5 ≤ (11 / 10 : ℝ) ^ 4 * u := by nlinarith only [hu0, hu1, hu4]
        dsimp [p', c1, c2', c3', c4', c5', c6']
        nlinarith only [hu0, hu1, hu2, hu3, hu4, hu5]
      have hinc := le_of_hasDeriv_nonneg hd hnn (D - 2)
        ⟨by linarith only [hD2], by linarith only [hD_hi]⟩
      have hval : p (D - 2) = step2Poly (-((4 / 5 : ℝ) * D - 51 / 50)) D (14143 / 10000) := by
        rw [← hpeq (D - 2)]; congr 1 <;> ring
      have hp0 : 0 ≤ p 0 := by dsimp [p, c0]; norm_num
      linarith only [hmono_t, hval, hinc, hp0]
  -- (2) Upper endpoint `whi`: 3-piece `t`-split at `2/5` and `3/4`!
  have h_whi : ∃ whi : ℝ, w ≤ whi ∧ 0 ≤ step2Poly (-whi) D t := by
    -- Helper: `-xlo t` is antitone on `[0, ∞)` (since `(-xlo t) * xhi t = 4/5` and `xhi` rises)
    have hnx_anti : ∀ {t0 : ℝ}, 0 ≤ t0 → t0 ≤ t → -xlo t ≤ -xlo t0 := fun {t0} ht0_nn ht0_le => by
      have hsx_le : sx t0 ≤ sx t := by
        have hsq : sx t0 ^ 2 ≤ sx t ^ 2 := by
          rw [sx_sq t0, sx_sq t]; nlinarith only [ht0_nn, ht0_le]
        nlinarith only [hsq, sx_pos t0, sx_pos t]
      have hxhi_le : xhi t0 ≤ xhi t := by unfold xhi; linarith only [ht0_le, hsx_le]
      have hprod1 := xlo_mul_xhi t; have hprod0 := xlo_mul_xhi t0
      have h1 := xhi_pos t; have h0 := xhi_pos t0
      have hnx0 : 0 < -xlo t0 := by linarith only [xlo_neg t0]
      nlinarith only [hxhi_le, hprod1, hprod0, h1, h0, hnx0]
    rcases le_or_gt t (2 / 5 : ℝ) with ht25 | ht25
    · -- Piece 1: `t ∈ [0, 2/5]`, `α = 9/8`, `Dcut = 71/45`
      have hW1 : w ≤ (9 / 8 : ℝ) * (D - 1 / 5) := by
        have hnx : -xlo t ≤ 9 / 10 := by
          have h0 := hnx_anti le_rfl ht0
          have hval : -xlo 0 ≤ 9 / 10 := by
            unfold xlo
            have : sx 0 ≤ 9 / 5 := by
              have : sx 0 ^ 2 ≤ (9 / 5 : ℝ) ^ 2 := by rw [sx_sq 0]; norm_num
              nlinarith only [this, sx_pos 0]
            linarith only [this]
          linarith only [h0, hval]
        dsimp [w, D] at *; nlinarith only [hW1_ex, hnx, hD_sub]
      rcases le_or_gt D (71 / 45 : ℝ) with hDcut | hDcut
      · refine ⟨(9 / 8 : ℝ) * (D - 1 / 5), hW1, ?_⟩
        have hm := ht_mono ((9 / 8 : ℝ) * (D - 1 / 5)) (2 / 5) (by linarith only [hD_sub]) ht25
        have hpeq : step2Poly (-((9 / 8 : ℝ) * (D - 1 / 5))) D (2 / 5) =
            (268742736413 / 119439360000 : ℝ) +
            (90664773469 / 9953280000 : ℝ) * (D - 11 / 18) +
            (3354727147 / 368640000 : ℝ) * (D - 11 / 18) ^ 2 +
            (-(3465747 / 1024000 : ℝ)) * (D - 11 / 18) ^ 3 +
            (-(560073 / 81920 : ℝ)) * (D - 11 / 18) ^ 4 +
            (-(83349 / 20480 : ℝ)) * (D - 11 / 18) ^ 5 +
            (-(19683 / 4096 : ℝ)) * (D - 11 / 18) ^ 6 := by unfold step2Poly; ring
        have hnn := poly6_nonneg_of_fourth_nonpos
          (268742736413 / 119439360000) (90664773469 / 9953280000) (3354727147 / 368640000)
          (-(3465747 / 1024000)) (-(560073 / 81920)) (-(83349 / 20480)) (-(19683 / 4096))
          (71 / 45 - 11 / 18) (D - 11 / 18)
          (by linarith only [hD_lo]) (by linarith only [hDcut])
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (fun z hz => by have hz0 := hz.1; nlinarith only [hz0])
        linarith only [hm, hpeq, hnn]
      · refine ⟨31 / 20, hW2_ex, ?_⟩
        have hm := ht_mono (31 / 20) (2 / 5) (by norm_num) ht25
        have hpeq : step2Poly (-(31 / 20)) D (2 / 5) =
            (926098507 / 291600000 : ℝ) +
            (845767261 / 9720000 : ℝ) * (D - 71 / 45) +
            (21707681 / 288000 : ℝ) * (D - 71 / 45) ^ 2 +
            (563 / 100 : ℝ) * (D - 71 / 45) ^ 3 +
            (-(6 : ℝ)) * (D - 71 / 45) ^ 4 := by unfold step2Poly; ring
        have hnn := poly4_nonneg_of_deriv_nonneg
          (926098507 / 291600000) (845767261 / 9720000) (21707681 / 288000) (563 / 100) (-6)
          (31 / 10 - 71 / 45) (D - 71 / 45)
          (by linarith only [hDcut]) (by linarith only [hD_hi]) (by norm_num)
          (fun z hz => by
            have hz0 := hz.1; have hz1 := hz.2
            have hz2 : z ^ 2 ≤ (31 / 10 - 71 / 45 : ℝ) ^ 2 := by nlinarith only [hz0, hz1]
            nlinarith only [hz0, hz2])
        linarith only [hm, hpeq, hnn]
    · rcases le_or_gt t (3 / 4 : ℝ) with ht34 | ht34
      · -- Piece 2: `t ∈ (2/5, 3/4]`, `α = 9/10`, `Dcut = 173/90`
        have hW1 : w ≤ (9 / 10 : ℝ) * (D - 1 / 5) := by
          have hnx : -xlo t ≤ 18 / 25 := by
            have h0 := hnx_anti (by norm_num : (0 : ℝ) ≤ 2 / 5) ht25.le
            have hval : -xlo (2 / 5) ≤ 18 / 25 := by
              unfold xlo
              have : sx (2 / 5) ≤ 46 / 25 := by
                have : sx (2 / 5) ^ 2 ≤ (46 / 25 : ℝ) ^ 2 := by rw [sx_sq (2 / 5)]; norm_num
                nlinarith only [this, sx_pos (2 / 5)]
              linarith only [this]
            linarith only [h0, hval]
          dsimp [w, D] at *; nlinarith only [hW1_ex, hnx, hD_sub]
        rcases le_or_gt D (173 / 90 : ℝ) with hDcut | hDcut
        · refine ⟨(9 / 10 : ℝ) * (D - 1 / 5), hW1, ?_⟩
          have hm := ht_mono ((9 / 10 : ℝ) * (D - 1 / 5)) (3 / 4) (by linarith only [hD_sub]) ht34
          have hpeq : step2Poly (-((9 / 10 : ℝ) * (D - 1 / 5))) D (3 / 4) =
              (683694670733 / 291600000000 : ℝ) +
              (239060077423 / 24300000000 : ℝ) * (D - 11 / 18) +
              (10107249523 / 900000000 : ℝ) * (D - 11 / 18) ^ 2 +
              (-(305271 / 2500000 : ℝ)) * (D - 11 / 18) ^ 3 +
              (-(2894757 / 1000000 : ℝ)) * (D - 11 / 18) ^ 4 +
              (28917 / 50000 : ℝ) * (D - 11 / 18) ^ 5 +
              (-(19683 / 10000 : ℝ)) * (D - 11 / 18) ^ 6 := by unfold step2Poly; ring
          have hnn := poly6_nonneg_of_fourth_nonpos
            (683694670733 / 291600000000) (239060077423 / 24300000000) (10107249523 / 900000000)
            (-(305271 / 2500000)) (-(2894757 / 1000000)) (28917 / 50000) (-(19683 / 10000))
            (173 / 90 - 11 / 18) (D - 11 / 18)
            (by linarith only [hD_lo]) (by linarith only [hDcut])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (fun z _ => by nlinarith only [sq_nonneg (z - 1 / 20)])
          linarith only [hm, hpeq, hnn]
        · refine ⟨31 / 20, hW2_ex, ?_⟩
          have hm := ht_mono (31 / 20) (3 / 4) (by norm_num) ht34
          have hpeq : step2Poly (-(31 / 20)) D (3 / 4) =
              (628500341591 / 34992000000 : ℝ) +
              (22805255227 / 194400000 : ℝ) * (D - 173 / 90) +
              (34419371 / 480000 : ℝ) * (D - 173 / 90) ^ 2 +
              (-(791 / 300 : ℝ)) * (D - 173 / 90) ^ 3 +
              (-(6 : ℝ)) * (D - 173 / 90) ^ 4 := by unfold step2Poly; ring
          have hnn := poly4_nonneg_of_deriv_nonneg
            (628500341591 / 34992000000) (22805255227 / 194400000) (34419371 / 480000)
            (-(791 / 300)) (-6) (31 / 10 - 173 / 90) (D - 173 / 90)
            (by linarith only [hDcut]) (by linarith only [hD_hi]) (by norm_num)
            (fun z hz => by
              have hz0 := hz.1; have hz1 := hz.2
              have hz2 : z ^ 2 ≤ (31 / 10 - 173 / 90 : ℝ) * z := by nlinarith only [hz0, hz1]
              have hz3 : z ^ 3 ≤ (31 / 10 - 173 / 90 : ℝ) ^ 2 * z := by
                nlinarith only [hz0, hz1, hz2]
              nlinarith only [hz0, hz1, hz2, hz3])
          linarith only [hm, hpeq, hnn]
      · -- Piece 3: `t ∈ (3/4, √2]`, `α = 3/4`, `Dcut = 34/15`
        have ht_hi : t ≤ 14143 / 10000 := le_trans (t_le_sqrt2 ht2) sqrt2_hi
        have hW1 : w ≤ (3 / 4 : ℝ) * (D - 1 / 5) := by
          have hnx : -xlo t ≤ 3 / 5 := by
            have h0 := hnx_anti (by norm_num : (0 : ℝ) ≤ 3 / 4) ht34.le
            have hval : -xlo (3 / 4) ≤ 3 / 5 := by
              unfold xlo
              have : sx (3 / 4) ≤ 39 / 20 := by
                have : sx (3 / 4) ^ 2 ≤ (39 / 20 : ℝ) ^ 2 := by rw [sx_sq (3 / 4)]; norm_num
                nlinarith only [this, sx_pos (3 / 4)]
              linarith only [this]
            linarith only [h0, hval]
          dsimp [w, D] at *; nlinarith only [hW1_ex, hnx, hD_sub]
        rcases le_or_gt D (34 / 15 : ℝ) with hDcut | hDcut
        · refine ⟨(3 / 4 : ℝ) * (D - 1 / 5), hW1, ?_⟩
          have hm := ht_mono ((3 / 4 : ℝ) * (D - 1 / 5)) (14143 / 10000)
            (by linarith only [hD_sub]) ht_hi
          have hpeq : step2Poly (-((3 / 4 : ℝ) * (D - 1 / 5))) D (14143 / 10000) =
              (1325579783623 / 559872000000 : ℝ) +
              (8041961081 / 810000000 : ℝ) * (D - 11 / 18) +
              (31867063019 / 2880000000 : ℝ) * (D - 11 / 18) ^ 2 +
              (-(10210061 / 8000000 : ℝ)) * (D - 11 / 18) ^ 3 +
              (-(13511853 / 3200000 : ℝ)) * (D - 11 / 18) ^ 4 +
              (80757 / 80000 : ℝ) * (D - 11 / 18) ^ 5 +
              (-(243 / 256 : ℝ)) * (D - 11 / 18) ^ 6 := by unfold step2Poly; ring
          have hnn := poly6_nonneg_of_fourth_nonpos
            (1325579783623 / 559872000000) (8041961081 / 810000000) (31867063019 / 2880000000)
            (-(10210061 / 8000000)) (-(13511853 / 3200000)) (80757 / 80000) (-(243 / 256))
            (34 / 15 - 11 / 18) (D - 11 / 18)
            (by linarith only [hD_lo]) (by linarith only [hDcut])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (fun z _ => by nlinarith only [sq_nonneg (z - 18 / 100)])
          linarith only [hm, hpeq, hnn]
        · refine ⟨31 / 20, hW2_ex, ?_⟩
          have hm := ht_mono (31 / 20) (14143 / 10000) (by norm_num) ht_hi
          have hpeq : step2Poly (-(31 / 20)) D (14143 / 10000) =
              (23441819611 / 5062500000 : ℝ) +
              (68990810437 / 600000000 : ℝ) * (D - 34 / 15) +
              (137040689 / 2500000 : ℝ) * (D - 34 / 15) ^ 2 +
              (-(3271 / 300 : ℝ)) * (D - 34 / 15) ^ 3 +
              (-(6 : ℝ)) * (D - 34 / 15) ^ 4 := by unfold step2Poly; ring
          have hnn := poly4_nonneg_of_deriv_nonneg
            (23441819611 / 5062500000) (68990810437 / 600000000) (137040689 / 2500000)
            (-(3271 / 300)) (-6) (31 / 10 - 34 / 15) (D - 34 / 15)
            (by linarith only [hDcut]) (by linarith only [hD_hi]) (by norm_num)
            (fun z hz => by
              have hz0 := hz.1; have hz1 := hz.2
              have hz2 : z ^ 2 ≤ (31 / 10 - 34 / 15 : ℝ) * z := by nlinarith only [hz0, hz1]
              have hz3 : z ^ 3 ≤ (31 / 10 - 34 / 15 : ℝ) ^ 2 * z := by
                nlinarith only [hz0, hz1, hz2]
              nlinarith only [hz0, hz1, hz2, hz3])
          linarith only [hm, hpeq, hnn]
  obtain ⟨wlo, hwlo0, hwlo_le, hP_lo⟩ := h_wlo
  obtain ⟨whi, hwhi_ge, hP_hi⟩ := h_whi
  have hpk := step2_single_peak_neg (t := t) hD_lo hwlo0 hwlo_le hwhi_ge
  have hv_eq : t - (x + y) = -w := by dsimp [w]; ring
  rw [hv_eq]
  exact le_trans (le_min hP_lo hP_hi) hpk

/-! #### Step 2C: High-`D` Positive Branch (`D ≥ 11/18`, `v ≥ 0`) via Sign-Split & `SignMono` -/

/-- Right-corner curve positivity `0 ≤ step2Poly (U2 t) (Dcap t) t` for all `t ∈ [0, √2]`. -/
private lemma step2_corner_curve_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2) :
    0 ≤ step2Poly (U2 t) (Dcap t) t := by
  have ht_le : t ≤ Real.sqrt 2 := t_le_sqrt2 ht2
  have ht_hi : t ≤ 14143 / 10000 := le_trans ht_le sqrt2_hi
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr3_lo : (5773 / 10000 : ℝ) ≤ 1 / Real.sqrt 3 := by
    rw [le_div_iff₀ h3_pos]; linarith only [sqrt3_hi]
  have hr3_hi : 1 / Real.sqrt 3 ≤ (5774 / 10000 : ℝ) := by
    rw [div_le_iff₀ h3_pos]; linarith only [sqrt3_lo]
  have htr3_lo : (5773 / 10000 : ℝ) * t ≤ t / Real.sqrt 3 := by
    have := mul_le_mul_of_nonneg_left hr3_lo ht0
    linarith only [this, show t / Real.sqrt 3 = t * (1 / Real.sqrt 3) by ring]
  have htr3_hi : t / Real.sqrt 3 ≤ (5774 / 10000 : ℝ) * t := by
    have := mul_le_mul_of_nonneg_left hr3_hi ht0
    linarith only [this, show t / Real.sqrt 3 = t * (1 / Real.sqrt 3) by ring]
  have hU2_nn : 0 ≤ U2 t := by
    unfold U2; linarith only [ht0, xlo_neg t, ylo_neg t]
  have hDcap_ge1 : 1 ≤ Dcap t := by
    unfold Dcap; have h1 := xlo_neg t; have h2 := ylo_neg t; nlinarith only [h1, h2]
  have hDcap_le : Dcap t ≤ 153 / 100 := by
    unfold Dcap
    have hx_le : -xlo t ≤ 9 / 10 := by
      unfold xlo
      have : sx t ≤ t + 9 / 5 := by
        have hsq : sx t ^ 2 ≤ (t + 9 / 5) ^ 2 := by rw [sx_sq t]; nlinarith only [ht0]
        nlinarith only [hsq, sx_pos t, ht0]
      linarith only [this]
    have hy_le : -ylo t ≤ 578 / 1000 := by
      unfold ylo
      have : sy t ≤ t / Real.sqrt 3 + 1156 / 1000 := by
        have h3 : (t / Real.sqrt 3) ^ 2 = t ^ 2 / 3 := by rw [div_pow, sq_sqrt3]
        have hsq : sy t ^ 2 ≤ (t / Real.sqrt 3 + 1156 / 1000) ^ 2 := by
          rw [sy_sq t]
          have hnn : 0 ≤ t / Real.sqrt 3 := div_nonneg ht0 h3_pos.le
          nlinarith only [h3, hnn]
        have hnn : 0 ≤ t / Real.sqrt 3 := div_nonneg ht0 h3_pos.le
        nlinarith only [hsq, sy_pos t, hnn]
      linarith only [this]
    have hmul : (-xlo t) * (-ylo t) ≤ (9 / 10 : ℝ) * (578 / 1000) :=
      mul_le_mul hx_le hy_le (by linarith only [ylo_neg t]) (by norm_num)
    nlinarith only [hmul]
  -- Helper: if `U2 t ≤ u` and `d ≤ Dcap t` with `112/100 ≤ d`, `u ≤ 215/100`,
  -- and `0 ≤ (36 d^2 - 44/3 d) + (8 d + 2) t u - (6 d + 2) u^2`,
  -- then `step2Poly u d t ≤ step2Poly (U2 t) (Dcap t) t` (via Single-Peak in `v` + ∂P/∂D ≥ 0)!
  have h_reduce : ∀ {u d : ℝ}, U2 t ≤ u → d ≤ Dcap t → 112 / 100 ≤ d → u ≤ 215 / 100 →
      0 ≤ (36 * d ^ 2 - 44 / 3 * d) + (8 * d + 2) * t * u - (6 * d + 2) * u ^ 2 →
      0 ≤ step2Poly u d t → 0 ≤ step2Poly (U2 t) (Dcap t) t :=
    fun {u d} hu hd hd112 hu215 hbr hP => by
    -- First `step2Poly u d t ≤ step2Poly u (Dcap t) t` since `∂/∂D ≥ 0` on `[d, Dcap t]`!
    let g : ℝ → ℝ := fun D =>
      (-u ^ 4) + (-2 * u ^ 4 + 2 * t * u ^ 3) * D +
      (-3 * u ^ 4 + 4 * t * u ^ 3 - 22 / 3 * u ^ 2) * D ^ 2 +
      (12 * u ^ 2 + 44 / 3) * D ^ 3 + (-6) * D ^ 4
    let g' : ℝ → ℝ := fun D =>
      (-2 * u ^ 4 + 2 * t * u ^ 3) +
      2 * (-3 * u ^ 4 + 4 * t * u ^ 3 - 22 / 3 * u ^ 2) * D +
      3 * (12 * u ^ 2 + 44 / 3) * D ^ 2 + 4 * (-6) * D ^ 3
    have hgeq : ∀ D, step2Poly u D t = g D := fun D => by unfold step2Poly; dsimp [g]; ring
    have hdg : ∀ D ∈ Set.Icc d (Dcap t), HasDerivAt g (g' D) D := fun D _ =>
      hasDerivAt_poly4 _ _ _ _ _ D
    have hgnn : ∀ D ∈ Set.Icc d (Dcap t), 0 ≤ g' D := fun D hD => by
      have hid : g' D = 4 * D ^ 2 * (11 - 6 * D) +
          u ^ 2 * ((36 * D ^ 2 - 44 / 3 * D) + (8 * D + 2) * t * u - (6 * D + 2) * u ^ 2) := by
        dsimp [g']; ring
      rw [hid]
      have hD_le : D ≤ 153 / 100 := le_trans hD.2 hDcap_le
      have h1 : 0 ≤ 4 * D ^ 2 * (11 - 6 * D) :=
        mul_nonneg (by positivity) (by linarith only [hD_le])
      have hbr_D : 0 ≤ (36 * D ^ 2 - 44 / 3 * D) + (8 * D + 2) * t * u - (6 * D + 2) * u ^ 2 := by
        have hdiff : ((36 * D ^ 2 - 44 / 3 * D) + (8 * D + 2) * t * u - (6 * D + 2) * u ^ 2) -
            ((36 * d ^ 2 - 44 / 3 * d) + (8 * d + 2) * t * u - (6 * d + 2) * u ^ 2) =
            (D - d) * (36 * (D + d) - 44 / 3 + 8 * t * u - 6 * u ^ 2) := by ring
        have hu_nn : 0 ≤ u := le_trans hU2_nn hu
        have hfac : 0 ≤ 36 * (D + d) - 44 / 3 + 8 * t * u - 6 * u ^ 2 := by
          have : 0 ≤ 8 * t * u := by positivity
          have : u ^ 2 ≤ (215 / 100 : ℝ) ^ 2 := by nlinarith only [hu_nn, hu215]
          nlinarith only [hD.1, hd112, this, ‹0 ≤ 8 * t * u›]
        have hmul : 0 ≤ (D - d) * (36 * (D + d) - 44 / 3 + 8 * t * u - 6 * u ^ 2) :=
          mul_nonneg (by linarith only [hD.1]) hfac
        linarith only [hdiff, hmul, hbr]
      have h2 : 0 ≤ u ^ 2 *
          ((36 * D ^ 2 - 44 / 3 * D) + (8 * D + 2) * t * u - (6 * D + 2) * u ^ 2) :=
        mul_nonneg (sq_nonneg u) hbr_D
      linarith only [h1, h2]
    have hD_step : step2Poly u d t ≤ step2Poly u (Dcap t) t := by
      have := le_of_hasDeriv_nonneg hdg hgnn (Dcap t) ⟨hd, le_rfl⟩
      simpa [hgeq] using this
    -- Next `0 ≤ step2Poly 0 (Dcap t) t` and Single-Peak in `v` give the claim!
    have hP0 : 0 ≤ step2Poly 0 (Dcap t) t := by
      unfold step2Poly
      have : 0 ≤ 2 * Dcap t ^ 3 * (22 / 3 - 3 * Dcap t) :=
        mul_nonneg (by positivity) (by linarith only [hDcap_le])
      linarith only [this]
    have hpk := step2_single_peak_pos (D := Dcap t) (t := t) (v := U2 t) (U := u)
      (by linarith only [hDcap_ge1]) hU2_nn hu
    exact le_trans (le_min hP0 (le_trans hP hD_step)) hpk
  rcases le_or_gt t 1 with ht1 | ht1
  · -- Piece 1: `t ∈ [0, 1]`: `U2 t ≤ 37/25 + (41/100) t`, `Dcap t ≥ 36/25 - (29/100) t`
    have hU2_up : U2 t ≤ 37 / 25 + (41 / 100 : ℝ) * t := by
      have hsx_le : sx t ≤ 179 / 100 + (26 / 100 : ℝ) * t := by
        have hsq : sx t ^ 2 ≤ (179 / 100 + (26 / 100 : ℝ) * t) ^ 2 := by
          rw [sx_sq t]
          have ht2_lin : t ^ 2 ≤ t := by nlinarith only [ht0, ht1]
          nlinarith only [ht0, ht2_lin]
        nlinarith only [hsq, sx_pos t, ht0]
      have hsy_le : sy t ≤ 1156 / 1000 + (136 / 1000 : ℝ) * t := by
        have hsq : sy t ^ 2 ≤ (1156 / 1000 + (136 / 1000 : ℝ) * t) ^ 2 := by
          rw [sy_sq t]
          have ht2_lin : t ^ 2 ≤ t := by nlinarith only [ht0, ht1]
          nlinarith only [ht0, ht2_lin]
        nlinarith only [hsq, sy_pos t, ht0]
      unfold U2 xlo ylo; linarith only [hsx_le, hsy_le, htr3_lo, ht0, ht1]
    have hDcap_lo : 36 / 25 - (29 / 100 : ℝ) * t ≤ Dcap t := by
      have hsx_ge : 1649 / 1000 + (386 / 1000 : ℝ) * t ≤ sx t := by
        have hsq : (1649 / 1000 + (386 / 1000 : ℝ) * t) ^ 2 ≤ sx t ^ 2 := by
          rw [sx_sq t]; nlinarith only [sq_nonneg (t - 75 / 100)]
        nlinarith only [hsq, sx_pos t, ht0]
      have hsy_ge : 1081 / 1000 + (202 / 1000 : ℝ) * t ≤ sy t := by
        have hsq : (1081 / 1000 + (202 / 1000 : ℝ) * t) ^ 2 ≤ sy t ^ 2 := by
          rw [sy_sq t]; nlinarith only [sq_nonneg (t - 75 / 100)]
        nlinarith only [hsq, sy_pos t, ht0]
      have hLx : (1649 / 1000 - (614 / 1000 : ℝ) * t) / 2 ≤ -xlo t := by
        unfold xlo; linarith only [hsx_ge]
      have hLy : (1081 / 1000 - (3754 / 10000 : ℝ) * t) / 2 ≤ -ylo t := by
        unfold ylo; linarith only [hsy_ge, htr3_hi]
      have hLx_nn : 0 ≤ (1649 / 1000 - (614 / 1000 : ℝ) * t) / 2 := by linarith only [ht1]
      have hLy_nn : 0 ≤ (1081 / 1000 - (3754 / 10000 : ℝ) * t) / 2 := by linarith only [ht1]
      have hprod : ((1649 / 1000 - (614 / 1000 : ℝ) * t) / 2) *
          ((1081 / 1000 - (3754 / 10000 : ℝ) * t) / 2) ≤ (-xlo t) * (-ylo t) :=
        mul_le_mul hLx hLy hLy_nn (by linarith only [xlo_neg t])
      have hquad : 36 / 25 - (29 / 100 : ℝ) * t ≤
          1 + ((1649 / 1000 - (614 / 1000 : ℝ) * t) / 2) *
              ((1081 / 1000 - (3754 / 10000 : ℝ) * t) / 2) := by
        nlinarith only [sq_nonneg (t - 26 / 100)]
      unfold Dcap; nlinarith only [hprod, hquad]
    refine h_reduce hU2_up hDcap_lo (by linarith only [ht1]) (by linarith only [ht1]) ?_ ?_
    · -- Bracket `≥ 20.1` on `[0, 1]`
      set u := 37 / 25 + (41 / 100 : ℝ) * t
      set d := 36 / 25 - (29 / 100 : ℝ) * t
      have ht2_le : t ^ 2 ≤ 1 := by nlinarith only [ht0, ht1]
      have ht3_le : t ^ 3 ≤ 1 := by nlinarith only [ht0, ht1, ht2_le]
      have hbr_eq : (36 * d ^ 2 - 44 / 3 * d) + (8 * d + 2) * t * u - (6 * d + 2) * u ^ 2 =
          (472246 / 15625 : ℝ) - (1397407 / 93750 : ℝ) * t +
          (136507 / 25000 : ℝ) * t ^ 2 - (329353 / 500000 : ℝ) * t ^ 3 := by dsimp [u, d]; ring
      nlinarith only [hbr_eq, ht0, ht1, ht2_le, ht3_le, sq_nonneg t]
    · -- `t ↦ step2Poly (37/25 + 41/100 t) (36/25 - 29/100 t) t` is DECREASING on `[0, 1]`!
      set c0 : ℝ := 3591620807 / 244140625
      set c1 : ℝ := -(8457281921 / 488281250)
      set c2' : ℝ := 25214701079 / 11718750000
      set c3' : ℝ := 1463856412 / 732421875
      set c4' : ℝ := -(112900850689 / 187500000000)
      set c5' : ℝ := -(2102398123 / 25000000000)
      set c6' : ℝ := 16055629397 / 1000000000000
      let p : ℝ → ℝ := fun z =>
        c0 + c1 * z + c2' * z ^ 2 + c3' * z ^ 3 + c4' * z ^ 4 + c5' * z ^ 5 + c6' * z ^ 6
      let p' : ℝ → ℝ := fun z =>
        c1 + 2 * c2' * z + 3 * c3' * z ^ 2 + 4 * c4' * z ^ 3 + 5 * c5' * z ^ 4 + 6 * c6' * z ^ 5
      have hpeq : ∀ z, step2Poly (37 / 25 + 41 / 100 * z) (36 / 25 - 29 / 100 * z) z = p z :=
        fun z => by unfold step2Poly; dsimp [p, c0, c1, c2', c3', c4', c5', c6']; ring
      have hd : ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt p (p' z) z := fun z _ =>
        hasDerivAt_poly6 c0 c1 c2' c3' c4' c5' c6' z
      have hnp : ∀ z ∈ Set.Icc (0 : ℝ) 1, p' z ≤ 0 := fun z hz => by
        have hz0 := hz.1; have hz1 := hz.2
        have hz2 : z ^ 2 ≤ 1 := by nlinarith only [hz0, hz1]
        have hz3 : 0 ≤ z ^ 3 := by positivity
        have hz4 : 0 ≤ z ^ 4 := by positivity
        have hz5 : z ^ 5 ≤ 1 := by nlinarith only [hz0, hz1, hz2, hz3, hz4]
        dsimp [p', c1, c2', c3', c4', c5', c6']
        nlinarith only [hz0, hz1, hz2, hz3, hz4, hz5]
      have hdec := le_of_hasDeriv_nonpos hd hnp t ⟨ht0, ht1⟩
      have hp1 : 0 ≤ p 1 := by dsimp [p, c0, c1, c2', c3', c4', c5', c6']; norm_num
      linarith only [hpeq t, hdec, hp1]
  · -- Piece 2: `t ∈ (1, √2]`: `U2 t ≤ 1243/1000 + (16/25) t`, `Dcap t ≥ 129/100 - (57/500) t`
    have hU2_up : U2 t ≤ 1243 / 1000 + (16 / 25 : ℝ) * t := by
      have hsx_le : sx t ≤ 1492 / 1000 + (558 / 1000 : ℝ) * t := by
        have hsq : sx t ^ 2 ≤ (1492 / 1000 + (558 / 1000 : ℝ) * t) ^ 2 := by
          rw [sx_sq t]
          -- Concave quadratic in `t`, positive at `t = 1` and `t = 14143/10000`!
          have hfac : 0 ≤ (t - 1) * (14143 / 10000 - t) :=
            mul_nonneg (by linarith only [ht1]) (by linarith only [ht_hi])
          nlinarith only [hfac, ht1, ht_hi]
        nlinarith only [hsq, sx_pos t, ht0]
      have hsy_le : sy t ≤ 994 / 1000 + (298 / 1000 : ℝ) * t := by
        have hsq : sy t ^ 2 ≤ (994 / 1000 + (298 / 1000 : ℝ) * t) ^ 2 := by
          rw [sy_sq t]
          have hfac : 0 ≤ (t - 1) * (14143 / 10000 - t) :=
            mul_nonneg (by linarith only [ht1]) (by linarith only [ht_hi])
          nlinarith only [hfac, ht1, ht_hi]
        nlinarith only [hsq, sy_pos t, ht0]
      unfold U2 xlo ylo; linarith only [hsx_le, hsy_le, htr3_lo, ht1, ht_hi]
    have hDcap_lo : 129 / 100 - (57 / 500 : ℝ) * t ≤ Dcap t := by
      have hsx_ge : 1427 / 1000 + (602 / 1000 : ℝ) * t ≤ sx t := by
        have hsq : (1427 / 1000 + (602 / 1000 : ℝ) * t) ^ 2 ≤ sx t ^ 2 := by
          rw [sx_sq t]; nlinarith only [sq_nonneg (t - 135 / 100)]
        nlinarith only [hsq, sx_pos t, ht0]
      have hsy_ge : 957 / 1000 + (323 / 1000 : ℝ) * t ≤ sy t := by
        have hsq : (957 / 1000 + (323 / 1000 : ℝ) * t) ^ 2 ≤ sy t ^ 2 := by
          rw [sy_sq t]; nlinarith only [sq_nonneg (t - 135 / 100)]
        nlinarith only [hsq, sy_pos t, ht0]
      have hLx : (1427 / 1000 - (398 / 1000 : ℝ) * t) / 2 ≤ -xlo t := by
        unfold xlo; linarith only [hsx_ge]
      have hLy : (957 / 1000 - (2544 / 10000 : ℝ) * t) / 2 ≤ -ylo t := by
        unfold ylo; linarith only [hsy_ge, htr3_hi]
      have hLy_nn : 0 ≤ (957 / 1000 - (2544 / 10000 : ℝ) * t) / 2 := by linarith only [ht_hi]
      have hprod : ((1427 / 1000 - (398 / 1000 : ℝ) * t) / 2) *
          ((957 / 1000 - (2544 / 10000 : ℝ) * t) / 2) ≤ (-xlo t) * (-ylo t) :=
        mul_le_mul hLx hLy hLy_nn (by linarith only [xlo_neg t])
      have hquad : 129 / 100 - (57 / 500 : ℝ) * t ≤
          1 + ((1427 / 1000 - (398 / 1000 : ℝ) * t) / 2) *
              ((957 / 1000 - (2544 / 10000 : ℝ) * t) / 2) := by
        nlinarith only [sq_nonneg (t - 135 / 100)]
      unfold Dcap; nlinarith only [hprod, hquad]
    refine h_reduce hU2_up hDcap_lo (by linarith only [ht_hi]) (by linarith only [ht_hi]) ?_ ?_
    · -- Bracket `≥ 21.9` on `[1, 14143/10000]`
      set u := 1243 / 1000 + (16 / 25 : ℝ) * t
      set d := 129 / 100 - (57 / 500 : ℝ) * t
      have hd_lo : 112 / 100 ≤ d := by dsimp [d]; linarith only [ht_hi]
      have hd_hi : d ≤ 118 / 100 := by dsimp [d]; linarith only [ht1]
      have hu_lo : 188 / 100 ≤ u := by dsimp [u]; linarith only [ht1]
      have hu_hi : u ≤ 215 / 100 := by dsimp [u]; linarith only [ht_hi]
      -- Direct 1-line lower bound: `36 d^2 - 44/3 d ≥ 28.7`, `(8 d + 2) t u ≥ 20.6`!
      have h1 : 287 / 10 ≤ 36 * d ^ 2 - 44 / 3 * d := by nlinarith only [hd_lo]
      have h2 : 206 / 10 ≤ (8 * d + 2) * t * u := by
        have ha : 1096 / 100 ≤ 8 * d + 2 := by linarith only [hd_lo]
        have htu : 188 / 100 ≤ t * u := by nlinarith only [ht1, hu_lo]
        nlinarith only [ha, htu]
      have h3 : (6 * d + 2) * u ^ 2 ≤ 420 / 10 := by
        have ha : 6 * d + 2 ≤ 908 / 100 := by linarith only [hd_hi]
        have hu2 : u ^ 2 ≤ (215 / 100 : ℝ) ^ 2 := by nlinarith only [hu_lo, hu_hi]
        nlinarith only [ha, hu2, hu_lo]
      linarith only [h1, h2, h3]
    · -- `step2Poly (1243/1000 + 16/25 (1+u)) (129/100 - 57/500 (1+u)) (1+u)` DECREASES!
      set c0 : ℝ := 30889594957011679 / 7812500000000000
      set c1 : ℝ := -(166328945840126489 / 15625000000000000)
      set c2' : ℝ := 763670019656780733 / 250000000000000000
      set c3' : ℝ := 3438153767360341 / 1562500000000000
      set c4' : ℝ := -(4423940625851 / 19531250000000)
      set c5' : ℝ := -(3603190248 / 30517578125)
      set c6' : ℝ := 43250688 / 6103515625
      let p : ℝ → ℝ := fun z =>
        c0 + c1 * z + c2' * z ^ 2 + c3' * z ^ 3 + c4' * z ^ 4 + c5' * z ^ 5 + c6' * z ^ 6
      let p' : ℝ → ℝ := fun z =>
        c1 + 2 * c2' * z + 3 * c3' * z ^ 2 + 4 * c4' * z ^ 3 + 5 * c5' * z ^ 4 + 6 * c6' * z ^ 5
      have hpeq : ∀ z, step2Poly (1243 / 1000 + 16 / 25 * (1 + z))
          (129 / 100 - 57 / 500 * (1 + z)) (1 + z) = p z := fun z => by
        unfold step2Poly; dsimp [p, c0, c1, c2', c3', c4', c5', c6']; ring
      have hd : ∀ z ∈ Set.Icc (0 : ℝ) (4143 / 10000), HasDerivAt p (p' z) z := fun z _ =>
        hasDerivAt_poly6 c0 c1 c2' c3' c4' c5' c6' z
      have hnp : ∀ z ∈ Set.Icc (0 : ℝ) (4143 / 10000), p' z ≤ 0 := fun z hz => by
        have hz0 := hz.1; have hz1 := hz.2
        have hz2 : z ^ 2 ≤ (4143 / 10000 : ℝ) ^ 2 := by nlinarith only [hz0, hz1]
        have hz3 : 0 ≤ z ^ 3 := by positivity
        have hz4 : 0 ≤ z ^ 4 := by positivity
        have hz5 : z ^ 5 ≤ (4143 / 10000 : ℝ) ^ 5 := by nlinarith only [hz0, hz1, hz2, hz3, hz4]
        dsimp [p', c1, c2', c3', c4', c5', c6']
        nlinarith only [hz0, hz1, hz2, hz3, hz4, hz5]
      have hdec := le_of_hasDeriv_nonpos hd hnp (t - 1)
        ⟨by linarith only [ht1], by linarith only [ht_hi]⟩
      have hp_end : 0 ≤ p (4143 / 10000) := by
        dsimp [p, c0, c1, c2', c3', c4', c5', c6']; norm_num
      have hval : p (t - 1) =
          step2Poly (1243 / 1000 + 16 / 25 * t) (129 / 100 - 57 / 500 * t) t := by
        rw [← hpeq (t - 1)]; congr 1 <;> ring
      linarith only [hval, hdec, hp_end]

/-- Step 2C (`11/18 ≤ D`, `v ≥ 0`): Sign-split into Subcase 1A (`x ≥ 0, y ≥ 0` — 1-line sum of
3 nonnegative terms) and Subcase 1B (`x < 0 ∨ y < 0` — order-5 `SignMono` chain in `D` reducing
to `D = 11/18` and the corner curve `D = Dcap(t)`). -/
private lemma step2_high_D_vpos {t x y : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 4 / 5 + t * x - x ^ 2) (hy : 0 ≤ 1 / 3 + t / Real.sqrt 3 * y - y ^ 2)
    (hD_lo : 11 / 18 ≤ 1 + x * y) (hv_nn : 0 ≤ t - (x + y)) :
    0 ≤ step2Poly (t - (x + y)) (1 + x * y) t := by
  set D := 1 + x * y
  set v := t - (x + y)
  by_cases hpos : 0 ≤ x ∧ 0 ≤ y
  · -- Subcase 1A (`x ≥ 0 ∧ y ≥ 0`): `1 ≤ D ≤ 3/2` and `0 ≤ v ≤ t`!
    have hD_ge1 : 1 ≤ D := by dsimp [D]; nlinarith only [hpos.1, hpos.2]
    have hD_le32 : D ≤ 3 / 2 := by
      have h1 : 4 * (x * y) ≤ (x + y) ^ 2 := by nlinarith only [sq_nonneg (x - y)]
      have h2 : x + y ≤ t := by linarith only [hv_nn]
      have h3 : (x + y) ^ 2 ≤ t ^ 2 := by nlinarith only [hpos.1, hpos.2, h2]
      dsimp [D]; linarith only [h1, h3, ht2]
    have hv_le_t : v ≤ t := by dsimp [v]; linarith only [hpos.1, hpos.2]
    have hP0 : 0 ≤ step2Poly 0 D t := by
      unfold step2Poly
      have : 0 ≤ 2 * D ^ 3 * (22 / 3 - 3 * D) :=
        mul_nonneg (by positivity) (by linarith only [hD_le32])
      linarith only [this]
    have hPt : 0 ≤ step2Poly t D t := by
      have hid : step2Poly t D t =
          2 * D ^ 3 * (22 / 3 - 3 * D) + D ^ 2 * (12 * D - 22 / 3) * t ^ 2 +
          (D ^ 2 - 1) * t ^ 4 := by unfold step2Poly; ring
      rw [hid]
      have h1 : 0 ≤ 2 * D ^ 3 * (22 / 3 - 3 * D) :=
        mul_nonneg (by positivity) (by linarith only [hD_le32])
      have h2 : 0 ≤ D ^ 2 * (12 * D - 22 / 3) * t ^ 2 :=
        mul_nonneg (mul_nonneg (sq_nonneg D) (by linarith only [hD_ge1])) (sq_nonneg t)
      have h3 : 0 ≤ (D ^ 2 - 1) * t ^ 4 :=
        mul_nonneg (by nlinarith only [hD_ge1]) (by positivity)
      linarith only [h1, h2, h3]
    exact le_trans (le_min hP0 hPt) (step2_single_peak_pos hD_lo hv_nn hv_le_t)
  · -- Subcase 1B (`x < 0 ∨ y < 0`): `D ≤ Dcap(t)` and `v ≤ (5/4) xhi(t) (D - 1/5)`!
    have hD_le_cap : D ≤ Dcap t := by
      have hx_lo := (x_bounds_of_qmid hx).1
      have hy_lo := (y_bounds_of_q3 hy).1
      have hxl := xlo_neg t; have hyl := ylo_neg t
      unfold Dcap; dsimp [D]
      by_cases hx0 : x < 0
      · by_cases hy0 : y < 0
        · nlinarith only [hx_lo, hy_lo, hx0, hy0, hxl, hyl]
        · push Not at hy0; nlinarith only [hx0, hy0, hxl, hyl]
      · push Not at hx0
        have hy0 : y < 0 := by
          by_contra h; push Not at h; exact hpos ⟨hx0, h⟩
        nlinarith only [hx0, hy0, hxl, hyl]
    set a : ℝ := (5 / 4 : ℝ) * xhi t
    set u : ℝ := a ^ 2
    have hv_le_U1 : v ≤ a * (D - 1 / 5) := step2_U1_bound ht0 hx hy
    have hta : t * a = (4 / 5 : ℝ) * u - 1 := by
      dsimp [u, a]; unfold xhi
      have hsq := sx_sq t
      nlinarith only [hsq]
    have hu_ge : 5 / 4 ≤ u := by
      dsimp [u, a]; unfold xhi
      have hsq := sx_sq t; have hp := sx_pos t
      nlinarith only [hsq, hp, ht0]
    -- Single-Peak in `v` reduces to `step2Poly 0 D t ≥ 0` and `step2Poly (a (D - 1/5)) D t ≥ 0`!
    have hP0 : 0 ≤ step2Poly 0 D t := by
      unfold step2Poly
      have hDcap_le : Dcap t ≤ 153 / 100 := by
        unfold Dcap
        have hx_le : -xlo t ≤ 9 / 10 := by
          unfold xlo
          have : sx t ≤ t + 9 / 5 := by
            have hsq : sx t ^ 2 ≤ (t + 9 / 5) ^ 2 := by rw [sx_sq t]; nlinarith only [ht0]
            nlinarith only [hsq, sx_pos t, ht0]
          linarith only [this]
        have hy_le : -ylo t ≤ 578 / 1000 := by
          unfold ylo
          have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
          have hnn : 0 ≤ t / Real.sqrt 3 := div_nonneg ht0 h3_pos.le
          have : sy t ≤ t / Real.sqrt 3 + 1156 / 1000 := by
            have h3 : (t / Real.sqrt 3) ^ 2 = t ^ 2 / 3 := by rw [div_pow, sq_sqrt3]
            have hsq : sy t ^ 2 ≤ (t / Real.sqrt 3 + 1156 / 1000) ^ 2 := by
              rw [sy_sq t]; nlinarith only [h3, hnn]
            nlinarith only [hsq, sy_pos t, hnn]
          linarith only [this]
        have hmul := mul_le_mul hx_le hy_le (by linarith only [ylo_neg t]) (by norm_num)
        nlinarith only [hmul]
      have hD_le153 : D ≤ 153 / 100 := le_trans hD_le_cap hDcap_le
      have : 0 ≤ 2 * D ^ 3 * (22 / 3 - 3 * D) :=
        mul_nonneg (by positivity) (by linarith only [hD_le153])
      linarith only [this]
    -- Order-5 `SignMono` chain on `f(z) := step2Poly (a (z - 1/5)) z t` over `z ∈ [11/18, Dcap t]`!
    -- Substitute `t * a = (4/5) u - 1` so `f(z) = p0(z) + p1(z) u + p2(z) u^2`!
    set b0 : ℝ := -(1 / 625 : ℝ) * u ^ 2
    set b1 : ℝ := (2 / 125 : ℝ) * u + (2 / 125 : ℝ) * u ^ 2
    set b2 : ℝ := -(188 / 375 : ℝ) * u - (9 / 625 : ℝ) * u ^ 2
    set b3 : ℝ := (44 / 3 : ℝ) + (62 / 15 : ℝ) * u - (4 / 25 : ℝ) * u ^ 2
    set b4 : ℝ := -(6 : ℝ) - (176 / 15 : ℝ) * u - (11 / 25 : ℝ) * u ^ 2
    set b5 : ℝ := (8 : ℝ) * u + (18 / 5 : ℝ) * u ^ 2
    set b6 : ℝ := -(3 : ℝ) * u ^ 2
    let f : ℝ → ℝ := fun z =>
      b0 + b1 * z + b2 * z ^ 2 + b3 * z ^ 3 + b4 * z ^ 4 + b5 * z ^ 5 + b6 * z ^ 6
    let f1 : ℝ → ℝ := fun z =>
      b1 + 2 * b2 * z + 3 * b3 * z ^ 2 + 4 * b4 * z ^ 3 + 5 * b5 * z ^ 4 + 6 * b6 * z ^ 5
    let f2 : ℝ → ℝ := fun z =>
      2 * b2 + 6 * b3 * z + 12 * b4 * z ^ 2 + 20 * b5 * z ^ 3 + 30 * b6 * z ^ 4
    let f3 : ℝ → ℝ := fun z =>
      6 * b3 + 24 * b4 * z + 60 * b5 * z ^ 2 + 120 * b6 * z ^ 3
    let f4 : ℝ → ℝ := fun z => 24 * b4 + 120 * b5 * z + 360 * b6 * z ^ 2
    let f5 : ℝ → ℝ := fun z => 120 * b5 + 720 * b6 * z
    have hfeq : ∀ z, step2Poly (a * (z - 1 / 5)) z t = f z := fun z => by
      have hid : step2Poly (a * (z - 1 / 5)) z t =
          2 * z ^ 3 * (22 / 3 - 3 * z) +
          z ^ 2 * (12 * z - 22 / 3) * (z - 1 / 5) ^ 2 * u +
          2 * z * (2 * z + 1) * (z - 1 / 5) ^ 3 * (t * a) * u -
          (3 * z ^ 2 + 2 * z + 1) * (z - 1 / 5) ^ 4 * u ^ 2 := by
        unfold step2Poly; dsimp [u]; ring
      rw [hid, hta]; dsimp [f, b0, b1, b2, b3, b4, b5, b6]; ring
    have hd1 : ∀ z ∈ Set.Icc (11 / 18 : ℝ) (Dcap t), HasDerivAt f (f1 z) z := fun z _ =>
      hasDerivAt_poly6 b0 b1 b2 b3 b4 b5 b6 z
    have hd2 : ∀ z ∈ Set.Icc (11 / 18 : ℝ) (Dcap t), HasDerivAt f1 (f2 z) z := fun z _ => by
      have h := hasDerivAt_poly6 b1 (2 * b2) (3 * b3) (4 * b4) (5 * b5) (6 * b6) 0 z
      have hf : (fun w => b1 + 2 * b2 * w + 3 * b3 * w ^ 2 + 4 * b4 * w ^ 3 +
          5 * b5 * w ^ 4 + 6 * b6 * w ^ 5 + 0 * w ^ 6) = f1 := by funext w; dsimp [f1]; ring
      rw [hf] at h
      convert h using 1; dsimp [f2]; ring
    have hd3 : ∀ z ∈ Set.Icc (11 / 18 : ℝ) (Dcap t), HasDerivAt f2 (f3 z) z := fun z _ => by
      have h := hasDerivAt_poly4 (2 * b2) (6 * b3) (12 * b4) (20 * b5) (30 * b6) z
      convert h using 1; dsimp [f3]; ring
    have hd4 : ∀ z ∈ Set.Icc (11 / 18 : ℝ) (Dcap t), HasDerivAt f3 (f4 z) z := fun z _ => by
      have h := hasDerivAt_poly3 (6 * b3) (24 * b4) (60 * b5) (120 * b6) z
      convert h using 1; dsimp [f4]; ring
    have hd5 : ∀ z ∈ Set.Icc (11 / 18 : ℝ) (Dcap t), HasDerivAt f4 (f5 z) z := fun z _ => by
      have h := hasDerivAt_poly2 (24 * b4) (120 * b5) (360 * b6) z
      convert h using 1; dsimp [f5]; ring
    -- Five 1-line quadratic checks in `u = a^2` at `z = 11/18` + 2-line exact `f5(z) ≤ 0`!
    have hf_a : 0 ≤ f (11 / 18) := by
      have hid : f (11 / 18) = (14641 / 5832 : ℝ) - (557183 / 2952450 : ℝ) * u +
          (393219239 / 7085880000 : ℝ) * u ^ 2 := by
        dsimp [f, b0, b1, b2, b3, b4, b5, b6]; ring
      rw [hid]; nlinarith only [sq_nonneg (u - 17 / 10)]
    have hf1_a : 0 ≤ f1 (11 / 18) := by
      have hid : f1 (11 / 18) = (2662 / 243 : ℝ) - (900802 / 820125 : ℝ) * u +
          (25834399 / 65610000 : ℝ) * u ^ 2 := by
        dsimp [f1, b1, b2, b3, b4, b5, b6]; ring
      rw [hid]; nlinarith only [sq_nonneg (u - 14 / 10)]
    have hf2_a : 0 ≤ f2 (11 / 18) := by
      have hid : f2 (11 / 18) = (242 / 9 : ℝ) - (174418 / 91125 : ℝ) * u +
          (4711099 / 3645000 : ℝ) * u ^ 2 := by
        dsimp [f2, b2, b3, b4, b5, b6]; ring
      rw [hid]; nlinarith only [sq_nonneg (u - 3 / 4)]
    have h34 : f4 (11 / 18) ≤ 0 ∨ 0 ≤ f3 (11 / 18) := by
      rcases le_or_gt u 2 with hu2 | hu2
      · right
        have hid : f3 (11 / 18) = (4316 / 135 : ℝ) * u - (18037 / 2025 : ℝ) * u ^ 2 := by
          dsimp [f3, b3, b4, b5, b6]; ring
        rw [hid]; nlinarith only [hu_ge, hu2]
      · left
        have hid : f4 (11 / 18) = -(144 : ℝ) + (4576 / 15 : ℝ) * u -
            (11242 / 75 : ℝ) * u ^ 2 := by
          dsimp [f4, b4, b5, b6]; ring
        rw [hid]; nlinarith only [hu2]
    have hf5_le : ∀ z ∈ Set.Icc (11 / 18 : ℝ) (Dcap t), f5 z ≤ 0 := fun z hz => by
      have hid : f5 z = 120 * (8 * u + (18 / 5 - 18 * z) * u ^ 2) := by
        dsimp [f5, b5, b6]; ring
      rw [hid]
      have hz_le : (18 / 5 : ℝ) - 18 * z ≤ -(37 / 5 : ℝ) := by linarith only [hz.1]
      have h1 : 8 * u + (18 / 5 - 18 * z) * u ^ 2 ≤ 8 * u - (37 / 5 : ℝ) * u ^ 2 := by
        nlinarith only [hz_le, sq_nonneg u]
      have h2 : 8 * u - (37 / 5 : ℝ) * u ^ 2 ≤ 0 := by nlinarith only [hu_ge]
      linarith only [h1, h2]
    have hf_b : 0 ≤ f (Dcap t) := by
      rw [← hfeq (Dcap t)]
      have hU1_eq : a * (Dcap t - 1 / 5) = U2 t := by
        dsimp [a]; unfold Dcap U2
        have hx_prod := xlo_mul_xhi t
        have hx_sum : xlo t + xhi t = t := by unfold xlo xhi; ring
        linear_combination (5 / 4) * ylo t * hx_prod + hx_sum
      rw [hU1_eq]
      exact step2_corner_curve_nonneg ht0 ht2
    have hP_U1 : 0 ≤ step2Poly (a * (D - 1 / 5)) D t := by
      rw [hfeq D]
      exact nonneg_of_fifth_deriv_nonpos hd1 hd2 hd3 hd4 hd5 hf_a hf_b hf1_a hf2_a h34 hf5_le
        D ⟨hD_lo, hD_le_cap⟩
    exact le_trans (le_min hP0 hP_U1) (step2_single_peak_pos hD_lo hv_nn hv_le_U1)

/-- **Master Step-2 Kernel Bound (Pure First-Year Calculus, Zero Certificates):**
Across the entire closed ternary KS segment `t ∈ [0, √2]` and full associative support
`4/5 + t x - x^2 ≥ 0`, `1/3 + (t/√3) y - y^2 ≥ 0`:
`(22 / 9) * kernQ2 t x y - (2 / 3) * t * kernQ3 t x y + (1 / 3) * kernQ4 t x y ≤ 0`. -/
theorem u11_step2_kernel_bound_calculus {t x y : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 4 / 5 + t * x - x ^ 2) (hy : 0 ≤ 1 / 3 + t / Real.sqrt 3 * y - y ^ 2) :
    (22 / 9 : ℝ) * kernQ2 t x y - (2 / 3 : ℝ) * t * kernQ3 t x y +
      (1 / 3 : ℝ) * kernQ4 t x y ≤ 0 := by
  have hx_pre : 0 ≤ 1 + t * x - x ^ 2 := by linarith only [hx]
  have hD_ge : 2 / 5 ≤ 1 + x * y := by
    have := mergeD_mid_ge_two_fifths hx_pre hy; unfold mergeD at this; linarith only [this]
  have hD_pos : 0 < 1 + x * y := by linarith only [hD_ge]
  have hP_nn : 0 ≤ step2Poly (t - (x + y)) (1 + x * y) t := by
    rcases le_or_gt (1 + x * y) (11 / 18 : ℝ) with hD_sm | hD_lg
    · exact step2_low_D ht0 ht2 hx hy hD_ge hD_sm
    · rcases lt_or_ge (t - (x + y)) 0 with hv_neg | hv_nn
      · exact step2_high_D_vneg ht0 ht2 hx hy hD_lg.le hv_neg
      · exact step2_high_D_vpos ht0 ht2 hx hy hD_lg.le hv_nn
  have hid := step2_fourterm_identity t x y (ne_of_gt hD_pos)
  have hden_pos : 0 < 9 * (1 + x * y) ^ 3 := by positivity
  nlinarith only [hid, hP_nn, hden_pos]

/-! ### Part V: Pure First-Year Calculus Proof of Step 1 (`K₁_lo` and `K₁_hi`) -/

/-- Exact Step-1 numerator polynomial (clearing `-9 D^3` with target margin `K₁ ≤ -1/20`,
i.e., `P₁ ≥ (9/20) D^3`). Notice exact cancellation of `√3` in both `-12 D^3 t v` and
`-6 D^2 t^2 v^2`! -/
private noncomputable def step1Poly (θ v D t : ℝ) : ℝ :=
  let a2 : ℝ := (22 / 3 : ℝ) * (1 + Real.sqrt 3)
  let c4e : ℝ := 7 + 3 * Real.sqrt 3
  (6 * (a2 + θ) * D ^ 3 - 6 * c4e * D ^ 4 - (9 / 20 : ℝ) * D ^ 3) -
    12 * D ^ 3 * t * v +
    (-3 * (a2 + θ) * D ^ 2 - 6 * D ^ 2 * t ^ 2 + 12 * c4e * D ^ 3) * v ^ 2 +
    (16 + 6 * Real.sqrt 3) * D * (2 * D + 1) * t * v ^ 3 -
    c4e * (3 * D ^ 2 + 2 * D + 1) * v ^ 4

/-- **Exact Step-1 Collapse Identity (Zero `√3` in `t v` and `t^2 v^2`):**
At `(c₂, c₄) = (22/3, 3)` and Hölder-conjugate `r = 3` (`c₄,eff = 7 + 3 √3`), the Step-1
kernel margin clears to `step1Poly θ (t - x - y) (1 + x y) t`. -/
theorem step1_poly_identity (θ t x y : ℝ) (hD : 1 + x * y ≠ 0) :
    -9 * (1 + x * y) ^ 3 *
        ((((22 / 3 : ℝ) * (1 + Real.sqrt 3) + θ) / 3) * kernQ2 t x y -
          (2 / 3 : ℝ) * (2 + Real.sqrt 3) * t * kernQ3 t x y +
          ((7 + 3 * Real.sqrt 3) / 9) * kernQ4 t x y + 1 / 20) =
      step1Poly θ (t - (x + y)) (1 + x * y) t := by
  unfold kernQ2 kernQ3 kernQ4 step1Poly
  field_simp [hD]; ring

/-- Exact symmetric `q_sum^(3)` identity on the ternary post-edge support. -/
private lemma q3_sum_vD (t x y : ℝ) :
    (1 / 3 + t / Real.sqrt 3 * x - x ^ 2) + (1 / 3 + t / Real.sqrt 3 * y - y ^ 2) =
      -(t - (x + y)) ^ 2 + (2 - 1 / Real.sqrt 3) * t * (t - (x + y)) +
      (1 / Real.sqrt 3 - 1) * t ^ 2 + 2 * (1 + x * y) - 4 / 3 := by ring

/-- Exact symmetric `q_prod^(3)` identity on the ternary post-edge support. -/
private lemma q3_prod_vD (t x y : ℝ) :
    (1 / 3 + t / Real.sqrt 3 * x - x ^ 2) * (1 / 3 + t / Real.sqrt 3 * y - y ^ 2) =
      -(1 / 3 : ℝ) * (t - (x + y)) ^ 2 +
      ((1 / Real.sqrt 3) * (1 + x * y) + (2 / 3 - 4 / (3 * Real.sqrt 3))) * t * (t - (x + y)) +
      ((1 + x * y - 2 / 3) ^ 2 +
        t ^ 2 * ((1 / 3 - 1 / Real.sqrt 3) * (1 + x * y) + (4 / (3 * Real.sqrt 3) - 2 / 3))) := by
  have h3 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, sq_sqrt3]
  have hid : (1 / 3 + t / Real.sqrt 3 * x - x ^ 2) * (1 / 3 + t / Real.sqrt 3 * y - y ^ 2) -
      (-(1 / 3 : ℝ) * (t - (x + y)) ^ 2 +
      ((1 / Real.sqrt 3) * (1 + x * y) + (2 / 3 - 4 / (3 * Real.sqrt 3))) * t * (t - (x + y)) +
      ((1 + x * y - 2 / 3) ^ 2 +
        t ^ 2 * ((1 / 3 - 1 / Real.sqrt 3) * (1 + x * y) + (4 / (3 * Real.sqrt 3) - 2 / 3)))) =
      t ^ 2 * x * y * ((1 / Real.sqrt 3) ^ 2 - 1 / 3) := by ring
  rw [h3] at hid; linarith only [hid]

/-- Domain bounds on `q_3 × q_3`: `2/3 ≤ D ≤ 9/4`, and when `v ≥ 0`, `D ≤ 3/2`. -/
private lemma step1_D_bounds {t x y : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 1 / 3 + t / Real.sqrt 3 * x - x ^ 2)
    (hy : 0 ≤ 1 / 3 + t / Real.sqrt 3 * y - y ^ 2) :
    (2 / 3 : ℝ) ≤ 1 + x * y ∧ 1 + x * y ≤ 9 / 4 ∧
      (0 ≤ t - (x + y) → 1 + x * y ≤ 3 / 2) := by
  have hD_lo : 2 / 3 ≤ 1 + x * y := by
    have := mergeD_ge_two_thirds_of_q3 hx hy; unfold mergeD at this; linarith only [this]
  have ⟨hx_lo, hx_hi⟩ := y_bounds_of_q3 hx
  have ⟨hy_lo, hy_hi⟩ := y_bounds_of_q3 hy
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr3_hi : 1 / Real.sqrt 3 ≤ (5774 / 10000 : ℝ) := by
    rw [div_le_iff₀ h3_pos]; linarith only [sqrt3_lo]
  have ht_hi : t ≤ 14143 / 10000 := le_trans (t_le_sqrt2 ht2) sqrt2_hi
  have hsy_hi : sy t ≤ 1415 / 1000 := by
    have : sy t ^ 2 ≤ (1415 / 1000 : ℝ) ^ 2 := by rw [sy_sq t]; linarith only [ht2]
    nlinarith only [this, sy_pos t]
  have htr3 : t / Real.sqrt 3 ≤ (14143 / 10000 : ℝ) * (5774 / 10000) := by
    have h1 : t / Real.sqrt 3 = t * (1 / Real.sqrt 3) := by ring
    rw [h1]
    exact mul_le_mul ht_hi hr3_hi (div_nonneg zero_le_one h3_pos.le) (by norm_num)
  have htr3_nn : 0 ≤ t / Real.sqrt 3 := div_nonneg ht0 h3_pos.le
  have habs : ∀ z, ylo t ≤ z → z ≤ yhi t → |z| ≤ 1117 / 1000 := fun z hlo hhi => by
    rw [abs_le]; unfold ylo at hlo; unfold yhi at hhi
    constructor <;> linarith only [hlo, hhi, hsy_hi, htr3, htr3_nn]
  have hD_hi : 1 + x * y ≤ 9 / 4 := by
    have hx_a := habs x hx_lo hx_hi
    have hy_a := habs y hy_lo hy_hi
    have hprod : x * y ≤ |x| * |y| := by
      calc x * y ≤ |x * y| := le_abs_self _
        _ = |x| * |y| := abs_mul x y
    have hmul := mul_le_mul hx_a hy_a (abs_nonneg y) (by norm_num)
    linarith only [hprod, hmul]
  refine ⟨hD_lo, hD_hi, fun hv_nn => ?_⟩
  rcases le_or_gt 0 (x + y) with hsum | hsum
  · have h1 : 4 * (x * y) ≤ (x + y) ^ 2 := by nlinarith only [sq_nonneg (x - y)]
    have h2 : x + y ≤ t := by linarith only [hv_nn]
    have h3 : (x + y) ^ 2 ≤ t ^ 2 := by nlinarith only [hsum, h2]
    linarith only [h1, h3, ht2]
  · -- `x + y < 0`: if `x ≥ 0` or `y ≥ 0` then `x y ≤ 0`; if both `< 0` then `x^2, y^2 ≤ 1/3`!
    rcases le_or_gt 0 x with hx0 | hx0
    · have hy0 : y < 0 := by linarith only [hsum, hx0]
      nlinarith only [hx0, hy0]
    · rcases le_or_gt 0 y with hy0 | hy0
      · nlinarith only [hx0, hy0]
      · have hx2 : x ^ 2 ≤ 1 / 3 := by
          have : t / Real.sqrt 3 * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htr3_nn hx0.le
          linarith only [hx, this]
        have hy2 : y ^ 2 ≤ 1 / 3 := by
          have : t / Real.sqrt 3 * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htr3_nn hy0.le
          linarith only [hy, this]
        have : 2 * (x * y) ≤ x ^ 2 + y ^ 2 := by nlinarith only [sq_nonneg (x - y)]
        linarith only [hx2, hy2, this]

/-- Helper for 1-line Taylor cubic positivity: on `[a, b]` with `c ∈ [a, b]`, if `c3 ≥ 0`,
then `c0 + c1 u + c2 u^2 + c3 u^3 ≥ c0 + c1 u + (c2 + c3 (a - c)) u^2` where `u = D - c`. -/
private lemma cubic_taylor_lower {c0 c1 c2 c3 a c D : ℝ} (hDa : a ≤ D) (hc3 : 0 ≤ c3) :
    c0 + c1 * (D - c) + (c2 + c3 * (a - c)) * (D - c) ^ 2 ≤
      c0 + c1 * (D - c) + c2 * (D - c) ^ 2 + c3 * (D - c) ^ 3 := by
  have h1 : a - c ≤ D - c := by linarith only [hDa]
  have h2 : 0 ≤ c3 * (D - c) ^ 2 := mul_nonneg hc3 (sq_nonneg _)
  have h3 : c3 * (D - c) ^ 2 * (a - c) ≤ c3 * (D - c) ^ 2 * (D - c) :=
    mul_le_mul_of_nonneg_left h1 h2
  linarith only [h3]

/-- Completing-the-square positivity for `c0 + c1 u + c2 u^2` from coefficient bounds. -/
private lemma quad_nonneg_of_bounds {c0 c1 c2 a0 b_lo b_hi a2 u : ℝ}
    (h0 : a0 ≤ c0) (h1l : b_lo ≤ c1) (h1h : c1 ≤ b_hi) (h2 : a2 ≤ c2)
    (ha2 : 0 < a2) (hdl : b_lo ^ 2 ≤ 4 * a0 * a2) (hdh : b_hi ^ 2 ≤ 4 * a0 * a2) :
    0 ≤ c0 + c1 * u + c2 * u ^ 2 := by
  have hc1_sq : c1 ^ 2 ≤ 4 * a0 * a2 := by
    rcases le_or_gt 0 c1 with hc | hc
    · have : c1 ^ 2 ≤ b_hi ^ 2 := by nlinarith only [hc, h1h]
      linarith only [this, hdh]
    · have : c1 ^ 2 ≤ b_lo ^ 2 := by nlinarith only [hc, h1l]
      linarith only [this, hdl]
  have hbase : a0 + c1 * u + a2 * u ^ 2 ≤ c0 + c1 * u + c2 * u ^ 2 := by
    nlinarith only [h0, h2, sq_nonneg u]
  have hsq : 4 * a2 * (a0 + c1 * u + a2 * u ^ 2) =
      (2 * a2 * u + c1) ^ 2 + (4 * a0 * a2 - c1 ^ 2) := by ring
  nlinarith only [hbase, hsq, sq_nonneg (2 * a2 * u + c1), hc1_sq, ha2]

/-- Common Step-1 degree-drop coefficients after subtracting `c4e (3 D^2 + 2 D + 1) q_sum v^2`. -/
private noncomputable def step1A1 (θ D s : ℝ) : ℝ :=
  -(3 * ((22 / 3 : ℝ) * (1 + Real.sqrt 3) + θ) * D ^ 2) - 6 * D ^ 2 * s +
    12 * (7 + 3 * Real.sqrt 3) * D ^ 3 -
    (7 + 3 * Real.sqrt 3) * (3 * D ^ 2 + 2 * D + 1) *
      ((Real.sqrt 3 / 3 - 1) * s + 2 * D - 4 / 3)

private noncomputable def step1C1 (θ D : ℝ) : ℝ :=
  6 * ((22 / 3 : ℝ) * (1 + Real.sqrt 3) + θ) * D ^ 3 -
    6 * (7 + 3 * Real.sqrt 3) * D ^ 4 - (9 / 20 : ℝ) * D ^ 3

private noncomputable def step1C3 (D : ℝ) : ℝ :=
  -(((3 - 3 * Real.sqrt 3) * D ^ 2 + (18 + 4 * Real.sqrt 3) * D +
    (33 + 11 * Real.sqrt 3)) / 3)

private lemma step1_deg_drop_le {θ t x y : ℝ}
    (hx : 0 ≤ 1 / 3 + t / Real.sqrt 3 * x - x ^ 2)
    (hy : 0 ≤ 1 / 3 + t / Real.sqrt 3 * y - y ^ 2) :
    step1C1 θ (1 + x * y) - 12 * (1 + x * y) ^ 3 * t * (t - (x + y)) +
      step1A1 θ (1 + x * y) (t ^ 2) * (t - (x + y)) ^ 2 +
      step1C3 (1 + x * y) * t * (t - (x + y)) ^ 3 ≤
      step1Poly θ (t - (x + y)) (1 + x * y) t := by
  set D := 1 + x * y
  set v := t - (x + y)
  set s3 := Real.sqrt 3
  have hs3_sq : s3 ^ 2 = 3 := sq_sqrt3
  have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  have hinv3 : 1 / s3 = s3 / 3 := by field_simp [ne_of_gt hs3_pos]; linarith only [hs3_sq]
  set qsum := (1 / 3 + t / s3 * x - x ^ 2) + (1 / 3 + t / s3 * y - y ^ 2)
  have hqsum_nn : 0 ≤ qsum := add_nonneg hx hy
  have hqsum_eq : qsum = -v ^ 2 + (2 - s3 / 3) * t * v + (s3 / 3 - 1) * t ^ 2 + 2 * D - 4 / 3 := by
    have h := q3_sum_vD t x y; dsimp [qsum, v, D, s3] at *; rw [hinv3] at h; exact h
  have hsub_nn : 0 ≤ (7 + 3 * s3) * (3 * D ^ 2 + 2 * D + 1) * qsum * v ^ 2 := by
    have h1 : 0 < 7 + 3 * s3 := by linarith only [sqrt3_lo]
    have h2 : 0 < 3 * D ^ 2 + 2 * D + 1 := by nlinarith only [sq_nonneg (D + 1 / 3)]
    positivity
  have hdrop : step1Poly θ v D t - (7 + 3 * s3) * (3 * D ^ 2 + 2 * D + 1) * qsum * v ^ 2 =
      step1C1 θ D - 12 * D ^ 3 * t * v + step1A1 θ D (t ^ 2) * v ^ 2 +
      step1C3 D * t * v ^ 3 := by
    rw [hqsum_eq]; unfold step1Poly step1A1 step1C1 step1C3; dsimp [s3]
    have h_c3 : (16 + 6 * s3) * D * (2 * D + 1) -
        (7 + 3 * s3) * (3 * D ^ 2 + 2 * D + 1) * (2 - s3 / 3) =
        -(((3 - 3 * s3) * D ^ 2 + (18 + 4 * s3) * D + (33 + 11 * s3)) / 3) := by
      linear_combination (3 * D ^ 2 + 2 * D + 1) * hs3_sq
    linear_combination (t * v ^ 3) * h_c3
  linarith only [hdrop, hsub_nn]

private lemma step1C3_nonpos {D : ℝ} (hD_lo : 2 / 3 ≤ D) (hD_hi : D ≤ 9 / 4) :
    step1C3 D ≤ 0 := by
  unfold step1C3; set s3 := Real.sqrt 3
  have hs3_lo : (1732 / 1000 : ℝ) ≤ s3 := sqrt3_lo
  have hs3_hi : s3 ≤ (17321 / 10000 : ℝ) := sqrt3_hi
  have hD2 : D ^ 2 ≤ (9 / 4 : ℝ) ^ 2 := by nlinarith only [hD_lo, hD_hi]
  have hpos : 0 ≤ (3 - 3 * s3) * D ^ 2 + (18 + 4 * s3) * D + (33 + 11 * s3) := by
    nlinarith only [hD_lo, hD_hi, hD2, hs3_lo, hs3_hi]
  linarith only [hpos]

private lemma step1C3_tangent (D : ℝ) : 0 ≤ 21 * D + 54 + 3 * step1C3 D := by
  unfold step1C3; set s3 := Real.sqrt 3
  have hs3_lo : (1732 / 1000 : ℝ) ≤ s3 := sqrt3_lo
  have hs3_hi : s3 ≤ (17321 / 10000 : ℝ) := sqrt3_hi
  have hid : 21 * D + 54 + 3 * (-(((3 - 3 * s3) * D ^ 2 + (18 + 4 * s3) * D +
      (33 + 11 * s3)) / 3)) =
      (3 * s3 - 3) * (D - 1) ^ 2 + (2 * s3 - 3) * (D - 1) + (21 - 12 * s3) := by ring
  rw [hid]
  have ha : (219 / 100 : ℝ) ≤ 3 * s3 - 3 := by linarith only [hs3_lo]
  have hb_lo : (46 / 100 : ℝ) ≤ 2 * s3 - 3 := by linarith only [hs3_lo]
  have hb_hi : 2 * s3 - 3 ≤ (47 / 100 : ℝ) := by linarith only [hs3_hi]
  have hc : (21 / 100 : ℝ) ≤ 21 - 12 * s3 := by linarith only [hs3_hi]
  have hq := quad_nonneg_of_bounds (u := D - 1) hc hb_lo hb_hi ha
    (by norm_num) (by norm_num) (by norm_num)
  linarith only [hq]

/-- Step 1 `K1_lo`, Case 2 (`v < 0`, split into Case 2a `[2/3, 3/2]` and Case 2b `[3/2, 9/4]`). -/
private lemma step1_lo_vneg {t x y : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 1 / 3 + t / Real.sqrt 3 * x - x ^ 2)
    (hy : 0 ≤ 1 / 3 + t / Real.sqrt 3 * y - y ^ 2)
    (hv_neg : t - (x + y) < 0) :
    0 ≤ step1Poly (-(t ^ 2 / 4)) (t - (x + y)) (1 + x * y) t := by
  set D := 1 + x * y; set v := t - (x + y); set s := t ^ 2; set s3 := Real.sqrt 3
  have hs0 : 0 ≤ s := sq_nonneg t; have hs2 : s ≤ 2 := ht2
  have hs3_sq : s3 ^ 2 = 3 := sq_sqrt3
  have hs3_lo : (1732 / 1000 : ℝ) ≤ s3 := sqrt3_lo
  have hs3_hi : s3 ≤ (17321 / 10000 : ℝ) := sqrt3_hi
  have ⟨hD_lo, hD_hi, _⟩ := step1_D_bounds ht0 ht2 hx hy
  have hred : step1C1 (-(s / 4)) D - 12 * D ^ 3 * t * v + step1A1 (-(s / 4)) D s * v ^ 2 +
      step1C3 D * t * v ^ 3 ≤ step1Poly (-(s / 4)) v D t :=
    step1_deg_drop_le (θ := -(s / 4)) hx hy
  have hc3_nn : 0 ≤ step1C3 D * t * v ^ 3 := by
    have hv3 : v ^ 3 ≤ 0 := by have : 0 ≤ v ^ 2 := sq_nonneg v; nlinarith only [hv_neg, this]
    exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (step1C3_nonpos hD_lo hD_hi) ht0) hv3
  have hAsl_eq : (step1A1 (-(2 / 4)) D 2 - step1A1 0 D 0) / 2 =
      (4 + (2 / 3 : ℝ) * s3) + (8 + (4 / 3 : ℝ) * s3) * D + ((27 / 4 : ℝ) + 2 * s3) * D ^ 2 := by
    unfold step1A1; dsimp [s3]; linear_combination -(3 * D ^ 2 + 2 * D + 1) * hs3_sq
  have hAsl_nn : 0 ≤ (step1A1 (-(2 / 4)) D 2 - step1A1 0 D 0) / 2 := by
    rw [hAsl_eq]; have hD0 : 0 ≤ D := by linarith only [hD_lo]
    have h1 : 0 ≤ 4 + (2 / 3 : ℝ) * s3 := by linarith only [hs3_lo]
    have h2 : 0 ≤ (8 + (4 / 3 : ℝ) * s3) * D := mul_nonneg (by linarith only [hs3_lo]) hD0
    have h3 : 0 ≤ ((27 / 4 : ℝ) + 2 * s3) * D ^ 2 :=
      mul_nonneg (by linarith only [hs3_lo]) (sq_nonneg D)
    linarith only [h1, h2, h3]
  rcases le_or_gt D (3 / 2 : ℝ) with hD32 | hD32
  · -- Case 2a (`D ∈ [2/3, 3/2]`)
    have hD0 : 0 ≤ D := by linarith only [hD_lo]
    have htv_nn : 0 ≤ -(12 * D ^ 3 * t * v) := by
      have : 0 ≤ 12 * D ^ 3 * t := by positivity
      nlinarith only [this, hv_neg]
    have hC_nn : 0 ≤ step1C1 (-(s / 4)) D := by
      have hid : step1C1 (-(s / 4)) D =
          D ^ 3 * (6 * ((22 / 3 : ℝ) * (1 + s3)) - 3 / 2 * s - 9 / 20 - 6 * (7 + 3 * s3) * D) := by
        unfold step1C1; dsimp [s3]; ring
      rw [hid]; refine mul_nonneg (by positivity) ?_
      nlinarith only [hs2, hD32, hs3_lo, hs3_hi]
    have hA0 : 0 ≤ step1A1 0 D 0 := by
      have hid : step1A1 0 D 0 =
          ((136 / 9 : ℝ) + (8 / 9 : ℝ) * s3) +
          ((94 / 3 : ℝ) - (10 / 3 : ℝ) * s3) * (D - 2 / 3) +
          ((62 : ℝ) + 14 * s3) * (D - 2 / 3) ^ 2 +
          ((42 : ℝ) + 18 * s3) * (D - 2 / 3) ^ 3 := by unfold step1A1; dsimp [s3]; ring
      rw [hid]; have hu : 0 ≤ D - 2 / 3 := by linarith only [hD_lo]
      have h0 : 0 ≤ (136 / 9 : ℝ) + (8 / 9 : ℝ) * s3 := by linarith only [hs3_lo]
      have h1 : 0 ≤ ((94 / 3 : ℝ) - (10 / 3 : ℝ) * s3) * (D - 2 / 3) :=
        mul_nonneg (by linarith only [hs3_hi]) hu
      have h2 : 0 ≤ ((62 : ℝ) + 14 * s3) * (D - 2 / 3) ^ 2 :=
        mul_nonneg (by linarith only [hs3_lo]) (sq_nonneg _)
      have h3 : 0 ≤ ((42 : ℝ) + 18 * s3) * (D - 2 / 3) ^ 3 :=
        mul_nonneg (by linarith only [hs3_lo]) (by positivity)
      linarith only [h0, h1, h2, h3]
    have hA_nn : 0 ≤ step1A1 (-(s / 4)) D s := by
      have haff : step1A1 (-(s / 4)) D s =
          step1A1 0 D 0 + s * ((step1A1 (-(2 / 4)) D 2 - step1A1 0 D 0) / 2) := by
        unfold step1A1; ring
      rw [haff]; exact add_nonneg hA0 (mul_nonneg hs0 hAsl_nn)
    linarith only [hred, hc3_nn, htv_nn, hC_nn, mul_nonneg hA_nn (sq_nonneg v)]
  · -- Case 2b (`D ∈ (3/2, 9/4]`): exact `s`-concavity + constant `β = 7/25`!
    set c4e : ℝ := 7 + 3 * s3; set a2 : ℝ := (22 / 3 : ℝ) * (1 + s3); set μ : ℝ := (3 / 2 : ℝ) * c4e
    set Δ : ℝ := (x - y) ^ 2
    have hΔ_eq : Δ = v ^ 2 - 2 * t * v + s - 4 * D + 4 := by dsimp [Δ, v, s, D]; ring
    have hΔ_sub : 0 ≤ μ * D ^ 3 * Δ := by
      have : 0 ≤ μ := by dsimp [μ, c4e]; linarith only [hs3_lo]
      have : 0 ≤ D := by linarith only [hD32]
      have : 0 ≤ Δ := sq_nonneg _
      positivity
    set A0 := step1A1 0 D 0 - μ * D ^ 3
    set Asl := (step1A1 (-(2 / 4)) D 2 - step1A1 0 D 0) / 2
    set Am := A0 + Asl * s; set Bm := (2 * μ - 12) * D ^ 3
    set C0 := (6 * a2 - 9 / 20 - 4 * μ) * D ^ 3; set Csl := (3 / 2 + μ) * D ^ 3
    set Cm := C0 - Csl * s
    have hdecomp : step1C1 (-(s / 4)) D - 12 * D ^ 3 * t * v +
        step1A1 (-(s / 4)) D s * v ^ 2 - μ * D ^ 3 * Δ = Am * v ^ 2 + Bm * t * v + Cm := by
      rw [hΔ_eq]; dsimp [Am, A0, Asl, Bm, Cm, C0, Csl, a2, μ, c4e, s3]
      unfold step1A1 step1C1; ring
    have hA0_pos : 0 < A0 := by
      have hsh : A0 = ((3511 / 48 : ℝ) + (49 / 16 : ℝ) * s3) +
          ((3631 / 24 : ℝ) + (217 / 8 : ℝ) * s3) * (D - 3 / 2) +
          ((479 / 4 : ℝ) + (155 / 4 : ℝ) * s3) * (D - 3 / 2) ^ 2 +
          ((63 / 2 : ℝ) + (27 / 2 : ℝ) * s3) * (D - 3 / 2) ^ 3 := by
        dsimp [A0, μ, c4e]; unfold step1A1; dsimp [s3]; ring
      rw [hsh]; have hu : 0 ≤ D - 3 / 2 := by linarith only [hD32]
      have h1 : 0 < (3511 / 48 : ℝ) + (49 / 16 : ℝ) * s3 := by linarith only [hs3_lo]
      have h2 : 0 ≤ ((3631 / 24 : ℝ) + (217 / 8 : ℝ) * s3) * (D - 3 / 2) :=
        mul_nonneg (by linarith only [hs3_lo]) hu
      have h3 : 0 ≤ ((479 / 4 : ℝ) + (155 / 4 : ℝ) * s3) * (D - 3 / 2) ^ 2 :=
        mul_nonneg (by linarith only [hs3_lo]) (sq_nonneg _)
      have h4 : 0 ≤ ((63 / 2 : ℝ) + (27 / 2 : ℝ) * s3) * (D - 3 / 2) ^ 3 :=
        mul_nonneg (by linarith only [hs3_lo]) (by positivity)
      linarith only [h1, h2, h3, h4]
    have hD_pos : 0 ≤ D := by linarith only [hD32]
    have hC0_nn : 0 ≤ C0 := by
      dsimp [C0, a2, μ, c4e]; exact mul_nonneg (by linarith only [hs3_lo]) (by positivity)
    have hCsl_nn : 0 ≤ Csl := by
      dsimp [Csl, μ, c4e]; exact mul_nonneg (by linarith only [hs3_lo]) (by positivity)
    have hBm_nn : 0 ≤ Bm := by
      dsimp [Bm, μ, c4e]; exact mul_nonneg (by linarith only [hs3_lo]) (by positivity)
    have hAm_pos : 0 < Am := by dsimp [Am]; nlinarith only [hA0_pos, hAsl_nn, hs0]
    have h2bA2 : Bm ≤ 2 * (7 / 25 : ℝ) * (A0 + 2 * Asl) := by
      have hid : 2 * (7 / 25 : ℝ) * (A0 + 2 * Asl) - Bm =
          (1244 / 15 - (3272 / 75 : ℝ) * s3) + (7216 / 75 - (4124 / 75 : ℝ) * s3) * (D - 2) +
          (1177 / 25 - (468 / 25 : ℝ) * s3) * (D - 2) ^ 2 +
          (216 / 25 - (36 / 25 : ℝ) * s3) * (D - 2) ^ 3 := by
        dsimp [A0, Asl, Bm, μ, c4e]; unfold step1A1; dsimp [s3]
        linear_combination -((28 / 25 : ℝ) * (3 * D ^ 2 + 2 * D + 1)) * hs3_sq
      have hlow := cubic_taylor_lower (c0 := 1244 / 15 - (3272 / 75 : ℝ) * s3)
        (c1 := 7216 / 75 - (4124 / 75 : ℝ) * s3) (c2 := 1177 / 25 - (468 / 25 : ℝ) * s3)
        (c3 := 216 / 25 - (36 / 25 : ℝ) * s3) (a := 3 / 2) (c := 2) (D := D)
        hD32.le (by linarith only [hs3_hi])
      have hq_nn : 0 ≤ (1244 / 15 - (3272 / 75 : ℝ) * s3) +
          (7216 / 75 - (4124 / 75 : ℝ) * s3) * (D - 2) +
          ((1177 / 25 - (468 / 25 : ℝ) * s3) +
            (216 / 25 - (36 / 25 : ℝ) * s3) * (3 / 2 - 2)) * (D - 2) ^ 2 := by
        have h0 : (735 / 100 : ℝ) ≤ 1244 / 15 - (3272 / 75 : ℝ) * s3 := by linarith only [hs3_hi]
        have h1_lo : (96 / 100 : ℝ) ≤ 7216 / 75 - (4124 / 75 : ℝ) * s3 := by linarith only [hs3_hi]
        have h1_hi : 7216 / 75 - (4124 / 75 : ℝ) * s3 ≤ (98 / 100 : ℝ) := by linarith only [hs3_lo]
        have h2 : (115 / 10 : ℝ) ≤ (1177 / 25 - (468 / 25 : ℝ) * s3) +
            (216 / 25 - (36 / 25 : ℝ) * s3) * (3 / 2 - 2) := by linarith only [hs3_hi]
        exact quad_nonneg_of_bounds (u := D - 2) h0 h1_lo h1_hi h2
          (by norm_num) (by norm_num) (by norm_num)
      linarith only [hid, hlow, hq_nn]
    have hCbB : (7 / 25 : ℝ) * Bm ≤ C0 - 2 * Csl := by
      have hid : (C0 - 2 * Csl) - (7 / 25 : ℝ) * Bm =
          D ^ 3 * (-(2497 / 100 : ℝ) + (362 / 25 : ℝ) * s3) := by
        dsimp [C0, Csl, Bm, a2, μ, c4e]; ring
      have hnn : 0 ≤ (C0 - 2 * Csl) - (7 / 25 : ℝ) * Bm := by
        rw [hid]; exact mul_nonneg (by positivity) (by linarith only [hs3_lo])
      linarith only [hnn]
    have hdisc2 : 0 ≤ 4 * (A0 + 2 * Asl) * (C0 - 2 * Csl) - 2 * Bm ^ 2 := by
      have h1 : (25 / 14 : ℝ) * Bm ≤ A0 + 2 * Asl := by linarith only [h2bA2]
      have hmul := mul_le_mul h1 hCbB (by positivity) (by positivity)
      nlinarith only [hmul]
    have hdisc_s : 0 ≤ 4 * Am * Cm - s * Bm ^ 2 := by
      have hconc : 4 * Am * Cm - s * Bm ^ 2 = (1 - s / 2) * (4 * A0 * C0) +
          (s / 2) * (4 * (A0 + 2 * Asl) * (C0 - 2 * Csl) - 2 * Bm ^ 2) +
          4 * Asl * Csl * s * (2 - s) := by dsimp [Am, Cm]; ring
      rw [hconc]
      have h1 : 0 ≤ (1 - s / 2) * (4 * A0 * C0) :=
        mul_nonneg (by linarith only [hs2]) (by nlinarith only [hA0_pos, hC0_nn])
      have h2 : 0 ≤ (s / 2) * (4 * (A0 + 2 * Asl) * (C0 - 2 * Csl) - 2 * Bm ^ 2) :=
        mul_nonneg (by linarith only [hs0]) hdisc2
      have h3 : 0 ≤ 4 * Asl * Csl * s * (2 - s) := by
        have : 0 ≤ 2 - s := by linarith only [hs2]
        have : 0 ≤ Asl := hAsl_nn
        positivity
      linarith only [h1, h2, h3]
    have hquad_nn : 0 ≤ Am * v ^ 2 + Bm * t * v + Cm := by
      have hsq : 4 * Am * (Am * v ^ 2 + Bm * t * v + Cm) =
          (2 * Am * v + Bm * t) ^ 2 + (4 * Am * Cm - s * Bm ^ 2) := by dsimp [s]; ring
      have hprod : 0 ≤ 4 * Am * (Am * v ^ 2 + Bm * t * v + Cm) := by
        rw [hsq]; exact add_nonneg (sq_nonneg _) hdisc_s
      exact nonneg_of_mul_nonneg_right hprod (by linarith only [hAm_pos])
    have hmid : 0 ≤ step1C1 (-(s / 4)) D - 12 * D ^ 3 * t * v +
        step1A1 (-(s / 4)) D s * v ^ 2 := by
      linarith only [hdecomp, hΔ_sub, hquad_nn]
    linarith only [hred, hc3_nn, hmid]

/-- Helper for `step1_lo_vpos` on `D ∈ (5/4, 3/2]`: `Q(s) = C1 - (1/5) s Bp ≥ 0`. -/
private lemma step1_lo_vpos_Q_hi {D s : ℝ} (hs2 : s ≤ 2) (hD54 : 5 / 4 < D) (hD32 : D ≤ 3 / 2) :
    0 ≤ step1C1 (-(s / 4)) D - (1 / 5 : ℝ) * s * (12 * D ^ 3 + (21 * D + 54) * ((D - 2 / 3) ^ 2 +
      s * ((1 / 3 - Real.sqrt 3 / 3) * D + (4 / 9 * Real.sqrt 3 - 2 / 3)))) := by
  set s3 := Real.sqrt 3
  set bD : ℝ := 21 * D + 54
  have hs3_lo : (1732 / 1000 : ℝ) ≤ s3 := sqrt3_lo
  have hs3_hi : s3 ≤ (17321 / 10000 : ℝ) := sqrt3_hi
  have hb_pos : 0 ≤ bD := by dsimp [bD]; linarith only [hD54]
  have hBps_neg : bD * ((1 / 3 - s3 / 3) * D + (4 / 9 * s3 - 2 / 3)) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos hb_pos ?_
    have : (1 / 3 - s3 / 3) * D ≤ (1 / 3 - s3 / 3) * (5 / 4) :=
      mul_le_mul_of_nonpos_left hD54.le (by linarith only [hs3_lo])
    linarith only [this, hs3_hi]
  have hQp2 : 0 ≤ (1 / 5 : ℝ) * (12 * D ^ 3 + bD * (D - 2 / 3) ^ 2) +
      (4 / 5 : ℝ) * (bD * ((1 / 3 - s3 / 3) * D + (4 / 9 * s3 - 2 / 3))) +
      (3 / 2 : ℝ) * D ^ 3 := by
    have hid : (1 / 5 : ℝ) * (12 * D ^ 3 + bD * (D - 2 / 3) ^ 2) +
        (4 / 5 : ℝ) * (bD * ((1 / 3 - s3 / 3) * D + (4 / 9 * s3 - 2 / 3))) +
        (3 / 2 : ℝ) * D ^ 3 =
        (-(1141 / 384 : ℝ) + (107 / 60 : ℝ) * s3) +
        ((5341 / 96 : ℝ) - (314 / 15 : ℝ) * s3) * (D - 5 / 4) +
        ((1647 / 40 : ℝ) - (28 / 5 : ℝ) * s3) * (D - 5 / 4) ^ 2 +
        (81 / 10 : ℝ) * (D - 5 / 4) ^ 3 := by dsimp [bD]; ring
    rw [hid]; have hu : 0 ≤ D - 5 / 4 := by linarith only [hD54]
    have h0 : 0 ≤ -(1141 / 384 : ℝ) + (107 / 60 : ℝ) * s3 := by linarith only [hs3_lo]
    have h1 : 0 ≤ ((5341 / 96 : ℝ) - (314 / 15 : ℝ) * s3) * (D - 5 / 4) :=
      mul_nonneg (by linarith only [hs3_hi]) hu
    have h2 : 0 ≤ ((1647 / 40 : ℝ) - (28 / 5 : ℝ) * s3) * (D - 5 / 4) ^ 2 :=
      mul_nonneg (by linarith only [hs3_hi]) (sq_nonneg _)
    have h3 : 0 ≤ (81 / 10 : ℝ) * (D - 5 / 4) ^ 3 := by positivity
    linarith only [h0, h1, h2, h3]
  have hQ2_ge : 0 ≤ step1C1 (-(2 / 4)) D - (2 / 5 : ℝ) * (12 * D ^ 3 + bD * ((D - 2 / 3) ^ 2 +
      2 * ((1 / 3 - s3 / 3) * D + (4 / 9 * s3 - 2 / 3)))) := by
    set z := 3 / 2 - D
    have hz0 : 0 ≤ z := by dsimp [z]; linarith only [hD32]
    have hz1 : z ≤ 1 / 4 := by dsimp [z]; linarith only [hD54]
    have hz2 : z ^ 2 ≤ (1 / 4 : ℝ) * z := by nlinarith only [hz0, hz1]
    have hz3 : 0 ≤ z ^ 3 := by positivity
    have hz4 : z ^ 4 ≤ (1 / 64 : ℝ) * z := by
      have hsq : z ^ 2 ≤ 1 / 16 := by nlinarith only [hz0, hz1]
      nlinarith only [hz0, hz2, hsq]
    have hid : step1C1 (-(2 / 4)) D - (2 / 5 : ℝ) * (12 * D ^ 3 + bD * ((D - 2 / 3) ^ 2 +
        2 * ((1 / 3 - s3 / 3) * D + (4 / 9 * s3 - 2 / 3)))) =
        (-(16691 / 160 : ℝ) + (2447 / 40 : ℝ) * s3) +
        ((19609 / 48 : ℝ) - (1166 / 15 : ℝ) * s3) * z +
        (-(18397 / 40 : ℝ) - (197 / 5 : ℝ) * s3) * z ^ 2 +
        ((4493 / 20 : ℝ) + 64 * s3) * z ^ 3 +
        (-(42 : ℝ) - 18 * s3) * z ^ 4 := by unfold step1C1; dsimp [z, bD, s3]; ring
    rw [hid]
    have h0 : 0 ≤ -(16691 / 160 : ℝ) + (2447 / 40 : ℝ) * s3 := by linarith only [hs3_lo]
    have h1 : (273 : ℝ) * z ≤ ((19609 / 48 : ℝ) - (1166 / 15 : ℝ) * s3) * z :=
      mul_le_mul_of_nonneg_right (by linarith only [hs3_hi]) hz0
    have h2 : (-(530 : ℝ)) * ((1 / 4 : ℝ) * z) ≤
        (-(18397 / 40 : ℝ) - (197 / 5 : ℝ) * s3) * z ^ 2 := by
      have hc : -(530 : ℝ) ≤ -(18397 / 40 : ℝ) - (197 / 5 : ℝ) * s3 := by linarith only [hs3_hi]
      nlinarith only [hc, hz2, hz0, sq_nonneg z]
    have h3 : 0 ≤ ((4493 / 20 : ℝ) + 64 * s3) * z ^ 3 :=
      mul_nonneg (by linarith only [hs3_lo]) hz3
    have h4 : (-(75 : ℝ)) * ((1 / 64 : ℝ) * z) ≤ (-(42 : ℝ) - 18 * s3) * z ^ 4 := by
      have hc : -(75 : ℝ) ≤ -(42 : ℝ) - 18 * s3 := by linarith only [hs3_hi]
      have hz4_nn : 0 ≤ z ^ 4 := by positivity
      nlinarith only [hc, hz4, hz0, hz4_nn]
    linarith only [h0, h1, h2, h3, h4, hz0]
  have hdiff : (step1C1 (-(s / 4)) D - (1 / 5 : ℝ) * s * (12 * D ^ 3 + bD * ((D - 2 / 3) ^ 2 +
      s * ((1 / 3 - s3 / 3) * D + (4 / 9 * s3 - 2 / 3))))) -
      (step1C1 (-(2 / 4)) D - (2 / 5 : ℝ) * (12 * D ^ 3 + bD * ((D - 2 / 3) ^ 2 +
        2 * ((1 / 3 - s3 / 3) * D + (4 / 9 * s3 - 2 / 3))))) =
      (2 - s) * ((1 / 5 : ℝ) * (12 * D ^ 3 + bD * (D - 2 / 3) ^ 2) +
        (4 / 5 : ℝ) * (bD * ((1 / 3 - s3 / 3) * D + (4 / 9 * s3 - 2 / 3))) +
        (3 / 2 : ℝ) * D ^ 3) +
      (2 - s) ^ 2 * (-(1 / 5 : ℝ) * (bD * ((1 / 3 - s3 / 3) * D + (4 / 9 * s3 - 2 / 3)))) := by
    unfold step1C1; dsimp [s3]; ring
  have ht1 : 0 ≤ (2 - s) * ((1 / 5 : ℝ) * (12 * D ^ 3 + bD * (D - 2 / 3) ^ 2) +
      (4 / 5 : ℝ) * (bD * ((1 / 3 - s3 / 3) * D + (4 / 9 * s3 - 2 / 3))) +
      (3 / 2 : ℝ) * D ^ 3) := mul_nonneg (by linarith only [hs2]) hQp2
  have ht2' : 0 ≤ (2 - s) ^ 2 *
      (-(1 / 5 : ℝ) * (bD * ((1 / 3 - s3 / 3) * D + (4 / 9 * s3 - 2 / 3)))) :=
    mul_nonneg (sq_nonneg _) (by linarith only [hBps_neg])
  linarith only [hdiff, hQ2_ge, ht1, ht2']

/-- Step 1 Branch `K1_lo`, Case 1 (`v ≥ 0`, `D ∈ [2/3, 3/2]`, `b = 21 D + 54`, `β = 2/5`). -/
private lemma step1_lo_vpos {t x y : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 1 / 3 + t / Real.sqrt 3 * x - x ^ 2)
    (hy : 0 ≤ 1 / 3 + t / Real.sqrt 3 * y - y ^ 2)
    (hv_nn : 0 ≤ t - (x + y)) :
    0 ≤ step1Poly (-(t ^ 2 / 4)) (t - (x + y)) (1 + x * y) t := by
  set D := 1 + x * y; set v := t - (x + y); set s := t ^ 2; set s3 := Real.sqrt 3
  have hs0 : 0 ≤ s := sq_nonneg t; have hs2 : s ≤ 2 := ht2
  have hs3_sq : s3 ^ 2 = 3 := sq_sqrt3
  have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_lo : (1732 / 1000 : ℝ) ≤ s3 := sqrt3_lo
  have hs3_hi : s3 ≤ (17321 / 10000 : ℝ) := sqrt3_hi
  have hinv3 : 1 / s3 = s3 / 3 := by field_simp [ne_of_gt hs3_pos]; linarith only [hs3_sq]
  have ⟨hD_lo, _, hD_vpos⟩ := step1_D_bounds ht0 ht2 hx hy
  have hD32 : D ≤ 3 / 2 := hD_vpos hv_nn
  have hD_pos : 0 ≤ D := by linarith only [hD_lo]
  have hred : step1C1 (-(s / 4)) D - 12 * D ^ 3 * t * v + step1A1 (-(s / 4)) D s * v ^ 2 +
      step1C3 D * t * v ^ 3 ≤ step1Poly (-(s / 4)) v D t :=
    step1_deg_drop_le (θ := -(s / 4)) hx hy
  set qprod := (1 / 3 + t / s3 * x - x ^ 2) * (1 / 3 + t / s3 * y - y ^ 2)
  have hqprod_nn : 0 ≤ qprod := mul_nonneg hx hy
  have hqprod_eq : qprod = -(1 / 3 : ℝ) * v ^ 2 + ((s3 / 3) * D + (2 / 3 - 4 / 9 * s3)) * t * v +
      ((D - 2 / 3) ^ 2 + s * ((1 / 3 - s3 / 3) * D + (4 / 9 * s3 - 2 / 3))) := by
    have h := q3_prod_vD t x y
    have h1 : 4 / (3 * s3) = (4 / 9 : ℝ) * s3 := by
      field_simp [ne_of_gt hs3_pos]; linarith only [hs3_sq]
    dsimp [qprod, v, s, D, s3] at *; rw [hinv3, h1] at h; exact h
  set bD : ℝ := 21 * D + 54
  have hb_pos : 0 ≤ bD := by dsimp [bD]; linarith only [hD_lo]
  have hqp_sub : 0 ≤ bD * t * v * qprod := by positivity
  have hc3_rem : 0 ≤ (bD / 3 + step1C3 D) * t * v ^ 3 := by
    have h1 : 0 ≤ bD / 3 + step1C3 D := by dsimp [bD]; linarith only [step1C3_tangent D]
    have hv3 : 0 ≤ v ^ 3 := by positivity
    positivity
  set Ap := step1A1 (-(s / 4)) D s - bD * ((s3 / 3) * D + (2 / 3 - 4 / 9 * s3)) * s
  set Bp := 12 * D ^ 3 + bD * ((D - 2 / 3) ^ 2 +
      s * ((1 / 3 - s3 / 3) * D + (4 / 9 * s3 - 2 / 3)))
  have hdecomp : step1C1 (-(s / 4)) D - 12 * D ^ 3 * t * v + step1A1 (-(s / 4)) D s * v ^ 2 +
      step1C3 D * t * v ^ 3 - bD * t * v * qprod =
      (bD / 3 + step1C3 D) * t * v ^ 3 + (Ap * v ^ 2 - Bp * t * v + step1C1 (-(s / 4)) D) := by
    rw [hqprod_eq]; dsimp [Ap, Bp, s]; ring
  have hC_nn : 0 ≤ step1C1 (-(s / 4)) D := by
    have hid : step1C1 (-(s / 4)) D =
        D ^ 3 * (6 * ((22 / 3 : ℝ) * (1 + s3)) - 3 / 2 * s - 9 / 20 - 6 * (7 + 3 * s3) * D) := by
      unfold step1C1; dsimp [s3]; ring
    rw [hid]; refine mul_nonneg (by positivity) ?_
    nlinarith only [hs2, hD32, hs3_lo, hs3_hi]
  have hAp0_nn : 0 ≤ step1A1 0 D 0 := by
    have hid : step1A1 0 D 0 =
        ((136 / 9 : ℝ) + (8 / 9 : ℝ) * s3) + ((94 / 3 : ℝ) - (10 / 3 : ℝ) * s3) * (D - 2 / 3) +
        ((62 : ℝ) + 14 * s3) * (D - 2 / 3) ^ 2 + ((42 : ℝ) + 18 * s3) * (D - 2 / 3) ^ 3 := by
      unfold step1A1; dsimp [s3]; ring
    rw [hid]; have hu : 0 ≤ D - 2 / 3 := by linarith only [hD_lo]
    have h0 : 0 ≤ (136 / 9 : ℝ) + (8 / 9 : ℝ) * s3 := by linarith only [hs3_lo]
    have h1 : 0 ≤ ((94 / 3 : ℝ) - (10 / 3 : ℝ) * s3) * (D - 2 / 3) :=
      mul_nonneg (by linarith only [hs3_hi]) hu
    have h2 : 0 ≤ ((62 : ℝ) + 14 * s3) * (D - 2 / 3) ^ 2 :=
      mul_nonneg (by linarith only [hs3_lo]) (sq_nonneg _)
    have h3 : 0 ≤ ((42 : ℝ) + 18 * s3) * (D - 2 / 3) ^ 3 :=
      mul_nonneg (by linarith only [hs3_lo]) (by positivity)
    linarith only [h0, h1, h2, h3]
  have hAp2_nn : 0 ≤ step1A1 (-(2 / 4)) D 2 - bD * ((s3 / 3) * D + (2 / 3 - 4 / 9 * s3)) * 2 := by
    have hid : step1A1 (-(2 / 4)) D 2 - bD * ((s3 / 3) * D + (2 / 3 - 4 / 9 * s3)) * 2 =
        (-(2267 / 48 : ℝ) + (3209 / 96 : ℝ) * s3) +
        ((1219 / 24 : ℝ) - (727 / 24 : ℝ) * s3) * (D - 3 / 4) +
        ((86 : ℝ) + (17 / 2 : ℝ) * s3) * (D - 3 / 4) ^ 2 +
        ((42 : ℝ) + (18 : ℝ) * s3) * (D - 3 / 4) ^ 3 := by
      unfold step1A1; dsimp [bD, s3]; linear_combination -(2 * (3 * D ^ 2 + 2 * D + 1)) * hs3_sq
    have hlow := cubic_taylor_lower (c0 := -(2267 / 48 : ℝ) + (3209 / 96 : ℝ) * s3)
      (c1 := (1219 / 24 : ℝ) - (727 / 24 : ℝ) * s3)
      (c2 := (86 : ℝ) + (17 / 2 : ℝ) * s3) (c3 := (42 : ℝ) + (18 : ℝ) * s3)
      (a := 2 / 3) (c := 3 / 4) (D := D) hD_lo (by linarith only [hs3_lo])
    have hq : 0 ≤ (-(2267 / 48 : ℝ) + (3209 / 96 : ℝ) * s3) +
        ((1219 / 24 : ℝ) - (727 / 24 : ℝ) * s3) * (D - 3 / 4) +
        (((86 : ℝ) + (17 / 2 : ℝ) * s3) +
          ((42 : ℝ) + (18 : ℝ) * s3) * (2 / 3 - 3 / 4)) * (D - 3 / 4) ^ 2 := by
      have h0 : (106 / 10 : ℝ) ≤ -(2267 / 48 : ℝ) + (3209 / 96 : ℝ) * s3 := by
        linarith only [hs3_lo]
      have h1_lo : -(17 / 10 : ℝ) ≤ (1219 / 24 : ℝ) - (727 / 24 : ℝ) * s3 := by
        linarith only [hs3_hi]
      have h1_hi : (1219 / 24 : ℝ) - (727 / 24 : ℝ) * s3 ≤ -(16 / 10 : ℝ) := by
        linarith only [hs3_lo]
      have h2 : (94 : ℝ) ≤ ((86 : ℝ) + (17 / 2 : ℝ) * s3) +
          ((42 : ℝ) + (18 : ℝ) * s3) * (2 / 3 - 3 / 4) := by linarith only [hs3_lo]
      exact quad_nonneg_of_bounds (u := D - 3 / 4) h0 h1_lo h1_hi h2
        (by norm_num) (by norm_num) (by norm_num)
    linarith only [hid, hlow, hq]
  have hAp_nn : 0 ≤ Ap := by
    have haff : Ap = (1 - s / 2) * step1A1 0 D 0 +
        (s / 2) * (step1A1 (-(2 / 4)) D 2 - bD * ((s3 / 3) * D + (2 / 3 - 4 / 9 * s3)) * 2) := by
      dsimp [Ap]; unfold step1A1; ring
    rw [haff]
    exact add_nonneg (mul_nonneg (by linarith only [hs2]) hAp0_nn)
      (mul_nonneg (by linarith only [hs0]) hAp2_nn)
  have h2bA_B : Bp ≤ (4 / 5 : ℝ) * Ap := by
    have h0 : 12 * D ^ 3 + bD * (D - 2 / 3) ^ 2 ≤ (4 / 5 : ℝ) * step1A1 0 D 0 := by
      have hid : (4 / 5 : ℝ) * step1A1 0 D 0 - (12 * D ^ 3 + bD * (D - 2 / 3) ^ 2) =
          ((369383 / 120000 : ℝ) + (18323 / 5000 : ℝ) * s3) +
          (-(62999 / 2000 : ℝ) + (4563 / 250 : ℝ) * s3) * (D - 23 / 20) +
          (-(4153 / 100 : ℝ) + (802 / 25 : ℝ) * s3) * (D - 23 / 20) ^ 2 +
          ((3 / 5 : ℝ) + (72 / 5 : ℝ) * s3) * (D - 23 / 20) ^ 3 := by
        unfold step1A1; dsimp [bD, s3]; ring
      have hlow := cubic_taylor_lower (c0 := (369383 / 120000 : ℝ) + (18323 / 5000 : ℝ) * s3)
        (c1 := -(62999 / 2000 : ℝ) + (4563 / 250 : ℝ) * s3)
        (c2 := -(4153 / 100 : ℝ) + (802 / 25 : ℝ) * s3)
        (c3 := (3 / 5 : ℝ) + (72 / 5 : ℝ) * s3)
        (a := 2 / 3) (c := 23 / 20) (D := D) hD_lo (by linarith only [hs3_lo])
      have hq : 0 ≤ ((369383 / 120000 : ℝ) + (18323 / 5000 : ℝ) * s3) +
          (-(62999 / 2000 : ℝ) + (4563 / 250 : ℝ) * s3) * (D - 23 / 20) +
          ((-(4153 / 100 : ℝ) + (802 / 25 : ℝ) * s3) +
            ((3 / 5 : ℝ) + (72 / 5 : ℝ) * s3) * (2 / 3 - 23 / 20)) * (D - 23 / 20) ^ 2 := by
        have ha : (94 / 10 : ℝ) ≤ (369383 / 120000 : ℝ) + (18323 / 5000 : ℝ) * s3 := by
          linarith only [hs3_lo]
        have hb_lo : (1 / 10 : ℝ) ≤ -(62999 / 2000 : ℝ) + (4563 / 250 : ℝ) * s3 := by
          linarith only [hs3_lo]
        have hb_hi : -(62999 / 2000 : ℝ) + (4563 / 250 : ℝ) * s3 ≤ (13 / 100 : ℝ) := by
          linarith only [hs3_hi]
        have hc : (16 / 10 : ℝ) ≤ (-(4153 / 100 : ℝ) + (802 / 25 : ℝ) * s3) +
            ((3 / 5 : ℝ) + (72 / 5 : ℝ) * s3) * (2 / 3 - 23 / 20) := by linarith only [hs3_lo]
        exact quad_nonneg_of_bounds (u := D - 23 / 20) ha hb_lo hb_hi hc
          (by norm_num) (by norm_num) (by norm_num)
      linarith only [hid, hlow, hq]
    have h2 : 12 * D ^ 3 + bD * ((D - 2 / 3) ^ 2 +
        2 * ((1 / 3 - s3 / 3) * D + (4 / 9 * s3 - 2 / 3))) ≤
        (4 / 5 : ℝ) * (step1A1 (-(2 / 4)) D 2 -
          bD * ((s3 / 3) * D + (2 / 3 - 4 / 9 * s3)) * 2) := by
      set k0 : ℝ := 728 / 45 - (64 / 45 : ℝ) * s3
      set k1 : ℝ := -(64 / 5 : ℝ) + (164 / 15 : ℝ) * s3
      set k2 : ℝ := -(228 / 5 : ℝ) + (86 / 5 : ℝ) * s3
      set k3 : ℝ := (3 / 5 : ℝ) + (72 / 5 : ℝ) * s3
      have hid : (4 / 5 : ℝ) * (step1A1 (-(2 / 4)) D 2 -
          bD * ((s3 / 3) * D + (2 / 3 - 4 / 9 * s3)) * 2) -
          (12 * D ^ 3 + bD * ((D - 2 / 3) ^ 2 +
            2 * ((1 / 3 - s3 / 3) * D + (4 / 9 * s3 - 2 / 3)))) =
          k0 + k1 * (D - 2 / 3) + k2 * (D - 2 / 3) ^ 2 + k3 * (D - 2 / 3) ^ 3 := by
        unfold step1A1; dsimp [k0, k1, k2, k3, bD, s3]
        linear_combination -((8 / 5 : ℝ) * (3 * D ^ 2 + 2 * D + 1)) * hs3_sq
      let p : ℝ → ℝ := fun u => k0 + k1 * u + k2 * u ^ 2 + k3 * u ^ 3
      let p' : ℝ → ℝ := fun u => k1 + 2 * k2 * u + 3 * k3 * u ^ 2
      have hd : ∀ u ∈ Set.Icc (0 : ℝ) (5 / 6), HasDerivAt p (p' u) u := fun u _ =>
        hasDerivAt_poly3 k0 k1 k2 k3 u
      have hnn : ∀ u ∈ Set.Icc (0 : ℝ) (5 / 6), 0 ≤ p' u := fun u _ => by
        dsimp [p', k1, k2, k3]
        have ha : (61 / 10 : ℝ) ≤ -(64 / 5 : ℝ) + (164 / 15 : ℝ) * s3 := by linarith only [hs3_lo]
        have hb_lo : -(317 / 10 : ℝ) ≤ 2 * (-(228 / 5 : ℝ) + (86 / 5 : ℝ) * s3) := by
          linarith only [hs3_lo]
        have hb_hi : 2 * (-(228 / 5 : ℝ) + (86 / 5 : ℝ) * s3) ≤ -(315 / 10 : ℝ) := by
          linarith only [hs3_hi]
        have hc : (76 : ℝ) ≤ 3 * ((3 / 5 : ℝ) + (72 / 5 : ℝ) * s3) := by linarith only [hs3_lo]
        have hq := quad_nonneg_of_bounds (u := u) ha hb_lo hb_hi hc
          (by norm_num) (by norm_num) (by norm_num)
        linarith only [hq]
      have hinc := le_of_hasDeriv_nonneg hd hnn (D - 2 / 3)
        ⟨by linarith only [hD_lo], by linarith only [hD32]⟩
      have hp0 : 0 ≤ p 0 := by dsimp [p, k0]; linarith only [hs3_hi]
      dsimp [p] at hinc; linarith only [hid, hinc, hp0]
    have haff : (4 / 5 : ℝ) * Ap - Bp =
        (1 - s / 2) * ((4 / 5 : ℝ) * step1A1 0 D 0 - (12 * D ^ 3 + bD * (D - 2 / 3) ^ 2)) +
        (s / 2) * ((4 / 5 : ℝ) * (step1A1 (-(2 / 4)) D 2 -
          bD * ((s3 / 3) * D + (2 / 3 - 4 / 9 * s3)) * 2) -
          (12 * D ^ 3 + bD * ((D - 2 / 3) ^ 2 +
            2 * ((1 / 3 - s3 / 3) * D + (4 / 9 * s3 - 2 / 3))))) := by
      dsimp [Ap, Bp]; unfold step1A1; ring
    have hge : 0 ≤ (4 / 5 : ℝ) * Ap - Bp := by
      rw [haff]
      exact add_nonneg (mul_nonneg (by linarith only [hs2]) (by linarith only [h0]))
        (mul_nonneg (by linarith only [hs0]) (by linarith only [h2]))
    linarith only [hge]
  have hQ_nn : 0 ≤ step1C1 (-(s / 4)) D - (1 / 5 : ℝ) * s * Bp := by
    have hBps_neg : bD * ((1 / 3 - s3 / 3) * D + (4 / 9 * s3 - 2 / 3)) ≤ 0 := by
      refine mul_nonpos_of_nonneg_of_nonpos hb_pos ?_
      have : (1 / 3 - s3 / 3) * D ≤ (1 / 3 - s3 / 3) * (2 / 3) :=
        mul_le_mul_of_nonpos_left hD_lo (by linarith only [hs3_lo])
      linarith only [this, hs3_hi]
    rcases le_or_gt D (5 / 4 : ℝ) with hD54 | hD54
    · have hdrop_s2 :
          step1C1 (-(s / 4)) D - (1 / 5 : ℝ) * s * (12 * D ^ 3 + bD * (D - 2 / 3) ^ 2) ≤
          step1C1 (-(s / 4)) D - (1 / 5 : ℝ) * s * Bp := by
        have hid : (step1C1 (-(s / 4)) D - (1 / 5 : ℝ) * s * Bp) -
            (step1C1 (-(s / 4)) D - (1 / 5 : ℝ) * s * (12 * D ^ 3 + bD * (D - 2 / 3) ^ 2)) =
            -(1 / 5 : ℝ) * s ^ 2 * (bD * ((1 / 3 - s3 / 3) * D + (4 / 9 * s3 - 2 / 3))) := by
          dsimp [Bp]; ring
        nlinarith only [hid, hBps_neg, sq_nonneg s]
      have hC0_nn : 0 ≤ step1C1 0 D := by
        have hid : step1C1 0 D =
            D ^ 3 * (6 * ((22 / 3 : ℝ) * (1 + s3)) - 9 / 20 - 6 * (7 + 3 * s3) * D) := by
          unfold step1C1; dsimp [s3]; ring
        rw [hid]; refine mul_nonneg (by positivity) ?_
        nlinarith only [hD54, hs3_lo, hs3_hi]
      have hQdrop2 :
          0 ≤ step1C1 (-(2 / 4)) D - (2 / 5 : ℝ) * (12 * D ^ 3 + bD * (D - 2 / 3) ^ 2) := by
        set q0 : ℝ := 62 / 27 + (256 / 27 : ℝ) * s3
        set q1 : ℝ := -(19 / 9 : ℝ) + (112 / 3 : ℝ) * s3
        set q2 : ℝ := -(677 / 10 : ℝ) + 40 * s3
        set q3 : ℝ := -(1693 / 20 : ℝ) - 4 * s3
        set q4 : ℝ := -(42 : ℝ) - 18 * s3
        have hid : step1C1 (-(2 / 4)) D - (2 / 5 : ℝ) * (12 * D ^ 3 + bD * (D - 2 / 3) ^ 2) =
            q0 + q1 * (D - 2 / 3) + q2 * (D - 2 / 3) ^ 2 +
            q3 * (D - 2 / 3) ^ 3 + q4 * (D - 2 / 3) ^ 4 := by
          unfold step1C1; dsimp [q0, q1, q2, q3, q4, bD, s3]; ring
        let p : ℝ → ℝ := fun u => q0 + q1 * u + q2 * u ^ 2 + q3 * u ^ 3 + q4 * u ^ 4
        let p1 : ℝ → ℝ := fun u => q1 + 2 * q2 * u + 3 * q3 * u ^ 2 + 4 * q4 * u ^ 3
        let p2 : ℝ → ℝ := fun u => 2 * q2 + 6 * q3 * u + 12 * q4 * u ^ 2
        let p3 : ℝ → ℝ := fun u => 6 * q3 + 24 * q4 * u
        have hd1 : ∀ u ∈ Set.Icc (0 : ℝ) (7 / 12), HasDerivAt p (p1 u) u := fun u _ =>
          hasDerivAt_poly4 q0 q1 q2 q3 q4 u
        have hd2 : ∀ u ∈ Set.Icc (0 : ℝ) (7 / 12), HasDerivAt p1 (p2 u) u := fun u _ => by
          have h := hasDerivAt_poly3 q1 (2 * q2) (3 * q3) (4 * q4) u
          convert h using 1; dsimp [p2]; ring
        have hd3 : ∀ u ∈ Set.Icc (0 : ℝ) (7 / 12), HasDerivAt p2 (p3 u) u := fun u _ => by
          have h := hasDerivAt_poly2 (2 * q2) (6 * q3) (12 * q4) u
          convert h using 1; dsimp [p3]; ring
        have hnn := nonneg_of_third_deriv_nonpos hd1 hd2 hd3
          (by dsimp [p, q0]; linarith only [hs3_lo])
          (by dsimp [p, q0, q1, q2, q3, q4]; linarith only [hs3_lo, hs3_hi])
          (by dsimp [p1, q1]; linarith only [hs3_lo])
          (fun u hu => by dsimp [p3, q3, q4]; nlinarith only [hu.1, hs3_lo])
          (D - 2 / 3) ⟨by linarith only [hD_lo], by linarith only [hD54]⟩
        dsimp [p] at hnn; linarith only [hid, hnn]
      have haff : step1C1 (-(s / 4)) D - (1 / 5 : ℝ) * s * (12 * D ^ 3 + bD * (D - 2 / 3) ^ 2) =
          (1 - s / 2) * step1C1 0 D +
          (s / 2) * (step1C1 (-(2 / 4)) D -
            (2 / 5 : ℝ) * (12 * D ^ 3 + bD * (D - 2 / 3) ^ 2)) := by unfold step1C1; ring
      have hlin : 0 ≤ step1C1 (-(s / 4)) D -
          (1 / 5 : ℝ) * s * (12 * D ^ 3 + bD * (D - 2 / 3) ^ 2) := by
        rw [haff]
        exact add_nonneg (mul_nonneg (by linarith only [hs2]) hC0_nn)
          (mul_nonneg (by linarith only [hs0]) hQdrop2)
      linarith only [hdrop_s2, hlin]
    · exact step1_lo_vpos_Q_hi hs2 hD54 hD32
  have hquad_nn : 0 ≤ Ap * v ^ 2 - Bp * t * v + step1C1 (-(s / 4)) D := by
    rcases le_or_gt Bp 0 with hBp | hBp
    · have h1 : 0 ≤ Ap * v ^ 2 := mul_nonneg hAp_nn (sq_nonneg v)
      have h2 : 0 ≤ -(Bp * t * v) := by
        have : 0 ≤ t * v := mul_nonneg ht0 hv_nn; nlinarith only [hBp, this]
      linarith only [h1, h2, hC_nn]
    · have hsq : Ap * v ^ 2 - Bp * t * v + step1C1 (-(s / 4)) D =
          ((5 / 4 : ℝ) * Bp) * (v - (2 / 5 : ℝ) * t) ^ 2 + (Ap - (5 / 4 : ℝ) * Bp) * v ^ 2 +
          (step1C1 (-(s / 4)) D - (1 / 5 : ℝ) * s * Bp) := by dsimp [s]; ring
      rw [hsq]
      have h1 : 0 ≤ ((5 / 4 : ℝ) * Bp) * (v - (2 / 5 : ℝ) * t) ^ 2 :=
        mul_nonneg (by linarith only [hBp]) (sq_nonneg _)
      have h2 : 0 ≤ (Ap - (5 / 4 : ℝ) * Bp) * v ^ 2 :=
        mul_nonneg (by linarith only [h2bA_B]) (sq_nonneg v)
      linarith only [h1, h2, hQ_nn]
  linarith only [hred, hdecomp, hqp_sub, hc3_rem, hquad_nn]

/-- Step 1 `K1_hi`, Case 2 (`v < 0`, split into Case 2a `[2/3, 3/2]` and Case 2b `[3/2, 9/4]`). -/
private lemma step1_hi_vneg {t x y : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 1 / 3 + t / Real.sqrt 3 * x - x ^ 2)
    (hy : 0 ≤ 1 / 3 + t / Real.sqrt 3 * y - y ^ 2)
    (hv_neg : t - (x + y) < 0) :
    0 ≤ step1Poly (19 / 10) (t - (x + y)) (1 + x * y) t := by
  set D := 1 + x * y; set v := t - (x + y); set s := t ^ 2; set s3 := Real.sqrt 3
  have hs0 : 0 ≤ s := sq_nonneg t; have hs2 : s ≤ 2 := ht2
  have hs3_sq : s3 ^ 2 = 3 := sq_sqrt3
  have hs3_lo : (1732 / 1000 : ℝ) ≤ s3 := sqrt3_lo
  have hs3_hi : s3 ≤ (17321 / 10000 : ℝ) := sqrt3_hi
  have ⟨hD_lo, hD_hi, _⟩ := step1_D_bounds ht0 ht2 hx hy
  have hred : step1C1 (19 / 10) D - 12 * D ^ 3 * t * v + step1A1 (19 / 10) D s * v ^ 2 +
      step1C3 D * t * v ^ 3 ≤ step1Poly (19 / 10) v D t :=
    step1_deg_drop_le (θ := 19 / 10) hx hy
  have hc3_nn : 0 ≤ step1C3 D * t * v ^ 3 := by
    have hv3 : v ^ 3 ≤ 0 := by have : 0 ≤ v ^ 2 := sq_nonneg v; nlinarith only [hv_neg, this]
    exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (step1C3_nonpos hD_lo hD_hi) ht0) hv3
  have hAsl_eq : (step1A1 (19 / 10) D 2 - step1A1 (19 / 10) D 0) / 2 =
      (4 + (2 / 3 : ℝ) * s3) + (8 + (4 / 3 : ℝ) * s3) * D + (6 + 2 * s3) * D ^ 2 := by
    unfold step1A1; dsimp [s3]; linear_combination -(3 * D ^ 2 + 2 * D + 1) * hs3_sq
  have hAsl_nn : 0 ≤ (step1A1 (19 / 10) D 2 - step1A1 (19 / 10) D 0) / 2 := by
    rw [hAsl_eq]; have hD0 : 0 ≤ D := by linarith only [hD_lo]
    have h1 : 0 ≤ 4 + (2 / 3 : ℝ) * s3 := by linarith only [hs3_lo]
    have h2 : 0 ≤ (8 + (4 / 3 : ℝ) * s3) * D := mul_nonneg (by linarith only [hs3_lo]) hD0
    have h3 : 0 ≤ (6 + 2 * s3) * D ^ 2 := mul_nonneg (by linarith only [hs3_lo]) (sq_nonneg D)
    linarith only [h1, h2, h3]
  rcases le_or_gt D (3 / 2 : ℝ) with hD32 | hD32
  · have hD0 : 0 ≤ D := by linarith only [hD_lo]
    have htv_nn : 0 ≤ -(12 * D ^ 3 * t * v) := by
      have : 0 ≤ 12 * D ^ 3 * t := by positivity
      nlinarith only [this, hv_neg]
    have hC_nn : 0 ≤ step1C1 (19 / 10) D := by
      have hid : step1C1 (19 / 10) D =
          D ^ 3 * (6 * ((22 / 3 : ℝ) * (1 + s3)) + 219 / 20 - 6 * (7 + 3 * s3) * D) := by
        unfold step1C1; dsimp [s3]; ring
      rw [hid]; refine mul_nonneg (by positivity) ?_
      nlinarith only [hD32, hs3_lo, hs3_hi]
    have hA0 : 0 ≤ step1A1 (19 / 10) D 0 := by
      have hid : step1A1 (19 / 10) D 0 =
          ((566 / 45 : ℝ) + (8 / 9 : ℝ) * s3) +
          ((356 / 15 : ℝ) - (10 / 3 : ℝ) * s3) * (D - 2 / 3) +
          ((563 / 10 : ℝ) + 14 * s3) * (D - 2 / 3) ^ 2 +
          ((42 : ℝ) + 18 * s3) * (D - 2 / 3) ^ 3 := by unfold step1A1; dsimp [s3]; ring
      rw [hid]; have hu : 0 ≤ D - 2 / 3 := by linarith only [hD_lo]
      have h0 : 0 ≤ (566 / 45 : ℝ) + (8 / 9 : ℝ) * s3 := by linarith only [hs3_lo]
      have h1 : 0 ≤ ((356 / 15 : ℝ) - (10 / 3 : ℝ) * s3) * (D - 2 / 3) :=
        mul_nonneg (by linarith only [hs3_hi]) hu
      have h2 : 0 ≤ ((563 / 10 : ℝ) + 14 * s3) * (D - 2 / 3) ^ 2 :=
        mul_nonneg (by linarith only [hs3_lo]) (sq_nonneg _)
      have h3 : 0 ≤ ((42 : ℝ) + 18 * s3) * (D - 2 / 3) ^ 3 :=
        mul_nonneg (by linarith only [hs3_lo]) (by positivity)
      linarith only [h0, h1, h2, h3]
    have hA_nn : 0 ≤ step1A1 (19 / 10) D s := by
      have haff : step1A1 (19 / 10) D s =
          step1A1 (19 / 10) D 0 + s * ((step1A1 (19 / 10) D 2 - step1A1 (19 / 10) D 0) / 2) := by
        unfold step1A1; ring
      rw [haff]; exact add_nonneg hA0 (mul_nonneg hs0 hAsl_nn)
    linarith only [hred, hc3_nn, htv_nn, hC_nn, mul_nonneg hA_nn (sq_nonneg v)]
  · set c4e : ℝ := 7 + 3 * s3; set a2 : ℝ := (22 / 3 : ℝ) * (1 + s3); set μ : ℝ := (3 / 2 : ℝ) * c4e
    set Δ : ℝ := (x - y) ^ 2
    have hΔ_eq : Δ = v ^ 2 - 2 * t * v + s - 4 * D + 4 := by dsimp [Δ, v, s, D]; ring
    have hD_pos : 0 ≤ D := by linarith only [hD32]
    have hμ_pos : 0 < μ := by dsimp [μ, c4e]; linarith only [hs3_lo]
    have hΔ_sub : 0 ≤ μ * D ^ 3 * Δ := by have : 0 ≤ Δ := sq_nonneg _; positivity
    set A0 := step1A1 (19 / 10) D 0 - μ * D ^ 3
    set Asl := (step1A1 (19 / 10) D 2 - step1A1 (19 / 10) D 0) / 2
    set Am := A0 + Asl * s; set Bm := (2 * μ - 12) * D ^ 3
    set C0 := (6 * a2 + 219 / 20 - 4 * μ) * D ^ 3; set Csl := μ * D ^ 3
    set Cm := C0 - Csl * s
    have hdecomp : step1C1 (19 / 10) D - 12 * D ^ 3 * t * v +
        step1A1 (19 / 10) D s * v ^ 2 - μ * D ^ 3 * Δ = Am * v ^ 2 + Bm * t * v + Cm := by
      rw [hΔ_eq]; dsimp [Am, A0, Asl, Bm, Cm, C0, Csl, a2, μ, c4e, s3]
      unfold step1A1 step1C1; ring
    have hA0_pos : 0 < A0 := by
      have hsh : A0 = ((14477 / 240 : ℝ) + (49 / 16 : ℝ) * s3) +
          ((16103 / 120 : ℝ) + (217 / 8 : ℝ) * s3) * (D - 3 / 2) +
          ((2281 / 20 : ℝ) + (155 / 4 : ℝ) * s3) * (D - 3 / 2) ^ 2 +
          ((63 / 2 : ℝ) + (27 / 2 : ℝ) * s3) * (D - 3 / 2) ^ 3 := by
        dsimp [A0, μ, c4e]; unfold step1A1; dsimp [s3]; ring
      rw [hsh]; have hu : 0 ≤ D - 3 / 2 := by linarith only [hD32]
      have h1 : 0 < (14477 / 240 : ℝ) + (49 / 16 : ℝ) * s3 := by linarith only [hs3_lo]
      have h2 : 0 ≤ ((16103 / 120 : ℝ) + (217 / 8 : ℝ) * s3) * (D - 3 / 2) :=
        mul_nonneg (by linarith only [hs3_lo]) hu
      have h3 : 0 ≤ ((2281 / 20 : ℝ) + (155 / 4 : ℝ) * s3) * (D - 3 / 2) ^ 2 :=
        mul_nonneg (by linarith only [hs3_lo]) (sq_nonneg _)
      have h4 : 0 ≤ ((63 / 2 : ℝ) + (27 / 2 : ℝ) * s3) * (D - 3 / 2) ^ 3 :=
        mul_nonneg (by linarith only [hs3_lo]) (by positivity)
      linarith only [h1, h2, h3, h4]
    have hC0_nn : 0 ≤ C0 := by
      dsimp [C0, a2, μ, c4e]; exact mul_nonneg (by linarith only [hs3_lo]) (by positivity)
    have hCsl_nn : 0 ≤ Csl := by dsimp [Csl]; positivity
    have hBm_nn : 0 ≤ Bm := by
      dsimp [Bm, μ, c4e]; exact mul_nonneg (by linarith only [hs3_lo]) (by positivity)
    have hAm_pos : 0 < Am := by dsimp [Am]; nlinarith only [hA0_pos, hAsl_nn, hs0]
    have h2bA2 : Bm ≤ A0 + 2 * Asl := by
      have hid : (A0 + 2 * Asl) - Bm =
          (21347 / 240 - (623 / 48 : ℝ) * s3) +
          (15053 / 120 - (455 / 24 : ℝ) * s3) * (D - 3 / 2) +
          (1711 / 20 + (9 / 4 : ℝ) * s3) * (D - 3 / 2) ^ 2 +
          (45 / 2 + (9 / 2 : ℝ) * s3) * (D - 3 / 2) ^ 3 := by
        dsimp [A0, Asl, Bm, μ, c4e]; unfold step1A1; dsimp [s3]
        linear_combination -(2 * (3 * D ^ 2 + 2 * D + 1)) * hs3_sq
      have hu : 0 ≤ D - 3 / 2 := by linarith only [hD32]
      have h0 : 0 ≤ 21347 / 240 - (623 / 48 : ℝ) * s3 := by linarith only [hs3_hi]
      have h1 : 0 ≤ (15053 / 120 - (455 / 24 : ℝ) * s3) * (D - 3 / 2) :=
        mul_nonneg (by linarith only [hs3_hi]) hu
      have h2 : 0 ≤ (1711 / 20 + (9 / 4 : ℝ) * s3) * (D - 3 / 2) ^ 2 :=
        mul_nonneg (by linarith only [hs3_lo]) (sq_nonneg _)
      have h3 : 0 ≤ (45 / 2 + (9 / 2 : ℝ) * s3) * (D - 3 / 2) ^ 3 :=
        mul_nonneg (by linarith only [hs3_lo]) (by positivity)
      linarith only [hid, h0, h1, h2, h3]
    have hCbB : (1 / 2 : ℝ) * Bm ≤ C0 - 2 * Csl := by
      have hid : (C0 - 2 * Csl) - (1 / 2 : ℝ) * Bm =
          D ^ 3 * (-(251 / 20 : ℝ) + (25 / 2 : ℝ) * s3) := by dsimp [C0, Csl, Bm, a2, μ, c4e]; ring
      have hnn : 0 ≤ (C0 - 2 * Csl) - (1 / 2 : ℝ) * Bm := by
        rw [hid]; exact mul_nonneg (by positivity) (by linarith only [hs3_lo])
      linarith only [hnn]
    have hdisc2 : 0 ≤ 4 * (A0 + 2 * Asl) * (C0 - 2 * Csl) - 2 * Bm ^ 2 := by
      have hmul := mul_le_mul h2bA2 hCbB (by positivity) (by positivity)
      nlinarith only [hmul]
    have hdisc_s : 0 ≤ 4 * Am * Cm - s * Bm ^ 2 := by
      have hconc : 4 * Am * Cm - s * Bm ^ 2 = (1 - s / 2) * (4 * A0 * C0) +
          (s / 2) * (4 * (A0 + 2 * Asl) * (C0 - 2 * Csl) - 2 * Bm ^ 2) +
          4 * Asl * Csl * s * (2 - s) := by dsimp [Am, Cm]; ring
      rw [hconc]
      have h1 : 0 ≤ (1 - s / 2) * (4 * A0 * C0) :=
        mul_nonneg (by linarith only [hs2]) (by nlinarith only [hA0_pos, hC0_nn])
      have h2 : 0 ≤ (s / 2) * (4 * (A0 + 2 * Asl) * (C0 - 2 * Csl) - 2 * Bm ^ 2) :=
        mul_nonneg (by linarith only [hs0]) hdisc2
      have h3 : 0 ≤ 4 * Asl * Csl * s * (2 - s) := by
        have : 0 ≤ 2 - s := by linarith only [hs2]
        have : 0 ≤ Asl := hAsl_nn
        positivity
      linarith only [h1, h2, h3]
    have hquad_nn : 0 ≤ Am * v ^ 2 + Bm * t * v + Cm := by
      have hsq : 4 * Am * (Am * v ^ 2 + Bm * t * v + Cm) =
          (2 * Am * v + Bm * t) ^ 2 + (4 * Am * Cm - s * Bm ^ 2) := by dsimp [s]; ring
      have hprod : 0 ≤ 4 * Am * (Am * v ^ 2 + Bm * t * v + Cm) := by
        rw [hsq]; exact add_nonneg (sq_nonneg _) hdisc_s
      exact nonneg_of_mul_nonneg_right hprod (by linarith only [hAm_pos])
    have hmid : 0 ≤ step1C1 (19 / 10) D - 12 * D ^ 3 * t * v +
        step1A1 (19 / 10) D s * v ^ 2 := by
      linarith only [hdecomp, hΔ_sub, hquad_nn]
    linarith only [hred, hc3_nn, hmid]

/-- Step 1 Branch `K1_hi`, Case 1 (`v ≥ 0`, `D ∈ [2/3, 3/2]`, `b = 21 D + 54`, `β = 1/2`). -/
private lemma step1_hi_vpos {t x y : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 1 / 3 + t / Real.sqrt 3 * x - x ^ 2)
    (hy : 0 ≤ 1 / 3 + t / Real.sqrt 3 * y - y ^ 2)
    (hv_nn : 0 ≤ t - (x + y)) :
    0 ≤ step1Poly (19 / 10) (t - (x + y)) (1 + x * y) t := by
  set D := 1 + x * y; set v := t - (x + y); set s := t ^ 2; set s3 := Real.sqrt 3
  have hs0 : 0 ≤ s := sq_nonneg t; have hs2 : s ≤ 2 := ht2
  have hs3_sq : s3 ^ 2 = 3 := sq_sqrt3
  have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_lo : (1732 / 1000 : ℝ) ≤ s3 := sqrt3_lo
  have hs3_hi : s3 ≤ (17321 / 10000 : ℝ) := sqrt3_hi
  have hinv3 : 1 / s3 = s3 / 3 := by field_simp [ne_of_gt hs3_pos]; linarith only [hs3_sq]
  have ⟨hD_lo, _, hD_vpos⟩ := step1_D_bounds ht0 ht2 hx hy
  have hD32 : D ≤ 3 / 2 := hD_vpos hv_nn
  have hD_pos : 0 ≤ D := by linarith only [hD_lo]
  have hred : step1C1 (19 / 10) D - 12 * D ^ 3 * t * v + step1A1 (19 / 10) D s * v ^ 2 +
      step1C3 D * t * v ^ 3 ≤ step1Poly (19 / 10) v D t :=
    step1_deg_drop_le (θ := 19 / 10) hx hy
  set qprod := (1 / 3 + t / s3 * x - x ^ 2) * (1 / 3 + t / s3 * y - y ^ 2)
  have hqprod_nn : 0 ≤ qprod := mul_nonneg hx hy
  have hqprod_eq : qprod = -(1 / 3 : ℝ) * v ^ 2 + ((s3 / 3) * D + (2 / 3 - 4 / 9 * s3)) * t * v +
      ((D - 2 / 3) ^ 2 + s * ((1 / 3 - s3 / 3) * D + (4 / 9 * s3 - 2 / 3))) := by
    have h := q3_prod_vD t x y
    have h1 : 4 / (3 * s3) = (4 / 9 : ℝ) * s3 := by
      field_simp [ne_of_gt hs3_pos]; linarith only [hs3_sq]
    dsimp [qprod, v, s, D, s3] at *; rw [hinv3, h1] at h; exact h
  set bD : ℝ := 21 * D + 54
  have hb_pos : 0 ≤ bD := by dsimp [bD]; linarith only [hD_lo]
  have hqp_sub : 0 ≤ bD * t * v * qprod := by positivity
  have hc3_rem : 0 ≤ (bD / 3 + step1C3 D) * t * v ^ 3 := by
    have h1 : 0 ≤ bD / 3 + step1C3 D := by dsimp [bD]; linarith only [step1C3_tangent D]
    have hv3 : 0 ≤ v ^ 3 := by positivity
    positivity
  set Ap := step1A1 (19 / 10) D s - bD * ((s3 / 3) * D + (2 / 3 - 4 / 9 * s3)) * s
  set Bp := 12 * D ^ 3 + bD * ((D - 2 / 3) ^ 2 +
      s * ((1 / 3 - s3 / 3) * D + (4 / 9 * s3 - 2 / 3)))
  have hdecomp : step1C1 (19 / 10) D - 12 * D ^ 3 * t * v + step1A1 (19 / 10) D s * v ^ 2 +
      step1C3 D * t * v ^ 3 - bD * t * v * qprod =
      (bD / 3 + step1C3 D) * t * v ^ 3 + (Ap * v ^ 2 - Bp * t * v + step1C1 (19 / 10) D) := by
    rw [hqprod_eq]; dsimp [Ap, Bp, s]; ring
  have hC_nn : 0 ≤ step1C1 (19 / 10) D := by
    have hid : step1C1 (19 / 10) D =
        D ^ 3 * (6 * ((22 / 3 : ℝ) * (1 + s3)) + 219 / 20 - 6 * (7 + 3 * s3) * D) := by
      unfold step1C1; dsimp [s3]; ring
    rw [hid]; refine mul_nonneg (by positivity) ?_
    nlinarith only [hD32, hs3_lo, hs3_hi]
  have hAp0_nn : 0 ≤ step1A1 (19 / 10) D 0 := by
    have hid : step1A1 (19 / 10) D 0 =
        ((566 / 45 : ℝ) + (8 / 9 : ℝ) * s3) +
        ((356 / 15 : ℝ) - (10 / 3 : ℝ) * s3) * (D - 2 / 3) +
        ((563 / 10 : ℝ) + 14 * s3) * (D - 2 / 3) ^ 2 +
        ((42 : ℝ) + 18 * s3) * (D - 2 / 3) ^ 3 := by unfold step1A1; dsimp [s3]; ring
    rw [hid]; have hu : 0 ≤ D - 2 / 3 := by linarith only [hD_lo]
    have h0 : 0 ≤ (566 / 45 : ℝ) + (8 / 9 : ℝ) * s3 := by linarith only [hs3_lo]
    have h1 : 0 ≤ ((356 / 15 : ℝ) - (10 / 3 : ℝ) * s3) * (D - 2 / 3) :=
      mul_nonneg (by linarith only [hs3_hi]) hu
    have h2 : 0 ≤ ((563 / 10 : ℝ) + 14 * s3) * (D - 2 / 3) ^ 2 :=
      mul_nonneg (by linarith only [hs3_lo]) (sq_nonneg _)
    have h3 : 0 ≤ ((42 : ℝ) + 18 * s3) * (D - 2 / 3) ^ 3 :=
      mul_nonneg (by linarith only [hs3_lo]) (by positivity)
    linarith only [h0, h1, h2, h3]
  have hAp2_nn : 0 ≤ step1A1 (19 / 10) D 2 - bD * ((s3 / 3) * D + (2 / 3 - 4 / 9 * s3)) * 2 := by
    have hid : step1A1 (19 / 10) D 2 - bD * ((s3 / 3) * D + (2 / 3 - 4 / 9 * s3)) * 2 =
        (-(18404 / 375 : ℝ) + (3992 / 125 : ℝ) * s3) +
        ((3614 / 75 : ℝ) - (2198 / 75 : ℝ) * s3) * (D - 4 / 5) +
        ((851 / 10 : ℝ) + (56 / 5 : ℝ) * s3) * (D - 4 / 5) ^ 2 +
        ((42 : ℝ) + (18 : ℝ) * s3) * (D - 4 / 5) ^ 3 := by
      unfold step1A1; dsimp [bD, s3]; linear_combination -(2 * (3 * D ^ 2 + 2 * D + 1)) * hs3_sq
    have hlow := cubic_taylor_lower (c0 := -(18404 / 375 : ℝ) + (3992 / 125 : ℝ) * s3)
      (c1 := (3614 / 75 : ℝ) - (2198 / 75 : ℝ) * s3)
      (c2 := (851 / 10 : ℝ) + (56 / 5 : ℝ) * s3) (c3 := (42 : ℝ) + (18 : ℝ) * s3)
      (a := 2 / 3) (c := 4 / 5) (D := D) hD_lo (by linarith only [hs3_lo])
    have hq : 0 ≤ (-(18404 / 375 : ℝ) + (3992 / 125 : ℝ) * s3) +
        ((3614 / 75 : ℝ) - (2198 / 75 : ℝ) * s3) * (D - 4 / 5) +
        (((851 / 10 : ℝ) + (56 / 5 : ℝ) * s3) +
          ((42 : ℝ) + (18 : ℝ) * s3) * (2 / 3 - 4 / 5)) * (D - 4 / 5) ^ 2 := by
      have h0 : (62 / 10 : ℝ) ≤ -(18404 / 375 : ℝ) + (3992 / 125 : ℝ) * s3 := by
        linarith only [hs3_lo]
      have h1_lo : -(26 / 10 : ℝ) ≤ (3614 / 75 : ℝ) - (2198 / 75 : ℝ) * s3 := by
        linarith only [hs3_hi]
      have h1_hi : (3614 / 75 : ℝ) - (2198 / 75 : ℝ) * s3 ≤ -(25 / 10 : ℝ) := by
        linarith only [hs3_lo]
      have h2 : (94 : ℝ) ≤ ((851 / 10 : ℝ) + (56 / 5 : ℝ) * s3) +
          ((42 : ℝ) + (18 : ℝ) * s3) * (2 / 3 - 4 / 5) := by linarith only [hs3_lo]
      exact quad_nonneg_of_bounds (u := D - 4 / 5) h0 h1_lo h1_hi h2
        (by norm_num) (by norm_num) (by norm_num)
    linarith only [hid, hlow, hq]
  have hAp_nn : 0 ≤ Ap := by
    have haff : Ap = (1 - s / 2) * step1A1 (19 / 10) D 0 +
        (s / 2) * (step1A1 (19 / 10) D 2 - bD * ((s3 / 3) * D + (2 / 3 - 4 / 9 * s3)) * 2) := by
      dsimp [Ap]; unfold step1A1; ring
    rw [haff]
    exact add_nonneg (mul_nonneg (by linarith only [hs2]) hAp0_nn)
      (mul_nonneg (by linarith only [hs0]) hAp2_nn)
  have h2bA_B : Bp ≤ Ap := by
    have h0 : 12 * D ^ 3 + bD * (D - 2 / 3) ^ 2 ≤ step1A1 (19 / 10) D 0 := by
      set k0 : ℝ := 406 / 45 + (8 / 9 : ℝ) * s3
      set k1 : ℝ := 116 / 15 - (10 / 3 : ℝ) * s3
      set k2 : ℝ := -(357 / 10 : ℝ) + 14 * s3
      set k3 : ℝ := 9 + 18 * s3
      have hid : step1A1 (19 / 10) D 0 - (12 * D ^ 3 + bD * (D - 2 / 3) ^ 2) =
          k0 + k1 * (D - 2 / 3) + k2 * (D - 2 / 3) ^ 2 + k3 * (D - 2 / 3) ^ 3 := by
        unfold step1A1; dsimp [k0, k1, k2, k3, bD, s3]; ring
      let p : ℝ → ℝ := fun u => k0 + k1 * u + k2 * u ^ 2 + k3 * u ^ 3
      let p' : ℝ → ℝ := fun u => k1 + 2 * k2 * u + 3 * k3 * u ^ 2
      have hd : ∀ u ∈ Set.Icc (0 : ℝ) (5 / 6), HasDerivAt p (p' u) u := fun u _ =>
        hasDerivAt_poly3 k0 k1 k2 k3 u
      have hnn : ∀ u ∈ Set.Icc (0 : ℝ) (5 / 6), 0 ≤ p' u := fun u _ => by
        dsimp [p', k1, k2, k3]
        have ha : (19 / 10 : ℝ) ≤ 116 / 15 - (10 / 3 : ℝ) * s3 := by linarith only [hs3_hi]
        have hb_lo : -(23 : ℝ) ≤ 2 * (-(357 / 10 : ℝ) + 14 * s3) := by linarith only [hs3_lo]
        have hb_hi : 2 * (-(357 / 10 : ℝ) + 14 * s3) ≤ -(228 / 10 : ℝ) := by linarith only [hs3_hi]
        have hc : (120 : ℝ) ≤ 3 * (9 + 18 * s3) := by linarith only [hs3_lo]
        have hq := quad_nonneg_of_bounds (u := u) ha hb_lo hb_hi hc
          (by norm_num) (by norm_num) (by norm_num)
        linarith only [hq]
      have hinc := le_of_hasDeriv_nonneg hd hnn (D - 2 / 3)
        ⟨by linarith only [hD_lo], by linarith only [hD32]⟩
      have hp0 : 0 ≤ p 0 := by dsimp [p, k0]; linarith only [hs3_lo]
      dsimp [p] at hinc; linarith only [hid, hinc, hp0]
    have h2 : 12 * D ^ 3 + bD * ((D - 2 / 3) ^ 2 +
        2 * ((1 / 3 - s3 / 3) * D + (4 / 9 * s3 - 2 / 3))) ≤
        step1A1 (19 / 10) D 2 - bD * ((s3 / 3) * D + (2 / 3 - 4 / 9 * s3)) * 2 := by
      have hid : (step1A1 (19 / 10) D 2 - bD * ((s3 / 3) * D + (2 / 3 - 4 / 9 * s3)) * 2) -
          (12 * D ^ 3 + bD * ((D - 2 / 3) ^ 2 +
            2 * ((1 / 3 - s3 / 3) * D + (4 / 9 * s3 - 2 / 3)))) =
          (-(181 / 30 : ℝ) + 10 * s3) + (-(556 / 15 : ℝ) + (68 / 3 : ℝ) * s3) * (D - 1) +
          (-(287 / 10 : ℝ) + 36 * s3) * (D - 1) ^ 2 + (9 + 18 * s3) * (D - 1) ^ 3 := by
        unfold step1A1; dsimp [bD, s3]; linear_combination -(2 * (3 * D ^ 2 + 2 * D + 1)) * hs3_sq
      have hlow := cubic_taylor_lower (c0 := -(181 / 30 : ℝ) + 10 * s3)
        (c1 := -(556 / 15 : ℝ) + (68 / 3 : ℝ) * s3)
        (c2 := -(287 / 10 : ℝ) + 36 * s3) (c3 := 9 + 18 * s3)
        (a := 2 / 3) (c := 1) (D := D) hD_lo (by linarith only [hs3_lo])
      have hq : 0 ≤ (-(181 / 30 : ℝ) + 10 * s3) +
          (-(556 / 15 : ℝ) + (68 / 3 : ℝ) * s3) * (D - 1) +
          ((-(287 / 10 : ℝ) + 36 * s3) + (9 + 18 * s3) * (2 / 3 - 1)) * (D - 1) ^ 2 := by
        have ha : (112 / 10 : ℝ) ≤ -(181 / 30 : ℝ) + 10 * s3 := by linarith only [hs3_lo]
        have hb_lo : (21 / 10 : ℝ) ≤ -(556 / 15 : ℝ) + (68 / 3 : ℝ) * s3 := by
          linarith only [hs3_lo]
        have hb_hi : -(556 / 15 : ℝ) + (68 / 3 : ℝ) * s3 ≤ (23 / 10 : ℝ) := by
          linarith only [hs3_hi]
        have hc : (20 : ℝ) ≤ (-(287 / 10 : ℝ) + 36 * s3) + (9 + 18 * s3) * (2 / 3 - 1) := by
          linarith only [hs3_lo]
        exact quad_nonneg_of_bounds (u := D - 1) ha hb_lo hb_hi hc
          (by norm_num) (by norm_num) (by norm_num)
      linarith only [hid, hlow, hq]
    have haff : Ap - Bp =
        (1 - s / 2) * (step1A1 (19 / 10) D 0 - (12 * D ^ 3 + bD * (D - 2 / 3) ^ 2)) +
        (s / 2) * ((step1A1 (19 / 10) D 2 - bD * ((s3 / 3) * D + (2 / 3 - 4 / 9 * s3)) * 2) -
          (12 * D ^ 3 + bD * ((D - 2 / 3) ^ 2 +
            2 * ((1 / 3 - s3 / 3) * D + (4 / 9 * s3 - 2 / 3))))) := by
      dsimp [Ap, Bp]; unfold step1A1; ring
    have hge : 0 ≤ Ap - Bp := by
      rw [haff]
      exact add_nonneg (mul_nonneg (by linarith only [hs2]) (by linarith only [h0]))
        (mul_nonneg (by linarith only [hs0]) (by linarith only [h2]))
    linarith only [hge]
  have hQ_nn : 0 ≤ step1C1 (19 / 10) D - (1 / 4 : ℝ) * s * Bp := by
    have hBps_neg : bD * ((1 / 3 - s3 / 3) * D + (4 / 9 * s3 - 2 / 3)) ≤ 0 := by
      refine mul_nonpos_of_nonneg_of_nonpos hb_pos ?_
      have : (1 / 3 - s3 / 3) * D ≤ (1 / 3 - s3 / 3) * (2 / 3) :=
        mul_le_mul_of_nonpos_left hD_lo (by linarith only [hs3_lo])
      linarith only [this, hs3_hi]
    have hdrop_s2 :
        step1C1 (19 / 10) D - (1 / 4 : ℝ) * s * (12 * D ^ 3 + bD * (D - 2 / 3) ^ 2) ≤
        step1C1 (19 / 10) D - (1 / 4 : ℝ) * s * Bp := by
      have hid : (step1C1 (19 / 10) D - (1 / 4 : ℝ) * s * Bp) -
          (step1C1 (19 / 10) D - (1 / 4 : ℝ) * s * (12 * D ^ 3 + bD * (D - 2 / 3) ^ 2)) =
          -(1 / 4 : ℝ) * s ^ 2 * (bD * ((1 / 3 - s3 / 3) * D + (4 / 9 * s3 - 2 / 3))) := by
        dsimp [Bp]; ring
      nlinarith only [hid, hBps_neg, sq_nonneg s]
    have hQdrop2 :
        0 ≤ step1C1 (19 / 10) D - (1 / 2 : ℝ) * (12 * D ^ 3 + bD * (D - 2 / 3) ^ 2) := by
      set q0 : ℝ := 838 / 135 + (256 / 27 : ℝ) * s3
      set q1 : ℝ := 697 / 45 + (112 / 3 : ℝ) * s3
      set q2 : ℝ := -(481 / 10 : ℝ) + 40 * s3
      set q3 : ℝ := -(1471 / 20 : ℝ) - 4 * s3
      set q4 : ℝ := -(42 : ℝ) - 18 * s3
      have hid : step1C1 (19 / 10) D - (1 / 2 : ℝ) * (12 * D ^ 3 + bD * (D - 2 / 3) ^ 2) =
          q0 + q1 * (D - 2 / 3) + q2 * (D - 2 / 3) ^ 2 +
          q3 * (D - 2 / 3) ^ 3 + q4 * (D - 2 / 3) ^ 4 := by
        unfold step1C1; dsimp [q0, q1, q2, q3, q4, bD, s3]; ring
      let p : ℝ → ℝ := fun u => q0 + q1 * u + q2 * u ^ 2 + q3 * u ^ 3 + q4 * u ^ 4
      let p1 : ℝ → ℝ := fun u => q1 + 2 * q2 * u + 3 * q3 * u ^ 2 + 4 * q4 * u ^ 3
      let p2 : ℝ → ℝ := fun u => 2 * q2 + 6 * q3 * u + 12 * q4 * u ^ 2
      let p3 : ℝ → ℝ := fun u => 6 * q3 + 24 * q4 * u
      have hd1 : ∀ u ∈ Set.Icc (0 : ℝ) (5 / 6), HasDerivAt p (p1 u) u := fun u _ =>
        hasDerivAt_poly4 q0 q1 q2 q3 q4 u
      have hd2 : ∀ u ∈ Set.Icc (0 : ℝ) (5 / 6), HasDerivAt p1 (p2 u) u := fun u _ => by
        have h := hasDerivAt_poly3 q1 (2 * q2) (3 * q3) (4 * q4) u
        convert h using 1; dsimp [p2]; ring
      have hd3 : ∀ u ∈ Set.Icc (0 : ℝ) (5 / 6), HasDerivAt p2 (p3 u) u := fun u _ => by
        have h := hasDerivAt_poly2 (2 * q2) (6 * q3) (12 * q4) u
        convert h using 1; dsimp [p3]; ring
      have hnn := nonneg_of_third_deriv_nonpos hd1 hd2 hd3
        (by dsimp [p, q0]; linarith only [hs3_lo])
        (by dsimp [p, q0, q1, q2, q3, q4]; linarith only [hs3_lo, hs3_hi])
        (by dsimp [p1, q1]; linarith only [hs3_lo])
        (fun u hu => by dsimp [p3, q3, q4]; nlinarith only [hu.1, hs3_lo])
        (D - 2 / 3) ⟨by linarith only [hD_lo], by linarith only [hD32]⟩
      dsimp [p] at hnn; linarith only [hid, hnn]
    have haff : step1C1 (19 / 10) D - (1 / 4 : ℝ) * s * (12 * D ^ 3 + bD * (D - 2 / 3) ^ 2) =
        (1 - s / 2) * step1C1 (19 / 10) D +
        (s / 2) * (step1C1 (19 / 10) D - (1 / 2 : ℝ) * (12 * D ^ 3 + bD * (D - 2 / 3) ^ 2)) := by
      ring
    have hlin : 0 ≤ step1C1 (19 / 10) D -
        (1 / 4 : ℝ) * s * (12 * D ^ 3 + bD * (D - 2 / 3) ^ 2) := by
      rw [haff]
      exact add_nonneg (mul_nonneg (by linarith only [hs2]) hC_nn)
        (mul_nonneg (by linarith only [hs0]) hQdrop2)
    linarith only [hdrop_s2, hlin]
  have hquad_nn : 0 ≤ Ap * v ^ 2 - Bp * t * v + step1C1 (19 / 10) D := by
    rcases le_or_gt Bp 0 with hBp | hBp
    · have h1 : 0 ≤ Ap * v ^ 2 := mul_nonneg hAp_nn (sq_nonneg v)
      have h2 : 0 ≤ -(Bp * t * v) := by
        have : 0 ≤ t * v := mul_nonneg ht0 hv_nn; nlinarith only [hBp, this]
      linarith only [h1, h2, hC_nn]
    · have hsq : Ap * v ^ 2 - Bp * t * v + step1C1 (19 / 10) D =
          Bp * (v - (1 / 2 : ℝ) * t) ^ 2 + (Ap - Bp) * v ^ 2 +
          (step1C1 (19 / 10) D - (1 / 4 : ℝ) * s * Bp) := by dsimp [s]; ring
      rw [hsq]
      have h1 : 0 ≤ Bp * (v - (1 / 2 : ℝ) * t) ^ 2 := mul_nonneg hBp.le (sq_nonneg _)
      have h2 : 0 ≤ (Ap - Bp) * v ^ 2 := mul_nonneg (by linarith only [h2bA_B]) (sq_nonneg v)
      linarith only [h1, h2, hQ_nn]
  linarith only [hred, hdecomp, hqp_sub, hc3_rem, hquad_nn]

/-- Unified pure-calculus proof of `0 ≤ step1Poly` for `K1_lo` (`-t^2/4`) and `K1_hi` (`19/10`). -/
private lemma step1_poly_nonneg_branch {t x y : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 1 / 3 + t / Real.sqrt 3 * x - x ^ 2)
    (hy : 0 ≤ 1 / 3 + t / Real.sqrt 3 * y - y ^ 2) :
    0 ≤ step1Poly (-(t ^ 2 / 4)) (t - (x + y)) (1 + x * y) t ∧
      0 ≤ step1Poly (19 / 10) (t - (x + y)) (1 + x * y) t := by
  rcases lt_or_ge (t - (x + y)) 0 with hv_neg | hv_nn
  · exact ⟨step1_lo_vneg ht0 ht2 hx hy hv_neg, step1_hi_vneg ht0 ht2 hx hy hv_neg⟩
  · exact ⟨step1_lo_vpos ht0 ht2 hx hy hv_nn, step1_hi_vpos ht0 ht2 hx hy hv_nn⟩

/-- **Master Step-1 Kernel Bounds (Pure First-Year Calculus, Zero Certificates):**
Across the entire closed ternary KS segment `t ∈ [0, √2]` and symmetric post-edge support `q₃ × q₃`,
both endpoint shifts `θ = -t^2 / 4` (`K1_lo`) and `θ = 19/10` (`K1_hi`) satisfy `K₁ ≤ -1/20`. -/
theorem u11_step1_kernel_bounds_calculus {t x y : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 1 / 3 + t / Real.sqrt 3 * x - x ^ 2)
    (hy : 0 ≤ 1 / 3 + t / Real.sqrt 3 * y - y ^ 2) :
    ((((22 / 3 : ℝ) * (1 + Real.sqrt 3) - t ^ 2 / 4) / 3) * kernQ2 t x y -
        (2 / 3 : ℝ) * (2 + Real.sqrt 3) * t * kernQ3 t x y +
        ((7 + 3 * Real.sqrt 3) / 9) * kernQ4 t x y ≤ -(1 / 20 : ℝ)) ∧
    ((((22 / 3 : ℝ) * (1 + Real.sqrt 3) + 19 / 10) / 3) * kernQ2 t x y -
        (2 / 3 : ℝ) * (2 + Real.sqrt 3) * t * kernQ3 t x y +
        ((7 + 3 * Real.sqrt 3) / 9) * kernQ4 t x y ≤ -(1 / 20 : ℝ)) := by
  have hD_ge : 2 / 3 ≤ 1 + x * y := by
    have := mergeD_ge_two_thirds_of_q3 hx hy; unfold mergeD at this; linarith only [this]
  have hD_pos : 0 < 1 + x * y := by linarith only [hD_ge]
  have hden_pos : 0 < 9 * (1 + x * y) ^ 3 := by positivity
  have ⟨hlo, hhi⟩ := step1_poly_nonneg_branch ht0 ht2 hx hy
  constructor
  · have hid := step1_poly_identity (-(t ^ 2 / 4)) t x y (ne_of_gt hD_pos)
    have h1 : (22 / 3 : ℝ) * (1 + Real.sqrt 3) + -(t ^ 2 / 4) =
        (22 / 3 : ℝ) * (1 + Real.sqrt 3) - t ^ 2 / 4 := by ring
    rw [h1] at hid
    nlinarith only [hid, hlo, hden_pos]
  · have hid := step1_poly_identity (19 / 10) t x y (ne_of_gt hD_pos)
    nlinarith only [hid, hhi, hden_pos]


set_option maxHeartbeats 600000 in
-- Algebraic `ring_nf` + `field_simp` radical simplifications across both endpoints `xlo` and `xhi`.
/-- Pure real 2-child merge quadratic envelope on ternary support `q₃ × q₃` for `t ∈ [0, √2]`:
`0 ≤ 4/5 + t * mergeX t x₁ x₂ - (mergeX t x₁ x₂)²`. -/
theorem midX_quad_envelope_q3 {t x1 x2 : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx1 : 0 ≤ 1 / 3 + t / Real.sqrt 3 * x1 - x1 ^ 2)
    (hx2 : 0 ≤ 1 / 3 + t / Real.sqrt 3 * x2 - x2 ^ 2) :
    0 ≤ 4 / 5 + t * mergeX t x1 x2 - mergeX t x1 x2 ^ 2 := by
  have h3 := sq_sqrt3
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3_lo := sqrt3_lo
  have h3_hi := sqrt3_hi
  set s := (t + Real.sqrt (t ^ 2 + 4)) / 2
  have hrad_sq : Real.sqrt (t ^ 2 + 4) ^ 2 = t ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hs_ge1 : 1 ≤ s := by
    have : 2 ≤ Real.sqrt (t ^ 2 + 4) := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_le_sqrt (by nlinarith)
    dsimp [s]; linarith
  have hs_pos : 0 < s := by linarith
  have hs_eq : s - 1 / s = t := by
    have hmul : s * ((Real.sqrt (t ^ 2 + 4) - t) / 2) = 1 := by dsimp [s]; nlinarith [hrad_sq]
    have hinv : 1 / s = (Real.sqrt (t ^ 2 + 4) - t) / 2 := by rw [div_eq_iff hs_pos.ne']; linarith
    rw [hinv]; dsimp [s]; ring
  set r := s ^ 2
  have hr_ge1 : 1 ≤ r := by dsimp [r]; nlinarith
  have hr_le : r ≤ 2 + Real.sqrt 3 := by
    have hquad : r ^ 2 - 4 * r + 1 ≤ 0 := by
      have h1 : (s - 1 / s) ^ 2 = r - 2 + 1 / r := by dsimp [r]; field_simp [hs_pos.ne']; ring
      rw [hs_eq] at h1
      have h2 : r - 2 + 1 / r ≤ 2 := by linarith
      have hr_pos : 0 < r := by linarith
      have h3' : r * (r - 2 + 1 / r) = r ^ 2 - 2 * r + 1 := by field_simp [hr_pos.ne']
      nlinarith
    nlinarith [hquad, h3, Real.sqrt_nonneg 3]
  set xlo := -(1 / Real.sqrt 3) / s
  set xhi := (1 / Real.sqrt 3) * s
  have hfac : ∀ z : ℝ, 1 / 3 + t / Real.sqrt 3 * z - z ^ 2 = (xhi - z) * (z - xlo) := fun z => by
    dsimp [xhi, xlo]; rw [← hs_eq]; field_simp [h3_pos.ne', hs_pos.ne']
    ring_nf; rw [h3]; ring
  have hbounds : ∀ z : ℝ, 0 ≤ 1 / 3 + t / Real.sqrt 3 * z - z ^ 2 → xlo ≤ z ∧ z ≤ xhi :=
    fun z hz => by
      rw [hfac z] at hz
      have hxlo_neg : xlo < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hs_pos
      have hxhi_pos : 0 < xhi := by dsimp [xhi]; positivity
      constructor
      · by_contra hlt; push Not at hlt; nlinarith
      · by_contra hgt; push Not at hgt; nlinarith
  have ⟨hx1_lo, hx1_hi⟩ := hbounds x1 hx1
  have ⟨hx2_lo, hx2_hi⟩ := hbounds x2 hx2
  have hq3_lo : 0 ≤ 1 / 3 + t / Real.sqrt 3 * xlo - xlo ^ 2 := by rw [hfac xlo]; simp
  have hq3_hi : 0 ≤ 1 / 3 + t / Real.sqrt 3 * xhi - xhi ^ 2 := by rw [hfac xhi]; simp
  have hp_lo := pre_quad_of_q3 ht0 ht2 hq3_lo
  have hp_hi := pre_quad_of_q3 ht0 ht2 hq3_hi
  have hp_1 := pre_quad_of_q3 ht0 ht2 hx1
  have hp_2 := pre_quad_of_q3 ht0 ht2 hx2
  have hD12 : 0 < 1 + x1 * x2 := by
    have := mergeD_ge_two_thirds_of_q3 hx1 hx2; unfold mergeD at this; linarith
  have hmid_lo : mergeX t xlo xlo ≤ mergeX t x1 x2 := by
    have hD1 : 0 < 1 + xlo * xlo := by nlinarith [mul_self_nonneg xlo]
    have hD2 : 0 < 1 + x1 * xlo := by
      have := mergeD_ge_two_thirds_of_q3 hx1 hq3_lo; unfold mergeD at this; linarith
    calc mergeX t xlo xlo ≤ mergeX t x1 xlo := mergeX_mono_left hD1 hD2 hp_lo hx1_lo
      _ = mergeX t xlo x1 := mergeX_comm t x1 xlo
      _ ≤ mergeX t x2 x1 := mergeX_mono_left (by linarith) (by linarith) hp_1 hx2_lo
      _ = mergeX t x1 x2 := mergeX_comm t x2 x1
  have hmid_hi : mergeX t x1 x2 ≤ mergeX t xhi xhi := by
    have hD2 : 0 < 1 + x2 * xhi := by
      have := mergeD_ge_two_thirds_of_q3 hx2 hq3_hi; unfold mergeD at this; linarith
    have hD3 : 0 < 1 + xhi * xhi := by nlinarith [mul_self_nonneg xhi]
    calc mergeX t x1 x2 ≤ mergeX t xhi x2 := mergeX_mono_left hD12 (by linarith) hp_2 hx1_hi
      _ = mergeX t x2 xhi := mergeX_comm t xhi x2
      _ ≤ mergeX t xhi xhi := mergeX_mono_left hD2 hD3 hp_hi hx2_hi
  have hlo_ge : 1 / 5 ≤ 1 + t * mergeX t xlo xlo - mergeX t xlo xlo ^ 2 := by
    have hD_ne : 1 + xlo * xlo ≠ 0 := by nlinarith [mul_self_nonneg xlo]
    rw [mergeX_quad_eq hD_ne]
    have htxlo : t * xlo = -(1 / Real.sqrt 3) * (1 - 1 / r) := by
      dsimp [xlo, r]; rw [← hs_eq]; field_simp [h3_pos.ne', hs_pos.ne']
    have hxlo2 : xlo ^ 2 = 1 / (3 * r) := by
      dsimp [xlo, r]; field_simp [h3_pos.ne', hs_pos.ne']; rw [h3]
    have hrat_eq : (1 + t * xlo - xlo ^ 2) * (1 + t * xlo - xlo ^ 2) / (1 + xlo * xlo) ^ 2 =
        ((3 - Real.sqrt 3) * r + (Real.sqrt 3 - 1)) ^ 2 / (3 * r + 1) ^ 2 := by
      rw [show xlo * xlo = xlo ^ 2 by ring, htxlo, hxlo2]
      have hr_ne : r ≠ 0 := by linarith
      have hden1 : 1 + 1 / (3 * r) ≠ 0 := by positivity
      have hden2 : 3 * r + 1 ≠ 0 := by linarith
      field_simp [h3_pos.ne', hr_ne, hden1, hden2]
      ring_nf; simp only [sq_sqrt3, cube_sqrt3, pow4_sqrt3]; ring
    rw [hrat_eq, le_div_iff₀ (by positivity)]
    have hp1_exact :
        (1 + Real.sqrt 3) *
          (5 * ((3 - Real.sqrt 3) * r + (Real.sqrt 3 - 1)) ^ 2 - (3 * r + 1) ^ 2) =
        (1 + Real.sqrt 3) * (30 * Real.sqrt 3 - 51) * (r - 1) * (2 + Real.sqrt 3 - r) +
        4 * (2 + Real.sqrt 3 - r) + (4 - 2 * Real.sqrt 3) * (r - 1) := by
      ring_nf; simp only [sq_sqrt3, cube_sqrt3]; ring
    have hpos1 : 0 < 1 + Real.sqrt 3 := by linarith
    have htA : 0 ≤ (1 + Real.sqrt 3) * (30 * Real.sqrt 3 - 51) * (r - 1) * (2 + Real.sqrt 3 - r) :=
      mul_nonneg (mul_nonneg (mul_nonneg hpos1.le (by linarith)) (by linarith)) (by linarith)
    have htB : 0 ≤ 4 * (2 + Real.sqrt 3 - r) := by linarith
    have htC : 0 ≤ (4 - 2 * Real.sqrt 3) * (r - 1) := mul_nonneg (by linarith) (by linarith)
    have hprod_nn : 0 ≤ (1 + Real.sqrt 3) *
        (5 * ((3 - Real.sqrt 3) * r + (Real.sqrt 3 - 1)) ^ 2 - (3 * r + 1) ^ 2) := by
      linarith [hp1_exact, htA, htB, htC]
    have hdiff_nn : 0 ≤ 5 * ((3 - Real.sqrt 3) * r + (Real.sqrt 3 - 1)) ^ 2 - (3 * r + 1) ^ 2 :=
      nonneg_of_mul_nonneg_right hprod_nn hpos1
    linarith
  have hhi_ge : 1 / 5 ≤ 1 + t * mergeX t xhi xhi - mergeX t xhi xhi ^ 2 := by
    have hD_ne : 1 + xhi * xhi ≠ 0 := by nlinarith [mul_self_nonneg xhi]
    rw [mergeX_quad_eq hD_ne]
    have htxhi : t * xhi = (1 / Real.sqrt 3) * (r - 1) := by
      dsimp [xhi, r]; rw [← hs_eq]; field_simp [h3_pos.ne', hs_pos.ne']
    have hxhi2 : xhi ^ 2 = r / 3 := by
      dsimp [xhi, r]; field_simp [h3_pos.ne']; rw [h3]
    have hrat_eq : (1 + t * xhi - xhi ^ 2) * (1 + t * xhi - xhi ^ 2) / (1 + xhi * xhi) ^ 2 =
        ((Real.sqrt 3 - 1) * r + (3 - Real.sqrt 3)) ^ 2 / (r + 3) ^ 2 := by
      rw [show xhi * xhi = xhi ^ 2 by ring, htxhi, hxhi2]
      have hden1 : 1 + r / 3 ≠ 0 := by linarith
      have hden2 : r + 3 ≠ 0 := by linarith
      field_simp [h3_pos.ne', hden1, hden2]
      ring_nf; simp only [sq_sqrt3, cube_sqrt3, pow4_sqrt3]; ring
    rw [hrat_eq, le_div_iff₀ (by positivity)]
    have hp2_exact : 5 * ((Real.sqrt 3 - 1) * r + (3 - Real.sqrt 3)) ^ 2 - (r + 3) ^ 2 =
        4 + (20 * Real.sqrt 3 - 28) * (r - 1) + (19 - 10 * Real.sqrt 3) * (r - 1) ^ 2 := by
      ring_nf; rw [sq_sqrt3]; ring
    have h1 : 0 ≤ (20 * Real.sqrt 3 - 28) * (r - 1) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (19 - 10 * Real.sqrt 3) * (r - 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith [hp2_exact, h1, h2]
  -- Concavity of `z ↦ 4/5 + t z - z²` on `[mergeX t xlo xlo, mergeX t xhi xhi]`!
  set a := mergeX t xlo xlo
  set b := mergeX t xhi xhi
  set z := mergeX t x1 x2
  rcases eq_or_lt_of_le (le_trans hmid_lo hmid_hi) with heq | hlt
  · have hza : z = a := le_antisymm (by linarith) hmid_lo
    rw [hza]; linarith
  · set w := (z - a) / (b - a)
    have hw0 : 0 ≤ w := div_nonneg (by linarith) (by linarith)
    have hw1 : w ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hz_eq : z = (1 - w) * a + w * b := by
      dsimp [w]; field_simp [(show b - a ≠ 0 by linarith)]; ring
    have hconv : (1 - w) * (4 / 5 + t * a - a ^ 2) + w * (4 / 5 + t * b - b ^ 2) +
        w * (1 - w) * (b - a) ^ 2 = 4 / 5 + t * z - z ^ 2 := by rw [hz_eq]; ring
    have hnn1 : 0 ≤ (1 - w) * (4 / 5 + t * a - a ^ 2) := mul_nonneg (by linarith) (by linarith)
    have hnn2 : 0 ≤ w * (4 / 5 + t * b - b ^ 2) := mul_nonneg hw0 (by linarith)
    have hnn3 : 0 ≤ w * (1 - w) * (b - a) ^ 2 :=
      mul_nonneg (mul_nonneg hw0 (by linarith)) (sq_nonneg _)
    linarith

end CataloguedProofsAllD.ShiftedRGD3Kernels
