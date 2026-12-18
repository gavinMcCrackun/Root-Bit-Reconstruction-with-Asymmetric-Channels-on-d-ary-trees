/-
Copyright (c) 2026 Root Bit Estimation Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Root Bit Estimation Contributors
-/
import Foundation.DTreeModel
import Foundation.PostEdgeLadderAllD
import CurvedPhaseBoundary.BlackwellContinuityAllD
import CurvedPhaseBoundary.TricriticalCurvatureAllD
import CurvedPhaseBoundary.TricriticalPhase2AllD
import CurvedPhaseBoundary.TricriticalPhase1TrapAllD
import KSLine.ShiftedRGD4Chalkboard

/-!
# Exact Quaternary (`d = 4`) Continuity & Tricritical Quadratic Takeoff Curvature

Dedicated `d = 4` upper-curvature module pairing the zero-SOS balanced `2 × 2` chalkboard kernels
from `KSLine.ShiftedRGD4Chalkboard` with the unified all-`d` Phase-1 engine
(`TricriticalPhase1TrapAllD`) and Phase-2 absorber (`TricriticalPhase2AllD`):

1. **Part I — Quaternary Boundary Continuity at `q₄* = (3 - √3) / 12`:**
   - `continuousAt_pCritD_qStarD_d4`: immediate from `not_estimableD_ks_closed_segment_d4`.
2. **Part II — Off-KS Linear-Rescaling Perturbation & Balanced `2 × 2` Contraction (`d = 4`):**
   - Transfers `deltaI_le_zero`, `u11_step1_kernel_chalkboard`, `ineq_I_merge2`, and
     `u11_step2_p3_chalkboard` off the KS line (`t² > 2`, `4 θ² ≤ 1`) via `rescale_lambda_q1_qd`
     + `BoxLip` (keeping the exact zero-mean gauge `-4 √2 y³` unperturbed!).
   - Proves `rgLogPsiD4 (n + 1) - rgLogPsiD4 n ≤ -(1 / 4) M₂² + C₁ ε M₂ + 200 Δ`, invoking
     `phase1_trap_of_off_ks_step`.
3. **Part III — Flagship `d = 4` Exact Tricritical Quadratic Takeoff Curvature:**
   - `pCritD_tricritical_upper_asymptotic_d4` & `pCritD_tricritical_curvature_limit_d4`:
     `\lim_{q \uparrow q_4^*} (pCritD 4 q - pKS_D 4 q) / (qStarD 4 - q)^2 = 27 / 13`.
-/

namespace CataloguedProofsAllD.TricriticalUpperCurvatureD4

open scoped BigOperators Topology
open RootBitEstimationD
open CataloguedProofsAllD.CurvedWingDetachmentAllD
  (pKS_D qStarD pStarD pCritD sqrt_d_gt_one one_sub_inv_sqrt_d_pos sqrt3_bounds)
open CataloguedProofsAllD.BlackwellContinuityAllD
open CataloguedProofsAllD.PostEdgeLadderAllD
open CataloguedProofsAllD.TricriticalCurvatureAllD
open CataloguedProofsAllD.TricriticalPhase2AllD
open CataloguedProofsAllD.TricriticalPhase1TrapAllD
open CataloguedProofsAllD.ShiftedRGD4Chalkboard

/-! ### Part I: Resonant Integer Potential `rgPhiD4` & Continuity at `q₄*` -/

/-- Exact quaternary resonant potential `Φ₄(n) = 18 M₂ - 12 t M₃ + 12 M₄`. -/
noncomputable def rgPhiD4 (p q : ℝ) (n : ℕ) : ℝ :=
  18 * edgeM2 4 p q n - 12 * statT p q * edgeM3 4 p q n + 12 * edgeM4 4 p q n

/-- Exact quaternary Shifted-RG Lyapunov functional `log Ψ₄(n) = log M₂(n) + Φ₄(n)`. -/
noncomputable def rgLogPsiD4 (p q : ℝ) (n : ℕ) : ℝ :=
  Real.log (edgeM2 4 p q n) + rgPhiD4 p q n

/-- **Quaternary (`d = 4`) Boundary Continuity at `q₄* = (3 - √3) / 12`:** -/
theorem continuousAt_pCritD_qStarD_d4 : ContinuousAt (pCritD 4) (qStarD 4) :=
  continuousAt_pCritD_qStarD_of_ks_closed_segment (by omega) fun hp0 hq0 hpq hKS htri =>
    not_estimableD_ks_closed_segment_d4 hp0 hq0 hpq (by simpa using hKS) htri

/-! ### Part II: Off-KS Linear-Rescaling Perturbation of the Balanced `2 × 2` Kernels -/

private lemma boxLip_mergeX_d4 : BoxLip mergeX := by
  have h := boxLip_mul (boxLip_add (boxLip_add boxLip_x boxLip_y)
    (boxLip_mul (boxLip_mul boxLip_t boxLip_x) boxLip_y)) boxLip_inv_D
  change BoxLip (fun t x y => (x + y + t * x * y) / (1 + x * y))
  simpa only [div_eq_mul_inv] using h

private lemma abs_le_two_of_u11 {t z : ℝ} (ht0 : 0 ≤ t) (ht_hi : t ≤ 142 / 100)
    (hz : 0 ≤ 3 / 4 + t * z - z ^ 2) : |z| ≤ 2 := by
  rw [abs_le]; constructor <;> nlinarith

private lemma abs_le_two_of_q4_off {t x : ℝ} (ht0 : 0 ≤ t) (ht_hi : t ≤ 142 / 100)
    (hx : 0 ≤ 1 / 4 + t / 2 * x - x ^ 2) : |x| ≤ 2 := by
  rw [abs_le]; constructor <;> nlinarith

private def OffKSBoundsD4 (L_I L_S1 L_I2 L_S2 : ℝ) : Prop :=
  (∀ t x y : ℝ, Real.sqrt 2 ≤ t → t ≤ 142 / 100 →
    0 ≤ 1 / 4 + t / 2 * x - x ^ 2 → 0 ≤ 1 / 4 + t / 2 * y - y ^ 2 →
    deltaI t x y ≤ L_I * (t ^ 2 - 2) ∧
    -(3 / 2 : ℝ) * (x ^ 4 + y ^ 4) +
      x ^ 2 * y ^ 2 * (9 * kernQ2 t x y - 5 * t * kernQ3 t x y +
        (7 / 2 : ℝ) * kernQ4 t x y + 2 * deltaI t x y) +
      x * (-4 * Real.sqrt 2 * y ^ 3) + y * (-4 * Real.sqrt 2 * x ^ 3) ≤
      (-(1 / 2 : ℝ) + L_S1 * (t ^ 2 - 2)) * (x ^ 2 * y ^ 2)) ∧
  (∀ t x1 x2 x3 x4 : ℝ, Real.sqrt 2 ≤ t → t ≤ 142 / 100 →
    0 ≤ 1 / 4 + t / 2 * x1 - x1 ^ 2 → 0 ≤ 1 / 4 + t / 2 * x2 - x2 ^ 2 →
    0 ≤ 1 / 4 + t / 2 * x3 - x3 ^ 2 → 0 ≤ 1 / 4 + t / 2 * x4 - x4 ^ 2 →
    let xt1 := mergeX t x1 x2
    let xt2 := mergeX t x3 x4
    kernQ2 t xt1 xt2 ≤ -2 * t * (xt1 + xt2) + 2 * (xt1 ^ 2 + xt2 ^ 2) + L_I2 * (t ^ 2 - 2) ∧
    (18 / 4 : ℝ) * kernQ2 t xt1 xt2 - (3 / 2 : ℝ) * t * kernQ3 t xt1 xt2 +
      (12 / 16 : ℝ) * kernQ4 t xt1 xt2 ≤ L_S2 * (t ^ 2 - 2))

set_option maxHeartbeats 600000 in
/-- Off-KS perturbation transfer of all 4 quaternary chalkboard kernels (`t ∈ [√2, 1.42]`). -/
private lemma exists_off_ks_kernel_lip_d4 :
    ∃ L_I ≥ (1 : ℝ), ∃ L_S1 ≥ (1 : ℝ), ∃ L_I2 ≥ (1 : ℝ), ∃ L_S2 ≥ (1 : ℝ),
      OffKSBoundsD4 L_I L_S1 L_I2 L_S2 := by
  obtain ⟨LQ2, hLQ2, LQ3, hLQ3, LQ4, hLQ4, MQ3, hMQ3, hLip⟩ := exists_kernQ234_boxLip
  rcases boxLip_mergeX_d4 with ⟨_, ⟨Lmx, hLmx, hLipMx⟩⟩
  have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2_le142 : Real.sqrt 2 ≤ 142 / 100 := by nlinarith only [h2_sq, Real.sqrt_nonneg 2]
  have h2_le2 : Real.sqrt 2 ≤ 2 := by linarith
  have h4_eq : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  set Dmx := 20 * Lmx + 1
  set L_I := 10 * LQ2 + 40 + 1
  set L_S1 := 10 * (11 * LQ2 + 10 * LQ3 + 4 * LQ4) + 5 * MQ3 + 80 + 1
  set L_I2 := Dmx * LQ2 + 240 * Lmx + 8 + 1
  set L_S2 := Dmx * (5 * LQ2 + 4 * LQ3 + LQ4) + 2 * MQ3 + 1
  have hDmx_pos : 0 ≤ Dmx := by dsimp [Dmx]; positivity
  refine ⟨L_I, by dsimp [L_I]; linarith,
    L_S1, by have : 0 ≤ 10 * (11 * LQ2 + 10 * LQ3 + 4 * LQ4) + 5 * MQ3 + 80 := by positivity
             dsimp [L_S1]; linarith,
    L_I2, by have : 0 ≤ Dmx * LQ2 + 240 * Lmx + 8 := by positivity
             dsimp [L_I2]; linarith,
    L_S2, by have : 0 ≤ Dmx * (5 * LQ2 + 4 * LQ3 + LQ4) + 2 * MQ3 := by positivity
             dsimp [L_S2]; linarith, ?_, ?_⟩
  · intro t x y ht_lo ht_hi hqx hqy
    have ht0 : 0 ≤ t := le_trans (Real.sqrt_nonneg 2) ht_lo
    have ht_le2 : t ≤ 2 := by linarith
    have hε0 : 0 ≤ t ^ 2 - 2 := by nlinarith only [ht_lo, h2_sq, Real.sqrt_nonneg 2]
    have hx : |x| ≤ 2 := abs_le_two_of_q4_off ht0 ht_hi hqx
    have hy : |y| ≤ 2 := abs_le_two_of_q4_off ht0 ht_hi hqy
    have hD : (1 / 4 : ℝ) ≤ 1 + x * y := by
      have h := mergeD_ge_three_fourths_of_q4 hqx hqy; unfold mergeD at h; linarith
    have ⟨_, _, _, _, hqd_lam⟩ := rescale_lambda_q1_qd ht_lo ht_le2
    have ⟨hlp, hl1, h1ml, hx', hy', hD', ht_d, hdist⟩ := rescale_box_lip_dist ht_lo ht_le2 hx hy hD
    set lam := r0Tri / ((t + Real.sqrt (t ^ 2 + 4)) / 2)
    have hqx' : 0 ≤ 1 / 4 + Real.sqrt 2 / 2 * (lam * x) - (lam * x) ^ 2 := by
      have h := hqd_lam 4 (by norm_num) x (by rw [h4_eq]; linarith [hqx]); rw [h4_eq] at h; linarith
    have hqy' : 0 ≤ 1 / 4 + Real.sqrt 2 / 2 * (lam * y) - (lam * y) ^ 2 := by
      have h := hqd_lam 4 (by norm_num) y (by rw [h4_eq]; linarith [hqy]); rw [h4_eq] at h; linarith
    have ⟨hL2', hL3', hL4', hB3'⟩ := hLip ht_lo ht_le2 hx hx' hy hy' hD hD' hdist
    constructor
    · have hI0 := deltaI_le_zero (by rw [h2_sq]) (by linarith : 0 < 1 + (lam * x) * (lam * y))
        (pre_quad_of_q4 (Real.sqrt_nonneg 2) (by rw [h2_sq]) hqx')
        (pre_quad_of_q4 (Real.sqrt_nonneg 2) (by rw [h2_sq]) hqy')
      have hT := kernQ2_off_ks_transfer (cx := 2) (cy := 2) ht_lo (by norm_num) (by norm_num)
        hx hy hlp hl1 h1ml ht_d hL2' (by unfold deltaI at hI0; linarith)
      unfold deltaI; dsimp [L_I]; linarith
    · have hS1_0 := u11_step1_kernel_chalkboard (Real.sqrt_nonneg 2) (by rw [h2_sq]) hqx' hqy'
      set B0 := 9 * kernQ2 (Real.sqrt 2) (lam * x) (lam * y) -
        5 * Real.sqrt 2 * kernQ3 (Real.sqrt 2) (lam * x) (lam * y) +
        (7 / 2 : ℝ) * kernQ4 (Real.sqrt 2) (lam * x) (lam * y) +
        2 * deltaI (Real.sqrt 2) (lam * x) (lam * y)
      have hS1_scaled : -(3 / 2 : ℝ) * (x ^ 4 + y ^ 4) + x ^ 2 * y ^ 2 * B0 +
          x * (-4 * Real.sqrt 2 * y ^ 3) + y * (-4 * Real.sqrt 2 * x ^ 3) ≤
          -(1 / 2 : ℝ) * x ^ 2 * y ^ 2 := by
        rw [show -(3 / 2 : ℝ) * ((lam * x) ^ 4 + (lam * y) ^ 4) +
              (lam * x) ^ 2 * (lam * y) ^ 2 * B0 +
              (lam * x) * (-4 * Real.sqrt 2 * (lam * y) ^ 3) +
              (lam * y) * (-4 * Real.sqrt 2 * (lam * x) ^ 3) =
            lam ^ 4 * (-(3 / 2 : ℝ) * (x ^ 4 + y ^ 4) + x ^ 2 * y ^ 2 * B0 +
              x * (-4 * Real.sqrt 2 * y ^ 3) + y * (-4 * Real.sqrt 2 * x ^ 3)) by ring,
          show -(1 / 2 : ℝ) * (lam * x) ^ 2 * (lam * y) ^ 2 =
            lam ^ 4 * (-(1 / 2 : ℝ) * x ^ 2 * y ^ 2) by ring] at hS1_0
        exact le_of_mul_le_mul_left hS1_0 (pow_pos hlp 4)
      have hlin := kernQ234_lincomb_diff_le (c2 := 11) (c3 := 5) (c4 := 7 / 2)
        (M2 := 11) (M3 := 5) (M4 := 4) (by norm_num) (by norm_num) le_rfl (by norm_num)
        ht_lo ht_le2 ht_d hL2' hL3' hL4' hB3'
      have hxy_diff := rescale_lin_xy_diff ht_lo hx hy hl1 h1ml ht_d
      have hsq_nonpos : -4 * (x ^ 2 + y ^ 2) + 4 * ((lam * x) ^ 2 + (lam * y) ^ 2) ≤ 0 := by
        have hlam2 : lam ^ 2 ≤ 1 := pow_le_one₀ hlp.le hl1
        have h1 : (lam * x) ^ 2 ≤ x ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg x]
        have h2 : (lam * y) ^ 2 ≤ y ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg y]
        linarith
      have hB_diff : (9 * kernQ2 t x y - 5 * t * kernQ3 t x y + (7 / 2 : ℝ) * kernQ4 t x y +
          2 * deltaI t x y) - B0 ≤ L_S1 * (t ^ 2 - 2) := by
        have hid : (9 * kernQ2 t x y - 5 * t * kernQ3 t x y + (7 / 2 : ℝ) * kernQ4 t x y +
              2 * deltaI t x y) - B0 =
            ((11 * kernQ2 t x y - 5 * t * kernQ3 t x y + (7 / 2 : ℝ) * kernQ4 t x y) -
              (11 * kernQ2 (Real.sqrt 2) (lam * x) (lam * y) -
                5 * Real.sqrt 2 * kernQ3 (Real.sqrt 2) (lam * x) (lam * y) +
                (7 / 2 : ℝ) * kernQ4 (Real.sqrt 2) (lam * x) (lam * y))) +
            2 * (2 * t * (x + y) - 2 * Real.sqrt 2 * (lam * x + lam * y)) +
            (-4 * (x ^ 2 + y ^ 2) + 4 * ((lam * x) ^ 2 + (lam * y) ^ 2)) := by
          dsimp [B0]; unfold deltaI; ring
        dsimp [L_S1]
        linarith [hid, hlin, hxy_diff, hsq_nonpos, hε0,
          show (11 * LQ2 + 2 * 5 * LQ3 + 4 * LQ4) * (10 * (t ^ 2 - 2)) + 5 * MQ3 * (t ^ 2 - 2) +
              2 * (40 * (t ^ 2 - 2)) + (t ^ 2 - 2) =
            (10 * (11 * LQ2 + 10 * LQ3 + 4 * LQ4) + 5 * MQ3 + 80 + 1) * (t ^ 2 - 2) by ring]
      have hmul := mul_le_mul_of_nonneg_left hB_diff (show 0 ≤ x ^ 2 * y ^ 2 by positivity)
      linarith [hS1_scaled, hmul]
  · intro t x1 x2 x3 x4 ht_lo ht_hi hq1 hq2 hq3 hq4 xt1 xt2
    have ht0 : 0 ≤ t := le_trans (Real.sqrt_nonneg 2) ht_lo
    have ht_le2 : t ≤ 2 := by linarith
    have hε0 : 0 ≤ t ^ 2 - 2 := by nlinarith only [ht_lo, h2_sq, Real.sqrt_nonneg 2]
    have hx1 : |x1| ≤ 2 := abs_le_two_of_q4_off ht0 ht_hi hq1
    have hx2 : |x2| ≤ 2 := abs_le_two_of_q4_off ht0 ht_hi hq2
    have hx3 : |x3| ≤ 2 := abs_le_two_of_q4_off ht0 ht_hi hq3
    have hx4 : |x4| ≤ 2 := abs_le_two_of_q4_off ht0 ht_hi hq4
    have hD12 : (1 / 4 : ℝ) ≤ 1 + x1 * x2 := by
      have h := mergeD_ge_three_fourths_of_q4 hq1 hq2; unfold mergeD at h; linarith
    have hD34 : (1 / 4 : ℝ) ≤ 1 + x3 * x4 := by
      have h := mergeD_ge_three_fourths_of_q4 hq3 hq4; unfold mergeD at h; linarith
    have ⟨_, _, _, _, hqd_lam⟩ := rescale_lambda_q1_qd ht_lo ht_le2
    have ⟨_, _, _, hx1', hx2', hD12', ht_d, hdist12⟩ :=
      rescale_box_lip_dist ht_lo ht_le2 hx1 hx2 hD12
    have ⟨_, _, _, hx3', hx4', hD34', _, hdist34⟩ :=
      rescale_box_lip_dist ht_lo ht_le2 hx3 hx4 hD34
    set lam := r0Tri / ((t + Real.sqrt (t ^ 2 + 4)) / 2)
    have hq_lam : ∀ z, 0 ≤ 1 / 4 + t / 2 * z - z ^ 2 →
        0 ≤ 1 / 4 + Real.sqrt 2 / 2 * (lam * z) - (lam * z) ^ 2 := fun z hz => by
      have h := hqd_lam 4 (by norm_num) z (by rw [h4_eq]; linarith [hz]); rw [h4_eq] at h; linarith
    set xt1' := mergeX (Real.sqrt 2) (lam * x1) (lam * x2)
    set xt2' := mergeX (Real.sqrt 2) (lam * x3) (lam * x4)
    have hu1 : 0 ≤ 3 / 4 + t * xt1 - xt1 ^ 2 := mergeX_support_u11_of_q4 ht0 hq1 hq2
    have hu2 : 0 ≤ 3 / 4 + t * xt2 - xt2 ^ 2 := mergeX_support_u11_of_q4 ht0 hq3 hq4
    have hu1' : 0 ≤ 3 / 4 + Real.sqrt 2 * xt1' - xt1' ^ 2 :=
      mergeX_support_u11_of_q4 (Real.sqrt_nonneg 2) (hq_lam x1 hq1) (hq_lam x2 hq2)
    have hu2' : 0 ≤ 3 / 4 + Real.sqrt 2 * xt2' - xt2' ^ 2 :=
      mergeX_support_u11_of_q4 (Real.sqrt_nonneg 2) (hq_lam x3 hq3) (hq_lam x4 hq4)
    have hxt1 : |xt1| ≤ 2 := abs_le_two_of_u11 ht0 ht_hi hu1
    have hxt2 : |xt2| ≤ 2 := abs_le_two_of_u11 ht0 ht_hi hu2
    have hxt1' : |xt1'| ≤ 2 := abs_le_two_of_u11 (Real.sqrt_nonneg 2) h2_le142 hu1'
    have hxt2' : |xt2'| ≤ 2 := abs_le_two_of_u11 (Real.sqrt_nonneg 2) h2_le142 hu2'
    have hDm : (1 / 4 : ℝ) ≤ 1 + xt1 * xt2 := by
      have h := mergeD_ge_one_fourth_of_u11 hu1 hu2; unfold mergeD at h; exact h
    have hDm' : (1 / 4 : ℝ) ≤ 1 + xt1' * xt2' := by
      have h := mergeD_ge_one_fourth_of_u11 hu1' hu2'; unfold mergeD at h; exact h
    have hd1 : |xt1 - xt1'| ≤ 10 * Lmx * (t ^ 2 - 2) :=
      ((hLipMx _ _ _ _ _ _ ht0 ht_le2 (Real.sqrt_nonneg 2) h2_le2 hx1 hx1' hx2 hx2' hD12 hD12').trans
        (mul_le_mul_of_nonneg_left hdist12 hLmx)).trans_eq (by ring)
    have hd2 : |xt2 - xt2'| ≤ 10 * Lmx * (t ^ 2 - 2) :=
      ((hLipMx _ _ _ _ _ _ ht0 ht_le2 (Real.sqrt_nonneg 2) h2_le2 hx3 hx3' hx4 hx4' hD34 hD34').trans
        (mul_le_mul_of_nonneg_left hdist34 hLmx)).trans_eq (by ring)
    have hdist_m : |t - Real.sqrt 2| + |xt1 - xt1'| + |xt2 - xt2'| ≤ Dmx * (t ^ 2 - 2) := by
      dsimp [Dmx]; linarith [ht_d, hd1, hd2,
        show (20 * Lmx + 1) * (t ^ 2 - 2) = 10 * Lmx * (t ^ 2 - 2) + 10 * Lmx * (t ^ 2 - 2) +
          (t ^ 2 - 2) by ring]
    have ⟨hL2', hL3', hL4', hB3'⟩ := hLip ht_lo ht_le2 hxt1 hxt1' hxt2 hxt2' hDm hDm' hdist_m
    constructor
    · have hI0 := ineq_I_merge2 (by rw [h2_sq]) (by linarith : 0 < 1 + xt1' * xt2')
        (by linarith [hu1']) (by linarith [hu2'])
      have hlin : |2 * t * (xt1 + xt2) - 2 * Real.sqrt 2 * (xt1' + xt2')| ≤
          (80 * Lmx + 8) * (t ^ 2 - 2) := by
        rw [show 2 * t * (xt1 + xt2) - 2 * Real.sqrt 2 * (xt1' + xt2') =
          2 * (t - Real.sqrt 2) * (xt1 + xt2) +
          2 * Real.sqrt 2 * ((xt1 - xt1') + (xt2 - xt2')) by ring]
        have ha : |2 * (t - Real.sqrt 2) * (xt1 + xt2)| ≤ 8 * (t ^ 2 - 2) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
          have hsum : |xt1 + xt2| ≤ 4 := (abs_add_le xt1 xt2).trans (by linarith)
          linarith [mul_le_mul ht_d hsum (abs_nonneg _) hε0]
        have hb : |2 * Real.sqrt 2 * ((xt1 - xt1') + (xt2 - xt2'))| ≤
            80 * Lmx * (t ^ 2 - 2) := by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt 2)]
          have hsum : |(xt1 - xt1') + (xt2 - xt2')| ≤ 20 * Lmx * (t ^ 2 - 2) :=
            (abs_add_le _ _).trans (by linarith [hd1, hd2])
          exact (mul_le_mul (show 2 * Real.sqrt 2 ≤ 4 by linarith) hsum (abs_nonneg _)
            (by norm_num)).trans_eq (by ring)
        linarith [abs_add_le (2 * (t - Real.sqrt 2) * (xt1 + xt2))
            (2 * Real.sqrt 2 * ((xt1 - xt1') + (xt2 - xt2'))), ha, hb]
      have hsq : |2 * (xt1' ^ 2 + xt2' ^ 2) - 2 * (xt1 ^ 2 + xt2 ^ 2)| ≤
          160 * Lmx * (t ^ 2 - 2) := by
        rw [show 2 * (xt1' ^ 2 + xt2' ^ 2) - 2 * (xt1 ^ 2 + xt2 ^ 2) =
          -2 * (xt1' + xt1) * (xt1 - xt1') + -2 * (xt2' + xt2) * (xt2 - xt2') by ring]
        have h1 : |-2 * (xt1' + xt1) * (xt1 - xt1')| ≤ 80 * Lmx * (t ^ 2 - 2) := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
          have hs : |xt1' + xt1| ≤ 4 := (abs_add_le xt1' xt1).trans (by linarith)
          linarith [mul_le_mul hs hd1 (abs_nonneg _) (by norm_num)]
        have h2 : |-2 * (xt2' + xt2) * (xt2 - xt2')| ≤ 80 * Lmx * (t ^ 2 - 2) := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
          have hs : |xt2' + xt2| ≤ 4 := (abs_add_le xt2' xt2).trans (by linarith)
          linarith [mul_le_mul hs hd2 (abs_nonneg _) (by norm_num)]
        linarith [abs_add_le (-2 * (xt1' + xt1) * (xt1 - xt1'))
            (-2 * (xt2' + xt2) * (xt2 - xt2')), h1, h2]
      dsimp [L_I2]
      linarith [hI0, (abs_le.mp hL2').2, (abs_le.mp hlin).2, (abs_le.mp hsq).2, hε0,
        show (Dmx * LQ2 + 240 * Lmx + 8 + 1) * (t ^ 2 - 2) =
          LQ2 * (Dmx * (t ^ 2 - 2)) + (80 * Lmx + 8) * (t ^ 2 - 2) +
          160 * Lmx * (t ^ 2 - 2) + (t ^ 2 - 2) by ring]
    · have hS2 := (u11_step2_p3_chalkboard (Real.sqrt_nonneg 2) (by rw [h2_sq]) hu1' hu2').2
      have hdiff := kernQ234_lincomb_diff_le (c2 := 18 / 4) (c3 := 3 / 2) (c4 := 12 / 16)
        (M2 := 5) (M3 := 2) (M4 := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ht_lo ht_le2 ht_d hL2' hL3' hL4' hB3'
      dsimp [L_S2]
      linarith [hS2, hdiff, hε0,
        show (5 * LQ2 + 2 * 2 * LQ3 + 1 * LQ4) * (Dmx * (t ^ 2 - 2)) + 2 * MQ3 * (t ^ 2 - 2) +
            (t ^ 2 - 2) =
          (Dmx * (5 * LQ2 + 4 * LQ3 + LQ4) + 2 * MQ3 + 1) * (t ^ 2 - 2) by ring]

set_option maxHeartbeats 1200000 in
/-- **Off-KS One-Step Quaternary `rgLogPsiD4` Contraction (`d = 4`):**
`rgLogPsiD4 (n + 1) - rgLogPsiD4 n ≤ -(1 / 4) M₂² + C₁ ε M₂ + 200 Δ`! -/
private lemma rgLogPsiD4_step_off_ks {p q C2 L_I L_S1 L_I2 L_S2 : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hks_hi : (4 : ℝ) * (1 - p - q) ^ 2 ≤ 1)
    (ht_lo : Real.sqrt 2 ≤ statT p q)
    (hε_le : statT p q ^ 2 - 2 ≤ min (1 / 100) (1 / (4 * L_S1)))
    (hC2 : 1 ≤ C2) (hLI : 1 ≤ L_I) (hLS1 : 1 ≤ L_S1) (hLI2 : 1 ≤ L_I2) (hLS2 : 1 ≤ L_S2)
    (hK2 : ∀ t x y : ℝ, 0 ≤ t → t ≤ 2 → |x| ≤ 2 → |y| ≤ 2 → (1 / 4 : ℝ) ≤ 1 + x * y →
      |kernQ2 t x y| ≤ C2) (hOff : OffKSBoundsD4 L_I L_S1 L_I2 L_S2)
    (n : ℕ) (hM2_pos : 0 < edgeM2 4 p q n) (hM2'_pos : 0 < edgeM2 4 p q (n + 1)) :
    let ε := statT p q ^ 2 - 2
    let Δ := 1 - (4 : ℝ) * (1 - p - q) ^ 2
    let C₁ := L_I + 2 * L_I2 * C2 + 12 * L_S2 * C2
    rgLogPsiD4 p q (n + 1) - rgLogPsiD4 p q n ≤
      -(1 / 4 : ℝ) * edgeM2 4 p q n ^ 2 + C₁ * ε * edgeM2 4 p q n + 200 * Δ := by
  intro ε Δ C₁
  rcases hOff with ⟨h1_off, h2_off⟩
  have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h4_eq : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  set t := statT p q; set θ := 1 - p - q
  set M := edgeM2 4 p q n; set M3 := edgeM3 4 p q n; set M4 := edgeM4 4 p q n
  have hθ_pos : 0 < θ := by dsimp [θ]; linarith
  have ht0 : 0 ≤ t := le_trans (Real.sqrt_nonneg 2) ht_lo
  have hε0 : 0 ≤ ε := by dsimp [ε, t]; nlinarith only [ht_lo, h2_sq, Real.sqrt_nonneg 2]
  have hε_100 : ε ≤ 1 / 100 := hε_le.trans (min_le_left _ _)
  have hε_ls1 : L_S1 * ε ≤ 1 / 4 := by
    have h1 := hε_le.trans (min_le_right _ _); rw [le_div_iff₀ (by positivity)] at h1; linarith
  have ht_hi : t ≤ 142 / 100 := by dsimp [ε, t] at hε_100; nlinarith [ht0]
  have ht_le2 : t ≤ 2 := by linarith
  have hΔ_nn : 0 ≤ Δ := by dsimp [Δ, θ]; linarith
  have h2θ_le1 : 2 * θ ≤ 1 := by nlinarith only [hks_hi, hθ_pos]
  have hM_le : M ≤ 1 / 4 := by
    have h := edgeM2_le_inv_d_off_ks (d := 4) (by omega) hp0 hq0 hpq (by simpa using hks_hi) n
    norm_num at h; exact h
  have hq4 : ∀ s : DTree 4 n, 0 ≤ 1 / 4 + t / 2 * edgeX 4 p q n s - edgeX 4 p q n s ^ 2 := fun s => by
    have h := edgeX_support_qd_off_ks (d := 4) (by omega) hp0 hq0 hpq (by simpa using hks_hi) n s
    rw [h4_eq] at h; norm_num at h ⊢; linarith
  let μ := edgeMu 4 p q n; let x := edgeX 4 p q n
  let μt : DTree 4 n × DTree 4 n → ℝ := fun a => midMu p q n a.1 a.2
  let xt : DTree 4 n × DTree 4 n → ℝ := fun a => midX p q n a.1 a.2
  have hμ_pos : ∀ s, 0 < μ s := fun s => edgeMu_pos (d := 4) hp0 hq0 hpq n s
  have hμ1 : ∑ s : DTree 4 n, μ s = 1 := sum_edgeMu (d := 4) hp0 hq0 n
  have hμ0 : ∑ s : DTree 4 n, μ s * x s = 0 := sum_edgeMu_mul_edgeX (d := 4) hp0 hq0 hpq n
  have hμt_pos : ∀ a, 0 < μt a := fun a => midMu_pos hp0 hq0 hpq n a.1 a.2
  have hμt1 : ∑ a : DTree 4 n × DTree 4 n, μt a = 1 := by
    rw [Fintype.sum_prod_type]; exact sum_midMu hp0 hq0 hpq n
  have hμt0 : ∑ a : DTree 4 n × DTree 4 n, μt a * xt a = 0 := by
    rw [Fintype.sum_prod_type]; exact sum_midMu_mul_midX_general hp0 hq0 hpq n
  have hu11 : ∀ a : DTree 4 n × DTree 4 n, 0 ≤ 3 / 4 + t * xt a - xt a ^ 2 := fun a =>
    mergeX_support_u11_of_q4 ht0 (hq4 a.1) (hq4 a.2)
  have hD1_ne : ∀ a b : DTree 4 n, 1 + x a * x b ≠ 0 := fun a b => by
    have h := mergeD_ge_three_fourths_of_q4 (hq4 a) (hq4 b); unfold mergeD at h; linarith
  have hD2_ne : ∀ a b : DTree 4 n × DTree 4 n, 1 + xt a * xt b ≠ 0 := fun a b => by
    have h := mergeD_ge_one_fourth_of_u11 (hu11 a) (hu11 b); unfold mergeD at h; linarith
  set Mt2 := ∑ a : DTree 4 n × DTree 4 n, μt a * xt a ^ 2
  set Mt3 := ∑ a : DTree 4 n × DTree 4 n, μt a * xt a ^ 3
  set Mt4 := ∑ a : DTree 4 n × DTree 4 n, μt a * xt a ^ 4
  have hMt2_ge_M : M ≤ Mt2 := by
    have h := midM2_ge_edgeM2_general hp0 hq0 hpq n
    dsimp [Mt2, μt, xt]; rw [Fintype.sum_prod_type]; exact h
  have hMt2_pos : 0 < Mt2 := lt_of_lt_of_le hM2_pos hMt2_ge_M
  have hMt2_le4 : Mt2 ≤ 4 := by
    calc Mt2 ≤ ∑ a : DTree 4 n × DTree 4 n, μt a * 4 := Finset.sum_le_sum fun a _ => by
          have ha := abs_le_two_of_u11 ht0 ht_hi (hu11 a)
          have hsq : xt a ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (xt a)]
          exact mul_le_mul_of_nonneg_left hsq (hμt_pos a).le
      _ = 4 := by rw [← Finset.sum_mul, hμt1, one_mul]
  set D1_2 := ∑ a : DTree 4 n, ∑ b : DTree 4 n, μ a * μ b * (x a ^ 2 * x b ^ 2 * kernQ2 t (x a) (x b))
  set D1_3 := ∑ a : DTree 4 n, ∑ b : DTree 4 n, μ a * μ b * (x a ^ 2 * x b ^ 2 * kernQ3 t (x a) (x b))
  set D1_4 := ∑ a : DTree 4 n, ∑ b : DTree 4 n, μ a * μ b * (x a ^ 2 * x b ^ 2 * kernQ4 t (x a) (x b))
  set ΔI := ∑ a : DTree 4 n, ∑ b : DTree 4 n, μ a * μ b * (x a ^ 2 * x b ^ 2 * deltaI t (x a) (x b))
  set D2_2 := ∑ p1 : DTree 4 n × DTree 4 n, ∑ p2 : DTree 4 n × DTree 4 n,
    μt p1 * μt p2 * (xt p1 ^ 2 * xt p2 ^ 2 * kernQ2 t (xt p1) (xt p2))
  set D2_3 := ∑ p1 : DTree 4 n × DTree 4 n, ∑ p2 : DTree 4 n × DTree 4 n,
    μt p1 * μt p2 * (xt p1 ^ 2 * xt p2 ^ 2 * kernQ3 t (xt p1) (xt p2))
  set D2_4 := ∑ p1 : DTree 4 n × DTree 4 n, ∑ p2 : DTree 4 n × DTree 4 n,
    μt p1 * μt p2 * (xt p1 ^ 2 * xt p2 ^ 2 * kernQ4 t (xt p1) (xt p2))
  set balM2 := (1 / 4 : ℝ) * ∑ p1, ∑ p2,
    μt p1 * μt p2 * mergeD (xt p1) (xt p2) * mergeX t (xt p1) (xt p2) ^ 2
  set balM3 := (1 / 8 : ℝ) * ∑ p1, ∑ p2,
    μt p1 * μt p2 * mergeD (xt p1) (xt p2) * mergeX t (xt p1) (xt p2) ^ 3
  set balM4 := (1 / 16 : ℝ) * ∑ p1, ∑ p2,
    μt p1 * μt p2 * mergeD (xt p1) (xt p2) * mergeX t (xt p1) (xt p2) ^ 4
  have hM2_succ_eq : edgeM2 4 p q (n + 1) = (4 * θ ^ 2) * balM2 := by
    dsimp [balM2]; unfold edgeM2 edgePhiX
    rw [sum_dTree4_succ, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p2 _ => ?_
    rw [edgeMu_succ_eq_bal2x2 hp0 hq0 hpq n p1.1 p1.2 p2.1 p2.2,
      edgeX_succ_eq_bal2x2_general hp0 hq0 hpq n p1.1 p1.2 p2.1 p2.2]
    dsimp [μt, xt, t, θ]; ring
  have hM3_succ_eq : edgeM3 4 p q (n + 1) = (2 * θ) ^ 3 * balM3 := by
    dsimp [balM3]; unfold edgeM3 edgePhiX
    rw [sum_dTree4_succ, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p2 _ => ?_
    rw [edgeMu_succ_eq_bal2x2 hp0 hq0 hpq n p1.1 p1.2 p2.1 p2.2,
      edgeX_succ_eq_bal2x2_general hp0 hq0 hpq n p1.1 p1.2 p2.1 p2.2]
    dsimp [μt, xt, t, θ]; ring
  have hM4_succ_eq : edgeM4 4 p q (n + 1) = (4 * θ ^ 2) ^ 2 * balM4 := by
    dsimp [balM4]; unfold edgeM4 edgePhiX
    rw [sum_dTree4_succ, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p2 _ => ?_
    rw [edgeMu_succ_eq_bal2x2 hp0 hq0 hpq n p1.1 p1.2 p2.1 p2.2,
      edgeX_succ_eq_bal2x2_general hp0 hq0 hpq n p1.1 p1.2 p2.1 p2.2]
    dsimp [μt, xt, t, θ]; ring
  have hbalM2_pos : 0 < balM2 := by
    by_contra hle; push Not at hle
    have : (4 * θ ^ 2) * balM2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    linarith [hM2_succ_eq, hM2'_pos]
  have hbalM4_nn : 0 ≤ balM4 := by
    dsimp [balM4]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun p1 _ => Finset.sum_nonneg fun p2 _ => ?_)
    have hD : 0 ≤ mergeD (xt p1) (xt p2) := by
      have := mergeD_ge_one_fourth_of_u11 (hu11 p1) (hu11 p2); linarith
    have := hμt_pos p1; have := hμt_pos p2; positivity
  have hbalM3_abs : |balM3| ≤ 4 := by
    have hsum_w : ∑ p1 : DTree 4 n × DTree 4 n, ∑ p2 : DTree 4 n × DTree 4 n,
        μt p1 * μt p2 * mergeD (xt p1) (xt p2) = 1 := by
      rw [← sum_edgeMu (d := 4) hp0 hq0 (n + 1), sum_dTree4_succ]
      refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
      exact (edgeMu_succ_eq_bal2x2 hp0 hq0 hpq n p1.1 p1.2 p2.1 p2.2).symm
    have hmx_le3 : ∀ p1 p2 : DTree 4 n × DTree 4 n, |mergeX t (xt p1) (xt p2)| ≤ 3 := fun p1 p2 => by
      have hq := mergeX_quad_eq (t := t) (hD2_ne p1 p2)
      have hnn : 0 ≤ 1 + t * mergeX t (xt p1) (xt p2) - mergeX t (xt p1) (xt p2) ^ 2 := by
        rw [hq]; exact div_nonneg (mul_nonneg (by linarith [hu11 p1]) (by linarith [hu11 p2]))
          (sq_nonneg _)
      rw [abs_le]; constructor <;> nlinarith
    have habs_sum : |∑ p1, ∑ p2, μt p1 * μt p2 * mergeD (xt p1) (xt p2) *
        mergeX t (xt p1) (xt p2) ^ 3| ≤ 27 := by
      calc _ ≤ ∑ p1, |∑ p2, μt p1 * μt p2 * mergeD (xt p1) (xt p2) *
              mergeX t (xt p1) (xt p2) ^ 3| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p1, ∑ p2, |μt p1 * μt p2 * mergeD (xt p1) (xt p2) *
              mergeX t (xt p1) (xt p2) ^ 3| :=
            Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p1, ∑ p2, (μt p1 * μt p2 * mergeD (xt p1) (xt p2)) * 27 :=
            Finset.sum_le_sum fun p1 _ => Finset.sum_le_sum fun p2 _ => by
              have hD_nn : 0 ≤ mergeD (xt p1) (xt p2) := by
                have := mergeD_ge_one_fourth_of_u11 (hu11 p1) (hu11 p2); linarith
              have hw_nn : 0 ≤ μt p1 * μt p2 * mergeD (xt p1) (xt p2) :=
                mul_nonneg (mul_nonneg (hμt_pos p1).le (hμt_pos p2).le) hD_nn
              rw [abs_mul, abs_of_nonneg hw_nn, abs_pow]
              have h3 : |mergeX t (xt p1) (xt p2)| ^ 3 ≤ 3 ^ 3 :=
                pow_le_pow_left₀ (abs_nonneg _) (hmx_le3 p1 p2) 3
              exact mul_le_mul_of_nonneg_left (by linarith) hw_nn
        _ = 27 := by simp_rw [← Finset.sum_mul, hsum_w]; norm_num
    dsimp [balM3]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
  have hproxy_gap : rgLogPsiD4 p q (n + 1) ≤
      Real.log balM2 + (18 * balM2 - 12 * t * balM3 + 12 * balM4) + 200 * Δ := by
    have hlog_le : Real.log (edgeM2 4 p q (n + 1)) ≤ Real.log balM2 :=
      Real.log_le_log hM2'_pos (by rw [hM2_succ_eq]; nlinarith only [hks_hi, hbalM2_pos])
    have h18_le : 18 * edgeM2 4 p q (n + 1) ≤ 18 * balM2 := by
      rw [hM2_succ_eq]; nlinarith only [hks_hi, hbalM2_pos]
    have h12_le : 12 * edgeM4 4 p q (n + 1) ≤ 12 * balM4 := by
      have h4θ_le1 : 4 * θ ^ 2 ≤ 1 := hks_hi
      have hsq : (4 * θ ^ 2) ^ 2 ≤ 1 := by nlinarith only [h4θ_le1, sq_nonneg θ]
      rw [hM4_succ_eq]; nlinarith only [hsq, hbalM4_nn]
    have h1m3 : 1 - (2 * θ) ^ 3 ≤ 2 * Δ := by
      have h1 : (2 * θ) ^ 4 ≤ (2 * θ) ^ 3 := by
        rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) h2θ_le1
      have h2 : 1 - (2 * θ) ^ 4 = Δ * (1 + 4 * θ ^ 2) := by dsimp [Δ, θ]; ring
      nlinarith only [h1, h2, hΔ_nn, hks_hi]
    have h1m3_nn : 0 ≤ 1 - (2 * θ) ^ 3 :=
      sub_nonneg.mpr (pow_le_one₀ (by positivity) h2θ_le1)
    have h3_gap : -12 * t * edgeM3 4 p q (n + 1) - (-12 * t * balM3) ≤ 200 * Δ := by
      rw [hM3_succ_eq, show -12 * t * ((2 * θ) ^ 3 * balM3) - -12 * t * balM3 =
          12 * t * (1 - (2 * θ) ^ 3) * balM3 by ring]
      have h1 : 12 * t * (1 - (2 * θ) ^ 3) * balM3 ≤ 12 * t * (1 - (2 * θ) ^ 3) * 4 :=
        mul_le_mul_of_nonneg_left (abs_le.mp hbalM3_abs).2 (by positivity)
      have h2 : 12 * t * (1 - (2 * θ) ^ 3) * 4 ≤ 12 * 2 * (2 * Δ) * 4 := by
        nlinarith only [ht_le2, ht0, h1m3, h1m3_nn]
      linarith
    unfold rgLogPsiD4 rgPhiD4; dsimp [t] at h3_gap ⊢; linarith
  -- Exact defect identities for `Mt2/3/4` and `balM2/3/4` (identical to KS line!)
  have hMt2_eq : Mt2 = 2 * M + D1_2 := by
    have h := merge2_defect_k2 t μ x μ x hμ1 hμ0 hμ1 hμ0 hD1_ne
    have hMt : Mt2 = ∑ a, ∑ b, μ a * μ b * mergeD (x a) (x b) * mergeX t (x a) (x b) ^ 2 := by
      dsimp [Mt2, μt, xt]; rw [Fintype.sum_prod_type]; rfl
    change _ = 2 * (∑ a, μ a * x a ^ 2) + _ at *; linarith only [h, hMt]
  have hMt3_eq : Mt3 = 2 * M3 + D1_3 := by
    have h := merge2_defect_k3 t μ x μ x hμ1 hμ0 hμ1 hμ0 hD1_ne
    have hMt : Mt3 = ∑ a, ∑ b, μ a * μ b * mergeD (x a) (x b) * mergeX t (x a) (x b) ^ 3 := by
      dsimp [Mt3, μt, xt]; rw [Fintype.sum_prod_type]; rfl
    change _ = 2 * (∑ a, μ a * x a ^ 3) + _ at *; linarith only [h, hMt]
  have hMt4_eq : Mt4 = 2 * M4 + D1_4 := by
    have h := merge2_defect_k4 t μ x μ x hμ1 hμ0 hμ1 hμ0 hD1_ne
    have hMt : Mt4 = ∑ a, ∑ b, μ a * μ b * mergeD (x a) (x b) * mergeX t (x a) (x b) ^ 4 := by
      dsimp [Mt4, μt, xt]; rw [Fintype.sum_prod_type]; rfl
    change _ = 2 * (∑ a, μ a * x a ^ 4) + _ at *; linarith only [h, hMt]
  have hbalM2_mid : balM2 = (1 / 2 : ℝ) * Mt2 + (1 / 4 : ℝ) * D2_2 := by
    have h := merge2_defect_k2 t μt xt μt xt hμt1 hμt0 hμt1 hμt0 hD2_ne
    dsimp [balM2, Mt2, D2_2] at h ⊢; linarith
  have hbalM2_diff : balM2 - M = (1 / 2 : ℝ) * D1_2 + (1 / 4 : ℝ) * D2_2 := by
    linarith [hbalM2_mid, hMt2_eq]
  have hbalM3_diff : balM3 - M3 = -(1 / 2 : ℝ) * M3 + (1 / 4 : ℝ) * D1_3 + (1 / 8 : ℝ) * D2_3 := by
    have h := merge2_defect_k3 t μt xt μt xt hμt1 hμt0 hμt1 hμt0 hD2_ne
    dsimp [balM3, Mt3, D2_3] at h ⊢; linarith [h, hMt3_eq]
  have hbalM4_diff : balM4 - M4 = -(3 / 4 : ℝ) * M4 + (1 / 8 : ℝ) * D1_4 + (1 / 16 : ℝ) * D2_4 := by
    have h := merge2_defect_k4 t μt xt μt xt hμt1 hμt0 hμt1 hμt0 hD2_ne
    dsimp [balM4, Mt4, D2_4] at h ⊢; linarith [h, hMt4_eq]
  have hMt2_le_M : Mt2 ≤ 3 * C2 * M := by
    have hD1_le : D1_2 ≤ C2 * M ^ 2 := by
      calc D1_2 ≤ ∑ a, ∑ b, C2 * ((μ a * x a ^ 2) * (μ b * x b ^ 2)) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
              have hwa : 0 ≤ μ a * μ b * (x a ^ 2 * x b ^ 2) := by
                have := hμ_pos a; have := hμ_pos b; positivity
              have hD := mergeD_ge_three_fourths_of_q4 (hq4 a) (hq4 b)
              have hk := (abs_le.mp (hK2 t (x a) (x b) ht0 ht_le2
                (abs_le_two_of_q4_off ht0 ht_hi (hq4 a)) (abs_le_two_of_q4_off ht0 ht_hi (hq4 b))
                (by unfold mergeD at hD; linarith))).2
              linarith [mul_le_mul_of_nonneg_left hk hwa]
        _ = C2 * M ^ 2 := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; change C2 * (M * M) = _; ring
    have hM_pos : 0 < M := hM2_pos
    have hM2_le_M : M ^ 2 ≤ M := by nlinarith only [hM_le, hM_pos]
    have h1 : C2 * M ^ 2 ≤ C2 * M := mul_le_mul_of_nonneg_left hM2_le_M (by linarith)
    nlinarith only [hMt2_eq, hD1_le, h1, hM_pos, hC2]
  have hD1_2_eq : D1_2 = (-4 * t * M3 + 4 * M4) * M + ΔI := by
    have hlin : ∑ a, ∑ b, μ a * μ b *
        (x a ^ 2 * x b ^ 2 * (-2 * t * (x a + x b) + 2 * (x a ^ 2 + x b ^ 2))) =
        (-4 * t * M3 + 4 * M4) * M := by
      have hs : ∀ a b : DTree 4 n,
          μ a * μ b * (x a ^ 2 * x b ^ 2 *
            (-2 * t * (x a + x b) + 2 * (x a ^ 2 + x b ^ 2))) =
          (-2 * t) * ((μ a * x a ^ 3) * (μ b * x b ^ 2)) +
          (-2 * t) * ((μ a * x a ^ 2) * (μ b * x b ^ 3)) +
          2 * ((μ a * x a ^ 4) * (μ b * x b ^ 2)) +
          2 * ((μ a * x a ^ 2) * (μ b * x b ^ 4)) := fun _ _ => by ring
      simp_rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      change (-2 * t) * (M3 * M) + (-2 * t) * (M * M3) + 2 * (M4 * M) + 2 * (M * M4) = _; ring
    rw [← hlin]; dsimp [D1_2, ΔI]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by unfold deltaI; ring
  have hΔI_ub : ΔI ≤ L_I * ε * M ^ 2 := by
    calc ΔI ≤ ∑ a, ∑ b, (L_I * ε) * ((μ a * x a ^ 2) * (μ b * x b ^ 2)) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
            have hwt : 0 ≤ μ a * μ b * (x a ^ 2 * x b ^ 2) := by
              have := hμ_pos a; have := hμ_pos b; positivity
            have hdi := (h1_off t (x a) (x b) ht_lo ht_hi (hq4 a) (hq4 b)).1
            dsimp [ε, t] at hdi ⊢; linarith [mul_le_mul_of_nonneg_left hdi hwt]
      _ = L_I * ε * M ^ 2 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; change L_I * ε * (M * M) = _; ring
  have hR1_le : D1_2 / (2 * M) ≤ -2 * t * M3 + 2 * M4 + 2 * ΔI + L_I * ε * M := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * M), hD1_2_eq]
    have h1 : 0 ≤ (1 - 4 * M) * (L_I * ε * M ^ 2 - ΔI) :=
      mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (4 * M + 1) * (L_I * ε * M ^ 2) := by positivity
    linarith
  have hD2_2_le : D2_2 ≤ (-4 * t * Mt3 + 4 * Mt4) * Mt2 + L_I2 * ε * Mt2 ^ 2 := by
    have hlin : ∑ p1, ∑ p2, μt p1 * μt p2 * (xt p1 ^ 2 * xt p2 ^ 2 *
        (-2 * t * (xt p1 + xt p2) + 2 * (xt p1 ^ 2 + xt p2 ^ 2) + L_I2 * ε)) =
        (-4 * t * Mt3 + 4 * Mt4) * Mt2 + L_I2 * ε * Mt2 ^ 2 := by
      have hs : ∀ p1 p2 : DTree 4 n × DTree 4 n,
          μt p1 * μt p2 * (xt p1 ^ 2 * xt p2 ^ 2 *
            (-2 * t * (xt p1 + xt p2) + 2 * (xt p1 ^ 2 + xt p2 ^ 2) + L_I2 * ε)) =
          (-2 * t) * ((μt p1 * xt p1 ^ 3) * (μt p2 * xt p2 ^ 2)) +
          (-2 * t) * ((μt p1 * xt p1 ^ 2) * (μt p2 * xt p2 ^ 3)) +
          2 * ((μt p1 * xt p1 ^ 4) * (μt p2 * xt p2 ^ 2)) +
          2 * ((μt p1 * xt p1 ^ 2) * (μt p2 * xt p2 ^ 4)) +
          (L_I2 * ε) * ((μt p1 * xt p1 ^ 2) * (μt p2 * xt p2 ^ 2)) := fun _ _ => by ring
      simp_rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      change (-2 * t) * (Mt3 * Mt2) + (-2 * t) * (Mt2 * Mt3) +
        2 * (Mt4 * Mt2) + 2 * (Mt2 * Mt4) + (L_I2 * ε) * (Mt2 * Mt2) = _; ring
    rw [← hlin]
    refine Finset.sum_le_sum fun p1 _ => Finset.sum_le_sum fun p2 _ => ?_
    have hwt : 0 ≤ μt p1 * μt p2 * (xt p1 ^ 2 * xt p2 ^ 2) := by
      have := hμt_pos p1; have := hμt_pos p2; positivity
    have hI := (h2_off t (x p1.1) (x p1.2) (x p2.1) (x p2.2) ht_lo ht_hi
      (hq4 p1.1) (hq4 p1.2) (hq4 p2.1) (hq4 p2.2)).1
    change kernQ2 t (xt p1) (xt p2) ≤
      -2 * t * (xt p1 + xt p2) + 2 * (xt p1 ^ 2 + xt p2 ^ 2) + L_I2 * ε at hI
    linarith [mul_le_mul_of_nonneg_left hI hwt]
  have hR2_le : D2_2 / (2 * Mt2) ≤
      -4 * t * M3 + 4 * M4 - 2 * t * D1_3 + 2 * D1_4 + 2 * L_I2 * C2 * ε * M := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * Mt2)]
    have h1 : (-4 * t * M3 + 4 * M4 - 2 * t * D1_3 + 2 * D1_4) * (2 * Mt2) =
        (-4 * t * Mt3 + 4 * Mt4) * Mt2 := by rw [hMt3_eq, hMt4_eq]; ring
    have h2 : L_I2 * ε * Mt2 ^ 2 ≤ 2 * L_I2 * C2 * ε * M * (2 * Mt2) := by
      have hm := mul_le_mul_of_nonneg_left hMt2_le_M (show 0 ≤ L_I2 * ε * Mt2 by positivity)
      linarith [show 0 ≤ L_I2 * C2 * ε * M * Mt2 by positivity]
    linarith [hD2_2_le, h1, h2]
  have hlog_bal : Real.log balM2 - Real.log M ≤ D1_2 / (2 * M) + D2_2 / (2 * Mt2) := by
    have h1 : Real.log balM2 - Real.log M =
        Real.log (Mt2 / (2 * M)) + Real.log (balM2 / ((1 / 2 : ℝ) * Mt2)) := by
      rw [Real.log_div hMt2_pos.ne' (by positivity),
        Real.log_div hbalM2_pos.ne' (by positivity),
        Real.log_mul (by norm_num) hM2_pos.ne',
        Real.log_mul (by norm_num) hMt2_pos.ne',
        Real.log_div (by norm_num) (by norm_num), Real.log_one]; ring
    have he1 := Real.log_le_sub_one_of_pos (div_pos hMt2_pos (by positivity : 0 < 2 * M))
    have he2 := Real.log_le_sub_one_of_pos (div_pos hbalM2_pos (by positivity : 0 < (1 / 2 : ℝ) * Mt2))
    have hq1 : Mt2 / (2 * M) - 1 = D1_2 / (2 * M) := by
      rw [hMt2_eq]; field_simp [hM2_pos.ne']; ring
    have hq2 : balM2 / ((1 / 2 : ℝ) * Mt2) - 1 = D2_2 / (2 * Mt2) := by
      rw [hbalM2_mid]; field_simp [hMt2_pos.ne']; ring
    linarith
  have hK1_le : -3 * M4 + 9 * D1_2 - 5 * t * D1_3 + (7 / 2 : ℝ) * D1_4 + 2 * ΔI ≤
      -(1 / 4 : ℝ) * M ^ 2 := by
    have hM4_sym : -3 * M4 = ∑ a, ∑ b, μ a * μ b * (-(3 / 2 : ℝ) * (x a ^ 4 + x b ^ 4)) := by
      have hs : ∀ a b : DTree 4 n,
          μ a * μ b * (-(3 / 2 : ℝ) * (x a ^ 4 + x b ^ 4)) =
          -(3 / 2 : ℝ) * ((μ a * x a ^ 4) * μ b + μ a * (μ b * x b ^ 4)) := fun _ _ => by ring
      simp_rw [hs, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hμ1]
      change _ = -(3 / 2 : ℝ) * (M4 * 1 + 1 * M4); ring
    have hgauge0 : ∑ a, ∑ b, μ a * μ b *
        (x a * (-4 * Real.sqrt 2 * x b ^ 3) + x b * (-4 * Real.sqrt 2 * x a ^ 3)) = 0 := by
      have hs : ∀ a b : DTree 4 n,
          μ a * μ b * (x a * (-4 * Real.sqrt 2 * x b ^ 3) + x b * (-4 * Real.sqrt 2 * x a ^ 3)) =
          (μ a * x a) * (μ b * (-4 * Real.sqrt 2 * x b ^ 3)) +
          (μ a * (-4 * Real.sqrt 2 * x a ^ 3)) * (μ b * x b) := fun _ _ => by ring
      simp_rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hμ0]; ring
    have hsum_eq : -3 * M4 + 9 * D1_2 - 5 * t * D1_3 + (7 / 2 : ℝ) * D1_4 + 2 * ΔI =
        ∑ a, ∑ b, μ a * μ b *
          (-(3 / 2 : ℝ) * (x a ^ 4 + x b ^ 4) +
            x a ^ 2 * x b ^ 2 * (9 * kernQ2 t (x a) (x b) - 5 * t * kernQ3 t (x a) (x b) +
              (7 / 2 : ℝ) * kernQ4 t (x a) (x b) + 2 * deltaI t (x a) (x b)) +
            x a * (-4 * Real.sqrt 2 * x b ^ 3) + x b * (-4 * Real.sqrt 2 * x a ^ 3)) := by
      rw [← add_zero (-3 * M4 + 9 * D1_2 - 5 * t * D1_3 + (7 / 2 : ℝ) * D1_4 + 2 * ΔI),
        ← hgauge0, hM4_sym]
      dsimp [D1_2, D1_3, D1_4, ΔI]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum_eq]
    calc _ ≤ ∑ a, ∑ b, (-(1 / 4 : ℝ)) * ((μ a * x a ^ 2) * (μ b * x b ^ 2)) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
            have hwt : 0 ≤ μ a * μ b := mul_nonneg (hμ_pos a).le (hμ_pos b).le
            have hk1 := (h1_off t (x a) (x b) ht_lo ht_hi (hq4 a) (hq4 b)).2
            have hle : (-(1 / 2 : ℝ) + L_S1 * (t ^ 2 - 2)) * (x a ^ 2 * x b ^ 2) ≤
                -(1 / 4 : ℝ) * (x a ^ 2 * x b ^ 2) :=
              mul_le_mul_of_nonneg_right (by dsimp [ε, t] at hε_ls1; linarith) (by positivity)
            linarith [mul_le_mul_of_nonneg_left (hk1.trans hle) hwt]
      _ = -(1 / 4 : ℝ) * M ^ 2 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; change -(1 / 4 : ℝ) * (M * M) = _; ring
  have hK2_le : (18 / 4 : ℝ) * D2_2 - (3 / 2 : ℝ) * t * D2_3 + (12 / 16 : ℝ) * D2_4 ≤
      12 * L_S2 * C2 * ε * M := by
    have hsum_eq : (18 / 4 : ℝ) * D2_2 - (3 / 2 : ℝ) * t * D2_3 + (12 / 16 : ℝ) * D2_4 =
        ∑ p1, ∑ p2, μt p1 * μt p2 * (xt p1 ^ 2 * xt p2 ^ 2 *
          ((18 / 4 : ℝ) * kernQ2 t (xt p1) (xt p2) -
            (3 / 2 : ℝ) * t * kernQ3 t (xt p1) (xt p2) +
            (12 / 16 : ℝ) * kernQ4 t (xt p1) (xt p2))) := by
      dsimp [D2_2, D2_3, D2_4]
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hraw : (18 / 4 : ℝ) * D2_2 - (3 / 2 : ℝ) * t * D2_3 + (12 / 16 : ℝ) * D2_4 ≤
        L_S2 * ε * Mt2 ^ 2 := by
      rw [hsum_eq]
      calc _ ≤ ∑ p1, ∑ p2, (L_S2 * ε) * ((μt p1 * xt p1 ^ 2) * (μt p2 * xt p2 ^ 2)) :=
            Finset.sum_le_sum fun p1 _ => Finset.sum_le_sum fun p2 _ => by
              have hwt : 0 ≤ μt p1 * μt p2 * (xt p1 ^ 2 * xt p2 ^ 2) := by
                have := hμt_pos p1; have := hμt_pos p2; positivity
              have hk2 := (h2_off t (x p1.1) (x p1.2) (x p2.1) (x p2.2) ht_lo ht_hi
                (hq4 p1.1) (hq4 p1.2) (hq4 p2.1) (hq4 p2.2)).2
              change (18 / 4 : ℝ) * kernQ2 t (xt p1) (xt p2) -
                  (3 / 2 : ℝ) * t * kernQ3 t (xt p1) (xt p2) +
                  (12 / 16 : ℝ) * kernQ4 t (xt p1) (xt p2) ≤ L_S2 * ε at hk2
              linarith [mul_le_mul_of_nonneg_left hk2 hwt]
        _ = L_S2 * ε * Mt2 ^ 2 := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; change L_S2 * ε * (Mt2 * Mt2) = _; ring
    have hsq_ub : Mt2 ^ 2 ≤ 12 * C2 * M := by nlinarith only [hMt2_le4, hMt2_le_M, hMt2_pos]
    linarith [hraw, mul_le_mul_of_nonneg_left hsq_ub (show 0 ≤ L_S2 * ε by positivity)]
  have hΦ_diff : (18 * balM2 - 12 * t * balM3 + 12 * balM4) - rgPhiD4 p q n =
      6 * t * M3 - 9 * M4 + 9 * D1_2 - 3 * t * D1_3 + (3 / 2 : ℝ) * D1_4 +
      ((18 / 4 : ℝ) * D2_2 - (3 / 2 : ℝ) * t * D2_3 + (12 / 16 : ℝ) * D2_4) := by
    unfold rgPhiD4; dsimp [M, M3, M4, t]
    linear_combination 18 * hbalM2_diff - 12 * t * hbalM3_diff + 12 * hbalM4_diff
  unfold rgLogPsiD4 at hproxy_gap ⊢
  dsimp [C₁, M] at hproxy_gap hlog_bal hR1_le hR2_le hK1_le hK2_le hΦ_diff ⊢
  linarith [hproxy_gap, hlog_bal, hR1_le, hR2_le, hK1_le, hK2_le, hΦ_diff]

/-- **Quaternary (`d = 4`) Phase-1 Global Trapping Theorem:**
Instantiates `phase1_trap_of_off_ks_step` for `d = 4`. -/
private lemma phase1_trap_d4 {C_tgt : ℝ} (hC_tgt : 0 < C_tgt) :
    ∃ C_trap > 0, ∃ δ₁ > 0, ∀ q : ℝ, qStarD 4 - δ₁ < q → q < qStarD 4 →
      let p := pKS_D 4 q + C_tgt * (qStarD 4 - q) ^ 2
      (∀ n : ℕ, 0 < edgeM2 4 p q n) →
      ∃ N : ℕ, ∀ k : ℕ, edgeM2 4 p q (N + k) ≤ C_trap * (qStarD 4 - q) := by
  obtain ⟨C2, hC2, _, _, _, _, hK⟩ := exists_kernQ_box_bounds
  obtain ⟨L_I, hLI, L_S1, hLS1, L_I2, hLI2, L_S2, hLS2, hOff⟩ := exists_off_ks_kernel_lip_d4
  set C₁ : ℝ := L_I + 2 * L_I2 * C2 + 12 * L_S2 * C2
  refine phase1_trap_of_off_ks_step (d := 4) (by omega) rgPhiD4
    (c_quad := 1 / 4) (C₁ := C₁) (c_Δ := 200) (K_Φ := 114) (ε_max := 1 / (4 * L_S1))
    (by norm_num) (by dsimp [C₁]; positivity) (by norm_num) (by norm_num)
    (by positivity) ?_ ?_ hC_tgt
  · intro p q hp0 hq0 hpq hqp h4q hθ34 ht_lo hε n
    have hb := linear_rgPhi_bounds (d := 4) hp0 hq0 hpq hqp h4q hθ34 ht_lo
      (hε.trans (min_le_left _ _)) (a2 := 18) (a3 := 12) (a4 := 12)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) n
    unfold rgPhiD4; exact ⟨hb.1, by linarith [hb.2]⟩
  · intro p q hp0 hq0 hpq _ _ _ hks_hi ht_lo hε n h1 h2
    have h := rgLogPsiD4_step_off_ks hp0 hq0 hpq (by simpa using hks_hi)
      ht_lo hε hC2 hLI hLS1 hLI2 hLS2
      (fun t x y h1 h2 h3 h4 h5 => (hK t x y h1 h2 h3 h4 h5).1) hOff n h1 h2
    unfold rgLogPsiD4 at h; simpa [C₁] using h

/-! ### Part III: Flagship `d = 4` Upper Asymptotic & Exact Two-Sided Curvature Limit -/

/-- **Flagship `d = 4` Upper Tricritical Quadratic Takeoff Bound:**
For EVERY `ε > 0`, `pCritD 4 q ≤ pKS_D 4 q + (cTriD 4 + ε) * (qStarD 4 - q)²` near `q₄*`! -/
theorem pCritD_tricritical_upper_asymptotic_d4 :
    ∀ ε > 0, ∃ δ > 0, ∀ q : ℝ, qStarD 4 - δ < q → q < qStarD 4 →
      pCritD 4 q ≤ pKS_D 4 q + (cTriD 4 + ε) * (qStarD 4 - q) ^ 2 :=
  pCritD_tricritical_upper_asymptotic_of_phase1_trap (by omega) fun hC => phase1_trap_d4 hC

/-- **Grand Flagship Theorem (Exact Quaternary `d = 4` Tricritical Quadratic Takeoff Curvature):**
`\lim_{q \uparrow q_4^*} (pCritD 4 q - pKS_D 4 q) / (qStarD 4 - q)^2 = 27 / 13`. -/
theorem pCritD_tricritical_curvature_limit_d4 :
    Filter.Tendsto
      (fun q : ℝ => (pCritD 4 q - pKS_D 4 q) / (qStarD 4 - q) ^ 2)
      (nhdsWithin (qStarD 4) (Set.Iio (qStarD 4)))
      (nhds (27 / 13 : ℝ)) := by
  rw [← cTriD_four]
  exact pCritD_tricritical_curvature_limit_of_upper (by omega)
    pCritD_tricritical_upper_asymptotic_d4

end CataloguedProofsAllD.TricriticalUpperCurvatureD4
