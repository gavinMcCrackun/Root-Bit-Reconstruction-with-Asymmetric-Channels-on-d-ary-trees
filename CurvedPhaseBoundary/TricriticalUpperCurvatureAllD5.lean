/-
Copyright (c) 2026 Root Bit Estimation Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Root Bit Estimation Contributors
-/
import Foundation.DTreeModel
import Foundation.PostEdgeLadderAllD
import CurvedPhaseBoundary.BlackwellContinuityAllD
import KSLine.ShiftedRGCommon
import KSLine.ShiftedRGAllD5Analytic
import CurvedPhaseBoundary.TricriticalCurvatureAllD
import CurvedPhaseBoundary.TricriticalPhase2AllD
import CurvedPhaseBoundary.TricriticalPhase1TrapAllD

/-!
# Exact Tricritical Quadratic Takeoff Curvature for ALL `d ≥ 5` (Zero-Gauge Book Proof + Phase 2)

Proves the exact two-sided tricritical quadratic takeoff curvature limit for every `d ≥ 5`,
building cleanly on the zero-gauge `KSLine.ShiftedRGAllD5Analytic` book proof:
1. Off-KS linear-rescaling perturbation of the zero-gauge `q₁ × q₅` Master Kernel & Hölder
   Inequality (I) (`r = 7/2`, `κ_x = 9/7`, `κ_y = 9/2`, `g = e = 0`).
2. Off-KS one-step `rgLogPsi5` contraction (with zero `rgSumWA` residual) and
   `phase1_trap_all_d_ge_5` via `TricriticalPhase1TrapAllD`.
3. Flagship `pCritD_tricritical_upper_asymptotic_all_d_ge_5` and
   `pCritD_tricritical_curvature_limit_all_d_ge_5`.
-/

namespace CataloguedProofsAllD.TricriticalUpperCurvatureAllD5

open scoped BigOperators Topology
open RootBitEstimationD
open CataloguedProofsAllD.CurvedWingDetachmentAllD
  (pKS_D qStarD pStarD pCritD sqrt_d_gt_one one_sub_inv_sqrt_d_pos sqrt3_bounds)
open CataloguedProofsAllD.BlackwellContinuityAllD
open CataloguedProofsAllD.PostEdgeLadderAllD
open CataloguedProofsAllD.ShiftedRGCommon
open CataloguedProofsAllD.ShiftedRGAllD5Analytic
open CataloguedProofsAllD.TricriticalCurvatureAllD
open CataloguedProofsAllD.TricriticalPhase2AllD
open CataloguedProofsAllD.TricriticalPhase1TrapAllD

/-! ### Part I: Zero-Gauge Off-KS Linear-Rescaling Perturbation (`d ≥ 5`, `q₁ × q₅`) -/

/-- Exact 4-vertex zero-gauge convex-hull Master Kernel at the tricritical endpoint `t = √2`. -/
private lemma master_kernel_hull_q1_q5_tricritical {u b2 x y : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hx : 0 ≤ 1 + Real.sqrt 2 * x - x ^ 2)
    (hy5 : 0 ≤ 1 / 5 + Real.sqrt 2 / Real.sqrt 5 * y - y ^ 2)
    (hb_top : b2 ≤ 63 / 10 + (1 / 5 : ℝ) * u)
    (hb_botL : u ≤ 1 / 2 → 63 / 10 - (9 / 5 : ℝ) * u ≤ b2)
    (hb_botR : 1 / 2 ≤ u → 27 / 5 + (11 / 10 : ℝ) * (u - 1 / 2) ≤ b2) :
    b2 * kernQ2 (Real.sqrt 2) x y - 2 * Real.sqrt 2 * kernQ3 (Real.sqrt 2) x y +
      (1 + (2 / 7 : ℝ) * u) * kernQ4 (Real.sqrt 2) x y + 1 / 5 ≤ 0 := by
  have ht0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have ht2 : Real.sqrt 2 ^ 2 ≤ 2 := by rw [Real.sq_sqrt (by norm_num)]
  have hP := masterP_hull_q1_q5 hu0 hu1 ht0 ht2 hx hy5 hb_top hb_botL hb_botR
  have hy4 := q4_of_qd (by norm_num : (4 : ℝ) ≤ 5) ht0 hy5
  have hD_pos : 0 < 1 + x * y := by linarith [(mergeD_ge_half_q1_q4 ht0 ht2 hx hy4).2]
  have hid := masterP_eq_neg_D3_mul b2 (1 + (2 / 7 : ℝ) * u) (1 / 5 : ℝ)
    (Real.sqrt 2) x y hD_pos.ne'
  nlinarith only [hid, hP, pow_pos hD_pos 3]

private def OffKSBoundsD5 (L_I L_M : ℝ) : Prop :=
  (∀ t x y : ℝ, Real.sqrt 2 ≤ t → t ≤ 2 → |x| ≤ 2 → |y| ≤ 2 → (1 / 4 : ℝ) ≤ 1 + x * y →
    0 ≤ 1 + t * x - x ^ 2 → 0 ≤ 1 / 5 + t / Real.sqrt 5 * y - y ^ 2 →
    kernQ2 t x y + 2 * t * (x + y) - (9 / 7 : ℝ) * x ^ 2 - (9 / 2 : ℝ) * y ^ 2 ≤
      L_I * (t ^ 2 - 2)) ∧
  (∀ u b2 t x y : ℝ, 0 ≤ u → u ≤ 1 →
    b2 ≤ 63 / 10 + (1 / 5 : ℝ) * u →
    (u ≤ 1 / 2 → 63 / 10 - (9 / 5 : ℝ) * u ≤ b2) →
    (1 / 2 ≤ u → 27 / 5 + (11 / 10 : ℝ) * (u - 1 / 2) ≤ b2) →
    Real.sqrt 2 ≤ t → t ≤ 2 → |x| ≤ 2 → |y| ≤ 2 → (1 / 4 : ℝ) ≤ 1 + x * y →
    0 ≤ 1 + t * x - x ^ 2 → 0 ≤ 1 / 5 + t / Real.sqrt 5 * y - y ^ 2 →
    b2 * kernQ2 t x y - 2 * t * kernQ3 t x y + (1 + (2 / 7 : ℝ) * u) * kernQ4 t x y + 1 / 5 ≤
      L_M * (t ^ 2 - 2))

/-- **Unified Zero-Gauge Off-KS Perturbation Constants (`L_I`, `L_M`) on `q₁ × q₅` (`t ∈ [√2, 2]`):**
Transfers both `holder_conjugate_ineq_I_q1_q5` and `masterP_hull_q1_q5` past `t = √2`. -/
private lemma exists_off_ks_kernel_lip_d5 :
    ∃ L_I ≥ (1 : ℝ), ∃ L_M ≥ (1 : ℝ), OffKSBoundsD5 L_I L_M := by
  obtain ⟨L2, hL2, L3, hL3, L4, hL4, M3, hM3, hLip⟩ := exists_kernQ234_boxLip
  set L_I : ℝ := 10 * L2 + 40 + 1
  set L_M : ℝ := 70 * L2 + 40 * L3 + 20 * L4 + 2 * M3 + 1
  have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨L_I, by dsimp [L_I]; linarith, L_M, by dsimp [L_M]; linarith, ?_, ?_⟩
  · intro t x y ht_lo ht_hi hx hy hD hq1 hq5
    have ⟨_, _, _, hq1_lam, hqd_lam⟩ := rescale_lambda_q1_qd ht_lo ht_hi
    have ⟨hlp, hl1, h1ml, hx', hy', hD', ht_d, hdist⟩ := rescale_box_lip_dist ht_lo ht_hi hx hy hD
    set lam := r0Tri / ((t + Real.sqrt (t ^ 2 + 4)) / 2)
    have hI0 := holder_conjugate_ineq_I_q1_q5 (Real.sqrt_nonneg 2) (by rw [h2_sq])
      (hq1_lam x hq1) (hqd_lam 5 (by norm_num) y hq5)
    have hT := kernQ2_off_ks_transfer (cx := 9 / 7) (cy := 9 / 2) ht_lo (by norm_num)
      (by norm_num) hx hy hlp hl1 h1ml ht_d (hLip ht_lo ht_hi hx hx' hy hy' hD hD' hdist).1
      (by linarith)
    dsimp [L_I]; linarith
  · intro u b2 t x y hu0 hu1 hb_top hb_botL hb_botR ht_lo ht_hi hx hy hD hq1 hq5
    have ⟨_, _, _, hq1_lam, hqd_lam⟩ := rescale_lambda_q1_qd ht_lo ht_hi
    have ⟨_, _, _, hx', hy', hD', ht_d, hdist⟩ := rescale_box_lip_dist ht_lo ht_hi hx hy hD
    set lam := r0Tri / ((t + Real.sqrt (t ^ 2 + 4)) / 2)
    have hM0 := master_kernel_hull_q1_q5_tricritical hu0 hu1 (hq1_lam x hq1)
      (hqd_lam 5 (by norm_num) y hq5) hb_top hb_botL hb_botR
    have hb2_abs : |b2| ≤ 7 := abs_le.mpr
      ⟨(le_or_gt u (1 / 2 : ℝ)).elim (fun h => by linarith [hb_botL h])
        (fun h => by linarith [hb_botR h.le]), by linarith⟩
    have hb4_abs : |1 + (2 / 7 : ℝ) * u| ≤ 2 := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have ⟨hL2', hL3', hL4', hB3'⟩ := hLip ht_lo ht_hi hx hx' hy hy' hD hD' hdist
    have hdiff := kernQ234_lincomb_diff_le (c2 := b2) (c3 := 2) (c4 := 1 + (2 / 7 : ℝ) * u)
      (M2 := 7) (M3 := 2) (M4 := 2) hb2_abs (by norm_num) le_rfl hb4_abs
      ht_lo ht_hi ht_d hL2' hL3' hL4' hB3'
    have hε0 : 0 ≤ t ^ 2 - 2 := by nlinarith only [ht_lo, h2_sq, Real.sqrt_nonneg 2]
    dsimp [L_M]
    linarith [hM0, hdiff, hε0, show (7 * L2 + 2 * 2 * L3 + 2 * L4) * (10 * (t ^ 2 - 2)) +
        2 * M3 * (t ^ 2 - 2) + (t ^ 2 - 2) =
      (70 * L2 + 40 * L3 + 20 * L4 + 2 * M3 + 1) * (t ^ 2 - 2) by ring]

/-- **Off-KS Leaf-Shift Bounds (`t² ≤ 2 + 1 / 100`, `d ≥ 5`):**
Upper bound `rgC5 d + θ_leaf ≤ 13 / 2` holds **identically without perturbation**;
lower bound perturbs by `-(2 / 9) (t² - 2)`. -/
private lemma leaf_shift_pointwise_d5_off_ks {d : ℕ} (hd : 5 ≤ d) {t y : ℝ} (ht0 : 0 ≤ t)
    (ht_le : t ^ 2 ≤ 2 + 1 / 100) (hy : 0 ≤ 1 / (d : ℝ) + t / Real.sqrt (d : ℝ) * y - y ^ 2) :
    -(4 / 9 : ℝ) - (2 / 9 : ℝ) * (t ^ 2 - 2) ≤ (9 / 2 : ℝ) * y ^ 2 - 2 * t * y ∧
    (9 / 2 : ℝ) * y ^ 2 - 2 * t * y ≤ 13 / 2 - rgC5 d := by
  have hd5 : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hsd_sq : Real.sqrt (d : ℝ) ^ 2 = d := Real.sq_sqrt hd_pos.le
  constructor
  · nlinarith [sq_nonneg (y - (2 / 9 : ℝ) * t),
      show (9 / 2 : ℝ) * y ^ 2 - 2 * t * y + (4 / 9 + (2 / 9 : ℝ) * (t ^ 2 - 2)) =
        (9 / 2 : ℝ) * (y - (2 / 9 : ℝ) * t) ^ 2 by ring]
  · set x := Real.sqrt (d : ℝ) * y
    have hx_q1 : 0 ≤ 1 + t * x - x ^ 2 := by
      have heq : (d : ℝ) * (1 / (d : ℝ) + t / Real.sqrt (d : ℝ) * y - y ^ 2) =
          1 + t * x - x ^ 2 := by
        dsimp [x]; rw [mul_pow, hsd_sq]; field_simp [hd_pos.ne', hsd_pos.ne']
        ring_nf; rw [hsd_sq]
      linarith [mul_nonneg hd_pos.le hy]
    have hy_ub : (9 / 2 : ℝ) * y ^ 2 - 2 * t * y ≤
        9 / (2 * (d : ℝ)) + ((9 / 2 : ℝ) / Real.sqrt (d : ℝ) - 2) * (t * y) := by
      linarith [show 9 / (2 * (d : ℝ)) + ((9 / 2 : ℝ) / Real.sqrt (d : ℝ) - 2) * (t * y) -
        ((9 / 2 : ℝ) * y ^ 2 - 2 * t * y) =
        (9 / 2 : ℝ) * (1 / (d : ℝ) + t / Real.sqrt (d : ℝ) * y - y ^ 2) by ring]
    have hbound : 9 / (2 * (d : ℝ)) + ((9 / 2 : ℝ) / Real.sqrt (d : ℝ) - 2) * (t * y) ≤
        13 / 2 - rgC5 d := by
      by_cases hd_eq5 : d = 5
      · subst hd_eq5
        have hs5_lo : (38 / 17 : ℝ) ≤ Real.sqrt ((5 : ℕ) : ℝ) := by
          calc (38 / 17 : ℝ) = Real.sqrt ((38 / 17 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
            _ ≤ Real.sqrt ((5 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by norm_num)
        have hs5_hi : Real.sqrt ((5 : ℕ) : ℝ) ≤ 9 / 4 := by
          calc Real.sqrt ((5 : ℕ) : ℝ) ≤ Real.sqrt ((9 / 4 : ℝ) ^ 2) :=
                Real.sqrt_le_sqrt (by norm_num)
            _ = 9 / 4 := Real.sqrt_sq (by norm_num)
        have hcoef_nn : 0 ≤ (9 / 2 : ℝ) / Real.sqrt ((5 : ℕ) : ℝ) - 2 := by
          rw [sub_nonneg, le_div_iff₀ hsd_pos]; linarith
        have hcoef_ub : (9 / 2 : ℝ) / Real.sqrt ((5 : ℕ) : ℝ) - 2 ≤ 1 / 50 := by
          linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 9 / 2) (by norm_num) hs5_lo]
        have ht_ub : t ≤ 142 / 100 := by nlinarith only [ht0, ht_le]
        have hx_le : x ≤ 1 + (2 / 3 : ℝ) * t := by
          by_contra hgt; push Not at hgt
          have hval : 1 + t * (1 + (2 / 3 : ℝ) * t) - (1 + (2 / 3 : ℝ) * t) ^ 2 ≤ 0 := by
            nlinarith only [ht0, ht_ub]
          have hdec : (1 + t * x - x ^ 2) -
              (1 + t * (1 + (2 / 3 : ℝ) * t) - (1 + (2 / 3 : ℝ) * t) ^ 2) =
              -(x - (1 + (2 / 3 : ℝ) * t)) * (x + (1 + (2 / 3 : ℝ) * t) - t) := by ring
          nlinarith only [hx_q1, hgt, hval, hdec, ht0]
        have hty_ub : t * y ≤ 3 / (38 / 17 : ℝ) := by
          have htx : t * x ≤ 3 := by
            have := mul_le_mul_of_nonneg_left hx_le ht0
            nlinarith only [this, ht_ub, ht_le]
          have h1 : t * y ≤ 3 / Real.sqrt ((5 : ℕ) : ℝ) := by
            rw [le_div_iff₀ hsd_pos]; dsimp [x] at htx; norm_num at htx ⊢; linarith
          exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs5_lo)
        have hprod : ((9 / 2 : ℝ) / Real.sqrt ((5 : ℕ) : ℝ) - 2) * (t * y) ≤
            (1 / 50 : ℝ) * (3 / (38 / 17 : ℝ)) := by
          rcases le_or_gt 0 (t * y) with hty0 | hty0
          · exact mul_le_mul hcoef_ub hty_ub hty0 (by norm_num)
          · linarith [mul_nonpos_of_nonneg_of_nonpos hcoef_nn hty0.le]
        have hc5 : rgC5 5 = 5 := by unfold rgC5; norm_num
        rw [hc5]; norm_num at hprod ⊢; linarith
      · have hd6 : (6 : ℝ) ≤ d := by exact_mod_cast (show 6 ≤ d by omega)
        have hsd6 : (9 / 4 : ℝ) ≤ Real.sqrt (d : ℝ) := by
          calc (9 / 4 : ℝ) = Real.sqrt ((9 / 4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
            _ ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt (by linarith)
        have hcoef_np : (9 / 2 : ℝ) / Real.sqrt (d : ℝ) - 2 ≤ 0 := by
          rw [sub_nonpos, div_le_iff₀ hsd_pos]; linarith
        have htx_ge : -(3 / 4 : ℝ) ≤ t * x := by
          by_contra hlt; push Not at hlt
          have hsq : (9 / 16 : ℝ) < t ^ 2 * x ^ 2 := by rw [← mul_pow]; nlinarith
          nlinarith [sq_nonneg x, ht_le]
        have hty_ge : -(3 / 4 : ℝ) / Real.sqrt (d : ℝ) ≤ t * y := by
          rw [div_le_iff₀ hsd_pos]; dsimp [x] at htx_ge; linarith
        have hprod : ((9 / 2 : ℝ) / Real.sqrt (d : ℝ) - 2) * (t * y) ≤
            (2 - (9 / 2 : ℝ) / Real.sqrt (d : ℝ)) * ((3 / 4 : ℝ) / Real.sqrt (d : ℝ)) :=
          (mul_le_mul_of_nonpos_left hty_ge hcoef_np).trans_eq (by ring)
        set r : ℝ := 1 / Real.sqrt (d : ℝ)
        have hr2 : r ^ 2 = 1 / (d : ℝ) := by dsimp [r]; rw [div_pow, one_pow, hsd_sq]
        have hgap : (13 / 2 - rgC5 d) -
            (9 / (2 * (d : ℝ)) +
              (2 - (9 / 2 : ℝ) / Real.sqrt (d : ℝ)) * ((3 / 4 : ℝ) / Real.sqrt (d : ℝ))) =
            (47 / 8 : ℝ) * (r - 6 / 47) ^ 2 + 1 / 235 := by
          unfold rgC5
          have h1 : (1 : ℝ) / (d : ℝ) = r ^ 2 := hr2.symm
          have h2 : (7 : ℝ) / (d : ℝ) = 7 * r ^ 2 := by rw [← h1]; ring
          have h3 : (9 : ℝ) / (2 * (d : ℝ)) = (9 / 2 : ℝ) * r ^ 2 := by rw [← h1]; ring
          have h4 : (9 / 2 : ℝ) / Real.sqrt (d : ℝ) = (9 / 2 : ℝ) * r := by dsimp [r]; ring
          have h5 : (3 / 4 : ℝ) / Real.sqrt (d : ℝ) = (3 / 4 : ℝ) * r := by dsimp [r]; ring
          rw [h2, h3, h4, h5]; ring
        have hnn : 0 ≤ (47 / 8 : ℝ) * (r - 6 / 47) ^ 2 + 1 / 235 := by positivity
        linarith only [hprod, hgap, hnn]
    exact hy_ub.trans hbound

/-- Unconditional off-KS `ladderM2_lower_exp` (`kernQ2 ≥ -2` holds for ALL `t ∈ ℝ`). -/
private lemma ladderM2_lower_exp_off_ks_d5 {d : ℕ} (hd : 5 ≤ d) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) (hqp : q ≤ p) (h4q : p ≤ 4 * q) (hθ34 : 1 - p - q ≤ 3 / 4)
    (hks_hi : (d : ℝ) * (1 - p - q) ^ 2 ≤ 1) (n : ℕ) (hM2_pos : 0 < edgeM2 d p q n) :
    let s := (d : ℝ) * edgeM2 d p q n
    0 < ladderMk d p q n (d - 1) 2 ∧
    ∀ i ∈ Finset.range (d - 1),
      ((1 - Real.exp (-2 * s)) / (2 * s)) * ((i + 1 : ℕ) : ℝ) * edgeM2 d p q n ≤
        ladderMk d p q n i 2 := by
  intro s
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := mul_pos hd_pos hM2_pos
  have h2M2_le1 : 2 * edgeM2 d p q n ≤ 1 := by
    linarith [edgeM2_le_inv_d_off_ks (by omega) hp0 hq0 hpq hks_hi n,
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5) hd_ge]
  have hD2_lo : ∀ k : ℕ, -2 * ladderMk d p q n k 2 * edgeM2 d p q n ≤ ladderD d p q n k 2 := by
    intro k
    have h := ladderD_lincomb_le_const hp0 hq0 hpq n k (-1) 0 0 2 fun a b => by
      have hb := tricritical_box_bounds (d := d) hp0 hq0 hpq hqp h4q hθ34 n k a b
      linarith [kernQ2_ge_neg_two (t := statT p q) (x := ladderX d p q n k a) (y := edgeX d p q n b)
        (by linarith [hb.2.2.2.2])]
    linarith
  have hgeom : ∀ k : ℕ, (1 - (1 - 2 * edgeM2 d p q n) ^ (k + 1)) / 2 ≤ ladderMk d p q n k 2 := by
    intro k; induction k with
    | zero => change _ ≤ edgeM2 d p q n; ring_nf; linarith
    | succ k ih =>
        have hrec : ladderMk d p q n (k + 1) 2 =
            ladderMk d p q n k 2 + edgeM2 d p q n + ladderD d p q n k 2 := by
          unfold ladderD edgeM2; ring
        have hm := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - 2 * edgeM2 d p q n)
        linarith only [hrec, hD2_lo k, hm,
          show (1 - 2 * edgeM2 d p q n) * ((1 - (1 - 2 * edgeM2 d p q n) ^ (k + 1)) / 2) +
            edgeM2 d p q n = (1 - (1 - 2 * edgeM2 d p q n) ^ (k + 2)) / 2 by rw [pow_succ]; ring]
  constructor
  · have hlo := hgeom (d - 1); rw [show d - 1 + 1 = d by omega] at hlo
    have hexp := one_sub_pow_le_exp h2M2_le1 d
    rw [show -(d : ℝ) * (2 * edgeM2 d p q n) = -2 * s by dsimp [s]; ring] at hexp
    linarith [Real.exp_lt_one_iff.mpr (show -2 * s < 0 by linarith)]
  · intro i hi; have hi_lt : i < d - 1 := Finset.mem_range.mp hi
    have hlo := hgeom i; have hexp := one_sub_pow_le_exp h2M2_le1 (i + 1)
    set u := 2 * ((i + 1 : ℕ) : ℝ) * edgeM2 d p q n
    rw [show -((i + 1 : ℕ) : ℝ) * (2 * edgeM2 d p q n) = -u by dsimp [u]; ring] at hexp
    have hu_pos : 0 < u := by dsimp [u]; positivity
    have h2s : 0 < 2 * s := by linarith
    have hu_le : u ≤ 2 * s := by
      have hi_le : ((i + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show i + 1 ≤ d by omega)
      dsimp [u, s]; nlinarith
    have hconv : (1 - Real.exp (-2 * s)) / (2 * s) * u ≤ 1 - Real.exp (-u) := by
      set θ := u / (2 * s)
      have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-2 * s))
        (show 0 ≤ 1 - θ by linarith [(div_le_one h2s).mpr hu_le]) (div_nonneg hu_pos.le h2s.le)
        (by ring)
      simp only [smul_eq_mul, Real.exp_zero, mul_one] at hc
      rw [show (1 - θ) * 0 + θ * (-2 * s) = -u by dsimp [θ]; field_simp [hs0.ne']; ring] at hc
      linarith [show (1 - Real.exp (-2 * s)) / (2 * s) * u = θ * (1 - Real.exp (-2 * s)) by
        dsimp [θ]; ring]
    linarith [hlo, hexp, hconv, show ((1 - Real.exp (-2 * s)) / (2 * s)) * ((i + 1 : ℕ) : ℝ) *
      edgeM2 d p q n = ((1 - Real.exp (-2 * s)) / (2 * s) * u) / 2 by dsimp [u]; ring]

/-! ### Part II: Zero-Gauge Off-KS One-Step Contraction & Phase-1 Global Trapping (`d ≥ 5`) -/

/-- Zero-gauge integrated off-KS master-kernel inequality at ladder step `i`. -/
private lemma rgLogPsi5_master_int_step {d : ℕ} (hd : 5 ≤ d) {p q L_I L_M ui b2i : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hqp : q ≤ p) (h4q : p ≤ 4 * q)
    (hθ34 : 1 - p - q ≤ 3 / 4) (hks_hi : (d : ℝ) * (1 - p - q) ^ 2 ≤ 1)
    (ht_lo : Real.sqrt 2 ≤ statT p q) (ht_le2 : statT p q ≤ 2)
    (hui0 : 0 ≤ ui) (hui1 : ui ≤ 1) (hb_top : b2i ≤ 63 / 10 + (1 / 5 : ℝ) * ui)
    (hb_botL : ui ≤ 1 / 2 → 63 / 10 - (9 / 5 : ℝ) * ui ≤ b2i)
    (hb_botR : 1 / 2 ≤ ui → 27 / 5 + (11 / 10 : ℝ) * (ui - 1 / 2) ≤ b2i)
    (hOff : OffKSBoundsD5 L_I L_M) (n i : ℕ) :
    let t := statT p q
    let b4i := 1 + (2 / 7 : ℝ) * ui
    b2i * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 +
      b4i * ladderD d p q n i 4 + (1 / 5 : ℝ) * ladderMk d p q n i 2 * edgeM2 d p q n ≤
      L_M * (t ^ 2 - 2) * (ladderMk d p q n i 2 * edgeM2 d p q n) := by
  intro t b4i
  rcases hOff with ⟨_, hM_off⟩
  have hd_ge : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have ht0 : 0 ≤ t := le_trans (Real.sqrt_nonneg 2) ht_lo
  have h := ladderD_lincomb_le_const (d := d) hp0 hq0 hpq n i b2i (-2 * t) b4i
    (L_M * (t ^ 2 - 2) - 1 / 5) fun a b => by
      have hb := tricritical_box_bounds (d := d) hp0 hq0 hpq hqp h4q hθ34 n i a b
      have hM := hM_off ui b2i t (ladderX d p q n i a) (edgeX d p q n b)
        hui0 hui1 hb_top hb_botL hb_botR ht_lo ht_le2 hb.1 hb.2.1 hb.2.2.2.2
        (ladderX_support_q1_general hp0 hq0 hpq n i a)
        (q5_of_qd hd_ge ht0 (edgeX_support_qd_off_ks (by omega) hp0 hq0 hpq hks_hi n b))
      dsimp [b4i]; linarith
  linarith

/-- Cauchy–Schwarz quadratic completion for the off-KS `d ≥ 5` remainder. -/
private lemma rgLogPsi5_quad_cs_bound {d : ℕ} {p q dS B_rem : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) (hB : 0 < B_rem) (n : ℕ) :
    -4 * dS * (statT p q * edgeM3 d p q n) - B_rem * edgeM4 d p q n ≤
      8 * dS ^ 2 * edgeM2 d p q n / B_rem +
      4 * (statT p q ^ 2 - 2) * dS ^ 2 * edgeM2 d p q n / B_rem := by
  set M2 := edgeM2 d p q n; set M3 := edgeM3 d p q n; set M4 := edgeM4 d p q n; set t := statT p q
  rw [show 8 * dS ^ 2 * M2 / B_rem + 4 * (t ^ 2 - 2) * dS ^ 2 * M2 / B_rem =
    4 * t ^ 2 * dS ^ 2 * M2 / B_rem by ring, le_div_iff₀ hB]
  have hM2_nn : 0 ≤ M2 := edgeM2_nonneg (d := d) hp0 hq0 hpq n
  have hCS := edgeM3_sq_le_M2_mul_M4 (d := d) hp0 hq0 hpq n
  rcases eq_or_lt_of_le (edgeM4_nonneg (d := d) hp0 hq0 hpq n) with hM4_0 | hM4_pos
  · have hM3_0 : M3 = 0 := sq_eq_zero_iff.mp (le_antisymm
      (by rw [← hM4_0, mul_zero] at hCS; exact hCS) (sq_nonneg M3))
    dsimp only [M4]; rw [← hM4_0, hM3_0]; ring_nf; positivity
  · have htM3_sq : (t * M3) ^ 2 ≤ t ^ 2 * M2 * M4 := by rw [mul_pow]; nlinarith [sq_nonneg t, hCS]
    have hmul : 0 ≤ M4 *
        (B_rem ^ 2 * M4 + 4 * B_rem * dS * (t * M3) + 4 * t ^ 2 * dS ^ 2 * M2) := by
      rw [show M4 * (B_rem ^ 2 * M4 + 4 * B_rem * dS * (t * M3) + 4 * t ^ 2 * dS ^ 2 * M2) =
        (B_rem * M4 + 2 * dS * (t * M3)) ^ 2 +
          4 * dS ^ 2 * (t ^ 2 * M2 * M4 - (t * M3) ^ 2) by ring]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (by linarith))
    have hpos : 0 ≤ B_rem ^ 2 * M4 + 4 * B_rem * dS * (t * M3) + 4 * t ^ 2 * dS ^ 2 * M2 := by
      by_contra hlt; push Not at hlt; nlinarith only [hmul, hlt, hM4_pos]
    linarith

set_option maxHeartbeats 1600000 in
/-- **Zero-Gauge Off-KS One-Step `rgLogPsi5` Contraction (`d ≥ 5`):**
`rgLogPsi5(n + 1) - rgLogPsi5(n) ≤ -(1 / 4000) (d M₂)² + C₁ ε M₂ + 128 Δ`! -/
private lemma rgLogPsi5_step_off_ks {d : ℕ} (hd : 5 ≤ d) {p q C2 L_I L_M : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hqp : q ≤ p) (h4q : p ≤ 4 * q)
    (hθ34 : 1 - p - q ≤ 3 / 4) (hks_hi : (d : ℝ) * (1 - p - q) ^ 2 ≤ 1)
    (ht_lo : Real.sqrt 2 ≤ statT p q) (hε_le : statT p q ^ 2 - 2 ≤ 1 / 100000)
    (hC2 : 1 ≤ C2) (hLI : 1 ≤ L_I) (hLM : 1 ≤ L_M)
    (hK2 : ∀ t x y : ℝ, 0 ≤ t → t ≤ 2 → |x| ≤ 2 → |y| ≤ 2 → (1 / 4 : ℝ) ≤ 1 + x * y →
      |kernQ2 t x y| ≤ C2) (hOff : OffKSBoundsD5 L_I L_M)
    (n : ℕ) (hM2_pos : 0 < edgeM2 d p q n) (hM2'_pos : 0 < edgeM2 d p q (n + 1)) :
    let ε := statT p q ^ 2 - 2
    let Δ := 1 - (d : ℝ) * (1 - p - q) ^ 2
    let C₁ := 16 * (d : ℝ) ^ 2 * (L_I * C2 + L_M + C2)
    rgLogPsi5 d p q (n + 1) - rgLogPsi5 d p q n ≤
      -(1 / 4000 : ℝ) * ((d : ℝ) * edgeM2 d p q n) ^ 2 + C₁ * ε * edgeM2 d p q n + 128 * Δ := by
  intro ε Δ C₁; have hI_off := hOff.1
  have hd_ge : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hdm1_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := Nat.cast_sub (by omega : 1 ≤ d)
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hsd_ne : Real.sqrt d ≠ 0 := hsd_pos.ne'
  have hsd_sq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd_pos.le
  have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M2 := edgeM2 d p q n; set M3 := edgeM3 d p q n; set M4 := edgeM4 d p q n
  set s := (d : ℝ) * M2; set t := statT p q; set lam := rgLam5 d
  have ht0 : 0 ≤ t := le_trans (Real.sqrt_nonneg 2) ht_lo
  have hε0 : 0 ≤ ε := by dsimp [ε]; nlinarith only [ht_lo, h2_sq, Real.sqrt_nonneg 2]
  have ht_le2 : t ≤ 2 := by dsimp [ε, t] at hε_le; nlinarith [ht0]
  have hs0 : 0 < s := mul_pos hd_pos hM2_pos; have hlam_nn : 0 ≤ lam := rgLam5_nonneg hd
  have hs1 : s ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (edgeM2_le_inv_d_off_ks (by omega) hp0 hq0 hpq hks_hi n)
      hd_pos.le
    rw [mul_one_div_cancel hd_ne] at this; exact this
  set M2_ks := ksProxyM2 d p q n; set M3_ks := ksProxyM3 d p q n; set M4_ks := ksProxyM4 d p q n
  have ⟨_, hM_i2_lb⟩ := ladderM2_lower_exp_off_ks_d5 hd hp0 hq0 hpq hqp h4q hθ34 hks_hi n hM2_pos
  have hM2_ks_pos : 0 < M2_ks := ksProxyM2_pos (by omega) hp0 hq0 hpq hM2'_pos
  set logPsi_ks := Real.log M2_ks +
    (Real.sqrt d + 1) * ((63 / 10 : ℝ) * M2_ks - 2 * Real.sqrt d * t * M3_ks + (d : ℝ) * M4_ks) +
    lam * (d : ℝ) * M2_ks
  have hproxy_gap : rgLogPsi5 d p q (n + 1) ≤ logPsi_ks + 128 * Δ := by
    have hp := resonant_rgLogPsi_le_ksProxy (d := d) (by omega)
      (a2 := (63 / 10 : ℝ) * (Real.sqrt d + 1) + lam * (d : ℝ)) (a4 := (Real.sqrt d + 1) * (d : ℝ))
      hp0 hq0 hpq hqp h4q hθ34 hks_hi ht_le2 (by positivity) (by positivity) hM2'_pos
    dsimp only at hp; unfold rgLogPsi5 rgPhi5; dsimp [logPsi_ks, M2_ks, M3_ks, M4_ks, lam, t, Δ]
    linarith
  have hM2_ks_eq : M2_ks =
      M2 + (1 / (d : ℝ)) * ∑ i ∈ Finset.range (d - 1), ladderD d p q n i 2 := by
    linarith [ksProxyM2_sub (by omega : 2 ≤ d) p q n]
  have hM3_ks_eq : M3_ks = (1 / Real.sqrt d) * M3 +
      (1 / ((d : ℝ) * Real.sqrt d)) * ∑ i ∈ Finset.range (d - 1), ladderD d p q n i 3 := by
    linarith [ksProxyM3_sub (by omega : 2 ≤ d) p q n]
  have hM4_ks_eq : M4_ks = (1 / (d : ℝ)) * M4 +
      (1 / (d : ℝ) ^ 2) * ∑ i ∈ Finset.range (d - 1), ladderD d p q n i 4 := by
    linarith [ksProxyM4_sub (by omega : 2 ≤ d) p q n]
  have ⟨hE_Brem_pos, hE_rat, hE_floor⟩ := lemma_E_closure_d5 hd hs0 hs1
  set c := rgC5 d; set ares := (Real.sqrt d + 1) / (d : ℝ)
  have ⟨hc_lo, hc_hi⟩ := rgC5_bounds hd; have hc_pos : 0 < c := by dsimp [c]; linarith
  have hc_le_d : c ≤ (d : ℝ) := rgC5_le_d hd
  have hares_pos : 0 < ares := by dsimp [ares]; positivity
  have hares_le1 : ares ≤ 1 := by
    dsimp [ares]; rw [div_le_one hd_pos]; nlinarith only [hsd_sq, hd_ge, hsd_pos]
  set q_rg := 1 - c * s / (d : ℝ)
  set dS := ((1 + lam * s) / (d : ℝ)) * rgP5 d s - ((d : ℝ) - 1) / 2
  set B_rem := (Real.sqrt d + 1) * ((d : ℝ) - 1) - (81 / 14 : ℝ) * (((d : ℝ) - 1) / 2 + dS)
  set contr := (1 / 5 : ℝ) * ((1 - Real.exp (-2 * s)) / (2 * s)) * (s / (d : ℝ)) ^ 2 *
    (ares * ((d : ℝ) * ((d : ℝ) - 1) / 2) +
      ((1 + lam * s) / (c * s)) * ((d : ℝ) * ((d : ℝ) - 1) / 2 - rgP5 d s))
  have hq_nn : 0 ≤ q_rg := by
    dsimp [q_rg]; rw [sub_nonneg, div_le_one hd_pos]; nlinarith only [hc_le_d, hc_pos, hs0, hs1]
  have hq_le1 : q_rg ≤ 1 := by dsimp [q_rg]; linarith [show 0 ≤ c * s / (d : ℝ) by positivity]
  let c1 : ℝ := (1 + lam * s) / (d : ℝ)
  let w_μ : ℕ → ℝ := fun i => c1 * q_rg ^ (d - 2 - i)
  let w_A : ℕ → ℝ := fun i => ((1 + lam * s) / (c * s)) * (1 - q_rg ^ (d - 2 - i))
  have h1p_nn : 0 ≤ 1 + lam * s := by positivity
  have hw_μ_nn : ∀ i, 0 ≤ w_μ i := fun i =>
    mul_nonneg (div_nonneg h1p_nn hd_pos.le) (pow_nonneg hq_nn _)
  have h1p_le4 : 1 + lam * s ≤ 4 := by
    have hlam_le3 : lam ≤ 3 := by
      dsimp [lam, rgLam5]
      have hdiv : rgC5 d * ((d : ℝ) - 2) / (3 * (d : ℝ)) =
          (rgC5 d / 3) * (((d : ℝ) - 2) / (d : ℝ)) := by ring
      rw [hdiv]
      linarith [mul_le_mul (show rgC5 d / 3 ≤ 32 / 15 by linarith [hc_hi])
        ((div_le_one hd_pos).mpr (by linarith : (d : ℝ) - 2 ≤ d))
        (div_nonneg (by linarith) hd_pos.le) (by norm_num)]
    nlinarith only [hlam_le3, hlam_nn, hs0, hs1]
  have hw_μ_le : ∀ i, w_μ i ≤ 4 / (d : ℝ) := fun i =>
    (mul_le_mul_of_nonneg_left (pow_le_one₀ hq_nn hq_le1) (div_nonneg h1p_nn hd_pos.le)).trans
      (by linarith [div_le_div_of_nonneg_right h1p_le4 hd_pos.le])
  have hw_A_le : ∀ i, w_A i ≤ 4 := fun i => by
    dsimp [w_A]
    have hB : ∀ m : ℕ, 1 - (m : ℝ) * (c * s / (d : ℝ)) ≤ (1 - c * s / (d : ℝ)) ^ m := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
          rw [pow_succ]; push_cast
          linarith [mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 - c * s / (d : ℝ) by linarith),
            show 0 ≤ (m : ℝ) * (c * s / (d : ℝ)) ^ 2 by positivity,
            show (1 - (m : ℝ) * (c * s / (d : ℝ))) * (1 - c * s / (d : ℝ)) =
              1 - ((m : ℝ) + 1) * (c * s / (d : ℝ)) + (m : ℝ) * (c * s / (d : ℝ)) ^ 2 by ring]
    have hm := mul_le_mul_of_nonneg_left (by linarith [hB (d - 2 - i)] :
      1 - q_rg ^ (d - 2 - i) ≤ ((d - 2 - i : ℕ) : ℝ) * (c * s / (d : ℝ)))
      (show 0 ≤ (1 + lam * s) / (c * s) by positivity)
    have hcancel : (1 + lam * s) / (c * s) * (((d - 2 - i : ℕ) : ℝ) * (c * s / (d : ℝ))) =
        (1 + lam * s) * (((d - 2 - i : ℕ) : ℝ) / (d : ℝ)) := by
      field_simp [hd_ne, hc_pos.ne', hs0.ne']
    have hle1 : ((d - 2 - i : ℕ) : ℝ) / (d : ℝ) ≤ 1 :=
      (div_le_one hd_pos).mpr (by exact_mod_cast (show d - 2 - i ≤ d by omega))
    nlinarith only [hm, hcancel, hle1, h1p_le4, h1p_nn]
  have hw_Ico : ∀ i ∈ Finset.range (d - 1),
      ∑ j ∈ Finset.Ico (i + 1) (d - 1), w_μ j = w_A i := fun i hi => by
    have hi_lt : i < d - 1 := Finset.mem_range.mp hi
    rw [show ∑ j ∈ Finset.Ico (i + 1) (d - 1), w_μ j =
      c1 * ∑ j ∈ Finset.Ico (i + 1) (d - 1), q_rg ^ (d - 1 - 1 - j) by
      dsimp [w_μ]; rw [← Finset.mul_sum]; congr 1]
    have hdiv : ∑ j ∈ Finset.Ico (i + 1) (d - 1), q_rg ^ (d - 1 - 1 - j) =
        (1 - q_rg ^ (d - 2 - i)) / (c * s / (d : ℝ)) := by
      rw [eq_div_iff (by positivity : c * s / (d : ℝ) ≠ 0),
        show c * s / (d : ℝ) = 1 - q_rg by dsimp [q_rg]; ring, mul_comm,
        sum_Ico_pow_rev q_rg hi_lt, show d - 1 - 1 - i = d - 2 - i by omega]
    rw [hdiv]; dsimp [w_A, c1]; field_simp [hd_ne, hc_pos.ne', hs0.ne']
  have hw_A_nn : ∀ i ∈ Finset.range (d - 1), 0 ≤ w_A i := fun i hi => by
    rw [← hw_Ico i hi]; exact Finset.sum_nonneg fun j _ => hw_μ_nn j
  have hw_A_le0 : ∀ i ∈ Finset.range (d - 1), w_A i ≤ w_A 0 := fun i hi => by
    have hi_lt : i < d - 1 := Finset.mem_range.mp hi
    dsimp [w_A]
    exact mul_le_mul_of_nonneg_left
      (by linarith [pow_le_pow_of_le_one hq_nn hq_le1 (show d - 2 - i ≤ d - 2 by omega)])
      (div_nonneg h1p_nn (mul_pos hc_pos hs0).le)
  have hw_split : ∀ i, w_μ i / M2 + c * w_A i = 1 / s + lam := fun i => by
    dsimp [w_μ, w_A, c1]; rw [show M2 = s / (d : ℝ) by dsimp [s]; field_simp [hd_ne]]
    field_simp [hd_ne, hc_pos.ne', hs0.ne']; ring
  have hS_weight : ∑ j ∈ Finset.range (d - 1), ((j + 1 : ℕ) : ℝ) * w_μ j =
      ((d : ℝ) - 1) / 2 + dS := by
    rw [show ∑ j ∈ Finset.range (d - 1), ((j + 1 : ℕ) : ℝ) * w_μ j = c1 * rgP5 d s by
      dsimp [w_μ]; unfold rgP5; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
    dsimp [c1, dS]; ring
  have hsum_id : ∑ i ∈ Finset.range (d - 1), ((i + 1 : ℕ) : ℝ) * (ares + w_A i) =
      ares * ((d : ℝ) * ((d : ℝ) - 1) / 2) +
        ((1 + lam * s) / (c * s)) * ((d : ℝ) * ((d : ℝ) - 1) / 2 - rgP5 d s) := by
    have h1_idx : ∑ i ∈ Finset.range (d - 1), ((i + 1 : ℕ) : ℝ) =
        (d : ℝ) * ((d : ℝ) - 1) / 2 := by rw [sum_range_succ_cast, hdm1_cast]; ring
    have hsub : ∑ i ∈ Finset.range (d - 1), ((i + 1 : ℕ) : ℝ) * (1 - q_rg ^ (d - 2 - i)) =
        (d : ℝ) * ((d : ℝ) - 1) / 2 - rgP5 d s := by
      unfold rgP5; rw [← h1_idx, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by dsimp [q_rg]; ring
    rw [show ∑ i ∈ Finset.range (d - 1), ((i + 1 : ℕ) : ℝ) * (ares + w_A i) =
        ares * (∑ i ∈ Finset.range (d - 1), ((i + 1 : ℕ) : ℝ)) +
        ((1 + lam * s) / (c * s)) *
          (∑ i ∈ Finset.range (d - 1), ((i + 1 : ℕ) : ℝ) * (1 - q_rg ^ (d - 2 - i))) by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by dsimp [w_A]; ring, h1_idx, hsub]
  have hM2_k_ub : ∀ k < d, ladderMk d p q n k 2 ≤ 2 * (d : ℝ) * C2 * M2 := fun k hk =>
    ladderMk_two_le_two_mul_C2 hp0 hq0 hpq hqp h4q hθ34 hC2 hK2 n k hk
  have hlog_ks : Real.log M2_ks - Real.log M2 ≤
      (1 / s) * ∑ i ∈ Finset.range (d - 1), ladderD d p q n i 2 := by
    rw [← Real.log_div hM2_ks_pos.ne' hM2_pos.ne']
    have h2 : M2_ks / M2 - 1 = (1 / s) * ∑ i ∈ Finset.range (d - 1), ladderD d p q n i 2 := by
      rw [div_sub_one hM2_pos.ne', show M2_ks - M2 =
        (1 / (d : ℝ)) * ∑ i ∈ Finset.range (d - 1), ladderD d p q n i 2 by linarith [hM2_ks_eq]]
      dsimp [s]; field_simp [hd_ne, hM2_pos.ne']
    linarith [Real.log_le_sub_one_of_pos (div_pos hM2_ks_pos hM2_pos)]
  have hPhi_diff : (logPsi_ks - Real.log M2_ks) - rgPhi5 d p q n =
      ares * ∑ i ∈ Finset.range (d - 1),
        ((63 / 10 : ℝ) * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 + ladderD d p q n i 4) +
      2 * ((d : ℝ) - 1) * (t * M3) - (Real.sqrt d + 1) * ((d : ℝ) - 1) * M4 +
      lam * ∑ i ∈ Finset.range (d - 1), ladderD d p q n i 2 := by
    have hsum_lin : ∑ i ∈ Finset.range (d - 1),
        ((63 / 10 : ℝ) * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 + ladderD d p q n i 4) =
        (63 / 10 : ℝ) * (∑ i ∈ Finset.range (d - 1), ladderD d p q n i 2) -
        2 * t * (∑ i ∈ Finset.range (d - 1), ladderD d p q n i 3) +
        (∑ i ∈ Finset.range (d - 1), ladderD d p q n i 4) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum_lin]; unfold rgPhi5; dsimp [logPsi_ks, ares, lam]
    rw [hM2_ks_eq, hM3_ks_eq, hM4_ks_eq,
      show (d : ℝ) - 1 = (Real.sqrt d - 1) * (Real.sqrt d + 1) by nlinarith only [hsd_sq]]
    field_simp [hd_ne, hsd_ne]; ring_nf
    rw [show Real.sqrt d ^ 3 = Real.sqrt d ^ 2 * Real.sqrt d by ring, hsd_sq]; ring
  set θ_leaf := (-2 * t * M3 + (9 / 2 : ℝ) * M4) / M2
  have hθ_bounds : -(4 / 9 : ℝ) - (2 / 9 : ℝ) * ε ≤ θ_leaf ∧ θ_leaf ≤ 13 / 2 - c :=
    edgeM2_weighted_quad_bounds (d := d) (c3 := -2 * t) (c4 := 9 / 2) hp0 hq0 hpq hM2_pos
      fun a => by
        have h := leaf_shift_pointwise_d5_off_ks hd ht0 (by dsimp [ε, t] at hε_le; linarith)
          (edgeX_support_qd_off_ks (by omega) hp0 hq0 hpq hks_hi n a)
        exact ⟨by linarith, by linarith⟩
  set θ_cl := max (-(4 / 9 : ℝ)) θ_leaf
  have hθcl_lo : -(4 / 9 : ℝ) ≤ θ_cl := le_max_left _ _
  have hθcl_hi : θ_cl ≤ 13 / 2 - c := max_le (by dsimp [c]; linarith [hc_hi]) hθ_bounds.2
  have hθ_gap : |θ_leaf - θ_cl| ≤ (2 / 9 : ℝ) * ε := by
    dsimp [θ_cl]
    rcases le_total (-(4 / 9 : ℝ)) θ_leaf with hle | hlt
    · rw [max_eq_right hle, sub_self, abs_zero]; positivity
    · rw [max_eq_left hlt, abs_of_nonpos (by linarith)]; linarith [hθ_bounds.1]
  have hHolder_sum :
      ∑ j ∈ Finset.range (d - 1), (w_μ j / M2) * ladderD d p q n j 2 ≤
      -4 * (((d : ℝ) - 1) / 2 + dS) * (t * M3) +
      (81 / 14 : ℝ) * (((d : ℝ) - 1) / 2 + dS) * M4 +
      ∑ i ∈ Finset.range (d - 1), w_A i *
        (θ_leaf * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 +
          (9 / 7 : ℝ) * ladderD d p q n i 4) +
      8 * (d : ℝ) * L_I * C2 * ε * M2 := by
    have hpt : ∀ j ∈ Finset.range (d - 1),
        (w_μ j / M2) * ladderD d p q n j 2 ≤
        w_μ j * (-2 * t * ladderMk d p q n j 3 + (9 / 7 : ℝ) * ladderMk d p q n j 4 +
          θ_leaf * ladderMk d p q n j 2) + 8 * L_I * C2 * ε * M2 := fun j hj => by
      have hj_d : j < d := by have := Finset.mem_range.mp hj; omega
      have hA_raw := ladderD_two_le_quad_bound (d := d) hp0 hq0 hpq n j
        (-2 * t) (-2 * t) (9 / 7) (9 / 2) (L_I * ε) fun a b => by
        have hb := tricritical_box_bounds (d := d) hp0 hq0 hpq hqp h4q hθ34 n j a b
        have hI := hI_off t (ladderX d p q n j a) (edgeX d p q n b) ht_lo ht_le2
          hb.1 hb.2.1 hb.2.2.2.2 (ladderX_support_q1_general hp0 hq0 hpq n j a)
          (q5_of_qd hd_ge ht0 (edgeX_support_qd_off_ks (by omega) hp0 hq0 hpq hks_hi n b))
        dsimp [ε, t] at hI ⊢; linarith
      have h1 := mul_le_mul_of_nonneg_left (by linarith [hA_raw] :
        ladderD d p q n j 2 + 2 * t * (ladderMk d p q n j 3 * M2 + ladderMk d p q n j 2 * M3) -
          (9 / 7 : ℝ) * ladderMk d p q n j 4 * M2 - (9 / 2 : ℝ) * ladderMk d p q n j 2 * M4 ≤
        L_I * ε * (ladderMk d p q n j 2 * M2)) (div_nonneg (hw_μ_nn j) hM2_pos.le)
      have hrew : (w_μ j / M2) * (ladderD d p q n j 2 +
          2 * t * (ladderMk d p q n j 3 * M2 + ladderMk d p q n j 2 * M3) -
          (9 / 7 : ℝ) * ladderMk d p q n j 4 * M2 - (9 / 2 : ℝ) * ladderMk d p q n j 2 * M4) =
          (w_μ j / M2) * ladderD d p q n j 2 -
          w_μ j * (-2 * t * ladderMk d p q n j 3 + (9 / 7 : ℝ) * ladderMk d p q n j 4 +
            θ_leaf * ladderMk d p q n j 2) := by
        dsimp [θ_leaf]; field_simp [hM2_pos.ne']; ring
      have herr : (w_μ j / M2) * (L_I * ε * (ladderMk d p q n j 2 * M2)) ≤
          8 * L_I * C2 * ε * M2 := by
        rw [show (w_μ j / M2) * (L_I * ε * (ladderMk d p q n j 2 * M2)) =
            w_μ j * ladderMk d p q n j 2 * (L_I * ε) by field_simp [hM2_pos.ne']]
        have hm1 : w_μ j * ladderMk d p q n j 2 ≤ 8 * C2 * M2 :=
          (mul_le_mul (hw_μ_le j) (hM2_k_ub j hj_d) (Finset.sum_nonneg fun a _ =>
            mul_nonneg (ladderMu_pos (d := d) hp0 hq0 hpq n j a).le (sq_nonneg _))
            (by positivity)).trans_eq (by field_simp [hd_ne]; ring)
        exact (mul_le_mul_of_nonneg_right hm1 (by positivity)).trans_eq (by ring)
      linarith
    have hsum1 := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      hdm1_cast] at hsum1
    have htel : ∀ m : ℕ, ∑ j ∈ Finset.range (d - 1), w_μ j * ladderMk d p q n j m =
        (((d : ℝ) - 1) / 2 + dS) * edgePhiX d p q (fun x => x ^ m) n +
        ∑ i ∈ Finset.range (d - 1), w_A i * ladderD d p q n i m := fun m => by
      rw [show ∑ j ∈ Finset.range (d - 1), w_μ j * ladderMk d p q n j m =
          (∑ j ∈ Finset.range (d - 1), ((j + 1 : ℕ) : ℝ) * w_μ j) *
            edgePhiX d p q (fun x => x ^ m) n +
          ∑ j ∈ Finset.range (d - 1), w_μ j * ∑ i ∈ Finset.range j, ladderD d p q n i m by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by
          rw [ladderMk_eq_telescope d p q n m j]; push_cast; ring, hS_weight]
      congr 1; simp_rw [Finset.mul_sum]; rw [sum_range_sum_range_swap]
      exact Finset.sum_congr rfl fun i hi => by rw [← Finset.sum_mul, hw_Ico i hi]
    have hθM2 : θ_leaf * M2 = (9 / 2 : ℝ) * M4 - 2 * t * M3 := by
      dsimp [θ_leaf]; field_simp [hM2_pos.ne']; ring
    have hrhs_eq : ∑ j ∈ Finset.range (d - 1), w_μ j *
        (-2 * t * ladderMk d p q n j 3 + (9 / 7 : ℝ) * ladderMk d p q n j 4 +
          θ_leaf * ladderMk d p q n j 2) =
        -4 * (((d : ℝ) - 1) / 2 + dS) * (t * M3) +
        (81 / 14 : ℝ) * (((d : ℝ) - 1) / 2 + dS) * M4 +
        ∑ i ∈ Finset.range (d - 1), w_A i *
          (θ_leaf * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 +
            (9 / 7 : ℝ) * ladderD d p q n i 4) := by
      rw [show ∑ j ∈ Finset.range (d - 1), w_μ j *
            (-2 * t * ladderMk d p q n j 3 + (9 / 7 : ℝ) * ladderMk d p q n j 4 +
              θ_leaf * ladderMk d p q n j 2) =
          (-2 * t) * (∑ j ∈ Finset.range (d - 1), w_μ j * ladderMk d p q n j 3) +
          (9 / 7 : ℝ) * (∑ j ∈ Finset.range (d - 1), w_μ j * ladderMk d p q n j 4) +
          θ_leaf * (∑ j ∈ Finset.range (d - 1), w_μ j * ladderMk d p q n j 2) by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring,
        show ∑ i ∈ Finset.range (d - 1), w_A i *
            (θ_leaf * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 +
              (9 / 7 : ℝ) * ladderD d p q n i 4) =
          θ_leaf * (∑ i ∈ Finset.range (d - 1), w_A i * ladderD d p q n i 2) -
          2 * t * (∑ i ∈ Finset.range (d - 1), w_A i * ladderD d p q n i 3) +
          (9 / 7 : ℝ) * (∑ i ∈ Finset.range (d - 1), w_A i * ladderD d p q n i 4) by
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring, htel 2, htel 3, htel 4]
      change (-2 * t) * ((((d : ℝ) - 1) / 2 + dS) * M3 + _) +
        (9 / 7 : ℝ) * ((((d : ℝ) - 1) / 2 + dS) * M4 + _) +
        θ_leaf * ((((d : ℝ) - 1) / 2 + dS) * M2 + _) = _
      linear_combination (((d : ℝ) - 1) / 2 + dS) * hθM2
    linarith [hsum1, hrhs_eq, mul_le_mul_of_nonneg_right (show (d : ℝ) - 1 ≤ d by linarith)
      (show 0 ≤ 8 * L_I * C2 * ε * M2 by positivity)]
  have ⟨hbotL0, hbotR0⟩ := hull_bottom_edge_d5 hd hs0 hs1
  have hShared_sum :
      ∑ i ∈ Finset.range (d - 1),
        (ares * ((63 / 10 : ℝ) * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 +
            ladderD d p q n i 4) +
          w_A i * ((c + θ_leaf) * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 +
            (9 / 7 : ℝ) * ladderD d p q n i 4)) ≤
      -contr + 16 * (d : ℝ) ^ 2 * (L_M + C2) * ε * M2 := by
    have hpt_i : ∀ i ∈ Finset.range (d - 1),
        ares * ((63 / 10 : ℝ) * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 +
            ladderD d p q n i 4) +
          w_A i * ((c + θ_leaf) * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 +
            (9 / 7 : ℝ) * ladderD d p q n i 4) ≤
        -(1 / 5 : ℝ) * (ares + w_A i) * ladderMk d p q n i 2 * M2 +
          16 * (d : ℝ) * (L_M + C2) * ε * M2 := fun i hi => by
      set Wi := ares + w_A i
      have hWi_pos : 0 < Wi := by linarith [hw_A_nn i hi]
      have hWi_le5 : Wi ≤ 5 := by dsimp [Wi]; linarith [hares_le1, hw_A_le i]
      set ui := w_A i / Wi
      have hui0 : 0 ≤ ui := div_nonneg (hw_A_nn i hi) hWi_pos.le
      have hui1 : ui ≤ 1 := (div_le_one hWi_pos).mpr (by dsimp [Wi]; linarith)
      set b2i := 63 / 10 + (c + θ_cl - 63 / 10) * ui
      have hb_top : b2i ≤ 63 / 10 + (1 / 5 : ℝ) * ui := by
        dsimp [b2i]; nlinarith only [hθcl_hi, hui0]
      have hb_botL : ui ≤ 1 / 2 → 63 / 10 - (9 / 5 : ℝ) * ui ≤ b2i := fun _ => by
        dsimp [b2i]; have := hbotL0 ui hui0; nlinarith only [this, hθcl_lo, hui0]
      have hb_botR : 1 / 2 ≤ ui → 27 / 5 + (11 / 10 : ℝ) * (ui - 1 / 2) ≤ b2i :=
        fun huiR => by
          set u0 := w_A 0 / (ares + w_A 0)
          have hu_le : ui ≤ u0 := by
            dsimp [ui, u0, Wi]
            rw [div_le_div_iff₀ hWi_pos (by linarith [hw_A_nn 0 (Finset.mem_range.mpr (by omega))])]
            nlinarith only [hw_A_le0 i hi, hares_pos]
          have h0_ok : 27 / 5 + (11 / 10 : ℝ) * (u0 - 1 / 2) ≤
              63 / 10 + (c - 4 / 9 - 63 / 10) * u0 := hbotR0 (huiR.trans hu_le)
          have hdec : 27 / 5 + (11 / 10 : ℝ) * (ui - 1 / 2) ≤
              63 / 10 + (c - 4 / 9 - 63 / 10) * ui := by
            nlinarith only [h0_ok, hu_le, hc_hi]
          dsimp [b2i]; nlinarith only [hdec, hθcl_lo, hui0]
      set b4i := 1 + (2 / 7 : ℝ) * ui
      have hM_int : b2i * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 +
          b4i * ladderD d p q n i 4 + (1 / 5 : ℝ) * ladderMk d p q n i 2 * M2 ≤
          L_M * ε * (ladderMk d p q n i 2 * M2) :=
        rgLogPsi5_master_int_step hd hp0 hq0 hpq hqp h4q hθ34 hks_hi ht_lo ht_le2
          hui0 hui1 hb_top hb_botL hb_botR hOff n i
      have hWi_ne : ares + w_A i ≠ 0 := hWi_pos.ne'
      have hrewL : Wi * (b2i * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 +
          b4i * ladderD d p q n i 4 + (1 / 5 : ℝ) * ladderMk d p q n i 2 * M2) =
          ares * ((63 / 10 : ℝ) * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 +
            ladderD d p q n i 4) +
          w_A i * ((c + θ_cl) * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 +
            (9 / 7 : ℝ) * ladderD d p q n i 4) +
          (1 / 5 : ℝ) * Wi * ladderMk d p q n i 2 * M2 := by
        dsimp [b2i, b4i, Wi, ui]; field_simp [hWi_ne]; ring
      have hM_le1 := ladderMk_two_le_one (d := d) hp0 hq0 hpq n i
      have herr1 : Wi * (L_M * ε * (ladderMk d p q n i 2 * M2)) ≤ 5 * L_M * ε * M2 := by
        have h1 : ladderMk d p q n i 2 * M2 ≤ M2 := by nlinarith only [hM_le1, hM2_pos]
        exact (mul_le_mul hWi_le5 (mul_le_mul_of_nonneg_left h1 (by positivity))
          (mul_nonneg (by positivity) (mul_nonneg (Finset.sum_nonneg fun a _ =>
            mul_nonneg (ladderMu_pos (d := d) hp0 hq0 hpq n i a).le (sq_nonneg _)) hM2_pos.le))
          (by norm_num)).trans_eq (by ring)
      have herr2 : w_A i * ((θ_leaf - θ_cl) * ladderD d p q n i 2) ≤ 2 * C2 * ε * M2 := by
        have hD1 : |ladderD d p q n i 2| ≤ C2 * M2 := by
          linarith [ladderD_two_abs_le (d := d) hp0 hq0 hpq hqp h4q hθ34 hK2 n i,
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hM_le1 (show 0 ≤ C2 by linarith)) hM2_pos.le]
        have h1 : |(θ_leaf - θ_cl) * ladderD d p q n i 2| ≤ ((2 / 9 : ℝ) * ε) * (C2 * M2) := by
          rw [abs_mul]; exact mul_le_mul hθ_gap hD1 (abs_nonneg _) (by positivity)
        have h2 := mul_le_mul_of_nonneg_right (hw_A_le i)
          (by positivity : 0 ≤ ((2 / 9 : ℝ) * ε) * (C2 * M2))
        linarith [mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) (hw_A_nn i hi), h2,
          show 0 ≤ C2 * ε * M2 by positivity]
      linarith [mul_le_mul_of_nonneg_left hM_int hWi_pos.le, hrewL, herr1, herr2,
        mul_le_mul_of_nonneg_right (show (5 : ℝ) ≤ 16 * (d : ℝ) by linarith)
          (show 0 ≤ L_M * ε * M2 by positivity),
        mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ 16 * (d : ℝ) by linarith)
          (show 0 ≤ C2 * ε * M2 by positivity)]
    have hsum_pt := (Finset.sum_le_sum hpt_i).trans_eq Finset.sum_add_distrib
    have hContr_lb : contr ≤ ∑ i ∈ Finset.range (d - 1),
        (1 / 5 : ℝ) * (ares + w_A i) * ladderMk d p q n i 2 * M2 := by
      have h1 : ∑ i ∈ Finset.range (d - 1),
          (1 / 5 : ℝ) * ((1 - Real.exp (-2 * s)) / (2 * s)) * M2 ^ 2 *
            ((i + 1 : ℕ) : ℝ) * (ares + w_A i) ≤
          ∑ i ∈ Finset.range (d - 1),
            (1 / 5 : ℝ) * (ares + w_A i) * ladderMk d p q n i 2 * M2 :=
        Finset.sum_le_sum fun i hi => by
          linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM_i2_lb i hi)
            (show 0 ≤ (1 / 5 : ℝ) * (ares + w_A i) by linarith [hares_pos, hw_A_nn i hi]))
            hM2_pos.le]
      have hfact : ∑ i ∈ Finset.range (d - 1),
          (1 / 5 : ℝ) * ((1 - Real.exp (-2 * s)) / (2 * s)) * M2 ^ 2 *
            ((i + 1 : ℕ) : ℝ) * (ares + w_A i) = contr := by
        rw [show ∑ i ∈ Finset.range (d - 1),
            (1 / 5 : ℝ) * ((1 - Real.exp (-2 * s)) / (2 * s)) * M2 ^ 2 *
              ((i + 1 : ℕ) : ℝ) * (ares + w_A i) =
            ((1 / 5 : ℝ) * ((1 - Real.exp (-2 * s)) / (2 * s)) * M2 ^ 2) *
              ∑ i ∈ Finset.range (d - 1), ((i + 1 : ℕ) : ℝ) * (ares + w_A i) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, hsum_id]
        dsimp [contr]; rw [show M2 = s / (d : ℝ) by dsimp [s]; field_simp [hd_ne]]
      linarith
    have hneg_sum : ∑ i ∈ Finset.range (d - 1),
        -(1 / 5 : ℝ) * (ares + w_A i) * ladderMk d p q n i 2 * M2 =
        -(∑ i ∈ Finset.range (d - 1),
          (1 / 5 : ℝ) * (ares + w_A i) * ladderMk d p q n i 2 * M2) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    have herr_sum : ∑ _i ∈ Finset.range (d - 1), 16 * (d : ℝ) * (L_M + C2) * ε * M2 ≤
        16 * (d : ℝ) ^ 2 * (L_M + C2) * ε * M2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hdm1_cast]
      linarith [mul_le_mul_of_nonneg_right (show (d : ℝ) - 1 ≤ (d : ℝ) by linarith)
        (show 0 ≤ 16 * (d : ℝ) * (L_M + C2) * ε * M2 by positivity)]
    linarith [hsum_pt, hneg_sum, hContr_lb, herr_sum]
  have hStep_quad : logPsi_ks - rgLogPsi5 d p q n ≤
      -4 * dS * (t * M3) - B_rem * M4 - contr + C₁ * ε * M2 := by
    have hD2_split : (1 / s + lam) * ∑ i ∈ Finset.range (d - 1), ladderD d p q n i 2 =
        (∑ j ∈ Finset.range (d - 1), (w_μ j / M2) * ladderD d p q n j 2) +
        c * (∑ i ∈ Finset.range (d - 1), w_A i * ladderD d p q n i 2) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← hw_split i]; ring
    have hShared_expand :
        ∑ i ∈ Finset.range (d - 1),
          (ares * ((63 / 10 : ℝ) * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 +
              ladderD d p q n i 4) +
            w_A i * ((c + θ_leaf) * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 +
              (9 / 7 : ℝ) * ladderD d p q n i 4)) =
        ares * (∑ i ∈ Finset.range (d - 1),
          ((63 / 10 : ℝ) * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 +
            ladderD d p q n i 4)) +
        c * (∑ i ∈ Finset.range (d - 1), w_A i * ladderD d p q n i 2) +
        ∑ i ∈ Finset.range (d - 1), w_A i *
          (θ_leaf * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 +
            (9 / 7 : ℝ) * ladderD d p q n i 4) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hC1_le : 8 * (d : ℝ) * L_I * C2 * ε * M2 + 16 * (d : ℝ) ^ 2 * (L_M + C2) * ε * M2 ≤
        C₁ * ε * M2 := by
      dsimp [C₁]
      have hm := mul_le_mul_of_nonneg_right (show 8 * (d : ℝ) ≤ 16 * (d : ℝ) ^ 2 by
        nlinarith only [hd_ge]) (show 0 ≤ L_I * C2 * ε * M2 by positivity)
      linarith
    rw [show logPsi_ks - rgLogPsi5 d p q n =
      (Real.log M2_ks - Real.log M2) + ((logPsi_ks - Real.log M2_ks) - rgPhi5 d p q n) by
      unfold rgLogPsi5; ring, hPhi_diff]
    linarith [hlog_ks, hD2_split, hHolder_sum, hShared_expand, hShared_sum, hC1_le,
      show 2 * ((d : ℝ) - 1) * (t * M3) - (Real.sqrt d + 1) * ((d : ℝ) - 1) * M4 +
        (-4 * (((d : ℝ) - 1) / 2 + dS) * (t * M3) +
          (81 / 14 : ℝ) * (((d : ℝ) - 1) / 2 + dS) * M4) =
        -4 * dS * (t * M3) - B_rem * M4 by dsimp [B_rem]; ring]
  have hQuad_le : -4 * dS * (t * M3) - B_rem * M4 ≤
      8 * dS ^ 2 * (s / (d : ℝ)) / B_rem + 4 * ε * dS ^ 2 * (s / (d : ℝ)) / B_rem := by
    rw [show s / (d : ℝ) = M2 by dsimp [s]; field_simp [hd_ne]]
    exact rgLogPsi5_quad_cs_bound hp0 hq0 hpq hE_Brem_pos n
  have hcontr_ub : contr ≤ 5 * s ^ 2 := by
    have hfac1 : (1 - Real.exp (-2 * s)) / (2 * s) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Real.add_one_le_exp (-2 * s)]
    have hsum_le : ares * ((d : ℝ) * ((d : ℝ) - 1) / 2) +
        ((1 + lam * s) / (c * s)) * ((d : ℝ) * ((d : ℝ) - 1) / 2 - rgP5 d s) ≤ 5 * (d : ℝ) ^ 2 := by
      rw [← hsum_id]
      calc _ ≤ ∑ _i ∈ Finset.range (d - 1), (d : ℝ) * 5 := Finset.sum_le_sum fun i hi => by
            have hi_d : ((i + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by
              have := Finset.mem_range.mp hi; exact_mod_cast (show i + 1 ≤ d by omega)
            exact mul_le_mul hi_d (by linarith [hares_le1, hw_A_le i])
              (by linarith [hares_pos, hw_A_nn i hi]) hd_pos.le
        _ = ((d : ℝ) - 1) * ((d : ℝ) * 5) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hdm1_cast]
        _ ≤ 5 * (d : ℝ) ^ 2 := by nlinarith only [hd_ge]
    have hnn2 : 0 ≤ ares * ((d : ℝ) * ((d : ℝ) - 1) / 2) +
        ((1 + lam * s) / (c * s)) * ((d : ℝ) * ((d : ℝ) - 1) / 2 - rgP5 d s) := by
      rw [← hsum_id]
      exact Finset.sum_nonneg fun i hi => mul_nonneg (Nat.cast_nonneg _)
        (by linarith [hares_pos, hw_A_nn i hi])
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hfac1 (by norm_num : (0 : ℝ) ≤ 1 / 5)) (sq_nonneg (s / (d : ℝ))))
      hsum_le hnn2 (by positivity)
    have hcancel : (1 / 5 : ℝ) * 1 * (s / (d : ℝ)) ^ 2 * (5 * (d : ℝ) ^ 2) = s ^ 2 := by
      field_simp [hd_ne]
    dsimp [contr]; linarith [hmul, hcancel, sq_nonneg s]
  have hε_quad : 4 * ε * dS ^ 2 * (s / (d : ℝ)) / B_rem ≤ (1 / 4000 : ℝ) * s ^ 2 := by
    rw [show 4 * ε * dS ^ 2 * (s / (d : ℝ)) / B_rem =
      (ε / 2) * (8 * dS ^ 2 * (s / (d : ℝ)) / B_rem) by ring]
    have h3 := mul_le_mul_of_nonneg_left
      ((by linarith [hE_rat, hE_floor, sq_nonneg s] :
        8 * dS ^ 2 * (s / (d : ℝ)) / B_rem ≤ contr).trans hcontr_ub) (by linarith : 0 ≤ ε / 2)
    nlinarith only [h3, hε_le, sq_nonneg s]
  linarith [hproxy_gap, hStep_quad, hQuad_le, hE_rat, hE_floor, hε_quad]

/-- **All-`d ≥ 5` Phase-1 Global Trapping Theorem:**
Instantiates `phase1_trap_of_off_ks_step` for every `d ≥ 5`. -/
private lemma phase1_trap_all_d_ge_5 {d : ℕ} (hd : 5 ≤ d) {C_tgt : ℝ} (hC_tgt : 0 < C_tgt) :
    ∃ C_trap > 0, ∃ δ₁ > 0, ∀ q : ℝ, qStarD d - δ₁ < q → q < qStarD d →
      let p := pKS_D d q + C_tgt * (qStarD d - q) ^ 2
      (∀ n : ℕ, 0 < edgeM2 d p q n) →
      ∃ N : ℕ, ∀ k : ℕ, edgeM2 d p q (N + k) ≤ C_trap * (qStarD d - q) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hsd_sq : Real.sqrt (d : ℝ) ^ 2 = d := Real.sq_sqrt hd_pos.le
  obtain ⟨C2, hC2, _, _, _, _, hK⟩ := exists_kernQ_box_bounds
  obtain ⟨L_I, hLI, L_M, hLM, hOff⟩ := exists_off_ks_kernel_lip_d5
  set C₁ : ℝ := 16 * (d : ℝ) ^ 2 * (L_I * C2 + L_M + C2)
  set K_Φ : ℝ := (Real.sqrt (d : ℝ) + 1) * (63 / 10 + 8 * Real.sqrt (d : ℝ) + 4 * (d : ℝ)) +
    rgLam5 d * (d : ℝ)
  have hlam_nn := rgLam5_nonneg hd
  refine phase1_trap_of_off_ks_step (d := d) (by omega) (rgPhi5 d)
    (c_quad := (d : ℝ) ^ 2 / 4000) (C₁ := C₁) (c_Δ := 128) (K_Φ := K_Φ) (ε_max := 1 / 100000)
    (by positivity) (by dsimp [C₁]; positivity) (by norm_num) (by dsimp [K_Φ]; positivity)
    (by norm_num) ?_ ?_ hC_tgt
  · intro p q hp0 hq0 hpq hqp h4q hθ34 ht_lo hε n
    rw [show rgPhi5 d p q n = ((63 / 10 : ℝ) * (Real.sqrt d + 1) + rgLam5 d * (d : ℝ)) *
          edgeM2 d p q n -
        (2 * Real.sqrt d * (Real.sqrt d + 1)) * statT p q * edgeM3 d p q n +
        ((Real.sqrt d + 1) * (d : ℝ)) * edgeM4 d p q n by unfold rgPhi5; ring]
    have hb := linear_rgPhi_bounds (d := d) hp0 hq0 hpq hqp h4q hθ34 ht_lo
      (hε.trans (min_le_left _ _))
      (a2 := (63 / 10 : ℝ) * (Real.sqrt d + 1) + rgLam5 d * (d : ℝ))
      (a3 := 2 * Real.sqrt d * (Real.sqrt d + 1)) (a4 := (Real.sqrt d + 1) * (d : ℝ))
      (by positivity) (by positivity) (by positivity) (by
        have hsq : (2 * Real.sqrt d * (Real.sqrt d + 1)) ^ 2 =
            4 * (d : ℝ) * (Real.sqrt d + 1) ^ 2 := by
          calc _ = 4 * Real.sqrt d ^ 2 * (Real.sqrt d + 1) ^ 2 := by ring
            _ = _ := by rw [hsd_sq]
        have hlam_t : 0 ≤ 4 * (rgLam5 d * (d : ℝ)) * ((Real.sqrt d + 1) * (d : ℝ)) := by positivity
        nlinarith only [hsq, hlam_t, hd_pos, sq_nonneg (Real.sqrt d + 1)]) n
    dsimp [K_Φ]; exact ⟨hb.1, by linarith [hb.2]⟩
  · intro p q hp0 hq0 hpq hqp h4q hθ34 hks_hi ht_lo hε n h1 h2
    have h := rgLogPsi5_step_off_ks hd hp0 hq0 hpq hqp h4q hθ34 hks_hi ht_lo
      (hε.trans (min_le_right _ _)) hC2 hLI hLM
      (fun t x y h1 h2 h3 h4 h5 => (hK t x y h1 h2 h3 h4 h5).1) hOff n h1 h2
    unfold rgLogPsi5 at h; dsimp [C₁] at h ⊢; linarith

/-! ### Part III: Flagship All-`d ≥ 5` Upper Asymptotic & Exact Two-Sided Curvature Limit -/

/-- **Flagship All-`d ≥ 5` Upper Tricritical Quadratic Takeoff Bound:**
For EVERY integer branching degree `d ≥ 5` and EVERY `ε > 0`, there exists `δ > 0` such that
`pCritD d q ≤ pKS_D d q + (cTriD d + ε) * (qStarD d - q)²` for `q ∈ (qStarD d - δ, qStarD d)`! -/
theorem pCritD_tricritical_upper_asymptotic_all_d_ge_5 {d : ℕ} (hd : 5 ≤ d) :
    ∀ ε > 0, ∃ δ > 0, ∀ q : ℝ, qStarD d - δ < q → q < qStarD d →
      pCritD d q ≤ pKS_D d q + (cTriD d + ε) * (qStarD d - q) ^ 2 :=
  pCritD_tricritical_upper_asymptotic_of_phase1_trap (by omega) fun hC =>
    phase1_trap_all_d_ge_5 hd hC

/-- **Grand Flagship Theorem (Exact All-`d ≥ 5` Tricritical Quadratic Takeoff Curvature):**
For EVERY integer branching degree `d ≥ 5`, the curved-wing reconstruction boundary
`pCritD d q` detaches quadratically from the Kesten–Stigum line `pKS_D d q` as `q ↑ q_d^*` with
EXACT curvature `C_tri^(d) = 9 √d (√d + 1) / (2 (√d - 1) (d + 1 + 4 √d))`. -/
theorem pCritD_tricritical_curvature_limit_all_d_ge_5 {d : ℕ} (hd : 5 ≤ d) :
    Filter.Tendsto
      (fun q : ℝ => (pCritD d q - pKS_D d q) / (qStarD d - q) ^ 2)
      (nhdsWithin (qStarD d) (Set.Iio (qStarD d)))
      (nhds (cTriD d)) :=
  pCritD_tricritical_curvature_limit_of_upper (by omega)
    (pCritD_tricritical_upper_asymptotic_all_d_ge_5 hd)

end CataloguedProofsAllD.TricriticalUpperCurvatureAllD5
