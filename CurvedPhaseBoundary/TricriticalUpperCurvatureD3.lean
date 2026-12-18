/-
Copyright (c) 2026 Root Bit Estimation Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Root Bit Estimation Contributors
-/
import Foundation.DTreeModel
import CurvedPhaseBoundary.BlackwellContinuityAllD
import Foundation.PostEdgeLadderAllD
import CurvedPhaseBoundary.TricriticalCurvatureAllD
import CurvedPhaseBoundary.TricriticalPhase2AllD
import CurvedPhaseBoundary.TricriticalPhase1TrapAllD
import KSLine.ShiftedRGD3Kernels

/-!
# Exact Ternary (`d = 3`) KS Tightness, Boundary Continuity, and Tricritical Quadratic Curvature

This module completes the ternary (`d = 3`) half of the all-`d` program inside `DTreeModel`,
combining the pure first-year calculus kernels from `ShiftedRGD3Kernels` with the unified all-`d`
Phase-1 engine (`TricriticalPhase1TrapAllD`) and Phase-2 absorber (`TricriticalPhase2AllD`):

1. **Part I — Closed Straight KS-Segment Tightness & Continuity at `q₃*` (`DTreeModel`):**
   - `not_estimableD_ks_closed_segment_d3`: exact `¬ EstimableD 3 p q` on `3 (1 - p - q)² = 1`,
     `p² - 4 p q + q² ≤ 0`.
   - `continuousAt_pCritD_qStarD_d3`: exact continuity of `pCritD 3` at `q₃* = (2 - √3) / 3`.
2. **Part II — Off-KS Linear-Rescaling Perturbation & Phase-1 Global Trapping (`d = 3`):**
   - Transfers the four ternary calculus kernels off the KS line (`t² > 2`, `3 θ² ≤ 1`) via
     `rescale_lambda_q1_qd` + `BoxLip` and invokes `phase1_trap_of_off_ks_step`.
3. **Part III — Flagship `d = 3` Exact Tricritical Quadratic Takeoff Curvature:**
   - `pCritD_tricritical_upper_asymptotic_d3` & `pCritD_tricritical_curvature_limit_d3`:
     `\lim_{q \uparrow q_3^*} (pCritD 3 q - pKS_D 3 q) / (qStarD 3 - q)^2 = (27 + 9 √3) / 16`.
-/

namespace CataloguedProofsAllD.TricriticalUpperCurvatureD3

open scoped BigOperators Topology
open RootBitEstimationD
open CataloguedProofsAllD.CurvedWingDetachmentAllD
  (pKS_D qStarD pStarD pCritD sqrt_d_gt_one one_sub_inv_sqrt_d_pos sqrt3_bounds)
open CataloguedProofsAllD.BlackwellContinuityAllD
open CataloguedProofsAllD.PostEdgeLadderAllD
open CataloguedProofsAllD.TricriticalCurvatureAllD
open CataloguedProofsAllD.TricriticalPhase2AllD
open CataloguedProofsAllD.TricriticalPhase1TrapAllD
open CataloguedProofsAllD.ShiftedRGD3Kernels

/-! ### Part I: Ternary Resonant Potential `rgLogPsiD3` & Closed KS-Segment Tightness -/

/-- Exact ternary skewness resonance weight `h₃* = -2 √3 (1 + √3) t`. -/
noncomputable def h3StarD3 (p q : ℝ) : ℝ :=
  -(2 * Real.sqrt 3 * (1 + Real.sqrt 3)) * statT p q

lemma h3StarD3_drift (p q : ℝ) :
    h3StarD3 p q * (1 / Real.sqrt 3 - 1) = 4 * statT p q := by
  unfold h3StarD3
  have h3 := sq_sqrt3
  have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h3_ne]; ring_nf; rw [h3]; ring

/-- Resonant `(1 + √3)` ternary tilt potential `Φ₃(n) = a₂ M₂ + h₃* M₃ + a₄ M₄`. -/
noncomputable def rgPhiD3 (p q : ℝ) (n : ℕ) : ℝ :=
  (22 / 3 : ℝ) * (1 + Real.sqrt 3) * edgeM2 3 p q n +
    h3StarD3 p q * edgeM3 3 p q n +
    3 * (1 + Real.sqrt 3) * edgeM4 3 p q n

/-- Ternary logarithmic Lyapunov functional `log Ψ₃(n) = log M₂(n) + Φ₃(n)`. -/
noncomputable def rgLogPsiD3 (p q : ℝ) (n : ℕ) : ℝ :=
  Real.log (edgeM2 3 p q n) + rgPhiD3 p q n

private lemma rgPhiD3_eq_linear (p q : ℝ) (n : ℕ) :
    rgPhiD3 p q n = (22 / 3 : ℝ) * (1 + Real.sqrt 3) * edgeM2 3 p q n -
      (2 * Real.sqrt 3 * (1 + Real.sqrt 3)) * statT p q * edgeM3 3 p q n +
      3 * (1 + Real.sqrt 3) * edgeM4 3 p q n := by
  unfold rgPhiD3 h3StarD3; ring

private lemma rgPhiD3_disc :
    3 * (2 * Real.sqrt 3 * (1 + Real.sqrt 3)) ^ 2 ≤
      4 * ((22 / 3 : ℝ) * (1 + Real.sqrt 3)) * (3 * (1 + Real.sqrt 3)) := by
  have hsq : (2 * Real.sqrt 3 * (1 + Real.sqrt 3)) ^ 2 = 12 * (1 + Real.sqrt 3) ^ 2 := by
    calc _ = 4 * Real.sqrt 3 ^ 2 * (1 + Real.sqrt 3) ^ 2 := by ring
      _ = _ := by rw [sq_sqrt3]; ring
  nlinarith only [hsq, sq_nonneg (1 + Real.sqrt 3)]

/-- Unconditional nonnegativity `0 ≤ rgPhiD3` for ALL `t² ≤ 3` (Cauchy–Schwarz `M₃² ≤ M₂ M₄`)! -/
lemma rgPhiD3_nonneg {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (ht2 : statT p q ^ 2 ≤ 3) (n : ℕ) : 0 ≤ rgPhiD3 p q n := by
  rw [rgPhiD3_eq_linear]
  exact linear_rgPhi_nonneg hp0 hq0 hpq ht2 (by positivity) (by positivity) rgPhiD3_disc n

/-- Shared KS-proxy one-step difference contraction for `d = 3`. -/
private lemma rgLogPsiD3_ksProxy_diff {p q θ_cl c1 e1 e2 eCl eK2 : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) {n : ℕ}
    (hM2_pos : 0 < edgeM2 3 p q n) (hM2_ks_pos : 0 < ksProxyM2 3 p q n)
    (hD1_2 : ladderD 3 p q n 0 2 ≤
      (-4 * statT p q * edgeM3 3 p q n + 4 * edgeM4 3 p q n) * edgeM2 3 p q n +
      e1 * edgeM2 3 p q n ^ 2)
    (hD2_2 : ladderD 3 p q n 1 2 ≤
      (-2 * statT p q * ladderMk 3 p q n 1 3 + (4 / 3 : ℝ) * ladderMk 3 p q n 1 4) *
        edgeM2 3 p q n +
      (-2 * statT p q * edgeM3 3 p q n + 4 * edgeM4 3 p q n) * ladderMk 3 p q n 1 2 +
      e2 * (ladderMk 3 p q n 1 2 * edgeM2 3 p q n))
    (hCl : (((-2 * statT p q * edgeM3 3 p q n + 4 * edgeM4 3 p q n) / edgeM2 3 p q n - θ_cl) / 3) *
      ladderD 3 p q n 0 2 ≤ eCl)
    (hK1 : (((22 / 3 : ℝ) * (1 + Real.sqrt 3) + θ_cl) / 3) * ladderD 3 p q n 0 2 -
      (2 / 3 : ℝ) * (2 + Real.sqrt 3) * statT p q * ladderD 3 p q n 0 3 +
      ((7 + 3 * Real.sqrt 3) / 9) * ladderD 3 p q n 0 4 ≤ -c1 * edgeM2 3 p q n ^ 2)
    (hK2 : (1 + Real.sqrt 3) * ((22 / 9 : ℝ) * ladderD 3 p q n 1 2 -
      (2 / 3 : ℝ) * statT p q * ladderD 3 p q n 1 3 + (1 / 3 : ℝ) * ladderD 3 p q n 1 4) ≤ eK2) :
    (Real.log (ksProxyM2 3 p q n) + (22 / 3 : ℝ) * (1 + Real.sqrt 3) * ksProxyM2 3 p q n +
        h3StarD3 p q * ksProxyM3 3 p q n + 3 * (1 + Real.sqrt 3) * ksProxyM4 3 p q n) -
      rgLogPsiD3 p q n ≤ -c1 * edgeM2 3 p q n ^ 2 + (1 / 3 : ℝ) * e1 * edgeM2 3 p q n +
        (1 / 3 : ℝ) * e2 * ladderMk 3 p q n 1 2 + eCl + eK2 := by
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  set t := statT p q
  set a2 : ℝ := (22 / 3 : ℝ) * (1 + Real.sqrt 3); set a4 : ℝ := 3 * (1 + Real.sqrt 3)
  set M2 := edgeM2 3 p q n; set M3 := edgeM3 3 p q n; set M4 := edgeM4 3 p q n
  set D1_2 := ladderD 3 p q n 0 2; set D1_3 := ladderD 3 p q n 0 3; set D1_4 := ladderD 3 p q n 0 4
  set D2_2 := ladderD 3 p q n 1 2; set D2_3 := ladderD 3 p q n 1 3; set D2_4 := ladderD 3 p q n 1 4
  set Mt2 := ladderMk 3 p q n 1 2; set Mt3 := ladderMk 3 p q n 1 3; set Mt4 := ladderMk 3 p q n 1 4
  have hMt : ∀ m, ladderMk 3 p q n 1 m = 2 * edgePhiX 3 p q (fun x => x ^ m) n +
      ladderD 3 p q n 0 m := fun m => by
    rw [ladderMk_eq_telescope 3 p q n m 1, Finset.sum_range_one]; push_cast; ring
  have hMt2 : Mt2 = 2 * M2 + D1_2 := hMt 2
  have hMt3 : Mt3 = 2 * M3 + D1_3 := hMt 3
  have hMt4 : Mt4 = 2 * M4 + D1_4 := hMt 4
  have hM2_sub : ksProxyM2 3 p q n - M2 = (1 / 3 : ℝ) * D1_2 + (1 / 3 : ℝ) * D2_2 := by
    have h := ksProxyM2_sub (by omega : 2 ≤ 3) p q n
    simp [Finset.sum_range_succ] at h; dsimp [D1_2, D2_2, M2]; linarith
  have hM3_sub : ksProxyM3 3 p q n - M3 = (1 / Real.sqrt 3 - 1) * M3 +
      (1 / (3 * Real.sqrt 3)) * D1_3 + (1 / (3 * Real.sqrt 3)) * D2_3 := by
    have h := ksProxyM3_sub (by omega : 2 ≤ 3) p q n
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_ofNat] at h
    rw [mul_add] at h; dsimp [D1_3, D2_3, M3]; linarith
  have hM4_sub : ksProxyM4 3 p q n - M4 = -(2 / 3 : ℝ) * M4 +
      (1 / 9 : ℝ) * D1_4 + (1 / 9 : ℝ) * D2_4 := by
    have h := ksProxyM4_sub (by omega : 2 ≤ 3) p q n
    simp [Finset.sum_range_succ] at h; norm_num at h; dsimp [D1_4, D2_4, M4]; linarith
  have hlog : Real.log (ksProxyM2 3 p q n) - Real.log M2 ≤ (ksProxyM2 3 p q n - M2) / M2 := by
    rw [← Real.log_div hM2_ks_pos.ne' hM2_pos.ne', ← div_sub_one hM2_pos.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hM2_ks_pos hM2_pos)
  set θs := (-2 * t * M3 + 4 * M4) / M2
  have hM2_ratio : (ksProxyM2 3 p q n - M2) / M2 ≤ -4 * t * M3 + (44 / 9 : ℝ) * M4 +
      (θs / 3) * D1_2 - (2 / 3 : ℝ) * t * D1_3 + (4 / 9 : ℝ) * D1_4 +
      (1 / 3 : ℝ) * e1 * M2 + (1 / 3 : ℝ) * e2 * Mt2 := by
    rw [div_le_iff₀ hM2_pos, hM2_sub]
    have hθmul : θs * M2 = -2 * t * M3 + 4 * M4 := by dsimp [θs]; field_simp [hM2_pos.ne']
    have hstep : (1 / 3 : ℝ) * D1_2 + (1 / 3 : ℝ) * D2_2 ≤
        (1 / 3 : ℝ) * ((-4 * t * M3 + 4 * M4) * M2 + e1 * M2 ^ 2) +
        (1 / 3 : ℝ) * ((-2 * t * Mt3 + (4 / 3 : ℝ) * Mt4) * M2 +
          (-2 * t * M3 + 4 * M4) * Mt2 + e2 * (Mt2 * M2)) := by linarith
    rw [hMt2, hMt3, hMt4] at hstep
    linarith [hstep, show (1 / 3 : ℝ) * ((-4 * t * M3 + 4 * M4) * M2 + e1 * M2 ^ 2) +
        (1 / 3 : ℝ) * ((-2 * t * (2 * M3 + D1_3) + (4 / 3 : ℝ) * (2 * M4 + D1_4)) * M2 +
          (-2 * t * M3 + 4 * M4) * (2 * M2 + D1_2) + e2 * ((2 * M2 + D1_2) * M2)) =
        (-4 * t * M3 + (44 / 9 : ℝ) * M4 + (θs / 3) * D1_2 - (2 / 3 : ℝ) * t * D1_3 +
          (4 / 9 : ℝ) * D1_4 + (1 / 3 : ℝ) * e1 * M2 + (1 / 3 : ℝ) * e2 * Mt2) * M2 by
      linear_combination -(D1_2 / 3) * hθmul - ((1 / 3 : ℝ) * e2 * M2) * hMt2]
  have hΦ_diff : (a2 * ksProxyM2 3 p q n + h3StarD3 p q * ksProxyM3 3 p q n +
        a4 * ksProxyM4 3 p q n) - rgPhiD3 p q n =
      4 * t * M3 - (2 / 3 : ℝ) * a4 * M4 + (a2 / 3) * D1_2 -
      (2 / 3 : ℝ) * (1 + Real.sqrt 3) * t * D1_3 + (a4 / 9) * D1_4 +
      (1 + Real.sqrt 3) * ((22 / 9 : ℝ) * D2_2 - (2 / 3 : ℝ) * t * D2_3 + (1 / 3 : ℝ) * D2_4) := by
    have hc2 : h3StarD3 p q * (1 / (3 * Real.sqrt 3)) = -(2 / 3 : ℝ) * (1 + Real.sqrt 3) * t := by
      unfold h3StarD3; dsimp [t]; field_simp [h3_pos.ne']
    unfold rgPhiD3; change _ - (a2 * M2 + h3StarD3 p q * M3 + a4 * M4) = _
    dsimp only [a2, a4]
    linear_combination ((22 / 3 : ℝ) * (1 + Real.sqrt 3)) * hM2_sub + h3StarD3 p q * hM3_sub +
      (3 * (1 + Real.sqrt 3)) * hM4_sub + M3 * h3StarD3_drift p q + (D1_3 + D2_3) * hc2
  have hM4_neg : ((44 / 9 : ℝ) - (2 / 3 : ℝ) * a4) * M4 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by dsimp [a4]; linarith [sqrt3_lo])
      (edgeM4_nonneg (d := 3) hp0 hq0 hpq n)
  have hstep_alg : (-4 * t * M3 + (44 / 9 : ℝ) * M4 + (θ_cl / 3) * D1_2 -
        (2 / 3 : ℝ) * t * D1_3 + (4 / 9 : ℝ) * D1_4) +
      (4 * t * M3 - (2 / 3 : ℝ) * a4 * M4 + (a2 / 3) * D1_2 -
        (2 / 3 : ℝ) * (1 + Real.sqrt 3) * t * D1_3 + (a4 / 9) * D1_4) =
      ((44 / 9 : ℝ) - (2 / 3 : ℝ) * a4) * M4 +
      (((a2 + θ_cl) / 3) * D1_2 - (2 / 3 : ℝ) * (2 + Real.sqrt 3) * t * D1_3 +
        ((7 + 3 * Real.sqrt 3) / 9) * D1_4) := by dsimp [a4]; ring
  unfold rgLogPsiD3
  change _ - (Real.log M2 + rgPhiD3 p q n) ≤ _
  linarith [hlog, hM2_ratio, hΦ_diff, hstep_alg, hM4_neg, hCl, hK1, hK2,
    show (θs / 3) * D1_2 = (θ_cl / 3) * D1_2 + ((θs - θ_cl) / 3) * D1_2 by ring]

/-- Convex-combination Step-1 kernel bound for `θ ∈ [lo, 19/10]`. -/
private lemma step1_conv_bound {t x y lo θ c : ℝ} (hlo : lo ≤ θ) (hhi : θ ≤ 19 / 10)
    (hlen : 0 < 19 / 10 - lo)
    (h1 : (((22 / 3 : ℝ) * (1 + Real.sqrt 3) + lo) / 3) * kernQ2 t x y -
      (2 / 3 : ℝ) * (2 + Real.sqrt 3) * t * kernQ3 t x y +
      ((7 + 3 * Real.sqrt 3) / 9) * kernQ4 t x y ≤ c)
    (h2 : (((22 / 3 : ℝ) * (1 + Real.sqrt 3) + 19 / 10) / 3) * kernQ2 t x y -
      (2 / 3 : ℝ) * (2 + Real.sqrt 3) * t * kernQ3 t x y +
      ((7 + 3 * Real.sqrt 3) / 9) * kernQ4 t x y ≤ c) :
    (((22 / 3 : ℝ) * (1 + Real.sqrt 3) + θ) / 3) * kernQ2 t x y -
      (2 / 3 : ℝ) * (2 + Real.sqrt 3) * t * kernQ3 t x y +
      ((7 + 3 * Real.sqrt 3) / 9) * kernQ4 t x y ≤ c := by
  set K := (2 / 3 : ℝ) * (2 + Real.sqrt 3) * t * kernQ3 t x y -
    ((7 + 3 * Real.sqrt 3) / 9) * kernQ4 t x y
  set a2 : ℝ := (22 / 3 : ℝ) * (1 + Real.sqrt 3)
  have hconv : ((19 / 10 : ℝ) - lo) * (((a2 + θ) / 3) * kernQ2 t x y - K) =
      ((19 / 10 : ℝ) - θ) * (((a2 + lo) / 3) * kernQ2 t x y - K) +
      (θ - lo) * (((a2 + 19 / 10) / 3) * kernQ2 t x y - K) := by ring
  have hc : ((19 / 10 : ℝ) - θ) * c + (θ - lo) * c = ((19 / 10 : ℝ) - lo) * c := by ring
  have hm1 := mul_le_mul_of_nonneg_left (show ((a2 + lo) / 3) * kernQ2 t x y - K ≤ c by
    dsimp [K]; linarith) (by linarith : 0 ≤ (19 / 10 : ℝ) - θ)
  have hm2 := mul_le_mul_of_nonneg_left (show ((a2 + 19 / 10) / 3) * kernQ2 t x y - K ≤ c by
    dsimp [K]; linarith) (by linarith : 0 ≤ θ - lo)
  have hres : ((a2 + θ) / 3) * kernQ2 t x y - K ≤ c := by nlinarith only [hconv, hlen, hm1, hm2, hc]
  dsimp [K] at hres; linarith

/-- Closed-segment ternary KS one-step contraction inside `DTreeModel`:
`rgLogPsiD3 (n + 1) - rgLogPsiD3 n ≤ -(1 / 20) * M₂(n)²`! -/
private lemma rgLogPsiD3_step_ks {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hKS : (3 : ℝ) * (1 - p - q) ^ 2 = 1) (hqp : q ≤ p)
    (hsliver : p ^ 2 - 4 * p * q + q ^ 2 ≤ 0) (n : ℕ)
    (hM2_pos : 0 < edgeM2 3 p q n) (hM2'_pos : 0 < edgeM2 3 p q (n + 1)) :
    rgLogPsiD3 p q (n + 1) - rgLogPsiD3 p q n ≤ -(1 / 20 : ℝ) * edgeM2 3 p q n ^ 2 := by
  have ht0 := statT_nonneg hp0 hq0 hqp
  have ht2 := statT_sq_le_two hp0 hq0 hsliver
  set t := statT p q
  have hq3 : ∀ s : DTree 3 n, 0 ≤ 1 / 3 + t / Real.sqrt 3 * edgeX 3 p q n s -
      edgeX 3 p q n s ^ 2 := fun s => by
    simpa using edgeX_support_qd_off_ks (d := 3) (by omega) hp0 hq0 hpq hKS.le n s
  have hmid45 : ∀ a : LadderState 3 n 1,
      0 ≤ 4 / 5 + t * ladderX 3 p q n 1 a - ladderX 3 p q n 1 a ^ 2 := fun ⟨c1, c2⟩ => by
    rw [(ladderMu_X_succ (d := 3) hp0 hq0 hpq n 0 c1 c2).2]
    exact midX_quad_envelope_q3 ht0 ht2 (hq3 c1) (hq3 c2)
  have hD1_2 : ladderD 3 p q n 0 2 ≤ (-4 * t * edgeM3 3 p q n + 4 * edgeM4 3 p q n) *
      edgeM2 3 p q n + 0 * edgeM2 3 p q n ^ 2 := by
    have h := ladderD_two_le_quad_bound (d := 3) hp0 hq0 hpq n 0 (-2 * t) (-2 * t) 2 2 0
      fun a b => by
      have hD := mergeD_ge_two_thirds_of_q3 (hq3 a) (hq3 b)
      rw [show ladderX 3 p q n 0 a = edgeX 3 p q n a from rfl]
      linarith [ineq_I_merge2 ht2 (by unfold mergeD at hD; linarith)
        (pre_quad_of_q3 ht0 ht2 (hq3 a)) (pre_quad_of_q3 ht0 ht2 (hq3 b))]
    change _ ≤ (-2 * t * edgeM3 3 p q n + 2 * edgeM4 3 p q n) * edgeM2 3 p q n +
      (-2 * t * edgeM3 3 p q n + 2 * edgeM4 3 p q n) * edgeM2 3 p q n +
      0 * (edgeM2 3 p q n * edgeM2 3 p q n) at h; linarith
  have hD2_2 : ladderD 3 p q n 1 2 ≤
      (-2 * t * ladderMk 3 p q n 1 3 + (4 / 3 : ℝ) * ladderMk 3 p q n 1 4) * edgeM2 3 p q n +
      (-2 * t * edgeM3 3 p q n + 4 * edgeM4 3 p q n) * ladderMk 3 p q n 1 2 +
      0 * (ladderMk 3 p q n 1 2 * edgeM2 3 p q n) :=
    ladderD_two_le_quad_bound (d := 3) hp0 hq0 hpq n 1 (-2 * t) (-2 * t) (4 / 3) 4 0
      fun a b => by linarith [ineq_I_merge2_holder_r3 ht0 ht2 (hmid45 a) (hq3 b)]
  set θs := (-2 * t * edgeM3 3 p q n + 4 * edgeM4 3 p q n) / edgeM2 3 p q n
  have hθs := edgeM2_weighted_quad_bounds (d := 3) (c3 := -2 * t) (c4 := 4)
    (lo := -(t ^ 2 / 4)) (hi := 19 / 10) hp0 hq0 hpq hM2_pos
    fun s => by have h := shift_quad_bounds_r3 ht0 ht2 (hq3 s); exact ⟨by linarith, by linarith⟩
  have hK1 : (((22 / 3 : ℝ) * (1 + Real.sqrt 3) + θs) / 3) * ladderD 3 p q n 0 2 -
      (2 / 3 : ℝ) * (2 + Real.sqrt 3) * t * ladderD 3 p q n 0 3 +
      ((7 + 3 * Real.sqrt 3) / 9) * ladderD 3 p q n 0 4 ≤ -(1 / 20 : ℝ) * edgeM2 3 p q n ^ 2 := by
    have h := ladderD_lincomb_le_const (d := 3) hp0 hq0 hpq n 0
      (((22 / 3 : ℝ) * (1 + Real.sqrt 3) + θs) / 3) (-(2 / 3 : ℝ) * (2 + Real.sqrt 3) * t)
      ((7 + 3 * Real.sqrt 3) / 9) (-(1 / 20)) fun a b => by
      have ⟨h1, h2⟩ := u11_step1_kernel_bounds_calculus ht0 ht2 (hq3 a) (hq3 b)
      rw [show ladderX 3 p q n 0 a = edgeX 3 p q n a from rfl]
      linarith [step1_conv_bound (lo := -(t ^ 2 / 4)) hθs.1 hθs.2 (by linarith [sq_nonneg t])
        (by rw [← sub_eq_add_neg]; exact h1) h2]
    change _ ≤ -(1 / 20 : ℝ) * (edgeM2 3 p q n * edgeM2 3 p q n) at h; linarith
  have hK2 : (1 + Real.sqrt 3) * ((22 / 9 : ℝ) * ladderD 3 p q n 1 2 -
      (2 / 3 : ℝ) * t * ladderD 3 p q n 1 3 + (1 / 3 : ℝ) * ladderD 3 p q n 1 4) ≤ 0 := by
    have h := ladderD_lincomb_le_const (d := 3) hp0 hq0 hpq n 1 (22 / 9) (-(2 / 3 : ℝ) * t)
      (1 / 3) 0 fun a b => by linarith [u11_step2_kernel_bound_calculus ht0 ht2 (hmid45 a) (hq3 b)]
    rw [zero_mul] at h
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have ⟨hM2_eq, hM3_eq, hM4_eq⟩ :=
    edgeM234_succ_eq_ksProxy_of_ks (d := 3) (by omega) hp0 hq0 hpq (by simpa using hKS) n
  have hdiff := rgLogPsiD3_ksProxy_diff (θ_cl := θs) (c1 := 1 / 20) (e1 := 0) (e2 := 0)
    (eCl := 0) (eK2 := 0) hp0 hq0 hpq hM2_pos (by rw [← hM2_eq]; exact hM2'_pos)
    hD1_2 hD2_2 (by dsimp [θs]; rw [sub_self, zero_div, zero_mul]) hK1 hK2
  unfold rgLogPsiD3 rgPhiD3 at hdiff ⊢; rw [hM2_eq, hM3_eq, hM4_eq]; linarith

/-- **Ternary (`d = 3`) Closed KS-Segment Tightness inside `DTreeModel`:**
For EVERY `(p, q)` on `3 (1 - p - q)² = 1`, `p² - 4 p q + q² ≤ 0`, `¬ EstimableD 3 p q`! -/
theorem not_estimableD_ks_closed_segment_d3 {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) (hKS : (3 : ℝ) * (1 - p - q) ^ 2 = 1)
    (hsliver : p ^ 2 - 4 * p * q + q ^ 2 ≤ 0) : ¬ EstimableD 3 p q :=
  not_estimableD_ks_closed_segment_of_step (d := 3) rgPhiD3 (by norm_num : (0 : ℝ) < 1 / 20)
    (fun hp hq hpq ht2 n => rgPhiD3_nonneg hp hq hpq ht2 n)
    (fun hp hq hpq hks hqp hsl n h1 h2 =>
      rgLogPsiD3_step_ks hp hq hpq (by simpa using hks) hqp hsl n h1 h2)
    hp0 hq0 hpq (by simpa using hKS) hsliver

/-- **Ternary (`d = 3`) Boundary Continuity at `q₃*` (`(2 - √3) / 3`):**
Closes the `d = 3` case of `continuousAt_pCritD_qStarD` unconditionally! -/
theorem continuousAt_pCritD_qStarD_d3 : ContinuousAt (pCritD 3) (qStarD 3) :=
  continuousAt_pCritD_qStarD_of_ks_closed_segment (by omega) fun hp0 hq0 hpq hKS htri =>
    not_estimableD_ks_closed_segment_d3 hp0 hq0 hpq (by simpa using hKS) htri

/-! ### Part II: Off-KS Linear-Rescaling Perturbation & Phase-1 Global Trapping (`d = 3`) -/

private lemma boxLip_mergeX : BoxLip mergeX := by
  have h := boxLip_mul (boxLip_add (boxLip_add boxLip_x boxLip_y)
    (boxLip_mul (boxLip_mul boxLip_t boxLip_x) boxLip_y)) boxLip_inv_D
  change BoxLip (fun t x y => (x + y + t * x * y) / (1 + x * y))
  simpa only [div_eq_mul_inv] using h

private def OffKSBoundsD3 (L1 L2 Ls1 Ls2 : ℝ) : Prop :=
  (∀ t x y : ℝ, Real.sqrt 2 ≤ t → t ≤ 2 → |x| ≤ 2 → |y| ≤ 2 → (1 / 4 : ℝ) ≤ 1 + x * y →
    0 ≤ 1 / 3 + t / Real.sqrt 3 * x - x ^ 2 → 0 ≤ 1 / 3 + t / Real.sqrt 3 * y - y ^ 2 →
    kernQ2 t x y ≤ -2 * t * (x + y) + 2 * (x ^ 2 + y ^ 2) + L1 * (t ^ 2 - 2)) ∧
  (∀ t x1 x2 y : ℝ, Real.sqrt 2 ≤ t → t ≤ 2 →
    |x1| ≤ 2 → |x2| ≤ 2 → |y| ≤ 2 → (1 / 4 : ℝ) ≤ 1 + x1 * x2 →
    let mx := mergeX t x1 x2
    |mx| ≤ 2 → (1 / 4 : ℝ) ≤ 1 + mx * y →
    0 ≤ 1 / 3 + t / Real.sqrt 3 * x1 - x1 ^ 2 → 0 ≤ 1 / 3 + t / Real.sqrt 3 * x2 - x2 ^ 2 →
    0 ≤ 1 / 3 + t / Real.sqrt 3 * y - y ^ 2 →
    kernQ2 t mx y ≤ -2 * t * (mx + y) + (4 / 3 : ℝ) * mx ^ 2 + 4 * y ^ 2 + L2 * (t ^ 2 - 2) ∧
    (22 / 9 : ℝ) * kernQ2 t mx y - (2 / 3 : ℝ) * t * kernQ3 t mx y +
      (1 / 3 : ℝ) * kernQ4 t mx y ≤ Ls2 * (t ^ 2 - 2)) ∧
  (∀ t x y : ℝ, Real.sqrt 2 ≤ t → t ≤ 2 → |x| ≤ 2 → |y| ≤ 2 → (1 / 4 : ℝ) ≤ 1 + x * y →
    0 ≤ 1 / 3 + t / Real.sqrt 3 * x - x ^ 2 → 0 ≤ 1 / 3 + t / Real.sqrt 3 * y - y ^ 2 →
    ((((22 / 3 : ℝ) * (1 + Real.sqrt 3) - 1 / 2) / 3) * kernQ2 t x y -
      (2 / 3 : ℝ) * (2 + Real.sqrt 3) * t * kernQ3 t x y +
      ((7 + 3 * Real.sqrt 3) / 9) * kernQ4 t x y ≤ -(1 / 20 : ℝ) + Ls1 * (t ^ 2 - 2)) ∧
    ((((22 / 3 : ℝ) * (1 + Real.sqrt 3) + 19 / 10) / 3) * kernQ2 t x y -
      (2 / 3 : ℝ) * (2 + Real.sqrt 3) * t * kernQ3 t x y +
      ((7 + 3 * Real.sqrt 3) / 9) * kernQ4 t x y ≤ -(1 / 20 : ℝ) + Ls1 * (t ^ 2 - 2)))

set_option maxHeartbeats 600000 in
-- Perturbation transfer of all 4 ternary calculus kernels off the KS line.
private lemma exists_off_ks_kernel_lip_d3 :
    ∃ L1 ≥ (1 : ℝ), ∃ L2 ≥ (1 : ℝ), ∃ Ls1 ≥ (1 : ℝ), ∃ Ls2 ≥ (1 : ℝ),
      OffKSBoundsD3 L1 L2 Ls1 Ls2 := by
  obtain ⟨LQ2, hLQ2, LQ3, hLQ3, LQ4, hLQ4, MQ3, hMQ3, hLip⟩ := exists_kernQ234_boxLip
  rcases boxLip_mergeX with ⟨_, ⟨Lmx, hLmx, hLipMx⟩⟩
  have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2_le2 : Real.sqrt 2 ≤ 2 :=
    (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 4)).trans_eq (by norm_num)
  have h3_lo := sqrt3_lo; have h3_hi := sqrt3_hi
  set Dmx := 10 * Lmx + 10
  set L1 := 10 * LQ2 + 40 + 1
  set L2 := Dmx * LQ2 + 120 * Lmx + 120 + 1
  set Ls2 := Dmx * (3 * LQ2 + 2 * LQ3 + LQ4) + 2 * MQ3 + 1
  set Ls1 := 10 * (8 * LQ2 + 6 * LQ3 + 2 * LQ4) + 3 * MQ3 + 1
  have hL2_ge : 1 ≤ L2 := by
    have : 0 ≤ Dmx * LQ2 + 120 * Lmx + 120 := by dsimp [Dmx]; positivity
    dsimp [L2]; linarith
  have hLs1_ge : 1 ≤ Ls1 := by
    have : 0 ≤ 10 * (8 * LQ2 + 6 * LQ3 + 2 * LQ4) + 3 * MQ3 := by positivity
    dsimp [Ls1]; linarith
  have hLs2_ge : 1 ≤ Ls2 := by
    have : 0 ≤ Dmx * (3 * LQ2 + 2 * LQ3 + LQ4) + 2 * MQ3 := by dsimp [Dmx]; positivity
    dsimp [Ls2]; linarith
  refine ⟨L1, by dsimp [L1]; linarith, L2, hL2_ge, Ls1, hLs1_ge, Ls2, hLs2_ge, ?_, ?_, ?_⟩
  · intro t x y ht_lo ht_hi hx hy hD hq3x hq3y
    have ⟨_, _, _, _, hqd_lam⟩ := rescale_lambda_q1_qd ht_lo ht_hi
    have ⟨hlp, hl1, h1ml, hx', hy', hD', ht_d, hdist⟩ := rescale_box_lip_dist ht_lo ht_hi hx hy hD
    set lam := r0Tri / ((t + Real.sqrt (t ^ 2 + 4)) / 2)
    have hI0 := ineq_I_merge2 (by rw [h2_sq]) (by linarith : 0 < 1 + (lam * x) * (lam * y))
      (pre_quad_of_q3 (Real.sqrt_nonneg 2) (by rw [h2_sq]) (hqd_lam 3 (by norm_num) x hq3x))
      (pre_quad_of_q3 (Real.sqrt_nonneg 2) (by rw [h2_sq]) (hqd_lam 3 (by norm_num) y hq3y))
    have hT := kernQ2_off_ks_transfer (cx := 2) (cy := 2) ht_lo (by norm_num) (by norm_num)
      hx hy hlp hl1 h1ml ht_d (hLip ht_lo ht_hi hx hx' hy hy' hD hD' hdist).1 (by linarith [hI0])
    dsimp [L1]; linarith
  · intro t x1 x2 y ht_lo ht_hi hx1 hx2 hy hD12 mx hmx hDmy hq1 hq2 hqy
    have ht0 : 0 ≤ t := le_trans (Real.sqrt_nonneg 2) ht_lo
    have ⟨_, _, _, _, hqd_lam⟩ := rescale_lambda_q1_qd ht_lo ht_hi
    have ⟨hlp, hl1, h1ml, hx1', hx2', hD12', ht_d, hdist12⟩ :=
      rescale_box_lip_dist ht_lo ht_hi hx1 hx2 hD12
    set lam := r0Tri / ((t + Real.sqrt (t ^ 2 + 4)) / 2)
    have hqy' := hqd_lam 3 (by norm_num) y hqy
    set mx' := mergeX (Real.sqrt 2) (lam * x1) (lam * x2)
    have hmid45' : 0 ≤ 4 / 5 + Real.sqrt 2 * mx' - mx' ^ 2 :=
      midX_quad_envelope_q3 (Real.sqrt_nonneg 2) (by rw [h2_sq])
        (hqd_lam 3 (by norm_num) x1 hq1) (hqd_lam 3 (by norm_num) x2 hq2)
    have hmx'_abs : |mx'| ≤ 2 := by
      have h2_le32 : Real.sqrt 2 ≤ 3 / 2 := by nlinarith only [h2_sq, Real.sqrt_nonneg 2]
      rw [abs_le]; constructor <;> nlinarith only [hmid45', h2_le32, Real.sqrt_nonneg 2]
    have hy' : |lam * y| ≤ 2 := by rw [abs_mul, abs_of_pos hlp]; nlinarith [abs_nonneg y]
    have hDmy' : (1 / 4 : ℝ) ≤ 1 + mx' * (lam * y) := by
      have h := mergeD_mid_ge_two_fifths (by linarith : 0 ≤ 1 + Real.sqrt 2 * mx' - mx' ^ 2) hqy'
      unfold mergeD at h; linarith
    have hd_mx : |mx - mx'| ≤ 10 * Lmx * (t ^ 2 - 2) :=
      ((hLipMx _ _ _ _ _ _ ht0 ht_hi (Real.sqrt_nonneg 2) h2_le2 hx1 hx1' hx2 hx2' hD12 hD12').trans
        (mul_le_mul_of_nonneg_left hdist12 hLmx)).trans_eq (by ring)
    have hε0 : 0 ≤ t ^ 2 - 2 := by nlinarith only [ht_lo, h2_sq, Real.sqrt_nonneg 2]
    have hdy : |y - lam * y| ≤ 4 * (t ^ 2 - 2) := by
      rw [show y - lam * y = (1 - lam) * y by ring, abs_mul, abs_of_nonneg (by linarith)]
      exact (mul_le_mul h1ml hy (abs_nonneg y) (by linarith)).trans_eq (by ring)
    have hdist_my : |t - Real.sqrt 2| + |mx - mx'| + |y - lam * y| ≤ Dmx * (t ^ 2 - 2) := by
      dsimp [Dmx]; linarith [ht_d, hd_mx, hdy, hε0,
        show (10 * Lmx + 10) * (t ^ 2 - 2) = 10 * Lmx * (t ^ 2 - 2) + 10 * (t ^ 2 - 2) by ring]
    have ⟨hL2', hL3', hL4', hB3'⟩ := hLip ht_lo ht_hi hmx hmx'_abs hy hy' hDmy hDmy' hdist_my
    constructor
    · have hI0 := ineq_I_merge2_holder_r3 (Real.sqrt_nonneg 2) (by rw [h2_sq]) hmid45' hqy'
      have hlin_mx : |2 * t * (mx + y) - 2 * Real.sqrt 2 * (mx' + lam * y)| ≤
          (40 * Lmx + 40) * (t ^ 2 - 2) := by
        rw [show 2 * t * (mx + y) - 2 * Real.sqrt 2 * (mx' + lam * y) =
            2 * (t - Real.sqrt 2) * (mx + y) + 2 * Real.sqrt 2 * ((mx - mx') + (y - lam * y)) by
          ring]
        have ha : |2 * (t - Real.sqrt 2) * (mx + y)| ≤ 8 * (t ^ 2 - 2) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
          have hxy : |mx + y| ≤ 4 := (abs_add_le mx y).trans (by linarith)
          linarith [mul_le_mul ht_d hxy (abs_nonneg _) hε0]
        have hb : |2 * Real.sqrt 2 * ((mx - mx') + (y - lam * y))| ≤
            4 * (10 * Lmx + 4) * (t ^ 2 - 2) := by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt 2)]
          have hsum : |(mx - mx') + (y - lam * y)| ≤ (10 * Lmx + 4) * (t ^ 2 - 2) :=
            (abs_add_le _ _).trans (by linarith [hd_mx, hdy])
          exact (mul_le_mul (show 2 * Real.sqrt 2 ≤ 4 by linarith) hsum (abs_nonneg _)
            (by norm_num)).trans_eq (by ring)
        linarith [abs_add_le (2 * (t - Real.sqrt 2) * (mx + y))
            (2 * Real.sqrt 2 * ((mx - mx') + (y - lam * y))), ha, hb, hε0,
          show (40 * Lmx + 40) * (t ^ 2 - 2) - (8 * (t ^ 2 - 2) + 4 * (10 * Lmx + 4) * (t ^ 2 - 2))
            = 16 * (t ^ 2 - 2) by ring]
      have hsq_mx : |(4 / 3 : ℝ) * mx' ^ 2 - (4 / 3 : ℝ) * mx ^ 2| ≤
          (160 / 3 : ℝ) * Lmx * (t ^ 2 - 2) := by
        rw [show (4 / 3 : ℝ) * mx' ^ 2 - (4 / 3 : ℝ) * mx ^ 2 =
            -(4 / 3 : ℝ) * (mx' + mx) * (mx - mx') by ring,
          abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3), mul_assoc]
        have hmxm : |mx' + mx| ≤ 4 := (abs_add_le mx' mx).trans (by linarith)
        linarith [mul_le_mul hmxm hd_mx (abs_nonneg _) (by norm_num)]
      have hsq_y : 4 * (lam * y) ^ 2 ≤ 4 * y ^ 2 := by
        rw [mul_pow]; nlinarith only [pow_le_one₀ (n := 2) hlp.le hl1, sq_nonneg y]
      dsimp [L2]
      linarith [(abs_le.mp hL2').2, (abs_le.mp hlin_mx).2, (abs_le.mp hsq_mx).2, hI0, hsq_y,
        show 0 ≤ ((80 / 3 : ℝ) * Lmx + 80 + 1) * (t ^ 2 - 2) by positivity,
        show LQ2 * (Dmx * (t ^ 2 - 2)) = Dmx * LQ2 * (t ^ 2 - 2) by ring,
        show (Dmx * LQ2 + 120 * Lmx + 120 + 1) * (t ^ 2 - 2) =
          Dmx * LQ2 * (t ^ 2 - 2) + (40 * Lmx + 40) * (t ^ 2 - 2) +
          (160 / 3 : ℝ) * Lmx * (t ^ 2 - 2) + ((80 / 3 : ℝ) * Lmx + 80 + 1) * (t ^ 2 - 2) by ring]
    · have hS2 := u11_step2_kernel_bound_calculus (Real.sqrt_nonneg 2) (by rw [h2_sq]) hmid45' hqy'
      have hdiff := kernQ234_lincomb_diff_le (c2 := 22 / 9) (c3 := 2 / 3) (c4 := 1 / 3)
        (M2 := 3) (M3 := 1) (M4 := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ht_lo ht_hi ht_d hL2' hL3' hL4' hB3'
      dsimp [Ls2]
      linarith [hS2, hdiff, mul_nonneg hMQ3 hε0, hε0,
        show (3 * LQ2 + 2 * 1 * LQ3 + 1 * LQ4) * (Dmx * (t ^ 2 - 2)) + 1 * MQ3 * (t ^ 2 - 2) +
            MQ3 * (t ^ 2 - 2) + (t ^ 2 - 2) =
          (Dmx * (3 * LQ2 + 2 * LQ3 + LQ4) + 2 * MQ3 + 1) * (t ^ 2 - 2) by ring]
  · intro t x y ht_lo ht_hi hx hy hD hq3x hq3y
    have ⟨_, _, _, _, hqd_lam⟩ := rescale_lambda_q1_qd ht_lo ht_hi
    have ⟨_, _, _, hx', hy', hD', ht_d, hdist⟩ := rescale_box_lip_dist ht_lo ht_hi hx hy hD
    set lam := r0Tri / ((t + Real.sqrt (t ^ 2 + 4)) / 2)
    have ⟨hS1_lo, hS1_hi⟩ := u11_step1_kernel_bounds_calculus (Real.sqrt_nonneg 2) (by rw [h2_sq])
      (hqd_lam 3 (by norm_num) x hq3x) (hqd_lam 3 (by norm_num) y hq3y)
    rw [h2_sq, show (2 : ℝ) / 4 = 1 / 2 by norm_num] at hS1_lo
    have ⟨hL2', hL3', hL4', hB3'⟩ := hLip ht_lo ht_hi hx hx' hy hy' hD hD' hdist
    have hε0 : 0 ≤ t ^ 2 - 2 := by nlinarith only [ht_lo, h2_sq, Real.sqrt_nonneg 2]
    have hmk : ∀ c2 : ℝ, 0 ≤ c2 → c2 ≤ 8 →
        (c2 * kernQ2 t x y - (2 / 3 : ℝ) * (2 + Real.sqrt 3) * t * kernQ3 t x y +
          ((7 + 3 * Real.sqrt 3) / 9) * kernQ4 t x y) -
        (c2 * kernQ2 (Real.sqrt 2) (lam * x) (lam * y) -
          (2 / 3 : ℝ) * (2 + Real.sqrt 3) * Real.sqrt 2 * kernQ3 (Real.sqrt 2) (lam * x) (lam * y) +
          ((7 + 3 * Real.sqrt 3) / 9) * kernQ4 (Real.sqrt 2) (lam * x) (lam * y)) ≤
        Ls1 * (t ^ 2 - 2) := fun c2 hc0 hc8 => by
      have hdiff := kernQ234_lincomb_diff_le (c2 := c2) (c3 := (2 / 3 : ℝ) * (2 + Real.sqrt 3))
        (c4 := (7 + 3 * Real.sqrt 3) / 9) (M2 := 8) (M3 := 3) (M4 := 2)
        (by rw [abs_of_nonneg hc0]; exact hc8) (by linarith) (by linarith)
        (by rw [abs_of_nonneg (by linarith)]; linarith) ht_lo ht_hi ht_d hL2' hL3' hL4' hB3'
      dsimp [Ls1]
      linarith [hdiff, hε0, show (8 * LQ2 + 2 * 3 * LQ3 + 2 * LQ4) * (10 * (t ^ 2 - 2)) +
          3 * MQ3 * (t ^ 2 - 2) + (t ^ 2 - 2) =
        (10 * (8 * LQ2 + 6 * LQ3 + 2 * LQ4) + 3 * MQ3 + 1) * (t ^ 2 - 2) by ring]
    have h1 := hmk (((22 / 3 : ℝ) * (1 + Real.sqrt 3) - 1 / 2) / 3) (by linarith) (by linarith)
    have h2 := hmk (((22 / 3 : ℝ) * (1 + Real.sqrt 3) + 19 / 10) / 3) (by linarith) (by linarith)
    exact ⟨by linarith [hS1_lo, h1], by linarith [hS1_hi, h2]⟩

/-- Off-KS ternary linear-shift range `-(1 / 2) - (t² - 2) / 4 ≤ 4 x² - 2 t x ≤ 19 / 10`
for `t² ≤ 2 + 1 / 100`. -/
private lemma shift_quad_bounds_r3_off_ks {t x : ℝ} (ht0 : 0 ≤ t) (ht_le : t ^ 2 ≤ 2 + 1 / 100)
    (hx : 0 ≤ 1 / 3 + t / Real.sqrt 3 * x - x ^ 2) :
    -(1 / 2 : ℝ) - (t ^ 2 - 2) / 4 ≤ 4 * x ^ 2 - 2 * t * x ∧
    4 * x ^ 2 - 2 * t * x ≤ 19 / 10 := by
  constructor
  · nlinarith [sq_nonneg (2 * x - t / 2),
      show 4 * x ^ 2 - 2 * t * x + (1 / 2 + (t ^ 2 - 2) / 4) = (2 * x - t / 2) ^ 2 by ring]
  · have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h3_lo := sqrt3_lo; have h3_hi := sqrt3_hi
    set r3 := 1 / Real.sqrt 3
    have hr3_pos : 0 < r3 := div_pos one_pos h3_pos
    have hr3_sq : r3 ^ 2 = 1 / 3 := by dsimp [r3]; rw [div_pow, one_pow, sq_sqrt3]
    have hc_pos : 0 < 4 * r3 - 2 := by
      rw [show 4 * r3 = 4 / Real.sqrt 3 by dsimp [r3]; ring, sub_pos, lt_div_iff₀ h3_pos]; linarith
    have hx' : 0 ≤ 1 / 3 + t * r3 * x - x ^ 2 := by
      linarith [show t / Real.sqrt 3 * x = t * r3 * x by dsimp [r3]; ring]
    have hdecomp : 4 * x ^ 2 - 2 * t * x =
        4 / 3 - 4 * (1 / 3 + t * r3 * x - x ^ 2) + (4 * r3 - 2) * (t * x) := by ring
    rcases le_or_gt x 0 with hx0 | hx0
    · linarith [mul_nonpos_of_nonneg_of_nonpos hc_pos.le (mul_nonpos_of_nonneg_of_nonpos ht0 hx0)]
    · have ht_ub : t ≤ 142 / 100 := by nlinarith [ht0, ht_le]
      have hx_le : x ≤ (t * r3 + 143 / 100) / 2 := by
        have h1 : (x - t * r3 / 2) ^ 2 ≤ t ^ 2 / 12 + 1 / 3 := by
          rw [show (x - t * r3 / 2) ^ 2 = x ^ 2 - t * r3 * x + (t ^ 2 / 4) * r3 ^ 2 by ring,
            hr3_sq]; linarith
        nlinarith [h1, show t ^ 2 / 12 + 1 / 3 ≤ ((143 / 100 : ℝ) / 2) ^ 2 by nlinarith]
      have htx_le : t * x ≤ (102 / 100 : ℝ) * (1 + r3) := by
        have hr3_le : r3 ≤ 6 / 10 := by dsimp [r3]; rw [div_le_iff₀ h3_pos]; linarith
        nlinarith [mul_le_mul_of_nonneg_left hx_le ht0, ht_ub, ht_le, hr3_pos, hr3_le]
      have hr3_ub : r3 ≤ 578 / 1000 := by dsimp [r3]; rw [div_le_iff₀ h3_pos]; linarith
      nlinarith [hdecomp, hx', mul_le_mul_of_nonneg_left htx_le hc_pos.le, hr3_pos, hr3_ub]

/-- **Off-KS One-Step Ternary `rgLogPsiD3` Contraction (`d = 3`):**
`rgLogPsiD3 (n + 1) - rgLogPsiD3 n ≤ -(1 / 40) M₂² + C₁ ε M₂ + 128 Δ`! -/
private lemma rgLogPsiD3_step_off_ks {p q C2 L1 L2 Ls1 Ls2 : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hqp : q ≤ p) (h4q : p ≤ 4 * q)
    (hθ34 : 1 - p - q ≤ 3 / 4) (hks_hi : (3 : ℝ) * (1 - p - q) ^ 2 ≤ 1)
    (ht_lo : Real.sqrt 2 ≤ statT p q)
    (hε_le : statT p q ^ 2 - 2 ≤ min (1 / 100) (1 / (40 * Ls1)))
    (hC2 : 1 ≤ C2) (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2) (hLs1 : 1 ≤ Ls1) (hLs2 : 1 ≤ Ls2)
    (hK2 : ∀ t x y : ℝ, 0 ≤ t → t ≤ 2 → |x| ≤ 2 → |y| ≤ 2 → (1 / 4 : ℝ) ≤ 1 + x * y →
      |kernQ2 t x y| ≤ C2) (hOff : OffKSBoundsD3 L1 L2 Ls1 Ls2)
    (n : ℕ) (hM2_pos : 0 < edgeM2 3 p q n) (hM2'_pos : 0 < edgeM2 3 p q (n + 1)) :
    let ε := statT p q ^ 2 - 2
    let Δ := 1 - (3 : ℝ) * (1 - p - q) ^ 2
    let C₁ := L1 + 4 * L2 * C2 + 3 * Ls2 + C2
    rgLogPsiD3 p q (n + 1) - rgLogPsiD3 p q n ≤
      -(1 / 40 : ℝ) * edgeM2 3 p q n ^ 2 + C₁ * ε * edgeM2 3 p q n + 128 * Δ := by
  intro ε Δ C₁
  rcases hOff with ⟨h1_off, h2_off, hs1_off⟩
  have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set t := statT p q; set M2 := edgeM2 3 p q n; set Mt2 := ladderMk 3 p q n 1 2
  have ht0 : 0 ≤ t := le_trans (Real.sqrt_nonneg 2) ht_lo
  have hε0 : 0 ≤ ε := by dsimp [ε, t]; nlinarith only [ht_lo, h2_sq, Real.sqrt_nonneg 2]
  have hε_100 : ε ≤ 1 / 100 := hε_le.trans (min_le_left _ _)
  have hε_ls1 : Ls1 * ε ≤ 1 / 40 := by
    have h1 := hε_le.trans (min_le_right _ _); rw [le_div_iff₀ (by positivity)] at h1; linarith
  have ht_le2 : t ≤ 2 := by dsimp [ε, t] at hε_100; nlinarith [ht0]
  have hq3 : ∀ s : DTree 3 n, 0 ≤ 1 / 3 + t / Real.sqrt 3 * edgeX 3 p q n s -
      edgeX 3 p q n s ^ 2 := fun s => by
    simpa using edgeX_support_qd_off_ks (d := 3) (by omega) hp0 hq0 hpq hks_hi n s
  have hM2_le1 : M2 ≤ 1 := by
    linarith [edgeM2_le_inv_d_off_ks (d := 3) (by omega) hp0 hq0 hpq hks_hi n]
  have hMt2_le1 : Mt2 ≤ 1 := ladderMk_two_le_one hp0 hq0 hpq n 1
  have hMt2_le_M2 : Mt2 ≤ 4 * C2 * M2 := by
    have h := ladderMk_two_le_two_mul_C2 (d := 3) (m := 2) hp0 hq0 hpq hqp h4q hθ34 hC2 hK2
      n 1 (by omega)
    norm_num at h; linarith
  have hmx_eq : ∀ a : LadderState 3 n 1,
      ladderX 3 p q n 1 a = mergeX t (edgeX 3 p q n a.1) (edgeX 3 p q n a.2) := fun ⟨c1, c2⟩ =>
    (ladderMu_X_succ (d := 3) hp0 hq0 hpq n 0 c1 c2).2
  have hD1_2 : ladderD 3 p q n 0 2 ≤ (-4 * t * edgeM3 3 p q n + 4 * edgeM4 3 p q n) * M2 +
      (L1 * ε) * M2 ^ 2 := by
    have h := ladderD_two_le_quad_bound (d := 3) hp0 hq0 hpq n 0 (-2 * t) (-2 * t) 2 2 (L1 * ε)
      fun a b => by
      have hb := tricritical_box_bounds (d := 3) hp0 hq0 hpq hqp h4q hθ34 n 0 a b
      have hI := h1_off t (edgeX 3 p q n a) (edgeX 3 p q n b) ht_lo ht_le2
        hb.1 hb.2.1 hb.2.2.2.2 (hq3 a) (hq3 b)
      rw [show ladderX 3 p q n 0 a = edgeX 3 p q n a from rfl]; dsimp [ε]; linarith [hI]
    change _ ≤ (-2 * t * edgeM3 3 p q n + 2 * edgeM4 3 p q n) * M2 +
      (-2 * t * edgeM3 3 p q n + 2 * edgeM4 3 p q n) * M2 + L1 * ε * (M2 * M2) at h; linarith
  have hD2_2 : ladderD 3 p q n 1 2 ≤
      (-2 * t * ladderMk 3 p q n 1 3 + (4 / 3 : ℝ) * ladderMk 3 p q n 1 4) * M2 +
      (-2 * t * edgeM3 3 p q n + 4 * edgeM4 3 p q n) * Mt2 + (L2 * ε) * (Mt2 * M2) :=
    ladderD_two_le_quad_bound (d := 3) hp0 hq0 hpq n 1 (-2 * t) (-2 * t) (4 / 3) 4 (L2 * ε)
      fun a b => by
      have hb12 := tricritical_box_bounds (d := 3) hp0 hq0 hpq hqp h4q hθ34 n 0 a.1 a.2
      have hbmy := tricritical_box_bounds (d := 3) hp0 hq0 hpq hqp h4q hθ34 n 1 a b
      have hI := (h2_off t (edgeX 3 p q n a.1) (edgeX 3 p q n a.2) (edgeX 3 p q n b)
        ht_lo ht_le2 hb12.1 hb12.2.1 hbmy.2.1 hb12.2.2.2.2
        (by rw [← hmx_eq a]; exact hbmy.1) (by rw [← hmx_eq a]; exact hbmy.2.2.2.2)
        (hq3 a.1) (hq3 a.2) (hq3 b)).1
      rw [← hmx_eq a] at hI; dsimp [ε]; linarith
  set θs := (-2 * t * edgeM3 3 p q n + 4 * edgeM4 3 p q n) / M2
  have hθs := edgeM2_weighted_quad_bounds (d := 3) (c3 := -2 * t) (c4 := 4)
    (lo := -(1 / 2 : ℝ) - (t ^ 2 - 2) / 4) (hi := 19 / 10) hp0 hq0 hpq hM2_pos fun s => by
      have h := shift_quad_bounds_r3_off_ks ht0 (by dsimp [ε] at hε_100; linarith) (hq3 s)
      exact ⟨by linarith, by linarith⟩
  set θ_cl := max (-(1 / 2 : ℝ)) θs
  have hθ_gap : |θs - θ_cl| ≤ ε / 4 := by
    dsimp [θ_cl, ε]
    rcases le_total (-(1 / 2 : ℝ)) θs with hle | hlt
    · rw [max_eq_right hle, sub_self, abs_zero]; linarith
    · rw [max_eq_left hlt, abs_of_nonpos (by linarith)]; linarith [hθs.1]
  have hCl : ((θs - θ_cl) / 3) * ladderD 3 p q n 0 2 ≤ C2 * ε * M2 := by
    have hD1_abs : |ladderD 3 p q n 0 2| ≤ C2 * M2 ^ 2 := by
      have h := ladderD_two_abs_le (d := 3) hp0 hq0 hpq hqp h4q hθ34 hK2 n 0
      change |ladderD 3 p q n 0 2| ≤ C2 * M2 * M2 at h; linarith
    have h1 : |((θs - θ_cl) / 3) * ladderD 3 p q n 0 2| ≤ (ε / 12) * (C2 * M2 ^ 2) := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      exact (mul_le_mul (div_le_div_of_nonneg_right hθ_gap (by norm_num)) hD1_abs (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hM2_sq := mul_le_mul_of_nonneg_left
      (show M2 ^ 2 ≤ M2 by nlinarith only [hM2_le1, hM2_pos])
      (show 0 ≤ (ε / 12) * C2 by positivity)
    linarith [(abs_le.mp h1).2, hM2_sq, show 0 ≤ C2 * ε * M2 by positivity]
  have hK1 : (((22 / 3 : ℝ) * (1 + Real.sqrt 3) + θ_cl) / 3) * ladderD 3 p q n 0 2 -
      (2 / 3 : ℝ) * (2 + Real.sqrt 3) * t * ladderD 3 p q n 0 3 +
      ((7 + 3 * Real.sqrt 3) / 9) * ladderD 3 p q n 0 4 ≤ -(1 / 40 : ℝ) * M2 ^ 2 := by
    have h := ladderD_lincomb_le_const (d := 3) hp0 hq0 hpq n 0
      (((22 / 3 : ℝ) * (1 + Real.sqrt 3) + θ_cl) / 3) (-(2 / 3 : ℝ) * (2 + Real.sqrt 3) * t)
      ((7 + 3 * Real.sqrt 3) / 9) (-(1 / 40)) fun a b => by
      have hb := tricritical_box_bounds (d := 3) hp0 hq0 hpq hqp h4q hθ34 n 0 a b
      have ⟨h1, h2⟩ := hs1_off t (edgeX 3 p q n a) (edgeX 3 p q n b) ht_lo ht_le2
        hb.1 hb.2.1 hb.2.2.2.2 (hq3 a) (hq3 b)
      rw [show ladderX 3 p q n 0 a = edgeX 3 p q n a from rfl]
      have hpt := step1_conv_bound (t := t) (x := edgeX 3 p q n a) (y := edgeX 3 p q n b)
        (lo := -(1 / 2)) (c := -(1 / 40)) (le_max_left _ _) (max_le (by norm_num) hθs.2)
        (by norm_num) (by rw [← sub_eq_add_neg]; dsimp [ε] at hε_ls1; linarith)
        (by dsimp [ε] at hε_ls1; linarith)
      linarith [hpt]
    change _ ≤ -(1 / 40 : ℝ) * (M2 * M2) at h; linarith
  have hK2' : (1 + Real.sqrt 3) * ((22 / 9 : ℝ) * ladderD 3 p q n 1 2 -
      (2 / 3 : ℝ) * t * ladderD 3 p q n 1 3 + (1 / 3 : ℝ) * ladderD 3 p q n 1 4) ≤
      3 * Ls2 * ε * M2 := by
    have hraw := ladderD_lincomb_le_const (d := 3) hp0 hq0 hpq n 1 (22 / 9) (-(2 / 3 : ℝ) * t)
      (1 / 3) (Ls2 * ε) fun a b => by
      have hb12 := tricritical_box_bounds (d := 3) hp0 hq0 hpq hqp h4q hθ34 n 0 a.1 a.2
      have hbmy := tricritical_box_bounds (d := 3) hp0 hq0 hpq hqp h4q hθ34 n 1 a b
      have hS2 := (h2_off t (edgeX 3 p q n a.1) (edgeX 3 p q n a.2) (edgeX 3 p q n b)
        ht_lo ht_le2 hb12.1 hb12.2.1 hbmy.2.1 hb12.2.2.2.2
        (by rw [← hmx_eq a]; exact hbmy.1) (by rw [← hmx_eq a]; exact hbmy.2.2.2.2)
        (hq3 a.1) (hq3 a.2) (hq3 b)).2
      rw [← hmx_eq a] at hS2; dsimp [ε]; linarith
    have hMt2_nn : 0 ≤ Mt2 := Finset.sum_nonneg fun a _ =>
      mul_nonneg (ladderMu_pos (d := 3) hp0 hq0 hpq n 1 a).le (sq_nonneg _)
    have h2 := mul_le_mul (show 1 + Real.sqrt 3 ≤ 3 by linarith [sqrt3_hi])
      (mul_le_mul_of_nonneg_left (by nlinarith only [hMt2_le1, hM2_pos] : Mt2 * M2 ≤ M2)
        (by positivity : 0 ≤ Ls2 * ε))
      (mul_nonneg (by positivity) (mul_nonneg hMt2_nn hM2_pos.le)) (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left (by linarith [hraw] :
      (22 / 9 : ℝ) * ladderD 3 p q n 1 2 - (2 / 3 : ℝ) * t * ladderD 3 p q n 1 3 +
        (1 / 3 : ℝ) * ladderD 3 p q n 1 4 ≤ Ls2 * ε * (Mt2 * M2))
      (by positivity : 0 ≤ 1 + Real.sqrt 3)
    linarith
  have hproxy := resonant_rgLogPsi_le_ksProxy (d := 3) (by omega)
    (a2 := (22 / 3 : ℝ) * (1 + Real.sqrt 3)) (a4 := 3 * (1 + Real.sqrt 3))
    hp0 hq0 hpq hqp h4q hθ34 (by simpa using hks_hi) ht_le2 (by positivity) (by positivity) hM2'_pos
  have hdiff := rgLogPsiD3_ksProxy_diff hp0 hq0 hpq hM2_pos
    (ksProxyM2_pos (by omega : 2 ≤ 3) hp0 hq0 hpq hM2'_pos) hD1_2 hD2_2 hCl hK1 hK2'
  dsimp only at hproxy; rw [Nat.cast_ofNat] at hproxy
  unfold rgLogPsiD3 rgPhiD3 h3StarD3 at hdiff ⊢; dsimp [C₁, Δ, t] at hdiff ⊢
  linarith [hproxy, hdiff,
    mul_le_mul_of_nonneg_left hMt2_le_M2 (show 0 ≤ (1 / 3 : ℝ) * (L2 * ε) by positivity),
    show 0 ≤ 4 * L2 * C2 * ε * M2 by positivity, show 0 ≤ L1 * ε * M2 by positivity]

/-- **Ternary (`d = 3`) Phase-1 Global Trapping Theorem:**
Instantiates `phase1_trap_of_off_ks_step` for `d = 3`. -/
private lemma phase1_trap_d3 {C_tgt : ℝ} (hC_tgt : 0 < C_tgt) :
    ∃ C_trap > 0, ∃ δ₁ > 0, ∀ q : ℝ, qStarD 3 - δ₁ < q → q < qStarD 3 →
      let p := pKS_D 3 q + C_tgt * (qStarD 3 - q) ^ 2
      (∀ n : ℕ, 0 < edgeM2 3 p q n) →
      ∃ N : ℕ, ∀ k : ℕ, edgeM2 3 p q (N + k) ≤ C_trap * (qStarD 3 - q) := by
  obtain ⟨C2, hC2, _, _, _, _, hK⟩ := exists_kernQ_box_bounds
  obtain ⟨L1, hL1, L2, hL2, Ls1, hLs1, Ls2, hLs2, hOff⟩ := exists_off_ks_kernel_lip_d3
  set C₁ : ℝ := L1 + 4 * L2 * C2 + 3 * Ls2 + C2
  set K_Φ : ℝ := (1 + Real.sqrt 3) * (22 / 3 + 8 * Real.sqrt 3 + 12)
  refine phase1_trap_of_off_ks_step (d := 3) (by omega) rgPhiD3
    (c_quad := 1 / 40) (C₁ := C₁) (c_Δ := 128) (K_Φ := K_Φ) (ε_max := 1 / (40 * Ls1))
    (by norm_num) (by dsimp [C₁]; positivity) (by norm_num) (by dsimp [K_Φ]; positivity)
    (by positivity) ?_ ?_ hC_tgt
  · intro p q hp0 hq0 hpq hqp h4q hθ34 ht_lo hε n
    rw [rgPhiD3_eq_linear]
    have hb := linear_rgPhi_bounds (d := 3) hp0 hq0 hpq hqp h4q hθ34 ht_lo
      (hε.trans (min_le_left _ _)) (a2 := (22 / 3 : ℝ) * (1 + Real.sqrt 3))
      (a3 := 2 * Real.sqrt 3 * (1 + Real.sqrt 3)) (a4 := 3 * (1 + Real.sqrt 3))
      (by positivity) (by positivity) (by positivity) rgPhiD3_disc n
    dsimp [K_Φ]; exact ⟨hb.1, by linarith [hb.2]⟩
  · intro p q hp0 hq0 hpq hqp h4q hθ34 hks_hi ht_lo hε n h1 h2
    have h := rgLogPsiD3_step_off_ks hp0 hq0 hpq hqp h4q hθ34 (by simpa using hks_hi)
      ht_lo hε hC2 hL1 hL2 hLs1 hLs2
      (fun t x y h1 h2 h3 h4 h5 => (hK t x y h1 h2 h3 h4 h5).1) hOff n h1 h2
    unfold rgLogPsiD3 at h; simpa [C₁] using h

/-! ### Part III: Flagship `d = 3` Upper Asymptotic & Exact Two-Sided Curvature Limit -/

/-- **Flagship `d = 3` Upper Tricritical Quadratic Takeoff Bound:**
For EVERY `ε > 0`, `pCritD 3 q ≤ pKS_D 3 q + (cTriD 3 + ε) * (qStarD 3 - q)²` near `q₃*`! -/
theorem pCritD_tricritical_upper_asymptotic_d3 :
    ∀ ε > 0, ∃ δ > 0, ∀ q : ℝ, qStarD 3 - δ < q → q < qStarD 3 →
      pCritD 3 q ≤ pKS_D 3 q + (cTriD 3 + ε) * (qStarD 3 - q) ^ 2 :=
  pCritD_tricritical_upper_asymptotic_of_phase1_trap (by omega) fun hC => phase1_trap_d3 hC

/-- **Grand Flagship Theorem (Exact Ternary `d = 3` Tricritical Quadratic Takeoff Curvature):**
`\lim_{q \uparrow q_3^*} (pCritD 3 q - pKS_D 3 q) / (qStarD 3 - q)^2 = (27 + 9 √3) / 16`. -/
theorem pCritD_tricritical_curvature_limit_d3 :
    Filter.Tendsto
      (fun q : ℝ => (pCritD 3 q - pKS_D 3 q) / (qStarD 3 - q) ^ 2)
      (nhdsWithin (qStarD 3) (Set.Iio (qStarD 3)))
      (nhds ((27 + 9 * Real.sqrt 3) / 16)) := by
  rw [← cTriD_three]
  exact pCritD_tricritical_curvature_limit_of_upper (by omega)
    pCritD_tricritical_upper_asymptotic_d3

end CataloguedProofsAllD.TricriticalUpperCurvatureD3
