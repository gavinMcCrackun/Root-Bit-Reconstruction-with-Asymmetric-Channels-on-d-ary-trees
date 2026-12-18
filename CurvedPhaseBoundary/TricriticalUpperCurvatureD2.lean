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
# Pure First-Year Calculus Binary (`d = 2`) KS Tightness & Exact Tricritical Quadratic Curvature

This module supersedes the legacy Putinar Sum-of-Squares `d = 2` tricritical curvature proof
(`TricriticalExactSOS` + `TightTricriticalWing` + `TricriticalUpperCurvature`), completing a
**100% pure first-year calculus, zero-SOS, zero-computer-certificate** proof for `d = 2`
directly inside `DTreeModel`, unifying the entire all-`d ≥ 2` paper under one calculus framework:

1. **Part I — Pure First-Year Calculus 4-Term Kernel Bound (`u11_d2_kernel_bound_calculus`):**
   - Exact zero-`√2` collapse `3 kernQ2 - t kernQ3 + (1/2) kernQ4 = -P₃(v, D, t) / (2 D³)`.
   - Weighted AM–GM / first-year calculus proof of `P₃(v, D, t) ≥ 1/2` (mirroring the human
     `v = 0` split proof with `β₁(D) = (3/2) min(D, 2 - D)` and `β₂ = 5/7`).
2. **Part II — Closed Binary KS-Segment Tightness & Continuity at `q₂*` (Pure Calculus):**
   - `not_estimableD_ks_closed_segment_d2`: exact `¬ EstimableD 2 p q` on `2 (1 - p - q)² = 1`,
     `p² - 4 p q + q² ≤ 0`.
   - `continuousAt_pCritD_qStarD_d2_calculus`: exact continuity of `pCritD 2` at `q₂*`.
3. **Part III — Off-KS Linear-Rescaling Perturbation & Phase-1 Global Trapping (`d = 2`):**
   - Transfers `ineq_I_merge2` and `u11_d2_kernel_bound_calculus` off the KS line (`t² > 2`,
     `2 θ² ≤ 1`) via `rescale_lambda_q1_qd` (`d = 2`) + `BoxLip`.
   - Proves `rgLogPsiD2 (n + 1) - rgLogPsiD2 n ≤ -(1 / 108) M₂² + L₁ ε M₂ + 128 Δ`, trapping
     `edgeM2 2 p q (N + k) ≤ C_trap (qStarD 2 - q)` for all `k ≥ 0`.
4. **Part IV — Flagship Pure-Calculus `d = 2` Exact Tricritical Quadratic Takeoff Curvature:**
   - `pCritD_tricritical_upper_asymptotic_d2` & `pCritD_tricritical_curvature_limit_d2`:
     `\lim_{q \uparrow q_2^*} (pCritD 2 q - pKS_D 2 q) / (qStarD 2 - q)^2 = 54/23 + 63√2/46`.
-/

namespace CataloguedProofsAllD.TricriticalUpperCurvatureD2

open scoped BigOperators Topology
open RootBitEstimationD
open CataloguedProofsAllD.CurvedWingDetachmentAllD
  (pKS_D qStarD pStarD pCritD sqrt_d_gt_one one_sub_inv_sqrt_d_pos sqrt3_bounds)
open CataloguedProofsAllD.BlackwellContinuityAllD
open CataloguedProofsAllD.PostEdgeLadderAllD
open CataloguedProofsAllD.TricriticalCurvatureAllD
open CataloguedProofsAllD.TricriticalPhase2AllD
open CataloguedProofsAllD.TricriticalPhase1TrapAllD
open CataloguedProofsAllD.ShiftedRGD3Kernels (ineq_I_merge2)

/-! ### Part I: Pure First-Year Calculus 4-Term Kernel Bound (`d = 2`) -/

private lemma sq_sqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma cube_sqrt2 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
  rw [pow_succ, sq_sqrt2]

private lemma sqrt2_pell_2digit : (41 / 29 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 17 / 12 := by
  have h2 := sq_sqrt2
  exact ⟨by nlinarith only [h2, Real.sqrt_nonneg 2], by nlinarith only [h2, Real.sqrt_nonneg 2]⟩

/-- Universal 4-term zero-`√2` integer polynomial `P₃(v, D, t)` in `v = t - (x + y)` and
`D = 1 + x y`. -/
def shiftedRGP3 (v D t : ℝ) : ℝ :=
  6 * D ^ 3 * (2 - D) +
    6 * D ^ 2 * (2 * D - 1) * v ^ 2 +
    2 * D * (2 * D + 1) * t * v ^ 3 -
    (3 * D ^ 2 + 2 * D + 1) * v ^ 4

/-- **Exact 4-Term Zero-`√2` Collapse in Standardized Kernels:**
`3 kernQ2 t x y - t kernQ3 t x y + (1/2) kernQ4 t x y = -P₃(t - x - y, 1 + x y, t) / (2 D³)`. -/
theorem d2_fourterm_identity (t x y : ℝ) (hD : 1 + x * y ≠ 0) :
    3 * kernQ2 t x y - t * kernQ3 t x y + (1 / 2 : ℝ) * kernQ4 t x y =
      -shiftedRGP3 (t - (x + y)) (1 + x * y) t / (2 * (1 + x * y) ^ 3) := by
  unfold kernQ2 kernQ3 kernQ4 shiftedRGP3
  field_simp [hD]; ring

private lemma quad_nonneg_of_disc {K c0 c1 x : ℝ} (hK : 0 < K)
    (hdisc : c1 ^ 2 ≤ 4 * K * c0) : 0 ≤ c0 + c1 * x + K * x ^ 2 := by
  have hid : 4 * K * (c0 + c1 * x + K * x ^ 2) =
      (2 * K * x + c1) ^ 2 + (4 * K * c0 - c1 ^ 2) := by ring
  nlinarith only [hid, sq_nonneg (2 * K * x + c1), hdisc, hK]

private noncomputable def rgAD (D : ℝ) : ℝ :=
  (2 * Real.sqrt 2 - 2) * D + (4 - 3 * Real.sqrt 2)

private noncomputable def rgA1 (D s : ℝ) : ℝ :=
  6 * D ^ 3 - 7 * D ^ 2 + 4 +
    s * ((3 - 3 * Real.sqrt 2 / 2) * D ^ 2 +
      (2 - 3 * Real.sqrt 2) * D + (5 * Real.sqrt 2 / 2 - 3))

private noncomputable def rgB1 (D s : ℝ) : ℝ :=
  4 * D ^ 2 + (3 * Real.sqrt 2 - 4) * D + (7 - 9 * Real.sqrt 2 / 2) - s * rgAD D

private noncomputable def rgC1 (D s : ℝ) : ℝ :=
  -6 * D ^ 4 + 12 * D ^ 3 - 6 * D ^ 2 + 6 * D - 3 / 2 +
    s * ((3 * Real.sqrt 2 - 3) * D + (6 - 9 * Real.sqrt 2 / 2))

private noncomputable def rgA20 (D : ℝ) : ℝ := (9 / 2 : ℝ) * D ^ 3 - 7 * D ^ 2 + 4

private noncomputable def rgA21 (D : ℝ) : ℝ := (1 - Real.sqrt 2 / 2) * (3 * D ^ 2 + 2 * D + 1)

private noncomputable def rgB2 (D : ℝ) : ℝ :=
  3 * D ^ 3 - 3 * Real.sqrt 2 * D + 9 / 2 * Real.sqrt 2 - 6

private noncomputable def rgC2 (D s : ℝ) : ℝ :=
  6 * D ^ 3 - 6 * D ^ 2 + 6 * D - 3 / 2 +
    s * (-(3 / 2) * D ^ 3 + (3 * Real.sqrt 2 - 3) * D + (6 - 9 / 2 * Real.sqrt 2))

private lemma rg_case1_AD_B1_pos {D s : ℝ} (hD_lo : 1 / 2 ≤ D) (hs2 : 0 ≤ 2 - s) :
    0 < rgAD D ∧ 0 < rgB1 D s := by
  have h2 := sq_sqrt2
  obtain ⟨hs2_lo, hs2_hi⟩ := sqrt2_pell_2digit
  have hA : 0 < rgAD D := by
    have hid : rgAD D = (2 * Real.sqrt 2 - 2) * (D - 1 / 2) + (3 - 2 * Real.sqrt 2) := by
      unfold rgAD; ring
    nlinarith only [hid, hs2_lo, hs2_hi, hD_lo]
  have hB : 0 < rgB1 D s := by
    have hid : rgB1 D s = 4 * (D - Real.sqrt 2 / 8) ^ 2 +
        (3 * Real.sqrt 2 / 2 - 9 / 8) + (2 - s) * rgAD D := by
      unfold rgB1 rgAD; ring_nf; rw [h2]; ring
    nlinarith only [hid, sq_nonneg (D - Real.sqrt 2 / 8), hs2_lo, hs2, hA]
  exact ⟨hA, hB⟩

private lemma rg_P3_case1a {v D t : ℝ} (hs2 : 0 ≤ 2 - t ^ 2)
    (hD_lo : 1 / 2 ≤ D) (hD_le1 : D ≤ 1) :
    1 / 2 ≤ rgA1 D (t ^ 2) * v ^ 2 - rgB1 D (t ^ 2) * t * v + rgC1 D (t ^ 2) := by
  set s2 := Real.sqrt 2; set s := t ^ 2
  obtain ⟨hs2_lo, hs2_hi⟩ := sqrt2_pell_2digit
  obtain ⟨hA_pos, hB1_pos⟩ := rg_case1_AD_B1_pos hD_lo hs2
  have hD_pos : 0 < D := by linarith only [hD_lo]
  have hcomp : 3 * D * (rgA1 D s * v ^ 2 - rgB1 D s * t * v + rgC1 D s) =
      rgB1 D s * (v - (3 / 2) * D * t) ^ 2 + (3 * D * rgA1 D s - rgB1 D s) * v ^ 2 +
      3 * D * (rgC1 D s - (3 / 4) * D * s * rgB1 D s) := by dsimp [s]; ring
  have hpA : 0 ≤ 3 * D * rgA1 D s - rgB1 D s := by
    set u₁ := D - 1 / 2; set u₂ := D - 9 / 10
    have hu1_lo : 0 ≤ u₁ := by dsimp [u₁]; linarith only [hD_lo]
    have hu1_hi : u₁ ≤ 1 / 2 := by dsimp [u₁]; linarith only [hD_le1]
    have hu2_lo : -(2 / 5 : ℝ) ≤ u₂ := by dsimp [u₂]; linarith only [hD_lo]
    set gA := (-9 / 8 + 17 / 16 * s2) +
      u₁ * ((-7 / 4 + 23 / 8 * s2) + (-39 / 2 + 63 / 4 * s2) * u₁ + (-9 + 9 / 2 * s2) * u₁ ^ 2)
    set pA2 := (29257 / 2500 - 8241 / 1000 * s2) + (26799 / 500 - 3827 / 100 * s2) * u₂ +
      (4369 / 50 - 423 / 10 * s2) * u₂ ^ 2 + (309 / 5 - 9 * s2) * u₂ ^ 3 + 18 * u₂ ^ 4
    have hid : 3 * D * rgA1 D s - rgB1 D s = pA2 + (2 - s) * gA := by
      unfold rgA1 rgB1 rgAD; dsimp [pA2, gA, u₁, u₂, s2]; ring
    have hgA_nn : 0 ≤ gA := by
      have hu1_sq : u₁ ^ 2 ≤ 1 / 4 := by nlinarith only [hu1_lo, hu1_hi]
      have hbr : 0 ≤ (-7 / 4 + 23 / 8 * s2) + (-39 / 2 + 63 / 4 * s2) * u₁ +
          (-9 + 9 / 2 * s2) * u₁ ^ 2 := by nlinarith only [hs2_lo, hu1_lo, hu1_sq, sq_nonneg u₁]
      dsimp [gA]; nlinarith only [hs2_lo, hbr, hu1_lo]
    have hpA2_nn : 0 ≤ pA2 := by
      have hq0 : (7 / 250 : ℝ) ≤ 29257 / 2500 - 8241 / 1000 * s2 := by linarith only [hs2_hi]
      have hq1_lo : -(7 / 10 : ℝ) ≤ 26799 / 500 - 3827 / 100 * s2 := by linarith only [hs2_hi]
      have hq1_hi : 26799 / 500 - 3827 / 100 * s2 ≤ 0 := by linarith only [hs2_lo]
      have hq3_pos : 0 ≤ 309 / 5 - 9 * s2 := by linarith only [hs2_hi]
      have hq2_ge : (5 : ℝ) ≤ (4369 / 50 - 423 / 10 * s2) + (309 / 5 - 9 * s2) * u₂ := by
        nlinarith only [hs2_lo, hs2_hi, hq3_pos, hu2_lo]
      have hdisc : (26799 / 500 - 3827 / 100 * s2) ^ 2 ≤
          4 * 5 * (29257 / 2500 - 8241 / 1000 * s2) := by nlinarith only [hq0, hq1_lo, hq1_hi]
      have hquad := quad_nonneg_of_disc (x := u₂) (by norm_num : (0 : ℝ) < 5) hdisc
      have hrem : 0 ≤ ((4369 / 50 - 423 / 10 * s2) + (309 / 5 - 9 * s2) * u₂ - 5) * u₂ ^ 2 +
          18 * u₂ ^ 4 :=
        add_nonneg (mul_nonneg (by linarith only [hq2_ge]) (sq_nonneg u₂)) (by positivity)
      dsimp [pA2]; linarith only [hquad, hrem, show
        (29257 / 2500 - 8241 / 1000 * s2) + (26799 / 500 - 3827 / 100 * s2) * u₂ +
          (4369 / 50 - 423 / 10 * s2) * u₂ ^ 2 + (309 / 5 - 9 * s2) * u₂ ^ 3 + 18 * u₂ ^ 4 =
        ((29257 / 2500 - 8241 / 1000 * s2) + (26799 / 500 - 3827 / 100 * s2) * u₂ + 5 * u₂ ^ 2) +
          (((4369 / 50 - 423 / 10 * s2) + (309 / 5 - 9 * s2) * u₂ - 5) * u₂ ^ 2 + 18 * u₂ ^ 4)
        by ring]
    rw [hid]; nlinarith only [hpA2_nn, hgA_nn, hs2]
  have hpC : 1 / 2 ≤ rgC1 D s - (3 / 4) * D * s * rgB1 D s := by
    set u := D - 1 / 2
    have hu_lo : 0 ≤ u := by dsimp [u]; linarith only [hD_lo]
    have hu_hi : u ≤ 1 / 2 := by dsimp [u]; linarith only [hD_le1]
    have hu_sq : u ^ 2 ≤ 1 / 4 := by nlinarith only [hu_lo, hu_hi]
    have hu_cb : u ^ 3 ≤ 1 / 8 := by nlinarith only [hu_lo, hu_hi, hu_sq]
    set pC2 := (77 / 8 - 27 / 4 * s2) +
      u * ((-3 + 21 / 4 * s2) + (-6 + 3 / 2 * s2) * u - 6 * u ^ 2 - 6 * u ^ 3)
    set gC := (-27 / 4 + 39 / 8 * s2) + (3 / 2 - 9 / 8 * s2) * u +
      (15 / 2 - 15 / 4 * s2) * u ^ 2 + 3 * u ^ 3
    have hid : rgC1 D s - (3 / 4) * D * s * rgB1 D s - 1 / 2 =
        pC2 + (2 - s) * gC + (3 / 4) * D * rgAD D * (2 - s) ^ 2 := by
      unfold rgC1 rgB1 rgAD; dsimp [pC2, gC, u, s2]; ring
    have hgC_nn : 0 ≤ gC := by
      have hc2 : 0 < 15 / 2 - 15 / 4 * s2 := by linarith only [hs2_hi]
      have hhi : 0 ≤ (15 / 2 - 15 / 4 * s2) * u ^ 2 + 3 * u ^ 3 := by positivity
      dsimp [gC]; nlinarith only [hs2_lo, hs2_hi, hu_lo, hu_hi, hhi]
    have hpC2_nn : 0 ≤ pC2 := by
      have hbr : 0 ≤ (-3 + 21 / 4 * s2) + (-6 + 3 / 2 * s2) * u - 6 * u ^ 2 - 6 * u ^ 3 := by
        nlinarith only [hs2_lo, hu_lo, hu_hi, hu_sq, hu_cb]
      dsimp [pC2]; nlinarith only [hs2_hi, hbr, hu_lo]
    have hq_nn : 0 ≤ (3 / 4) * D * rgAD D * (2 - s) ^ 2 := by positivity
    nlinarith only [hid, hpC2_nn, hgC_nn, hs2, hq_nn]
  have hsq : 0 ≤ rgB1 D s * (v - (3 / 2) * D * t) ^ 2 :=
    mul_nonneg (le_of_lt hB1_pos) (sq_nonneg _)
  nlinarith only [hcomp, hsq, mul_nonneg hpA (sq_nonneg v), hpC, hD_pos]

private lemma rg_P3_case1b {v D t : ℝ} (hs2 : 0 ≤ 2 - t ^ 2)
    (hD_ge1 : 1 ≤ D) (hD_le : D ≤ 3 / 2) :
    1 / 2 ≤ rgA1 D (t ^ 2) * v ^ 2 - rgB1 D (t ^ 2) * t * v + rgC1 D (t ^ 2) := by
  set s2 := Real.sqrt 2; set s := t ^ 2
  obtain ⟨hs2_lo, hs2_hi⟩ := sqrt2_pell_2digit
  obtain ⟨hA_pos, hB1_pos⟩ := rg_case1_AD_B1_pos (D := D) (by linarith only [hD_ge1]) hs2
  have h2D_pos : 0 < 2 - D := by linarith only [hD_le]
  have hcomp : 3 * (2 - D) * (rgA1 D s * v ^ 2 - rgB1 D s * t * v + rgC1 D s) =
      rgB1 D s * (v - (3 / 2) * (2 - D) * t) ^ 2 + (3 * (2 - D) * rgA1 D s - rgB1 D s) * v ^ 2 +
      3 * (2 - D) * (rgC1 D s - (3 / 4) * (2 - D) * s * rgB1 D s) := by dsimp [s]; ring
  have hpA : 0 ≤ 3 * (2 - D) * rgA1 D s - rgB1 D s := by
    set u := D - 1; set w := 3 / 2 - D
    have hu_lo : 0 ≤ u := by dsimp [u]; linarith only [hD_ge1]
    have hu_hi : u ≤ 1 / 2 := by dsimp [u]; linarith only [hD_le]
    have hw_lo : 0 ≤ w := by dsimp [w]; linarith only [hD_le]
    have hw_hi : w ≤ 1 / 2 := by dsimp [w]; linarith only [hD_ge1]
    set gA := (-89 / 8 + 129 / 16 * s2) +
      w * ((-23 / 4 + 55 / 8 * s2) + (57 / 2 - 81 / 4 * s2) * w + (-9 + 9 / 2 * s2) * w ^ 2)
    set pA2 := (18 - 25 / 2 * s2) + (31 - 23 * s2) * u +
      (-13 + 27 * s2) * u ^ 2 + (-33 + 9 * s2) * u ^ 3 - 18 * u ^ 4
    have hid : 3 * (2 - D) * rgA1 D s - rgB1 D s = pA2 + (2 - s) * gA := by
      unfold rgA1 rgB1 rgAD; dsimp [pA2, gA, u, w, s2]; ring
    have hgA_nn : 0 ≤ gA := by
      have hw_sq : w ^ 2 ≤ 1 / 4 := by nlinarith only [hw_lo, hw_hi]
      have hbr : 0 ≤ (-23 / 4 + 55 / 8 * s2) + (57 / 2 - 81 / 4 * s2) * w +
          (-9 + 9 / 2 * s2) * w ^ 2 := by
        nlinarith only [hs2_lo, hs2_hi, hw_lo, hw_hi, hw_sq, sq_nonneg w]
      dsimp [gA]; nlinarith only [hs2_lo, hbr, hw_lo]
    have hpA2_nn : 0 ≤ pA2 := by
      have hq0 : (1 / 4 : ℝ) ≤ 18 - 25 / 2 * s2 := by linarith only [hs2_hi]
      have hq1_lo : -(8 / 5 : ℝ) ≤ 31 - 23 * s2 := by linarith only [hs2_hi]
      have hq1_hi : 31 - 23 * s2 ≤ 0 := by linarith only [hs2_lo]
      have hu_sq : u ^ 2 ≤ 1 / 4 := by nlinarith only [hu_lo, hu_hi]
      have hK_ge : (10 : ℝ) ≤ (-13 + 27 * s2) + (-33 + 9 * s2) * u - 18 * u ^ 2 := by
        nlinarith only [hs2_lo, hu_lo, hu_hi, hu_sq]
      have hdisc : (31 - 23 * s2) ^ 2 ≤ 4 * 10 * (18 - 25 / 2 * s2) := by
        nlinarith only [hq0, hq1_lo, hq1_hi]
      have hquad := quad_nonneg_of_disc (x := u) (by norm_num : (0 : ℝ) < 10) hdisc
      have hrem : 0 ≤ ((-13 + 27 * s2) + (-33 + 9 * s2) * u - 18 * u ^ 2 - 10) * u ^ 2 :=
        mul_nonneg (by linarith only [hK_ge]) (sq_nonneg u)
      dsimp [pA2]; linarith only [hquad, hrem, show
        (18 - 25 / 2 * s2) + (31 - 23 * s2) * u + (-13 + 27 * s2) * u ^ 2 +
          (-33 + 9 * s2) * u ^ 3 - 18 * u ^ 4 =
        ((18 - 25 / 2 * s2) + (31 - 23 * s2) * u + 10 * u ^ 2) +
          ((-13 + 27 * s2) + (-33 + 9 * s2) * u - 18 * u ^ 2 - 10) * u ^ 2 by ring]
    rw [hid]; nlinarith only [hpA2_nn, hgA_nn, hs2]
  have hpC : 1 / 2 ≤ rgC1 D s - (3 / 4) * (2 - D) * s * rgB1 D s := by
    set u := D - 1
    have hu_lo : 0 ≤ u := by dsimp [u]; linarith only [hD_ge1]
    have hu_hi : u ≤ 1 / 2 := by dsimp [u]; linarith only [hD_le]
    have hu_sq : u ^ 2 ≤ 1 / 4 := by nlinarith only [hu_lo, hu_hi]
    have hu_cb : u ^ 3 ≤ 1 / 8 := by nlinarith only [hu_lo, hu_hi, hu_sq]
    set pC2 := (11 / 2 - 15 / 4 * s2) +
      u * ((-15 / 2 + 33 / 4 * s2) - (3 / 2 * s2) * u - 6 * u ^ 2 - 6 * u ^ 3)
    set gC := (-15 / 4 + 27 / 8 * s2) + (51 / 4 - 69 / 8 * s2) * u +
      (-6 + 15 / 4 * s2) * u ^ 2 - 3 * u ^ 3
    have hid : rgC1 D s - (3 / 4) * (2 - D) * s * rgB1 D s - 1 / 2 =
        pC2 + (2 - s) * gC + (3 / 4) * (2 - D) * rgAD D * (2 - s) ^ 2 := by
      unfold rgC1 rgB1 rgAD; dsimp [pC2, gC, u, s2]; ring
    have hgC_nn : 0 ≤ gC := by
      dsimp [gC]; nlinarith only [hs2_lo, hs2_hi, hu_lo, hu_sq, hu_cb, sq_nonneg u]
    have hpC2_nn : 0 ≤ pC2 := by
      have hbr : 0 ≤ (-15 / 2 + 33 / 4 * s2) - (3 / 2 * s2) * u - 6 * u ^ 2 - 6 * u ^ 3 := by
        nlinarith only [hs2_lo, hs2_hi, hu_lo, hu_hi, hu_sq, hu_cb]
      dsimp [pC2]; nlinarith only [hs2_hi, hbr, hu_lo]
    have hq_nn : 0 ≤ (3 / 4) * (2 - D) * rgAD D * (2 - s) ^ 2 := by positivity
    nlinarith only [hid, hpC2_nn, hgC_nn, hs2, hq_nn]
  have hsq : 0 ≤ rgB1 D s * (v - (3 / 2) * (2 - D) * t) ^ 2 :=
    mul_nonneg (le_of_lt hB1_pos) (sq_nonneg _)
  nlinarith only [hcomp, hsq, mul_nonneg hpA (sq_nonneg v), hpC, h2D_pos]

private lemma rg_P3_case2 {v D t : ℝ} (ht0 : 0 ≤ t) (hs2 : 0 ≤ 2 - t ^ 2)
    (hv_neg : v < 0) (hD_lo : 1 / 2 ≤ D) (hD_hi : D ≤ 3) :
    1 / 2 ≤ (rgA20 D + t ^ 2 * rgA21 D) * v ^ 2 + rgB2 D * t * v + rgC2 D (t ^ 2) := by
  set s2 := Real.sqrt 2; set s := t ^ 2
  obtain ⟨hs2_lo, hs2_hi⟩ := sqrt2_pell_2digit
  have hs0 : 0 ≤ s := sq_nonneg t
  have ha2_1_nn : 0 ≤ rgA21 D :=
    mul_nonneg (by linarith only [hs2_hi]) (by nlinarith only [hD_lo])
  rcases le_or_gt (rgB2 D) 0 with hb2_le | hb2_pos
  · have ha2_0_nn : 0 ≤ rgA20 D := by
      have hid : rgA20 D = (27 * D - 28) ^ 2 * (27 * D + 14) / 4374 + 3260 / 2187 := by
        unfold rgA20; ring
      rw [hid]
      have hlin : 0 ≤ 27 * D + 14 := by linarith only [hD_lo]
      linarith only [mul_nonneg (sq_nonneg (27 * D - 28)) hlin]
    have hv2_nn : 0 ≤ (rgA20 D + s * rgA21 D) * v ^ 2 :=
      mul_nonneg (by nlinarith only [ha2_0_nn, hs0, ha2_1_nn]) (sq_nonneg v)
    have hbtv_nn : 0 ≤ rgB2 D * t * v := by
      rw [show rgB2 D * t * v = (-rgB2 D) * t * (-v) by ring]
      have hnb2 : 0 ≤ -rgB2 D := by linarith only [hb2_le]
      have hnv : 0 ≤ -v := by linarith only [hv_neg]
      positivity
    have hc2_ge : 1 / 2 ≤ rgC2 D s := by
      set c2_0 := 6 * D * (D - 1 / 2) ^ 2 + 9 / 2 * D - 2
      set c2_2 := (71 / 8 - 6 * s2) +
        (3 / 8 : ℝ) * (2 * D - 1) * (4 * (D - 3 / 4) ^ 2 + 8 * s2 - 21 / 4)
      have hid : rgC2 D s - 1 / 2 = ((2 - s) / 2) * c2_0 + (s / 2) * c2_2 := by
        unfold rgC2; dsimp [c2_0, c2_2, s2]; ring
      have h0 : 0 ≤ c2_0 := by
        have hsq : 0 ≤ 6 * D * (D - 1 / 2) ^ 2 := by
          have : 0 ≤ (D - 1 / 2) ^ 2 := sq_nonneg _; nlinarith only [hD_lo, this]
        dsimp [c2_0]; linarith only [hsq, hD_lo]
      have h2' : 0 ≤ c2_2 := by
        have ha : 0 < 71 / 8 - 6 * s2 := by linarith only [hs2_hi]
        have hb : 0 < 8 * s2 - 21 / 4 := by linarith only [hs2_lo]
        have hlin : 0 ≤ 2 * D - 1 := by linarith only [hD_lo]
        dsimp [c2_2]; nlinarith only [ha, hb, sq_nonneg (D - 3 / 4), hlin]
      nlinarith only [hid, h0, h2', hs0, hs2]
    linarith only [hv2_nn, hbtv_nn, hc2_ge]
  · have hD_ge1 : 1 ≤ D := by
      by_contra hlt; push Not at hlt
      set w := 1 - D
      have hw0 : 0 < w := by dsimp [w]; linarith only [hlt]
      have hw_hi : w ≤ 1 / 2 := by dsimp [w]; linarith only [hD_lo]
      have hid : -rgB2 D = (3 - 3 / 2 * s2) + w * (9 - 3 * s2 - 9 * w) + 3 * w ^ 3 := by
        unfold rgB2; dsimp [w, s2]; ring
      have h1 : 0 < 3 - 3 / 2 * s2 := by linarith only [hs2_hi]
      have h2' : 0 < 9 - 3 * s2 - 9 * w := by linarith only [hs2_hi, hw_hi]
      have h3 : 0 ≤ 3 * w ^ 3 := by positivity
      nlinarith only [hid, h1, h2', h3, hw0, hb2_pos]
    set pA2 := rgA20 D - (7 / 10 : ℝ) * rgB2 D
    set pC2 := rgC2 D s - (5 / 14 : ℝ) * s * rgB2 D
    have hcomp : (rgA20 D + s * rgA21 D) * v ^ 2 + rgB2 D * t * v + rgC2 D s =
        (7 / 10 : ℝ) * rgB2 D * (v + (5 / 7 : ℝ) * t) ^ 2 +
        (pA2 + s * rgA21 D) * v ^ 2 + pC2 := by dsimp [pA2, pC2, s]; ring
    have hpA2_nn : 0 ≤ pA2 := by
      set u := D - 7 / 4
      have hu_lo : 0 ≤ u + 3 / 4 := by dsimp [u]; linarith only [hD_ge1]
      have hid : pA2 = (-3 / 8 + 21 / 40 * s2) + (-49 / 20 + 21 / 10 * s2) * u +
          (28 / 5 : ℝ) * u ^ 2 + (12 / 5 : ℝ) * u ^ 3 := by
        dsimp [pA2, u]; unfold rgA20 rgB2; dsimp [s2]; ring
      have hq0 : (1 / 3 : ℝ) ≤ -3 / 8 + 21 / 40 * s2 := by linarith only [hs2_lo]
      have hq1_lo : 0 ≤ -49 / 20 + 21 / 10 * s2 := by linarith only [hs2_lo]
      have hq1_hi : -49 / 20 + 21 / 10 * s2 ≤ 3 / 5 := by linarith only [hs2_hi]
      have hdisc : (-49 / 20 + 21 / 10 * s2) ^ 2 ≤
          4 * (19 / 5 : ℝ) * (-3 / 8 + 21 / 40 * s2) := by nlinarith only [hq0, hq1_lo, hq1_hi]
      have hquad := quad_nonneg_of_disc (x := u) (by norm_num : (0 : ℝ) < 19 / 5) hdisc
      have hrem : 0 ≤ (12 / 5 : ℝ) * (u + 3 / 4) * u ^ 2 := by positivity
      rw [hid]
      linarith only [hquad, hrem, show
        (-3 / 8 + 21 / 40 * s2) + (-49 / 20 + 21 / 10 * s2) * u +
          (28 / 5 : ℝ) * u ^ 2 + (12 / 5 : ℝ) * u ^ 3 =
        ((-3 / 8 + 21 / 40 * s2) + (-49 / 20 + 21 / 10 * s2) * u + (19 / 5 : ℝ) * u ^ 2) +
          (12 / 5 : ℝ) * (u + 3 / 4) * u ^ 2 by ring]
    have hpC2_ge : 1 / 2 ≤ pC2 := by
      set u := D - 1; set w := 3 - D
      have hu_lo : 0 ≤ u := by dsimp [u]; linarith only [hD_ge1]
      have hw_lo : 0 ≤ w := by dsimp [w]; linarith only [hD_hi]
      have h2w : 0 ≤ 2 - w := by dsimp [w]; linarith only [hD_ge1]
      set gC := (-18 / 7 + 57 / 28 * s2) + (75 / 7 - 57 / 14 * s2) * u +
        (54 / 7 : ℝ) * u ^ 2 + (18 / 7 : ℝ) * u ^ 3
      set pC2_2 := (-116 / 7 + 171 / 14 * s2) + (90 / 7 - 57 / 7 * s2) * w +
        (6 / 7 : ℝ) * w ^ 2 * (2 - w)
      have hid : pC2 - 1 / 2 = pC2_2 + (2 - s) * gC := by
        dsimp [pC2, pC2_2, gC, u, w]; unfold rgC2 rgB2; dsimp [s2]; ring
      have hgC_nn : 0 ≤ gC := by
        have hc0 : 0 < -18 / 7 + 57 / 28 * s2 := by linarith only [hs2_lo]
        have hc1 : 0 < 75 / 7 - 57 / 14 * s2 := by linarith only [hs2_hi]
        dsimp [gC]; positivity
      have hpC2_2_nn : 0 ≤ pC2_2 := by
        have hc0 : 0 < -116 / 7 + 171 / 14 * s2 := by linarith only [hs2_lo]
        have hc1 : 0 < 90 / 7 - 57 / 7 * s2 := by linarith only [hs2_hi]
        dsimp [pC2_2]; positivity
      nlinarith only [hid, hgC_nn, hpC2_2_nn, hs2]
    have hsq : 0 ≤ (7 / 10 : ℝ) * rgB2 D * (v + (5 / 7 : ℝ) * t) ^ 2 :=
      mul_nonneg (by linarith only [hb2_pos]) (sq_nonneg _)
    have hvsq : 0 ≤ (pA2 + s * rgA21 D) * v ^ 2 :=
      mul_nonneg (by nlinarith only [hpA2_nn, hs0, ha2_1_nn]) (sq_nonneg v)
    linarith only [hcomp, hsq, hvsq, hpC2_ge]

/-- Pure first-year calculus weighted AM–GM proof that `1 / 2 ≤ shiftedRGP3 v D t` for `0 ≤ t`,
`t^2 ≤ 2` across the binary support region (zero SOS, zero Bernstein). -/
theorem shifted_rg_P3_ge_half_nonneg_t {v D t : ℝ}
    (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hD_lo : 1 / 2 ≤ D) (hD_hi : D ≤ 3) (hD_v : 0 ≤ v → D ≤ 3 / 2)
    (hq_sum : 0 ≤ (2 * D - 1) + (t / Real.sqrt 2) * (t - v) - (t - v) ^ 2)
    (hDelta : 0 ≤ (t - v) ^ 2 - 4 * (D - 1))
    (hq_prod : 0 ≤ (1 / 4 : ℝ) + (D - 1) ^ 2 +
      (t / Real.sqrt 2) * (t - v) * (3 / 2 - D) +
      (t ^ 2 / 2) * (D - 1) - (1 / 2 : ℝ) * ((t - v) ^ 2 - 2 * (D - 1))) :
    1 / 2 ≤ shiftedRGP3 v D t := by
  set s2 := Real.sqrt 2; set s := t ^ 2
  have h2 := sq_sqrt2
  have h2_3 := cube_sqrt2
  have h2_ne : s2 ≠ 0 := by positivity
  obtain ⟨hs2_lo, hs2_hi⟩ := sqrt2_pell_2digit
  have hs2 : 0 ≤ 2 - s := by linarith only [ht2]
  have ht_div : t / s2 = (s2 / 2) * t := by
    calc t / s2 = t * s2 / s2 ^ 2 := by field_simp [h2_ne]
      _ = (s2 / 2) * t := by dsimp [s2]; rw [h2]; ring
  set q_sum := (2 * D - 1) + (s2 / 2) * t * (t - v) - (t - v) ^ 2
  set Delta := (t - v) ^ 2 - 4 * (D - 1)
  set q_prod := (1 / 4 : ℝ) + (D - 1) ^ 2 + (s2 / 2) * t * (t - v) * (3 / 2 - D) +
    (s / 2) * (D - 1) - (1 / 2 : ℝ) * ((t - v) ^ 2 - 2 * (D - 1))
  have hq_sum' : 0 ≤ q_sum := by simpa [q_sum, ht_div, mul_assoc] using hq_sum
  have hq_prod' : 0 ≤ q_prod := by simpa [q_prod, s, ht_div, mul_assoc] using hq_prod
  set c3 := (3 * s2 / 2 - 2) * D ^ 2 + (s2 - 2) * D + (s2 / 2 - 2)
  have hc3_add2_nn : 0 ≤ c3 + 2 := by
    have hid : c3 + 2 = (3 * s2 - 4) / 2 * (D - 1 - s2) ^ 2 := by
      dsimp [c3, s2]; ring_nf; simp only [h2, h2_3]; ring
    rw [hid]; exact mul_nonneg (by linarith only [hs2_lo]) (sq_nonneg _)
  have hc3_neg : c3 < 0 := by
    have hid : -c3 =
        (2 / 5 : ℝ) * (3 - D) * (7 / 2 - 11 / 8 * s2) +
        (2 / 5 : ℝ) * (D - 1 / 2) * (26 - 17 * s2) +
        (3 * s2 / 2 - 2) * (D - 1 / 2) * (3 - D) := by dsimp [c3]; ring
    have h1 : (1 : ℝ) < 7 / 2 - 11 / 8 * s2 := by linarith only [hs2_hi]
    have h2' : (1 : ℝ) < 26 - 17 * s2 := by linarith only [hs2_hi]
    have h3 : 0 < 3 * s2 / 2 - 2 := by linarith only [hs2_lo]
    have hD1 : 0 ≤ D - 1 / 2 := by linarith only [hD_lo]
    have hD2 : 0 ≤ 3 - D := by linarith only [hD_hi]
    have h4 : 0 ≤ (3 * s2 / 2 - 2) * (D - 1 / 2) * (3 - D) := by positivity
    nlinarith only [hid, h1, h2', h4, hD1, hD2]
  have hlead_nn : 0 ≤ (3 * D ^ 2 + 2 * D + 1) * q_sum * v ^ 2 := by
    have : 0 ≤ 3 * D ^ 2 + 2 * D + 1 := by nlinarith only [hD_lo]
    positivity
  rcases le_or_gt 0 v with hv0 | hv_neg
  · have hP3_c1 : shiftedRGP3 v D t =
        (3 * D ^ 2 + 2 * D + 1) * q_sum * v ^ 2 + (c3 + 2) * t * v ^ 3 +
        (6 + 4 * t * v) * q_prod + (rgA1 D s * v ^ 2 - rgB1 D s * t * v + rgC1 D s) := by
      unfold shiftedRGP3 rgA1 rgB1 rgAD rgC1; dsimp [q_sum, q_prod, c3, s, s2]; ring
    have ht1_nn : 0 ≤ (c3 + 2) * t * v ^ 3 := by positivity
    have ht2_nn : 0 ≤ (6 + 4 * t * v) * q_prod := by positivity
    have hQ1 : 1 / 2 ≤ rgA1 D s * v ^ 2 - rgB1 D s * t * v + rgC1 D s := by
      rcases le_or_gt D 1 with hD_le1 | hD_gt1
      · exact rg_P3_case1a hs2 hD_lo hD_le1
      · exact rg_P3_case1b hs2 (le_of_lt hD_gt1) (hD_v hv0)
    linarith only [hP3_c1, hlead_nn, ht1_nn, ht2_nn, hQ1]
  · have hP3_c2 : shiftedRGP3 v D t =
        (3 * D ^ 2 + 2 * D + 1) * q_sum * v ^ 2 + c3 * t * v ^ 3 +
        (3 / 2 : ℝ) * D ^ 3 * Delta + 6 * q_prod +
        ((rgA20 D + s * rgA21 D) * v ^ 2 + rgB2 D * t * v + rgC2 D s) := by
      unfold shiftedRGP3 rgA20 rgA21 rgB2 rgC2; dsimp [q_sum, Delta, q_prod, c3, s, s2]; ring
    have hc3v_nn : 0 ≤ c3 * t * v ^ 3 := by
      rw [show c3 * t * v ^ 3 = (-c3) * t * (-v) ^ 3 by ring]
      have hnv : 0 ≤ -v := by linarith only [hv_neg]
      have hnc3 : 0 ≤ -c3 := by linarith only [hc3_neg]
      positivity
    have hDel_nn : 0 ≤ (3 / 2 : ℝ) * D ^ 3 * Delta := by
      have : 0 ≤ D ^ 3 := by positivity
      nlinarith only [hDelta, this]
    have hqp_nn : 0 ≤ 6 * q_prod := by linarith only [hq_prod']
    have hQ2 := rg_P3_case2 ht0 hs2 hv_neg hD_lo hD_hi
    linarith only [hP3_c2, hlead_nn, hc3v_nn, hDel_nn, hqp_nn, hQ2]

private lemma abs_le_sqrt2_of_q2 {t x : ℝ} (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 1 / 2 + t / Real.sqrt 2 * x - x ^ 2) : |x| ≤ Real.sqrt 2 := by
  have h2 := sq_sqrt2
  have h2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrat : |t / Real.sqrt 2| ≤ 1 := by
    rw [abs_div, abs_of_pos h2_pos, div_le_one h2_pos]
    have : |t| ^ 2 ≤ Real.sqrt 2 ^ 2 := by rw [sq_abs, h2]; exact ht2
    nlinarith only [this, abs_nonneg t, h2_pos]
  have htx : t / Real.sqrt 2 * x ≤ |x| := by
    have h1 := mul_le_mul_of_nonneg_right hrat (abs_nonneg x)
    rw [one_mul, ← abs_mul] at h1
    exact (le_abs_self _).trans h1
  have hq : |x| ^ 2 - |x| - 1 / 2 ≤ 0 := by rw [sq_abs]; linarith only [hx, htx]
  have hlo := sqrt2_pell_2digit.1
  nlinarith only [hq, h2, hlo, abs_nonneg x]

private lemma pre_quad_of_q2 {t x : ℝ}
    (hx : 0 ≤ 1 / 2 + t / Real.sqrt 2 * x - x ^ 2) : 0 ≤ 1 + t * x - x ^ 2 := by
  have h2 := sq_sqrt2
  have h2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by norm_num))
  have h2_lt2 : Real.sqrt 2 ≤ 2 := by nlinarith only [h2, h2_pos]
  have hc : Real.sqrt 2 * (t / Real.sqrt 2) = t := mul_div_cancel₀ t h2_pos.ne'
  have hid : 1 + t * x - x ^ 2 =
      Real.sqrt 2 * (1 / 2 + t / Real.sqrt 2 * x - x ^ 2) +
      (1 - Real.sqrt 2 / 2) + (Real.sqrt 2 - 1) * x ^ 2 := by
    calc 1 + t * x - x ^ 2
        = 1 + (Real.sqrt 2 * (t / Real.sqrt 2)) * x - x ^ 2 := by rw [hc]
      _ = _ := by ring
  have hmul : 0 ≤ Real.sqrt 2 * (1 / 2 + t / Real.sqrt 2 * x - x ^ 2) :=
    mul_nonneg h2_pos.le hx
  have hsq : 0 ≤ (Real.sqrt 2 - 1) * x ^ 2 := mul_nonneg (by linarith) (sq_nonneg x)
  linarith only [hid, hmul, hsq, h2_lt2]

private lemma prod_ge_neg_half_of_q2 {t x y : ℝ}
    (hx : 0 ≤ 1 / 2 + t / Real.sqrt 2 * x - x ^ 2)
    (hy : 0 ≤ 1 / 2 + t / Real.sqrt 2 * y - y ^ 2) : -(1 / 2 : ℝ) ≤ x * y := by
  rcases le_or_gt 0 x with hx0 | hx0 <;> rcases le_or_gt 0 y with hy0 | hy0
  · nlinarith only [mul_nonneg hx0 hy0]
  · have hxy : 0 < x - y := by linarith
    have hid : x * (1 / 2 + t / Real.sqrt 2 * y - y ^ 2) +
        (-y) * (1 / 2 + t / Real.sqrt 2 * x - x ^ 2) = (x - y) * (1 / 2 + x * y) := by ring
    have hnn : 0 ≤ (x - y) * (1 / 2 + x * y) := by
      rw [← hid]; nlinarith only [hx, hy, hx0, hy0]
    have h1 : 0 ≤ 1 / 2 + x * y := nonneg_of_mul_nonneg_right hnn hxy
    linarith
  · have hyx : 0 < y - x := by linarith
    have hid : y * (1 / 2 + t / Real.sqrt 2 * x - x ^ 2) +
        (-x) * (1 / 2 + t / Real.sqrt 2 * y - y ^ 2) = (y - x) * (1 / 2 + x * y) := by ring
    have hnn : 0 ≤ (y - x) * (1 / 2 + x * y) := by
      rw [← hid]; nlinarith only [hx, hy, hx0, hy0]
    have h1 : 0 ≤ 1 / 2 + x * y := nonneg_of_mul_nonneg_right hnn hyx
    linarith
  · nlinarith only [mul_pos_of_neg_of_neg hx0 hy0]

/-- **Pure-Calculus Binary (`d = 2`) Uniform Negative Kernel Bound:**
On `0 ≤ t`, `t² ≤ 2`, `0 ≤ 1/2 + (t/√2) x - x²`, `0 ≤ 1/2 + (t/√2) y - y²`,
`3 kernQ2 t x y - t kernQ3 t x y + (1/2) kernQ4 t x y ≤ -(1 / 108)`! -/
theorem u11_d2_kernel_bound_calculus {t x y : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 1 / 2 + t / Real.sqrt 2 * x - x ^ 2)
    (hy : 0 ≤ 1 / 2 + t / Real.sqrt 2 * y - y ^ 2) :
    3 * kernQ2 t x y - t * kernQ3 t x y + (1 / 2 : ℝ) * kernQ4 t x y ≤ -(1 / 108 : ℝ) := by
  have h2 := sq_sqrt2
  have h2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  set D := 1 + x * y
  set v := t - (x + y)
  have hx_abs := abs_le_sqrt2_of_q2 ht2 hx
  have hy_abs := abs_le_sqrt2_of_q2 ht2 hy
  have hD_lo : 1 / 2 ≤ D := by dsimp [D]; linarith only [prod_ge_neg_half_of_q2 hx hy]
  have hD_hi : D ≤ 3 := by
    have hm := mul_le_mul hx_abs hy_abs (abs_nonneg y) h2_pos.le
    rw [← abs_mul, ← sq, h2] at hm
    dsimp [D]; linarith only [(abs_le.mp hm).2]
  have hD_v : 0 ≤ v → D ≤ 3 / 2 := fun hv => by
    have hsum : x + y ≤ t := by dsimp [v] at hv; linarith
    have hprod : x * y ≤ 1 / 2 := by
      rcases le_or_gt 0 x with hx0 | hx0 <;> rcases le_or_gt 0 y with hy0 | hy0
      · nlinarith only [hx0, hy0, hsum, ht2, sq_nonneg (x - y)]
      · nlinarith only [hx0, hy0]
      · nlinarith only [hx0, hy0]
      · have hdiv : 0 ≤ t / Real.sqrt 2 := div_nonneg ht0 h2_pos.le
        have htx := mul_nonpos_of_nonneg_of_nonpos hdiv hx0.le
        have hty := mul_nonpos_of_nonneg_of_nonpos hdiv hy0.le
        nlinarith only [hx, hy, htx, hty, sq_nonneg (x - y)]
    dsimp [D]; linarith
  have hq_sum : 0 ≤ (2 * D - 1) + (t / Real.sqrt 2) * (t - v) - (t - v) ^ 2 := by
    linarith only [hx, hy, show (2 * D - 1) + (t / Real.sqrt 2) * (t - v) - (t - v) ^ 2 =
      (1 / 2 + t / Real.sqrt 2 * x - x ^ 2) + (1 / 2 + t / Real.sqrt 2 * y - y ^ 2) by
      dsimp [D, v]; ring]
  have hDelta : 0 ≤ (t - v) ^ 2 - 4 * (D - 1) := by
    rw [show (t - v) ^ 2 - 4 * (D - 1) = (x - y) ^ 2 by dsimp [D, v]; ring]; exact sq_nonneg _
  have hq_prod : 0 ≤ (1 / 4 : ℝ) + (D - 1) ^ 2 +
      (t / Real.sqrt 2) * (t - v) * (3 / 2 - D) +
      (t ^ 2 / 2) * (D - 1) - (1 / 2 : ℝ) * ((t - v) ^ 2 - 2 * (D - 1)) := by
    have htsq : (t / Real.sqrt 2) ^ 2 = t ^ 2 / 2 := by rw [div_pow, h2]
    rw [show (1 / 4 : ℝ) + (D - 1) ^ 2 + (t / Real.sqrt 2) * (t - v) * (3 / 2 - D) +
        (t ^ 2 / 2) * (D - 1) - (1 / 2 : ℝ) * ((t - v) ^ 2 - 2 * (D - 1)) =
        (1 / 2 + t / Real.sqrt 2 * x - x ^ 2) * (1 / 2 + t / Real.sqrt 2 * y - y ^ 2) by
      dsimp [D, v]; rw [← htsq]; ring]
    exact mul_nonneg hx hy
  have hP3 := shifted_rg_P3_ge_half_nonneg_t ht0 ht2 hD_lo hD_hi hD_v hq_sum hDelta hq_prod
  have hD_pos : 0 < D := by linarith
  rw [d2_fourterm_identity t x y hD_pos.ne']
  have hD_sq : D ^ 2 ≤ 9 := by nlinarith only [hD_lo, hD_hi]
  have hD_cb : 2 * D ^ 3 ≤ 54 := by nlinarith only [hD_lo, hD_hi, hD_sq]
  have h2D3_pos : 0 < 2 * D ^ 3 := by positivity
  rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by norm_num) h2D3_pos]
  nlinarith only [hP3, hD_cb]

/-! ### Part II: Binary Resonant Potential `rgLogPsiD2` & Closed KS-Segment Tightness -/

/-- Exact binary skewness resonance weight `h₃* = -2 (2 + √2) t`. -/
noncomputable def h3StarD2 (p q : ℝ) : ℝ :=
  -2 * (2 + Real.sqrt 2) * statT p q

lemma h3StarD2_drift (p q : ℝ) :
    h3StarD2 p q * (1 / Real.sqrt 2 - 1) = 2 * statT p q := by
  unfold h3StarD2
  have h2 := sq_sqrt2
  have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h2_ne]; ring_nf; rw [h2]; ring

/-- Resonant `(1 + √2)` binary tilt potential `Φ₂(n) = 6(1+√2) M₂ + h₃* M₃ + 2(1+√2) M₄`. -/
noncomputable def rgPhiD2 (p q : ℝ) (n : ℕ) : ℝ :=
  6 * (1 + Real.sqrt 2) * edgeM2 2 p q n +
    h3StarD2 p q * edgeM3 2 p q n +
    2 * (1 + Real.sqrt 2) * edgeM4 2 p q n

/-- Binary logarithmic Lyapunov functional `log Ψ₂(n) = log M₂(n) + Φ₂(n)`. -/
noncomputable def rgLogPsiD2 (p q : ℝ) (n : ℕ) : ℝ :=
  Real.log (edgeM2 2 p q n) + rgPhiD2 p q n

private lemma rgPhiD2_eq_linear (p q : ℝ) (n : ℕ) :
    rgPhiD2 p q n = 6 * (1 + Real.sqrt 2) * edgeM2 2 p q n -
      (2 * Real.sqrt 2 * (1 + Real.sqrt 2)) * statT p q * edgeM3 2 p q n +
      2 * (1 + Real.sqrt 2) * edgeM4 2 p q n := by
  have h2 := sq_sqrt2
  unfold rgPhiD2 h3StarD2
  calc _ = 6 * (1 + Real.sqrt 2) * edgeM2 2 p q n + 2 * (1 + Real.sqrt 2) * edgeM4 2 p q n -
        2 * (Real.sqrt 2 ^ 2 + Real.sqrt 2) * statT p q * edgeM3 2 p q n := by rw [h2]; ring
    _ = _ := by ring

/-- Unconditional nonnegativity `0 ≤ rgPhiD2` for ALL `t² ≤ 3` (Cauchy–Schwarz `M₃² ≤ M₂ M₄`)! -/
lemma rgPhiD2_nonneg {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (ht2 : statT p q ^ 2 ≤ 3) (n : ℕ) : 0 ≤ rgPhiD2 p q n := by
  rw [rgPhiD2_eq_linear]
  have h2 := sq_sqrt2
  refine linear_rgPhi_nonneg hp0 hq0 hpq ht2 (by positivity) (by positivity) ?_ n
  have hsq : (2 * Real.sqrt 2 * (1 + Real.sqrt 2)) ^ 2 = 8 * (1 + Real.sqrt 2) ^ 2 := by
    calc _ = 4 * Real.sqrt 2 ^ 2 * (1 + Real.sqrt 2) ^ 2 := by ring
      _ = _ := by rw [h2]; ring
  nlinarith only [hsq, sq_nonneg (1 + Real.sqrt 2)]

/-- Shared KS-proxy one-step difference identity and contraction for `d = 2`. -/
private lemma rgLogPsiD2_ksProxy_diff {p q c e1 : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hc : 0 ≤ c) (he1 : 0 ≤ e1)
    {n : ℕ} (hM2_pos : 0 < edgeM2 2 p q n) (hM2_ks_pos : 0 < ksProxyM2 2 p q n)
    (hD2 : ladderD 2 p q n 0 2 ≤ (-4 * statT p q * edgeM3 2 p q n + 4 * edgeM4 2 p q n) *
      edgeM2 2 p q n + e1 * edgeM2 2 p q n ^ 2)
    (hK : 3 * ladderD 2 p q n 0 2 - statT p q * ladderD 2 p q n 0 3 +
      (1 / 2 : ℝ) * ladderD 2 p q n 0 4 ≤ -c * edgeM2 2 p q n ^ 2) :
    (Real.log (ksProxyM2 2 p q n) + 6 * (1 + Real.sqrt 2) * ksProxyM2 2 p q n +
        h3StarD2 p q * ksProxyM3 2 p q n + 2 * (1 + Real.sqrt 2) * ksProxyM4 2 p q n) -
      rgLogPsiD2 p q n ≤ -(2 * c) * edgeM2 2 p q n ^ 2 + e1 * edgeM2 2 p q n := by
  have h2 := sq_sqrt2
  have h2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by norm_num))
  set t := statT p q
  set M2 := edgeM2 2 p q n; set M3 := edgeM3 2 p q n; set M4 := edgeM4 2 p q n
  set D2 := ladderD 2 p q n 0 2; set D3 := ladderD 2 p q n 0 3; set D4 := ladderD 2 p q n 0 4
  have hM2_sub : ksProxyM2 2 p q n - M2 = (1 / 2 : ℝ) * D2 := by
    simpa [D2, M2] using ksProxyM2_sub (by omega : 2 ≤ 2) p q n
  have hM3_sub : ksProxyM3 2 p q n - M3 =
      (1 / Real.sqrt 2 - 1) * M3 + (1 / (2 * Real.sqrt 2)) * D3 := by
    simpa [D3, M3] using ksProxyM3_sub (by omega : 2 ≤ 2) p q n
  have hM4_sub : ksProxyM4 2 p q n - M4 = -(1 / 2 : ℝ) * M4 + (1 / 4 : ℝ) * D4 := by
    have h := ksProxyM4_sub (by omega : 2 ≤ 2) p q n; norm_num at h; simpa [D4, M4] using h
  have hlog : Real.log (ksProxyM2 2 p q n) - Real.log M2 ≤ (ksProxyM2 2 p q n - M2) / M2 := by
    rw [← Real.log_div hM2_ks_pos.ne' hM2_pos.ne', ← div_sub_one hM2_pos.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hM2_ks_pos hM2_pos)
  have hM2_ratio : (ksProxyM2 2 p q n - M2) / M2 ≤ -2 * t * M3 + 2 * M4 + e1 * M2 := by
    rw [div_le_iff₀ hM2_pos, hM2_sub]
    linarith [hD2, show 0 ≤ e1 * M2 ^ 2 by positivity,
      show (-2 * t * M3 + 2 * M4 + e1 * M2) * M2 = (-2 * t * M3 + 2 * M4) * M2 + e1 * M2 ^ 2 by
        ring]
  have hΦ_diff : (6 * (1 + Real.sqrt 2) * ksProxyM2 2 p q n + h3StarD2 p q * ksProxyM3 2 p q n +
        2 * (1 + Real.sqrt 2) * ksProxyM4 2 p q n) - rgPhiD2 p q n =
      2 * t * M3 - (1 + Real.sqrt 2) * M4 +
      (1 + Real.sqrt 2) * (3 * D2 - t * D3 + (1 / 2 : ℝ) * D4) := by
    have hc2 : h3StarD2 p q * (1 / (2 * Real.sqrt 2)) = -(1 + Real.sqrt 2) * t := by
      unfold h3StarD2; dsimp [t]; field_simp [h2_pos.ne']; ring_nf; rw [h2]; ring
    unfold rgPhiD2
    linear_combination 6 * (1 + Real.sqrt 2) * hM2_sub + h3StarD2 p q * hM3_sub +
      2 * (1 + Real.sqrt 2) * hM4_sub + M3 * h3StarD2_drift p q + D3 * hc2
  have hK_mul : (1 + Real.sqrt 2) * (3 * D2 - t * D3 + (1 / 2 : ℝ) * D4) ≤ -(2 * c) * M2 ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ 1 + Real.sqrt 2),
      mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ 1 + Real.sqrt 2 by linarith)
        (show 0 ≤ c * M2 ^ 2 by positivity),
      show (1 + Real.sqrt 2) * (-c * M2 ^ 2) = -(1 + Real.sqrt 2) * (c * M2 ^ 2) by ring,
      show -(2 * c) * M2 ^ 2 = -(2 * (c * M2 ^ 2)) by ring]
  have hM4_neg : (2 - (1 + Real.sqrt 2)) * M4 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (edgeM4_nonneg (d := 2) hp0 hq0 hpq n)
  unfold rgLogPsiD2; linarith [hlog, hM2_ratio, hΦ_diff, hK_mul, hM4_neg]

/-- Closed-segment binary KS one-step contraction inside `DTreeModel`:
`rgLogPsiD2 (n + 1) - rgLogPsiD2 n ≤ -(1 / 54) * M₂(n)²`! -/
private lemma rgLogPsiD2_step_ks {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hKS : (2 : ℝ) * (1 - p - q) ^ 2 = 1) (hqp : q ≤ p)
    (hsliver : p ^ 2 - 4 * p * q + q ^ 2 ≤ 0) (n : ℕ)
    (hM2_pos : 0 < edgeM2 2 p q n) (hM2'_pos : 0 < edgeM2 2 p q (n + 1)) :
    rgLogPsiD2 p q (n + 1) - rgLogPsiD2 p q n ≤ -(1 / 54 : ℝ) * edgeM2 2 p q n ^ 2 := by
  have ht0 := statT_nonneg hp0 hq0 hqp
  have ht2 := statT_sq_le_two hp0 hq0 hsliver
  have hq2 : ∀ s : DTree 2 n, 0 ≤ 1 / 2 + statT p q / Real.sqrt 2 * edgeX 2 p q n s -
      edgeX 2 p q n s ^ 2 := fun s => by
    simpa using edgeX_support_qd_off_ks (d := 2) (by omega) hp0 hq0 hpq hKS.le n s
  have hD2 : ladderD 2 p q n 0 2 ≤ (-4 * statT p q * edgeM3 2 p q n + 4 * edgeM4 2 p q n) *
      edgeM2 2 p q n + 0 * edgeM2 2 p q n ^ 2 := by
    have h := ladderD_two_le_quad_bound (d := 2) hp0 hq0 hpq n 0
      (-2 * statT p q) (-2 * statT p q) 2 2 0 fun a b => by
      have hD : 0 < 1 + edgeX 2 p q n a * edgeX 2 p q n b := by
        linarith [prod_ge_neg_half_of_q2 (hq2 a) (hq2 b)]
      rw [show ladderX 2 p q n 0 a = edgeX 2 p q n a from rfl]
      linarith [ineq_I_merge2 ht2 hD (pre_quad_of_q2 (hq2 a)) (pre_quad_of_q2 (hq2 b))]
    change _ ≤ (-2 * statT p q * edgeM3 2 p q n + 2 * edgeM4 2 p q n) * edgeM2 2 p q n +
      (-2 * statT p q * edgeM3 2 p q n + 2 * edgeM4 2 p q n) * edgeM2 2 p q n +
      0 * (edgeM2 2 p q n * edgeM2 2 p q n) at h; linarith
  have hK : 3 * ladderD 2 p q n 0 2 - statT p q * ladderD 2 p q n 0 3 +
      (1 / 2 : ℝ) * ladderD 2 p q n 0 4 ≤ -(1 / 108 : ℝ) * edgeM2 2 p q n ^ 2 := by
    have h := ladderD_lincomb_le_const (d := 2) hp0 hq0 hpq n 0 3 (-statT p q) (1 / 2) (-(1 / 108))
      fun a b => by
      rw [show ladderX 2 p q n 0 a = edgeX 2 p q n a from rfl]
      linarith [u11_d2_kernel_bound_calculus ht0 ht2 (hq2 a) (hq2 b)]
    change _ ≤ -(1 / 108 : ℝ) * (edgeM2 2 p q n * edgeM2 2 p q n) at h; linarith
  have ⟨hM2_eq, hM3_eq, hM4_eq⟩ :=
    edgeM234_succ_eq_ksProxy_of_ks (d := 2) (by omega) hp0 hq0 hpq (by simpa using hKS) n
  have hdiff := rgLogPsiD2_ksProxy_diff hp0 hq0 hpq (by norm_num : (0 : ℝ) ≤ 1 / 108) le_rfl
    hM2_pos (by rw [← hM2_eq]; exact hM2'_pos) hD2 hK
  unfold rgLogPsiD2 rgPhiD2 at hdiff ⊢; rw [hM2_eq, hM3_eq, hM4_eq]; linarith

/-- **Pure-Calculus Binary (`d = 2`) Closed KS-Segment Tightness inside `DTreeModel`:**
For EVERY `(p, q)` on `2 (1 - p - q)² = 1`, `p² - 4 p q + q² ≤ 0`, `¬ EstimableD 2 p q`! -/
theorem not_estimableD_ks_closed_segment_d2 {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) (hKS : (2 : ℝ) * (1 - p - q) ^ 2 = 1)
    (hsliver : p ^ 2 - 4 * p * q + q ^ 2 ≤ 0) : ¬ EstimableD 2 p q :=
  not_estimableD_ks_closed_segment_of_step (d := 2) rgPhiD2 (by norm_num : (0 : ℝ) < 1 / 54)
    (fun hp hq hpq ht2 n => rgPhiD2_nonneg hp hq hpq ht2 n)
    (fun hp hq hpq hks hqp hsl n h1 h2 =>
      rgLogPsiD2_step_ks hp hq hpq (by simpa using hks) hqp hsl n h1 h2)
    hp0 hq0 hpq (by simpa using hKS) hsliver

/-- **Pure-Calculus Binary (`d = 2`) Boundary Continuity at `q₂*`:**
Zero `KSSliverClosure` / zero `SOS` dependency! -/
theorem continuousAt_pCritD_qStarD_d2_calculus : ContinuousAt (pCritD 2) (qStarD 2) :=
  continuousAt_pCritD_qStarD_of_ks_closed_segment (by omega) fun hp0 hq0 hpq hKS htri =>
    not_estimableD_ks_closed_segment_d2 hp0 hq0 hpq (by simpa using hKS) htri

/-! ### Part III: Off-KS Linear-Rescaling Perturbation & Phase-1 Global Trapping (`d = 2`) -/

private def OffKSBoundsD2 (L1 L2 : ℝ) : Prop :=
  (∀ t x y : ℝ, Real.sqrt 2 ≤ t → t ≤ 2 → |x| ≤ 2 → |y| ≤ 2 → (1 / 4 : ℝ) ≤ 1 + x * y →
    0 ≤ 1 / 2 + t / Real.sqrt 2 * x - x ^ 2 → 0 ≤ 1 / 2 + t / Real.sqrt 2 * y - y ^ 2 →
    kernQ2 t x y ≤ -2 * t * (x + y) + 2 * (x ^ 2 + y ^ 2) + L1 * (t ^ 2 - 2)) ∧
  (∀ t x y : ℝ, Real.sqrt 2 ≤ t → t ≤ 2 → |x| ≤ 2 → |y| ≤ 2 → (1 / 4 : ℝ) ≤ 1 + x * y →
    0 ≤ 1 / 2 + t / Real.sqrt 2 * x - x ^ 2 → 0 ≤ 1 / 2 + t / Real.sqrt 2 * y - y ^ 2 →
    3 * kernQ2 t x y - t * kernQ3 t x y + (1 / 2 : ℝ) * kernQ4 t x y ≤
      -(1 / 108 : ℝ) + L2 * (t ^ 2 - 2))

/-- **Unified Off-KS Perturbation Constants (`L₁, L₂`) for `d = 2`:**
Transfers `ineq_I_merge2` and `u11_d2_kernel_bound_calculus` past `t = √2` with `O(t²-2)` slack. -/
private lemma exists_off_ks_kernel_lip_d2 :
    ∃ L1 ≥ (1 : ℝ), ∃ L2 ≥ (1 : ℝ), OffKSBoundsD2 L1 L2 := by
  obtain ⟨LQ2, hLQ2, LQ3, hLQ3, LQ4, hLQ4, MQ3, hMQ3, hLip⟩ := exists_kernQ234_boxLip
  have h2_sq := sq_sqrt2
  set L1 := 10 * LQ2 + 40 + 1
  set L2 := 30 * LQ2 + 20 * LQ3 + 5 * LQ4 + MQ3 + 1
  refine ⟨L1, by dsimp [L1]; linarith, L2, by dsimp [L2]; linarith, ?_, ?_⟩
  · intro t x y ht_lo ht_hi hx hy hD hq2x hq2y
    have ⟨_, _, _, _, hqd_lam⟩ := rescale_lambda_q1_qd ht_lo ht_hi
    have ⟨hlp, hl1, h1ml, hx', hy', hD', ht_d, hdist⟩ := rescale_box_lip_dist ht_lo ht_hi hx hy hD
    set lam := r0Tri / ((t + Real.sqrt (t ^ 2 + 4)) / 2)
    have hI0 := ineq_I_merge2 (by rw [h2_sq]) (by linarith : 0 < 1 + (lam * x) * (lam * y))
      (pre_quad_of_q2 (hqd_lam 2 (by norm_num) x hq2x))
      (pre_quad_of_q2 (hqd_lam 2 (by norm_num) y hq2y))
    have hT := kernQ2_off_ks_transfer (cx := 2) (cy := 2) ht_lo (by norm_num) (by norm_num)
      hx hy hlp hl1 h1ml ht_d (hLip ht_lo ht_hi hx hx' hy hy' hD hD' hdist).1 (by linarith [hI0])
    dsimp [L1]; linarith
  · intro t x y ht_lo ht_hi hx hy hD hq2x hq2y
    have ⟨_, _, _, _, hqd_lam⟩ := rescale_lambda_q1_qd ht_lo ht_hi
    have ⟨_, _, _, hx', hy', hD', ht_d, hdist⟩ := rescale_box_lip_dist ht_lo ht_hi hx hy hD
    set lam := r0Tri / ((t + Real.sqrt (t ^ 2 + 4)) / 2)
    have hK0 := u11_d2_kernel_bound_calculus (Real.sqrt_nonneg 2) (by rw [h2_sq])
      (hqd_lam 2 (by norm_num) x hq2x) (hqd_lam 2 (by norm_num) y hq2y)
    have ⟨hL2', hL3', hL4', hB3'⟩ := hLip ht_lo ht_hi hx hx' hy hy' hD hD' hdist
    have hdiff := kernQ234_lincomb_diff_le (c2 := 3) (c3 := 1) (c4 := 1 / 2)
      (M2 := 3) (M3 := 1) (M4 := 1 / 2) (by norm_num) (by norm_num) le_rfl (by norm_num)
      ht_lo ht_hi ht_d hL2' hL3' hL4' hB3'
    have hε0 : 0 ≤ t ^ 2 - 2 := by nlinarith only [ht_lo, h2_sq, Real.sqrt_nonneg 2]
    dsimp [L2]
    linarith [hK0, hdiff, hε0, show (3 * LQ2 + 2 * 1 * LQ3 + (1 / 2 : ℝ) * LQ4) *
        (10 * (t ^ 2 - 2)) + 1 * MQ3 * (t ^ 2 - 2) + (t ^ 2 - 2) =
      (30 * LQ2 + 20 * LQ3 + 5 * LQ4 + MQ3 + 1) * (t ^ 2 - 2) by ring]

/-- **Off-KS One-Step Binary `rgLogPsiD2` Contraction (`d = 2`):**
`rgLogPsiD2 (n + 1) - rgLogPsiD2 n ≤ -(1 / 108) M₂² + L₁ ε M₂ + 128 Δ`! -/
private lemma rgLogPsiD2_step_off_ks {p q L1 L2 : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hqp : q ≤ p) (h4q : p ≤ 4 * q)
    (hθ34 : 1 - p - q ≤ 3 / 4) (hks_hi : (2 : ℝ) * (1 - p - q) ^ 2 ≤ 1)
    (ht_lo : Real.sqrt 2 ≤ statT p q)
    (hε_le : statT p q ^ 2 - 2 ≤ min (1 / 100) (1 / (216 * L2)))
    (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2) (hOff : OffKSBoundsD2 L1 L2)
    (n : ℕ) (hM2_pos : 0 < edgeM2 2 p q n) (hM2'_pos : 0 < edgeM2 2 p q (n + 1)) :
    rgLogPsiD2 p q (n + 1) - rgLogPsiD2 p q n ≤
      -(1 / 108 : ℝ) * edgeM2 2 p q n ^ 2 + L1 * (statT p q ^ 2 - 2) * edgeM2 2 p q n +
      128 * (1 - (2 : ℝ) * (1 - p - q) ^ 2) := by
  rcases hOff with ⟨h1_off, h2_off⟩
  have h2 := sq_sqrt2; set ε := statT p q ^ 2 - 2
  have ht0 : 0 ≤ statT p q := le_trans (Real.sqrt_nonneg 2) ht_lo
  have hε0 : 0 ≤ ε := by dsimp [ε]; nlinarith only [ht_lo, h2, Real.sqrt_nonneg 2]
  have hε_100 : ε ≤ 1 / 100 := hε_le.trans (min_le_left _ _)
  have hε_l2 : L2 * ε ≤ 1 / 216 := by
    have h1 := hε_le.trans (min_le_right _ _); rw [le_div_iff₀ (by positivity)] at h1; linarith
  have ht_le2 : statT p q ≤ 2 := by dsimp [ε] at hε_100; nlinarith only [hε_100, ht0]
  have hq2 : ∀ s : DTree 2 n, 0 ≤ 1 / 2 + statT p q / Real.sqrt 2 * edgeX 2 p q n s -
      edgeX 2 p q n s ^ 2 := fun s => by
    simpa using edgeX_support_qd_off_ks (d := 2) (by omega) hp0 hq0 hpq hks_hi n s
  have hD2 : ladderD 2 p q n 0 2 ≤ (-4 * statT p q * edgeM3 2 p q n + 4 * edgeM4 2 p q n) *
      edgeM2 2 p q n + (L1 * ε) * edgeM2 2 p q n ^ 2 := by
    have h := ladderD_two_le_quad_bound (d := 2) hp0 hq0 hpq n 0
      (-2 * statT p q) (-2 * statT p q) 2 2 (L1 * ε) fun a b => by
      have hb := tricritical_box_bounds (d := 2) hp0 hq0 hpq hqp h4q hθ34 n 0 a b
      have hI := h1_off (statT p q) (edgeX 2 p q n a) (edgeX 2 p q n b) ht_lo ht_le2
        hb.1 hb.2.1 hb.2.2.2.2 (hq2 a) (hq2 b)
      rw [show ladderX 2 p q n 0 a = edgeX 2 p q n a from rfl]; dsimp [ε]; linarith [hI]
    change _ ≤ (-2 * statT p q * edgeM3 2 p q n + 2 * edgeM4 2 p q n) * edgeM2 2 p q n +
      (-2 * statT p q * edgeM3 2 p q n + 2 * edgeM4 2 p q n) * edgeM2 2 p q n +
      L1 * ε * (edgeM2 2 p q n * edgeM2 2 p q n) at h; linarith
  have hK : 3 * ladderD 2 p q n 0 2 - statT p q * ladderD 2 p q n 0 3 +
      (1 / 2 : ℝ) * ladderD 2 p q n 0 4 ≤ -(1 / 216 : ℝ) * edgeM2 2 p q n ^ 2 := by
    have h := ladderD_lincomb_le_const (d := 2) hp0 hq0 hpq n 0 3 (-statT p q) (1 / 2) (-(1 / 216))
      fun a b => by
      have hb := tricritical_box_bounds (d := 2) hp0 hq0 hpq hqp h4q hθ34 n 0 a b
      have hpt := h2_off (statT p q) (edgeX 2 p q n a) (edgeX 2 p q n b) ht_lo ht_le2
        hb.1 hb.2.1 hb.2.2.2.2 (hq2 a) (hq2 b)
      rw [show ladderX 2 p q n 0 a = edgeX 2 p q n a from rfl]; dsimp [ε] at hε_l2; linarith [hpt]
    change _ ≤ -(1 / 216 : ℝ) * (edgeM2 2 p q n * edgeM2 2 p q n) at h; linarith
  have hproxy := resonant_rgLogPsi_le_ksProxy (d := 2) (by omega)
    (a2 := 6 * (1 + Real.sqrt 2)) (a4 := 2 * (1 + Real.sqrt 2))
    hp0 hq0 hpq hqp h4q hθ34 (by simpa using hks_hi) ht_le2 (by positivity) (by positivity) hM2'_pos
  have hdiff := rgLogPsiD2_ksProxy_diff hp0 hq0 hpq (by norm_num : (0 : ℝ) ≤ 1 / 216)
    (by positivity : 0 ≤ L1 * ε) hM2_pos (ksProxyM2_pos (by omega : 2 ≤ 2) hp0 hq0 hpq hM2'_pos)
    hD2 hK
  have hh3 : h3StarD2 p q = -(2 * Real.sqrt 2 * (1 + Real.sqrt 2) * statT p q) := by
    unfold h3StarD2
    calc -2 * (2 + Real.sqrt 2) * statT p q =
          -2 * (Real.sqrt 2 ^ 2 + Real.sqrt 2) * statT p q := by rw [h2]
      _ = _ := by ring
  dsimp only at hproxy; rw [Nat.cast_ofNat] at hproxy
  unfold rgLogPsiD2 rgPhiD2 at hdiff ⊢; rw [hh3] at hdiff ⊢; linarith [hproxy, hdiff]

/-- **Pure-Calculus Binary (`d = 2`) Phase-1 Global Trapping Theorem:**
Instantiates `phase1_trap_of_off_ks_step` for `d = 2`. -/
private lemma phase1_trap_d2 {C_tgt : ℝ} (hC_tgt : 0 < C_tgt) :
    ∃ C_trap > 0, ∃ δ₁ > 0, ∀ q : ℝ, qStarD 2 - δ₁ < q → q < qStarD 2 →
      let p := pKS_D 2 q + C_tgt * (qStarD 2 - q) ^ 2
      (∀ n : ℕ, 0 < edgeM2 2 p q n) →
      ∃ N : ℕ, ∀ k : ℕ, edgeM2 2 p q (N + k) ≤ C_trap * (qStarD 2 - q) := by
  obtain ⟨L1, hL1, L2, hL2, hOff⟩ := exists_off_ks_kernel_lip_d2
  have h2 := sq_sqrt2
  set K_Φ : ℝ := (1 + Real.sqrt 2) * (6 + 8 * Real.sqrt 2 + 8)
  refine phase1_trap_of_off_ks_step (d := 2) (by omega) rgPhiD2
    (c_quad := 1 / 108) (C₁ := L1) (c_Δ := 128) (K_Φ := K_Φ) (ε_max := 1 / (216 * L2))
    (by norm_num) (by linarith) (by norm_num) (by dsimp [K_Φ]; positivity) (by positivity)
    ?_ ?_ hC_tgt
  · intro p q hp0 hq0 hpq hqp h4q hθ34 ht_lo hε n
    rw [rgPhiD2_eq_linear]
    have hb := linear_rgPhi_bounds (d := 2) hp0 hq0 hpq hqp h4q hθ34 ht_lo
      (hε.trans (min_le_left _ _)) (a2 := 6 * (1 + Real.sqrt 2))
      (a3 := 2 * Real.sqrt 2 * (1 + Real.sqrt 2)) (a4 := 2 * (1 + Real.sqrt 2))
      (by positivity) (by positivity) (by positivity) (by
        have hsq : (2 * Real.sqrt 2 * (1 + Real.sqrt 2)) ^ 2 = 8 * (1 + Real.sqrt 2) ^ 2 := by
          calc _ = 4 * Real.sqrt 2 ^ 2 * (1 + Real.sqrt 2) ^ 2 := by ring
            _ = _ := by rw [h2]; ring
        nlinarith only [hsq, sq_nonneg (1 + Real.sqrt 2)]) n
    dsimp [K_Φ]; exact ⟨hb.1, by linarith [hb.2]⟩
  · intro p q hp0 hq0 hpq hqp h4q hθ34 hks_hi ht_lo hε n h1 h2'
    have h := rgLogPsiD2_step_off_ks hp0 hq0 hpq hqp h4q hθ34 (by simpa using hks_hi)
      ht_lo hε hL1 hL2 hOff n h1 h2'
    unfold rgLogPsiD2 at h; simpa using h

/-! ### Part IV: Flagship Pure-Calculus `d = 2` Exact Tricritical Quadratic Takeoff Curvature -/

/-- **Flagship Pure-Calculus `d = 2` Upper Tricritical Quadratic Takeoff Bound:**
For EVERY `ε > 0`, `pCritD 2 q ≤ pKS_D 2 q + (cTriD 2 + ε) * (qStarD 2 - q)²` near `q₂*`! -/
theorem pCritD_tricritical_upper_asymptotic_d2 :
    ∀ ε > 0, ∃ δ > 0, ∀ q : ℝ, qStarD 2 - δ < q → q < qStarD 2 →
      pCritD 2 q ≤ pKS_D 2 q + (cTriD 2 + ε) * (qStarD 2 - q) ^ 2 :=
  pCritD_tricritical_upper_asymptotic_of_phase1_trap (by omega) fun hC => phase1_trap_d2 hC

/-- **Grand Flagship Theorem (Pure-Calculus Binary `d = 2` Exact Tricritical Curvature):**
`\lim_{q \uparrow q_2^*} (pCritD 2 q - pKS_D 2 q) / (qStarD 2 - q)^2 = 54 / 23 + 63 √2 / 46`,
100% pure first-year calculus with ZERO SOS and ZERO computer certificates! -/
theorem pCritD_tricritical_curvature_limit_d2 :
    Filter.Tendsto
      (fun q : ℝ => (pCritD 2 q - pKS_D 2 q) / (qStarD 2 - q) ^ 2)
      (nhdsWithin (qStarD 2) (Set.Iio (qStarD 2)))
      (nhds (54 / 23 + 63 * Real.sqrt 2 / 46)) := by
  rw [← cTriD_two]
  exact pCritD_tricritical_curvature_limit_of_upper (by omega)
    pCritD_tricritical_upper_asymptotic_d2

end CataloguedProofsAllD.TricriticalUpperCurvatureD2
