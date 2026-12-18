/-
Copyright (c) 2026 Root Bit Estimation Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Root Bit Estimation Contributors
-/
import Foundation
import KSLine
import CurvedPhaseBoundary
import Computable

/-!
# Unified All-`d ≥ 2` Main Theorems (Rows 1–8)

This module is the single-entry index exporting every flagship theorem of the repository
uniformly for **all integer branching degrees `d ≥ 2`**, dispatching the three dedicated
low-degree edge cases (`d = 2, 3, 4`) and the uniform `d ≥ 5` book proof into clean
`∀ {d : ℕ} (hd : 2 ≤ d)` statements:

- **Row 1 (KS-Line Tightness):** `not_estimableD_ks_closed_segment`,
  `not_estimableD_ks_of_ratio_le_tricritical`, `estimableD_on_KS_iff`.
- **Row 2 (Blackwell Continuity & `pCritD = pKS_D`):** `pCritD_eq_pKS_iff`,
  `continuousAt_pCritD_qStarD`, `continuousOn_pCritD`, `pCritD_strictAnti`.
- **Row 3 (Curved-Wing On-Boundary Estimability):** `estimableD_curved_wing_boundary`,
  `estimableD_at_pCritD_of_lt_qStarD`.
- **Row 4 (Strict Detachment Past Tricriticality):** `pCritD_gt_pKS_of_lt_qStarD`.
- **Row 5 (Exact Bessel-`J₀` Cusp Asymptotics):** `pCritD_cusp_exact_limit`.
- **Row 6 (Exact Tricritical Quadratic Curvature):** `pCritD_tricritical_lower_asymptotic`,
  `pCritD_tricritical_upper_asymptotic`, `pCritD_tricritical_curvature_limit`.
- **Row 7 (Non-Algebraicity & Non-D-Finiteness):** `pCritD_not_algebraic_and_not_dFinite`.
- **Row 8 (Uniform All-`d` Turing Computability):** `approxPCritAllD`, `approxPCritAllD_spec`.
-/

namespace CataloguedProofsAllD.MainTheorems

open scoped Topology
open RootBitEstimation (besselJ0 cuspH)
open RootBitEstimationD
open CataloguedProofsAllD.CurvedWingDetachmentAllD
  (pKS_D qStarD pStarD pCritD pStarD_add_qStarD pStarD_eq_ratio_mul_qStarD
   qStarD_pos pKS_D_pos_of_lt pKS_D_add_q_lt_one d_mul_theta_sq_on_pKS
   sqrt3_bounds estimableD_on_KS_iff_of_ks_tight)
open CataloguedProofsAllD.BlackwellContinuityAllD
  (pCritD_eq_pKS_iff_of_ks_tight continuousAt_pCritD_qStarD_of_ks_tight)
open CataloguedProofsAllD.TricriticalCurvatureAllD (cTriD)
open CataloguedProofsAllD.TricriticalPhase1TrapAllD
  (pCritD_tricritical_curvature_limit_of_upper)
open Transcendence (IsAlgebraicOn IsDFiniteOn)

/-! ### Row 1: Unified All-`d ≥ 2` Kesten–Stigum Line Tightness -/

/-- **Row 1 (Unified Closed KS-Segment Tightness, All `d ≥ 2`):**
For EVERY integer branching degree `d ≥ 2` and EVERY `(p, q)` on the closed straight
Kesten–Stigum segment `d (1 - p - q)² = 1`, `p² - 4 p q + q² ≤ 0` (equivalently
`2 - √3 ≤ p / q ≤ 2 + √3`), root-bit estimation is impossible (`¬ EstimableD d p q`). -/
theorem not_estimableD_ks_closed_segment {d : ℕ} (hd : 2 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hKS : (d : ℝ) * (1 - p - q) ^ 2 = 1)
    (hsliver : p ^ 2 - 4 * p * q + q ^ 2 ≤ 0) :
    ¬ EstimableD d p q := by
  match d, hd with
  | 0, hd | 1, hd => omega
  | 2, _ =>
      exact TricriticalUpperCurvatureD2.not_estimableD_ks_closed_segment_d2
        hp0 hq0 hpq (by simpa using hKS) hsliver
  | 3, _ =>
      exact TricriticalUpperCurvatureD3.not_estimableD_ks_closed_segment_d3
        hp0 hq0 hpq (by simpa using hKS) hsliver
  | 4, _ =>
      exact ShiftedRGD4Chalkboard.not_estimableD_ks_closed_segment_d4
        hp0 hq0 hpq (by simpa using hKS) hsliver
  | k + 5, _ =>
      exact ShiftedRGAllD5Analytic.not_estimableD_ks_closed_segment_all_d_ge_5
        (by omega) hp0 hq0 hpq hKS hsliver

/-- **Row 1 (Unified Ratio Form of KS-Line Tightness, All `d ≥ 2`):**
For EVERY `d ≥ 2` and EVERY `(p, q)` on `d (1 - p - q)² = 1` with
`2 - √3 ≤ p / q ≤ 2 + √3`, `¬ EstimableD d p q`. -/
theorem not_estimableD_ks_of_ratio_le_tricritical {d : ℕ} (hd : 2 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hKS : (d : ℝ) * (1 - p - q) ^ 2 = 1)
    (hlo : 2 - Real.sqrt 3 ≤ p / q) (hhi : p / q ≤ 2 + Real.sqrt 3) :
    ¬ EstimableD d p q := by
  have h1 : (2 - Real.sqrt 3) * q ≤ p := (le_div_iff₀ hq0).mp hlo
  have h2 : p ≤ (2 + Real.sqrt 3) * q := (div_le_iff₀ hq0).mp hhi
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsliver : p ^ 2 - 4 * p * q + q ^ 2 ≤ 0 := by
    have hfac : p ^ 2 - 4 * p * q + q ^ 2 =
        (p - (2 + Real.sqrt 3) * q) * (p - (2 - Real.sqrt 3) * q) := by
      nlinarith
    rw [hfac]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact not_estimableD_ks_closed_segment hd hp0 hq0 hpq hKS hsliver

private lemma not_estimableD_pKS_of_mem_tricritical {d : ℕ} (hd : 2 ≤ d) {q : ℝ}
    (hlo : qStarD d ≤ q) (hhi : q ≤ pStarD d) : ¬ EstimableD d (pKS_D d q) q := by
  have hq0 : 0 < q := lt_of_lt_of_le (qStarD_pos hd) hlo
  have hq_lt : q < 1 - 1 / Real.sqrt (d : ℝ) := by
    have hqst := qStarD_pos hd
    linarith [pStarD_add_qStarD d]
  have hp0 : 0 < pKS_D d q := pKS_D_pos_of_lt hq_lt
  have hks : (d : ℝ) * (1 - pKS_D d q - q) ^ 2 = 1 := d_mul_theta_sq_on_pKS hd q
  have hsum : pKS_D d q + q < 1 := pKS_D_add_q_lt_one hd q
  have h1 := pStarD_add_qStarD d
  have h2 := pStarD_eq_ratio_mul_qStarD d
  have h3 : 0 < Real.sqrt 3 := by linarith [sqrt3_bounds.1]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrat_hi : pKS_D d q ≤ (2 + Real.sqrt 3) * q := by unfold pKS_D; nlinarith
  have hrat_lo : (2 - Real.sqrt 3) * q ≤ pKS_D d q := by
    have hq_le : q ≤ (2 + Real.sqrt 3) * pKS_D d q := by unfold pKS_D; nlinarith
    have hmul : (2 - Real.sqrt 3) * (2 + Real.sqrt 3) = 1 := by nlinarith
    have h2m3 : 0 < 2 - Real.sqrt 3 := by linarith [sqrt3_bounds.2]
    calc (2 - Real.sqrt 3) * q
        ≤ (2 - Real.sqrt 3) * ((2 + Real.sqrt 3) * pKS_D d q) :=
            mul_le_mul_of_nonneg_left hq_le h2m3.le
      _ = ((2 - Real.sqrt 3) * (2 + Real.sqrt 3)) * pKS_D d q := by ring
      _ = pKS_D d q := by rw [hmul, one_mul]
  exact not_estimableD_ks_of_ratio_le_tricritical hd hp0 hq0 hsum hks
    ((le_div_iff₀ hq0).mpr hrat_lo) ((div_le_iff₀ hq0).mpr hrat_hi)

/-- **Row 1 (Unified Complete On-KS `iff` Characterization, All `d ≥ 2`):**
For EVERY `d ≥ 2` and EVERY `0 < q < 1 - 1 / √d`:
`EstimableD d (pKS_D d q) q ↔ q < qStarD d ∨ pStarD d < q`. -/
theorem estimableD_on_KS_iff {d : ℕ} (hd : 2 ≤ d) {q : ℝ}
    (hq0 : 0 < q) (hq_lt : q < 1 - 1 / Real.sqrt (d : ℝ)) :
    EstimableD d (pKS_D d q) q ↔ q < qStarD d ∨ pStarD d < q :=
  estimableD_on_KS_iff_of_ks_tight hd (not_estimableD_pKS_of_mem_tricritical hd) hq0 hq_lt

/-! ### Row 2: Unified All-`d ≥ 2` Continuity & `pCritD = pKS_D` Characterization -/

/-- **Row 2 (Unified `pCritD = pKS_D` Characterization, All `d ≥ 2`):**
For EVERY `d ≥ 2` and EVERY `0 < q < 1 - 1 / √d`:
`pCritD d q = pKS_D d q ↔ qStarD d ≤ q ∧ q ≤ pStarD d`. -/
theorem pCritD_eq_pKS_iff {d : ℕ} (hd : 2 ≤ d) {q : ℝ}
    (hq0 : 0 < q) (hq_lt : q < 1 - 1 / Real.sqrt (d : ℝ)) :
    pCritD d q = pKS_D d q ↔ qStarD d ≤ q ∧ q ≤ pStarD d :=
  pCritD_eq_pKS_iff_of_ks_tight hd (not_estimableD_pKS_of_mem_tricritical hd) hq0 hq_lt

/-- **Row 2 (Unified Continuity of `pCritD d` at `qStarD d`, All `d ≥ 2`):** -/
theorem continuousAt_pCritD_qStarD {d : ℕ} (hd : 2 ≤ d) :
    ContinuousAt (pCritD d) (qStarD d) :=
  continuousAt_pCritD_qStarD_of_ks_tight hd (not_estimableD_pKS_of_mem_tricritical hd)

/-- **Row 2 (Global Continuity of `pCritD d` on `(0, 1)`, All `d ≥ 2`):** -/
theorem continuousOn_pCritD {d : ℕ} (_hd : 2 ≤ d) :
    ContinuousOn (pCritD d) (Set.Ioo 0 1) :=
  BlackwellContinuityAllD.continuousOn_pCritD_all_d d

/-- **Row 2 (Strict Antitonicity of `pCritD d` on `(0, 1 - 1 / √d)`, All `d ≥ 2`):** -/
theorem pCritD_strictAnti {d : ℕ} (hd : 2 ≤ d) {q₁ q₂ : ℝ}
    (hq₁0 : 0 < q₁) (hq_lt : q₁ < q₂) (hq₂_ks : q₂ < 1 - 1 / Real.sqrt (d : ℝ)) :
    pCritD d q₂ < pCritD d q₁ :=
  BlackwellContinuityAllD.pCritD_strictAnti_all_d hd hq₁0 hq_lt hq₂_ks

/-! ### Row 3: Curved-Wing On-Boundary Estimability (All `d ≥ 2`) -/

/-- **Row 3 (Curved-Wing On-Boundary Estimability, All `d ≥ 2`):** -/
theorem estimableD_curved_wing_boundary {d : ℕ} (hd : 2 ≤ d) {pc q : ℝ}
    (hp0 : 0 < pc) (hq0 : 0 < q) (hpq : pc + q < 1)
    (hAboveKS : (d : ℝ) * (1 - pc - q) ^ 2 < 1)
    (hbelow : ∀ ε > 0, ∃ p : ℝ, pc - ε < p ∧ p < pc ∧ 0 < p ∧ EstimableD d p q) :
    EstimableD d pc q :=
  CurvedWingOnBoundaryEstimable.estimableD_curved_wing_boundary_all_d
    hd hp0 hq0 hpq hAboveKS hbelow

/-- **Row 3 (Estimability at `pCritD d q` Along the Curved Wing, All `d ≥ 2`):** -/
theorem estimableD_at_pCritD_of_lt_qStarD {d : ℕ} (hd : 2 ≤ d) {q : ℝ}
    (hq0 : 0 < q) (hq_lt : q < qStarD d) :
    EstimableD d (pCritD d q) q :=
  BlackwellContinuityAllD.estimableD_at_pCritD_of_lt_qStarD hd hq0 hq_lt

/-! ### Row 4: Strict Detachment Past Tricriticality (All `d ≥ 2`) -/

/-- **Row 4 (Strict Detachment `pKS_D d q < pCritD d q` for `0 < q < qStarD d`, All `d ≥ 2`):** -/
theorem pCritD_gt_pKS_of_lt_qStarD {d : ℕ} (hd : 2 ≤ d) {q : ℝ}
    (hq0 : 0 < q) (hq_lt : q < qStarD d) :
    pKS_D d q < pCritD d q :=
  CurvedWingDetachmentAllD.pCritD_gt_pKS_of_lt_qStarD hd hq0 hq_lt

/-! ### Row 5: Exact Bessel-`J₀` Cusp Asymptotics (All `d ≥ 2`) -/

/-- **Row 5 (Exact Two-Sided Bessel-`J₀` Cusp Asymptotic Limit, All `d ≥ 2`):** -/
theorem pCritD_cusp_exact_limit {d : ℕ} (hd : 2 ≤ d) :
    ∃ j01 ∈ Set.Ioo (240 / 100 : ℝ) (241 / 100),
      besselJ0 j01 = 0 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) (240 / 100), 0 < besselJ0 x) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) (241 / 100), besselJ0 x = 0 → x = j01) ∧
      ∃ mStar ∈ Set.Ioo (1 / 2 : ℝ) (4 / 5),
        cuspH mStar (j01 / (2 * Real.sqrt (mStar * (1 - mStar)))) = 0 ∧
        (∀ m ∈ Set.Icc (1 / 2 : ℝ) (4 / 5),
          cuspH m (j01 / (2 * Real.sqrt (m * (1 - m)))) = 0 → m = mStar) ∧
        let γ_crit : ℝ :=
          (j01 * Real.log (d : ℝ)) / (2 * (d : ℝ) * Real.sqrt (mStar * (1 - mStar)))
        (254 / 100 : ℝ) < γ_crit / (Real.log (d : ℝ) / (d : ℝ)) ∧
        γ_crit / (Real.log (d : ℝ) / (d : ℝ)) < (255 / 100 : ℝ) ∧
        Filter.Tendsto (fun q : ℝ => (1 - 1 / (d : ℝ) - pCritD d q) * Real.log (1 / q))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds γ_crit) :=
  CuspUpperBesselAllD.pCritD_cusp_exact_limit_all_d hd

/-! ### Row 6: Unified All-`d ≥ 2` Exact Tricritical Quadratic Takeoff Curvature -/

/-- **Row 6 (Lower Tricritical Quadratic Takeoff Bound, All `d ≥ 2`):** -/
theorem pCritD_tricritical_lower_asymptotic {d : ℕ} (hd : 2 ≤ d) :
    ∀ ε > 0, ∃ δ > 0, ∀ q : ℝ, qStarD d - δ < q → q < qStarD d →
      pKS_D d q + (cTriD d - ε) * (qStarD d - q) ^ 2 ≤ pCritD d q :=
  TricriticalCurvatureAllD.pCritD_tricritical_lower_asymptotic_all_d hd

/-- **Row 6 (Unified Upper Tricritical Quadratic Takeoff Bound, All `d ≥ 2`):**
For EVERY integer branching degree `d ≥ 2` and EVERY `ε > 0`,
`pCritD d q ≤ pKS_D d q + (cTriD d + ε) * (qStarD d - q)²` near `q_d^*`. -/
theorem pCritD_tricritical_upper_asymptotic {d : ℕ} (hd : 2 ≤ d) :
    ∀ ε > 0, ∃ δ > 0, ∀ q : ℝ, qStarD d - δ < q → q < qStarD d →
      pCritD d q ≤ pKS_D d q + (cTriD d + ε) * (qStarD d - q) ^ 2 := by
  match d, hd with
  | 0, hd | 1, hd => omega
  | 2, _ => exact TricriticalUpperCurvatureD2.pCritD_tricritical_upper_asymptotic_d2
  | 3, _ => exact TricriticalUpperCurvatureD3.pCritD_tricritical_upper_asymptotic_d3
  | 4, _ => exact TricriticalUpperCurvatureD4.pCritD_tricritical_upper_asymptotic_d4
  | k + 5, _ =>
      exact TricriticalUpperCurvatureAllD5.pCritD_tricritical_upper_asymptotic_all_d_ge_5
        (by omega)

/-- **Row 6 (Unified Exact Two-Sided Tricritical Quadratic Curvature Limit, All `d ≥ 2`):**
For EVERY integer branching degree `d ≥ 2`:
`\lim_{q \uparrow q_d^*} (pCritD d q - pKS_D d q) / (qStarD d - q)^2 = cTriD d`. -/
theorem pCritD_tricritical_curvature_limit {d : ℕ} (hd : 2 ≤ d) :
    Filter.Tendsto
      (fun q : ℝ => (pCritD d q - pKS_D d q) / (qStarD d - q) ^ 2)
      (nhdsWithin (qStarD d) (Set.Iio (qStarD d)))
      (nhds (cTriD d)) :=
  pCritD_tricritical_curvature_limit_of_upper hd (pCritD_tricritical_upper_asymptotic hd)

/-! ### Row 7: Non-Algebraicity & Non-D-Finiteness (All `d ≥ 2`) -/

/-- **Row 7 (Non-Algebraicity & Non-D-Finiteness of `pCritD d`, All `d ≥ 2`):** -/
theorem pCritD_not_algebraic_and_not_dFinite {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ¬ IsAlgebraicOn (pCritD d) δ ∧ ¬ IsDFiniteOn (pCritD d) δ :=
  RootBitTranscendenceAllD.rootBit_pCritD_not_algebraic_and_not_dFinite_all_d hd hδ

/-! ### Row 8: Uniform All-`d ≥ 2` Turing Computability of `pCritD d` -/

/-- **Row 8 (Computable Rational Approximation Algorithm for `pCritD d`, All `d ≥ 2`):**
100% computable (non-`noncomputable`) rational algorithm approximating `pCritD d q`
to within any rational accuracy `ε > 0` across `q ∈ [0, 1) ∩ ℚ`. -/
def approxPCritAllD (d : ℕ) (hd : 2 ≤ d) (q ε : ℚ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hε : 0 < ε) : ℚ :=
  ComputableBoundaryAllD.approxPCritAllD d hd q ε hq0 hq1 hε

/-- **Row 8 (Exact Uniform Computability Specification for `pCritD d`, All `d ≥ 2`):**
For EVERY integer branching degree `d ≥ 2`, EVERY rational `q ∈ [0, 1)`, and EVERY rational
`ε > 0`, `|(approxPCritAllD d hd q ε hq0 hq1 hε : ℝ) - pCritD d (q : ℝ)| ≤ (ε : ℝ)`. -/
theorem approxPCritAllD_spec (d : ℕ) (hd : 2 ≤ d) (q ε : ℚ)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hε : 0 < ε) :
    |(approxPCritAllD d hd q ε hq0 hq1 hε : ℝ) - pCritD d (q : ℝ)| ≤ (ε : ℝ) :=
  ComputableBoundaryAllD.approxPCritAllD_spec d hd q ε hq0 hq1 hε

end CataloguedProofsAllD.MainTheorems
