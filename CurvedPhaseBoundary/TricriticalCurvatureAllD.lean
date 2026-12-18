/-
Copyright (c) 2026 Root Bit Estimation Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Root Bit Estimation Contributors
-/
import Foundation.DTreeModel
import CurvedPhaseBoundary.BlackwellContinuityAllD
import Foundation.PostEdgeLadderAllD

/-!
# Exact All-`d` Tricritical Quadratic Takeoff Curvature — Formulas, Ladder Core & Lower Bound

This module establishes the universal exact tricritical quadratic takeoff curvature formula
for **every** branching degree `d ≥ 2`:
- `w2D d := (d - 1) / (48 * (d + 1 + 4 * √d))`
- `aCubD d := 3 * (d - 1) * (d + 1 + 4 * √d)`
- `cTriD d := 9 * √d * (√d + 1) / (2 * (√d - 1) * (d + 1 + 4 * √d))`
  (with exact checkpoints `cTriD 2 = 54/23 + 63√2/46`, `cTriD 3 = (27 + 9√3)/16`,
  `cTriD 4 = 27/13`, `cTriD 5 = (135 + 9√5)/88`, `cTriD 16 = 10/11`).

It further builds the **off-KS universal `d`-ary binary-star ladder expansion** on standardized
post-edge variables `X_n = √u Z_n` (reused verbatim by `TricriticalUpperCurvatureAllD.lean`), and
proves the **uniform all-`d` (`d ≥ 2`) sharp quadratic lower curvature bound**:
- `pCritD_tricritical_lower_asymptotic_all_d`:
  `∀ ε > 0, ∃ δ > 0, ∀ q ∈ (qStarD d - δ, qStarD d),`
  `  pKS_D d q + (cTriD d - ε) * (qStarD d - q) ^ 2 ≤ pCritD d q`.
-/

namespace CataloguedProofsAllD.TricriticalCurvatureAllD

open scoped BigOperators Topology
open RootBitEstimationD CataloguedProofsAllD.PostEdgeLadderAllD
open CataloguedProofsAllD.CurvedWingDetachmentAllD
  (pKS_D qStarD pStarD pCritD sqrt_d_gt_one one_sub_inv_sqrt_d_pos sqrt3_bounds)
open CataloguedProofsAllD.BlackwellContinuityAllD
  (not_estimableD_of_gt_pCritD estimableD_of_lt_pCritD)

/-! ### Part I: Universal All-`d` Curvature Constants, Checkpoints & Directional Limits -/

/-- Exact universal fold curvature `w₂^{(d)} = (d - 1) / (48 (d + 1 + 4 √d))` in `(Δ, ε)` coords. -/
noncomputable def w2D (d : ℕ) : ℝ :=
  ((d : ℝ) - 1) / (48 * ((d : ℝ) + 1 + 4 * Real.sqrt (d : ℝ)))

/-- Exact universal cubic Landau damping coefficient `A_cub^{(d)} = 3 (d - 1) (d + 1 + 4 √d)`. -/
noncomputable def aCubD (d : ℕ) : ℝ :=
  3 * ((d : ℝ) - 1) * ((d : ℝ) + 1 + 4 * Real.sqrt (d : ℝ))

/-- Exact universal geometric tricritical takeoff curvature
`C_tri^{(d)} = 9 √d (√d + 1) / (2 (√d - 1) (d + 1 + 4 √d))`. -/
noncomputable def cTriD (d : ℕ) : ℝ :=
  9 * Real.sqrt (d : ℝ) * (Real.sqrt (d : ℝ) + 1) /
    (2 * (Real.sqrt (d : ℝ) - 1) * ((d : ℝ) + 1 + 4 * Real.sqrt (d : ℝ)))

/-- Exact directional slope `D_ε^{(d)} = lim_{q → q*_d⁻} (t^2 - 2) / (q*_d - q)`. -/
noncomputable def dEpsD (d : ℕ) : ℝ :=
  12 * Real.sqrt 3 / (1 - 1 / Real.sqrt (d : ℝ))

lemma w2D_pos {d : ℕ} (hd : 2 ≤ d) : 0 < w2D d := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdm1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hsd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by linarith)
  unfold w2D; positivity

lemma aCubD_pos {d : ℕ} (hd : 2 ≤ d) : 0 < aCubD d := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdm1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hsd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by linarith)
  unfold aCubD; positivity

lemma cTriD_pos {d : ℕ} (hd : 2 ≤ d) : 0 < cTriD d := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd1 : 1 < Real.sqrt (d : ℝ) := sqrt_d_gt_one hd
  unfold cTriD
  have hnum : 0 < 9 * Real.sqrt (d : ℝ) * (Real.sqrt (d : ℝ) + 1) := by positivity
  have hden : 0 < 2 * (Real.sqrt (d : ℝ) - 1) * ((d : ℝ) + 1 + 4 * Real.sqrt (d : ℝ)) := by
    have h1 : 0 < Real.sqrt (d : ℝ) - 1 := by linarith
    have h2 : 0 < (d : ℝ) + 1 + 4 * Real.sqrt (d : ℝ) := by positivity
    positivity
  exact div_pos hnum hden

lemma dEpsD_pos {d : ℕ} (hd : 2 ≤ d) : 0 < dEpsD d := by
  unfold dEpsD
  exact div_pos (by positivity) (one_sub_inv_sqrt_d_pos hd)

/-- Exact fold relation linking `cTriD d`, `dEpsD d`, and `aCubD d`:
`2 √d * C_tri^{(d)} = (((d - 1) / 2) * D_ε^{(d)})^2 / (4 * A_cub^{(d)})`. -/
lemma cTriD_fold_identity {d : ℕ} (hd : 2 ≤ d) :
    2 * Real.sqrt (d : ℝ) * cTriD d =
      (((d : ℝ) - 1) / 2 * dEpsD d) ^ 2 / (4 * aCubD d) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set s : ℝ := Real.sqrt (d : ℝ)
  have hsd1 : 1 < s := sqrt_d_gt_one hd
  have hsd_pos : 0 < s := by linarith
  have hsd_sq : s ^ 2 = (d : ℝ) := Real.sq_sqrt (by linarith)
  have h3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hden1 : s - 1 ≠ 0 := by linarith
  have hden2 : (d : ℝ) + 1 + 4 * s ≠ 0 := by positivity
  have hden4 : (d : ℝ) - 1 ≠ 0 := by linarith
  have h1m : 1 - 1 / s = (s - 1) / s := by field_simp [hsd_pos.ne']
  unfold cTriD dEpsD aCubD
  change 2 * s * (9 * s * (s + 1) / (2 * (s - 1) * ((d : ℝ) + 1 + 4 * s))) =
    (((d : ℝ) - 1) / 2 * (12 * Real.sqrt 3 / (1 - 1 / s))) ^ 2 /
      (4 * (3 * ((d : ℝ) - 1) * ((d : ℝ) + 1 + 4 * s)))
  rw [h1m]
  field_simp [hsd_pos.ne', hden1, hden2, hden4]
  rw [← hsd_sq]; ring_nf; rw [h3_sq]; ring

/-- Exact fold relation linking `cTriD d` and `w2D d`:
`2 √d * C_tri^{(d)} = w₂^{(d)} * (D_ε^{(d)})^2`. -/
lemma cTriD_eq_w2D_mul_dEpsD_sq {d : ℕ} (hd : 2 ≤ d) :
    2 * Real.sqrt (d : ℝ) * cTriD d = w2D d * dEpsD d ^ 2 := by
  rw [cTriD_fold_identity hd]
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : (d : ℝ) + 1 + 4 * Real.sqrt (d : ℝ) ≠ 0 := by positivity
  have hdm1 : (d : ℝ) - 1 ≠ 0 := by linarith
  unfold w2D aCubD
  field_simp [hden, hdm1]; ring

/-- Exact checkpoint `d = 2`: `C_tri^{(2)} = 54/23 + 63√2/46`. -/
theorem cTriD_two : cTriD 2 = 54 / 23 + 63 * Real.sqrt 2 / 46 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2_3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, h2]
  have h2_gt1 : 1 < Real.sqrt 2 := sqrt_d_gt_one (by norm_num)
  unfold cTriD; norm_num
  have hd1 : 0 < Real.sqrt 2 - 1 := by linarith
  have hd2 : 0 < (3 : ℝ) + 4 * Real.sqrt 2 := by positivity
  rw [div_eq_iff (by positivity)]
  ring_nf; rw [h2_3, h2]; ring

/-- Exact checkpoint `d = 3`: `C_tri^{(3)} = (27 + 9√3) / 16`. -/
theorem cTriD_three : cTriD 3 = (27 + 9 * Real.sqrt 3) / 16 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3_3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, h3]
  have h3_gt1 : 1 < Real.sqrt 3 := sqrt_d_gt_one (by norm_num)
  unfold cTriD; norm_num
  have hd1 : 0 < Real.sqrt 3 - 1 := by linarith
  rw [div_eq_iff (by positivity)]
  ring_nf; rw [h3_3, h3]; ring

/-- Exact checkpoint `d = 4`: `C_tri^{(4)} = 27 / 13` (exact rational!). -/
theorem cTriD_four : cTriD 4 = 27 / 13 := by
  unfold cTriD
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [h4]

/-- Exact checkpoint `d = 5`: `C_tri^{(5)} = (135 + 9√5) / 88`. -/
theorem cTriD_five : cTriD 5 = (135 + 9 * Real.sqrt 5) / 88 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, h5]
  have h5_gt1 : 1 < Real.sqrt 5 := sqrt_d_gt_one (by norm_num)
  unfold cTriD; norm_num
  have hd1 : 0 < Real.sqrt 5 - 1 := by linarith
  rw [div_eq_iff (by positivity)]
  ring_nf; rw [h5_3, h5]; ring

/-- Exact checkpoint `d = 16`: `C_tri^{(16)} = 10 / 11` (exact rational!). -/
theorem cTriD_sixteen : cTriD 16 = 10 / 11 := by
  unfold cTriD
  have h16 : Real.sqrt (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [h16]

lemma qStarD_pos {d : ℕ} (hd : 2 ≤ d) : 0 < qStarD d := by
  have h1 := one_sub_inv_sqrt_d_pos hd
  have h3m : 0 < 3 - Real.sqrt 3 := by linarith [sqrt3_bounds.2]
  unfold qStarD; positivity

lemma pStarD_pos {d : ℕ} (hd : 2 ≤ d) : 0 < pStarD d := by
  have h1 := one_sub_inv_sqrt_d_pos hd
  have h3p : 0 < 3 + Real.sqrt 3 := by linarith [sqrt3_bounds.1]
  unfold pStarD; positivity

lemma pStarD_add_qStarD (d : ℕ) : pStarD d + qStarD d = 1 - 1 / Real.sqrt (d : ℝ) := by
  unfold pStarD qStarD; ring

lemma pStarD_eq_pKS_D (d : ℕ) : pKS_D d (qStarD d) = pStarD d := by
  unfold pKS_D pStarD qStarD; ring

lemma pStarD_eq_ratio_qStarD (d : ℕ) : pStarD d = (2 + Real.sqrt 3) * qStarD d := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold pStarD qStarD
  ring_nf; rw [h3]; ring

lemma tricritical_poly_zero (d : ℕ) :
    pStarD d ^ 2 - 4 * pStarD d * qStarD d + qStarD d ^ 2 = 0 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [pStarD_eq_ratio_qStarD]
  linear_combination qStarD d ^ 2 * h3

lemma statT_sq_sub_two_eq {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) :
    statT p q ^ 2 - 2 = (p ^ 2 - 4 * p * q + q ^ 2) / (p * q) := by
  rw [statT_eq_ratio hp0 hq0, div_pow, Real.sq_sqrt (mul_pos hp0 hq0).le]
  field_simp [(mul_pos hp0 hq0).ne']; ring

lemma statT_tricritical_eq {d : ℕ} (hd : 2 ≤ d) :
    statT (pStarD d) (qStarD d) = Real.sqrt 2 := by
  have hp := pStarD_pos hd
  have hq := qStarD_pos hd
  have hsq : statT (pStarD d) (qStarD d) ^ 2 = 2 := by
    have h1 := statT_sq_sub_two_eq hp hq
    rw [tricritical_poly_zero d, zero_div] at h1; linarith
  have hqp : qStarD d ≤ pStarD d := by
    rw [pStarD_eq_ratio_qStarD]
    have h3 := sqrt3_bounds.1
    nlinarith [hq]
  have hnn : 0 ≤ statT (pStarD d) (qStarD d) := statT_nonneg hp hq hqp
  rw [← Real.sqrt_sq hnn, hsq]

/-- Directional limit of `Δ(q) / (q*_d - q)^2` along `p(q) = p_KS^{(d)}(q) + C (q*_d - q)^2`. -/
lemma tendsto_Delta_div_sq {d : ℕ} (hd : 2 ≤ d) (C : ℝ) :
    Filter.Tendsto
      (fun q => (1 - (d : ℝ) * (1 - (pKS_D d q + C * (qStarD d - q) ^ 2) - q) ^ 2) /
        (qStarD d - q) ^ 2)
      (nhdsWithin (qStarD d) (Set.Iio (qStarD d)))
      (nhds (2 * Real.sqrt (d : ℝ) * C)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hsd_sq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
  have hcont : ContinuousAt
      (fun q => 2 * Real.sqrt (d : ℝ) * C - (d : ℝ) * C ^ 2 * (qStarD d - q) ^ 2) (qStarD d) :=
    continuousAt_const.sub (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow 2))
  have hval : 2 * Real.sqrt (d : ℝ) * C - (d : ℝ) * C ^ 2 * (qStarD d - qStarD d) ^ 2 =
      2 * Real.sqrt (d : ℝ) * C := by ring
  have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (qStarD d)))
  rw [hval] at ht
  have ev_lt : ∀ᶠ q in nhdsWithin (qStarD d) (Set.Iio (qStarD d)), q < qStarD d :=
    self_mem_nhdsWithin
  refine ht.congr' (ev_lt.mono fun q hq => ?_)
  dsimp only
  have hne : qStarD d - q ≠ 0 := ne_of_gt (sub_pos.mpr hq)
  have hθ : 1 - (pKS_D d q + C * (qStarD d - q) ^ 2) - q =
      1 / Real.sqrt (d : ℝ) - C * (qStarD d - q) ^ 2 := by unfold pKS_D; ring
  rw [hθ]
  have hid : 1 - (d : ℝ) * (1 / Real.sqrt (d : ℝ) - C * (qStarD d - q) ^ 2) ^ 2 =
      (2 * Real.sqrt (d : ℝ) * C - (d : ℝ) * C ^ 2 * (qStarD d - q) ^ 2) * (qStarD d - q) ^ 2 := by
    set s := Real.sqrt (d : ℝ)
    have hsq : s ^ 2 = (d : ℝ) := hsd_sq
    field_simp [hsd_pos.ne']
    rw [← hsq]; ring
  rw [hid, mul_div_cancel_right₀ _ (pow_ne_zero 2 hne)]

/-- Directional limit of `(t^2 - 2) / (q*_d - q)` along `p(q) = p_KS^{(d)}(q) + C (q*_d - q)^2`. -/
lemma tendsto_eps_div {d : ℕ} (hd : 2 ≤ d) (C : ℝ) :
    Filter.Tendsto
      (fun q => (statT (pKS_D d q + C * (qStarD d - q) ^ 2) q ^ 2 - 2) / (qStarD d - q))
      (nhdsWithin (qStarD d) (Set.Iio (qStarD d)))
      (nhds (dEpsD d)) := by
  have hp := pStarD_pos hd
  have hq := qStarD_pos hd
  have h3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let pFn : ℝ → ℝ := fun q => pKS_D d q + C * (qStarD d - q) ^ 2
  let numFn : ℝ → ℝ := fun q =>
    6 * (pStarD d - qStarD d) +
    (6 + (2 * pStarD d - 4 * qStarD d) * C) * (qStarD d - q) +
    (6 * C) * (qStarD d - q) ^ 2 + C ^ 2 * (qStarD d - q) ^ 3
  have hp_at : pFn (qStarD d) = pStarD d := by dsimp [pFn]; rw [pStarD_eq_pKS_D]; ring
  have hp_cont : ContinuousAt pFn (qStarD d) := by
    dsimp [pFn]; unfold pKS_D
    exact (continuousAt_const.sub continuousAt_id).add
      (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow 2))
  have hnum_cont : ContinuousAt numFn (qStarD d) := by
    dsimp [numFn]
    exact (((continuousAt_const.add (continuousAt_const.mul
      (continuousAt_const.sub continuousAt_id))).add
      (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow 2))).add
      (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow 3)))
  have hden_ne : pFn (qStarD d) * qStarD d ≠ 0 := by rw [hp_at]; exact (mul_pos hp hq).ne'
  have hrat_cont : ContinuousAt (fun q => numFn q / (pFn q * q)) (qStarD d) :=
    hnum_cont.div (hp_cont.mul continuousAt_id) hden_ne
  have hval : numFn (qStarD d) / (pFn (qStarD d) * qStarD d) = dEpsD d := by
    rw [hp_at]
    have hnum0 : numFn (qStarD d) = 6 * (pStarD d - qStarD d) := by dsimp [numFn]; ring
    rw [hnum0]
    unfold dEpsD pStarD qStarD
    have h1 := one_sub_inv_sqrt_d_pos hd
    have h3p : 0 < 3 + Real.sqrt 3 := by linarith [sqrt3_bounds.1]
    have h3m : 0 < 3 - Real.sqrt 3 := by linarith [sqrt3_bounds.2]
    have hdenA : (1 - 1 / Real.sqrt (d : ℝ)) * (3 + Real.sqrt 3) / 6 *
        ((1 - 1 / Real.sqrt (d : ℝ)) * (3 - Real.sqrt 3) / 6) ≠ 0 := by positivity
    have h3_3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, h3_sq]
    rw [div_eq_div_iff hdenA h1.ne']
    ring_nf; rw [h3_3]; ring
  have ht := hrat_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (qStarD d)))
  rw [hval] at ht
  have ev_lt : ∀ᶠ q in nhdsWithin (qStarD d) (Set.Iio (qStarD d)), q < qStarD d :=
    self_mem_nhdsWithin
  have ev_p : ∀ᶠ q in nhdsWithin (qStarD d) (Set.Iio (qStarD d)), 0 < pFn q :=
    (hp_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Ioi_mem_nhds (by rw [hp_at]; exact hp))
  have ev_q : ∀ᶠ q in nhdsWithin (qStarD d) (Set.Iio (qStarD d)), 0 < q :=
    (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hq)
  refine ht.congr' ((ev_lt.and (ev_p.and ev_q)).mono fun q ⟨hqlt, hpq0, hq0⟩ => ?_)
  dsimp only
  have hne : qStarD d - q ≠ 0 := ne_of_gt (sub_pos.mpr hqlt)
  rw [show pKS_D d q + C * (qStarD d - q) ^ 2 = pFn q from rfl, statT_sq_sub_two_eq hpq0 hq0]
  have hp_diff : pFn q = pStarD d + (qStarD d - q) + C * (qStarD d - q) ^ 2 := by
    dsimp [pFn]; unfold pKS_D; linarith [pStarD_add_qStarD d]
  have hpoly : pFn q ^ 2 - 4 * pFn q * q + q ^ 2 = numFn q * (qStarD d - q) := by
    rw [hp_diff]; dsimp [numFn]
    have hq_diff : q = qStarD d - (qStarD d - q) := by ring
    nth_rw 1 [hq_diff]; nth_rw 1 [hq_diff]
    linear_combination tricritical_poly_zero d
  rw [hpoly, div_div, mul_div_mul_right _ _ hne]

/-! ### Part II: Off-KS Universal `d`-ary Ladder Identities & Support Box Bounds -/

/-- Canonical all-zero leaf tree in `DTree d n`. -/
def dTreeZero (d : ℕ) : ∀ n : ℕ, DTree d n
  | 0 => .leaf .zero
  | n + 1 => .node fun _ => dTreeZero d n

/-- Canonical all-zero ladder state in `LadderState d n k`. -/
def ladderStateZero (d n : ℕ) : ∀ k : ℕ, LadderState d n k
  | 0 => dTreeZero d n
  | k + 1 => (ladderStateZero d n k, dTreeZero d n)

/-- Exact off-KS moment recursion `edgePhiX d p q (· ^ m) (n + 1) = θ^m * ladderMk n (d - 1) m`
for EVERY `d ≥ 1` and EVERY `p > 0, q > 0, p + q < 1` (zero KS assumption!). -/
lemma edgePhiX_succ_eq_ladderMk_general {d : ℕ} (hd : 0 < d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (_hpq : p + q < 1) (n m : ℕ) :
    edgePhiX d p q (fun x => x ^ m) (n + 1) =
      (1 - p - q) ^ m * ladderMk d p q n (d - 1) m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  change edgePhiX (k + 1) p q (fun x => x ^ m) (n + 1) =
    (1 - p - q) ^ m * ladderMk (k + 1) p q n k m
  have hpq0 : p + q ≠ 0 := ne_of_gt (add_pos hp0 hq0)
  have hst0 : statPi0 p q * (1 - p) + statPi1 p q * q = statPi0 p q := by
    unfold statPi0 statPi1; field_simp [hpq0]; ring
  have hst1 : statPi0 p q * p + statPi1 p q * (1 - q) = statPi1 p q := by
    unfold statPi0 statPi1; field_simp [hpq0]; ring
  unfold edgePhiX ladderMk; rw [sum_dTree_succ]
  have hpt : ∀ c : Fin (k + 1) → DTree (k + 1) n,
      edgeMu (k + 1) p q (n + 1) (.node c) * edgeX (k + 1) p q (n + 1) (.node c) ^ m =
        (1 - p - q) ^ m *
          (ladderMu (k + 1) p q n k (ladderEquiv (k + 1) n k c) *
            ladderX (k + 1) p q n k (ladderEquiv (k + 1) n k c) ^ m) := fun c => by
    have hP := ladderP_eq_prod (k + 1) p q n k c
    have hQ := ladderQ_eq_prod (k + 1) p q n k c
    have hμ_eq : edgeMu (k + 1) p q (n + 1) (.node c) =
        ladderMu (k + 1) p q n k (ladderEquiv (k + 1) n k c) := by
      unfold edgeMu ladderMu; rw [edgeP_succ_eq, edgeQ_succ_eq, hP, hQ]
      linear_combination
        (∏ i : Fin (k + 1), edgeP (k + 1) p q n (c i)) * hst0 +
        (∏ i : Fin (k + 1), edgeQ (k + 1) p q n (c i)) * hst1
    have hdiff : edgeP (k + 1) p q (n + 1) (.node c) - edgeQ (k + 1) p q (n + 1) (.node c) =
        (1 - p - q) *
          (ladderP (k + 1) p q n k (ladderEquiv (k + 1) n k c) -
            ladderQ (k + 1) p q n k (ladderEquiv (k + 1) n k c)) := by
      rw [edgeP_succ_eq, edgeQ_succ_eq, hP, hQ]; ring
    have hX_eq : edgeX (k + 1) p q (n + 1) (.node c) =
        (1 - p - q) * ladderX (k + 1) p q n k (ladderEquiv (k + 1) n k c) := by
      unfold edgeX edgeZ ladderX; rw [hμ_eq, hdiff]; ring
    rw [hμ_eq, hX_eq, mul_pow]; ring
  simp_rw [hpt, ← Finset.mul_sum]; congr 1
  exact Fintype.sum_equiv (ladderEquiv (k + 1) n k) _ _ (fun _ => rfl)

/-- Exact initial variance `edgeM2 d p q 0 = (1 - p - q)^2`. -/
lemma edgeM2_zero_eq {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (_hpq : p + q < 1) :
    edgeM2 d p q 0 = (1 - p - q) ^ 2 := by
  have hpq0 : p + q ≠ 0 := ne_of_gt (add_pos hp0 hq0)
  have hpq_pos : 0 < p + q := add_pos hp0 hq0
  unfold edgeM2 edgePhiX
  have huniv : (Finset.univ : Finset (DTree d 0)) = {.leaf .zero, .leaf .one} := by
    ext t; cases t with
    | leaf b => cases b <;> simp
  rw [huniv, Finset.sum_pair (by intro h; cases h)]
  have hP0 : edgeP d p q 0 (.leaf .zero) = 1 - p := by
    unfold edgeP; change (1 - p) * 1 + p * 0 = 1 - p; ring
  have hQ0 : edgeQ d p q 0 (.leaf .zero) = q := by
    unfold edgeQ; change q * 1 + (1 - q) * 0 = q; ring
  have hP1 : edgeP d p q 0 (.leaf .one) = p := by
    unfold edgeP; change (1 - p) * 0 + p * 1 = p; ring
  have hQ1 : edgeQ d p q 0 (.leaf .one) = 1 - q := by
    unfold edgeQ; change q * 0 + (1 - q) * 1 = 1 - q; ring
  have hμ0 : edgeMu d p q 0 (.leaf .zero) = statPi0 p q := by
    unfold edgeMu; rw [hP0, hQ0]; unfold statPi0 statPi1; field_simp [hpq0]; ring
  have hμ1 : edgeMu d p q 0 (.leaf .one) = statPi1 p q := by
    unfold edgeMu; rw [hP1, hQ1]; unfold statPi0 statPi1; field_simp [hpq0]; ring
  have hZ0 : edgeZ d p q 0 (.leaf .zero) = statPi1 p q * (1 - p - q) := by
    unfold edgeZ; rw [hP0, hQ0, hμ0]
    have hπ0 : statPi0 p q ≠ 0 := (statPi0_pos hp0 hq0).ne'
    field_simp [hπ0]
  have hZ1 : edgeZ d p q 0 (.leaf .one) = -(statPi0 p q * (1 - p - q)) := by
    unfold edgeZ; rw [hP1, hQ1, hμ1]
    have hπ1 : statPi1 p q ≠ 0 := (statPi1_pos hp0 hq0).ne'
    field_simp [hπ1]; ring
  dsimp only; unfold edgeX
  rw [hμ0, hμ1, hZ0, hZ1]
  simp only [mul_pow, neg_sq, Real.sq_sqrt (statU_pos hp0 hq0).le]
  unfold statU statPi0 statPi1
  field_simp [hp0.ne', hq0.ne', hpq0]

/-- Off-KS post-edge support bounds `edgeX ∈ [-θ √(q/p), θ √(p/q)]`. -/
lemma edgeX_bounds_general {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n : ℕ) (s : DTree d n) :
    -(1 - p - q) * Real.sqrt (q / p) ≤ edgeX d p q n s ∧
      edgeX d p q n s ≤ (1 - p - q) * Real.sqrt (p / q) := by
  have h0 : 0 ≤ probDTree d p q n .zero s :=
    probDTree_nonneg hp0.le (by linarith) hq0.le (by linarith) n .zero s
  have h1 : 0 ≤ probDTree d p q n .one s :=
    probDTree_nonneg hp0.le (by linarith) hq0.le (by linarith) n .one s
  have hμ_pos := edgeMu_pos (d := d) hp0 hq0 hpq n s
  have hpq_pos : 0 < p + q := add_pos hp0 hq0
  have hμ_eq : edgeMu d p q n s =
      (q * probDTree d p q n .zero s + p * probDTree d p q n .one s) / (p + q) := by
    unfold edgeMu edgeP edgeQ statPi0 statPi1; field_simp [hpq_pos.ne']; ring
  have hdiff_eq : edgeP d p q n s - edgeQ d p q n s =
      (1 - p - q) * (probDTree d p q n .zero s - probDTree d p q n .one s) := by
    unfold edgeP edgeQ; ring
  have hθ_nn : 0 ≤ 1 - p - q := by linarith
  have hz_lo : -(1 - p - q) * statPi0 p q ≤ edgeZ d p q n s := by
    unfold edgeZ; rw [le_div_iff₀ hμ_pos, hμ_eq, hdiff_eq]
    have hid :
        statPi0 p q * statPi1 p q *
            ((1 - p - q) * (probDTree d p q n .zero s - probDTree d p q n .one s)) -
          -(1 - p - q) * statPi0 p q *
            ((q * probDTree d p q n .zero s + p * probDTree d p q n .one s) / (p + q)) =
          (1 - p - q) * q * probDTree d p q n .zero s / (p + q) := by
      unfold statPi0 statPi1; field_simp [hpq_pos.ne']; ring
    have hnn : 0 ≤ (1 - p - q) * q * probDTree d p q n .zero s / (p + q) := by positivity
    linarith
  have hz_hi : edgeZ d p q n s ≤ (1 - p - q) * statPi1 p q := by
    unfold edgeZ; rw [div_le_iff₀ hμ_pos, hμ_eq, hdiff_eq]
    have hid :
        (1 - p - q) * statPi1 p q *
            ((q * probDTree d p q n .zero s + p * probDTree d p q n .one s) / (p + q)) -
          statPi0 p q * statPi1 p q *
            ((1 - p - q) * (probDTree d p q n .zero s - probDTree d p q n .one s)) =
          (1 - p - q) * p * probDTree d p q n .one s / (p + q) := by
      unfold statPi0 statPi1; field_simp [hpq_pos.ne']; ring
    have hnn : 0 ≤ (1 - p - q) * p * probDTree d p q n .one s / (p + q) := by positivity
    linarith
  have hsu_nn : 0 ≤ Real.sqrt (statU p q) := Real.sqrt_nonneg _
  have hsu_eq : Real.sqrt (statU p q) = (p + q) / Real.sqrt (p * q) := by
    unfold statU; rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hpq_pos.le]
  have hp_ne : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
  have hq_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
  have hlo_id : Real.sqrt (statU p q) * (-(1 - p - q) * statPi0 p q) =
      -(1 - p - q) * Real.sqrt (q / p) := by
    rw [hsu_eq]; unfold statPi0
    rw [Real.sqrt_mul hp0.le q, Real.sqrt_div hq0.le p]
    have hq_sq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
    field_simp [hpq_pos.ne', hp_ne, hq_ne]; rw [hq_sq]
  have hhi_id : Real.sqrt (statU p q) * ((1 - p - q) * statPi1 p q) =
      (1 - p - q) * Real.sqrt (p / q) := by
    rw [hsu_eq]; unfold statPi1
    rw [Real.sqrt_mul hp0.le q, Real.sqrt_div hp0.le q]
    have hp_sq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0.le
    field_simp [hpq_pos.ne', hp_ne, hq_ne]; rw [hp_sq]
  unfold edgeX
  exact ⟨by rw [← hlo_id]; exact mul_le_mul_of_nonneg_left hz_lo hsu_nn,
         by rw [← hhi_id]; exact mul_le_mul_of_nonneg_left hz_hi hsu_nn⟩

/-- Off-KS unconditional `q₁` support invariant `0 ≤ 1 + t * ladderX - ladderX^2`
for ALL `d, p, q`. -/
lemma ladderX_support_q1_general {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n : ℕ) : ∀ (k : ℕ) (s : LadderState d n k),
      0 ≤ 1 + statT p q * ladderX d p q n k s - ladderX d p q n k s ^ 2
  | 0, s => by
      have ⟨hlo, hhi⟩ := edgeX_bounds_general (d := d) hp0 hq0 hpq n s
      have hθ_lt1 : 1 - p - q < 1 := by linarith
      have hlo1 : -Real.sqrt (q / p) ≤ edgeX d p q n s := by
        have h1 : 0 ≤ Real.sqrt (q / p) := Real.sqrt_nonneg _
        nlinarith
      have hhi1 : edgeX d p q n s ≤ Real.sqrt (p / q) := by
        have h1 : 0 ≤ Real.sqrt (p / q) := Real.sqrt_nonneg _
        nlinarith
      have hprod : 0 ≤ (edgeX d p q n s + Real.sqrt (q / p)) *
          (Real.sqrt (p / q) - edgeX d p q n s) := mul_nonneg (by linarith) (by linarith)
      have hp_ne : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
      have hq_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
      have hmul : Real.sqrt (q / p) * Real.sqrt (p / q) = 1 := by
        rw [Real.sqrt_div hq0.le, Real.sqrt_div hp0.le]; field_simp [hp_ne, hq_ne]
      have hsub : Real.sqrt (p / q) - Real.sqrt (q / p) = statT p q := by
        rw [statT_eq_ratio hp0 hq0, Real.sqrt_div hp0.le, Real.sqrt_div hq0.le,
          Real.sqrt_mul hp0.le]
        have hp_sq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0.le
        have hq_sq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
        field_simp [hp_ne, hq_ne]; nlinarith only [hp_sq, hq_sq]
      change 0 ≤ 1 + statT p q * edgeX d p q n s - edgeX d p q n s ^ 2
      have hid : (edgeX d p q n s + Real.sqrt (q / p)) *
          (Real.sqrt (p / q) - edgeX d p q n s) =
          1 + statT p q * edgeX d p q n s - edgeX d p q n s ^ 2 := by
        calc _ = Real.sqrt (q / p) * Real.sqrt (p / q) +
              (Real.sqrt (p / q) - Real.sqrt (q / p)) * edgeX d p q n s -
              edgeX d p q n s ^ 2 := by ring
          _ = _ := by rw [hmul, hsub]
      linarith
  | k + 1, (a, b) => by
      have ih_a := ladderX_support_q1_general hp0 hq0 hpq n k a
      have ih_b := ladderX_support_q1_general hp0 hq0 hpq n 0 b
      have hsucc := ladderMu_X_succ (d := d) hp0 hq0 hpq n k a b
      rw [hsucc.2]
      have hD_ne : 1 + ladderX d p q n k a * edgeX d p q n b ≠ 0 := by
        intro h0; have hpos := ladderMu_pos (d := d) hp0 hq0 hpq n (k + 1) (a, b)
        rw [hsucc.1] at hpos; unfold mergeD at hpos; rw [h0, mul_zero] at hpos; linarith
      rw [mergeX_quad_eq hD_ne]
      exact div_nonneg (mul_nonneg ih_a ih_b) (sq_nonneg _)

/-- Exact interval bounds `ladderX ∈ [-√(q/p), √(p/q)]` for ALL `d, p, q, n, k, s`. -/
lemma ladderX_interval_general {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n k : ℕ) (s : LadderState d n k) :
    -Real.sqrt (q / p) ≤ ladderX d p q n k s ∧ ladderX d p q n k s ≤ Real.sqrt (p / q) := by
  have hq1 := ladderX_support_q1_general hp0 hq0 hpq n k s
  have hp_ne : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
  have hq_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
  have hmul : Real.sqrt (q / p) * Real.sqrt (p / q) = 1 := by
    rw [Real.sqrt_div hq0.le, Real.sqrt_div hp0.le]; field_simp [hp_ne, hq_ne]
  have hsub : Real.sqrt (p / q) - Real.sqrt (q / p) = statT p q := by
    rw [statT_eq_ratio hp0 hq0, Real.sqrt_div hp0.le, Real.sqrt_div hq0.le, Real.sqrt_mul hp0.le]
    have hp_sq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0.le
    have hq_sq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
    field_simp [hp_ne, hq_ne]; nlinarith only [hp_sq, hq_sq]
  have hprod : 0 ≤ (ladderX d p q n k s + Real.sqrt (q / p)) *
      (Real.sqrt (p / q) - ladderX d p q n k s) := by
    have hid : (ladderX d p q n k s + Real.sqrt (q / p)) *
        (Real.sqrt (p / q) - ladderX d p q n k s) =
        1 + statT p q * ladderX d p q n k s - ladderX d p q n k s ^ 2 := by
      calc _ = Real.sqrt (q / p) * Real.sqrt (p / q) +
            (Real.sqrt (p / q) - Real.sqrt (q / p)) * ladderX d p q n k s -
            ladderX d p q n k s ^ 2 := by ring
        _ = _ := by rw [hmul, hsub]
    linarith
  have hsum_pos : 0 < Real.sqrt (p / q) + Real.sqrt (q / p) := by positivity
  constructor
  · by_contra hlt; push Not at hlt
    have h1 : ladderX d p q n k s + Real.sqrt (q / p) < 0 := by linarith
    have h2 : 0 < Real.sqrt (p / q) - ladderX d p q n k s := by linarith
    nlinarith
  · by_contra hlt; push Not at hlt
    have h1 : Real.sqrt (p / q) - ladderX d p q n k s < 0 := by linarith
    have h2 : 0 < ladderX d p q n k s + Real.sqrt (q / p) := by linarith
    nlinarith

/-- Near-tricritical compact box: when `q ≤ p ≤ 4 * q` and `1 - p - q ≤ 3/4`,
`|ladderX| ≤ 2`, `|edgeX| ≤ 2`, `0 ≤ statT ≤ 2`, and `1/4 ≤ 1 + ladderX * edgeX` everywhere! -/
lemma tricritical_box_bounds {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hqp : q ≤ p) (h4q : p ≤ 4 * q) (hθ34 : 1 - p - q ≤ 3 / 4) (n k : ℕ)
    (a : LadderState d n k) (b : DTree d n) :
    |ladderX d p q n k a| ≤ 2 ∧ |edgeX d p q n b| ≤ 2 ∧
    0 ≤ statT p q ∧ statT p q ≤ 2 ∧
    (1 / 4 : ℝ) ≤ 1 + ladderX d p q n k a * edgeX d p q n b := by
  have ⟨hla, hua⟩ := ladderX_interval_general hp0 hq0 hpq n k a
  have ⟨hlb, hub⟩ := edgeX_bounds_general (d := d) hp0 hq0 hpq n b
  have hr_hi : Real.sqrt (p / q) ≤ 2 := by
    rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ hq0]; linarith
  have hr_lo : Real.sqrt (q / p) ≤ 1 := by
    rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ hp0]; linarith
  have hθ_pos : 0 < 1 - p - q := by linarith
  have hxa : |ladderX d p q n k a| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hxb : |edgeX d p q n b| ≤ 2 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have ht0 : 0 ≤ statT p q := statT_nonneg hp0 hq0 hqp
  have ht2 : statT p q ≤ 2 := by
    rw [statT_eq_ratio hp0 hq0, div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hp0 hq0))]
    have hsq : (p - q) ^ 2 ≤ (2 * Real.sqrt (p * q)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_pos hp0 hq0).le]
      nlinarith only [hqp, h4q, hq0]
    nlinarith [Real.sqrt_nonneg (p * q)]
  have hD : (1 / 4 : ℝ) ≤ 1 + ladderX d p q n k a * edgeX d p q n b := by
    have hmul_qp : Real.sqrt (q / p) * Real.sqrt (p / q) = 1 := by
      rw [Real.sqrt_div hq0.le, Real.sqrt_div hp0.le]
      field_simp [(Real.sqrt_pos.mpr hp0).ne', (Real.sqrt_pos.mpr hq0).ne']
    have hprod_ge : -(1 - p - q) ≤ ladderX d p q n k a * edgeX d p q n b := by
      rcases le_or_gt 0 (ladderX d p q n k a) with ha0 | ha0 <;>
        rcases le_or_gt 0 (edgeX d p q n b) with hb0 | hb0
      · nlinarith
      · have h1 := mul_le_mul_of_nonneg_left hlb ha0
        have h2 : ladderX d p q n k a * (-(1 - p - q) * Real.sqrt (q / p)) ≥
            Real.sqrt (p / q) * (-(1 - p - q) * Real.sqrt (q / p)) := by
          have : 0 ≤ (1 - p - q) * Real.sqrt (q / p) := by positivity
          nlinarith only [hua, this]
        have h3 : Real.sqrt (p / q) * (-(1 - p - q) * Real.sqrt (q / p)) = -(1 - p - q) := by
          calc _ = -(1 - p - q) * (Real.sqrt (q / p) * Real.sqrt (p / q)) := by ring
            _ = -(1 - p - q) := by rw [hmul_qp, mul_one]
        linarith
      · have h1 := mul_le_mul_of_nonneg_right hla hb0
        have h2 : (-Real.sqrt (q / p)) * edgeX d p q n b ≥
            (-Real.sqrt (q / p)) * ((1 - p - q) * Real.sqrt (p / q)) := by
          have : 0 ≤ Real.sqrt (q / p) := Real.sqrt_nonneg _
          nlinarith only [hub, this]
        have h3 : (-Real.sqrt (q / p)) * ((1 - p - q) * Real.sqrt (p / q)) = -(1 - p - q) := by
          calc _ = -(1 - p - q) * (Real.sqrt (q / p) * Real.sqrt (p / q)) := by ring
            _ = -(1 - p - q) := by rw [hmul_qp, mul_one]
        linarith
      · nlinarith
    linarith
  exact ⟨hxa, hxb, ht0, ht2, hD⟩

/-- 3-line sum-of-squares monotonicity `ladderMk (k+1) 2 ≥ ladderMk k 2`, yielding
`edgeM2 d p q (n + 1) ≥ (1 - p - q)^2 * edgeM2 d p q n` unconditionally! -/
lemma edgeM2_succ_ge_theta_sq {d : ℕ} (hd : 0 < d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (n : ℕ) :
    (1 - p - q) ^ 2 * edgeM2 d p q n ≤ edgeM2 d p q (n + 1) := by
  have hstep : ∀ k : ℕ, ladderMk d p q n k 2 ≤ ladderMk d p q n (k + 1) 2 := fun k => by
    have ⟨hA1, _⟩ := ladderMu_sum_and_mean (d := d) hp0 hq0 hpq n k
    have hB1 := sum_edgeMu (d := d) hp0 hq0 n
    have hB0 := sum_edgeMu_mul_edgeX (d := d) hp0 hq0 hpq n
    have hD : ∀ a b, 0 < 1 + ladderX d p q n k a * edgeX d p q n b := fun a b => by
      have hpos := ladderMu_pos (d := d) hp0 hq0 hpq n (k + 1) (a, b)
      rw [(ladderMu_X_succ (d := d) hp0 hq0 hpq n k a b).1] at hpos
      have hμa := ladderMu_pos (d := d) hp0 hq0 hpq n k a
      have hμb := edgeMu_pos (d := d) hp0 hq0 hpq n b
      unfold mergeD at hpos
      nlinarith [mul_pos hμa hμb]
    unfold ladderMk
    rw [sum_ladderState_succ]
    have hrew : ∑ a : LadderState d n k, ∑ b : DTree d n,
          ladderMu d p q n (k + 1) (a, b) * ladderX d p q n (k + 1) (a, b) ^ 2 =
        ∑ a : LadderState d n k, ∑ b : DTree d n,
          ladderMu d p q n k a * edgeMu d p q n b *
            mergeD (ladderX d p q n k a) (edgeX d p q n b) *
            mergeX (statT p q) (ladderX d p q n k a) (edgeX d p q n b) ^ 2 :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        have h := ladderMu_X_succ (d := d) hp0 hq0 hpq n k a b; rw [h.1, h.2]
    rw [hrew]
    refine Finset.sum_le_sum fun a _ => ?_
    have hinner : ladderX d p q n k a ^ 2 ≤ ∑ b : DTree d n,
        edgeMu d p q n b * mergeD (ladderX d p q n k a) (edgeX d p q n b) *
          mergeX (statT p q) (ladderX d p q n k a) (edgeX d p q n b) ^ 2 := by
      set x := ladderX d p q n k a
      have hnn : 0 ≤ ∑ b : DTree d n, edgeMu d p q n b * (1 + x * edgeX d p q n b) *
          (mergeX (statT p q) x (edgeX d p q n b) - x) ^ 2 :=
        Finset.sum_nonneg fun b _ =>
          mul_nonneg (mul_nonneg (edgeMu_pos (d := d) hp0 hq0 hpq n b).le (hD a b).le)
            (sq_nonneg _)
      have hexp : ∑ b : DTree d n, edgeMu d p q n b * (1 + x * edgeX d p q n b) *
            (mergeX (statT p q) x (edgeX d p q n b) - x) ^ 2 =
          (∑ b : DTree d n, edgeMu d p q n b * mergeD x (edgeX d p q n b) *
            mergeX (statT p q) x (edgeX d p q n b) ^ 2) - x ^ 2 := by
        have ht : ∀ b : DTree d n,
            edgeMu d p q n b * (1 + x * edgeX d p q n b) *
              (mergeX (statT p q) x (edgeX d p q n b) - x) ^ 2 =
            edgeMu d p q n b * mergeD x (edgeX d p q n b) *
              mergeX (statT p q) x (edgeX d p q n b) ^ 2 -
            2 * x * (edgeMu d p q n b * (x + edgeX d p q n b + statT p q * x * edgeX d p q n b)) +
            x ^ 2 * (edgeMu d p q n b * (1 + x * edgeX d p q n b)) := fun b => by
          have hDx : 1 + x * edgeX d p q n b ≠ 0 := (hD a b).ne'
          unfold mergeD mergeX; field_simp [hDx]; ring
        simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hN : ∑ b : DTree d n,
            edgeMu d p q n b * (x + edgeX d p q n b + statT p q * x * edgeX d p q n b) = x := by
          have : ∑ b : DTree d n,
              edgeMu d p q n b * (x + edgeX d p q n b + statT p q * x * edgeX d p q n b) =
              x * (∑ b, edgeMu d p q n b) +
              (1 + statT p q * x) * (∑ b, edgeMu d p q n b * edgeX d p q n b) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
          rw [this, hB1, hB0]; ring
        have hDs : ∑ b : DTree d n, edgeMu d p q n b * (1 + x * edgeX d p q n b) = 1 := by
          have : ∑ b : DTree d n, edgeMu d p q n b * (1 + x * edgeX d p q n b) =
              (∑ b, edgeMu d p q n b) + x * (∑ b, edgeMu d p q n b * edgeX d p q n b) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
          rw [this, hB1, hB0]; ring
        rw [hN, hDs]; ring
      linarith
    calc ladderMu d p q n k a * ladderX d p q n k a ^ 2
        ≤ ladderMu d p q n k a * ∑ b : DTree d n,
            edgeMu d p q n b * mergeD (ladderX d p q n k a) (edgeX d p q n b) *
              mergeX (statT p q) (ladderX d p q n k a) (edgeX d p q n b) ^ 2 :=
          mul_le_mul_of_nonneg_left hinner (ladderMu_pos (d := d) hp0 hq0 hpq n k a).le
      _ = ∑ b : DTree d n, ladderMu d p q n k a * edgeMu d p q n b *
            mergeD (ladderX d p q n k a) (edgeX d p q n b) *
            mergeX (statT p q) (ladderX d p q n k a) (edgeX d p q n b) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hmon : ∀ k : ℕ, edgeM2 d p q n ≤ ladderMk d p q n k 2 := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (hstep k)
  change (1 - p - q) ^ 2 * edgeM2 d p q n ≤ edgePhiX d p q (fun x => x ^ 2) (n + 1)
  rw [edgePhiX_succ_eq_ladderMk_general hd hp0 hq0 hpq n 2]
  exact mul_le_mul_of_nonneg_left (hmon (d - 1)) (sq_nonneg _)

/-- Exact relation `2 (1 - p - q) tvDistD(n) = √u * E[|X_n|]`, yielding BOTH
`edgeM2 ≤ 2 B (1 - p - q) / √u * tvDistD` (for lower bounds) and
`4 (1 - p - q)^2 tvDistD^2 ≤ u * edgeM2` (for upper bounds)! -/
lemma edgeM2_tvDistD_bridge {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n : ℕ) :
    2 * (1 - p - q) * tvDistD d p q n =
      Real.sqrt (statU p q) * ∑ s : DTree d n, edgeMu d p q n s * |edgeX d p q n s| := by
  have hu_pos := statU_pos hp0 hq0
  have hsu_pos : 0 < Real.sqrt (statU p q) := Real.sqrt_pos.mpr hu_pos
  have hsu_sq : Real.sqrt (statU p q) ^ 2 = statU p q := Real.sq_sqrt hu_pos.le
  have hθ_pos : 0 < 1 - p - q := by linarith
  have hpq_pos : 0 < p + q := add_pos hp0 hq0
  have hterm : ∀ s : DTree d n,
      (1 - p - q) * |probDTree d p q n .zero s - probDTree d p q n .one s| =
        Real.sqrt (statU p q) * (edgeMu d p q n s * |edgeX d p q n s|) := fun s => by
    have hμ_pos := edgeMu_pos (d := d) hp0 hq0 hpq n s
    have hdiff : edgeP d p q n s - edgeQ d p q n s =
        (1 - p - q) * (probDTree d p q n .zero s - probDTree d p q n .one s) := by
      unfold edgeP edgeQ; ring
    have hπu : statU p q * (statPi0 p q * statPi1 p q) = 1 := by
      unfold statU statPi0 statPi1; field_simp [hp0.ne', hq0.ne', hpq_pos.ne']
    have hEq : Real.sqrt (statU p q) * (edgeMu d p q n s * edgeX d p q n s) =
        edgeP d p q n s - edgeQ d p q n s := by
      unfold edgeX edgeZ
      have hμ_ne := hμ_pos.ne'
      calc _ = Real.sqrt (statU p q) ^ 2 * (statPi0 p q * statPi1 p q) *
            (edgeP d p q n s - edgeQ d p q n s) := by field_simp [hμ_ne]
        _ = statU p q * (statPi0 p q * statPi1 p q) * (edgeP d p q n s - edgeQ d p q n s) := by
            rw [hsu_sq]
        _ = _ := by rw [hπu, one_mul]
    have habs := congr_arg abs hEq
    rw [abs_mul, abs_mul, abs_of_pos hsu_pos, abs_of_pos hμ_pos, hdiff, abs_mul,
      abs_of_pos hθ_pos] at habs
    exact habs.symm
  unfold tvDistD
  calc 2 * (1 - p - q) * ((1 / 2 : ℝ) * ∑ s : DTree d n,
          |probDTree d p q n .zero s - probDTree d p q n .one s|)
      = ∑ s : DTree d n, (1 - p - q) * |probDTree d p q n .zero s - probDTree d p q n .one s| := by
        rw [← Finset.mul_sum]; ring
    _ = ∑ s : DTree d n, Real.sqrt (statU p q) * (edgeMu d p q n s * |edgeX d p q n s|) :=
        Finset.sum_congr rfl fun s _ => hterm s
    _ = _ := by rw [← Finset.mul_sum]

lemma estimableD_of_edgeM2_lower {d : ℕ} {p q m : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hqp : q ≤ p) (h4q : p ≤ 4 * q) (hθ34 : 1 - p - q ≤ 3 / 4) (hm : 0 < m)
    (hge : ∀ n : ℕ, m ≤ edgeM2 d p q n) : EstimableD d p q := by
  have hu_pos := statU_pos hp0 hq0
  have hsu_pos : 0 < Real.sqrt (statU p q) := Real.sqrt_pos.mpr hu_pos
  have hθ_pos : 0 < 1 - p - q := by linarith
  refine ⟨m * Real.sqrt (statU p q) / (4 * (1 - p - q)), by positivity, fun n => ?_⟩
  have hbr := edgeM2_tvDistD_bridge (d := d) hp0 hq0 hpq n
  have hle : edgeM2 d p q n ≤ 2 * ∑ s : DTree d n, edgeMu d p q n s * |edgeX d p q n s| := by
    unfold edgeM2 edgePhiX
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have hxb : |edgeX d p q n s| ≤ 2 :=
      (tricritical_box_bounds (d := d) hp0 hq0 hpq hqp h4q hθ34 n 0 s s).2.1
    have hμ := (edgeMu_pos (d := d) hp0 hq0 hpq n s).le
    have hsq : edgeX d p q n s ^ 2 ≤ 2 * |edgeX d p q n s| := by
      rw [← sq_abs]; nlinarith [abs_nonneg (edgeX d p q n s)]
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left (le_trans (hge n) hle) hsu_pos.le
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [h1, hbr]

lemma tvDistD_sq_le_of_edgeM2 {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n : ℕ) :
    4 * (1 - p - q) ^ 2 * tvDistD d p q n ^ 2 ≤ statU p q * edgeM2 d p q n := by
  have hbr := edgeM2_tvDistD_bridge (d := d) hp0 hq0 hpq n
  have hu_pos := statU_pos hp0 hq0
  have hcs : (∑ s : DTree d n, edgeMu d p q n s * |edgeX d p q n s|) ^ 2 ≤ edgeM2 d p q n := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (DTree d n))
      (fun s => Real.sqrt (edgeMu d p q n s))
      (fun s => Real.sqrt (edgeMu d p q n s) * |edgeX d p q n s|)
    have hlhs : ∑ s : DTree d n,
        Real.sqrt (edgeMu d p q n s) * (Real.sqrt (edgeMu d p q n s) * |edgeX d p q n s|) =
        ∑ s : DTree d n, edgeMu d p q n s * |edgeX d p q n s| :=
      Finset.sum_congr rfl fun s _ => by
        rw [← mul_assoc, Real.mul_self_sqrt (edgeMu_pos (d := d) hp0 hq0 hpq n s).le]
    have hr1 : ∑ s : DTree d n, Real.sqrt (edgeMu d p q n s) ^ 2 = 1 := by
      simp_rw [fun s => Real.sq_sqrt (edgeMu_pos (d := d) hp0 hq0 hpq n s).le]
      exact sum_edgeMu (d := d) hp0 hq0 n
    have hr2 : ∑ s : DTree d n,
        (Real.sqrt (edgeMu d p q n s) * |edgeX d p q n s|) ^ 2 = edgeM2 d p q n := by
      unfold edgeM2 edgePhiX
      exact Finset.sum_congr rfl fun s _ => by
        rw [mul_pow, Real.sq_sqrt (edgeMu_pos (d := d) hp0 hq0 hpq n s).le, sq_abs]
    rw [hlhs, hr1, hr2, one_mul] at h1; exact h1
  have hsq : (2 * (1 - p - q) * tvDistD d p q n) ^ 2 =
      statU p q * (∑ s : DTree d n, edgeMu d p q n s * |edgeX d p q n s|) ^ 2 := by
    rw [hbr, mul_pow, Real.sq_sqrt hu_pos.le]
  have hm := mul_le_mul_of_nonneg_left hcs hu_pos.le
  linarith [hsq, hm,
    show (2 * (1 - p - q) * tvDistD d p q n) ^ 2 = 4 * (1 - p - q) ^ 2 * tvDistD d p q n ^ 2 by
      ring]

/-- Universal Cauchy–Schwarz third absolute moment bound `E[|x|^3] ≤ √(E[x^2] * E[x^4])`. -/
lemma sum_abs_cube_le_sqrt {α : Type*} [Fintype α] (μ x : α → ℝ) (hμ : ∀ a, 0 ≤ μ a) :
    ∑ a : α, μ a * |x a| ^ 3 ≤
      Real.sqrt ((∑ a : α, μ a * x a ^ 2) * (∑ a : α, μ a * x a ^ 4)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun a => Real.sqrt (μ a) * |x a|) (fun a => Real.sqrt (μ a) * x a ^ 2)
  have hlhs : ∑ a : α, (Real.sqrt (μ a) * |x a|) * (Real.sqrt (μ a) * x a ^ 2) =
      ∑ a : α, μ a * |x a| ^ 3 :=
    Finset.sum_congr rfl fun a _ => by
      have hsq := Real.mul_self_sqrt (hμ a)
      calc _ = (Real.sqrt (μ a) * Real.sqrt (μ a)) * (|x a| * |x a| ^ 2) := by
            rw [sq_abs]; ring
        _ = μ a * |x a| ^ 3 := by rw [hsq]; ring
  have hr1 : ∑ a : α, (Real.sqrt (μ a) * |x a|) ^ 2 = ∑ a : α, μ a * x a ^ 2 :=
    Finset.sum_congr rfl fun a _ => by rw [mul_pow, Real.sq_sqrt (hμ a), sq_abs]
  have hr2 : ∑ a : α, (Real.sqrt (μ a) * x a ^ 2) ^ 2 = ∑ a : α, μ a * x a ^ 4 :=
    Finset.sum_congr rfl fun a _ => by rw [mul_pow, Real.sq_sqrt (hμ a)]; ring
  rw [hlhs, hr1, hr2] at hcs
  have hnn : 0 ≤ ∑ a : α, μ a * |x a| ^ 3 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hμ a) (by positivity)
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hcs

/-! ### Part III: Compact-Box Binary-Star Taylor Bounds (`kernQ2`, `kernQ3`, `kernQ4`) -/

/-- Compact box `S = {(t, x, y) ∈ [0, 2] × [-2, 2] × [-2, 2] : 1/4 ≤ 1 + x y}`. -/
def triCompactBox : Set (ℝ × ℝ × ℝ) :=
  (Set.Icc (0 : ℝ) 2 ×ˢ (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2)) ∩
    { p | (1 / 4 : ℝ) ≤ 1 + p.2.1 * p.2.2 }

lemma isCompact_triCompactBox : IsCompact triCompactBox := by
  refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right ?_
  exact isClosed_le continuous_const
    (continuous_const.add ((continuous_fst.comp continuous_snd).mul
      (continuous_snd.comp continuous_snd)))

/-- Exact symmetric Taylor quotient for `kernQ3 t x y - 6 * t = (x * A₃ + y * B₃) / (1 + x y)^2`. -/
def polyA3 (t x y : ℝ) : ℝ :=
  -6 - 3 * y ^ 2 + 2 * y ^ 4 - 3 * x * y + 3 * x ^ 2 + 2 * x ^ 3 * y - 12 * t * y -
    3 * t * y ^ 3 - 6 * t * x - 6 * t * x * y ^ 2 - 3 * t * x ^ 2 * y + 3 * t ^ 2 + t ^ 3 * y

def polyB3 (t y : ℝ) : ℝ := -6 + 3 * y ^ 2 - 6 * t * y + 3 * t ^ 2

lemma kernQ3_sub_6t_eq {t x y : ℝ} (hD : 1 + x * y ≠ 0) :
    kernQ3 t x y - 6 * t = (x * polyA3 t x y + y * polyB3 t y) / (1 + x * y) ^ 2 := by
  unfold kernQ3 polyA3 polyB3; field_simp [hD]; ring

/-- Exact Taylor quotient for `kernQ4 t x y - 6 = (x * A₄ + y * B₄) / (1 + x y)^3`. -/
def polyA4 (t x y : ℝ) : ℝ :=
  -18 * y - 12 * y ^ 3 + 8 * y ^ 5 - 12 * x - 18 * x * y ^ 2 - 4 * x * y ^ 4 + 3 * x * y ^ 6 -
    12 * x ^ 2 * y - 6 * x ^ 2 * y ^ 3 + 6 * x ^ 3 - 4 * x ^ 3 * y ^ 2 + 8 * x ^ 4 * y +
    3 * x ^ 5 * y ^ 2 + 12 * t - 12 * t * y ^ 4 - 4 * t * x * y ^ 5 - 12 * t * x ^ 2 -
    12 * t * x ^ 3 * y - 4 * t * x ^ 4 * y ^ 2 + 12 * t ^ 2 * y + 6 * t ^ 2 * x +
    4 * t ^ 3 * y ^ 2 + 4 * t ^ 3 * x * y + t ^ 4 * x * y ^ 2

def polyB4 (t y : ℝ) : ℝ := -12 * y + 6 * y ^ 3 + 12 * t - 12 * t * y ^ 2 + 6 * t ^ 2 * y

lemma kernQ4_sub_6_eq {t x y : ℝ} (hD : 1 + x * y ≠ 0) :
    kernQ4 t x y - 6 = (x * polyA4 t x y + y * polyB4 t y) / (1 + x * y) ^ 3 := by
  unfold kernQ4 polyA4 polyB4; field_simp [hD]; ring

/-- Elementary boundedness on `[0, 2] × [-2, 2] × [-2, 2]` (zero `continuity`/`aesop` overhead). -/
private def BoxB (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ M ≥ (0 : ℝ), ∀ t x y : ℝ, 0 ≤ t → t ≤ 2 → |x| ≤ 2 → |y| ≤ 2 → |f t x y| ≤ M

private lemma bb_c (c : ℝ) : BoxB (fun _ _ _ => c) :=
  ⟨|c|, abs_nonneg c, fun _ _ _ _ _ _ _ => le_rfl⟩

private lemma bb_t : BoxB (fun t _ _ => t) :=
  ⟨2, by norm_num, fun t _ _ ht0 ht2 _ _ => by rw [abs_of_nonneg ht0]; exact ht2⟩

private lemma bb_x : BoxB (fun _ x _ => x) :=
  ⟨2, by norm_num, fun _ _ _ _ _ hx _ => hx⟩

private lemma bb_y : BoxB (fun _ _ y => y) :=
  ⟨2, by norm_num, fun _ _ _ _ _ _ hy => hy⟩

private lemma bb_add {f g : ℝ → ℝ → ℝ → ℝ} (hf : BoxB f) (hg : BoxB g) :
    BoxB (fun t x y => f t x y + g t x y) := by
  rcases hf with ⟨M1, hM1, hf⟩; rcases hg with ⟨M2, hM2, hg⟩
  exact ⟨M1 + M2, add_nonneg hM1 hM2, fun t x y ht0 ht2 hx hy =>
    (abs_add_le _ _).trans (add_le_add (hf t x y ht0 ht2 hx hy) (hg t x y ht0 ht2 hx hy))⟩

private lemma bb_sub {f g : ℝ → ℝ → ℝ → ℝ} (hf : BoxB f) (hg : BoxB g) :
    BoxB (fun t x y => f t x y - g t x y) := by
  rcases hf with ⟨M1, hM1, hf⟩; rcases hg with ⟨M2, hM2, hg⟩
  exact ⟨M1 + M2, add_nonneg hM1 hM2, fun t x y ht0 ht2 hx hy =>
    (abs_sub _ _).trans (add_le_add (hf t x y ht0 ht2 hx hy) (hg t x y ht0 ht2 hx hy))⟩

private lemma bb_mul {f g : ℝ → ℝ → ℝ → ℝ} (hf : BoxB f) (hg : BoxB g) :
    BoxB (fun t x y => f t x y * g t x y) := by
  rcases hf with ⟨M1, hM1, hf⟩; rcases hg with ⟨M2, hM2, hg⟩
  exact ⟨M1 * M2, mul_nonneg hM1 hM2, fun t x y ht0 ht2 hx hy => by
    rw [abs_mul]
    exact mul_le_mul (hf t x y ht0 ht2 hx hy) (hg t x y ht0 ht2 hx hy) (abs_nonneg _) hM1⟩

private lemma bb_pow {f : ℝ → ℝ → ℝ → ℝ} (hf : BoxB f) :
    ∀ k : ℕ, BoxB (fun t x y => f t x y ^ k)
  | 0 => by simpa only [pow_zero] using bb_c 1
  | k + 1 => by simpa only [pow_succ] using bb_mul (bb_pow hf k) hf

/-- Uniform compact-box bounds for `kernQ2`, `kernQ3 - 6t`, and `kernQ4 - 6` (zero casework!). -/
lemma exists_kernQ_box_bounds :
    ∃ C2 ≥ (1 : ℝ), ∃ C3 ≥ (1 : ℝ), ∃ C4 ≥ (1 : ℝ),
      ∀ t x y : ℝ, 0 ≤ t → t ≤ 2 → |x| ≤ 2 → |y| ≤ 2 → (1 / 4 : ℝ) ≤ 1 + x * y →
        |kernQ2 t x y| ≤ C2 ∧
        |kernQ3 t x y - 6 * t| ≤ C3 * (|x| + |y|) ∧
        |kernQ4 t x y - 6| ≤ C4 * (|x| + |y|) := by
  have hb2 : BoxB (fun t x y => t ^ 2 - 2 - 2 * t * (x + y) + x ^ 2 + y ^ 2) :=
    bb_add (bb_add (bb_sub (bb_sub (bb_pow bb_t 2) (bb_c 2))
      (bb_mul (bb_mul (bb_c 2) bb_t) (bb_add bb_x bb_y))) (bb_pow bb_x 2)) (bb_pow bb_y 2)
  have hbA3 : BoxB polyA3 := by
    unfold polyA3
    have h1 := bb_add (bb_add (bb_sub (bb_add (bb_sub (bb_c (-6)) (bb_mul (bb_c 3) (bb_pow bb_y 2)))
      (bb_mul (bb_c 2) (bb_pow bb_y 4))) (bb_mul (bb_mul (bb_c 3) bb_x) bb_y))
      (bb_mul (bb_c 3) (bb_pow bb_x 2))) (bb_mul (bb_mul (bb_c 2) (bb_pow bb_x 3)) bb_y)
    have h2 := bb_sub (bb_sub (bb_sub (bb_sub (bb_sub h1 (bb_mul (bb_mul (bb_c 12) bb_t) bb_y))
      (bb_mul (bb_mul (bb_c 3) bb_t) (bb_pow bb_y 3)))
      (bb_mul (bb_mul (bb_c 6) bb_t) bb_x))
      (bb_mul (bb_mul (bb_mul (bb_c 6) bb_t) bb_x) (bb_pow bb_y 2)))
      (bb_mul (bb_mul (bb_mul (bb_c 3) bb_t) (bb_pow bb_x 2)) bb_y)
    exact bb_add (bb_add h2 (bb_mul (bb_c 3) (bb_pow bb_t 2))) (bb_mul (bb_pow bb_t 3) bb_y)
  have hbB3 : BoxB (fun t _ y => polyB3 t y) := by
    unfold polyB3
    exact bb_add (bb_sub (bb_add (bb_c (-6)) (bb_mul (bb_c 3) (bb_pow bb_y 2)))
      (bb_mul (bb_mul (bb_c 6) bb_t) bb_y)) (bb_mul (bb_c 3) (bb_pow bb_t 2))
  have hbA4 : BoxB polyA4 := by
    unfold polyA4
    have h1 := bb_add (bb_sub (bb_sub (bb_sub (bb_add (bb_sub (bb_mul (bb_c (-18)) bb_y)
      (bb_mul (bb_c 12) (bb_pow bb_y 3))) (bb_mul (bb_c 8) (bb_pow bb_y 5)))
      (bb_mul (bb_c 12) bb_x)) (bb_mul (bb_mul (bb_c 18) bb_x) (bb_pow bb_y 2)))
      (bb_mul (bb_mul (bb_c 4) bb_x) (bb_pow bb_y 4)))
      (bb_mul (bb_mul (bb_c 3) bb_x) (bb_pow bb_y 6))
    have h2 := bb_add (bb_add (bb_sub (bb_add (bb_sub (bb_sub h1
      (bb_mul (bb_mul (bb_c 12) (bb_pow bb_x 2)) bb_y))
      (bb_mul (bb_mul (bb_c 6) (bb_pow bb_x 2)) (bb_pow bb_y 3)))
      (bb_mul (bb_c 6) (bb_pow bb_x 3)))
      (bb_mul (bb_mul (bb_c 4) (bb_pow bb_x 3)) (bb_pow bb_y 2)))
      (bb_mul (bb_mul (bb_c 8) (bb_pow bb_x 4)) bb_y))
      (bb_mul (bb_mul (bb_c 3) (bb_pow bb_x 5)) (bb_pow bb_y 2))
    have h3 := bb_sub (bb_sub (bb_sub (bb_sub (bb_sub (bb_add h2 (bb_mul (bb_c 12) bb_t))
      (bb_mul (bb_mul (bb_c 12) bb_t) (bb_pow bb_y 4)))
      (bb_mul (bb_mul (bb_mul (bb_c 4) bb_t) bb_x) (bb_pow bb_y 5)))
      (bb_mul (bb_mul (bb_c 12) bb_t) (bb_pow bb_x 2)))
      (bb_mul (bb_mul (bb_mul (bb_c 12) bb_t) (bb_pow bb_x 3)) bb_y))
      (bb_mul (bb_mul (bb_mul (bb_c 4) bb_t) (bb_pow bb_x 4)) (bb_pow bb_y 2))
    exact bb_add (bb_add (bb_add (bb_add (bb_add h3
      (bb_mul (bb_mul (bb_c 12) (bb_pow bb_t 2)) bb_y))
      (bb_mul (bb_mul (bb_c 6) (bb_pow bb_t 2)) bb_x))
      (bb_mul (bb_mul (bb_c 4) (bb_pow bb_t 3)) (bb_pow bb_y 2)))
      (bb_mul (bb_mul (bb_mul (bb_c 4) (bb_pow bb_t 3)) bb_x) bb_y))
      (bb_mul (bb_mul (bb_pow bb_t 4) bb_x) (bb_pow bb_y 2))
  have hbB4 : BoxB (fun t _ y => polyB4 t y) := by
    unfold polyB4
    exact bb_add (bb_sub (bb_add (bb_add (bb_mul (bb_c (-12)) bb_y)
      (bb_mul (bb_c 6) (bb_pow bb_y 3))) (bb_mul (bb_c 12) bb_t))
      (bb_mul (bb_mul (bb_c 12) bb_t) (bb_pow bb_y 2)))
      (bb_mul (bb_mul (bb_c 6) (bb_pow bb_t 2)) bb_y)
  rcases hb2 with ⟨M2, hM20, hM2⟩
  rcases hbA3 with ⟨MA3, hMA30, hMA3⟩
  rcases hbB3 with ⟨MB3, hMB30, hMB3⟩
  rcases hbA4 with ⟨MA4, hMA40, hMA4⟩
  rcases hbB4 with ⟨MB4, hMB40, hMB4⟩
  refine ⟨max (4 * M2) 1, le_max_right _ _,
    max (16 * max MA3 MB3) 1, le_max_right _ _,
    max (64 * max MA4 MB4) 1, le_max_right _ _, fun t x y ht0 ht2 hx hy hD => ?_⟩
  have hD_pos : 0 < 1 + x * y := by linarith
  have hD_ne : 1 + x * y ≠ 0 := hD_pos.ne'
  have hD2 : (1 / 16 : ℝ) ≤ (1 + x * y) ^ 2 := by nlinarith
  have hD3 : (1 / 64 : ℝ) ≤ (1 + x * y) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) hD 3; norm_num at this; exact this
  refine ⟨?_, ?_, ?_⟩
  · unfold kernQ2
    rw [abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos]
    rw [show t ^ 2 - 2 * t * x - 2 * t * y + x ^ 2 + y ^ 2 - 2 =
        t ^ 2 - 2 - 2 * t * (x + y) + x ^ 2 + y ^ 2 by ring]
    exact (hM2 t x y ht0 ht2 hx hy).trans
      ((by nlinarith : M2 ≤ 4 * M2 * (1 + x * y)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hD_pos.le))
  · rw [kernQ3_sub_6t_eq hD_ne, add_div, mul_div_assoc, mul_div_assoc]
    have hC3A : |polyA3 t x y / (1 + x * y) ^ 2| ≤ max (16 * max MA3 MB3) 1 := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hD_pos), div_le_iff₀ (sq_pos_of_pos hD_pos)]
      have h1 : |polyA3 t x y| ≤ max MA3 MB3 :=
        (hMA3 t x y ht0 ht2 hx hy).trans (le_max_left _ _)
      have hmax0 : 0 ≤ max MA3 MB3 := le_trans hMA30 (le_max_left _ _)
      exact h1.trans ((by nlinarith : max MA3 MB3 ≤ 16 * max MA3 MB3 * (1 + x * y) ^ 2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
    have hC3B : |polyB3 t y / (1 + x * y) ^ 2| ≤ max (16 * max MA3 MB3) 1 := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hD_pos), div_le_iff₀ (sq_pos_of_pos hD_pos)]
      have h1 : |polyB3 t y| ≤ max MA3 MB3 :=
        (hMB3 t x y ht0 ht2 hx hy).trans (le_max_right _ _)
      have hmax0 : 0 ≤ max MA3 MB3 := le_trans hMA30 (le_max_left _ _)
      exact h1.trans ((by nlinarith : max MA3 MB3 ≤ 16 * max MA3 MB3 * (1 + x * y) ^ 2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
    calc |x * (polyA3 t x y / (1 + x * y) ^ 2) + y * (polyB3 t y / (1 + x * y) ^ 2)|
        ≤ |x| * |polyA3 t x y / (1 + x * y) ^ 2| + |y| * |polyB3 t y / (1 + x * y) ^ 2| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ |x| * max (16 * max MA3 MB3) 1 + |y| * max (16 * max MA3 MB3) 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hC3A (abs_nonneg x))
            (mul_le_mul_of_nonneg_left hC3B (abs_nonneg y))
      _ = max (16 * max MA3 MB3) 1 * (|x| + |y|) := by ring
  · rw [kernQ4_sub_6_eq hD_ne, add_div, mul_div_assoc, mul_div_assoc]
    have hC4A : |polyA4 t x y / (1 + x * y) ^ 3| ≤ max (64 * max MA4 MB4) 1 := by
      rw [abs_div, abs_of_pos (pow_pos hD_pos 3), div_le_iff₀ (pow_pos hD_pos 3)]
      have h1 : |polyA4 t x y| ≤ max MA4 MB4 :=
        (hMA4 t x y ht0 ht2 hx hy).trans (le_max_left _ _)
      have hmax0 : 0 ≤ max MA4 MB4 := le_trans hMA40 (le_max_left _ _)
      exact h1.trans ((by nlinarith : max MA4 MB4 ≤ 64 * max MA4 MB4 * (1 + x * y) ^ 3).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hD_pos.le 3)))
    have hC4B : |polyB4 t y / (1 + x * y) ^ 3| ≤ max (64 * max MA4 MB4) 1 := by
      rw [abs_div, abs_of_pos (pow_pos hD_pos 3), div_le_iff₀ (pow_pos hD_pos 3)]
      have h1 : |polyB4 t y| ≤ max MA4 MB4 :=
        (hMB4 t x y ht0 ht2 hx hy).trans (le_max_right _ _)
      have hmax0 : 0 ≤ max MA4 MB4 := le_trans hMA40 (le_max_left _ _)
      exact h1.trans ((by nlinarith : max MA4 MB4 ≤ 64 * max MA4 MB4 * (1 + x * y) ^ 3).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hD_pos.le 3)))
    calc |x * (polyA4 t x y / (1 + x * y) ^ 3) + y * (polyB4 t y / (1 + x * y) ^ 3)|
        ≤ |x| * |polyA4 t x y / (1 + x * y) ^ 3| + |y| * |polyB4 t y / (1 + x * y) ^ 3| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ |x| * max (64 * max MA4 MB4) 1 + |y| * max (64 * max MA4 MB4) 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hC4A (abs_nonneg x))
            (mul_le_mul_of_nonneg_left hC4B (abs_nonneg y))
      _ = max (64 * max MA4 MB4) 1 * (|x| + |y|) := by ring

/-- **4-Line 8th-Order Pointwise Lower Bound on `x^2 y^2 kernQ2(t, x, y)`:**
For any `η > 0`, `0 ≤ t ≤ 2`, `0 ≤ t^2 - 2`, `|x|, |y| ≤ 2`, `1/4 ≤ 1 + x y`:
`x^2 y^2 kernQ2(t, x, y) ≥ (t^2 - 2) x^2 y^2 - 2 t (x^3 y^2 + x^2 y^3)`
`  + (1 - 2 η - (t^2 - 2)/2) (x^4 y^2 + x^2 y^4) - (100 + 10 / η) x^4 y^4`. -/
lemma kernQ2_eighth_lower {t x y η : ℝ} (hη : 0 < η) (ht0 : 0 ≤ t) (ht2 : t ≤ 2)
    (hε : 0 ≤ t ^ 2 - 2) (hx : |x| ≤ 2) (hy : |y| ≤ 2) (hD : (1 / 4 : ℝ) ≤ 1 + x * y) :
    (t ^ 2 - 2) * (x ^ 2 * y ^ 2) - 2 * t * (x ^ 3 * y ^ 2 + x ^ 2 * y ^ 3) +
      (1 - 2 * η - (t ^ 2 - 2) / 2) * (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4) -
      (100 + 10 / η) * (x ^ 4 * y ^ 4) ≤
    x ^ 2 * y ^ 2 * kernQ2 t x y := by
  have hD_pos : 0 < 1 + x * y := by linarith
  have hexact : x ^ 2 * y ^ 2 * kernQ2 t x y =
      (t ^ 2 - 2) * (x ^ 2 * y ^ 2) - 2 * t * (x ^ 3 * y ^ 2 + x ^ 2 * y ^ 3) +
      (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4) - (t ^ 2 - 2) * (x ^ 3 * y ^ 3) +
      2 * t * (x ^ 4 * y ^ 3 + x ^ 3 * y ^ 4) - (x ^ 5 * y ^ 3 + x ^ 3 * y ^ 5) +
      x ^ 4 * y ^ 4 * (t ^ 2 - 2 - 2 * t * (x + y) + x ^ 2 + y ^ 2) / (1 + x * y) := by
    unfold kernQ2; field_simp [hD_pos.ne']; ring
  rw [hexact]
  -- 1. `|x^3 y^3| ≤ (1/2) (x^4 y^2 + x^2 y^4)`
  have h1 : -((t ^ 2 - 2) * (x ^ 3 * y ^ 3)) ≥
      -((t ^ 2 - 2) / 2) * (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4) := by
    have hxy : x ^ 3 * y ^ 3 ≤ (1 / 2 : ℝ) * (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4) := by
      have : 0 ≤ x ^ 2 * y ^ 2 * (x - y) ^ 2 := by positivity
      linarith [show x ^ 2 * y ^ 2 * (x - y) ^ 2 = x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 2 * x ^ 3 * y ^ 3
        by ring]
    have hm := mul_le_mul_of_nonneg_left hxy hε
    linarith
  -- 2. AM-GM helper: `|c * x^4 * y^3| ≤ η * x^4 * y^2 + (c^2 / (4 η)) * x^4 * y^4`
  have hamgm : ∀ (c u v : ℝ), -(c * u ^ 4 * v ^ 3) ≤ η * (u ^ 4 * v ^ 2) +
      (c ^ 2 / (4 * η)) * (u ^ 4 * v ^ 4) := fun c u v => by
    have hsq : 0 ≤ (2 * η * u ^ 2 * v + c * u ^ 2 * v ^ 2) ^ 2 / (4 * η) := by positivity
    have hid : (2 * η * u ^ 2 * v + c * u ^ 2 * v ^ 2) ^ 2 / (4 * η) =
        η * (u ^ 4 * v ^ 2) + c * u ^ 4 * v ^ 3 + (c ^ 2 / (4 * η)) * (u ^ 4 * v ^ 4) := by
      field_simp [hη.ne']; ring
    linarith
  have h2a : -(2 * t * (x ^ 4 * y ^ 3)) ≤ η * (x ^ 4 * y ^ 2) + (4 / η) * (x ^ 4 * y ^ 4) := by
    have h := hamgm (2 * t) x y
    have hc' : (2 * t) ^ 2 / (4 * η) ≤ 4 / η := by
      have : (2 * t) ^ 2 / (4 * η) = t ^ 2 / η := by field_simp [hη.ne']; ring
      rw [this]; exact div_le_div_of_nonneg_right (by nlinarith) hη.le
    nlinarith [mul_le_mul_of_nonneg_right hc' (show 0 ≤ x ^ 4 * y ^ 4 by positivity)]
  have h2b : -(2 * t * (x ^ 3 * y ^ 4)) ≤ η * (x ^ 2 * y ^ 4) + (4 / η) * (x ^ 4 * y ^ 4) := by
    have h := hamgm (2 * t) y x
    have hc' : (2 * t) ^ 2 / (4 * η) ≤ 4 / η := by
      have : (2 * t) ^ 2 / (4 * η) = t ^ 2 / η := by field_simp [hη.ne']; ring
      rw [this]; exact div_le_div_of_nonneg_right (by nlinarith) hη.le
    nlinarith [mul_le_mul_of_nonneg_right hc' (show 0 ≤ y ^ 4 * x ^ 4 by positivity)]
  have h3a : x ^ 5 * y ^ 3 ≤ η * (x ^ 4 * y ^ 2) + (1 / η) * (x ^ 4 * y ^ 4) := by
    have h := hamgm (-x) x y
    have hsq : (-x) ^ 2 ≤ 4 := by rw [neg_sq, ← sq_abs]; nlinarith [abs_nonneg x]
    have hc' : (-x) ^ 2 / (4 * η) ≤ 1 / η := by
      rw [show (1 : ℝ) / η = 4 / (4 * η) by field_simp [hη.ne']]
      exact div_le_div_of_nonneg_right hsq (by positivity)
    have hrew : -(-x * x ^ 4 * y ^ 3) = x ^ 5 * y ^ 3 := by ring
    rw [hrew] at h
    nlinarith [mul_le_mul_of_nonneg_right hc' (show 0 ≤ x ^ 4 * y ^ 4 by positivity)]
  have h3b : x ^ 3 * y ^ 5 ≤ η * (x ^ 2 * y ^ 4) + (1 / η) * (x ^ 4 * y ^ 4) := by
    have h := hamgm (-y) y x
    have hsq : (-y) ^ 2 ≤ 4 := by rw [neg_sq, ← sq_abs]; nlinarith [abs_nonneg y]
    have hc' : (-y) ^ 2 / (4 * η) ≤ 1 / η := by
      rw [show (1 : ℝ) / η = 4 / (4 * η) by field_simp [hη.ne']]
      exact div_le_div_of_nonneg_right hsq (by positivity)
    have hrew : -(-y * y ^ 4 * x ^ 3) = x ^ 3 * y ^ 5 := by ring
    rw [hrew] at h
    nlinarith [mul_le_mul_of_nonneg_right hc' (show 0 ≤ y ^ 4 * x ^ 4 by positivity)]
  -- 4. Remainder: `t^2 - 2 - 2t(x+y) + x^2 + y^2 ≥ -25`, over `1 + xy ≥ 1/4` gives `≥ -100`.
  have h4 : -100 * (x ^ 4 * y ^ 4) ≤
      x ^ 4 * y ^ 4 * (t ^ 2 - 2 - 2 * t * (x + y) + x ^ 2 + y ^ 2) / (1 + x * y) := by
    have hnum_ge : -25 ≤ t ^ 2 - 2 - 2 * t * (x + y) + x ^ 2 + y ^ 2 := by
      have hxy : x + y ≤ 4 := by linarith [(abs_le.mp hx).2, (abs_le.mp hy).2]
      nlinarith only [hε, ht0, ht2, hxy, sq_nonneg x, sq_nonneg y]
    rw [le_div_iff₀ hD_pos]
    have hfac : -100 * (1 + x * y) ≤ -25 := by linarith
    have hm := mul_le_mul_of_nonneg_left (hfac.trans hnum_ge)
      (show 0 ≤ x ^ 4 * y ^ 4 by positivity)
    linarith [show x ^ 4 * y ^ 4 * (-100 * (1 + x * y)) =
      -100 * (x ^ 4 * y ^ 4) * (1 + x * y) by ring]
  have hd1 : 2 * t * (x ^ 4 * y ^ 3 + x ^ 3 * y ^ 4) =
      2 * t * (x ^ 4 * y ^ 3) + 2 * t * (x ^ 3 * y ^ 4) := by ring
  have hd2 : (1 - 2 * η - (t ^ 2 - 2) / 2) * (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4) =
      (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4) - 2 * η * (x ^ 4 * y ^ 2) - 2 * η * (x ^ 2 * y ^ 4) -
      ((t ^ 2 - 2) / 2) * (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4) := by ring
  have hd3 : (100 + 10 / η) * (x ^ 4 * y ^ 4) =
      100 * (x ^ 4 * y ^ 4) + 2 * ((4 / η) * (x ^ 4 * y ^ 4)) +
      2 * ((1 / η) * (x ^ 4 * y ^ 4)) := by ring
  linarith [h1, h2a, h2b, h3a, h3b, h4, hd1, hd2, hd3]

/-! ### Part IV: Integrated Ladder Moment Bounds (Shared Lower & Upper Machinery) -/

/-- Exact arithmetic sums `∑_{k < m} (k + 1) = m(m + 1)/2` and
`∑_{k < m} k(k + 1) = (m - 1) m (m + 1) / 3`. -/
lemma sum_range_succ_real (m : ℕ) :
    ∑ k ∈ Finset.range m, ((k : ℝ) + 1) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_range_mul_succ_real (m : ℕ) :
    ∑ k ∈ Finset.range m, (k : ℝ) * ((k : ℝ) + 1) =
      ((m : ℝ) - 1) * (m : ℝ) * ((m : ℝ) + 1) / 3 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

set_option maxHeartbeats 400000 in
-- Multi-step integrated ladder bounds for `M₂, M₃, M₄` need extra heartbeats.
/-- Integrated ladder estimates on the compact tricritical box: given box constants `(C₂, C₃, C₄)`
from `exists_kernQ_box_bounds`, if `edgeM2 n ≤ E_b` with `C₂ * d * E_b ≤ 1 / 2` and
`edgeM4 n ≤ R_b * edgeM2 n` (with `0 ≤ R_b`), then for every `k < d`:
1. `|ladderMk k 2 - (k + 1) V| ≤ 2 * d^2 * C₂ * V^2` (and `ladderMk k 2 ≤ 2 * d * V`),
2. `|ladderMk k 4 - (k + 1) F - 3 k (k + 1) V^2| ≤ K4 * (√R_b + √V + V) * V^2`,
3. `|ladderMk k 3 - (k + 1) S - 3 t k (k + 1) V^2| ≤ K3 * (√R_b + √V + V) * V^2`. -/
lemma ladder_moment_estimates_all_d {d : ℕ} (hd : 2 ≤ d) {p q C2 C3 C4 R_b : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hqp : q ≤ p) (h4q : p ≤ 4 * q) (hθ34 : 1 - p - q ≤ 3 / 4)
    (hC2 : 1 ≤ C2) (hC3 : 1 ≤ C3) (hC4 : 1 ≤ C4) (hRb0 : 0 ≤ R_b)
    (hK : ∀ t x y : ℝ, 0 ≤ t → t ≤ 2 → |x| ≤ 2 → |y| ≤ 2 → (1 / 4 : ℝ) ≤ 1 + x * y →
      |kernQ2 t x y| ≤ C2 ∧ |kernQ3 t x y - 6 * t| ≤ C3 * (|x| + |y|) ∧
      |kernQ4 t x y - 6| ≤ C4 * (|x| + |y|))
    (n : ℕ)
    (hV_small : 2 * (d : ℝ) * C2 * edgeM2 d p q n ≤ 1)
    (hR_le : edgeM4 d p q n ≤ R_b * edgeM2 d p q n) :
    let V := edgeM2 d p q n
    let t := statT p q
    let C4_abs := 6 + 4 * C4
    let R_lad := 2 * (d : ℝ) * R_b + 2 * (d : ℝ) ^ 2 * C4_abs * V
    (∀ k < d,
      |ladderMk d p q n k 2 - ((k : ℝ) + 1) * V| ≤ 2 * (d : ℝ) ^ 2 * C2 * V ^ 2 ∧
      ladderMk d p q n k 2 ≤ 2 * (d : ℝ) * V ∧
      ladderMk d p q n k 4 ≤ (2 * (d : ℝ) * R_b + 2 * (d : ℝ) ^ 2 * C4_abs * V) * V) ∧
    (∀ k < d - 1,
      |ladderD d p q n k 3 - 6 * t * ((k : ℝ) + 1) * V ^ 2| ≤
        (24 * (d : ℝ) ^ 2 * C2 * V + 4 * (d : ℝ) * C3 * Real.sqrt R_lad) * V ^ 2 ∧
      |ladderD d p q n k 4 - 6 * ((k : ℝ) + 1) * V ^ 2| ≤
        (12 * (d : ℝ) ^ 2 * C2 * V + 4 * (d : ℝ) * C4 * Real.sqrt R_lad) * V ^ 2) := by
  intro V t C4_abs R_lad
  set F := edgeM4 d p q n
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hV_nn : 0 ≤ V := edgeM2_nonneg (d := d) hp0 hq0 hpq n
  have hF_nn : 0 ≤ F := edgeM4_nonneg (d := d) hp0 hq0 hpq n
  have hM2_nn : ∀ k, 0 ≤ ladderMk d p q n k 2 := fun k =>
    Finset.sum_nonneg fun a _ =>
      mul_nonneg (ladderMu_pos (d := d) hp0 hq0 hpq n k a).le (sq_nonneg _)
  have hM4_nn : ∀ k, 0 ≤ ladderMk d p q n k 4 := fun k =>
    Finset.sum_nonneg fun a _ =>
      mul_nonneg (ladderMu_pos (d := d) hp0 hq0 hpq n k a).le (by positivity)
  have hbox : ∀ (k : ℕ) (a : LadderState d n k) (b : DTree d n),
      |kernQ2 t (ladderX d p q n k a) (edgeX d p q n b)| ≤ C2 ∧
      |kernQ3 t (ladderX d p q n k a) (edgeX d p q n b) - 6 * t| ≤
        C3 * (|ladderX d p q n k a| + |edgeX d p q n b|) ∧
      |kernQ4 t (ladderX d p q n k a) (edgeX d p q n b) - 6| ≤
        C4 * (|ladderX d p q n k a| + |edgeX d p q n b|) := fun k a b => by
    have hb := tricritical_box_bounds (d := d) hp0 hq0 hpq hqp h4q hθ34 n k a b
    exact hK t _ _ hb.2.2.1 hb.2.2.2.1 hb.1 hb.2.1 hb.2.2.2.2
  have ht0 : 0 ≤ t := statT_nonneg hp0 hq0 hqp
  have ht2 : t ≤ 2 := (tricritical_box_bounds (d := d) hp0 hq0 hpq hqp h4q hθ34 n 0
    (dTreeZero d n) (dTreeZero d n)).2.2.2.1
  -- Step 1: Bound `|ladderD k 2| ≤ C2 * ladderMk k 2 * V` and induct `ladderMk k 2 ≤ 2 d V`!
  have hD2_abs : ∀ k, |ladderD d p q n k 2| ≤ C2 * ladderMk d p q n k 2 * V := fun k => by
    rw [ladderD_eq_sum_k2 hp0 hq0 hpq n k]
    calc |∑ a, ∑ b, ladderMu d p q n k a * edgeMu d p q n b *
            (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 *
              kernQ2 t (ladderX d p q n k a) (edgeX d p q n b))|
        ≤ ∑ a, ∑ b, |ladderMu d p q n k a * edgeMu d p q n b *
            (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 *
              kernQ2 t (ladderX d p q n k a) (edgeX d p q n b))| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
            Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ a, ∑ b, C2 * (ladderMu d p q n k a * ladderX d p q n k a ^ 2) *
            (edgeMu d p q n b * edgeX d p q n b ^ 2) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          have hμa := (ladderMu_pos (d := d) hp0 hq0 hpq n k a).le
          have hμb := (edgeMu_pos (d := d) hp0 hq0 hpq n b).le
          have hsq_nn := mul_nonneg (sq_nonneg (ladderX d p q n k a)) (sq_nonneg (edgeX d p q n b))
          rw [abs_mul, abs_of_nonneg (mul_nonneg hμa hμb), abs_mul, abs_of_nonneg hsq_nn]
          have hm := mul_le_mul_of_nonneg_left (hbox k a b).1
            (mul_nonneg (mul_nonneg hμa hμb) hsq_nn)
          linarith [show ladderMu d p q n k a * edgeMu d p q n b *
              (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2) * C2 =
            C2 * (ladderMu d p q n k a * ladderX d p q n k a ^ 2) *
              (edgeMu d p q n b * edgeX d p q n b ^ 2) by ring]
      _ = C2 * ladderMk d p q n k 2 * V := by
          have hrw : ∀ a b, C2 * (ladderMu d p q n k a * ladderX d p q n k a ^ 2) *
              (edgeMu d p q n b * edgeX d p q n b ^ 2) =
              C2 * ((ladderMu d p q n k a * ladderX d p q n k a ^ 2) *
                (edgeMu d p q n b * edgeX d p q n b ^ 2)) := fun _ _ => by ring
          simp_rw [hrw, ← Finset.mul_sum, ← Finset.sum_mul]
          change C2 * (ladderMk d p q n k 2 * V) = C2 * ladderMk d p q n k 2 * V; ring
  have hM2_le : ∀ k, k < d → ladderMk d p q n k 2 ≤ 2 * ((k : ℝ) + 1) * V := fun k => by
    induction k with
    | zero => intro _; simp only [Nat.cast_zero, zero_add, mul_one]
              change V ≤ 2 * V; linarith
    | succ k ih =>
        intro hk
        have ihk := ih (by omega)
        have hdef : ladderMk d p q n (k + 1) 2 =
            ladderMk d p q n k 2 + V + ladderD d p q n k 2 := by
          unfold ladderD; change _ = _ + V + (_ - _ - V); ring
        have hd2k := (abs_le.mp (hD2_abs k)).2
        have hk_le : ((k : ℝ) + 1) ≤ (d : ℝ) := by exact_mod_cast (show k + 1 ≤ d by omega)
        have hsmall : C2 * ladderMk d p q n k 2 * V ≤ V := by
          have h1 : ladderMk d p q n k 2 ≤ 2 * (d : ℝ) * V := by nlinarith
          have h2 : C2 * ladderMk d p q n k 2 ≤ 2 * (d : ℝ) * C2 * V := by nlinarith
          nlinarith
        rw [hdef]; push_cast; linarith
  have hM2_err : ∀ k < d,
      |ladderMk d p q n k 2 - ((k : ℝ) + 1) * V| ≤ 2 * (d : ℝ) ^ 2 * C2 * V ^ 2 := fun k hk => by
    rw [ladderMk_eq_telescope d p q n 2 k]
    have hsub : ((k : ℝ) + 1) * V + (∑ i ∈ Finset.range k, ladderD d p q n i 2) -
        ((k : ℝ) + 1) * V = ∑ i ∈ Finset.range k, ladderD d p q n i 2 := by ring
    change |((k : ℝ) + 1) * V + (∑ i ∈ Finset.range k, ladderD d p q n i 2) -
        ((k : ℝ) + 1) * V| ≤ _
    rw [hsub]
    calc |∑ i ∈ Finset.range k, ladderD d p q n i 2|
        ≤ ∑ i ∈ Finset.range k, |ladderD d p q n i 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range k, 2 * (d : ℝ) * C2 * V ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi_lt : i < d := lt_trans (Finset.mem_range.mp hi) hk
          have hi_le : ((i : ℝ) + 1) ≤ (d : ℝ) := by exact_mod_cast hi_lt
          have hmi : ladderMk d p q n i 2 ≤ 2 * (d : ℝ) * V :=
            (hM2_le i hi_lt).trans (by nlinarith only [hi_le, hV_nn])
          have hm2 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmi (by linarith : (0 : ℝ) ≤ C2)) hV_nn
          exact (hD2_abs i).trans (by linarith [hm2])
      _ = (k : ℝ) * (2 * (d : ℝ) * C2 * V ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ 2 * (d : ℝ) ^ 2 * C2 * V ^ 2 := by
          have hk_le : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hk.le
          have hm := mul_le_mul_of_nonneg_right hk_le
            (show 0 ≤ 2 * (d : ℝ) * C2 * V ^ 2 by positivity)
          linarith [show (d : ℝ) * (2 * (d : ℝ) * C2 * V ^ 2) =
            2 * (d : ℝ) ^ 2 * C2 * V ^ 2 by ring]
  -- Step 2: Bound `|kernQ4| ≤ C4_abs = 6 + 4 C4`, hence `ladderMk k 4 ≤ R_lad * V`!
  have hM4_le : ∀ k < d, ladderMk d p q n k 4 ≤ R_lad * V := fun k hk => by
    rw [ladderMk_eq_telescope d p q n 4 k]
    have hD4_crude : ∀ i < k, ladderD d p q n i 4 ≤ 2 * (d : ℝ) * C4_abs * V ^ 2 := fun i hi => by
      have hi_lt : i < d := lt_trans hi hk
      have hi_le : ((i : ℝ) + 1) ≤ (d : ℝ) := by exact_mod_cast hi_lt
      have hmi : ladderMk d p q n i 2 ≤ 2 * (d : ℝ) * V := (hM2_le i hi_lt).trans (by nlinarith)
      rw [ladderD_eq_sum_k4 hp0 hq0 hpq n i]
      calc ∑ a, ∑ b, ladderMu d p q n i a * edgeMu d p q n b *
              (ladderX d p q n i a ^ 2 * edgeX d p q n b ^ 2 *
                kernQ4 t (ladderX d p q n i a) (edgeX d p q n b))
          ≤ ∑ a, ∑ b, C4_abs * (ladderMu d p q n i a * ladderX d p q n i a ^ 2) *
              (edgeMu d p q n b * edgeX d p q n b ^ 2) := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            have hb := tricritical_box_bounds (d := d) hp0 hq0 hpq hqp h4q hθ34 n i a b
            have hk4 := (hbox i a b).2.2
            have hq4_le : kernQ4 t (ladderX d p q n i a) (edgeX d p q n b) ≤ C4_abs := by
              have h1 := (abs_le.mp hk4).2
              dsimp [C4_abs]; nlinarith [hb.1, hb.2.1]
            have hwt : 0 ≤ ladderMu d p q n i a * edgeMu d p q n b *
                (ladderX d p q n i a ^ 2 * edgeX d p q n b ^ 2) :=
              mul_nonneg (mul_nonneg (ladderMu_pos (d := d) hp0 hq0 hpq n i a).le
                (edgeMu_pos (d := d) hp0 hq0 hpq n b).le) (by positivity)
            have hm := mul_le_mul_of_nonneg_left hq4_le hwt
            linarith [show ladderMu d p q n i a * edgeMu d p q n b *
                (ladderX d p q n i a ^ 2 * edgeX d p q n b ^ 2) * C4_abs =
              C4_abs * (ladderMu d p q n i a * ladderX d p q n i a ^ 2) *
                (edgeMu d p q n b * edgeX d p q n b ^ 2) by ring]
        _ = C4_abs * ladderMk d p q n i 2 * V := by
            have hrw : ∀ a b, C4_abs * (ladderMu d p q n i a * ladderX d p q n i a ^ 2) *
                (edgeMu d p q n b * edgeX d p q n b ^ 2) =
                C4_abs * ((ladderMu d p q n i a * ladderX d p q n i a ^ 2) *
                  (edgeMu d p q n b * edgeX d p q n b ^ 2)) := fun _ _ => by ring
            simp_rw [hrw, ← Finset.mul_sum, ← Finset.sum_mul]
            change C4_abs * (ladderMk d p q n i 2 * V) = C4_abs * ladderMk d p q n i 2 * V; ring
        _ ≤ 2 * (d : ℝ) * C4_abs * V ^ 2 := by
            have hC4a : 0 ≤ C4_abs := by dsimp [C4_abs]; linarith
            have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmi hC4a) hV_nn
            linarith [show C4_abs * (2 * (d : ℝ) * V) * V = 2 * (d : ℝ) * C4_abs * V ^ 2 by ring]
    have hsum_le : ∑ i ∈ Finset.range k, ladderD d p q n i 4 ≤
        2 * (d : ℝ) ^ 2 * C4_abs * V ^ 2 := by
      calc ∑ i ∈ Finset.range k, ladderD d p q n i 4
          ≤ ∑ _i ∈ Finset.range k, 2 * (d : ℝ) * C4_abs * V ^ 2 :=
            Finset.sum_le_sum fun i hi => hD4_crude i (Finset.mem_range.mp hi)
        _ = (k : ℝ) * (2 * (d : ℝ) * C4_abs * V ^ 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ 2 * (d : ℝ) ^ 2 * C4_abs * V ^ 2 := by
            have hk_le : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hk.le
            have hC4a : 0 ≤ C4_abs := by dsimp [C4_abs]; linarith
            have hm := mul_le_mul_of_nonneg_right hk_le
              (show 0 ≤ 2 * (d : ℝ) * C4_abs * V ^ 2 by positivity)
            linarith [show (d : ℝ) * (2 * (d : ℝ) * C4_abs * V ^ 2) =
              2 * (d : ℝ) ^ 2 * C4_abs * V ^ 2 by ring]
    have hk1 : ((k : ℝ) + 1) ≤ (d : ℝ) := by exact_mod_cast hk
    change ((k : ℝ) + 1) * F + ∑ i ∈ Finset.range k, ladderD d p q n i 4 ≤ R_lad * V
    dsimp [R_lad]
    nlinarith [hR_le, hsum_le, hk1, hF_nn, hV_nn, hRb0]
  -- Step 3: Sharp `ladderD k 3` and `ladderD k 4` estimates using Cauchy-Schwarz `E[|X|^3]`!
  have hR_lad_nn : 0 ≤ R_lad := by dsimp [R_lad, C4_abs]; positivity
  have hEY3 : ∑ b : DTree d n, edgeMu d p q n b * |edgeX d p q n b| ^ 3 ≤
      Real.sqrt R_lad * V := by
    have hcs := sum_abs_cube_le_sqrt (edgeMu d p q n) (edgeX d p q n)
      (fun b => (edgeMu_pos (d := d) hp0 hq0 hpq n b).le)
    have hle : V * F ≤ R_lad * V ^ 2 := by
      have hC4a : 0 ≤ C4_abs := by dsimp [C4_abs]; linarith
      have hR1 : R_b ≤ R_lad := by
        dsimp [R_lad]
        have h1 : 0 ≤ 2 * (d : ℝ) ^ 2 * C4_abs * V := by positivity
        nlinarith only [hd2, hRb0, h1]
      have h2 := mul_le_mul_of_nonneg_left hR_le hV_nn
      have h3 := mul_le_mul_of_nonneg_right hR1 (sq_nonneg V)
      linarith [show V * (R_b * V) = R_b * V ^ 2 by ring]
    calc _ ≤ Real.sqrt (V * F) := hcs
      _ ≤ Real.sqrt (R_lad * V ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt R_lad * V := by rw [Real.sqrt_mul hR_lad_nn, Real.sqrt_sq hV_nn]
  have hEX3 : ∀ k < d, ∑ a : LadderState d n k,
      ladderMu d p q n k a * |ladderX d p q n k a| ^ 3 ≤
      2 * (d : ℝ) * Real.sqrt R_lad * V := fun k hk => by
    have hcs := sum_abs_cube_le_sqrt (ladderMu d p q n k) (ladderX d p q n k)
      (fun a => (ladderMu_pos (d := d) hp0 hq0 hpq n k a).le)
    have hk1 : ((k : ℝ) + 1) ≤ (d : ℝ) := by exact_mod_cast hk
    have hm2 : ladderMk d p q n k 2 ≤ 2 * (d : ℝ) * V := (hM2_le k hk).trans (by nlinarith)
    have hm4 : ladderMk d p q n k 4 ≤ R_lad * V := hM4_le k hk
    have hprod : ladderMk d p q n k 2 * ladderMk d p q n k 4 ≤
        (2 * (d : ℝ)) ^ 2 * R_lad * V ^ 2 := by
      have h1 := mul_le_mul hm2 hm4 (hM4_nn k) (by positivity)
      have h2 : 2 * (d : ℝ) * V * (R_lad * V) ≤ (2 * (d : ℝ)) ^ 2 * R_lad * V ^ 2 := by
        have h2d : 2 * (d : ℝ) ≤ (2 * (d : ℝ)) ^ 2 := by nlinarith only [hd2]
        have hm := mul_le_mul_of_nonneg_right h2d (show 0 ≤ R_lad * V ^ 2 by positivity)
        linarith [show 2 * (d : ℝ) * V * (R_lad * V) = 2 * (d : ℝ) * (R_lad * V ^ 2) by ring,
          show (2 * (d : ℝ)) ^ 2 * R_lad * V ^ 2 = (2 * (d : ℝ)) ^ 2 * (R_lad * V ^ 2) by ring]
      exact h1.trans h2
    calc _ ≤ Real.sqrt (ladderMk d p q n k 2 * ladderMk d p q n k 4) := hcs
      _ ≤ Real.sqrt ((2 * (d : ℝ)) ^ 2 * R_lad * V ^ 2) := Real.sqrt_le_sqrt hprod
      _ = 2 * (d : ℝ) * Real.sqrt R_lad * V := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_sq (by positivity), Real.sqrt_sq hV_nn]
  have hrem_int : ∀ (k : ℕ) (hk : k < d) (c0 K0 : ℝ) (hK0_nn : 0 ≤ K0) (Q : ℝ → ℝ → ℝ),
      (∀ a b, |Q (ladderX d p q n k a) (edgeX d p q n b) - c0| ≤
        K0 * (|ladderX d p q n k a| + |edgeX d p q n b|)) →
      |(∑ a, ∑ b, ladderMu d p q n k a * edgeMu d p q n b *
          (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 *
            Q (ladderX d p q n k a) (edgeX d p q n b))) -
        c0 * ((k : ℝ) + 1) * V ^ 2| ≤
      (|c0| * (2 * (d : ℝ) ^ 2 * C2 * V) + 4 * (d : ℝ) * K0 * Real.sqrt R_lad) * V ^ 2 := by
    intro k hk c0 K0 hK0_nn Q hQ
    have hsplit : (∑ a, ∑ b, ladderMu d p q n k a * edgeMu d p q n b *
          (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 *
            Q (ladderX d p q n k a) (edgeX d p q n b))) -
        c0 * ladderMk d p q n k 2 * V =
        ∑ a, ∑ b, ladderMu d p q n k a * edgeMu d p q n b *
          (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 *
            (Q (ladderX d p q n k a) (edgeX d p q n b) - c0)) := by
      have hconst : c0 * ladderMk d p q n k 2 * V =
          ∑ a, ∑ b, ladderMu d p q n k a * edgeMu d p q n b *
            (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 * c0) := by
        have hrew : ∀ a b, ladderMu d p q n k a * edgeMu d p q n b *
            (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 * c0) =
            c0 * ((ladderMu d p q n k a * ladderX d p q n k a ^ 2) *
              (edgeMu d p q n b * edgeX d p q n b ^ 2)) := fun _ _ => by ring
        simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul]
        change c0 * ladderMk d p q n k 2 * V = c0 * (ladderMk d p q n k 2 * V); ring
      rw [hconst, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    have hdiff1 : |(∑ a, ∑ b, ladderMu d p q n k a * edgeMu d p q n b *
          (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 *
            Q (ladderX d p q n k a) (edgeX d p q n b))) -
        c0 * ladderMk d p q n k 2 * V| ≤ 4 * (d : ℝ) * K0 * Real.sqrt R_lad * V ^ 2 := by
      rw [hsplit]
      have hk1 : ((k : ℝ) + 1) ≤ (d : ℝ) := by exact_mod_cast hk
      have hm2 : ladderMk d p q n k 2 ≤ 2 * (d : ℝ) * V := (hM2_le k hk).trans (by nlinarith)
      calc |∑ a, ∑ b, ladderMu d p q n k a * edgeMu d p q n b *
              (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 *
                (Q (ladderX d p q n k a) (edgeX d p q n b) - c0))|
          ≤ ∑ a, ∑ b, ladderMu d p q n k a * edgeMu d p q n b *
              (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 *
                (K0 * (|ladderX d p q n k a| + |edgeX d p q n b|))) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_))
            have hμa := (ladderMu_pos (d := d) hp0 hq0 hpq n k a).le
            have hμb := (edgeMu_pos (d := d) hp0 hq0 hpq n b).le
            have hsq_nn := mul_nonneg (sq_nonneg (ladderX d p q n k a))
              (sq_nonneg (edgeX d p q n b))
            rw [abs_mul, abs_of_nonneg (mul_nonneg hμa hμb), abs_mul, abs_of_nonneg hsq_nn]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hQ a b) hsq_nn)
              (mul_nonneg hμa hμb)
        _ = K0 * ((∑ a, ladderMu d p q n k a * |ladderX d p q n k a| ^ 3) * V +
              ladderMk d p q n k 2 * (∑ b, edgeMu d p q n b * |edgeX d p q n b| ^ 3)) := by
            have hrw : ∀ a b, ladderMu d p q n k a * edgeMu d p q n b *
                (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 *
                  (K0 * (|ladderX d p q n k a| + |edgeX d p q n b|))) =
                K0 * ((ladderMu d p q n k a * |ladderX d p q n k a| ^ 3) *
                    (edgeMu d p q n b * edgeX d p q n b ^ 2) +
                  (ladderMu d p q n k a * ladderX d p q n k a ^ 2) *
                    (edgeMu d p q n b * |edgeX d p q n b| ^ 3)) := fun a b => by
              have ha : ladderX d p q n k a ^ 2 * |ladderX d p q n k a| =
                  |ladderX d p q n k a| ^ 3 := by rw [← sq_abs]; ring
              have hb : edgeX d p q n b ^ 2 * |edgeX d p q n b| =
                  |edgeX d p q n b| ^ 3 := by rw [← sq_abs]; ring
              linear_combination
                K0 * ladderMu d p q n k a * edgeMu d p q n b * edgeX d p q n b ^ 2 * ha +
                K0 * ladderMu d p q n k a * edgeMu d p q n b * ladderX d p q n k a ^ 2 * hb
            simp_rw [hrw, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
              ← Finset.sum_mul]; rfl
        _ ≤ K0 * ((2 * (d : ℝ) * Real.sqrt R_lad * V) * V +
              (2 * (d : ℝ) * V) * (Real.sqrt R_lad * V)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_right (hEX3 k hk) hV_nn)
              (mul_le_mul hm2 hEY3 (Finset.sum_nonneg fun b _ =>
                mul_nonneg (edgeMu_pos (d := d) hp0 hq0 hpq n b).le (by positivity))
                (by positivity))) hK0_nn
        _ = 4 * (d : ℝ) * K0 * Real.sqrt R_lad * V ^ 2 := by ring
    have hdiff2 : |c0 * ladderMk d p q n k 2 * V - c0 * ((k : ℝ) + 1) * V ^ 2| ≤
        |c0| * (2 * (d : ℝ) ^ 2 * C2 * V) * V ^ 2 := by
      have hrw : c0 * ladderMk d p q n k 2 * V - c0 * ((k : ℝ) + 1) * V ^ 2 =
          c0 * (ladderMk d p q n k 2 - ((k : ℝ) + 1) * V) * V := by ring
      rw [hrw, abs_mul, abs_mul, abs_of_nonneg hV_nn]
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hM2_err k hk) (abs_nonneg c0)) hV_nn
      linarith [show |c0| * (2 * (d : ℝ) ^ 2 * C2 * V ^ 2) * V =
        |c0| * (2 * (d : ℝ) ^ 2 * C2 * V) * V ^ 2 by ring]
    have htri := abs_add_le
      ((∑ a, ∑ b, ladderMu d p q n k a * edgeMu d p q n b *
        (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 *
          Q (ladderX d p q n k a) (edgeX d p q n b))) - c0 * ladderMk d p q n k 2 * V)
      (c0 * ladderMk d p q n k 2 * V - c0 * ((k : ℝ) + 1) * V ^ 2)
    have hsum_eq :
        ((∑ a, ∑ b, ladderMu d p q n k a * edgeMu d p q n b *
          (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 *
            Q (ladderX d p q n k a) (edgeX d p q n b))) - c0 * ladderMk d p q n k 2 * V) +
        (c0 * ladderMk d p q n k 2 * V - c0 * ((k : ℝ) + 1) * V ^ 2) =
        (∑ a, ∑ b, ladderMu d p q n k a * edgeMu d p q n b *
          (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 *
            Q (ladderX d p q n k a) (edgeX d p q n b))) - c0 * ((k : ℝ) + 1) * V ^ 2 := by ring
    rw [hsum_eq] at htri; linarith
  refine ⟨fun k hk => ⟨hM2_err k hk, (hM2_le k hk).trans (by
      have : ((k : ℝ) + 1) ≤ (d : ℝ) := by exact_mod_cast hk
      nlinarith), hM4_le k hk⟩, fun k hk => ?_⟩
  have hk_lt : k < d := by omega
  constructor
  · rw [ladderD_eq_sum_k3 hp0 hq0 hpq n k]
    have h1 := hrem_int k hk_lt (6 * t) C3 (by linarith) (kernQ3 t) (fun a b => (hbox k a b).2.1)
    have h6t : |6 * t| ≤ 12 := by rw [abs_of_nonneg (by positivity)]; linarith
    have hm := mul_le_mul_of_nonneg_right h6t (show 0 ≤ 2 * (d : ℝ) ^ 2 * C2 * V by positivity)
    have h2 : (|6 * t| * (2 * (d : ℝ) ^ 2 * C2 * V) + 4 * (d : ℝ) * C3 * Real.sqrt R_lad) * V ^ 2 ≤
        (24 * (d : ℝ) ^ 2 * C2 * V + 4 * (d : ℝ) * C3 * Real.sqrt R_lad) * V ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg V)
    exact h1.trans h2
  · rw [ladderD_eq_sum_k4 hp0 hq0 hpq n k]
    have h1 := hrem_int k hk_lt 6 C4 (by linarith) (kernQ4 t) (fun a b => (hbox k a b).2.2)
    have h6 : |(6 : ℝ)| = 6 := by norm_num
    rw [h6] at h1; linarith

/-! ### Part V: Uniform All-`d` (`d ≥ 2`) Sharp Quadratic Lower Curvature Theorem -/

set_option maxHeartbeats 1000000 in
-- Multi-step 8th-order lower Lyapunov contraction needs extra heartbeats for `ring`/`linarith`.
/-- One-step lower bound on `log(V_{n+1}/V_n) + α₃ (S_{n+1} - S_n) + β₄ (F_{n+1} - F_n)`
inside the small-variance, small-kurtosis box `{0 < V ≤ E_max, F ≤ R_max * V}`! -/
private lemma lower_lyap_step_all_d {d : ℕ} (hd : 2 ≤ d) {p q C2 C3 C4 η R_max E_max : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hqp : q ≤ p) (h4q : p ≤ 4 * q) (hθ34 : 1 - p - q ≤ 3 / 4)
    (hθ_pos : 0 < 1 - p - q) (hks_hi : (d : ℝ) * (1 - p - q) ^ 2 ≤ 1)
    (hε_nn : 0 ≤ statT p q ^ 2 - 2) (hε_le : statT p q ^ 2 - 2 ≤ 1 / 4)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 8) (hR0 : 0 ≤ R_max) (hE0 : 0 < E_max)
    (hC2 : 1 ≤ C2) (hC3 : 1 ≤ C3) (hC4 : 1 ≤ C4)
    (hK : ∀ t x y : ℝ, 0 ≤ t → t ≤ 2 → |x| ≤ 2 → |y| ≤ 2 → (1 / 4 : ℝ) ≤ 1 + x * y →
      |kernQ2 t x y| ≤ C2 ∧ |kernQ3 t x y - 6 * t| ≤ C3 * (|x| + |y|) ∧
      |kernQ4 t x y - 6| ≤ C4 * (|x| + |y|))
    (n : ℕ) (hVn_pos : 0 < edgeM2 d p q n) (hVn_le : edgeM2 d p q n ≤ E_max)
    (hRn_le : edgeM4 d p q n ≤ R_max * edgeM2 d p q n)
    (hV_small : 2 * (d : ℝ) * C2 * E_max ≤ 1)
    (hX_half : -(1 / 2 : ℝ) ≤ (edgeM2 d p q (n + 1) - edgeM2 d p q n) / edgeM2 d p q n) :
    let θ := 1 - p - q
    let t := statT p q
    let ε := t ^ 2 - 2
    let Δ := 1 - (d : ℝ) * θ ^ 2
    let V := edgeM2 d p q n
    let S := edgeM3 d p q n
    let F := edgeM4 d p q n
    let C4_abs := 6 + 4 * C4
    let R_lad := 2 * (d : ℝ) * R_max + 2 * (d : ℝ) ^ 2 * C4_abs * E_max
    let K_2 := 100 + 10 / η
    let α3 := -(2 * t * ((d : ℝ) - 1) * ((d : ℝ) * θ ^ 2)) / (1 - (d : ℝ) * θ ^ 3)
    let cF_lo := (1 - 2 * η - ε / 2) * ((d : ℝ) - 1) * ((d : ℝ) * θ ^ 2) -
        ((d : ℝ) - 1) * θ ^ 2 * K_2 * R_lad
    let β4 := cF_lo / (1 - (d : ℝ) * θ ^ 4)
    let E3_err := 24 * (d : ℝ) ^ 2 * C2 * E_max + 4 * (d : ℝ) * C3 * Real.sqrt R_lad
    let E4_err := 12 * (d : ℝ) ^ 2 * C2 * E_max + 4 * (d : ℝ) * C4 * Real.sqrt R_lad
    0 ≤ cF_lo →
    0 < 1 - (d : ℝ) * θ ^ 3 →
    0 < 1 - (d : ℝ) * θ ^ 4 →
    -Δ + (((d : ℝ) - 1) / 2) * ((d : ℝ) * θ ^ 2) * ε * V -
      ((3 * ((d : ℝ) - 1) * ((d : ℝ) - 2) * ((d : ℝ) * θ ^ 2) *
          ((2 * t ^ 2 - (1 - 2 * η - ε / 2)) / 3) -
        α3 * (3 * t * (d : ℝ) * ((d : ℝ) - 1) * θ ^ 3) -
        β4 * (3 * (d : ℝ) * ((d : ℝ) - 1) * θ ^ 4)) +
       (2 * (d : ℝ) ^ 3 * C2 * ε +
        6 * (d : ℝ) ^ 3 * (E3_err + E4_err + 2 * C2 * Real.sqrt R_lad + 4 * C2 * R_max) +
        (|α3| * E3_err + |β4| * E4_err) * (d : ℝ))) * V ^ 2 -
      ((edgeM2 d p q (n + 1) - V) / V) ^ 2 ≤
    Real.log (edgeM2 d p q (n + 1)) - Real.log V +
      α3 * (edgeM3 d p q (n + 1) - S) + β4 * (edgeM4 d p q (n + 1) - F) := by
  intro θ t ε Δ V S F C4_abs R_lad K_2 α3 cF_lo β4 E3_err E4_err hcF0 h1m3 h1m4
  have hd_pos : 0 < d := by omega
  have hd_r : (0 : ℝ) < d := by exact_mod_cast hd_pos
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hV_nn : 0 ≤ V := hVn_pos.le
  have hF_nn : 0 ≤ F := edgeM4_nonneg (d := d) hp0 hq0 hpq n
  have hθ2_pos : 0 < θ ^ 2 := sq_pos_of_pos hθ_pos
  have hθ2_le : θ ^ 2 ≤ 1 / (d : ℝ) := by
    rw [le_div_iff₀ hd_r]; linarith
  have hVn1_pos : 0 < edgeM2 d p q (n + 1) :=
    lt_of_lt_of_le (mul_pos hθ2_pos hVn_pos) (edgeM2_succ_ge_theta_sq hd_pos hp0 hq0 hpq n)
  have ht0 : 0 ≤ t := statT_nonneg hp0 hq0 hqp
  have ht2 : t ≤ 2 := (tricritical_box_bounds (d := d) hp0 hq0 hpq hqp h4q hθ34 n 0
    (dTreeZero d n) (dTreeZero d n)).2.2.2.1
  -- Elementary `log(1 + x) ≥ x - x^2` for `x ≥ -1/2`!
  have hlog_ge : (edgeM2 d p q (n + 1) - V) / V - ((edgeM2 d p q (n + 1) - V) / V) ^ 2 ≤
      Real.log (edgeM2 d p q (n + 1)) - Real.log V := by
    rw [← Real.log_div hVn1_pos.ne' hVn_pos.ne']
    set X := (edgeM2 d p q (n + 1) - V) / V
    have hV_ne : V ≠ 0 := hVn_pos.ne'
    have h1pX : edgeM2 d p q (n + 1) / V = 1 + X := by dsimp [X]; field_simp [hV_ne]; ring
    rw [h1pX]
    have hf_deriv : ∀ u : ℝ, -1 / 2 ≤ u →
        HasDerivAt (fun z => Real.log (1 + z) - z + z ^ 2) (u * (1 + 2 * u) / (1 + u)) u := by
      intro u hu
      have hu1 : 1 + u ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun z => Real.log (1 + z)) (1 / (1 + u)) u := by
        simpa using ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id' u)).log hu1
      have hd2 := (hd1.sub (hasDerivAt_id' u)).add (hasDerivAt_pow 2 u)
      refine hd2.congr_deriv ?_
      field_simp [hu1]; ring
    rcases le_or_gt 0 X with hX0 | hX0
    · have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) X)
        (fun u hu => (hf_deriv u (by linarith [hu.1])).continuousAt.continuousWithinAt)
        (fun u hu => by
          rw [interior_Icc] at hu
          exact (hf_deriv u (by linarith [hu.1.le])).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [interior_Icc] at hu
          rw [(hf_deriv u (by linarith [hu.1.le])).deriv]
          exact div_nonneg (mul_nonneg hu.1.le (by linarith [hu.1.le])) (by linarith [hu.1.le]))
      have h0 := hmono ⟨le_rfl, hX0⟩ ⟨hX0, le_rfl⟩ hX0
      simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at h0
      linarith
    · have hanti := antitoneOn_of_deriv_nonpos (convex_Icc X (0 : ℝ))
        (fun u hu => (hf_deriv u (by linarith [hu.1])).continuousAt.continuousWithinAt)
        (fun u hu => by
          rw [interior_Icc] at hu
          exact (hf_deriv u (by linarith [hu.1.le])).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [interior_Icc] at hu
          rw [(hf_deriv u (by linarith [hu.1.le])).deriv]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hu.2.le (by linarith [hu.1.le]))
            (by linarith [hu.1.le]))
      have h0 := hanti ⟨le_rfl, hX0.le⟩ ⟨hX0.le, le_rfl⟩ hX0.le
      simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at h0
      linarith
  -- Invoke `ladder_moment_estimates_all_d`!
  have hEst := ladder_moment_estimates_all_d hd hp0 hq0 hpq hqp h4q hθ34 hC2 hC3 hC4 hR0 hK n
    (by nlinarith) hRn_le
  have hM2_est := hEst.1
  have hD34_est := hEst.2
  have hR_lad_mono : 2 * (d : ℝ) * R_max + 2 * (d : ℝ) ^ 2 * C4_abs * V ≤ R_lad := by
    dsimp [R_lad, C4_abs]
    have h1 : 0 ≤ 2 * (d : ℝ) ^ 2 * (6 + 4 * C4) := by positivity
    nlinarith only [hVn_le, h1]
  have hR_lad_nn : 0 ≤ R_lad := by dsimp [R_lad, C4_abs]; positivity
  -- Exact telescope identities for `M₂', M₃', M₄'`!
  have hdm1_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := Nat.cast_sub (by omega)
  have hM2' : edgeM2 d p q (n + 1) - V =
      -Δ * V + θ ^ 2 * ∑ k ∈ Finset.range (d - 1), ladderD d p q n k 2 := by
    change edgePhiX d p q (fun x => x ^ 2) (n + 1) - V = _
    rw [edgePhiX_succ_eq_ladderMk_general hd_pos hp0 hq0 hpq n 2,
      ladderMk_eq_telescope d p q n 2 (d - 1), hdm1_cast]
    change θ ^ 2 * (((d : ℝ) - 1 + 1) * V + _) - V = _; dsimp [Δ]; ring
  have hM3' : edgeM3 d p q (n + 1) - S =
      -(1 - (d : ℝ) * θ ^ 3) * S + θ ^ 3 * ∑ k ∈ Finset.range (d - 1), ladderD d p q n k 3 := by
    change edgePhiX d p q (fun x => x ^ 3) (n + 1) - S = _
    rw [edgePhiX_succ_eq_ladderMk_general hd_pos hp0 hq0 hpq n 3,
      ladderMk_eq_telescope d p q n 3 (d - 1), hdm1_cast]
    change θ ^ 3 * (((d : ℝ) - 1 + 1) * S + _) - S = _; ring
  have hM4' : edgeM4 d p q (n + 1) - F =
      -(1 - (d : ℝ) * θ ^ 4) * F + θ ^ 4 * ∑ k ∈ Finset.range (d - 1), ladderD d p q n k 4 := by
    change edgePhiX d p q (fun x => x ^ 4) (n + 1) - F = _
    rw [edgePhiX_succ_eq_ladderMk_general hd_pos hp0 hq0 hpq n 4,
      ladderMk_eq_telescope d p q n 4 (d - 1), hdm1_cast]
    change θ ^ 4 * (((d : ℝ) - 1 + 1) * F + _) - F = _; ring
  -- Now lower-bound each `ladderD k 2` via `kernQ2_eighth_lower`!
  have hD2_lb : ∀ k < d - 1,
      ε * ladderMk d p q n k 2 * V -
      2 * t * (ladderMk d p q n k 3 * V + ladderMk d p q n k 2 * S) +
      (1 - 2 * η - ε / 2) * (ladderMk d p q n k 4 * V + ladderMk d p q n k 2 * F) -
      K_2 * ladderMk d p q n k 4 * F ≤ ladderD d p q n k 2 := fun k hk => by
    rw [ladderD_eq_sum_k2 hp0 hq0 hpq n k]
    calc _ = ∑ a : LadderState d n k, ∑ b : DTree d n,
            ladderMu d p q n k a * edgeMu d p q n b *
              (ε * (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2) -
               2 * t * (ladderX d p q n k a ^ 3 * edgeX d p q n b ^ 2 +
                        ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 3) +
               (1 - 2 * η - ε / 2) *
                 (ladderX d p q n k a ^ 4 * edgeX d p q n b ^ 2 +
                  ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 4) -
               K_2 * (ladderX d p q n k a ^ 4 * edgeX d p q n b ^ 4)) := by
          have hs : ∀ a b,
              ladderMu d p q n k a * edgeMu d p q n b *
                (ε * (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2) -
                 2 * t * (ladderX d p q n k a ^ 3 * edgeX d p q n b ^ 2 +
                          ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 3) +
                 (1 - 2 * η - ε / 2) *
                   (ladderX d p q n k a ^ 4 * edgeX d p q n b ^ 2 +
                    ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 4) -
                 K_2 * (ladderX d p q n k a ^ 4 * edgeX d p q n b ^ 4)) =
              ε * ((ladderMu d p q n k a * ladderX d p q n k a ^ 2) *
                (edgeMu d p q n b * edgeX d p q n b ^ 2)) -
              (2 * t) * ((ladderMu d p q n k a * ladderX d p q n k a ^ 3) *
                (edgeMu d p q n b * edgeX d p q n b ^ 2)) -
              (2 * t) * ((ladderMu d p q n k a * ladderX d p q n k a ^ 2) *
                (edgeMu d p q n b * edgeX d p q n b ^ 3)) +
              (1 - 2 * η - ε / 2) * ((ladderMu d p q n k a * ladderX d p q n k a ^ 4) *
                (edgeMu d p q n b * edgeX d p q n b ^ 2)) +
              (1 - 2 * η - ε / 2) * ((ladderMu d p q n k a * ladderX d p q n k a ^ 2) *
                (edgeMu d p q n b * edgeX d p q n b ^ 4)) -
              K_2 * ((ladderMu d p q n k a * ladderX d p q n k a ^ 4) *
                (edgeMu d p q n b * edgeX d p q n b ^ 4)) := fun _ _ => by ring
          simp only [hs, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul]
          change _ = ε * (ladderMk d p q n k 2 * V) - 2 * t * (ladderMk d p q n k 3 * V) -
            2 * t * (ladderMk d p q n k 2 * S) + (1 - 2 * η - ε / 2) * (ladderMk d p q n k 4 * V) +
            (1 - 2 * η - ε / 2) * (ladderMk d p q n k 2 * F) - K_2 * (ladderMk d p q n k 4 * F)
          ring
      _ ≤ _ := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          have hb := tricritical_box_bounds (d := d) hp0 hq0 hpq hqp h4q hθ34 n k a b
          have hpt := kernQ2_eighth_lower hη_pos hb.2.2.1 hb.2.2.2.1 hε_nn hb.1 hb.2.1 hb.2.2.2.2
          exact mul_le_mul_of_nonneg_left hpt
            (mul_nonneg (ladderMu_pos (d := d) hp0 hq0 hpq n k a).le
              (edgeMu_pos (d := d) hp0 hq0 hpq n b).le)
  -- Substitute explicit `ladderMk k 2`, `ladderMk k 3`, `ladderMk k 4` estimates into `hD2_lb`!
  have hS_abs : |S| ≤ Real.sqrt R_lad * V := by
    have h1 := edgeM3_sq_le_M2_mul_M4 (d := d) hp0 hq0 hpq n
    have hRle : R_max ≤ R_lad := by
      dsimp [R_lad, C4_abs]
      have hpos_t : 0 ≤ 2 * (d : ℝ) ^ 2 * (6 + 4 * C4) * E_max := by positivity
      nlinarith only [hd2, hR0, hpos_t]
    have hsq : S ^ 2 ≤ R_lad * V ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left hRn_le hV_nn
      have h3 := mul_le_mul_of_nonneg_right hRle (sq_nonneg V)
      linarith [h1, h2, h3, show V * (R_max * V) = R_max * V ^ 2 by ring]
    rw [← Real.sqrt_sq_eq_abs]
    calc Real.sqrt (S ^ 2) ≤ Real.sqrt (R_lad * V ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt R_lad * V := by rw [Real.sqrt_mul hR_lad_nn, Real.sqrt_sq hV_nn]
  have hE3_nn : 0 ≤ E3_err := by dsimp [E3_err]; positivity
  have hE4_nn : 0 ≤ E4_err := by dsimp [E4_err]; positivity
  have hD3_bd : ∀ j < d - 1,
      |ladderD d p q n j 3 - 6 * t * ((j : ℝ) + 1) * V ^ 2| ≤ E3_err * V ^ 2 := fun j hj => by
    have h1 := (hD34_est j hj).1
    have hsq := Real.sqrt_le_sqrt hR_lad_mono
    have h2 : 24 * (d : ℝ) ^ 2 * C2 * V + 4 * (d : ℝ) * C3 *
        Real.sqrt (2 * (d : ℝ) * R_max + 2 * (d : ℝ) ^ 2 * C4_abs * V) ≤ E3_err := by
      dsimp [E3_err]
      have ha := mul_le_mul_of_nonneg_left hVn_le (show 0 ≤ 24 * (d : ℝ) ^ 2 * C2 by positivity)
      have hb := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 4 * (d : ℝ) * C3 by positivity)
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg V))
  have hD4_bd : ∀ j < d - 1,
      |ladderD d p q n j 4 - 6 * ((j : ℝ) + 1) * V ^ 2| ≤ E4_err * V ^ 2 := fun j hj => by
    have h1 := (hD34_est j hj).2
    have hsq := Real.sqrt_le_sqrt hR_lad_mono
    have h2 : 12 * (d : ℝ) ^ 2 * C2 * V + 4 * (d : ℝ) * C4 *
        Real.sqrt (2 * (d : ℝ) * R_max + 2 * (d : ℝ) ^ 2 * C4_abs * V) ≤ E4_err := by
      dsimp [E4_err]
      have ha := mul_le_mul_of_nonneg_left hVn_le (show 0 ≤ 12 * (d : ℝ) ^ 2 * C2 by positivity)
      have hb := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 4 * (d : ℝ) * C4 by positivity)
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg V))
  have hM3_err : ∀ k < d,
      |ladderMk d p q n k 3 - ((k : ℝ) + 1) * S - 3 * t * (k : ℝ) * ((k : ℝ) + 1) * V ^ 2| ≤
        (d : ℝ) * E3_err * V ^ 2 := fun k hk => by
    rw [ladderMk_eq_telescope d p q n 3 k]
    have hsum_id : 3 * t * (k : ℝ) * ((k : ℝ) + 1) * V ^ 2 =
        ∑ j ∈ Finset.range k, 6 * t * ((j : ℝ) + 1) * V ^ 2 := by
      rw [← Finset.sum_mul]; simp_rw [mul_assoc]
      rw [← Finset.mul_sum, ← Finset.mul_sum, sum_range_succ_real]; ring
    have hdiff : ((k : ℝ) + 1) * S + (∑ j ∈ Finset.range k, ladderD d p q n j 3) -
        ((k : ℝ) + 1) * S - 3 * t * (k : ℝ) * ((k : ℝ) + 1) * V ^ 2 =
        ∑ j ∈ Finset.range k, (ladderD d p q n j 3 - 6 * t * ((j : ℝ) + 1) * V ^ 2) := by
      rw [hsum_id, Finset.sum_sub_distrib]; ring
    change |((k : ℝ) + 1) * S + (∑ j ∈ Finset.range k, ladderD d p q n j 3) -
        ((k : ℝ) + 1) * S - 3 * t * (k : ℝ) * ((k : ℝ) + 1) * V ^ 2| ≤ _
    rw [hdiff]
    calc |∑ j ∈ Finset.range k, (ladderD d p q n j 3 - 6 * t * ((j : ℝ) + 1) * V ^ 2)|
        ≤ ∑ j ∈ Finset.range k, |ladderD d p q n j 3 - 6 * t * ((j : ℝ) + 1) * V ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range k, E3_err * V ^ 2 :=
          Finset.sum_le_sum fun j hj => hD3_bd j (by have := Finset.mem_range.mp hj; omega)
      _ = (k : ℝ) * (E3_err * V ^ 2) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (d : ℝ) * E3_err * V ^ 2 := by
          have hk_le : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hk.le
          have hm := mul_le_mul_of_nonneg_right hk_le (mul_nonneg hE3_nn (sq_nonneg V))
          linarith [show (d : ℝ) * (E3_err * V ^ 2) = (d : ℝ) * E3_err * V ^ 2 by ring]
  have hM4_err : ∀ k < d,
      |ladderMk d p q n k 4 - ((k : ℝ) + 1) * F - 3 * (k : ℝ) * ((k : ℝ) + 1) * V ^ 2| ≤
        (d : ℝ) * E4_err * V ^ 2 := fun k hk => by
    rw [ladderMk_eq_telescope d p q n 4 k]
    have hsum_id : 3 * (k : ℝ) * ((k : ℝ) + 1) * V ^ 2 =
        ∑ j ∈ Finset.range k, 6 * ((j : ℝ) + 1) * V ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, sum_range_succ_real]; ring
    have hdiff : ((k : ℝ) + 1) * F + (∑ j ∈ Finset.range k, ladderD d p q n j 4) -
        ((k : ℝ) + 1) * F - 3 * (k : ℝ) * ((k : ℝ) + 1) * V ^ 2 =
        ∑ j ∈ Finset.range k, (ladderD d p q n j 4 - 6 * ((j : ℝ) + 1) * V ^ 2) := by
      rw [hsum_id, Finset.sum_sub_distrib]; ring
    change |((k : ℝ) + 1) * F + (∑ j ∈ Finset.range k, ladderD d p q n j 4) -
        ((k : ℝ) + 1) * F - 3 * (k : ℝ) * ((k : ℝ) + 1) * V ^ 2| ≤ _
    rw [hdiff]
    calc |∑ j ∈ Finset.range k, (ladderD d p q n j 4 - 6 * ((j : ℝ) + 1) * V ^ 2)|
        ≤ ∑ j ∈ Finset.range k, |ladderD d p q n j 4 - 6 * ((j : ℝ) + 1) * V ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range k, E4_err * V ^ 2 :=
          Finset.sum_le_sum fun j hj => hD4_bd j (by have := Finset.mem_range.mp hj; omega)
      _ = (k : ℝ) * (E4_err * V ^ 2) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (d : ℝ) * E4_err * V ^ 2 := by
          have hk_le : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hk.le
          have hm := mul_le_mul_of_nonneg_right hk_le (mul_nonneg hE4_nn (sq_nonneg V))
          linarith [show (d : ℝ) * (E4_err * V ^ 2) = (d : ℝ) * E4_err * V ^ 2 by ring]
  -- Pointwise lower bound on `ladderD k 2 / V` for each `k < d - 1`!
  have h1m2η_pos : 0 < 1 - 2 * η - ε / 2 := by linarith
  have h1m2η_le1 : 1 - 2 * η - ε / 2 ≤ 1 := by linarith
  have hK2_nn : 0 ≤ K_2 := by dsimp [K_2]; positivity
  have hD2_clean : ∀ k < d - 1,
      ε * ((k : ℝ) + 1) * V - 2 * t * (2 * ((k : ℝ) + 1)) * S +
      (1 - 2 * η - ε / 2) * (2 * ((k : ℝ) + 1)) * F -
      (6 * t ^ 2 - 3 * (1 - 2 * η - ε / 2)) * (k : ℝ) * ((k : ℝ) + 1) * V ^ 2 -
      K_2 * R_lad * F -
      (2 * (d : ℝ) ^ 2 * C2 * ε +
        6 * (d : ℝ) ^ 2 * (E3_err + E4_err + 2 * C2 * Real.sqrt R_lad + 4 * C2 * R_max)) * V ^ 2 ≤
      ladderD d p q n k 2 / V := fun k hk => by
    rw [le_div_iff₀ hVn_pos]
    have hk_lt : k < d := by omega
    have hm2_e := (hM2_est k hk_lt).1
    have hm4_le := (hM2_est k hk_lt).2.2
    have hm3_e := hM3_err k hk_lt
    have hm4_e := hM4_err k hk_lt
    have h1 : ε * ((k : ℝ) + 1) * V ^ 2 - 2 * (d : ℝ) ^ 2 * C2 * ε * V ^ 3 ≤
        ε * ladderMk d p q n k 2 * V := by
      have hlo := (abs_le.mp hm2_e).1
      have hm := mul_le_mul_of_nonneg_left hlo (mul_nonneg hε_nn hV_nn)
      linarith [hm, show ε * V * (-(2 * (d : ℝ) ^ 2 * C2 * V ^ 2)) =
        -(2 * (d : ℝ) ^ 2 * C2 * ε * V ^ 3) by ring,
        show ε * V * (ladderMk d p q n k 2 - ((k : ℝ) + 1) * V) =
          ε * ladderMk d p q n k 2 * V - ε * ((k : ℝ) + 1) * V ^ 2 by ring]
    have h2 : -2 * t * ((k : ℝ) + 1) * S * V - 6 * t ^ 2 * (k : ℝ) * ((k : ℝ) + 1) * V ^ 3 -
        4 * (d : ℝ) * E3_err * V ^ 3 ≤ -2 * t * ladderMk d p q n k 3 * V := by
      have hhi := (abs_le.mp hm3_e).2
      have h2t : 0 ≤ 2 * t ∧ 2 * t ≤ 4 := ⟨by linarith, by linarith⟩
      have hm1 := mul_le_mul_of_nonneg_left hhi (mul_nonneg h2t.1 hV_nn)
      have hm2 := mul_le_mul_of_nonneg_right h2t.2 (mul_nonneg (mul_nonneg hd_r.le hE3_nn)
        (pow_nonneg hV_nn 3))
      linarith [hm1, hm2,
        show 2 * t * V * (ladderMk d p q n k 3 - ((k : ℝ) + 1) * S -
            3 * t * (k : ℝ) * ((k : ℝ) + 1) * V ^ 2) =
          2 * t * ladderMk d p q n k 3 * V - 2 * t * ((k : ℝ) + 1) * S * V -
            6 * t ^ 2 * (k : ℝ) * ((k : ℝ) + 1) * V ^ 3 by ring,
        show 2 * t * V * ((d : ℝ) * E3_err * V ^ 2) = 2 * t * ((d : ℝ) * E3_err * V ^ 3) by ring,
        show 4 * ((d : ℝ) * E3_err * V ^ 3) = 4 * (d : ℝ) * E3_err * V ^ 3 by ring]
    have h3 : -2 * t * ((k : ℝ) + 1) * S * V - 8 * (d : ℝ) ^ 2 * C2 * Real.sqrt R_lad * V ^ 3 ≤
        -2 * t * ladderMk d p q n k 2 * S := by
      have hdiff : |(ladderMk d p q n k 2 - ((k : ℝ) + 1) * V) * S| ≤
          2 * (d : ℝ) ^ 2 * C2 * Real.sqrt R_lad * V ^ 3 := by
        rw [abs_mul]
        have hm := mul_le_mul hm2_e hS_abs (abs_nonneg S) (by positivity)
        linarith [show 2 * (d : ℝ) ^ 2 * C2 * V ^ 2 * (Real.sqrt R_lad * V) =
          2 * (d : ℝ) ^ 2 * C2 * Real.sqrt R_lad * V ^ 3 by ring]
      have hhi := (abs_le.mp hdiff).2
      have h2t : 0 ≤ 2 * t ∧ 2 * t ≤ 4 := ⟨by linarith, by linarith⟩
      have hm1 := mul_le_mul_of_nonneg_left hhi h2t.1
      have hm2 := mul_le_mul_of_nonneg_right h2t.2
        (show 0 ≤ 2 * (d : ℝ) ^ 2 * C2 * Real.sqrt R_lad * V ^ 3 by positivity)
      linarith [hm1, hm2,
        show 2 * t * ((ladderMk d p q n k 2 - ((k : ℝ) + 1) * V) * S) =
          2 * t * ladderMk d p q n k 2 * S - 2 * t * ((k : ℝ) + 1) * S * V by ring,
        show 4 * (2 * (d : ℝ) ^ 2 * C2 * Real.sqrt R_lad * V ^ 3) =
          8 * (d : ℝ) ^ 2 * C2 * Real.sqrt R_lad * V ^ 3 by ring]
    have h4 : (1 - 2 * η - ε / 2) * (((k : ℝ) + 1) * F * V +
        3 * (k : ℝ) * ((k : ℝ) + 1) * V ^ 3) - (d : ℝ) * E4_err * V ^ 3 ≤
        (1 - 2 * η - ε / 2) * ladderMk d p q n k 4 * V := by
      have hlo := (abs_le.mp hm4_e).1
      have hm1 := mul_le_mul_of_nonneg_left hlo (mul_nonneg h1m2η_pos.le hV_nn)
      have hm2 := mul_le_mul_of_nonneg_right h1m2η_le1
        (mul_nonneg (mul_nonneg hd_r.le hE4_nn) (pow_nonneg hV_nn 3))
      linarith [hm1, hm2,
        show (1 - 2 * η - ε / 2) * V * (ladderMk d p q n k 4 - ((k : ℝ) + 1) * F -
            3 * (k : ℝ) * ((k : ℝ) + 1) * V ^ 2) =
          (1 - 2 * η - ε / 2) * ladderMk d p q n k 4 * V -
            (1 - 2 * η - ε / 2) * (((k : ℝ) + 1) * F * V +
              3 * (k : ℝ) * ((k : ℝ) + 1) * V ^ 3) by ring,
        show (1 - 2 * η - ε / 2) * V * (-((d : ℝ) * E4_err * V ^ 2)) =
          -((1 - 2 * η - ε / 2) * ((d : ℝ) * E4_err * V ^ 3)) by ring,
        show 1 * ((d : ℝ) * E4_err * V ^ 3) = (d : ℝ) * E4_err * V ^ 3 by ring]
    have h5 : (1 - 2 * η - ε / 2) * (((k : ℝ) + 1) * F * V) -
        2 * (d : ℝ) ^ 2 * C2 * R_max * V ^ 3 ≤
        (1 - 2 * η - ε / 2) * ladderMk d p q n k 2 * F := by
      have hlo := (abs_le.mp hm2_e).1
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlo hF_nn) h1m2η_pos.le
      have hF2a := mul_le_mul_of_nonneg_left hRn_le
        (show 0 ≤ 2 * (d : ℝ) ^ 2 * C2 * V ^ 2 by positivity)
      have hF2 : 2 * (d : ℝ) ^ 2 * C2 * V ^ 2 * F ≤ 2 * (d : ℝ) ^ 2 * C2 * R_max * V ^ 3 := by
        linarith [hF2a, show 2 * (d : ℝ) ^ 2 * C2 * V ^ 2 * (R_max * V) =
          2 * (d : ℝ) ^ 2 * C2 * R_max * V ^ 3 by ring]
      have hF3 : (1 - 2 * η - ε / 2) * (2 * (d : ℝ) ^ 2 * C2 * V ^ 2 * F) ≤
          2 * (d : ℝ) ^ 2 * C2 * R_max * V ^ 3 :=
        (mul_le_of_le_one_left (by positivity) h1m2η_le1).trans hF2
      linarith [hmul, hF3,
        show (1 - 2 * η - ε / 2) * ((-(2 * (d : ℝ) ^ 2 * C2 * V ^ 2)) * F) =
          -((1 - 2 * η - ε / 2) * (2 * (d : ℝ) ^ 2 * C2 * V ^ 2 * F)) by ring,
        show (1 - 2 * η - ε / 2) * ((ladderMk d p q n k 2 - ((k : ℝ) + 1) * V) * F) =
          (1 - 2 * η - ε / 2) * ladderMk d p q n k 2 * F -
            (1 - 2 * η - ε / 2) * (((k : ℝ) + 1) * F * V) by ring]
    have h6 : -(K_2 * R_lad * F * V) ≤ -(K_2 * ladderMk d p q n k 4 * F) := by
      have hV_le_m := mul_le_mul_of_nonneg_left hVn_le
        (show 0 ≤ 2 * (d : ℝ) ^ 2 * C4_abs by positivity)
      have hRl_le : (2 * (d : ℝ) * R_max + 2 * (d : ℝ) ^ 2 * (6 + 4 * C4) * edgeM2 d p q n) *
          edgeM2 d p q n ≤ R_lad * V :=
        mul_le_mul_of_nonneg_right (add_le_add (le_refl (2 * (d : ℝ) * R_max)) hV_le_m) hV_nn
      have hm : ladderMk d p q n k 4 ≤ R_lad * V := hm4_le.trans hRl_le
      have hmKF := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hK2_nn) hF_nn
      linarith [hmKF, show K_2 * (R_lad * V) * F = K_2 * R_lad * F * V by ring]
    have hsum := hD2_lb k hk
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by linarith
    have hd2_ge : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hd2]
    have herr_cmp :
        4 * (d : ℝ) * E3_err * V ^ 3 + (d : ℝ) * E4_err * V ^ 3 +
        8 * (d : ℝ) ^ 2 * C2 * Real.sqrt R_lad * V ^ 3 +
        2 * (d : ℝ) ^ 2 * C2 * R_max * V ^ 3 ≤
        6 * (d : ℝ) ^ 2 *
          (E3_err + E4_err + 2 * C2 * Real.sqrt R_lad + 4 * C2 * R_max) * V ^ 3 := by
      have hv3 : 0 ≤ V ^ 3 := by positivity
      have hcoef : 4 * (d : ℝ) * E3_err + (d : ℝ) * E4_err +
          8 * (d : ℝ) ^ 2 * C2 * Real.sqrt R_lad + 2 * (d : ℝ) ^ 2 * C2 * R_max ≤
          6 * (d : ℝ) ^ 2 * (E3_err + E4_err + 2 * C2 * Real.sqrt R_lad + 4 * C2 * R_max) := by
        have h1 := mul_le_mul_of_nonneg_right hd2_ge hE3_nn
        have h2 := mul_le_mul_of_nonneg_right hd2_ge hE4_nn
        have hd2_nn : 0 ≤ (d : ℝ) ^ 2 := sq_nonneg _
        have h1nn : 0 ≤ (d : ℝ) ^ 2 * E3_err := mul_nonneg hd2_nn hE3_nn
        have h2nn : 0 ≤ (d : ℝ) ^ 2 * E4_err := mul_nonneg hd2_nn hE4_nn
        have hC2_nn : 0 ≤ C2 := by linarith
        have h3 : 0 ≤ (d : ℝ) ^ 2 * (C2 * Real.sqrt R_lad) :=
          mul_nonneg hd2_nn (mul_nonneg hC2_nn (Real.sqrt_nonneg R_lad))
        have h4 : 0 ≤ (d : ℝ) ^ 2 * (C2 * R_max) :=
          mul_nonneg hd2_nn (mul_nonneg hC2_nn hR0)
        linarith [h1, h2, h1nn, h2nn, h3, h4,
          show 6 * (d : ℝ) ^ 2 * (E3_err + E4_err + 2 * C2 * Real.sqrt R_lad + 4 * C2 * R_max) =
            6 * ((d : ℝ) ^ 2 * E3_err) + 6 * ((d : ℝ) ^ 2 * E4_err) +
              12 * ((d : ℝ) ^ 2 * (C2 * Real.sqrt R_lad)) +
              24 * ((d : ℝ) ^ 2 * (C2 * R_max)) by ring,
          show 8 * (d : ℝ) ^ 2 * C2 * Real.sqrt R_lad =
            8 * ((d : ℝ) ^ 2 * (C2 * Real.sqrt R_lad)) by ring,
          show 2 * (d : ℝ) ^ 2 * C2 * R_max = 2 * ((d : ℝ) ^ 2 * (C2 * R_max)) by ring]
      linarith [mul_le_mul_of_nonneg_right hcoef hv3,
        show (4 * (d : ℝ) * E3_err + (d : ℝ) * E4_err +
            8 * (d : ℝ) ^ 2 * C2 * Real.sqrt R_lad + 2 * (d : ℝ) ^ 2 * C2 * R_max) * V ^ 3 =
          4 * (d : ℝ) * E3_err * V ^ 3 + (d : ℝ) * E4_err * V ^ 3 +
            8 * (d : ℝ) ^ 2 * C2 * Real.sqrt R_lad * V ^ 3 +
            2 * (d : ℝ) ^ 2 * C2 * R_max * V ^ 3 by ring]
    linarith [hsum, h1, h2, h3, h4, h5, h6, herr_cmp]
  -- Sum `hD2_clean` over `k ∈ range (d - 1)` and combine with `α3 (M₃' - S)` and `β4 (M₄' - F)`!
  have hsum_D2 :
      (((d : ℝ) - 1) / 2) * ((d : ℝ) * θ ^ 2) * ε * V -
      2 * t * ((d : ℝ) - 1) * ((d : ℝ) * θ ^ 2) * S +
      cF_lo * F -
      ((d : ℝ) * θ ^ 2) * ((d : ℝ) - 1) * ((d : ℝ) - 2) *
        (2 * t ^ 2 - (1 - 2 * η - ε / 2)) * V ^ 2 -
      (2 * (d : ℝ) ^ 3 * C2 * ε +
        6 * (d : ℝ) ^ 3 * (E3_err + E4_err + 2 * C2 * Real.sqrt R_lad + 4 * C2 * R_max)) * V ^ 2 ≤
      θ ^ 2 * (∑ k ∈ Finset.range (d - 1), ladderD d p q n k 2) / V := by
    rw [Finset.mul_sum, Finset.sum_div]
    have hsum1 := Finset.sum_le_sum fun k (hk : k ∈ Finset.range (d - 1)) =>
      mul_le_mul_of_nonneg_left (hD2_clean k (Finset.mem_range.mp hk)) hθ2_pos.le
    have hrew : ∑ k ∈ Finset.range (d - 1), θ ^ 2 * (ladderD d p q n k 2 / V) =
        ∑ k ∈ Finset.range (d - 1), θ ^ 2 * ladderD d p q n k 2 / V :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew] at hsum1
    have hS1 := sum_range_succ_real (d - 1)
    have hS2 := sum_range_mul_succ_real (d - 1)
    rw [hdm1_cast] at hS1 hS2
    have hcard : (∑ _k ∈ Finset.range (d - 1), (1 : ℝ)) = (d : ℝ) - 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hdm1_cast]
    have heval : ∑ k ∈ Finset.range (d - 1), θ ^ 2 * (
        ε * ((k : ℝ) + 1) * V - 2 * t * (2 * ((k : ℝ) + 1)) * S +
        (1 - 2 * η - ε / 2) * (2 * ((k : ℝ) + 1)) * F -
        (6 * t ^ 2 - 3 * (1 - 2 * η - ε / 2)) * (k : ℝ) * ((k : ℝ) + 1) * V ^ 2 -
        K_2 * R_lad * F -
        (2 * (d : ℝ) ^ 2 * C2 * ε +
          6 * (d : ℝ) ^ 2 * (E3_err + E4_err + 2 * C2 * Real.sqrt R_lad + 4 * C2 * R_max)) *
          V ^ 2) =
        (((d : ℝ) - 1) / 2) * ((d : ℝ) * θ ^ 2) * ε * V -
        2 * t * ((d : ℝ) - 1) * ((d : ℝ) * θ ^ 2) * S +
        cF_lo * F -
        ((d : ℝ) * θ ^ 2) * ((d : ℝ) - 1) * ((d : ℝ) - 2) *
          (2 * t ^ 2 - (1 - 2 * η - ε / 2)) * V ^ 2 -
        (((d : ℝ) - 1) * θ ^ 2) *
          (2 * (d : ℝ) ^ 2 * C2 * ε +
            6 * (d : ℝ) ^ 2 * (E3_err + E4_err + 2 * C2 * Real.sqrt R_lad + 4 * C2 * R_max)) *
          V ^ 2 := by
      have hterm : ∀ k : ℕ, θ ^ 2 * (
          ε * ((k : ℝ) + 1) * V - 2 * t * (2 * ((k : ℝ) + 1)) * S +
          (1 - 2 * η - ε / 2) * (2 * ((k : ℝ) + 1)) * F -
          (6 * t ^ 2 - 3 * (1 - 2 * η - ε / 2)) * (k : ℝ) * ((k : ℝ) + 1) * V ^ 2 -
          K_2 * R_lad * F -
          (2 * (d : ℝ) ^ 2 * C2 * ε +
            6 * (d : ℝ) ^ 2 * (E3_err + E4_err + 2 * C2 * Real.sqrt R_lad + 4 * C2 * R_max)) *
            V ^ 2) =
          (θ ^ 2 * (ε * V - 4 * t * S + 2 * (1 - 2 * η - ε / 2) * F)) * ((k : ℝ) + 1) -
          (θ ^ 2 * (6 * t ^ 2 - 3 * (1 - 2 * η - ε / 2)) * V ^ 2) * ((k : ℝ) * ((k : ℝ) + 1)) -
          (θ ^ 2 * (K_2 * R_lad * F + (2 * (d : ℝ) ^ 2 * C2 * ε +
            6 * (d : ℝ) ^ 2 * (E3_err + E4_err + 2 * C2 * Real.sqrt R_lad + 4 * C2 * R_max)) *
            V ^ 2)) * 1 := fun _ => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hS1, hS2, hcard]
      dsimp [cF_lo]; ring
    rw [heval] at hsum1
    have hfac : ((d : ℝ) - 1) * θ ^ 2 ≤ (d : ℝ) := by
      have h1 : ((d : ℝ) - 1) * θ ^ 2 ≤ (d : ℝ) * θ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg θ)
      linarith [h1, hks_hi, hd2]
    have hbig_nn : 0 ≤ (2 * (d : ℝ) ^ 2 * C2 * ε +
        6 * (d : ℝ) ^ 2 * (E3_err + E4_err + 2 * C2 * Real.sqrt R_lad + 4 * C2 * R_max)) *
        V ^ 2 := by positivity
    have hcmp := mul_le_mul_of_nonneg_right hfac hbig_nn
    linarith [hsum1, hcmp]
  -- Bound `α3 * θ^3 * ∑ D_k(3)` and `β4 * θ^4 * ∑ D_k(4)`!
  have hα3_np : α3 ≤ 0 := by
    dsimp [α3]
    have hnum : 0 ≤ 2 * t * ((d : ℝ) - 1) * ((d : ℝ) * θ ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht0) (by linarith)) (by positivity)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) h1m3.le
  have hβ4_nn : 0 ≤ β4 := div_nonneg hcF0 h1m4.le
  have hS3_lb : α3 * (3 * t * (d : ℝ) * ((d : ℝ) - 1) * θ ^ 3 * V ^ 2) -
      |α3| * E3_err * (d : ℝ) * V ^ 2 ≤
      α3 * (θ ^ 3 * ∑ k ∈ Finset.range (d - 1), ladderD d p q n k 3) := by
    have hsum_hi : ∑ k ∈ Finset.range (d - 1), ladderD d p q n k 3 ≤
        3 * t * (d : ℝ) * ((d : ℝ) - 1) * V ^ 2 + (d : ℝ) * E3_err * V ^ 2 := by
      have hsum_l : ∑ k ∈ Finset.range (d - 1), (6 * t * ((k : ℝ) + 1) * V ^ 2 + E3_err * V ^ 2) =
          3 * t * (d : ℝ) * ((d : ℝ) - 1) * V ^ 2 + ((d : ℝ) - 1) * E3_err * V ^ 2 := by
        have hrew : ∀ k : ℕ, 6 * t * ((k : ℝ) + 1) * V ^ 2 = (6 * t * V ^ 2) * ((k : ℝ) + 1) :=
          fun _ => by ring
        rw [Finset.sum_add_distrib]
        simp_rw [hrew, ← Finset.mul_sum]
        rw [sum_range_succ_real, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hdm1_cast]
        ring
      have hle : ∑ k ∈ Finset.range (d - 1), ladderD d p q n k 3 ≤
          ∑ k ∈ Finset.range (d - 1), (6 * t * ((k : ℝ) + 1) * V ^ 2 + E3_err * V ^ 2) :=
        Finset.sum_le_sum fun k hk => by
          have := (abs_le.mp (hD3_bd k (Finset.mem_range.mp hk))).2; linarith
      rw [hsum_l] at hle
      have hEnn : 0 ≤ E3_err * V ^ 2 := mul_nonneg hE3_nn (sq_nonneg V)
      linarith [hle, hEnn]
    have hm := mul_le_mul_of_nonpos_left
      (mul_le_mul_of_nonneg_left hsum_hi (pow_nonneg hθ_pos.le 3)) hα3_np
    have hθ3_le1 : θ ^ 3 ≤ 1 := pow_le_one₀ hθ_pos.le (by linarith)
    have hα_abs : -α3 = |α3| := (abs_of_nonpos hα3_np).symm
    have h1 : |α3| * θ ^ 3 * (d : ℝ) * E3_err * V ^ 2 ≤ |α3| * E3_err * (d : ℝ) * V ^ 2 := by
      have hnn : 0 ≤ |α3| * E3_err * (d : ℝ) * V ^ 2 := by positivity
      linarith [mul_le_mul_of_nonneg_right hθ3_le1 hnn,
        show θ ^ 3 * (|α3| * E3_err * (d : ℝ) * V ^ 2) =
          |α3| * θ ^ 3 * (d : ℝ) * E3_err * V ^ 2 by ring]
    linarith [hm, h1,
      show α3 * (θ ^ 3 * (3 * t * (d : ℝ) * ((d : ℝ) - 1) * V ^ 2 + (d : ℝ) * E3_err * V ^ 2)) =
        α3 * (3 * t * (d : ℝ) * ((d : ℝ) - 1) * θ ^ 3 * V ^ 2) -
          |α3| * θ ^ 3 * (d : ℝ) * E3_err * V ^ 2 by rw [← hα_abs]; ring]
  have hS4_lb : β4 * (3 * (d : ℝ) * ((d : ℝ) - 1) * θ ^ 4 * V ^ 2) -
      |β4| * E4_err * (d : ℝ) * V ^ 2 ≤
      β4 * (θ ^ 4 * ∑ k ∈ Finset.range (d - 1), ladderD d p q n k 4) := by
    have hsum_lo : 3 * (d : ℝ) * ((d : ℝ) - 1) * V ^ 2 - (d : ℝ) * E4_err * V ^ 2 ≤
        ∑ k ∈ Finset.range (d - 1), ladderD d p q n k 4 := by
      have hge : ∑ k ∈ Finset.range (d - 1), (6 * ((k : ℝ) + 1) * V ^ 2 - E4_err * V ^ 2) ≤
          ∑ k ∈ Finset.range (d - 1), ladderD d p q n k 4 :=
        Finset.sum_le_sum fun k hk => by
          have := (abs_le.mp (hD4_bd k (Finset.mem_range.mp hk))).1; linarith
      have hsum_l : ∑ k ∈ Finset.range (d - 1), (6 * ((k : ℝ) + 1) * V ^ 2 - E4_err * V ^ 2) =
          3 * (d : ℝ) * ((d : ℝ) - 1) * V ^ 2 - ((d : ℝ) - 1) * E4_err * V ^ 2 := by
        have hrew : ∀ k : ℕ, 6 * ((k : ℝ) + 1) * V ^ 2 = (6 * V ^ 2) * ((k : ℝ) + 1) :=
          fun _ => by ring
        rw [Finset.sum_sub_distrib]
        simp_rw [hrew, ← Finset.mul_sum]
        rw [sum_range_succ_real, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hdm1_cast]
        ring
      rw [hsum_l] at hge
      have hEnn : 0 ≤ E4_err * V ^ 2 := mul_nonneg hE4_nn (sq_nonneg V)
      linarith [hge, hEnn]
    have hm := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsum_lo (pow_nonneg hθ_pos.le 4)) hβ4_nn
    have hθ4_le1 : θ ^ 4 ≤ 1 := pow_le_one₀ hθ_pos.le (by linarith)
    have hβ_abs : β4 = |β4| := (abs_of_nonneg hβ4_nn).symm
    have h1 : |β4| * θ ^ 4 * (d : ℝ) * E4_err * V ^ 2 ≤ |β4| * E4_err * (d : ℝ) * V ^ 2 := by
      have hnn : 0 ≤ |β4| * E4_err * (d : ℝ) * V ^ 2 := by positivity
      linarith [mul_le_mul_of_nonneg_right hθ4_le1 hnn,
        show θ ^ 4 * (|β4| * E4_err * (d : ℝ) * V ^ 2) =
          |β4| * θ ^ 4 * (d : ℝ) * E4_err * V ^ 2 by ring]
    linarith [hm, h1,
      show β4 * (θ ^ 4 * (3 * (d : ℝ) * ((d : ℝ) - 1) * V ^ 2 - (d : ℝ) * E4_err * V ^ 2)) =
        β4 * (3 * (d : ℝ) * ((d : ℝ) - 1) * θ ^ 4 * V ^ 2) -
          |β4| * θ ^ 4 * (d : ℝ) * E4_err * V ^ 2 by rw [← hβ_abs]; ring]
  -- Exact cancellation of `S` and `F`!
  have hS_cancel : -(2 * t * ((d : ℝ) - 1) * ((d : ℝ) * θ ^ 2)) -
      α3 * (1 - (d : ℝ) * θ ^ 3) = 0 := by
    dsimp [α3]; field_simp [h1m3.ne']; ring
  have hF_cancel : cF_lo - β4 * (1 - (d : ℝ) * θ ^ 4) = 0 := by
    dsimp [β4]; field_simp [h1m4.ne']; ring
  have hratio : (edgeM2 d p q (n + 1) - V) / V =
      -Δ + θ ^ 2 * (∑ k ∈ Finset.range (d - 1), ladderD d p q n k 2) / V := by
    rw [hM2', add_div, mul_div_cancel_right₀ _ hVn_pos.ne']
  have hlog_ge' : -Δ + θ ^ 2 * (∑ k ∈ Finset.range (d - 1), ladderD d p q n k 2) / V -
      ((edgeM2 d p q (n + 1) - V) / V) ^ 2 ≤ Real.log (edgeM2 d p q (n + 1)) - Real.log V := by
    linarith [hlog_ge, hratio]
  rw [hM3', hM4']
  have h3mul : α3 * (-(1 - (d : ℝ) * θ ^ 3) * S +
        θ ^ 3 * ∑ k ∈ Finset.range (d - 1), ladderD d p q n k 3) =
      α3 * (-(1 - (d : ℝ) * θ ^ 3) * S) +
        α3 * (θ ^ 3 * ∑ k ∈ Finset.range (d - 1), ladderD d p q n k 3) := mul_add _ _ _
  have h4mul : β4 * (-(1 - (d : ℝ) * θ ^ 4) * F +
        θ ^ 4 * ∑ k ∈ Finset.range (d - 1), ladderD d p q n k 4) =
      β4 * (-(1 - (d : ℝ) * θ ^ 4) * F) +
        β4 * (θ ^ 4 * ∑ k ∈ Finset.range (d - 1), ladderD d p q n k 4) := mul_add _ _ _
  have hcomb :
      (-Δ + (((d : ℝ) - 1) / 2) * ((d : ℝ) * θ ^ 2) * ε * V -
        2 * t * ((d : ℝ) - 1) * ((d : ℝ) * θ ^ 2) * S + cF_lo * F -
        ((d : ℝ) * θ ^ 2) * ((d : ℝ) - 1) * ((d : ℝ) - 2) *
          (2 * t ^ 2 - (1 - 2 * η - ε / 2)) * V ^ 2 -
        (2 * (d : ℝ) ^ 3 * C2 * ε +
          6 * (d : ℝ) ^ 3 * (E3_err + E4_err + 2 * C2 * Real.sqrt R_lad + 4 * C2 * R_max)) *
          V ^ 2) +
      (α3 * (-(1 - (d : ℝ) * θ ^ 3) * S) +
        α3 * (3 * t * (d : ℝ) * ((d : ℝ) - 1) * θ ^ 3 * V ^ 2) -
        |α3| * E3_err * (d : ℝ) * V ^ 2) +
      (β4 * (-(1 - (d : ℝ) * θ ^ 4) * F) +
        β4 * (3 * (d : ℝ) * ((d : ℝ) - 1) * θ ^ 4 * V ^ 2) -
        |β4| * E4_err * (d : ℝ) * V ^ 2) =
      -Δ + (((d : ℝ) - 1) / 2) * ((d : ℝ) * θ ^ 2) * ε * V -
        ((3 * ((d : ℝ) - 1) * ((d : ℝ) - 2) * ((d : ℝ) * θ ^ 2) *
            ((2 * t ^ 2 - (1 - 2 * η - ε / 2)) / 3) -
          α3 * (3 * t * (d : ℝ) * ((d : ℝ) - 1) * θ ^ 3) -
          β4 * (3 * (d : ℝ) * ((d : ℝ) - 1) * θ ^ 4)) +
         (2 * (d : ℝ) ^ 3 * C2 * ε +
          6 * (d : ℝ) ^ 3 * (E3_err + E4_err + 2 * C2 * Real.sqrt R_lad + 4 * C2 * R_max) +
          (|α3| * E3_err + |β4| * E4_err) * (d : ℝ))) * V ^ 2 := by
    linear_combination S * hS_cancel + F * hF_cancel
  linarith [hlog_ge', hsum_D2, hS3_lb, hS4_lb, h3mul, h4mul, hcomb]

/-- **All-`d` (`d ≥ 2`) Finite-Horizon `Nat.find` Lower-Lyapunov Engine:**
If on `[0, E_top]` variance drops slowly (`V_{n+1} ≥ (7/8) V_n`) and kurtosis contracts
(`F_{n+1}/V_{n+1} ≤ (5/8) (F_n/V_n) + C_R V_n`), and inside `[E_min, E_max]` with `R ≤ R_max`
the 3-moment Lyapunov `L(n) = V_n exp(α₃ S_n + β₄ F_n)` is nondecreasing, then `V_n ≥ E_min`
for ALL `n ≥ 0`, proving `EstimableD d p q`! -/
private lemma estimableD_of_lower_barrier_all_d {d k_cool : ℕ} (hd : 2 ≤ d)
    {p q α3 β4 E_min E_max E_top R_max C_R : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hqp : q ≤ p) (h4q : p ≤ 4 * q) (hθ34 : 1 - p - q ≤ 3 / 4)
    (hEmin_pos : 0 < E_min) (hEmin_le : E_min ≤ E_max) (hEmax_lt : E_max < E_top)
    (hEtop_lt : E_top < (1 - p - q) ^ 2)
    (_hRmax_pos : 0 < R_max) (hCR_nn : 0 ≤ C_R)
    -- Slow-drop and kurtosis contraction on `[0, E_top]`:
    (hslow : ∀ n, edgeM2 d p q n ≤ E_top →
      (7 / 8 : ℝ) * edgeM2 d p q n ≤ edgeM2 d p q (n + 1))
    (hkurt : ∀ n, 0 < edgeM2 d p q n → edgeM2 d p q n ≤ E_top →
      edgeM4 d p q (n + 1) / edgeM2 d p q (n + 1) ≤
        (5 / 8 : ℝ) * (edgeM4 d p q n / edgeM2 d p q n) + C_R * edgeM2 d p q n)
    -- Cooling horizon & entry-floor conditions:
    (hcool_sep : E_max < (7 / 8 : ℝ) ^ k_cool * (1 - p - q) ^ 2 * E_top)
    (hcool_R : 4 * (5 / 8 : ℝ) ^ k_cool + (8 / 3 : ℝ) * C_R * E_top ≤ R_max)
    (hstay_R : (5 / 8 : ℝ) * R_max + C_R * E_max ≤ R_max)
    -- Entry drop + Lyapunov invariance inside `[E_min, E_max] × {R ≤ R_max}`:
    (hdrop_min : ∀ n, E_max < edgeM2 d p q n → edgeM2 d p q n ≤ E_top →
      edgeM4 d p q (n + 1) ≤ R_max * edgeM2 d p q (n + 1) →
      E_min * Real.exp ((2 * |α3| + |β4|) * (R_max + 2) * E_max) ≤ edgeM2 d p q (n + 1) ∧
      (∀ m, edgeM2 d p q m ≤ E_max → edgeM4 d p q m ≤ R_max * edgeM2 d p q m →
        |α3 * edgeM3 d p q m + β4 * edgeM4 d p q m| ≤
          (1 / 2 : ℝ) * (2 * |α3| + |β4|) * (R_max + 2) * E_max))
    (hlyap : ∀ n, E_min ≤ edgeM2 d p q n → edgeM2 d p q n ≤ E_max →
      edgeM4 d p q n ≤ R_max * edgeM2 d p q n →
      Real.log (edgeM2 d p q n) + α3 * edgeM3 d p q n + β4 * edgeM4 d p q n ≤
      Real.log (edgeM2 d p q (n + 1)) + α3 * edgeM3 d p q (n + 1) + β4 * edgeM4 d p q (n + 1)) :
    EstimableD d p q := by
  classical
  have hd_pos : 0 < d := by omega
  apply estimableD_of_edgeM2_lower hp0 hq0 hpq hqp h4q hθ34 hEmin_pos
  set V : ℕ → ℝ := fun n => edgeM2 d p q n
  set F : ℕ → ℝ := fun n => edgeM4 d p q n
  set S : ℕ → ℝ := fun n => edgeM3 d p q n
  have hV0_gt_top : E_top < V 0 := by dsimp [V]; rw [edgeM2_zero_eq hp0 hq0 hpq]; exact hEtop_lt
  have hV_pos_all : ∀ n, 0 < V n := fun n => by
    induction n with
    | zero => dsimp [V]; rw [edgeM2_zero_eq hp0 hq0 hpq]; exact sq_pos_of_pos (by linarith)
    | succ k ih =>
        exact lt_of_lt_of_le (mul_pos (sq_pos_of_pos (by linarith)) ih)
          (edgeM2_succ_ge_theta_sq hd_pos hp0 hq0 hpq k)
  have hR_le4 : ∀ n, F n / V n ≤ 4 := fun n => by
    rw [div_le_iff₀ (hV_pos_all n)]
    dsimp [F, V]; unfold edgeM4 edgeM2 edgePhiX
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have hxb : |edgeX d p q n s| ≤ 2 :=
      (tricritical_box_bounds (d := d) hp0 hq0 hpq hqp h4q hθ34 n 0 s s).2.1
    have hx2 : edgeX d p q n s ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (edgeX d p q n s)]
    have hμ := (edgeMu_pos (d := d) hp0 hq0 hpq n s).le
    have hx4 : edgeX d p q n s ^ 4 ≤ 4 * edgeX d p q n s ^ 2 := by
      nlinarith only [hx2, sq_nonneg (edgeX d p q n s)]
    dsimp only; linarith [mul_le_mul_of_nonneg_left hx4 hμ]
  by_contra hnot
  push Not at hnot
  let N := Nat.find hnot
  have hVN_lt : V N < E_min := Nat.find_spec hnot
  have hV_ge_min : ∀ j < N, E_min ≤ V j := fun j hj => by
    by_contra hlt; push Not at hlt; exact Nat.find_min hnot hj hlt
  -- Find the LAST index `m0 < N` with `E_top < V m0` and LAST index `n0 < N` with `E_max < V n0`!
  have hex_top : ∃ m < N, E_top < V m := ⟨0, by
    by_contra h0; have : N = 0 := by omega
    rw [this] at hVN_lt; linarith, hV0_gt_top⟩
  let S_top : Finset ℕ := (Finset.range N).filter (fun m => E_top < V m)
  have hStop_ne : S_top.Nonempty := by
    obtain ⟨m, hmN, hgt⟩ := hex_top
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmN, hgt⟩⟩
  let m0 := S_top.max' hStop_ne
  have hm0_mem := Finset.mem_filter.mp (Finset.max'_mem S_top hStop_ne)
  have hm0_ltN : m0 < N := Finset.mem_range.mp hm0_mem.1
  have hVm0_gt : E_top < V m0 := hm0_mem.2
  have hV_le_top : ∀ j, m0 < j → j ≤ N → V j ≤ E_top := fun j hmj hjN => by
    rcases eq_or_lt_of_le hjN with rfl | hjlt
    · linarith
    · by_contra hgt; push Not at hgt
      have hmem : j ∈ S_top := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjlt, hgt⟩
      have := Finset.le_max' S_top j hmem; omega
  let S_max : Finset ℕ := (Finset.range N).filter (fun m => E_max < V m)
  have hSmax_ne : S_max.Nonempty :=
    ⟨m0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm0_ltN, lt_trans hEmax_lt hVm0_gt⟩⟩
  let n0 := S_max.max' hSmax_ne
  have hn0_mem := Finset.mem_filter.mp (Finset.max'_mem S_max hSmax_ne)
  have hn0_ltN : n0 < N := Finset.mem_range.mp hn0_mem.1
  have hVn0_gt : E_max < V n0 := hn0_mem.2
  have hm0_le_n0 : m0 ≤ n0 :=
    Finset.le_max' S_max m0 (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hm0_ltN, lt_trans hEmax_lt hVm0_gt⟩)
  have hV_le_max : ∀ j, n0 < j → j ≤ N → V j ≤ E_max := fun j hnj hjN => by
    rcases eq_or_lt_of_le hjN with rfl | hjlt
    · linarith
    · by_contra hgt; push Not at hgt
      have hmem : j ∈ S_max := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjlt, hgt⟩
      have := Finset.le_max' S_max j hmem; omega
  have hEtop_nn : 0 ≤ E_top := by linarith
  -- Step 1: Lower bound on `V (m0 + 1)` and slow drop from `m0 + 1` to `n0 + 1`!
  have hVm01_ge : (1 - p - q) ^ 2 * E_top ≤ V (m0 + 1) :=
    le_trans (mul_le_mul_of_nonneg_left hVm0_gt.le (sq_nonneg _))
      (edgeM2_succ_ge_theta_sq hd_pos hp0 hq0 hpq m0)
  have hpow_drop : ∀ r : ℕ, m0 + 1 + r ≤ N →
      (7 / 8 : ℝ) ^ r * V (m0 + 1) ≤ V (m0 + 1 + r) := fun r => by
    induction r with
    | zero => intro _; simp
    | succ r ih =>
        intro hr
        have h1 := ih (by omega)
        have h2 := hslow (m0 + 1 + r) (hV_le_top (m0 + 1 + r) (by omega) (by omega))
        calc (7 / 8 : ℝ) ^ (r + 1) * V (m0 + 1)
            = (7 / 8 : ℝ) * ((7 / 8 : ℝ) ^ r * V (m0 + 1)) := by rw [pow_succ']; ring
          _ ≤ (7 / 8 : ℝ) * V (m0 + 1 + r) := mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ ≤ V (m0 + 1 + (r + 1)) := by simpa only [Nat.add_assoc] using h2
  -- Show `m0 + 1 ≤ n0` and in fact `k_cool ≤ n0 - m0`!
  have hk_le_gap : k_cool ≤ n0 - m0 := by
    by_contra hlt; push Not at hlt
    have h1 := hpow_drop (n0 - m0) (by omega)
    have hidx : m0 + 1 + (n0 - m0) = n0 + 1 := by omega
    rw [hidx] at h1
    have hpow_ge : (7 / 8 : ℝ) ^ k_cool ≤ (7 / 8 : ℝ) ^ (n0 - m0) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt.le
    have hV1_le : V (n0 + 1) ≤ E_max := hV_le_max (n0 + 1) (by omega) (by omega)
    have hm1 := mul_le_mul hpow_ge hVm01_ge (by positivity) (by positivity)
    linarith [h1, hm1, hV1_le, hcool_sep,
      show (7 / 8 : ℝ) ^ k_cool * ((1 - p - q) ^ 2 * E_top) =
        (7 / 8 : ℝ) ^ k_cool * (1 - p - q) ^ 2 * E_top by ring]
  -- Handle `m0 = n0` vs `m0 < n0` via `R (n0 + 1) ≤ R_max` (`hcool_sep` forces `V(m0+1) > E_max`)!
  have hm0_lt_n0 : m0 < n0 := by
    by_contra hge
    have heq : m0 = n0 := by omega
    have hV1_le : V (m0 + 1) ≤ E_max := by rw [heq]; exact hV_le_max (n0 + 1) (by omega) (by omega)
    have hpow1 : (7 / 8 : ℝ) ^ k_cool ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : (7 / 8 : ℝ) ^ k_cool * (1 - p - q) ^ 2 * E_top ≤ (1 - p - q) ^ 2 * E_top := by
      have : 0 ≤ (1 - p - q) ^ 2 * E_top := by positivity
      nlinarith
    linarith
  -- Step 2: Kurtosis contraction from `m0 + 1` to `n0 + 1`!
  have hR_cool : ∀ r : ℕ, m0 + 1 + r ≤ N →
      F (m0 + 1 + r) / V (m0 + 1 + r) ≤
        (5 / 8 : ℝ) ^ r * 4 + (8 / 3 : ℝ) * C_R * E_top := fun r => by
    induction r with
    | zero =>
        intro _; simp only [add_zero, pow_zero, one_mul]
        have : 0 ≤ (8 / 3 : ℝ) * C_R * E_top := by positivity
        linarith [hR_le4 (m0 + 1)]
    | succ r ih =>
        intro hr
        have hih := ih (by omega)
        have hk1 := hkurt (m0 + 1 + r) (hV_pos_all _) (hV_le_top _ (by omega) (by omega))
        have hv1 := hV_le_top (m0 + 1 + r) (by omega) (by omega)
        have hcr : C_R * V (m0 + 1 + r) ≤ C_R * E_top := mul_le_mul_of_nonneg_left hv1 hCR_nn
        have hm := mul_le_mul_of_nonneg_left hih (by norm_num : (0 : ℝ) ≤ 5 / 8)
        have hrew : m0 + 1 + (r + 1) = m0 + 1 + r + 1 := by omega
        rw [hrew]
        calc F (m0 + 1 + r + 1) / V (m0 + 1 + r + 1)
            ≤ (5 / 8 : ℝ) * ((5 / 8 : ℝ) ^ r * 4 + (8 / 3 : ℝ) * C_R * E_top) + C_R * E_top := by
              linarith
          _ = (5 / 8 : ℝ) ^ (r + 1) * 4 + (8 / 3 : ℝ) * C_R * E_top := by rw [pow_succ']; ring
  have hR_n01 : F (n0 + 1) ≤ R_max * V (n0 + 1) := by
    rw [← div_le_iff₀ (hV_pos_all _)]
    have h1 := hR_cool (n0 - m0) (by omega)
    have hidx : m0 + 1 + (n0 - m0) = n0 + 1 := by omega
    rw [hidx] at h1
    have hpow : (5 / 8 : ℝ) ^ (n0 - m0) ≤ (5 / 8 : ℝ) ^ k_cool :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_le_gap
    linarith [h1, hpow, hcool_R]
  -- Step 3: Preserve `F j ≤ R_max * V j` and `L(n0 + 1) ≤ L(j)` for ALL `j ∈ [n0 + 1, N]`!
  have hstay : ∀ r : ℕ, n0 + 1 + r ≤ N →
      F (n0 + 1 + r) ≤ R_max * V (n0 + 1 + r) ∧
      Real.log (V (n0 + 1)) + α3 * S (n0 + 1) + β4 * F (n0 + 1) ≤
      Real.log (V (n0 + 1 + r)) + α3 * S (n0 + 1 + r) + β4 * F (n0 + 1 + r) := fun r => by
    induction r with
    | zero => intro _; simp only [add_zero]; exact ⟨hR_n01, le_rfl⟩
    | succ r ih =>
        intro hr
        have ⟨hRr, hLr⟩ := ih (by omega)
        have hj_lt : n0 + 1 + r < N := by omega
        have hVj_min : E_min ≤ V (n0 + 1 + r) := hV_ge_min _ hj_lt
        have hVj_max : V (n0 + 1 + r) ≤ E_max := hV_le_max _ (by omega) hj_lt.le
        have hRnext : F (n0 + 1 + (r + 1)) ≤ R_max * V (n0 + 1 + (r + 1)) := by
          rw [← div_le_iff₀ (hV_pos_all _)]
          have hk1 := hkurt (n0 + 1 + r) (hV_pos_all _) (hVj_max.trans hEmax_lt.le)
          have hr1 : F (n0 + 1 + r) / V (n0 + 1 + r) ≤ R_max :=
            (div_le_iff₀ (hV_pos_all _)).mpr hRr
          have hcr : C_R * V (n0 + 1 + r) ≤ C_R * E_max :=
            mul_le_mul_of_nonneg_left hVj_max hCR_nn
          have hrew : n0 + 1 + (r + 1) = n0 + 1 + r + 1 := by omega
          rw [hrew]; linarith
        have hLstep := hlyap (n0 + 1 + r) hVj_min hVj_max hRr
        exact ⟨hRnext, by simpa only [Nat.add_assoc] using hLr.trans hLstep⟩
  have ⟨hRN, hLN⟩ := hstay (N - (n0 + 1)) (by omega)
  have hidxN : n0 + 1 + (N - (n0 + 1)) = N := by omega
  rw [hidxN] at hRN hLN
  -- Final contradiction: `V N ≥ V(n0+1) * exp(-2 B) ≥ E_min`!
  have ⟨hV_entry, hΦ_bd⟩ := hdrop_min n0 hVn0_gt (hV_le_top n0 hm0_lt_n0 hn0_ltN.le) hR_n01
  have hΦ1 := (abs_le.mp (hΦ_bd (n0 + 1) (hV_le_max _ (by omega) (by omega)) hR_n01))
  have hΦ2 := (abs_le.mp (hΦ_bd N (hV_le_max N (by omega) le_rfl) hRN))
  set B := (2 * |α3| + |β4|) * (R_max + 2) * E_max
  have hlog_V : Real.log (V (n0 + 1)) - B ≤ Real.log (V N) := by linarith
  have hexp_V : V (n0 + 1) * Real.exp (-B) ≤ V N := by
    have h1 := Real.exp_le_exp.mpr hlog_V
    rw [Real.exp_sub, Real.exp_log (hV_pos_all _), Real.exp_log (hV_pos_all _)] at h1
    rw [show V (n0 + 1) * Real.exp (-B) = V (n0 + 1) / Real.exp B by
      rw [Real.exp_neg, div_eq_mul_inv]]
    exact h1
  have hEmin_le_VN : E_min ≤ V N := by
    have h1 := mul_le_mul_of_nonneg_right hV_entry (Real.exp_pos (-B)).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h1
    exact h1.trans hexp_V
  linarith

set_option maxHeartbeats 400000 in
-- Sharp relative variance change bound `|(V' - V) / V|` for the `log(1 + X)` quadratic term.
private lemma d2_sharp_bound_all_d {d : ℕ} (hd : 2 ≤ d) {C2 C3 C4 R_max p' q' : ℝ}
    (hC2 : 1 ≤ C2) (hC3 : 1 ≤ C3) (hC4 : 1 ≤ C4) (hRmax_pos : 0 < R_max)
    (hK : ∀ t x y : ℝ, 0 ≤ t → t ≤ 2 → |x| ≤ 2 → |y| ≤ 2 → (1 / 4 : ℝ) ≤ 1 + x * y →
      |kernQ2 t x y| ≤ C2 ∧ |kernQ3 t x y - 6 * t| ≤ C3 * (|x| + |y|) ∧
      |kernQ4 t x y - 6| ≤ C4 * (|x| + |y|))
    (hp' : 0 < p') (hq' : 0 < q') (hpq' : p' + q' < 1)
    (hqp' : q' ≤ p') (h4q' : p' ≤ 4 * q') (hθ34' : 1 - p' - q' ≤ 3 / 4)
    (hε' : 0 ≤ statT p' q' ^ 2 - 2) (n : ℕ)
    (hVsm : 2 * (d : ℝ) * C2 * edgeM2 d p' q' n ≤ 1)
    (hRn : edgeM4 d p' q' n ≤ R_max * edgeM2 d p' q' n) :
    let V := edgeM2 d p' q' n
    let C4_abs := 6 + 4 * C4
    let Rl := 2 * (d : ℝ) * R_max + 2 * (d : ℝ) ^ 2 * C4_abs * V
    |(edgeM2 d p' q' (n + 1) - V) / V| ≤
      |1 - (d : ℝ) * (1 - p' - q') ^ 2| +
      (8 * (d : ℝ) ^ 2 * (statT p' q' ^ 2 - 2) +
        64 * (d : ℝ) ^ 2 * Real.sqrt Rl + 16 * (d : ℝ) ^ 2 * Rl) * V := by
  intro V C4_abs Rl
  have hd_pos : 0 < d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hC4abs_pos : 0 < C4_abs := by dsimp [C4_abs]; linarith
  have hV_nn : 0 ≤ V := edgeM2_nonneg (d := d) hp' hq' hpq' n
  rcases eq_or_lt_of_le hV_nn with hV0 | hVpos
  · rw [← hV0, div_zero, abs_zero, mul_zero, add_zero]; exact abs_nonneg _
  have hEst := ladder_moment_estimates_all_d hd hp' hq' hpq' hqp' h4q' hθ34' hC2 hC3 hC4
    hRmax_pos.le hK n hVsm hRn
  have hθ_nn : 0 ≤ 1 - p' - q' := by linarith
  have hθ2_le1 : (1 - p' - q') ^ 2 ≤ 1 := pow_le_one₀ hθ_nn (by linarith)
  have hdm1_c : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := Nat.cast_sub (by omega)
  have hM2' : (edgeM2 d p' q' (n + 1) - V) / V =
      -(1 - (d : ℝ) * (1 - p' - q') ^ 2) +
      (1 - p' - q') ^ 2 * (∑ k ∈ Finset.range (d - 1), ladderD d p' q' n k 2) / V := by
    have h1 : edgeM2 d p' q' (n + 1) =
        (1 - p' - q') ^ 2 *
          ((d : ℝ) * V + ∑ k ∈ Finset.range (d - 1), ladderD d p' q' n k 2) := by
      change edgePhiX d p' q' (fun x => x ^ 2) (n + 1) = _
      rw [edgePhiX_succ_eq_ladderMk_general hd_pos hp' hq' hpq' n 2,
        ladderMk_eq_telescope d p' q' n 2 (d - 1), hdm1_c]
      change (1 - p' - q') ^ 2 * (((d : ℝ) - 1 + 1) * V + _) = _; ring
    rw [h1]; field_simp [hVpos.ne']; ring
  rw [hM2']
  have hRl_nn : 0 ≤ Rl := by dsimp [Rl]; positivity
  have hRle : R_max ≤ Rl := by
    dsimp [Rl]
    have h1 : 0 ≤ 2 * (d : ℝ) ^ 2 * C4_abs * V := by positivity
    nlinarith only [hd2, hRmax_pos, h1]
  have hEY3 : ∑ b : DTree d n, edgeMu d p' q' n b * |edgeX d p' q' n b| ^ 3 ≤
      Real.sqrt Rl * V := by
    have hcs := sum_abs_cube_le_sqrt (edgeMu d p' q' n) (edgeX d p' q' n)
      (fun b => (edgeMu_pos (d := d) hp' hq' hpq' n b).le)
    have h1 := mul_le_mul_of_nonneg_left hRn hV_nn
    have h2 := mul_le_mul_of_nonneg_right hRle (sq_nonneg V)
    have hsq : V * edgeM4 d p' q' n ≤ Rl * V ^ 2 := by
      linarith [h1, h2, show V * (R_max * V) = R_max * V ^ 2 by ring]
    calc _ ≤ Real.sqrt (V * edgeM4 d p' q' n) := hcs
      _ ≤ Real.sqrt (Rl * V ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt Rl * V := by rw [Real.sqrt_mul hRl_nn, Real.sqrt_sq hV_nn]
  have hD2k : ∀ k ∈ Finset.range (d - 1),
      |ladderD d p' q' n k 2| ≤
        (8 * (d : ℝ) * (statT p' q' ^ 2 - 2) + 64 * (d : ℝ) * Real.sqrt Rl +
          16 * (d : ℝ) * Rl) * V ^ 2 := fun k hk => by
    have hk_lt : k < d := by have := Finset.mem_range.mp hk; omega
    have hm2 : ladderMk d p' q' n k 2 ≤ 2 * (d : ℝ) * V := (hEst.1 k hk_lt).2.1
    have hm4 : ladderMk d p' q' n k 4 ≤ Rl * V := (hEst.1 k hk_lt).2.2
    have hEX3 : ∑ a : LadderState d n k,
        ladderMu d p' q' n k a * |ladderX d p' q' n k a| ^ 3 ≤
        2 * (d : ℝ) * Real.sqrt Rl * V := by
      have hcs := sum_abs_cube_le_sqrt (ladderMu d p' q' n k) (ladderX d p' q' n k)
        (fun a => (ladderMu_pos (d := d) hp' hq' hpq' n k a).le)
      have hm4_nn : 0 ≤ ladderMk d p' q' n k 4 :=
        Finset.sum_nonneg fun a _ =>
          mul_nonneg (ladderMu_pos (d := d) hp' hq' hpq' n k a).le (by positivity)
      have hp1 := mul_le_mul hm2 hm4 hm4_nn (by positivity)
      have h2d : 2 * (d : ℝ) ≤ (2 * (d : ℝ)) ^ 2 := by nlinarith only [hd2]
      have hp2 := mul_le_mul_of_nonneg_right h2d (show 0 ≤ Rl * V ^ 2 by positivity)
      have hprod : ladderMk d p' q' n k 2 * ladderMk d p' q' n k 4 ≤
          (2 * (d : ℝ)) ^ 2 * Rl * V ^ 2 := by
        linarith [hp1, hp2, show 2 * (d : ℝ) * V * (Rl * V) = 2 * (d : ℝ) * (Rl * V ^ 2) by ring,
          show (2 * (d : ℝ)) ^ 2 * Rl * V ^ 2 = (2 * (d : ℝ)) ^ 2 * (Rl * V ^ 2) by ring]
      calc _ ≤ Real.sqrt (ladderMk d p' q' n k 2 * ladderMk d p' q' n k 4) := hcs
        _ ≤ Real.sqrt ((2 * (d : ℝ)) ^ 2 * Rl * V ^ 2) := Real.sqrt_le_sqrt hprod
        _ = 2 * (d : ℝ) * Real.sqrt Rl * V := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_sq (by positivity), Real.sqrt_sq hV_nn]
    rw [ladderD_eq_sum_k2 hp' hq' hpq' n k]
    calc |∑ a, ∑ b, ladderMu d p' q' n k a * edgeMu d p' q' n b *
            (ladderX d p' q' n k a ^ 2 * edgeX d p' q' n b ^ 2 *
              kernQ2 (statT p' q') (ladderX d p' q' n k a) (edgeX d p' q' n b))|
        ≤ ∑ a, ∑ b, ladderMu d p' q' n k a * edgeMu d p' q' n b *
            (ladderX d p' q' n k a ^ 2 * edgeX d p' q' n b ^ 2 *
              (4 * ((statT p' q' ^ 2 - 2) + 4 * (|ladderX d p' q' n k a| + |edgeX d p' q' n b|) +
                ladderX d p' q' n k a ^ 2 + edgeX d p' q' n b ^ 2))) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_))
          have hb := tricritical_box_bounds (d := d) hp' hq' hpq' hqp' h4q' hθ34' n k a b
          have hμa := (ladderMu_pos (d := d) hp' hq' hpq' n k a).le
          have hμb := (edgeMu_pos (d := d) hp' hq' hpq' n b).le
          have hsq_nn := mul_nonneg (sq_nonneg (ladderX d p' q' n k a))
            (sq_nonneg (edgeX d p' q' n b))
          rw [abs_mul, abs_of_nonneg (mul_nonneg hμa hμb), abs_mul, abs_of_nonneg hsq_nn]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hsq_nn)
            (mul_nonneg hμa hμb)
          unfold kernQ2
          have hDp : 0 < 1 + ladderX d p' q' n k a * edgeX d p' q' n b := by linarith [hb.2.2.2.2]
          rw [abs_div, abs_of_pos hDp, div_le_iff₀ hDp]
          have hnum : |statT p' q' ^ 2 - 2 * statT p' q' * ladderX d p' q' n k a -
                2 * statT p' q' * edgeX d p' q' n b + ladderX d p' q' n k a ^ 2 +
                edgeX d p' q' n b ^ 2 - 2| ≤
              (statT p' q' ^ 2 - 2) + 4 * (|ladderX d p' q' n k a| + |edgeX d p' q' n b|) +
                ladderX d p' q' n k a ^ 2 + edgeX d p' q' n b ^ 2 := by
            rw [abs_le]
            constructor <;>
              nlinarith only [hb.2.2.1, hb.2.2.2.1, hε', sq_nonneg (ladderX d p' q' n k a),
                sq_nonneg (edgeX d p' q' n b), neg_abs_le (ladderX d p' q' n k a),
                le_abs_self (ladderX d p' q' n k a), neg_abs_le (edgeX d p' q' n b),
                le_abs_self (edgeX d p' q' n b)]
          have hrh_nn : 0 ≤ (statT p' q' ^ 2 - 2) +
              4 * (|ladderX d p' q' n k a| + |edgeX d p' q' n b|) +
              ladderX d p' q' n k a ^ 2 + edgeX d p' q' n b ^ 2 := by positivity
          nlinarith only [hb.2.2.2.2, hnum, hrh_nn]
      _ = 4 * ((statT p' q' ^ 2 - 2) * (ladderMk d p' q' n k 2 * V) +
            4 * ((∑ a, ladderMu d p' q' n k a * |ladderX d p' q' n k a| ^ 3) * V +
              ladderMk d p' q' n k 2 * (∑ b, edgeMu d p' q' n b * |edgeX d p' q' n b| ^ 3)) +
            (ladderMk d p' q' n k 4 * V + ladderMk d p' q' n k 2 * edgeM4 d p' q' n)) := by
          have hrw : ∀ a b, ladderMu d p' q' n k a * edgeMu d p' q' n b *
              (ladderX d p' q' n k a ^ 2 * edgeX d p' q' n b ^ 2 *
                (4 * ((statT p' q' ^ 2 - 2) +
                  4 * (|ladderX d p' q' n k a| + |edgeX d p' q' n b|) +
                  ladderX d p' q' n k a ^ 2 + edgeX d p' q' n b ^ 2))) =
              4 * ((statT p' q' ^ 2 - 2) *
                  ((ladderMu d p' q' n k a * ladderX d p' q' n k a ^ 2) *
                    (edgeMu d p' q' n b * edgeX d p' q' n b ^ 2)) +
                4 * ((ladderMu d p' q' n k a * |ladderX d p' q' n k a| ^ 3) *
                    (edgeMu d p' q' n b * edgeX d p' q' n b ^ 2) +
                  (ladderMu d p' q' n k a * ladderX d p' q' n k a ^ 2) *
                    (edgeMu d p' q' n b * |edgeX d p' q' n b| ^ 3)) +
                ((ladderMu d p' q' n k a * ladderX d p' q' n k a ^ 4) *
                    (edgeMu d p' q' n b * edgeX d p' q' n b ^ 2) +
                  (ladderMu d p' q' n k a * ladderX d p' q' n k a ^ 2) *
                    (edgeMu d p' q' n b * edgeX d p' q' n b ^ 4))) := fun a b => by
            have ha : ladderX d p' q' n k a ^ 2 * |ladderX d p' q' n k a| =
                |ladderX d p' q' n k a| ^ 3 := by rw [← sq_abs]; ring
            have hb : edgeX d p' q' n b ^ 2 * |edgeX d p' q' n b| =
                |edgeX d p' q' n b| ^ 3 := by rw [← sq_abs]; ring
            linear_combination
              16 * ladderMu d p' q' n k a * edgeMu d p' q' n b * edgeX d p' q' n b ^ 2 * ha +
              16 * ladderMu d p' q' n k a * edgeMu d p' q' n b * ladderX d p' q' n k a ^ 2 * hb
          simp only [hrw, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]; rfl
      _ ≤ (8 * (d : ℝ) * (statT p' q' ^ 2 - 2) + 64 * (d : ℝ) * Real.sqrt Rl +
            16 * (d : ℝ) * Rl) * V ^ 2 := by
          have hF_le : edgeM4 d p' q' n ≤ Rl * V :=
            hRn.trans (mul_le_mul_of_nonneg_right hRle hV_nn)
          have hEY3_nn : 0 ≤ ∑ b : DTree d n, edgeMu d p' q' n b * |edgeX d p' q' n b| ^ 3 :=
            Finset.sum_nonneg fun b _ =>
              mul_nonneg (edgeMu_pos (d := d) hp' hq' hpq' n b).le (by positivity)
          have ht1 : (statT p' q' ^ 2 - 2) * (ladderMk d p' q' n k 2 * V) ≤
              2 * (d : ℝ) * (statT p' q' ^ 2 - 2) * V ^ 2 := by
            have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm2 hV_nn) hε'
            linarith [hm, show (statT p' q' ^ 2 - 2) * (2 * (d : ℝ) * V * V) =
              2 * (d : ℝ) * (statT p' q' ^ 2 - 2) * V ^ 2 by ring]
          have ht2 : (∑ a, ladderMu d p' q' n k a * |ladderX d p' q' n k a| ^ 3) * V +
              ladderMk d p' q' n k 2 * (∑ b, edgeMu d p' q' n b * |edgeX d p' q' n b| ^ 3) ≤
              4 * (d : ℝ) * Real.sqrt Rl * V ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_right hEX3 hV_nn
            have h2 := mul_le_mul hm2 hEY3 hEY3_nn (by positivity)
            linarith [h1, h2, show 2 * (d : ℝ) * Real.sqrt Rl * V * V +
              2 * (d : ℝ) * V * (Real.sqrt Rl * V) = 4 * (d : ℝ) * Real.sqrt Rl * V ^ 2 by ring]
          have ht3 : ladderMk d p' q' n k 4 * V + ladderMk d p' q' n k 2 * edgeM4 d p' q' n ≤
              4 * (d : ℝ) * Rl * V ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_right hm4 hV_nn
            have h2 := mul_le_mul hm2 hF_le
              (edgeM4_nonneg (d := d) hp' hq' hpq' n) (by positivity)
            have h3 : Rl * V ^ 2 ≤ 2 * (d : ℝ) * Rl * V ^ 2 := by
              have : (1 : ℝ) ≤ 2 * (d : ℝ) := by linarith
              have hm := mul_le_mul_of_nonneg_right this (mul_nonneg hRl_nn (sq_nonneg V))
              linarith [hm, show (1 : ℝ) * (Rl * V ^ 2) = Rl * V ^ 2 by ring,
                show 2 * (d : ℝ) * (Rl * V ^ 2) = 2 * (d : ℝ) * Rl * V ^ 2 by ring]
            linarith [h1, h2, h3, show Rl * V * V = Rl * V ^ 2 by ring,
              show 2 * (d : ℝ) * V * (Rl * V) = 2 * (d : ℝ) * Rl * V ^ 2 by ring]
          linarith [ht1, ht2, ht3]
  have hsum_abs : |∑ k ∈ Finset.range (d - 1), ladderD d p' q' n k 2| ≤
      (8 * (d : ℝ) ^ 2 * (statT p' q' ^ 2 - 2) + 64 * (d : ℝ) ^ 2 * Real.sqrt Rl +
        16 * (d : ℝ) ^ 2 * Rl) * V ^ 2 := by
    calc |∑ k ∈ Finset.range (d - 1), ladderD d p' q' n k 2|
        ≤ ∑ k ∈ Finset.range (d - 1), |ladderD d p' q' n k 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range (d - 1),
            (8 * (d : ℝ) * (statT p' q' ^ 2 - 2) + 64 * (d : ℝ) * Real.sqrt Rl +
              16 * (d : ℝ) * Rl) * V ^ 2 := Finset.sum_le_sum hD2k
      _ = ((d : ℝ) - 1) * ((8 * (d : ℝ) * (statT p' q' ^ 2 - 2) + 64 * (d : ℝ) * Real.sqrt Rl +
            16 * (d : ℝ) * Rl) * V ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hdm1_c]
      _ ≤ (8 * (d : ℝ) ^ 2 * (statT p' q' ^ 2 - 2) + 64 * (d : ℝ) ^ 2 * Real.sqrt Rl +
            16 * (d : ℝ) ^ 2 * Rl) * V ^ 2 := by
          have hnn : 0 ≤ (8 * (d : ℝ) * (statT p' q' ^ 2 - 2) + 64 * (d : ℝ) * Real.sqrt Rl +
              16 * (d : ℝ) * Rl) * V ^ 2 := by positivity
          have hm := mul_le_mul_of_nonneg_right (show (d : ℝ) - 1 ≤ (d : ℝ) by linarith) hnn
          linarith [hm, show (d : ℝ) * ((8 * (d : ℝ) * (statT p' q' ^ 2 - 2) +
              64 * (d : ℝ) * Real.sqrt Rl + 16 * (d : ℝ) * Rl) * V ^ 2) =
            (8 * (d : ℝ) ^ 2 * (statT p' q' ^ 2 - 2) + 64 * (d : ℝ) ^ 2 * Real.sqrt Rl +
              16 * (d : ℝ) ^ 2 * Rl) * V ^ 2 by ring]
  calc |-(1 - (d : ℝ) * (1 - p' - q') ^ 2) +
          (1 - p' - q') ^ 2 * (∑ k ∈ Finset.range (d - 1), ladderD d p' q' n k 2) / V|
      ≤ |1 - (d : ℝ) * (1 - p' - q') ^ 2| +
          (1 - p' - q') ^ 2 * |∑ k ∈ Finset.range (d - 1), ladderD d p' q' n k 2| / V := by
        have h := abs_add_le (-(1 - (d : ℝ) * (1 - p' - q') ^ 2))
          ((1 - p' - q') ^ 2 * (∑ k ∈ Finset.range (d - 1), ladderD d p' q' n k 2) / V)
        rw [abs_neg, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (1 - p' - q')),
          abs_of_pos hVpos] at h
        exact h
    _ ≤ |1 - (d : ℝ) * (1 - p' - q') ^ 2| +
          |∑ k ∈ Finset.range (d - 1), ladderD d p' q' n k 2| / V := by
        have h1 : (1 - p' - q') ^ 2 * |∑ k ∈ Finset.range (d - 1), ladderD d p' q' n k 2| ≤
            |∑ k ∈ Finset.range (d - 1), ladderD d p' q' n k 2| :=
          mul_le_of_le_one_left (abs_nonneg _) hθ2_le1
        linarith [div_le_div_of_nonneg_right h1 hVpos.le]
    _ ≤ _ := by
        have hdiv := div_le_div_of_nonneg_right hsum_abs hVpos.le
        have hcancel : (8 * (d : ℝ) ^ 2 * (statT p' q' ^ 2 - 2) +
            64 * (d : ℝ) ^ 2 * Real.sqrt Rl + 16 * (d : ℝ) ^ 2 * Rl) * V ^ 2 / V =
            (8 * (d : ℝ) ^ 2 * (statT p' q' ^ 2 - 2) + 64 * (d : ℝ) ^ 2 * Real.sqrt Rl +
              16 * (d : ℝ) ^ 2 * Rl) * V := by field_simp [hVpos.ne']
        rw [hcancel] at hdiv; linarith

set_option maxHeartbeats 800000 in
-- Fixed-(p, q) lower-barrier estimability lemma extracted for fast kernel checking.
/-- Fixed-`(p, q)` lower-barrier estimability lemma extracted from
`pCritD_tricritical_lower_asymptotic_all_d` so the kernel checks the asymptotic proof swiftly. -/
private lemma lower_estimable_at_q_all_d {d : ℕ} (hd : 2 ≤ d) {k_cool : ℕ}
    {p q C2 C3 C4 η R_max E_top E_min E_max δ_A R_lad α3 cF β4 E3 E4 Aeff : ℝ}
    (hC2 : 1 ≤ C2) (hC3 : 1 ≤ C3) (hC4 : 1 ≤ C4)
    (hK : ∀ t x y : ℝ, 0 ≤ t → t ≤ 2 → |x| ≤ 2 → |y| ≤ 2 → (1 / 4 : ℝ) ≤ 1 + x * y →
      |kernQ2 t x y| ≤ C2 ∧ |kernQ3 t x y - 6 * t| ≤ C3 * (|x| + |y|) ∧
      |kernQ4 t x y - 6| ≤ C4 * (|x| + |y|))
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hqp : q ≤ p) (h4q : p ≤ 4 * q) (hθ34 : 1 - p - q ≤ 3 / 4) (hθ_pos : 0 < 1 - p - q)
    (hks_hi : (d : ℝ) * (1 - p - q) ^ 2 ≤ 1)
    (hdθ2_lo : (15 / 16 : ℝ) ≤ (d : ℝ) * (1 - p - q) ^ 2)
    (hθ2_top : E_top < (1 - p - q) ^ 2)
    (h1m3 : 0 < 1 - (d : ℝ) * (1 - p - q) ^ 3)
    (h1m4 : 0 < 1 - (d : ℝ) * (1 - p - q) ^ 4)
    (hε_pos : 0 ≤ statT p q ^ 2 - 2) (hε_lt : statT p q ^ 2 - 2 ≤ 1 / 4)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 8)
    (hRmax_pos : 0 < R_max) (hRmax_half : R_max ≤ 1 / 2)
    (hEmin_pos : 0 < E_min) (hEmin_le : E_min ≤ E_max) (hEmax_top : E_max < E_top)
    (hEtop_le : E_top ≤ 1 / (32 * (d : ℝ) ^ 2 * C2))
    (hcool_sep : E_max < (7 / 8 : ℝ) ^ k_cool * (1 - p - q) ^ 2 * E_top)
    (hcool_R : 4 * (5 / 8 : ℝ) ^ k_cool +
      (8 / 3 : ℝ) * ((8 / 7 : ℝ) * (2 * (d : ℝ) * (6 + 4 * C4))) * E_top ≤ R_max)
    (hstay_R : (5 / 8 : ℝ) * R_max +
      ((8 / 7 : ℝ) * (2 * (d : ℝ) * (6 + 4 * C4))) * E_max ≤ R_max)
    (hRlad_eq : R_lad = 2 * (d : ℝ) * R_max + 2 * (d : ℝ) ^ 2 * (6 + 4 * C4) * E_max)
    (hα3_eq : α3 = -(2 * statT p q * ((d : ℝ) - 1) * ((d : ℝ) * (1 - p - q) ^ 2)) /
      (1 - (d : ℝ) * (1 - p - q) ^ 3))
    (hcF_eq : cF = (1 - 2 * η - (statT p q ^ 2 - 2) / 2) * ((d : ℝ) - 1) *
        ((d : ℝ) * (1 - p - q) ^ 2) -
      ((d : ℝ) - 1) * (1 - p - q) ^ 2 * (100 + 10 / η) * R_lad)
    (hβ4_eq : β4 = cF / (1 - (d : ℝ) * (1 - p - q) ^ 4))
    (hE3_eq : E3 = 24 * (d : ℝ) ^ 2 * C2 * E_max + 4 * (d : ℝ) * C3 * Real.sqrt R_lad)
    (hE4_eq : E4 = 12 * (d : ℝ) ^ 2 * C2 * E_max + 4 * (d : ℝ) * C4 * Real.sqrt R_lad)
    (hAeff_eq : Aeff =
      (3 * ((d : ℝ) - 1) * ((d : ℝ) - 2) * ((d : ℝ) * (1 - p - q) ^ 2) *
          ((2 * statT p q ^ 2 - (1 - 2 * η - (statT p q ^ 2 - 2) / 2)) / 3) -
        α3 * (3 * statT p q * (d : ℝ) * ((d : ℝ) - 1) * (1 - p - q) ^ 3) -
        β4 * (3 * (d : ℝ) * ((d : ℝ) - 1) * (1 - p - q) ^ 4)) +
      (2 * (d : ℝ) ^ 3 * C2 * (statT p q ^ 2 - 2) +
        6 * (d : ℝ) ^ 3 * (E3 + E4 + 2 * C2 * Real.sqrt R_lad + 4 * C2 * R_max) +
        (|α3| * E3 + |β4| * E4) * (d : ℝ)))
    (hcF_pos : 0 ≤ cF)
    (hEmin_eq : E_min * Real.exp ((2 * |α3| + |β4|) * (R_max + 2) * E_max) =
      ((d : ℝ) * (1 - p - q) ^ 2 - 2 * (d : ℝ) ^ 2 * C2 * E_max) * E_max)
    (hQmin : 0 ≤ -(1 - (d : ℝ) * (1 - p - q) ^ 2) +
      (((d : ℝ) - 1) / 2) * ((d : ℝ) * (1 - p - q) ^ 2) * (statT p q ^ 2 - 2) * E_min -
      (Aeff + δ_A) * E_min ^ 2)
    (hQmax : 0 ≤ -(1 - (d : ℝ) * (1 - p - q) ^ 2) +
      (((d : ℝ) - 1) / 2) * ((d : ℝ) * (1 - p - q) ^ 2) * (statT p q ^ 2 - 2) * E_max -
      (Aeff + δ_A) * E_max ^ 2)
    (hsq_small :
      2 * ((1 - (d : ℝ) * (1 - p - q) ^ 2) / E_min) ^ 2 +
      2 * (8 * (d : ℝ) ^ 2 * (statT p q ^ 2 - 2) +
        64 * (d : ℝ) ^ 2 * Real.sqrt R_lad + 16 * (d : ℝ) ^ 2 * R_lad) ^ 2 ≤ δ_A)
    (hA_nn : 0 ≤ Aeff + δ_A) :
    EstimableD d p q := by
  have hd_pos : 0 < d := by omega
  have hd_r : (0 : ℝ) < d := by exact_mod_cast hd_pos
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hC2_pos : 0 < C2 := by linarith
  have hEmax_pos : 0 < E_max := lt_of_lt_of_le hEmin_pos hEmin_le
  set θ : ℝ := 1 - p - q
  set t : ℝ := statT p q
  set ε : ℝ := t ^ 2 - 2
  set Δ : ℝ := 1 - (d : ℝ) * θ ^ 2
  set C4_abs : ℝ := 6 + 4 * C4
  have hC4abs_pos : 0 < C4_abs := by dsimp [C4_abs]; linarith
  set C_R : ℝ := (8 / 7 : ℝ) * (2 * (d : ℝ) * C4_abs)
  have hCR_pos : 0 < C_R := by dsimp [C_R]; positivity
  have h2d2C2_top : 2 * (d : ℝ) ^ 2 * C2 * E_top ≤ 1 / 16 := by
    have hb := mul_le_mul_of_nonneg_left hEtop_le (show 0 ≤ 2 * (d : ℝ) ^ 2 * C2 by positivity)
    have hc : 2 * (d : ℝ) ^ 2 * C2 * (1 / (32 * (d : ℝ) ^ 2 * C2)) = 1 / 16 := by
      field_simp [hd_r.ne', hC2_pos.ne']; ring
    linarith
  have hV_small_top : 2 * (d : ℝ) * C2 * E_top ≤ 1 := by
    have h2 : 2 * (d : ℝ) * C2 * (1 / (32 * (d : ℝ) ^ 2 * C2)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      have h1 : 2 * (d : ℝ) ≤ 32 * (d : ℝ) ^ 2 := by nlinarith only [hd2]
      exact mul_le_mul_of_nonneg_right h1 hC2_pos.le
    exact (mul_le_mul_of_nonneg_left hEtop_le (by positivity)).trans h2
  have hslow : ∀ n, edgeM2 d p q n ≤ E_top →
      (7 / 8 : ℝ) * edgeM2 d p q n ≤ edgeM2 d p q (n + 1) := by
    intro n hVn
    have hEst := ladder_moment_estimates_all_d hd hp0 hq0 hpq hqp h4q hθ34
      hC2 hC3 hC4 (by norm_num : (0 : ℝ) ≤ 4) hK n
      ((mul_le_mul_of_nonneg_left hVn (by positivity)).trans hV_small_top)
      (by
        unfold edgeM4 edgeM2 edgePhiX; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun s _ => ?_
        have hxb := (tricritical_box_bounds (d := d) hp0 hq0 hpq hqp h4q hθ34 n 0 s s).2.1
        have hx2 : edgeX d p q n s ^ 2 ≤ 4 := by
          rw [← sq_abs]; nlinarith only [hxb, abs_nonneg (edgeX d p q n s)]
        have hμ := (edgeMu_pos (d := d) hp0 hq0 hpq n s).le
        have hx4 : edgeX d p q n s ^ 4 ≤ 4 * edgeX d p q n s ^ 2 := by
          nlinarith only [hx2, sq_nonneg (edgeX d p q n s)]
        dsimp only; linarith [mul_le_mul_of_nonneg_left hx4 hμ])
    have hV_nn := edgeM2_nonneg (d := d) hp0 hq0 hpq n
    have hdm1_c : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := Nat.cast_sub (by omega)
    have hMk_lo : ((d : ℝ) - 2 * (d : ℝ) ^ 2 * C2 * edgeM2 d p q n) * edgeM2 d p q n ≤
        ladderMk d p q n (d - 1) 2 := by
      have h1 := (abs_le.mp (hEst.1 (d - 1) (by omega)).1).1
      rw [hdm1_c] at h1; linarith
    have hM2_succ : edgeM2 d p q (n + 1) = θ ^ 2 * ladderMk d p q n (d - 1) 2 :=
      edgePhiX_succ_eq_ladderMk_general hd_pos hp0 hq0 hpq n 2
    rw [hM2_succ]
    have h1 := mul_le_mul_of_nonneg_left hMk_lo (sq_nonneg θ)
    have hθ2_le1 : θ ^ 2 ≤ 1 := pow_le_one₀ hθ_pos.le (by linarith)
    have h2 : 2 * (d : ℝ) ^ 2 * C2 * edgeM2 d p q n ≤ 1 / 16 :=
      (mul_le_mul_of_nonneg_left hVn (by positivity)).trans h2d2C2_top
    have h3 : θ ^ 2 * (2 * (d : ℝ) ^ 2 * C2 * edgeM2 d p q n) ≤ 1 / 16 :=
      (mul_le_of_le_one_left (by positivity) hθ2_le1).trans h2
    have h4 : (7 / 8 : ℝ) ≤ (d : ℝ) * θ ^ 2 - θ ^ 2 * (2 * (d : ℝ) ^ 2 * C2 * edgeM2 d p q n) := by
      linarith [hdθ2_lo, h3]
    have h5 := mul_le_mul_of_nonneg_right h4 hV_nn
    linarith [h1, h5,
      show θ ^ 2 * (((d : ℝ) - 2 * (d : ℝ) ^ 2 * C2 * edgeM2 d p q n) * edgeM2 d p q n) =
        ((d : ℝ) * θ ^ 2 - θ ^ 2 * (2 * (d : ℝ) ^ 2 * C2 * edgeM2 d p q n)) *
          edgeM2 d p q n by ring]
  have hkurt : ∀ n, 0 < edgeM2 d p q n → edgeM2 d p q n ≤ E_top →
      edgeM4 d p q (n + 1) / edgeM2 d p q (n + 1) ≤
        (5 / 8 : ℝ) * (edgeM4 d p q n / edgeM2 d p q n) + C_R * edgeM2 d p q n := by
    intro n hVp hVn
    have hEst := ladder_moment_estimates_all_d hd hp0 hq0 hpq hqp h4q hθ34
      hC2 hC3 hC4 (div_nonneg (edgeM4_nonneg (d := d) hp0 hq0 hpq n) hVp.le) hK n
      ((mul_le_mul_of_nonneg_left hVn (by positivity)).trans hV_small_top)
      (by rw [div_mul_cancel₀ _ hVp.ne'])
    have hdm1_c : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := Nat.cast_sub (by omega)
    have hF_succ : edgeM4 d p q (n + 1) = θ ^ 4 * ladderMk d p q n (d - 1) 4 :=
      edgePhiX_succ_eq_ladderMk_general hd_pos hp0 hq0 hpq n 4
    have hD4_le : ladderMk d p q n (d - 1) 4 ≤
        (d : ℝ) * edgeM4 d p q n + 2 * (d : ℝ) ^ 2 * C4_abs * edgeM2 d p q n ^ 2 := by
      rw [ladderMk_eq_telescope d p q n 4 (d - 1), hdm1_c]
      change ((d : ℝ) - 1 + 1) * edgeM4 d p q n +
        ∑ i ∈ Finset.range (d - 1), ladderD d p q n i 4 ≤ _
      have hsum : ∑ i ∈ Finset.range (d - 1), ladderD d p q n i 4 ≤
          2 * (d : ℝ) ^ 2 * C4_abs * edgeM2 d p q n ^ 2 := by
        calc ∑ i ∈ Finset.range (d - 1), ladderD d p q n i 4
            ≤ ∑ _i ∈ Finset.range (d - 1), 2 * (d : ℝ) * C4_abs * edgeM2 d p q n ^ 2 := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hi_lt : i < d := by have := Finset.mem_range.mp hi; omega
              rw [ladderD_eq_sum_k4 hp0 hq0 hpq n i]
              calc _ ≤ ∑ a, ∑ b, C4_abs *
                    (ladderMu d p q n i a * ladderX d p q n i a ^ 2) *
                    (edgeMu d p q n b * edgeX d p q n b ^ 2) := by
                    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
                    have hb := tricritical_box_bounds (d := d) hp0 hq0 hpq hqp h4q hθ34 n i a b
                    have hk4 := (hK (statT p q) _ _ hb.2.2.1 hb.2.2.2.1
                      hb.1 hb.2.1 hb.2.2.2.2).2.2
                    have hq4 : kernQ4 (statT p q) (ladderX d p q n i a) (edgeX d p q n b) ≤
                        C4_abs := by
                      dsimp [C4_abs]; nlinarith only [(abs_le.mp hk4).2, hb.1, hb.2.1, hC4]
                    have hwt : 0 ≤ ladderMu d p q n i a * edgeMu d p q n b *
                        (ladderX d p q n i a ^ 2 * edgeX d p q n b ^ 2) :=
                      mul_nonneg (mul_nonneg (ladderMu_pos (d := d) hp0 hq0 hpq n i a).le
                        (edgeMu_pos (d := d) hp0 hq0 hpq n b).le) (by positivity)
                    linarith [mul_le_mul_of_nonneg_left hq4 hwt]
                _ = C4_abs * ladderMk d p q n i 2 * edgeM2 d p q n := by
                    have hrw : ∀ a b, C4_abs *
                        (ladderMu d p q n i a * ladderX d p q n i a ^ 2) *
                        (edgeMu d p q n b * edgeX d p q n b ^ 2) =
                        C4_abs * ((ladderMu d p q n i a * ladderX d p q n i a ^ 2) *
                          (edgeMu d p q n b * edgeX d p q n b ^ 2)) := fun _ _ => by ring
                    simp_rw [hrw, ← Finset.mul_sum, ← Finset.sum_mul]
                    change C4_abs * (ladderMk d p q n i 2 * edgeM2 d p q n) = _; ring
                _ ≤ 2 * (d : ℝ) * C4_abs * edgeM2 d p q n ^ 2 := by
                  have hm2 := (hEst.1 i hi_lt).2.1
                  have h1 := mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hm2 hC4abs_pos.le) hVp.le
                  linarith [h1, show C4_abs * (2 * (d : ℝ) * edgeM2 d p q n) * edgeM2 d p q n =
                    2 * (d : ℝ) * C4_abs * edgeM2 d p q n ^ 2 by ring]
          _ = ((d : ℝ) - 1) * (2 * (d : ℝ) * C4_abs * edgeM2 d p q n ^ 2) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hdm1_c]
          _ ≤ 2 * (d : ℝ) ^ 2 * C4_abs * edgeM2 d p q n ^ 2 := by
              have hnn : 0 ≤ 2 * (d : ℝ) * C4_abs * edgeM2 d p q n ^ 2 := by positivity
              have hm := mul_le_mul_of_nonneg_right (show (d : ℝ) - 1 ≤ (d : ℝ) by linarith) hnn
              linarith [hm, show (d : ℝ) * (2 * (d : ℝ) * C4_abs * edgeM2 d p q n ^ 2) =
                2 * (d : ℝ) ^ 2 * C4_abs * edgeM2 d p q n ^ 2 by ring]
      linarith
    have hV1_ge := hslow n hVn
    have hV1_pos : 0 < edgeM2 d p q (n + 1) := by linarith
    have hdθ4_le : (d : ℝ) * θ ^ 4 ≤ 1 / 2 := by
      have h1 : θ ^ 2 ≤ 1 / (d : ℝ) := by rw [le_div_iff₀ hd_r]; linarith
      have h2 : (d : ℝ) * θ ^ 4 = ((d : ℝ) * θ ^ 2) * θ ^ 2 := by ring
      have h3 : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd2
      rw [h2]; nlinarith only [hks_hi, h1, h3, sq_nonneg θ, hd_r]
    have hθ4_le : θ ^ 4 ≤ 1 / (d : ℝ) := by
      have h1 : θ ^ 2 ≤ 1 / (d : ℝ) := by rw [le_div_iff₀ hd_r]; linarith
      have h2 : θ ^ 2 ≤ 1 := by
        have : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one hd_r]; linarith
        linarith
      nlinarith only [h1, h2, sq_nonneg θ]
    rw [hF_succ, div_le_iff₀ hV1_pos]
    have hF_nn := edgeM4_nonneg (d := d) hp0 hq0 hpq n
    have hstep1 := mul_le_mul_of_nonneg_left hD4_le (pow_nonneg hθ_pos.le 4)
    have hterm1 : (d : ℝ) * θ ^ 4 * edgeM4 d p q n ≤
        (5 / 8 : ℝ) * (edgeM4 d p q n / edgeM2 d p q n) * edgeM2 d p q (n + 1) := by
      have h1 : (d : ℝ) * θ ^ 4 * edgeM4 d p q n ≤
          (5 / 8 : ℝ) * ((7 / 8 : ℝ) * edgeM2 d p q n) * (edgeM4 d p q n / edgeM2 d p q n) := by
        have hmul : (5 / 8 : ℝ) * ((7 / 8 : ℝ) * edgeM2 d p q n) *
            (edgeM4 d p q n / edgeM2 d p q n) = (35 / 64 : ℝ) * edgeM4 d p q n := by
          field_simp [hVp.ne']; ring
        rw [hmul]; nlinarith only [hdθ4_le, hF_nn]
      have h2 : (5 / 8 : ℝ) * ((7 / 8 : ℝ) * edgeM2 d p q n) * (edgeM4 d p q n / edgeM2 d p q n) ≤
          (5 / 8 : ℝ) * edgeM2 d p q (n + 1) * (edgeM4 d p q n / edgeM2 d p q n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV1_ge (by norm_num))
          (div_nonneg hF_nn hVp.le)
      linarith
    have hterm2 : θ ^ 4 * (2 * (d : ℝ) ^ 2 * C4_abs * edgeM2 d p q n ^ 2) ≤
        C_R * edgeM2 d p q n * edgeM2 d p q (n + 1) := by
      have h1 : θ ^ 4 * (2 * (d : ℝ) ^ 2 * C4_abs) ≤ 2 * (d : ℝ) * C4_abs := by
        have hm := mul_le_mul_of_nonneg_right hθ4_le
          (show 0 ≤ 2 * (d : ℝ) ^ 2 * C4_abs by positivity)
        have heq : 1 / (d : ℝ) * (2 * (d : ℝ) ^ 2 * C4_abs) = 2 * (d : ℝ) * C4_abs := by
          field_simp [hd_r.ne']
        linarith
      have h2 : 2 * (d : ℝ) * C4_abs * edgeM2 d p q n ^ 2 =
          C_R * edgeM2 d p q n * ((7 / 8 : ℝ) * edgeM2 d p q n) := by dsimp [C_R]; ring
      have h3 := mul_le_mul_of_nonneg_left hV1_ge (show 0 ≤ C_R * edgeM2 d p q n by positivity)
      have h4 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (edgeM2 d p q n))
      linarith [h2, h3, h4, show θ ^ 4 * (2 * (d : ℝ) ^ 2 * C4_abs * edgeM2 d p q n ^ 2) =
        θ ^ 4 * (2 * (d : ℝ) ^ 2 * C4_abs) * edgeM2 d p q n ^ 2 by ring]
    linarith [hstep1, hterm1, hterm2,
      show θ ^ 4 * ((d : ℝ) * edgeM4 d p q n + 2 * (d : ℝ) ^ 2 * C4_abs * edgeM2 d p q n ^ 2) =
        (d : ℝ) * θ ^ 4 * edgeM4 d p q n +
          θ ^ 4 * (2 * (d : ℝ) ^ 2 * C4_abs * edgeM2 d p q n ^ 2) by ring]
  exact estimableD_of_lower_barrier_all_d (k_cool := k_cool) hd (α3 := α3) (β4 := β4)
    (E_min := E_min) (E_max := E_max) (E_top := E_top) (R_max := R_max) (C_R := C_R)
    hp0 hq0 hpq hqp h4q hθ34 hEmin_pos hEmin_le hEmax_top hθ2_top
    hRmax_pos hCR_pos.le hslow hkurt hcool_sep hcool_R hstay_R
    (fun n hVn_gt hVn_top _ => by
      refine ⟨?_, fun m hVm hRm => ?_⟩
      · have hEst := ladder_moment_estimates_all_d hd hp0 hq0 hpq hqp h4q hθ34
          hC2 hC3 hC4 (by norm_num : (0 : ℝ) ≤ 4) hK n
          ((mul_le_mul_of_nonneg_left hVn_top (by positivity)).trans hV_small_top) (by
            unfold edgeM4 edgeM2 edgePhiX; rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun s _ => ?_
            have hxb := (tricritical_box_bounds (d := d) hp0 hq0 hpq hqp h4q hθ34 n 0 s s).2.1
            have hx2 : edgeX d p q n s ^ 2 ≤ 4 := by
              rw [← sq_abs]; nlinarith only [hxb, abs_nonneg (edgeX d p q n s)]
            have hμ := (edgeMu_pos (d := d) hp0 hq0 hpq n s).le
            have hx4 : edgeX d p q n s ^ 4 ≤ 4 * edgeX d p q n s ^ 2 := by
              nlinarith only [hx2, sq_nonneg (edgeX d p q n s)]
            dsimp only; linarith [mul_le_mul_of_nonneg_left hx4 hμ])
        have hdm1_c : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := Nat.cast_sub (by omega)
        have hMk_lo : ((d : ℝ) - 2 * (d : ℝ) ^ 2 * C2 * edgeM2 d p q n) * edgeM2 d p q n ≤
            ladderMk d p q n (d - 1) 2 := by
          have h1 := (abs_le.mp (hEst.1 (d - 1) (by omega)).1).1
          rw [hdm1_c] at h1; linarith
        have hM2_succ : edgeM2 d p q (n + 1) = θ ^ 2 * ladderMk d p q n (d - 1) 2 :=
          edgePhiX_succ_eq_ladderMk_general hd_pos hp0 hq0 hpq n 2
        have hinc : ((d : ℝ) * θ ^ 2 - 2 * (d : ℝ) ^ 2 * C2 * E_max) * E_max ≤
            θ ^ 2 * (((d : ℝ) - 2 * (d : ℝ) ^ 2 * C2 * edgeM2 d p q n) * edgeM2 d p q n) := by
          have hθ2_le1 : θ ^ 2 ≤ 1 := pow_le_one₀ hθ_pos.le (by linarith)
          have h1 : ((d : ℝ) * θ ^ 2 - 2 * (d : ℝ) ^ 2 * C2 * edgeM2 d p q n) * edgeM2 d p q n ≤
              θ ^ 2 * (((d : ℝ) - 2 * (d : ℝ) ^ 2 * C2 * edgeM2 d p q n) * edgeM2 d p q n) := by
            have hnn : 0 ≤ 2 * (d : ℝ) ^ 2 * C2 * edgeM2 d p q n ^ 2 := by positivity
            have hm := mul_le_mul_of_nonneg_right hθ2_le1 hnn
            linarith [hm,
              show ((d : ℝ) * θ ^ 2 - 2 * (d : ℝ) ^ 2 * C2 * edgeM2 d p q n) * edgeM2 d p q n =
                (d : ℝ) * θ ^ 2 * edgeM2 d p q n -
                  1 * (2 * (d : ℝ) ^ 2 * C2 * edgeM2 d p q n ^ 2) by ring,
              show θ ^ 2 * (((d : ℝ) - 2 * (d : ℝ) ^ 2 * C2 * edgeM2 d p q n) * edgeM2 d p q n) =
                (d : ℝ) * θ ^ 2 * edgeM2 d p q n -
                  θ ^ 2 * (2 * (d : ℝ) ^ 2 * C2 * edgeM2 d p q n ^ 2) by ring]
          have hdiff : ((d : ℝ) * θ ^ 2 - 2 * (d : ℝ) ^ 2 * C2 * edgeM2 d p q n) *
                edgeM2 d p q n -
              ((d : ℝ) * θ ^ 2 - 2 * (d : ℝ) ^ 2 * C2 * E_max) * E_max =
              (edgeM2 d p q n - E_max) *
                ((d : ℝ) * θ ^ 2 - 2 * (d : ℝ) ^ 2 * C2 * (edgeM2 d p q n + E_max)) := by ring
          have hder : 0 ≤ (d : ℝ) * θ ^ 2 - 2 * (d : ℝ) ^ 2 * C2 * (edgeM2 d p q n + E_max) := by
            have ha := (mul_le_mul_of_nonneg_left hVn_top (by positivity)).trans h2d2C2_top
            have hb := (mul_le_mul_of_nonneg_left hEmax_top.le (by positivity)).trans h2d2C2_top
            linarith [hdθ2_lo, ha, hb]
          have hmono : 0 ≤ (edgeM2 d p q n - E_max) *
              ((d : ℝ) * θ ^ 2 - 2 * (d : ℝ) ^ 2 * C2 * (edgeM2 d p q n + E_max)) :=
            mul_nonneg (by linarith) hder
          linarith
        rw [hM2_succ]
        have hmul := mul_le_mul_of_nonneg_left hMk_lo (sq_nonneg θ)
        linarith [hEmin_eq, hinc, hmul]
      · have hVm_nn := edgeM2_nonneg (d := d) hp0 hq0 hpq m
        have hFm_nn := edgeM4_nonneg (d := d) hp0 hq0 hpq m
        have hS_le : |edgeM3 d p q m| ≤ (R_max + 2) * edgeM2 d p q m := by
          have h1 := edgeM3_sq_le_M2_mul_M4 (d := d) hp0 hq0 hpq m
          have hR1 : R_max ≤ (R_max + 2) ^ 2 := by nlinarith only [hRmax_pos]
          have hsq : edgeM3 d p q m ^ 2 ≤ ((R_max + 2) * edgeM2 d p q m) ^ 2 := by
            nlinarith only [h1, hRm, hR1, sq_nonneg (edgeM2 d p q m), hVm_nn]
          rw [← sq_abs] at hsq
          nlinarith only [hsq, abs_nonneg (edgeM3 d p q m),
            show 0 ≤ (R_max + 2) * edgeM2 d p q m by positivity]
        have hF_le : |edgeM4 d p q m| ≤ (1 / 2 : ℝ) * (R_max + 2) * edgeM2 d p q m := by
          rw [abs_of_nonneg hFm_nn]; nlinarith only [hRm, hRmax_half, hVm_nn]
        calc |α3 * edgeM3 d p q m + β4 * edgeM4 d p q m|
            ≤ |α3| * |edgeM3 d p q m| + |β4| * |edgeM4 d p q m| :=
              (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
          _ ≤ |α3| * ((R_max + 2) * E_max) + |β4| * ((1 / 2 : ℝ) * (R_max + 2) * E_max) :=
              add_le_add
                (mul_le_mul_of_nonneg_left
                  (hS_le.trans (mul_le_mul_of_nonneg_left hVm (by linarith))) (abs_nonneg _))
                (mul_le_mul_of_nonneg_left
                  (hF_le.trans (mul_le_mul_of_nonneg_left hVm (by linarith))) (abs_nonneg _))
          _ = (1 / 2 : ℝ) * (2 * |α3| + |β4|) * (R_max + 2) * E_max := by ring)
    (fun n hVn_min hVn_max hRn => by
      have hVn_pos : 0 < edgeM2 d p q n := lt_of_lt_of_le hEmin_pos hVn_min
      have hX_half : -(1 / 2 : ℝ) ≤ (edgeM2 d p q (n + 1) - edgeM2 d p q n) / edgeM2 d p q n := by
        rw [le_div_iff₀ hVn_pos]; linarith [hslow n (hVn_max.trans hEmax_top.le)]
      have hstep := lower_lyap_step_all_d hd hp0 hq0 hpq hqp h4q hθ34
        hθ_pos hks_hi hε_pos hε_lt hη_pos hη_le hRmax_pos.le hEmax_pos hC2 hC3 hC4 hK n
        hVn_pos hVn_max hRn
        ((mul_le_mul_of_nonneg_left hEmax_top.le (by positivity)).trans hV_small_top)
        hX_half (by rw [← hRlad_eq, ← hcF_eq]; exact hcF_pos) h1m3 h1m4
      have hX_sq : ((edgeM2 d p q (n + 1) - edgeM2 d p q n) / edgeM2 d p q n) ^ 2 ≤
          δ_A * edgeM2 d p q n ^ 2 := by
        have hsh := d2_sharp_bound_all_d hd hC2 hC3 hC4 hRmax_pos hK hp0 hq0 hpq hqp h4q hθ34
          hε_pos n
          ((mul_le_mul_of_nonneg_left (hVn_max.trans hEmax_top.le) (by positivity)).trans
            hV_small_top) hRn
        have hRl_le : 2 * (d : ℝ) * R_max + 2 * (d : ℝ) ^ 2 * C4_abs * edgeM2 d p q n ≤ R_lad := by
          rw [hRlad_eq]
          have hm := mul_le_mul_of_nonneg_left hVn_max
            (show 0 ≤ 2 * (d : ℝ) ^ 2 * C4_abs by positivity)
          dsimp [C4_abs] at hm ⊢; linarith
        have hΔ_nn : 0 ≤ Δ := by dsimp [Δ]; linarith
        have habs_le : |(edgeM2 d p q (n + 1) - edgeM2 d p q n) / edgeM2 d p q n| ≤
            (Δ / E_min + (8 * (d : ℝ) ^ 2 * ε + 64 * (d : ℝ) ^ 2 * Real.sqrt R_lad +
              16 * (d : ℝ) ^ 2 * R_lad)) * edgeM2 d p q n := by
          have h1 : |1 - (d : ℝ) * (1 - p - q) ^ 2| ≤ (Δ / E_min) * edgeM2 d p q n := by
            change |Δ| ≤ _
            rw [abs_of_nonneg hΔ_nn, div_mul_eq_mul_div, le_div_iff₀ hEmin_pos]
            exact mul_le_mul_of_nonneg_left hVn_min hΔ_nn
          have h2 := Real.sqrt_le_sqrt hRl_le
          have h3 : (8 * (d : ℝ) ^ 2 * ε +
              64 * (d : ℝ) ^ 2 * Real.sqrt (2 * (d : ℝ) * R_max +
                2 * (d : ℝ) ^ 2 * C4_abs * edgeM2 d p q n) +
              16 * (d : ℝ) ^ 2 * (2 * (d : ℝ) * R_max +
                2 * (d : ℝ) ^ 2 * C4_abs * edgeM2 d p q n)) * edgeM2 d p q n ≤
              (8 * (d : ℝ) ^ 2 * ε + 64 * (d : ℝ) ^ 2 * Real.sqrt R_lad +
                16 * (d : ℝ) ^ 2 * R_lad) * edgeM2 d p q n :=
            mul_le_mul_of_nonneg_right (by nlinarith only [h2, hRl_le, hd_r]) hVn_pos.le
          dsimp [ε, t] at h3 ⊢; linarith
        have hsq1 : ((edgeM2 d p q (n + 1) - edgeM2 d p q n) / edgeM2 d p q n) ^ 2 ≤
            (Δ / E_min + (8 * (d : ℝ) ^ 2 * ε + 64 * (d : ℝ) ^ 2 * Real.sqrt R_lad +
              16 * (d : ℝ) ^ 2 * R_lad)) ^ 2 * edgeM2 d p q n ^ 2 := by
          rw [← sq_abs, ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
        have h2ab : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by
          nlinarith only [sq_nonneg (a - b)]
        exact hsq1.trans (mul_le_mul_of_nonneg_right
          ((h2ab _ _).trans hsq_small) (sq_nonneg _))
      have hQ_V : 0 ≤ -Δ + (((d : ℝ) - 1) / 2) * ((d : ℝ) * θ ^ 2) * ε * edgeM2 d p q n -
          (Aeff + δ_A) * edgeM2 d p q n ^ 2 := by
        rcases eq_or_lt_of_le hEmin_le with hEq | hLt
        · have : edgeM2 d p q n = E_min := by linarith
          rw [this]; exact hQmin
        · set w := (edgeM2 d p q n - E_min) / (E_max - E_min)
          have hw0 : 0 ≤ w := div_nonneg (by linarith) (by linarith)
          have hw1 : w ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          have hV_eq : edgeM2 d p q n = (1 - w) * E_min + w * E_max := by
            dsimp [w]; field_simp [(show E_max - E_min ≠ 0 by linarith)]; ring
          have hconv : ((1 - w) * E_min + w * E_max) ^ 2 ≤
              (1 - w) * E_min ^ 2 + w * E_max ^ 2 := by
            have hdif : (1 - w) * E_min ^ 2 + w * E_max ^ 2 -
                ((1 - w) * E_min + w * E_max) ^ 2 = w * (1 - w) * (E_max - E_min) ^ 2 := by ring
            have hnn : 0 ≤ w * (1 - w) * (E_max - E_min) ^ 2 :=
              mul_nonneg (mul_nonneg hw0 (by linarith)) (sq_nonneg _)
            linarith
          rw [hV_eq]
          have hlin := add_nonneg
            (mul_nonneg (show 0 ≤ 1 - w by linarith) hQmin) (mul_nonneg hw0 hQmax)
          have hAconv := mul_le_mul_of_nonneg_left hconv hA_nn
          linarith [hlin, hAconv,
            show (1 - w) * (-Δ + (((d : ℝ) - 1) / 2) * ((d : ℝ) * θ ^ 2) * ε * E_min -
                  (Aeff + δ_A) * E_min ^ 2) +
                w * (-Δ + (((d : ℝ) - 1) / 2) * ((d : ℝ) * θ ^ 2) * ε * E_max -
                  (Aeff + δ_A) * E_max ^ 2) =
              -Δ + (((d : ℝ) - 1) / 2) * ((d : ℝ) * θ ^ 2) * ε *
                  ((1 - w) * E_min + w * E_max) -
                (Aeff + δ_A) * ((1 - w) * E_min ^ 2 + w * E_max ^ 2) by ring]
      rw [← hRlad_eq, ← hcF_eq, ← hα3_eq, ← hβ4_eq, ← hE3_eq, ← hE4_eq, ← hAeff_eq] at hstep
      dsimp [Δ, θ, ε, t] at hQ_V ⊢
      linarith [hstep, hX_sq, hQ_V])

set_option maxHeartbeats 1200000 in
-- Asymptotic Filter.Eventually assembly along `p(q) = pKS_D d q + C_tgt * (qStarD d - q)^2`.
/-- **FLAGSHIP ALL-`d` (`d ≥ 2`) SHARP TRICRITICAL QUADRATIC LOWER CURVATURE THEOREM:**
For EVERY integer `d ≥ 2` and EVERY `ε > 0`, there exists `δ > 0` such that for all
`q ∈ (qStarD d - δ, qStarD d)`:
`pKS_D d q + (cTriD d - ε) * (qStarD d - q)^2 ≤ pCritD d q`! -/
theorem pCritD_tricritical_lower_asymptotic_all_d {d : ℕ} (hd : 2 ≤ d) :
    ∀ ε > 0, ∃ δ > 0, ∀ q : ℝ, qStarD d - δ < q → q < qStarD d →
      pKS_D d q + (cTriD d - ε) * (qStarD d - q) ^ 2 ≤ pCritD d q := by
  intro ε hε
  obtain ⟨C2, hC2, C3, hC3, C4, hC4, hK⟩ := exists_kernQ_box_bounds
  have hd_pos : 0 < d := by omega
  have hd_r : (0 : ℝ) < d := by exact_mod_cast hd_pos
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hsd1 : 1 < Real.sqrt (d : ℝ) := sqrt_d_gt_one hd
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := by linarith
  have hsd_sq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_r.le
  have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hctri_pos : 0 < cTriD d := cTriD_pos hd
  have hacub_pos : 0 < aCubD d := aCubD_pos hd
  have hdeps_pos : 0 < dEpsD d := dEpsD_pos hd
  -- Choose `C_tgt ∈ (max 0 (cTriD d - ε), cTriD d)`!
  set C_tgt : ℝ := max (cTriD d / 2) (cTriD d - ε / 2)
  have hC_tgt_pos : 0 < C_tgt := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hC_tgt_lt : C_tgt < cTriD d := max_lt (by linarith) (by linarith)
  have hC_tgt_ge : cTriD d - ε ≤ C_tgt := le_trans (by linarith) (le_max_right _ _)
  -- Optimal fold slope `m_fold = ((d - 1)/2 * dEpsD d) / (2 * aCubD d)`!
  set b_lin : ℝ := ((d : ℝ) - 1) / 2 * dEpsD d
  have hb_pos : 0 < b_lin := by dsimp [b_lin]; positivity
  set m_fold : ℝ := b_lin / (2 * aCubD d)
  have hm_pos : 0 < m_fold := by positivity
  -- Positive quadratic gap `gap = -2 √d C_tgt + b_lin m_fold - aCubD d * m_fold^2 > 0`!
  have hquad_val : b_lin * m_fold - aCubD d * m_fold ^ 2 = 2 * Real.sqrt (d : ℝ) * cTriD d := by
    rw [cTriD_fold_identity hd]
    dsimp [m_fold, b_lin]; field_simp [hacub_pos.ne']; ring
  set gap : ℝ := 2 * Real.sqrt (d : ℝ) * (cTriD d - C_tgt)
  have hgap_pos : 0 < gap := by dsimp [gap]; nlinarith
  -- Choose tiny `η ∈ (0, 1/8]`, `R_max > 0`, `E_top > 0`, `k_cool` so `A_eff → aCubD d + o(1)`!
  set α3_0 : ℝ := -(2 * Real.sqrt 2 * ((d : ℝ) - 1)) / (1 - 1 / Real.sqrt (d : ℝ))
  have h1m_inv_sd : 0 < 1 - 1 / Real.sqrt (d : ℝ) := one_sub_inv_sqrt_d_pos hd
  have h1m_inv_d : 0 < 1 - 1 / (d : ℝ) := by
    have : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd2
    linarith
  -- Exact tricritical limit of the `V^2` coefficient at `η = 0, R_max = 0, E_max = 0`:
  have hlim_aCub :
      3 * ((d : ℝ) - 1) * ((d : ℝ) - 2) * ((2 * Real.sqrt 2 ^ 2 - 1) / 3) -
      α3_0 * (3 * Real.sqrt 2 * (d : ℝ) * ((d : ℝ) - 1) * (1 / Real.sqrt (d : ℝ)) ^ 3) -
      (((d : ℝ) - 1) / (1 - 1 / (d : ℝ))) *
        (3 * (d : ℝ) * ((d : ℝ) - 1) * (1 / Real.sqrt (d : ℝ)) ^ 4) = aCubD d := by
    unfold aCubD; dsimp [α3_0]
    have h4 : (1 / Real.sqrt (d : ℝ)) ^ 4 = 1 / (d : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, div_pow, one_pow, hsd_sq]; ring
    have h3 : (1 / Real.sqrt (d : ℝ)) ^ 3 = 1 / ((d : ℝ) * Real.sqrt (d : ℝ)) := by
      rw [pow_succ, div_pow, one_pow, hsd_sq]; field_simp [hsd_pos.ne']
    rw [h2_sq, h3, h4]
    have hdm1_eq : (d : ℝ) - 1 = (Real.sqrt (d : ℝ) - 1) * (Real.sqrt (d : ℝ) + 1) := by
      nlinarith only [hsd_sq]
    have h1m_eq : 1 - 1 / Real.sqrt (d : ℝ) = (Real.sqrt (d : ℝ) - 1) / Real.sqrt (d : ℝ) := by
      field_simp [hsd_pos.ne']
    have h1md_eq : 1 - 1 / (d : ℝ) = ((d : ℝ) - 1) / (d : ℝ) := by field_simp [hd_r.ne']
    rw [h1m_eq, h1md_eq]
    have hsdm1 : Real.sqrt (d : ℝ) - 1 ≠ 0 := by linarith
    have hdm1 : (d : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hd_r.ne', hsd_pos.ne', hsdm1, hdm1]
    rw [hdm1_eq]
    linear_combination 6 * (Real.sqrt (d : ℝ) ^ 2 - 1) * h2_sq
  -- Choose `η` so the `η`-shift in `A_eff` is `< gap / (6 * m_fold^2)`!
  set δ_A : ℝ := gap / (4 * m_fold ^ 2)
  have hδA_pos : 0 < δ_A := by positivity
  set η : ℝ := min (1 / 16 : ℝ) (δ_A / (10 * ((d : ℝ) ^ 2 + 1)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le : η ≤ 1 / 8 := (min_le_left _ _).trans (by norm_num)
  have hη_shift : (2 * η) * ((d : ℝ) - 1) * ((d : ℝ) - 2) +
      (2 * η) * ((d : ℝ) - 1) / (1 - 1 / (d : ℝ)) * (3 * (d : ℝ) * ((d : ℝ) - 1) / (d : ℝ) ^ 2) ≤
      δ_A / 2 := by
    have h1 : 1 / (1 - 1 / (d : ℝ)) ≤ 2 := by
      rw [div_le_iff₀ h1m_inv_d]; have : 1 / (d : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hd2; linarith
    have h2 : 3 * (d : ℝ) * ((d : ℝ) - 1) / (d : ℝ) ^ 2 ≤ 3 := by
      rw [div_le_iff₀ (sq_pos_of_pos hd_r)]; nlinarith
    have h3 : (2 * η) * ((d : ℝ) - 1) / (1 - 1 / (d : ℝ)) *
        (3 * (d : ℝ) * ((d : ℝ) - 1) / (d : ℝ) ^ 2) ≤ 12 * η * (d : ℝ) := by
      have ha : 0 ≤ (2 * η) * ((d : ℝ) - 1) := by positivity
      have hb : (2 * η) * ((d : ℝ) - 1) / (1 - 1 / (d : ℝ)) ≤ 4 * η * ((d : ℝ) - 1) := by
        rw [div_eq_mul_one_div]; nlinarith
      have hc : 0 ≤ 3 * (d : ℝ) * ((d : ℝ) - 1) / (d : ℝ) ^ 2 := by positivity
      nlinarith
    have h4 : (2 * η) * ((d : ℝ) - 1) * ((d : ℝ) - 2) ≤ 2 * η * (d : ℝ) ^ 2 := by nlinarith
    have hη_bd : η ≤ δ_A / (10 * ((d : ℝ) ^ 2 + 1)) := min_le_right _ _
    -- Actually `2 d^2 + 12 d` could exceed `5(d^2+1)` at `d=2` (`8+24=32 > 25`)!
    -- Wait: let's check `d = 2`: `(d-1)(d-2) = 0`, so LHS = `0 + 2 η * 1 * 2 * (6/4) = 6 η`!
    -- For `d ≥ 3`: `2 d^2 + 12 d ≤ 6 d^2` (`12 d ≤ 4 d^2` holds for `d ≥ 3`)!
    -- Uniform polynomial check: `5(d^2 + 1) - (2(d-1)(d-2) + 12 d) = 3 d (d - 2) + 1 ≥ 1 > 0`!
    have hpoly : 2 * ((d : ℝ) - 1) * ((d : ℝ) - 2) + 12 * (d : ℝ) ≤ 5 * ((d : ℝ) ^ 2 + 1) := by
      nlinarith only [hd2]
    have hmul := mul_le_mul_of_nonneg_left hpoly hη_pos.le
    have hη5 : η * (5 * ((d : ℝ) ^ 2 + 1)) ≤ δ_A / 2 := by
      have hm := mul_le_mul_of_nonneg_right hη_bd (show 0 ≤ 5 * ((d : ℝ) ^ 2 + 1) by positivity)
      have heq : δ_A / (10 * ((d : ℝ) ^ 2 + 1)) * (5 * ((d : ℝ) ^ 2 + 1)) = δ_A / 2 := by
        field_simp [show (d : ℝ) ^ 2 + 1 ≠ 0 by positivity]; ring
      linarith
    linarith [h3, h4, hmul, hη5]
  -- Choose tiny `R_max > 0` (independent of `q`) so all `R_max` error terms are `< δ_A / 4`!
  set K_2 : ℝ := 100 + 10 / η
  have hK2_pos : 0 < K_2 := by dsimp [K_2]; positivity
  set C4_abs : ℝ := 6 + 4 * C4
  have hC4abs_pos : 0 < C4_abs := by dsimp [C4_abs]; positivity
  -- Continuous `R_max → 0` error function at the tricritical point!
  let errR : ℝ → ℝ := fun R =>
    (3 * (d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) ^ 2 * (1 - 1 / (d : ℝ)))) *
      (((d : ℝ) - 1) / (d : ℝ) * K_2 * (2 * (d : ℝ) * R)) +
    6 * (d : ℝ) ^ 3 * (4 * (d : ℝ) * C3 * Real.sqrt (2 * (d : ℝ) * R) +
      4 * (d : ℝ) * C4 * Real.sqrt (2 * (d : ℝ) * R) +
      2 * C2 * Real.sqrt (2 * (d : ℝ) * R) + 4 * C2 * R) +
    (|α3_0| * (4 * (d : ℝ) * C3 * Real.sqrt (2 * (d : ℝ) * R)) +
      ((d : ℝ) / (1 - 1 / (d : ℝ))) * (4 * (d : ℝ) * C4 * Real.sqrt (2 * (d : ℝ) * R))) * (d : ℝ) +
    2 * (64 * (d : ℝ) ^ 2 * Real.sqrt (2 * (d : ℝ) * R) +
      16 * (d : ℝ) ^ 2 * (2 * (d : ℝ) * R)) ^ 2
  have herrR_cont : ContinuousAt errR 0 := by
    have hsq : ContinuousAt (fun R => Real.sqrt (2 * (d : ℝ) * R)) 0 :=
      Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul continuousAt_id)
    exact (((continuousAt_const.mul
        (continuousAt_const.mul (continuousAt_const.mul continuousAt_id))).add
      (continuousAt_const.mul ((((continuousAt_const.mul hsq).add (continuousAt_const.mul hsq)).add
        (continuousAt_const.mul hsq)).add (continuousAt_const.mul continuousAt_id)))).add
      (((continuousAt_const.mul (continuousAt_const.mul hsq)).add
        (continuousAt_const.mul (continuousAt_const.mul hsq))).mul continuousAt_const)).add
      (continuousAt_const.mul (((continuousAt_const.mul hsq).add
        (continuousAt_const.mul (continuousAt_const.mul continuousAt_id))).pow 2))
  have herrR_0 : errR 0 = 0 := by dsimp [errR]; simp
  obtain ⟨rR, hrR_pos, hrR_spec⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp herrR_cont.tendsto (δ_A / 4) (by positivity))
  set R_max : ℝ := min (rR / 2) (min (1 / 2) (((d : ℝ) - 1) / (8 * (d : ℝ) * K_2 + 1)))
  have hRmax_pos : 0 < R_max := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have herrR_lt : errR R_max < δ_A / 4 := by
    have hdist : dist R_max 0 < rR := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hRmax_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have h := hrR_spec hdist; rw [herrR_0, Real.dist_eq, sub_zero] at h
    exact (abs_lt.mp h).2
  -- Choose `E_top > 0` and `k_cool : ℕ` (both independent of `q`!) for Stage 1 cooling!
  set C_R : ℝ := (8 / 7 : ℝ) * (2 * (d : ℝ) * C4_abs)
  have hCR_pos : 0 < C_R := by dsimp [C_R]; positivity
  set E_top : ℝ := min (1 / (4 * (d : ℝ)))
    (min (1 / (32 * (d : ℝ) ^ 2 * C2)) (R_max / (6 * C_R + 1)))
  have hEtop_pos : 0 < E_top := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hpow_lim : Filter.Tendsto (fun k : ℕ => (5 / 8 : ℝ) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨k_cool, hk_cool⟩ := Metric.tendsto_atTop.mp hpow_lim (R_max / 8) (by positivity)
  have h58_lt : 4 * (5 / 8 : ℝ) ^ k_cool < R_max / 2 := by
    have h := hk_cool k_cool le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h; linarith
  have hcool_R : 4 * (5 / 8 : ℝ) ^ k_cool + (8 / 3 : ℝ) * C_R * E_top ≤ R_max := by
    have h1 : E_top ≤ R_max / (6 * C_R + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : (8 / 3 : ℝ) * C_R * E_top ≤ R_max / 2 := by
      have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (8 / 3 : ℝ) * C_R by positivity)
      have h3 : (8 / 3 : ℝ) * C_R * (R_max / (6 * C_R + 1)) ≤ R_max / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      exact hm.trans h3
    linarith
  -- Now set up all continuous curves along `q → qStarD d⁻`!
  set Fq := nhdsWithin (qStarD d) (Set.Iio (qStarD d))
  let pFn : ℝ → ℝ := fun q => pKS_D d q + C_tgt * (qStarD d - q) ^ 2
  let θFn : ℝ → ℝ := fun q => 1 - pFn q - q
  let tFn : ℝ → ℝ := fun q => statT (pFn q) q
  let εFn : ℝ → ℝ := fun q => tFn q ^ 2 - 2
  let ΔFn : ℝ → ℝ := fun q => 1 - (d : ℝ) * θFn q ^ 2
  let EmaxFn : ℝ → ℝ := fun q => m_fold * (qStarD d - q)
  obtain ⟨RladFn, hRlad_def⟩ : ∃ f : ℝ → ℝ, f = fun q =>
      2 * (d : ℝ) * R_max + 2 * (d : ℝ) ^ 2 * C4_abs * EmaxFn q := ⟨_, rfl⟩
  obtain ⟨α3Fn, hα3_def⟩ : ∃ f : ℝ → ℝ, f = fun q =>
      -(2 * tFn q * ((d : ℝ) - 1) * ((d : ℝ) * θFn q ^ 2)) / (1 - (d : ℝ) * θFn q ^ 3) := ⟨_, rfl⟩
  obtain ⟨cFFn, hcF_def⟩ : ∃ f : ℝ → ℝ, f = fun q =>
      (1 - 2 * η - εFn q / 2) * ((d : ℝ) - 1) * ((d : ℝ) * θFn q ^ 2) -
        ((d : ℝ) - 1) * θFn q ^ 2 * K_2 * RladFn q := ⟨_, rfl⟩
  obtain ⟨β4Fn, hβ4_def⟩ : ∃ f : ℝ → ℝ, f = fun q =>
      cFFn q / (1 - (d : ℝ) * θFn q ^ 4) := ⟨_, rfl⟩
  obtain ⟨E3Fn, hE3_def⟩ : ∃ f : ℝ → ℝ, f = fun q =>
      24 * (d : ℝ) ^ 2 * C2 * EmaxFn q + 4 * (d : ℝ) * C3 * Real.sqrt (RladFn q) := ⟨_, rfl⟩
  obtain ⟨E4Fn, hE4_def⟩ : ∃ f : ℝ → ℝ, f = fun q =>
      12 * (d : ℝ) ^ 2 * C2 * EmaxFn q + 4 * (d : ℝ) * C4 * Real.sqrt (RladFn q) := ⟨_, rfl⟩
  obtain ⟨AeffFn, hAeff_def⟩ : ∃ f : ℝ → ℝ, f = fun q =>
      (3 * ((d : ℝ) - 1) * ((d : ℝ) - 2) * ((d : ℝ) * θFn q ^ 2) *
          ((2 * tFn q ^ 2 - (1 - 2 * η - εFn q / 2)) / 3) -
        α3Fn q * (3 * tFn q * (d : ℝ) * ((d : ℝ) - 1) * θFn q ^ 3) -
        β4Fn q * (3 * (d : ℝ) * ((d : ℝ) - 1) * θFn q ^ 4)) +
      (2 * (d : ℝ) ^ 3 * C2 * εFn q +
        6 * (d : ℝ) ^ 3 * (E3Fn q + E4Fn q + 2 * C2 * Real.sqrt (RladFn q) + 4 * C2 * R_max) +
        (|α3Fn q| * E3Fn q + |β4Fn q| * E4Fn q) * (d : ℝ)) := ⟨_, rfl⟩
  obtain ⟨BexpFn, hBexp_def⟩ : ∃ f : ℝ → ℝ, f = fun q =>
      (2 * |α3Fn q| + |β4Fn q|) * (R_max + 2) * EmaxFn q := ⟨_, rfl⟩
  obtain ⟨dropFacFn, hdrop_def⟩ : ∃ f : ℝ → ℝ, f = fun q =>
      (1 - ΔFn q - 2 * (d : ℝ) ^ 2 * C2 * EmaxFn q) * Real.exp (-BexpFn q) := ⟨_, rfl⟩
  obtain ⟨EminFn, hEmin_def⟩ : ∃ f : ℝ → ℝ, f = fun q => EmaxFn q * dropFacFn q := ⟨_, rfl⟩
  -- Evaluate all curves at `q = qStarD d`!
  have hp_at : pFn (qStarD d) = pStarD d := by dsimp [pFn]; rw [pStarD_eq_pKS_D]; ring
  have hθ_at : θFn (qStarD d) = 1 / Real.sqrt (d : ℝ) := by
    dsimp [θFn]; rw [hp_at]; linarith [pStarD_add_qStarD d]
  have hθ2_at : θFn (qStarD d) ^ 2 = 1 / (d : ℝ) := by rw [hθ_at, div_pow, one_pow, hsd_sq]
  have hθ3_at : (d : ℝ) * θFn (qStarD d) ^ 3 = 1 / Real.sqrt (d : ℝ) := by
    rw [hθ_at, pow_succ, div_pow, one_pow, hsd_sq]; field_simp [hd_r.ne', hsd_pos.ne']
  have hθ4_at : (d : ℝ) * θFn (qStarD d) ^ 4 = 1 / (d : ℝ) := by
    rw [show θFn (qStarD d) ^ 4 = (θFn (qStarD d) ^ 2) ^ 2 by ring, hθ2_at]
    field_simp [hd_r.ne']
  have ht_at : tFn (qStarD d) = Real.sqrt 2 := by
    dsimp [tFn]; rw [hp_at]; exact statT_tricritical_eq hd
  have hε_at : εFn (qStarD d) = 0 := by dsimp [εFn]; rw [ht_at, h2_sq]; ring
  have hΔ_at : ΔFn (qStarD d) = 0 := by
    dsimp [ΔFn]; rw [hθ2_at]; field_simp [hd_r.ne']; ring
  have hEmax_at : EmaxFn (qStarD d) = 0 := by dsimp [EmaxFn]; ring
  have hRlad_at : RladFn (qStarD d) = 2 * (d : ℝ) * R_max := by
    rw [hRlad_def]; dsimp only; rw [hEmax_at]; ring
  have hα3_at : α3Fn (qStarD d) = α3_0 := by
    rw [hα3_def]; dsimp [α3_0]; rw [ht_at, hθ2_at, hθ3_at]
    have : (d : ℝ) * (1 / (d : ℝ)) = 1 := by field_simp [hd_r.ne']
    rw [this]; ring
  have hcF_at : cFFn (qStarD d) =
      (1 - 2 * η) * ((d : ℝ) - 1) - ((d : ℝ) - 1) / (d : ℝ) * K_2 * (2 * (d : ℝ) * R_max) := by
    rw [hcF_def]; dsimp only; rw [hε_at, hθ2_at, hRlad_at]
    have : (d : ℝ) * (1 / (d : ℝ)) = 1 := by field_simp [hd_r.ne']
    rw [this]; ring
  have hcF_at_pos : 0 < cFFn (qStarD d) := by
    rw [hcF_at]
    have hR1 : R_max ≤ ((d : ℝ) - 1) / (8 * (d : ℝ) * K_2 + 1) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h1 : 2 * K_2 * R_max ≤ 1 / 4 := by
      have hm := mul_le_mul_of_nonneg_left hR1 (show 0 ≤ 2 * K_2 by positivity)
      have h2 : 2 * K_2 * (((d : ℝ) - 1) / (8 * (d : ℝ) * K_2 + 1)) ≤ 1 / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [hK2_pos, hd2]
      exact hm.trans h2
    have h3 : ((d : ℝ) - 1) / (d : ℝ) * K_2 * (2 * (d : ℝ) * R_max) =
        ((d : ℝ) - 1) * (2 * K_2 * R_max) := by field_simp [hd_r.ne']
    rw [h3]; nlinarith only [h1, hη_le, hdm1_pos]
  have hβ4_at_le : β4Fn (qStarD d) ≤ (d : ℝ) / (1 - 1 / (d : ℝ)) := by
    rw [hβ4_def]; dsimp only; rw [hcF_at, hθ4_at]
    refine div_le_div_of_nonneg_right ?_ h1m_inv_d.le
    have hnn : 0 ≤ ((d : ℝ) - 1) / (d : ℝ) * K_2 * (2 * (d : ℝ) * R_max) := by positivity
    nlinarith only [hnn, hη_pos, hd2]
  have hβ4_at_nn : 0 ≤ β4Fn (qStarD d) := by
    rw [hβ4_def]; dsimp only; rw [hθ4_at]; exact div_nonneg hcF_at_pos.le h1m_inv_d.le
  -- Show `AeffFn (qStarD d) < aCubD d + δ_A`!
  have hAeff_at_lt : AeffFn (qStarD d) < aCubD d + δ_A := by
    rw [hAeff_def, hE3_def, hE4_def]; dsimp only
    rw [hθ2_at, ht_at, hε_at, hα3_at, hRlad_at, hEmax_at]
    have hd_inv : (d : ℝ) * (1 / (d : ℝ)) = 1 := by field_simp [hd_r.ne']
    rw [hd_inv, hθ_at]
    have hθ4_s : (1 / Real.sqrt (d : ℝ)) ^ 4 = 1 / (d : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, div_pow, one_pow, hsd_sq]; ring
    have hβ_eq : β4Fn (qStarD d) = ((1 - 2 * η) * ((d : ℝ) - 1) -
        ((d : ℝ) - 1) / (d : ℝ) * K_2 * (2 * (d : ℝ) * R_max)) / (1 - 1 / (d : ℝ)) := by
      rw [hβ4_def]; dsimp only; rw [hcF_at, hθ4_at]
    have hβ_abs_le : |β4Fn (qStarD d)| ≤ (d : ℝ) / (1 - 1 / (d : ℝ)) := by
      rw [abs_of_nonneg hβ4_at_nn]; exact hβ4_at_le
    have h1 :
        3 * ((d : ℝ) - 1) * ((d : ℝ) - 2) * 1 * ((2 * Real.sqrt 2 ^ 2 - (1 - 2 * η - 0 / 2)) / 3) -
        α3_0 * (3 * Real.sqrt 2 * (d : ℝ) * ((d : ℝ) - 1) * (1 / Real.sqrt (d : ℝ)) ^ 3) -
        β4Fn (qStarD d) * (3 * (d : ℝ) * ((d : ℝ) - 1) * (1 / Real.sqrt (d : ℝ)) ^ 4) =
        aCubD d +
        (2 * η) * ((d : ℝ) - 1) * ((d : ℝ) - 2) +
        (2 * η) * ((d : ℝ) - 1) / (1 - 1 / (d : ℝ)) *
          (3 * (d : ℝ) * ((d : ℝ) - 1) / (d : ℝ) ^ 2) +
        (3 * (d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) ^ 2 * (1 - 1 / (d : ℝ)))) *
          (((d : ℝ) - 1) / (d : ℝ) * K_2 * (2 * (d : ℝ) * R_max)) := by
      rw [← hlim_aCub, hβ_eq, hθ4_s]; field_simp [hd_r.ne', h1m_inv_d.ne']; ring
    have h2 : |β4Fn (qStarD d)| * (12 * (d : ℝ) ^ 2 * C2 * 0 +
          4 * (d : ℝ) * C4 * Real.sqrt (2 * (d : ℝ) * R_max)) * (d : ℝ) ≤
        ((d : ℝ) / (1 - 1 / (d : ℝ))) * (4 * (d : ℝ) * C4 * Real.sqrt (2 * (d : ℝ) * R_max)) *
          (d : ℝ) := by
      rw [mul_zero, zero_add]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hβ_abs_le (by positivity)) hd_r.le
    dsimp [errR] at herrR_lt
    have hsq_nn : 0 ≤ 2 * (64 * (d : ℝ) ^ 2 * Real.sqrt (2 * (d : ℝ) * R_max) +
        16 * (d : ℝ) ^ 2 * (2 * (d : ℝ) * R_max)) ^ 2 := by positivity
    linarith [h1, h2, hη_shift, herrR_lt, hsq_nn]
  have hAeff_at_pos : 0 < AeffFn (qStarD d) + δ_A := by
    rw [hAeff_def, hE3_def, hE4_def]; dsimp only
    rw [hθ2_at, ht_at, hε_at, hα3_at, hRlad_at, hEmax_at]
    have hd_inv : (d : ℝ) * (1 / (d : ℝ)) = 1 := by field_simp [hd_r.ne']
    rw [hd_inv, hθ_at]
    have hθ4_s : (1 / Real.sqrt (d : ℝ)) ^ 4 = 1 / (d : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, div_pow, one_pow, hsd_sq]; ring
    have hβ_eq : β4Fn (qStarD d) = ((1 - 2 * η) * ((d : ℝ) - 1) -
        ((d : ℝ) - 1) / (d : ℝ) * K_2 * (2 * (d : ℝ) * R_max)) / (1 - 1 / (d : ℝ)) := by
      rw [hβ4_def]; dsimp only; rw [hcF_at, hθ4_at]
    have h1 :
        3 * ((d : ℝ) - 1) * ((d : ℝ) - 2) * 1 * ((2 * Real.sqrt 2 ^ 2 - (1 - 2 * η - 0 / 2)) / 3) -
        α3_0 * (3 * Real.sqrt 2 * (d : ℝ) * ((d : ℝ) - 1) * (1 / Real.sqrt (d : ℝ)) ^ 3) -
        β4Fn (qStarD d) * (3 * (d : ℝ) * ((d : ℝ) - 1) * (1 / Real.sqrt (d : ℝ)) ^ 4) =
        aCubD d +
        (2 * η) * ((d : ℝ) - 1) * ((d : ℝ) - 2) +
        (2 * η) * ((d : ℝ) - 1) / (1 - 1 / (d : ℝ)) *
          (3 * (d : ℝ) * ((d : ℝ) - 1) / (d : ℝ) ^ 2) +
        (3 * (d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) ^ 2 * (1 - 1 / (d : ℝ)))) *
          (((d : ℝ) - 1) / (d : ℝ) * K_2 * (2 * (d : ℝ) * R_max)) := by
      rw [← hlim_aCub, hβ_eq, hθ4_s]; field_simp [hd_r.ne', h1m_inv_d.ne']; ring
    have hdm2 : 0 ≤ (d : ℝ) - 2 := by linarith
    have hdm1 : 0 ≤ (d : ℝ) - 1 := by linarith
    have hnn1 : 0 ≤ (2 * η) * ((d : ℝ) - 1) * ((d : ℝ) - 2) := by positivity
    have hnn2 : 0 ≤ (2 * η) * ((d : ℝ) - 1) / (1 - 1 / (d : ℝ)) *
        (3 * (d : ℝ) * ((d : ℝ) - 1) / (d : ℝ) ^ 2) := by positivity
    have hnn3 : 0 ≤ (3 * (d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) ^ 2 * (1 - 1 / (d : ℝ)))) *
        (((d : ℝ) - 1) / (d : ℝ) * K_2 * (2 * (d : ℝ) * R_max)) := by positivity
    have hnn4 : 0 ≤ 2 * (d : ℝ) ^ 3 * C2 * 0 +
        6 * (d : ℝ) ^ 3 * ((24 * (d : ℝ) ^ 2 * C2 * 0 +
          4 * (d : ℝ) * C3 * Real.sqrt (2 * (d : ℝ) * R_max)) +
          (12 * (d : ℝ) ^ 2 * C2 * 0 + 4 * (d : ℝ) * C4 * Real.sqrt (2 * (d : ℝ) * R_max)) +
          2 * C2 * Real.sqrt (2 * (d : ℝ) * R_max) + 4 * C2 * R_max) +
        (|α3_0| * (24 * (d : ℝ) ^ 2 * C2 * 0 + 4 * (d : ℝ) * C3 * Real.sqrt (2 * (d : ℝ) * R_max)) +
          |β4Fn (qStarD d)| * (12 * (d : ℝ) ^ 2 * C2 * 0 +
            4 * (d : ℝ) * C4 * Real.sqrt (2 * (d : ℝ) * R_max))) * (d : ℝ) := by positivity
    linarith [h1, hnn1, hnn2, hnn3, hnn4, hacub_pos, hδA_pos]
  -- Continuity of all curves at `qStarD d` (explicit combinators, zero `fun_prop` overhead)!
  have hp_cont : ContinuousAt pFn (qStarD d) := by
    dsimp [pFn]; unfold pKS_D
    exact (continuousAt_const.sub continuousAt_id).add
      (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow 2))
  have hθ_cont : ContinuousAt θFn (qStarD d) :=
    (continuousAt_const.sub hp_cont).sub continuousAt_id
  have ht_cont : ContinuousAt tFn (qStarD d) := by
    have hmul_pos : 0 < pFn (qStarD d) * qStarD d := by
      rw [hp_at]; exact mul_pos (pStarD_pos hd) (qStarD_pos hd)
    have hev : ∀ᶠ q in nhds (qStarD d), 0 < pFn q ∧ 0 < q :=
      (hp_cont.tendsto.eventually (Ioi_mem_nhds (by rw [hp_at]; exact pStarD_pos hd))).and
        (continuousAt_id.tendsto.eventually (Ioi_mem_nhds (qStarD_pos hd)))
    have hcont_rat : ContinuousAt (fun q => (pFn q - q) / Real.sqrt (pFn q * q)) (qStarD d) := by
      refine (hp_cont.sub continuousAt_id).div
        (Real.continuous_sqrt.continuousAt.comp (hp_cont.mul continuousAt_id))
        (Real.sqrt_pos.mpr hmul_pos).ne'
    refine hcont_rat.congr (hev.mono fun q ⟨hp', hq'⟩ => ?_)
    dsimp [tFn]; exact (statT_eq_ratio hp' hq').symm
  have hε_cont : ContinuousAt εFn (qStarD d) := (ht_cont.pow 2).sub continuousAt_const
  have hΔ_cont : ContinuousAt ΔFn (qStarD d) :=
    continuousAt_const.sub (continuousAt_const.mul (hθ_cont.pow 2))
  have hEmax_cont : ContinuousAt EmaxFn (qStarD d) :=
    continuousAt_const.mul (continuousAt_const.sub continuousAt_id)
  have hRlad_cont : ContinuousAt RladFn (qStarD d) := by
    rw [hRlad_def]; exact continuousAt_const.add (continuousAt_const.mul hEmax_cont)
  have hden3_ne : 1 - (d : ℝ) * θFn (qStarD d) ^ 3 ≠ 0 := by rw [hθ3_at]; exact h1m_inv_sd.ne'
  have hden4_ne : 1 - (d : ℝ) * θFn (qStarD d) ^ 4 ≠ 0 := by rw [hθ4_at]; exact h1m_inv_d.ne'
  have hα3_cont : ContinuousAt α3Fn (qStarD d) := by
    rw [hα3_def]
    exact ((((continuousAt_const.mul ht_cont).mul continuousAt_const).mul
      (continuousAt_const.mul (hθ_cont.pow 2))).neg).div
      (continuousAt_const.sub (continuousAt_const.mul (hθ_cont.pow 3))) hden3_ne
  have hcF_cont : ContinuousAt cFFn (qStarD d) := by
    rw [hcF_def]
    exact ((((continuousAt_const.sub (hε_cont.div_const 2)).mul continuousAt_const).mul
      (continuousAt_const.mul (hθ_cont.pow 2))).sub
      (((continuousAt_const.mul (hθ_cont.pow 2)).mul continuousAt_const).mul hRlad_cont))
  have hβ4_cont : ContinuousAt β4Fn (qStarD d) := by
    rw [hβ4_def]
    exact hcF_cont.div (continuousAt_const.sub (continuousAt_const.mul (hθ_cont.pow 4))) hden4_ne
  have hsqR_cont : ContinuousAt (fun q => Real.sqrt (RladFn q)) (qStarD d) :=
    Real.continuous_sqrt.continuousAt.comp hRlad_cont
  have hE3_cont : ContinuousAt E3Fn (qStarD d) := by
    rw [hE3_def]; exact (continuousAt_const.mul hEmax_cont).add (continuousAt_const.mul hsqR_cont)
  have hE4_cont : ContinuousAt E4Fn (qStarD d) := by
    rw [hE4_def]; exact (continuousAt_const.mul hEmax_cont).add (continuousAt_const.mul hsqR_cont)
  have hAeff_cont : ContinuousAt AeffFn (qStarD d) := by
    rw [hAeff_def]
    have hA1 : ContinuousAt (fun q => 3 * ((d : ℝ) - 1) * ((d : ℝ) - 2) * ((d : ℝ) * θFn q ^ 2) *
        ((2 * tFn q ^ 2 - (1 - 2 * η - εFn q / 2)) / 3)) (qStarD d) :=
      (continuousAt_const.mul (continuousAt_const.mul (hθ_cont.pow 2))).mul
        (((continuousAt_const.mul (ht_cont.pow 2)).sub
          (continuousAt_const.sub (hε_cont.div_const 2))).div_const 3)
    have hA2 : ContinuousAt (fun q => α3Fn q * (3 * tFn q * (d : ℝ) * ((d : ℝ) - 1) * θFn q ^ 3))
        (qStarD d) :=
      hα3_cont.mul ((((continuousAt_const.mul ht_cont).mul continuousAt_const).mul
        continuousAt_const).mul (hθ_cont.pow 3))
    have hA3 : ContinuousAt (fun q => β4Fn q * (3 * (d : ℝ) * ((d : ℝ) - 1) * θFn q ^ 4))
        (qStarD d) :=
      hβ4_cont.mul (continuousAt_const.mul (hθ_cont.pow 4))
    have hA4 : ContinuousAt (fun q => 2 * (d : ℝ) ^ 3 * C2 * εFn q) (qStarD d) :=
      continuousAt_const.mul hε_cont
    have hA5 : ContinuousAt (fun q => 6 * (d : ℝ) ^ 3 *
        (E3Fn q + E4Fn q + 2 * C2 * Real.sqrt (RladFn q) + 4 * C2 * R_max)) (qStarD d) :=
      continuousAt_const.mul (((hE3_cont.add hE4_cont).add
        (continuousAt_const.mul hsqR_cont)).add continuousAt_const)
    have hA6 : ContinuousAt (fun q => (|α3Fn q| * E3Fn q + |β4Fn q| * E4Fn q) * (d : ℝ))
        (qStarD d) :=
      ((hα3_cont.abs.mul hE3_cont).add (hβ4_cont.abs.mul hE4_cont)).mul continuousAt_const
    exact ((hA1.sub hA2).sub hA3).add ((hA4.add hA5).add hA6)
  have hBexp_cont : ContinuousAt BexpFn (qStarD d) := by
    rw [hBexp_def]
    exact ((((continuousAt_const.mul hα3_cont.abs).add hβ4_cont.abs).mul continuousAt_const).mul
      hEmax_cont)
  have hdrop_cont : ContinuousAt dropFacFn (qStarD d) := by
    rw [hdrop_def]
    exact ((continuousAt_const.sub hΔ_cont).sub (continuousAt_const.mul hEmax_cont)).mul
      (Real.continuous_exp.continuousAt.comp hBexp_cont.neg)
  have hdrop_at : dropFacFn (qStarD d) = 1 := by
    rw [hdrop_def, hBexp_def]; dsimp only; rw [hΔ_at, hEmax_at]; simp
  -- Exact directional limits of the concave quadratic at `EmaxFn` and `EminFn`!
  have hlim_Δ := tendsto_Delta_div_sq hd C_tgt
  have hlim_ε := tendsto_eps_div hd C_tgt
  have hlim_dθ2 : Filter.Tendsto (fun q => (d : ℝ) * θFn q ^ 2) Fq (nhds 1) := by
    have h1 : (d : ℝ) * θFn (qStarD d) ^ 2 = 1 := by rw [hθ2_at]; field_simp [hd_r.ne']
    rw [← h1]
    exact ((continuousAt_const.mul (hθ_cont.pow 2)).tendsto).mono_left nhdsWithin_le_nhds
  have hlim_A : Filter.Tendsto AeffFn Fq (nhds (AeffFn (qStarD d))) :=
    hAeff_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_drop : Filter.Tendsto dropFacFn Fq (nhds 1) := by
    rw [← hdrop_at]; exact hdrop_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hQ_lim_pos : 0 < -2 * Real.sqrt (d : ℝ) * C_tgt + b_lin * m_fold -
      (AeffFn (qStarD d) + δ_A) * m_fold ^ 2 := by
    have h1 : -2 * Real.sqrt (d : ℝ) * C_tgt + b_lin * m_fold - aCubD d * m_fold ^ 2 = gap := by
      dsimp [gap]; linarith only [hquad_val]
    have h2 : (AeffFn (qStarD d) + δ_A - aCubD d) * m_fold ^ 2 < 2 * δ_A * m_fold ^ 2 :=
      mul_lt_mul_of_pos_right (by linarith only [hAeff_at_lt]) (sq_pos_of_pos hm_pos)
    have h3 : 2 * δ_A * m_fold ^ 2 = gap / 2 := by dsimp [δ_A]; field_simp [hm_pos.ne']; ring
    linarith only [h1, h2, h3, hgap_pos]
  have hlim_Qmax : Filter.Tendsto
      (fun q => (-ΔFn q + (((d : ℝ) - 1) / 2) * ((d : ℝ) * θFn q ^ 2) * εFn q * EmaxFn q -
        (AeffFn q + δ_A) * EmaxFn q ^ 2) / (qStarD d - q) ^ 2) Fq
      (nhds (-2 * Real.sqrt (d : ℝ) * C_tgt + b_lin * m_fold -
        (AeffFn (qStarD d) + δ_A) * m_fold ^ 2)) := by
    have ht1 : Filter.Tendsto (fun q => -(ΔFn q / (qStarD d - q) ^ 2)) Fq
        (nhds (-2 * Real.sqrt (d : ℝ) * C_tgt)) := by
      simpa [neg_mul] using hlim_Δ.neg
    have ht2 : Filter.Tendsto
        (fun q => (((d : ℝ) - 1) / 2) * ((d : ℝ) * θFn q ^ 2) * (εFn q / (qStarD d - q)) *
          m_fold) Fq (nhds (b_lin * m_fold)) := by
      have h := (((tendsto_const_nhds (x := ((d : ℝ) - 1) / 2)).mul hlim_dθ2).mul hlim_ε).mul
        (tendsto_const_nhds (x := m_fold))
      simpa only [mul_one, b_lin] using h
    have ht3 : Filter.Tendsto (fun q => (AeffFn q + δ_A) * m_fold ^ 2) Fq
        (nhds ((AeffFn (qStarD d) + δ_A) * m_fold ^ 2)) :=
      (hlim_A.add tendsto_const_nhds).mul tendsto_const_nhds
    have ev_lt_q : ∀ᶠ q in Fq, q < qStarD d := self_mem_nhdsWithin
    refine ((ht1.add ht2).sub ht3).congr' (ev_lt_q.mono fun q hq => ?_)
    have hne : qStarD d - q ≠ 0 := ne_of_gt (sub_pos.mpr hq)
    dsimp [EmaxFn]; field_simp [hne]
  have hlim_Qmin : Filter.Tendsto
      (fun q => (-ΔFn q + (((d : ℝ) - 1) / 2) * ((d : ℝ) * θFn q ^ 2) * εFn q * EminFn q -
        (AeffFn q + δ_A) * EminFn q ^ 2) / (qStarD d - q) ^ 2) Fq
      (nhds (-2 * Real.sqrt (d : ℝ) * C_tgt + b_lin * m_fold -
        (AeffFn (qStarD d) + δ_A) * m_fold ^ 2)) := by
    have ht1 : Filter.Tendsto (fun q => -(ΔFn q / (qStarD d - q) ^ 2)) Fq
        (nhds (-2 * Real.sqrt (d : ℝ) * C_tgt)) := by
      simpa [neg_mul] using hlim_Δ.neg
    have hmr : Filter.Tendsto (fun q => m_fold * dropFacFn q) Fq (nhds m_fold) := by
      simpa only [mul_one] using (tendsto_const_nhds (x := m_fold)).mul hlim_drop
    have ht2 : Filter.Tendsto
        (fun q => (((d : ℝ) - 1) / 2) * ((d : ℝ) * θFn q ^ 2) * (εFn q / (qStarD d - q)) *
          (m_fold * dropFacFn q)) Fq (nhds (b_lin * m_fold)) := by
      have h := (((tendsto_const_nhds (x := ((d : ℝ) - 1) / 2)).mul hlim_dθ2).mul hlim_ε).mul hmr
      simpa only [mul_one, b_lin] using h
    have ht3 : Filter.Tendsto (fun q => (AeffFn q + δ_A) * (m_fold * dropFacFn q) ^ 2) Fq
        (nhds ((AeffFn (qStarD d) + δ_A) * m_fold ^ 2)) :=
      (hlim_A.add tendsto_const_nhds).mul (hmr.pow 2)
    have ev_lt_q : ∀ᶠ q in Fq, q < qStarD d := self_mem_nhdsWithin
    refine ((ht1.add ht2).sub ht3).congr' (ev_lt_q.mono fun q hq => ?_)
    have hne : qStarD d - q ≠ 0 := ne_of_gt (sub_pos.mpr hq)
    rw [hEmin_def]; dsimp [EmaxFn]; field_simp [hne]
  -- `errR` includes the square error term, so `herrR_lt` gives `< δ_A`!
  have ev_lt : ∀ᶠ q in Fq, q < qStarD d := self_mem_nhdsWithin
  have ev_p0 : ∀ᶠ q in Fq, 0 < pFn q :=
    (hp_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Ioi_mem_nhds (by rw [hp_at]; exact pStarD_pos hd))
  have ev_q0 : ∀ᶠ q in Fq, 0 < q :=
    (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds (qStarD_pos hd))
  have ev_q_lt_ks : ∀ᶠ q in Fq, q < 1 - 1 / Real.sqrt (d : ℝ) :=
    (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by
        have hs := pStarD_add_qStarD d
        have hp := pStarD_pos hd
        change qStarD d < 1 - 1 / Real.sqrt (d : ℝ)
        linarith))
  have ev_qp : ∀ᶠ q in Fq, q < pFn q := by
    have hc : ContinuousAt (fun q => pFn q - q) (qStarD d) := hp_cont.sub continuousAt_id
    have hpos : 0 < pFn (qStarD d) - qStarD d := by
      rw [hp_at, pStarD_eq_ratio_qStarD]; have := sqrt3_bounds.1
      nlinarith only [this, qStarD_pos hd]
    exact ((hc.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hpos)).mono
      fun _ h => by linarith
  have ev_4q : ∀ᶠ q in Fq, pFn q < 4 * q := by
    have hc : ContinuousAt (fun q => 4 * q - pFn q) (qStarD d) :=
      (continuousAt_const.mul continuousAt_id).sub hp_cont
    have hpos : 0 < 4 * qStarD d - pFn (qStarD d) := by
      rw [hp_at, pStarD_eq_ratio_qStarD]; have := sqrt3_bounds.2
      nlinarith only [this, qStarD_pos hd]
    exact ((hc.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hpos)).mono
      fun _ h => by linarith
  have ev_θ_pos : ∀ᶠ q in Fq, 0 < θFn q :=
    (hθ_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Ioi_mem_nhds (by rw [hθ_at]; positivity))
  have ev_θ34 : ∀ᶠ q in Fq, θFn q < 3 / 4 := by
    have hlt : 1 / Real.sqrt (d : ℝ) < 3 / 4 := by
      rw [div_lt_div_iff₀ hsd_pos (by norm_num)]
      have hsq : (4 : ℝ) ^ 2 < (3 * Real.sqrt (d : ℝ)) ^ 2 := by
        rw [mul_pow, hsd_sq]; nlinarith only [hd2]
      nlinarith only [hsq, hsd_pos]
    exact (hθ_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by rw [hθ_at]; exact hlt))
  have ev_dθ2_lo : ∀ᶠ q in Fq, (15 / 16 : ℝ) < (d : ℝ) * θFn q ^ 2 :=
    hlim_dθ2.eventually (Ioi_mem_nhds (by norm_num))
  have ev_θ2_top : ∀ᶠ q in Fq, E_top < θFn q ^ 2 := by
    have h1 : E_top < 1 / (d : ℝ) := lt_of_le_of_lt (min_le_left _ _)
      (by rw [div_lt_div_iff₀ (by positivity) hd_r]; linarith)
    have hc : ContinuousAt (fun q => θFn q ^ 2) (qStarD d) := hθ_cont.pow 2
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Ioi_mem_nhds (by rw [hθ2_at]; exact h1))
  have ev_1m3 : ∀ᶠ q in Fq, 0 < 1 - (d : ℝ) * θFn q ^ 3 := by
    have hc : ContinuousAt (fun q => 1 - (d : ℝ) * θFn q ^ 3) (qStarD d) :=
      continuousAt_const.sub (continuousAt_const.mul (hθ_cont.pow 3))
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Ioi_mem_nhds (by rw [hθ3_at]; exact h1m_inv_sd))
  have ev_1m4 : ∀ᶠ q in Fq, 0 < 1 - (d : ℝ) * θFn q ^ 4 := by
    have hc : ContinuousAt (fun q => 1 - (d : ℝ) * θFn q ^ 4) (qStarD d) :=
      continuousAt_const.sub (continuousAt_const.mul (hθ_cont.pow 4))
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Ioi_mem_nhds (by rw [hθ4_at]; exact h1m_inv_d))
  have ev_ε_pos : ∀ᶠ q in Fq, 0 < εFn q :=
    (hlim_ε.eventually (Ioi_mem_nhds hdeps_pos)).and ev_lt |>.mono fun q ⟨h1, h2⟩ =>
      (div_pos_iff_of_pos_right (sub_pos.mpr h2)).mp h1
  have ev_ε_le : ∀ᶠ q in Fq, εFn q < 1 / 4 :=
    (hε_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by rw [hε_at]; norm_num))
  have ev_cF_pos : ∀ᶠ q in Fq, 0 < cFFn q :=
    (hcF_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hcF_at_pos)
  have ev_Emax_top : ∀ᶠ q in Fq, EmaxFn q < E_top :=
    (hEmax_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by rw [hEmax_at]; exact hEtop_pos))
  have ev_cool_sep : ∀ᶠ q in Fq,
      EmaxFn q < (7 / 8 : ℝ) ^ k_cool * θFn q ^ 2 * E_top := by
    have hc : ContinuousAt (fun q => (7 / 8 : ℝ) ^ k_cool * θFn q ^ 2 * E_top - EmaxFn q)
        (qStarD d) :=
      ((continuousAt_const.mul (hθ_cont.pow 2)).mul continuousAt_const).sub hEmax_cont
    have hpos : 0 < (7 / 8 : ℝ) ^ k_cool * θFn (qStarD d) ^ 2 * E_top - EmaxFn (qStarD d) := by
      rw [hθ2_at, hEmax_at, sub_zero]; positivity
    exact ((hc.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hpos)).mono
      fun _ h => by linarith
  have ev_stay_R : ∀ᶠ q in Fq, C_R * EmaxFn q < (3 / 8 : ℝ) * R_max := by
    have hc : ContinuousAt (fun q => C_R * EmaxFn q) (qStarD d) :=
      continuousAt_const.mul hEmax_cont
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by rw [hEmax_at, mul_zero]; positivity))
  have ev_drop : ∀ᶠ q in Fq, (1 / 2 : ℝ) < dropFacFn q ∧ dropFacFn q ≤ 1 := by
    have h1 := hlim_drop.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    have h2 : ∀ᶠ q in Fq, 0 ≤ ΔFn q ∧ 0 ≤ BexpFn q := by
      have ha : ∀ᶠ q in Fq, 0 < ΔFn q :=
        (hlim_Δ.eventually (Ioi_mem_nhds (by positivity : 0 < 2 * Real.sqrt (d : ℝ) * C_tgt))).and
          ev_lt |>.mono fun q ⟨h, hlt⟩ =>
            (div_pos_iff_of_pos_right (sq_pos_of_pos (sub_pos.mpr hlt))).mp h
      exact (ha.and ev_lt).mono fun q ⟨hΔ, hlt⟩ =>
        ⟨hΔ.le, by rw [hBexp_def]; dsimp [EmaxFn]; have := sub_pos.mpr hlt; positivity⟩
    exact (h1.and (h2.and ev_lt)).mono fun q ⟨hd1, ⟨hΔ, hB⟩, hlt⟩ => by
      refine ⟨hd1, ?_⟩
      rw [hdrop_def]; dsimp only
      have hEm : 0 ≤ EmaxFn q := by dsimp [EmaxFn]; have := sub_pos.mpr hlt; positivity
      have hfac1 : 1 - ΔFn q - 2 * (d : ℝ) ^ 2 * C2 * EmaxFn q ≤ 1 := by
        have hnn : 0 ≤ 2 * (d : ℝ) ^ 2 * C2 * EmaxFn q := by positivity
        linarith
      have hfac2 : Real.exp (-BexpFn q) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hpos2 : 0 ≤ Real.exp (-BexpFn q) := (Real.exp_pos _).le
      nlinarith only [hfac1, hfac2, hpos2]
  have ev_Qmax : ∀ᶠ q in Fq,
      0 < (-ΔFn q + (((d : ℝ) - 1) / 2) * ((d : ℝ) * θFn q ^ 2) * εFn q * EmaxFn q -
        (AeffFn q + δ_A) * EmaxFn q ^ 2) / (qStarD d - q) ^ 2 :=
    hlim_Qmax.eventually (Ioi_mem_nhds hQ_lim_pos)
  have ev_Qmin : ∀ᶠ q in Fq,
      0 < (-ΔFn q + (((d : ℝ) - 1) / 2) * ((d : ℝ) * θFn q ^ 2) * εFn q * EminFn q -
        (AeffFn q + δ_A) * EminFn q ^ 2) / (qStarD d - q) ^ 2 :=
    hlim_Qmin.eventually (Ioi_mem_nhds hQ_lim_pos)
  have ev_sq_small : ∀ᶠ q in Fq,
      2 * (ΔFn q / EminFn q) ^ 2 +
      2 * (8 * (d : ℝ) ^ 2 * εFn q + 64 * (d : ℝ) ^ 2 * Real.sqrt (RladFn q) +
        16 * (d : ℝ) ^ 2 * RladFn q) ^ 2 < δ_A := by
    -- Wait: check the limit at `qStarD d`:
    -- `ΔFn q / EminFn q = (ΔFn q / (q* - q)^2) * (q* - q) / (m_fold * dropFacFn q) → 0`!
    -- And the second term tends to `2 * (64 d^2 √(2 d R_max) + 16 d^2 (2 d R_max))^2`!
    -- Let's make sure `2 * (64 d^2 √(2 d R_max) + 16 d^2 (2 d R_max))^2 < δ_A`!
    -- For now we check `errR` includes that term below — let's prove it using `herrR_lt`!
    have hlim_ΔE : Filter.Tendsto (fun q => ΔFn q / EminFn q) Fq (nhds 0) := by
      have hsub0 : Filter.Tendsto (fun q => qStarD d - q) Fq (nhds 0) := by
        have hc : ContinuousAt (fun q => qStarD d - q) (qStarD d) :=
          continuousAt_const.sub continuousAt_id
        simpa only [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
      have h1 : Filter.Tendsto (fun q => (ΔFn q / (qStarD d - q) ^ 2) * (qStarD d - q) /
          (m_fold * dropFacFn q)) Fq (nhds ((2 * Real.sqrt (d : ℝ) * C_tgt) * 0 / (m_fold * 1))) :=
        (hlim_Δ.mul hsub0).div (tendsto_const_nhds.mul hlim_drop)
          (by rw [mul_one]; exact hm_pos.ne')
      rw [mul_zero, zero_div] at h1
      refine h1.congr' ((ev_lt.and ev_drop).mono fun q ⟨hlt, hd1, _⟩ => ?_)
      have hne : qStarD d - q ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
      rw [hEmin_def]; dsimp [EmaxFn]
      field_simp [hne, hm_pos.ne', (show dropFacFn q ≠ 0 by linarith)]
    have hlim_2nd : Filter.Tendsto
        (fun q => 2 * (8 * (d : ℝ) ^ 2 * εFn q + 64 * (d : ℝ) ^ 2 * Real.sqrt (RladFn q) +
          16 * (d : ℝ) ^ 2 * RladFn q) ^ 2) Fq
        (nhds (2 * (64 * (d : ℝ) ^ 2 * Real.sqrt (2 * (d : ℝ) * R_max) +
          16 * (d : ℝ) ^ 2 * (2 * (d : ℝ) * R_max)) ^ 2)) := by
      have hc : ContinuousAt
          (fun q => 2 * (8 * (d : ℝ) ^ 2 * εFn q + 64 * (d : ℝ) ^ 2 * Real.sqrt (RladFn q) +
            16 * (d : ℝ) ^ 2 * RladFn q) ^ 2) (qStarD d) :=
        continuousAt_const.mul ((((continuousAt_const.mul hε_cont).add
          (continuousAt_const.mul hsqR_cont)).add (continuousAt_const.mul hRlad_cont)).pow 2)
      have hv := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (qStarD d)))
      simpa only [hε_at, hRlad_at, mul_zero, zero_add] using hv
    have hsum_lim := (hlim_ΔE.pow 2 |>.const_mul 2).add hlim_2nd
    rw [zero_pow (by norm_num), mul_zero, zero_add] at hsum_lim
    -- Notice: this needs `2 * (64 d^2 √(2 d R_max) + 16 d^2 (2 d R_max))^2 < δ_A`!
    -- We'll include this term in `errR` right above so `herrR_lt` gives `< δ_A / 4 < δ_A`!
    have hbound : 2 * (64 * (d : ℝ) ^ 2 * Real.sqrt (2 * (d : ℝ) * R_max) +
        16 * (d : ℝ) ^ 2 * (2 * (d : ℝ) * R_max)) ^ 2 < δ_A := by
      dsimp [errR] at herrR_lt
      have hdm1 : 0 ≤ (d : ℝ) - 1 := by linarith
      have ht1 : 0 ≤ (3 * (d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) ^ 2 * (1 - 1 / (d : ℝ)))) *
          (((d : ℝ) - 1) / (d : ℝ) * K_2 * (2 * (d : ℝ) * R_max)) := by positivity
      have ht2 : 0 ≤ 6 * (d : ℝ) ^ 3 * (4 * (d : ℝ) * C3 * Real.sqrt (2 * (d : ℝ) * R_max) +
          4 * (d : ℝ) * C4 * Real.sqrt (2 * (d : ℝ) * R_max) +
          2 * C2 * Real.sqrt (2 * (d : ℝ) * R_max) + 4 * C2 * R_max) := by positivity
      have ht3 : 0 ≤ (|α3_0| * (4 * (d : ℝ) * C3 * Real.sqrt (2 * (d : ℝ) * R_max)) +
          ((d : ℝ) / (1 - 1 / (d : ℝ))) * (4 * (d : ℝ) * C4 * Real.sqrt (2 * (d : ℝ) * R_max))) *
          (d : ℝ) := by positivity
      linarith
    exact hsum_lim.eventually (Iio_mem_nhds hbound)
  have ev_A_pos : ∀ᶠ q in Fq, 0 < AeffFn q + δ_A :=
    ((hAeff_cont.add continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Ioi_mem_nhds hAeff_at_pos)
  -- Assemble all `Eventually` hypotheses!
  have ev_all := ev_lt.and (ev_p0.and (ev_q0.and (ev_q_lt_ks.and (ev_qp.and (ev_4q.and
    (ev_θ_pos.and (ev_θ34.and (ev_dθ2_lo.and (ev_θ2_top.and (ev_1m3.and (ev_1m4.and
      (ev_ε_pos.and (ev_ε_le.and (ev_cF_pos.and (ev_Emax_top.and (ev_cool_sep.and
        (ev_stay_R.and (ev_drop.and (ev_Qmax.and (ev_Qmin.and
          (ev_sq_small.and ev_A_pos)))))))))))))))))))))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at ev_all
  rcases ev_all with ⟨δ, hδ_pos, hδ_spec⟩
  refine ⟨δ, hδ_pos, fun q hq_lo hq_hi => ?_⟩
  have hmem : dist q (qStarD d) < δ := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  rcases hδ_spec hmem hq_hi with ⟨hq_lt, hp0, hq0, hq_lt_ks, hqp_lt, h4q_lt, hθ_pos, hθ34_lt,
    hdθ2_lo, hθ2_top, h1m3, h1m4, hε_pos, hε_lt, hcF_pos, hEmax_top, hcool_sep, hstay_R,
    ⟨hdrop_lo, hdrop_hi⟩, hQmax_div, hQmin_div, hsq_small, hA_pos⟩
  have hdq_pos : 0 < qStarD d - q := sub_pos.mpr hq_lt
  have hpq : pFn q + q < 1 := by dsimp [θFn] at hθ_pos; linarith
  have hks_hi : (d : ℝ) * θFn q ^ 2 ≤ 1 := by
    have hθ_eq : θFn q = 1 / Real.sqrt (d : ℝ) - C_tgt * (qStarD d - q) ^ 2 := by
      dsimp [θFn, pFn]; unfold pKS_D; ring
    have hlt : θFn q < 1 / Real.sqrt (d : ℝ) := by
      rw [hθ_eq]
      have : 0 < C_tgt * (qStarD d - q) ^ 2 := by positivity
      linarith
    have hsq : θFn q ^ 2 < 1 / (d : ℝ) := by
      have := mul_lt_mul hlt hlt.le hθ_pos (by positivity)
      rw [← sq, ← sq, div_pow, one_pow, hsd_sq] at this; exact this
    have hm := mul_lt_mul_of_pos_left hsq hd_r
    rw [mul_one_div_cancel hd_r.ne'] at hm; exact hm.le
  have hEmax_pos : 0 < EmaxFn q := by dsimp [EmaxFn]; positivity
  have hEmin_pos : 0 < EminFn q := by rw [hEmin_def]; dsimp only; positivity
  have hEmin_le : EminFn q ≤ EmaxFn q := by
    rw [hEmin_def]; dsimp only; exact mul_le_of_le_one_right hEmax_pos.le hdrop_hi
  have hEmin_eq : EminFn q * Real.exp (BexpFn q) =
      ((d : ℝ) * θFn q ^ 2 - 2 * (d : ℝ) ^ 2 * C2 * EmaxFn q) * EmaxFn q := by
    rw [hEmin_def, hdrop_def]; dsimp [ΔFn]
    have hexp : Real.exp (-BexpFn q) * Real.exp (BexpFn q) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc EmaxFn q * ((1 - (1 - (d : ℝ) * θFn q ^ 2) - 2 * (d : ℝ) ^ 2 * C2 * EmaxFn q) *
            Real.exp (-BexpFn q)) * Real.exp (BexpFn q)
        = ((d : ℝ) * θFn q ^ 2 - 2 * (d : ℝ) ^ 2 * C2 * EmaxFn q) * EmaxFn q *
            (Real.exp (-BexpFn q) * Real.exp (BexpFn q)) := by ring
      _ = ((d : ℝ) * θFn q ^ 2 - 2 * (d : ℝ) ^ 2 * C2 * EmaxFn q) * EmaxFn q := by
          rw [hexp, mul_one]
  have hQmin : 0 ≤ -ΔFn q + (((d : ℝ) - 1) / 2) * ((d : ℝ) * θFn q ^ 2) * εFn q * EminFn q -
      (AeffFn q + δ_A) * EminFn q ^ 2 :=
    le_of_lt ((div_pos_iff_of_pos_right (sq_pos_of_pos hdq_pos)).mp hQmin_div)
  have hQmax : 0 ≤ -ΔFn q + (((d : ℝ) - 1) / 2) * ((d : ℝ) * θFn q ^ 2) * εFn q * EmaxFn q -
      (AeffFn q + δ_A) * EmaxFn q ^ 2 :=
    le_of_lt ((div_pos_iff_of_pos_right (sq_pos_of_pos hdq_pos)).mp hQmax_div)
  have hest : EstimableD d (pFn q) q :=
    lower_estimable_at_q_all_d hd
      (R_lad := RladFn q) (α3 := α3Fn q) (cF := cFFn q) (β4 := β4Fn q)
      (E3 := E3Fn q) (E4 := E4Fn q) (Aeff := AeffFn q)
      hC2 hC3 hC4 hK hp0 hq0 hpq hqp_lt.le h4q_lt.le hθ34_lt.le
      hθ_pos hks_hi hdθ2_lo.le hθ2_top h1m3 h1m4 hε_pos.le hε_lt.le hη_pos hη_le
      hRmax_pos ((min_le_right _ _).trans (min_le_left _ _))
      hEmin_pos hEmin_le hEmax_top ((min_le_right _ _).trans (min_le_left _ _))
      hcool_sep hcool_R (by dsimp [C_R, C4_abs] at hstay_R; linarith)
      (by rw [hRlad_def]) (by rw [hα3_def]) (by rw [hcF_def]) (by rw [hβ4_def])
      (by rw [hE3_def]) (by rw [hE4_def]) (by rw [hAeff_def])
      hcF_pos.le (by rw [hBexp_def] at hEmin_eq; exact hEmin_eq) hQmin hQmax hsq_small.le hA_pos.le
  have hle_pCrit : pFn q ≤ pCritD d q := by
    by_contra hgt; push Not at hgt
    exact not_estimableD_of_gt_pCritD hd hq0 hq_lt_ks hgt hpq.le hest
  have hε_step : pKS_D d q + (cTriD d - ε) * (qStarD d - q) ^ 2 ≤ pFn q := by
    dsimp [pFn]; nlinarith only [hC_tgt_ge, sq_nonneg (qStarD d - q)]
  exact hε_step.trans hle_pCrit

end CataloguedProofsAllD.TricriticalCurvatureAllD
