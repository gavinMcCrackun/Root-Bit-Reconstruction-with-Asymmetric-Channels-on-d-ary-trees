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

/-!
# Unified All-`d ≥ 2` Phase-1 Global Trapping Engine & Tricritical Curvature Handoff

Factors out the shared Phase-1 analytical engine across D2, D3, and AllD (`d ≥ 4`):
resonant linear potential & off-KS `BoxLip` transfer, universal ladder/KS-proxy bounds,
KS-segment tightness, `phase1_trap_of_off_ks_step`, and the Phase-2 curvature handoff.
-/

namespace CataloguedProofsAllD.TricriticalPhase1TrapAllD

open scoped BigOperators Topology
open RootBitEstimationD
open CataloguedProofsAllD.CurvedWingDetachmentAllD
  (pKS_D qStarD pStarD pCritD sqrt_d_gt_one one_sub_inv_sqrt_d_pos sqrt3_bounds)
open CataloguedProofsAllD.BlackwellContinuityAllD
open CataloguedProofsAllD.PostEdgeLadderAllD
open CataloguedProofsAllD.TricriticalCurvatureAllD
open CataloguedProofsAllD.TricriticalPhase2AllD

/-! ### Part I: Resonant Linear Potential Bounds & Off-KS Rescaling Helpers -/

lemma linear_rgPhi_nonneg {d : ℕ} {p q a2 a3 a4 : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) (ht2 : statT p q ^ 2 ≤ 3) (ha2 : 0 ≤ a2) (ha4 : 0 ≤ a4)
    (hdisc : 3 * a3 ^ 2 ≤ 4 * a2 * a4) (n : ℕ) :
    0 ≤ a2 * edgeM2 d p q n - a3 * statT p q * edgeM3 d p q n + a4 * edgeM4 d p q n := by
  have hM2 := edgeM2_nonneg (d := d) hp0 hq0 hpq n; have hM4 := edgeM4_nonneg (d := d) hp0 hq0 hpq n
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul ht2
    (edgeM3_sq_le_M2_mul_M4 (d := d) hp0 hq0 hpq n) (sq_nonneg _) (by norm_num)) (sq_nonneg a3)
  have hsq : (a3 * statT p q * edgeM3 d p q n) ^ 2 ≤
      (a2 * edgeM2 d p q n + a4 * edgeM4 d p q n) ^ 2 := by
    nlinarith only [h1, mul_le_mul_of_nonneg_right hdisc (mul_nonneg hM2 hM4),
      sq_nonneg (a2 * edgeM2 d p q n - a4 * edgeM4 d p q n)]
  nlinarith only [hsq, show 0 ≤ a2 * edgeM2 d p q n + a4 * edgeM4 d p q n by positivity]

lemma linear_rgPhi_bounds {d : ℕ} {p q a2 a3 a4 : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) (hqp : q ≤ p) (h4q : p ≤ 4 * q) (hθ34 : 1 - p - q ≤ 3 / 4)
    (ht_lo : Real.sqrt 2 ≤ statT p q) (hε : statT p q ^ 2 - 2 ≤ 1 / 100)
    (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4) (hdisc : 3 * a3 ^ 2 ≤ 4 * a2 * a4) (n : ℕ) :
    0 ≤ a2 * edgeM2 d p q n - a3 * statT p q * edgeM3 d p q n + a4 * edgeM4 d p q n ∧
    a2 * edgeM2 d p q n - a3 * statT p q * edgeM3 d p q n + a4 * edgeM4 d p q n ≤
      (a2 + 4 * a3 + 4 * a4) * edgeM2 d p q n := by
  have ht0 : 0 ≤ statT p q := le_trans (Real.sqrt_nonneg 2) ht_lo
  have ht2 : statT p q ≤ 2 := by nlinarith only [hε, ht0]
  refine ⟨linear_rgPhi_nonneg hp0 hq0 hpq (by linarith) ha2 ha4 hdisc n, ?_⟩
  have hM2 := edgeM2_nonneg (d := d) hp0 hq0 hpq n
  have hM4 : edgeM4 d p q n ≤ 4 * edgeM2 d p q n := by
    unfold edgeM4 edgeM2 edgePhiX; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ => ?_
    have hxb := (tricritical_box_bounds (d := d) hp0 hq0 hpq hqp h4q hθ34 n 0 s s).2.1
    have hx2 : edgeX d p q n s ^ 2 ≤ 4 := by
      rw [← sq_abs]; nlinarith only [hxb, abs_nonneg (edgeX d p q n s)]
    dsimp only; linarith [mul_le_mul_of_nonneg_left
      (by nlinarith only [hx2, sq_nonneg (edgeX d p q n s)] :
        edgeX d p q n s ^ 4 ≤ 4 * edgeX d p q n s ^ 2)
      (edgeMu_pos (d := d) hp0 hq0 hpq n s).le]
  have hM3 : |edgeM3 d p q n| ≤ 2 * edgeM2 d p q n := by
    have hsq : |edgeM3 d p q n| ^ 2 ≤ (2 * edgeM2 d p q n) ^ 2 := by
      rw [sq_abs]; nlinarith only [edgeM3_sq_le_M2_mul_M4 (d := d) hp0 hq0 hpq n, hM4, hM2]
    nlinarith only [hsq, abs_nonneg (edgeM3 d p q n), hM2]
  have h3_abs : |a3 * statT p q * edgeM3 d p q n| ≤ 4 * a3 * edgeM2 d p q n := by
    rw [abs_mul, abs_mul, abs_of_nonneg ha3, abs_of_nonneg ht0, mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul ht2 hM3 (abs_nonneg _) (by norm_num)) ha3).trans_eq (by ring)
  linarith [(abs_le.mp h3_abs).1, mul_le_mul_of_nonneg_left hM4 ha4]

lemma rescale_box_lip_dist {t x y : ℝ} (ht_lo : Real.sqrt 2 ≤ t) (ht_hi : t ≤ 2)
    (hx : |x| ≤ 2) (hy : |y| ≤ 2) (hD : (1 / 4 : ℝ) ≤ 1 + x * y) :
    let lam := r0Tri / ((t + Real.sqrt (t ^ 2 + 4)) / 2)
    0 < lam ∧ lam ≤ 1 ∧ 1 - lam ≤ 2 * (t ^ 2 - 2) ∧ |lam * x| ≤ 2 ∧ |lam * y| ≤ 2 ∧
    (1 / 4 : ℝ) ≤ 1 + (lam * x) * (lam * y) ∧ |t - Real.sqrt 2| ≤ t ^ 2 - 2 ∧
    |t - Real.sqrt 2| + |x - lam * x| + |y - lam * y| ≤ 10 * (t ^ 2 - 2) := by
  have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by norm_num))
  have ⟨hlp, hl1, h1ml, _, _⟩ := rescale_lambda_q1_qd ht_lo ht_hi
  set lam := r0Tri / ((t + Real.sqrt (t ^ 2 + 4)) / 2)
  have hmul : ∀ z : ℝ, |z| ≤ 2 → |lam * z| ≤ 2 ∧ |z - lam * z| ≤ 2 * (1 - lam) := fun z hz =>
    ⟨by rw [abs_mul, abs_of_pos hlp]; nlinarith only [hlp, hl1, hz, abs_nonneg z],
     by rw [show z - lam * z = (1 - lam) * z by ring, abs_mul, abs_of_nonneg (by linarith)]
        nlinarith only [hl1, hz, abs_nonneg z]⟩
  have hD' : (1 / 4 : ℝ) ≤ 1 + (lam * x) * (lam * y) := by
    have hlam2 : 0 ≤ lam ^ 2 ∧ lam ^ 2 ≤ 1 := ⟨sq_nonneg _, pow_le_one₀ hlp.le hl1⟩
    rw [show 1 + (lam * x) * (lam * y) = 1 + lam ^ 2 * (x * y) by ring]
    rcases le_total 0 (x * y) with hxy | hxy
    · nlinarith only [mul_nonneg hlam2.1 hxy]
    · nlinarith only [hD, hlam2.2, hxy]
  have ht_d : |t - Real.sqrt 2| ≤ t ^ 2 - 2 := by
    rw [abs_of_nonneg (by linarith)]
    nlinarith only [h2_ge1, ht_lo,
      show t ^ 2 - 2 = (t - Real.sqrt 2) * (t + Real.sqrt 2) by nlinarith only [h2_sq]]
  exact ⟨hlp, hl1, h1ml, (hmul x hx).1, (hmul y hy).1, hD', ht_d,
    by linarith [(hmul x hx).2, (hmul y hy).2]⟩

lemma rescale_lin_xy_diff {t x y lam : ℝ} (ht_lo : Real.sqrt 2 ≤ t)
    (hx : |x| ≤ 2) (hy : |y| ≤ 2) (hl1 : lam ≤ 1) (h1ml : 1 - lam ≤ 2 * (t ^ 2 - 2))
    (ht_d : |t - Real.sqrt 2| ≤ t ^ 2 - 2) :
    2 * t * (x + y) - 2 * Real.sqrt 2 * (lam * x + lam * y) ≤ 40 * (t ^ 2 - 2) := by
  have h2_le2 : Real.sqrt 2 ≤ 2 :=
    (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 4)).trans_eq (by norm_num)
  have hε0 : 0 ≤ t ^ 2 - 2 := by
    nlinarith only [ht_lo, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  rw [show 2 * t * (x + y) - 2 * Real.sqrt 2 * (lam * x + lam * y) =
      2 * (t - Real.sqrt 2 * lam) * (x + y) by ring]
  have h1 : |t - Real.sqrt 2 * lam| ≤ 5 * (t ^ 2 - 2) := by
    rw [show t - Real.sqrt 2 * lam = (t - Real.sqrt 2) + Real.sqrt 2 * (1 - lam) by ring]
    have htri := abs_add_le (t - Real.sqrt 2) (Real.sqrt 2 * (1 - lam))
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2),
      abs_of_nonneg (show 0 ≤ 1 - lam by linarith)] at htri
    nlinarith only [htri, ht_d, h1ml, hl1, h2_le2, Real.sqrt_nonneg 2]
  have hxy : |x + y| ≤ 4 := (abs_add_le x y).trans (by linarith)
  have hprod := mul_le_mul h1 hxy (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hprod; linarith [(abs_le.mp hprod).2]

lemma exists_kernQ234_boxLip :
    ∃ LQ2 ≥ (0 : ℝ), ∃ LQ3 ≥ (0 : ℝ), ∃ LQ4 ≥ (0 : ℝ), ∃ MQ3 ≥ (0 : ℝ),
      ∀ {t x x' y y' B : ℝ}, Real.sqrt 2 ≤ t → t ≤ 2 →
        |x| ≤ 2 → |x'| ≤ 2 → |y| ≤ 2 → |y'| ≤ 2 →
        (1 / 4 : ℝ) ≤ 1 + x * y → (1 / 4 : ℝ) ≤ 1 + x' * y' →
        |t - Real.sqrt 2| + |x - x'| + |y - y'| ≤ B →
        |kernQ2 t x y - kernQ2 (Real.sqrt 2) x' y'| ≤ LQ2 * B ∧
        |kernQ3 t x y - kernQ3 (Real.sqrt 2) x' y'| ≤ LQ3 * B ∧
        |kernQ4 t x y - kernQ4 (Real.sqrt 2) x' y'| ≤ LQ4 * B ∧
        |kernQ3 (Real.sqrt 2) x' y'| ≤ MQ3 := by
  rcases boxLip_kernQ2 with ⟨_, ⟨LQ2, hLQ2, hLip2⟩⟩
  rcases boxLip_kernQ3 with ⟨⟨MQ3, hMQ3, hB3⟩, ⟨LQ3, hLQ3, hLip3⟩⟩
  rcases boxLip_kernQ4 with ⟨_, ⟨LQ4, hLQ4, hLip4⟩⟩
  have h2_le2 : Real.sqrt 2 ≤ 2 :=
    (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 4)).trans_eq (by norm_num)
  refine ⟨LQ2, hLQ2, LQ3, hLQ3, LQ4, hLQ4, MQ3, hMQ3,
    fun {t _ _ _ _ _} ht_lo ht_hi hx hx' hy hy' hD hD' hB => ?_⟩
  have ht0 : 0 ≤ t := le_trans (Real.sqrt_nonneg 2) ht_lo
  exact ⟨(hLip2 _ _ _ _ _ _ ht0 ht_hi (Real.sqrt_nonneg 2) h2_le2 hx hx' hy hy' hD hD').trans
      (mul_le_mul_of_nonneg_left hB hLQ2),
    (hLip3 _ _ _ _ _ _ ht0 ht_hi (Real.sqrt_nonneg 2) h2_le2 hx hx' hy hy' hD hD').trans
      (mul_le_mul_of_nonneg_left hB hLQ3),
    (hLip4 _ _ _ _ _ _ ht0 ht_hi (Real.sqrt_nonneg 2) h2_le2 hx hx' hy hy' hD hD').trans
      (mul_le_mul_of_nonneg_left hB hLQ4),
    hB3 _ _ _ (Real.sqrt_nonneg 2) h2_le2 hx' hy' hD'⟩

lemma kernQ2_off_ks_transfer {t x y lam cx cy LQ2 : ℝ}
    (ht_lo : Real.sqrt 2 ≤ t) (hcx : 0 ≤ cx) (hcy : 0 ≤ cy)
    (hx : |x| ≤ 2) (hy : |y| ≤ 2) (hlp : 0 < lam) (hl1 : lam ≤ 1)
    (h1ml : 1 - lam ≤ 2 * (t ^ 2 - 2)) (ht_d : |t - Real.sqrt 2| ≤ t ^ 2 - 2)
    (hLip2 : |kernQ2 t x y - kernQ2 (Real.sqrt 2) (lam * x) (lam * y)| ≤ LQ2 * (10 * (t ^ 2 - 2)))
    (hI0 : kernQ2 (Real.sqrt 2) (lam * x) (lam * y) ≤
      -2 * Real.sqrt 2 * (lam * x + lam * y) + cx * (lam * x) ^ 2 + cy * (lam * y) ^ 2) :
    kernQ2 t x y ≤ -2 * t * (x + y) + cx * x ^ 2 + cy * y ^ 2 +
      (10 * LQ2 + 40 + 1) * (t ^ 2 - 2) := by
  have hε0 : 0 ≤ t ^ 2 - 2 := by
    nlinarith only [ht_lo, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hlam2 : lam ^ 2 ≤ 1 := pow_le_one₀ hlp.le hl1
  have hsq : ∀ {c z : ℝ}, 0 ≤ c → c * (lam * z) ^ 2 ≤ c * z ^ 2 := fun {_ z} hc =>
    mul_le_mul_of_nonneg_left (by rw [mul_pow]; nlinarith only [hlam2, sq_nonneg z]) hc
  linarith [hI0, (abs_le.mp hLip2).2, rescale_lin_xy_diff ht_lo hx hy hl1 h1ml ht_d,
    hsq (z := x) hcx, hsq (z := y) hcy, hε0, show (10 * LQ2 + 40 + 1) * (t ^ 2 - 2) =
      LQ2 * (10 * (t ^ 2 - 2)) + 40 * (t ^ 2 - 2) + (t ^ 2 - 2) by ring]

lemma kernQ234_lincomb_diff_le {c2 c3 c4 M2 M3 M4 t x y x' y' B LQ2 LQ3 LQ4 MQ3 : ℝ}
    (hc2 : |c2| ≤ M2) (hc3_nn : 0 ≤ c3) (hc3 : c3 ≤ M3) (hc4 : |c4| ≤ M4)
    (ht_lo : Real.sqrt 2 ≤ t) (ht_hi : t ≤ 2) (ht_d : |t - Real.sqrt 2| ≤ t ^ 2 - 2)
    (hlip2 : |kernQ2 t x y - kernQ2 (Real.sqrt 2) x' y'| ≤ LQ2 * B)
    (hlip3 : |kernQ3 t x y - kernQ3 (Real.sqrt 2) x' y'| ≤ LQ3 * B)
    (hlip4 : |kernQ4 t x y - kernQ4 (Real.sqrt 2) x' y'| ≤ LQ4 * B)
    (hb3 : |kernQ3 (Real.sqrt 2) x' y'| ≤ MQ3) :
    (c2 * kernQ2 t x y - c3 * t * kernQ3 t x y + c4 * kernQ4 t x y) -
    (c2 * kernQ2 (Real.sqrt 2) x' y' - c3 * Real.sqrt 2 * kernQ3 (Real.sqrt 2) x' y' +
      c4 * kernQ4 (Real.sqrt 2) x' y') ≤
    (M2 * LQ2 + 2 * M3 * LQ3 + M4 * LQ4) * B + M3 * MQ3 * (t ^ 2 - 2) := by
  have hε0 : 0 ≤ t ^ 2 - 2 := by
    nlinarith only [ht_lo, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have h2 : c2 * (kernQ2 t x y - kernQ2 (Real.sqrt 2) x' y') ≤ M2 * (LQ2 * B) :=
    (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul hc2 hlip2 (abs_nonneg _) ((abs_nonneg _).trans hc2))
  have h4 : c4 * (kernQ4 t x y - kernQ4 (Real.sqrt 2) x' y') ≤ M4 * (LQ4 * B) :=
    (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul hc4 hlip4 (abs_nonneg _) ((abs_nonneg _).trans hc4))
  have h3a : |-(c3 * t) * (kernQ3 t x y - kernQ3 (Real.sqrt 2) x' y')| ≤ 2 * M3 * (LQ3 * B) := by
    rw [abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hc3_nn (by linarith [Real.sqrt_nonneg 2]))]
    exact mul_le_mul (by nlinarith only [hc3_nn, hc3, ht_lo, ht_hi, Real.sqrt_nonneg 2]) hlip3
      (abs_nonneg _) (by linarith)
  have h3b : |c3 * (t - Real.sqrt 2) * kernQ3 (Real.sqrt 2) x' y'| ≤ M3 * MQ3 * (t ^ 2 - 2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hc3_nn]
    exact (mul_le_mul (mul_le_mul hc3 ht_d (abs_nonneg _) (by linarith)) hb3 (abs_nonneg _)
      (by nlinarith only [hc3_nn, hc3, hε0])).trans_eq (by ring)
  linarith [h2, h4, (abs_le.mp h3a).2, (abs_le.mp h3b).1,
    show (c2 * kernQ2 t x y - c3 * t * kernQ3 t x y + c4 * kernQ4 t x y) -
        (c2 * kernQ2 (Real.sqrt 2) x' y' - c3 * Real.sqrt 2 * kernQ3 (Real.sqrt 2) x' y' +
          c4 * kernQ4 (Real.sqrt 2) x' y') =
      c2 * (kernQ2 t x y - kernQ2 (Real.sqrt 2) x' y') +
      (-(c3 * t) * (kernQ3 t x y - kernQ3 (Real.sqrt 2) x' y') -
        c3 * (t - Real.sqrt 2) * kernQ3 (Real.sqrt 2) x' y') +
      c4 * (kernQ4 t x y - kernQ4 (Real.sqrt 2) x' y') by ring,
    show (M2 * LQ2 + 2 * M3 * LQ3 + M4 * LQ4) * B + M3 * MQ3 * (t ^ 2 - 2) =
      M2 * (LQ2 * B) + (2 * M3 * (LQ3 * B) + M3 * MQ3 * (t ^ 2 - 2)) + M4 * (LQ4 * B) by ring]

lemma edgeM2_weighted_quad_bounds {d : ℕ} {p q c3 c4 lo hi : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) {n : ℕ} (hM2_pos : 0 < edgeM2 d p q n)
    (hpt : ∀ s : DTree d n,
      lo ≤ c4 * edgeX d p q n s ^ 2 + c3 * edgeX d p q n s ∧
      c4 * edgeX d p q n s ^ 2 + c3 * edgeX d p q n s ≤ hi) :
    lo ≤ (c3 * edgeM3 d p q n + c4 * edgeM4 d p q n) / edgeM2 d p q n ∧
    (c3 * edgeM3 d p q n + c4 * edgeM4 d p q n) / edgeM2 d p q n ≤ hi := by
  have hrew : c3 * edgeM3 d p q n + c4 * edgeM4 d p q n =
      ∑ s : DTree d n, (edgeMu d p q n s * edgeX d p q n s ^ 2) *
        (c4 * edgeX d p q n s ^ 2 + c3 * edgeX d p q n s) := by
    unfold edgeM3 edgeM4 edgePhiX; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hwt : ∀ s, 0 ≤ edgeMu d p q n s * edgeX d p q n s ^ 2 := fun s =>
    mul_nonneg (edgeMu_pos (d := d) hp0 hq0 hpq n s).le (sq_nonneg _)
  have hM2_def : edgeM2 d p q n = ∑ s : DTree d n, edgeMu d p q n s * edgeX d p q n s ^ 2 := rfl
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hM2_pos, hrew, hM2_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun s _ =>
      (mul_le_mul_of_nonneg_right (hpt s).1 (hwt s)).trans_eq (by ring)
  · rw [div_le_iff₀ hM2_pos, hrew, hM2_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun s _ =>
      (mul_le_mul_of_nonneg_left (hpt s).2 (hwt s)).trans_eq (by ring)

/-! ### Part II: Universal Ladder Moment Bounds & Bilinear `ladderD` Helpers -/

lemma ladderMk_two_le_one {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n k : ℕ) : ladderMk d p q n k 2 ≤ 1 := by
  have ⟨hA1, hA0⟩ := ladderMu_sum_and_mean (d := d) hp0 hq0 hpq n k
  have h0 : 0 ≤ ∑ a : LadderState d n k, ladderMu d p q n k a *
      (1 + statT p q * ladderX d p q n k a - ladderX d p q n k a ^ 2) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (ladderMu_pos (d := d) hp0 hq0 hpq n k a).le
      (ladderX_support_q1_general hp0 hq0 hpq n k a)
  rw [show ∑ a : LadderState d n k, ladderMu d p q n k a *
        (1 + statT p q * ladderX d p q n k a - ladderX d p q n k a ^ 2) =
      (∑ a, ladderMu d p q n k a) + statT p q * (∑ a, ladderMu d p q n k a * ladderX d p q n k a) -
      ladderMk d p q n k 2 by
    unfold ladderMk; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring, hA1, hA0] at h0; linarith

lemma ladderD_two_abs_le {d : ℕ} {p q C2 : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hqp : q ≤ p) (h4q : p ≤ 4 * q) (hθ34 : 1 - p - q ≤ 3 / 4)
    (hK2 : ∀ t x y : ℝ, 0 ≤ t → t ≤ 2 → |x| ≤ 2 → |y| ≤ 2 → (1 / 4 : ℝ) ≤ 1 + x * y →
      |kernQ2 t x y| ≤ C2) (n k : ℕ) :
    |ladderD d p q n k 2| ≤ C2 * ladderMk d p q n k 2 * edgeM2 d p q n := by
  rw [ladderD_eq_sum_k2 hp0 hq0 hpq n k]
  calc |∑ a, ∑ b, _|
      ≤ ∑ a : LadderState d n k, ∑ b : DTree d n, C2 *
          ((ladderMu d p q n k a * ladderX d p q n k a ^ 2) *
            (edgeMu d p q n b * edgeX d p q n b ^ 2)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => by
            have hb := tricritical_box_bounds (d := d) hp0 hq0 hpq hqp h4q hθ34 n k a b
            have hμ := mul_nonneg (ladderMu_pos (d := d) hp0 hq0 hpq n k a).le
              (edgeMu_pos (d := d) hp0 hq0 hpq n b).le
            have hsq := mul_nonneg (sq_nonneg (ladderX d p q n k a)) (sq_nonneg (edgeX d p q n b))
            rw [abs_mul, abs_of_nonneg hμ, abs_mul, abs_of_nonneg hsq, ← mul_assoc]
            exact (mul_le_mul_of_nonneg_left
              (hK2 _ _ _ hb.2.2.1 hb.2.2.2.1 hb.1 hb.2.1 hb.2.2.2.2) (mul_nonneg hμ hsq)).trans_eq
              (by ring)))
    _ = C2 * ladderMk d p q n k 2 * edgeM2 d p q n := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        change C2 * (ladderMk d p q n k 2 * edgeM2 d p q n) = _; ring

lemma ladderMk_two_le_linear_of_small {d m : ℕ} {p q C2 : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hqp : q ≤ p) (h4q : p ≤ 4 * q) (hθ34 : 1 - p - q ≤ 3 / 4) (hC2 : 0 ≤ C2)
    (hK2 : ∀ t x y : ℝ, 0 ≤ t → t ≤ 2 → |x| ≤ 2 → |y| ≤ 2 → (1 / 4 : ℝ) ≤ 1 + x * y →
      |kernQ2 t x y| ≤ C2)
    {n : ℕ} (hsm : 2 * (m : ℝ) * C2 * edgeM2 d p q n ≤ 1) :
    ∀ k < m, ladderMk d p q n k 2 ≤ 2 * ((k : ℝ) + 1) * edgeM2 d p q n := by
  have hM2 := edgeM2_nonneg (d := d) hp0 hq0 hpq n
  intro k; induction k with
  | zero => intro _; change edgeM2 d p q n ≤ _; simp; linarith
  | succ k ih =>
      intro hk; have ih' := ih (by omega)
      have hD := (le_abs_self (ladderD d p q n k 2)).trans
        (ladderD_two_abs_le hp0 hq0 hpq hqp h4q hθ34 hK2 n k)
      have hrec : ladderMk d p q n (k + 1) 2 =
          ladderMk d p q n k 2 + edgeM2 d p q n + ladderD d p q n k 2 := by
        unfold ladderD edgeM2; ring
      have hsm_k : 2 * ((k : ℝ) + 1) * C2 * edgeM2 d p q n ≤ 1 := by
        have hk1 : ((k : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast (show k + 1 ≤ m by omega)
        linarith [mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hk1 (by norm_num : (0 : ℝ) ≤ 2)) (mul_nonneg hC2 hM2)]
      push_cast; linarith [hrec, hD, ih',
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ih' hC2) hM2,
        mul_le_mul_of_nonneg_right hsm_k hM2]

lemma ladderMk_two_le_two_mul_C2 {d m : ℕ} {p q C2 : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hqp : q ≤ p) (h4q : p ≤ 4 * q) (hθ34 : 1 - p - q ≤ 3 / 4) (hC2 : 1 ≤ C2)
    (hK2 : ∀ t x y : ℝ, 0 ≤ t → t ≤ 2 → |x| ≤ 2 → |y| ≤ 2 → (1 / 4 : ℝ) ≤ 1 + x * y →
      |kernQ2 t x y| ≤ C2) (n k : ℕ) (hk : k < m) :
    ladderMk d p q n k 2 ≤ 2 * (m : ℝ) * C2 * edgeM2 d p q n := by
  by_cases hsm : 2 * (m : ℝ) * C2 * edgeM2 d p q n ≤ 1
  · have hlin := ladderMk_two_le_linear_of_small hp0 hq0 hpq hqp h4q hθ34 (by linarith) hK2 hsm k hk
    have hk_le : ((k : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast hk
    have hM2 := edgeM2_nonneg (d := d) hp0 hq0 hpq n
    linarith [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hk_le (by norm_num : (0 : ℝ) ≤ 2)) hM2,
      mul_le_mul_of_nonneg_left hC2 (show 0 ≤ 2 * (m : ℝ) * edgeM2 d p q n by positivity)]
  · push Not at hsm; exact (ladderMk_two_le_one hp0 hq0 hpq n k).trans hsm.le

lemma edgeM2_succ_le_two_mul_of_small {d : ℕ} (hd : 2 ≤ d) {p q C2 : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hqp : q ≤ p) (h4q : p ≤ 4 * q) (hθ34 : 1 - p - q ≤ 3 / 4)
    (hks_hi : (d : ℝ) * (1 - p - q) ^ 2 ≤ 1) (hC2 : 0 ≤ C2)
    (hK2 : ∀ t x y : ℝ, 0 ≤ t → t ≤ 2 → |x| ≤ 2 → |y| ≤ 2 → (1 / 4 : ℝ) ≤ 1 + x * y →
      |kernQ2 t x y| ≤ C2)
    {n : ℕ} (hsm : 2 * (d : ℝ) * C2 * edgeM2 d p q n ≤ 1) :
    edgeM2 d p q (n + 1) ≤ 2 * edgeM2 d p q n := by
  have hM2 := edgeM2_nonneg (d := d) hp0 hq0 hpq n
  have hMk := ladderMk_two_le_linear_of_small hp0 hq0 hpq hqp h4q hθ34 hC2 hK2 hsm
    (d - 1) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hMk
  change edgePhiX d p q (fun x => x ^ 2) (n + 1) ≤ _
  rw [edgePhiX_succ_eq_ladderMk_general (by omega) hp0 hq0 hpq n 2]
  linarith [mul_le_mul_of_nonneg_left hMk (sq_nonneg (1 - p - q)),
    mul_le_mul_of_nonneg_right hks_hi (show 0 ≤ 2 * edgeM2 d p q n by positivity)]

lemma ladderD_lincomb_eq_sum {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n k : ℕ) (c2 c3 c4 : ℝ) :
    c2 * ladderD d p q n k 2 + c3 * ladderD d p q n k 3 + c4 * ladderD d p q n k 4 =
      ∑ a : LadderState d n k, ∑ b : DTree d n,
        ladderMu d p q n k a * edgeMu d p q n b *
          (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 *
            (c2 * kernQ2 (statT p q) (ladderX d p q n k a) (edgeX d p q n b) +
              c3 * kernQ3 (statT p q) (ladderX d p q n k a) (edgeX d p q n b) +
              c4 * kernQ4 (statT p q) (ladderX d p q n k a) (edgeX d p q n b))) := by
  rw [ladderD_eq_sum_k2 hp0 hq0 hpq n k, ladderD_eq_sum_k3 hp0 hq0 hpq n k,
    ladderD_eq_sum_k4 hp0 hq0 hpq n k]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma ladderD_lincomb_le_const {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n k : ℕ) (c2 c3 c4 C : ℝ)
    (hpt : ∀ (a : LadderState d n k) (b : DTree d n),
      c2 * kernQ2 (statT p q) (ladderX d p q n k a) (edgeX d p q n b) +
        c3 * kernQ3 (statT p q) (ladderX d p q n k a) (edgeX d p q n b) +
        c4 * kernQ4 (statT p q) (ladderX d p q n k a) (edgeX d p q n b) ≤ C) :
    c2 * ladderD d p q n k 2 + c3 * ladderD d p q n k 3 + c4 * ladderD d p q n k 4 ≤
      C * (ladderMk d p q n k 2 * edgeM2 d p q n) := by
  rw [ladderD_lincomb_eq_sum hp0 hq0 hpq n k c2 c3 c4]
  calc _
      ≤ ∑ a : LadderState d n k, ∑ b : DTree d n, C *
          ((ladderMu d p q n k a * ladderX d p q n k a ^ 2) *
            (edgeMu d p q n b * edgeX d p q n b ^ 2)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
          have hwt : 0 ≤ ladderMu d p q n k a * edgeMu d p q n b *
              (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2) :=
            mul_nonneg (mul_nonneg (ladderMu_pos (d := d) hp0 hq0 hpq n k a).le
              (edgeMu_pos (d := d) hp0 hq0 hpq n b).le) (by positivity)
          rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_left (hpt a b) hwt).trans_eq (by ring)
    _ = C * (ladderMk d p q n k 2 * edgeM2 d p q n) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl

lemma ladderD_two_le_quad_bound {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n k : ℕ) (a1 b1 a2 b2 c0 : ℝ)
    (hpt : ∀ (a : LadderState d n k) (b : DTree d n),
      kernQ2 (statT p q) (ladderX d p q n k a) (edgeX d p q n b) ≤
        a1 * ladderX d p q n k a + b1 * edgeX d p q n b +
        a2 * ladderX d p q n k a ^ 2 + b2 * edgeX d p q n b ^ 2 + c0) :
    ladderD d p q n k 2 ≤
      (a1 * ladderMk d p q n k 3 + a2 * ladderMk d p q n k 4) * edgeM2 d p q n +
      (b1 * edgeM3 d p q n + b2 * edgeM4 d p q n) * ladderMk d p q n k 2 +
      c0 * (ladderMk d p q n k 2 * edgeM2 d p q n) := by
  rw [ladderD_eq_sum_k2 hp0 hq0 hpq n k]
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpt a b) (by positivity))
      (mul_nonneg (ladderMu_pos (d := d) hp0 hq0 hpq n k a).le
        (edgeMu_pos (d := d) hp0 hq0 hpq n b).le)).trans_eq ?_
  have hs : ∀ a b, ladderMu d p q n k a * edgeMu d p q n b *
      (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 *
        (a1 * ladderX d p q n k a + b1 * edgeX d p q n b +
          a2 * ladderX d p q n k a ^ 2 + b2 * edgeX d p q n b ^ 2 + c0)) =
      a1 * (ladderMu d p q n k a * ladderX d p q n k a ^ 3 *
        (edgeMu d p q n b * edgeX d p q n b ^ 2)) +
      b1 * (ladderMu d p q n k a * ladderX d p q n k a ^ 2 *
        (edgeMu d p q n b * edgeX d p q n b ^ 3)) +
      a2 * (ladderMu d p q n k a * ladderX d p q n k a ^ 4 *
        (edgeMu d p q n b * edgeX d p q n b ^ 2)) +
      b2 * (ladderMu d p q n k a * ladderX d p q n k a ^ 2 *
        (edgeMu d p q n b * edgeX d p q n b ^ 4)) +
      c0 * (ladderMu d p q n k a * ladderX d p q n k a ^ 2 *
        (edgeMu d p q n b * edgeX d p q n b ^ 2)) := fun _ _ => by ring
  simp_rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  change a1 * (ladderMk d p q n k 3 * edgeM2 d p q n) +
    b1 * (ladderMk d p q n k 2 * edgeM3 d p q n) + a2 * (ladderMk d p q n k 4 * edgeM2 d p q n) +
    b2 * (ladderMk d p q n k 2 * edgeM4 d p q n) + c0 * (ladderMk d p q n k 2 * edgeM2 d p q n) = _
  ring

/-! ### Part III: Universal KS-Proxy Moment Comparison (`d ≥ 2`) -/

noncomputable def ksProxyM2 (d : ℕ) (p q : ℝ) (n : ℕ) : ℝ :=
  (1 / (d : ℝ)) * ladderMk d p q n (d - 1) 2
noncomputable def ksProxyM3 (d : ℕ) (p q : ℝ) (n : ℕ) : ℝ :=
  (1 / ((d : ℝ) * Real.sqrt (d : ℝ))) * ladderMk d p q n (d - 1) 3
noncomputable def ksProxyM4 (d : ℕ) (p q : ℝ) (n : ℕ) : ℝ :=
  (1 / (d : ℝ) ^ 2) * ladderMk d p q n (d - 1) 4

private lemma edgeM234_succ_eq_ksProxy {d : ℕ} (hd : 2 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (n : ℕ) :
    let Δ := 1 - (d : ℝ) * (1 - p - q) ^ 2
    edgeM2 d p q (n + 1) = (1 - Δ) * ksProxyM2 d p q n ∧
    edgeM3 d p q (n + 1) = (1 - Δ) * Real.sqrt (1 - Δ) * ksProxyM3 d p q n ∧
    edgeM4 d p q (n + 1) = (1 - Δ) ^ 2 * ksProxyM4 d p q n := by
  intro Δ; have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hsd_ne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  have h1mΔ : 1 - Δ = (d : ℝ) * (1 - p - q) ^ 2 := by dsimp [Δ]; ring
  have hsq : Real.sqrt (1 - Δ) = Real.sqrt (d : ℝ) * (1 - p - q) := by
    rw [h1mΔ, Real.sqrt_mul hd_pos.le, Real.sqrt_sq (by linarith)]
  refine ⟨?_, ?_, ?_⟩
  · change edgePhiX d p q (fun x => x ^ 2) (n + 1) = _
    rw [edgePhiX_succ_eq_ladderMk_general (by omega) hp0 hq0 hpq n 2, h1mΔ]
    unfold ksProxyM2; field_simp [hd_pos.ne']
  · change edgePhiX d p q (fun x => x ^ 3) (n + 1) = _
    rw [edgePhiX_succ_eq_ladderMk_general (by omega) hp0 hq0 hpq n 3, hsq, h1mΔ]
    unfold ksProxyM3; field_simp [hd_pos.ne', hsd_ne]
  · change edgePhiX d p q (fun x => x ^ 4) (n + 1) = _
    rw [edgePhiX_succ_eq_ladderMk_general (by omega) hp0 hq0 hpq n 4, h1mΔ]
    unfold ksProxyM4; field_simp [hd_pos.ne']

lemma edgeM234_succ_eq_ksProxy_of_ks {d : ℕ} (hd : 2 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hKS : (d : ℝ) * (1 - p - q) ^ 2 = 1) (n : ℕ) :
    edgeM2 d p q (n + 1) = ksProxyM2 d p q n ∧ edgeM3 d p q (n + 1) = ksProxyM3 d p q n ∧
    edgeM4 d p q (n + 1) = ksProxyM4 d p q n := by
  have ⟨h2, h3, h4⟩ := edgeM234_succ_eq_ksProxy hd hp0 hq0 hpq n
  rw [hKS] at h2 h3 h4; exact ⟨by linarith, by simpa using h3, by linarith⟩

lemma ksProxyM2_pos {d : ℕ} (hd : 2 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) {n : ℕ} (hM2'_pos : 0 < edgeM2 d p q (n + 1)) :
    0 < ksProxyM2 d p q n := by
  have hrel := (edgeM234_succ_eq_ksProxy hd hp0 hq0 hpq n).1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hdθ : 0 < (d : ℝ) * (1 - p - q) ^ 2 := mul_pos hd_pos (sq_pos_of_pos (by linarith))
  exact pos_of_mul_pos_right (by linarith : 0 < (1 - (1 - (d : ℝ) * (1 - p - q) ^ 2)) *
    ksProxyM2 d p q n) (by linarith)

lemma ksProxyM2_sub {d : ℕ} (hd : 2 ≤ d) (p q : ℝ) (n : ℕ) :
    ksProxyM2 d p q n - edgeM2 d p q n =
      (1 / (d : ℝ)) * ∑ i ∈ Finset.range (d - 1), ladderD d p q n i 2 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold ksProxyM2; rw [ladderMk_eq_telescope d p q n 2 (d - 1), Nat.cast_sub (by omega : 1 ≤ d)]
  change (1 / (d : ℝ)) * (((d : ℝ) - 1 + 1) * edgeM2 d p q n + _) - edgeM2 d p q n = _
  field_simp [hd_ne]; ring

lemma ksProxyM3_sub {d : ℕ} (hd : 2 ≤ d) (p q : ℝ) (n : ℕ) :
    ksProxyM3 d p q n - edgeM3 d p q n =
      (1 / Real.sqrt (d : ℝ) - 1) * edgeM3 d p q n +
      (1 / ((d : ℝ) * Real.sqrt (d : ℝ))) * ∑ i ∈ Finset.range (d - 1), ladderD d p q n i 3 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hsd_ne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  unfold ksProxyM3; rw [ladderMk_eq_telescope d p q n 3 (d - 1), Nat.cast_sub (by omega : 1 ≤ d)]
  change (1 / ((d : ℝ) * Real.sqrt (d : ℝ))) *
      (((d : ℝ) - 1 + 1) * edgeM3 d p q n + _) - edgeM3 d p q n = _
  field_simp [hd_pos.ne', hsd_ne]; ring

lemma ksProxyM4_sub {d : ℕ} (hd : 2 ≤ d) (p q : ℝ) (n : ℕ) :
    ksProxyM4 d p q n - edgeM4 d p q n =
      (1 / (d : ℝ) - 1) * edgeM4 d p q n +
      (1 / (d : ℝ) ^ 2) * ∑ i ∈ Finset.range (d - 1), ladderD d p q n i 4 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold ksProxyM4; rw [ladderMk_eq_telescope d p q n 4 (d - 1), Nat.cast_sub (by omega : 1 ≤ d)]
  change (1 / (d : ℝ) ^ 2) * (((d : ℝ) - 1 + 1) * edgeM4 d p q n + _) - edgeM4 d p q n = _
  field_simp [hd_ne]; ring

/-- Universal off-KS vs KS-proxy resonant gap: `log M₂' + Φ' ≤ log M₂^{KS} + Φ^{KS} + 128 Δ`. -/
lemma resonant_rgLogPsi_le_ksProxy {d : ℕ} (hd : 2 ≤ d) {p q a2 a4 : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hqp : q ≤ p) (h4q : p ≤ 4 * q)
    (hθ34 : 1 - p - q ≤ 3 / 4) (hks_hi : (d : ℝ) * (1 - p - q) ^ 2 ≤ 1)
    (ht_le2 : statT p q ≤ 2) (ha2 : 0 ≤ a2) (ha4 : 0 ≤ a4)
    {n : ℕ} (hM2'_pos : 0 < edgeM2 d p q (n + 1)) :
    let Δ := 1 - (d : ℝ) * (1 - p - q) ^ 2
    let h3 := 2 * Real.sqrt (d : ℝ) * (1 + Real.sqrt (d : ℝ)) * statT p q
    Real.log (edgeM2 d p q (n + 1)) +
      (a2 * edgeM2 d p q (n + 1) - h3 * edgeM3 d p q (n + 1) + a4 * edgeM4 d p q (n + 1)) ≤
    Real.log (ksProxyM2 d p q n) +
      (a2 * ksProxyM2 d p q n - h3 * ksProxyM3 d p q n + a4 * ksProxyM4 d p q n) +
      128 * Δ := by
  intro Δ h3
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hsd_sq : Real.sqrt (d : ℝ) ^ 2 = d := Real.sq_sqrt hd_pos.le
  have ht0 : 0 ≤ statT p q := statT_nonneg hp0 hq0 hqp; have hΔ0 : 0 ≤ Δ := by dsimp [Δ]; linarith
  have hΔ_lt1 : Δ < 1 := by
    have : 0 < (d : ℝ) * (1 - p - q) ^ 2 := mul_pos hd_pos (sq_pos_of_pos (by linarith))
    dsimp [Δ]; linarith
  have ⟨hM2_rel, hM3_rel, hM4_rel⟩ := edgeM234_succ_eq_ksProxy hd hp0 hq0 hpq n
  have hM2_cmp : edgeM2 d p q (n + 1) ≤ ksProxyM2 d p q n := by
    rw [hM2_rel]; nlinarith only [hΔ0, ksProxyM2_pos hd hp0 hq0 hpq hM2'_pos]
  have hM4_cmp : edgeM4 d p q (n + 1) ≤ ksProxyM4 d p q n := by
    have hnn : 0 ≤ ksProxyM4 d p q n := mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ =>
      mul_nonneg (ladderMu_pos (d := d) hp0 hq0 hpq n (d - 1) a).le (by positivity))
    rw [hM4_rel]; nlinarith only [pow_le_one₀ (by linarith : 0 ≤ 1 - Δ) (by linarith) (n := 2), hnn]
  have hM3_ks_abs : |ksProxyM3 d p q n| ≤ 8 / ((d : ℝ) * Real.sqrt (d : ℝ)) := by
    unfold ksProxyM3; rw [abs_mul, abs_of_pos (by positivity), one_div_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc |ladderMk d p q n (d - 1) 3|
        ≤ ∑ a, ladderMu d p q n (d - 1) a * 8 :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => by
            have hxa := (tricritical_box_bounds (d := d) hp0 hq0 hpq hqp h4q hθ34 n (d - 1) a
              (dTreeZero d n)).1
            rw [abs_mul, abs_of_nonneg (ladderMu_pos (d := d) hp0 hq0 hpq n (d - 1) a).le, abs_pow]
            exact mul_le_mul_of_nonneg_left
              ((pow_le_pow_left₀ (abs_nonneg _) hxa 3).trans (by norm_num))
              (ladderMu_pos (d := d) hp0 hq0 hpq n (d - 1) a).le)
      _ = 8 := by
          rw [← Finset.sum_mul, (ladderMu_sum_and_mean (d := d) hp0 hq0 hpq n (d - 1)).1, one_mul]
  have h1m_fac : 0 ≤ 1 - (1 - Δ) * Real.sqrt (1 - Δ) ∧
      1 - (1 - Δ) * Real.sqrt (1 - Δ) ≤ 2 * Δ := by
    have hle : Real.sqrt (1 - Δ) ≤ 1 :=
      (Real.sqrt_le_sqrt (by linarith : 1 - Δ ≤ 1)).trans_eq Real.sqrt_one
    have hge : 1 - Δ ≤ Real.sqrt (1 - Δ) := (Real.sqrt_sq (by linarith : 0 ≤ 1 - Δ)).symm.trans_le
      (Real.sqrt_le_sqrt (by nlinarith only [hΔ0, hΔ_lt1]))
    exact ⟨by nlinarith only [hΔ0, hΔ_lt1, hle, Real.sqrt_nonneg (1 - Δ)],
      by nlinarith only [hΔ0, hΔ_lt1, hge, Real.sqrt_nonneg (1 - Δ)]⟩
  have hM3_diff : -h3 * (edgeM3 d p q (n + 1) - ksProxyM3 d p q n) ≤ 128 * Δ := by
    rw [show -h3 * (edgeM3 d p q (n + 1) - ksProxyM3 d p q n) =
      (h3 * (1 - (1 - Δ) * Real.sqrt (1 - Δ))) * ksProxyM3 d p q n by rw [hM3_rel]; ring]
    have hh3_nn : 0 ≤ h3 := by dsimp [h3]; positivity
    have hh3_le : h3 ≤ 4 * Real.sqrt (d : ℝ) * (1 + Real.sqrt (d : ℝ)) := by
      dsimp [h3]; linarith [mul_le_mul_of_nonneg_left ht_le2
        (show 0 ≤ 2 * Real.sqrt (d : ℝ) * (1 + Real.sqrt (d : ℝ)) by positivity)]
    have h1 := (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg hh3_nn h1m_fac.1)).trans
      (mul_le_mul (mul_le_mul hh3_le h1m_fac.2 h1m_fac.1 (by positivity)) hM3_ks_abs
        (abs_nonneg _) (by positivity))
    have hrat : (1 + Real.sqrt (d : ℝ)) / (d : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hd_pos]; nlinarith only [hsd_sq, hd_ge2, hsd_pos]
    linarith [h1,
      show (4 * Real.sqrt (d : ℝ) * (1 + Real.sqrt (d : ℝ)) * (2 * Δ)) *
        (8 / ((d : ℝ) * Real.sqrt (d : ℝ))) = 64 * ((1 + Real.sqrt (d : ℝ)) / (d : ℝ)) * Δ by
        field_simp [hd_pos.ne', hsd_pos.ne']; ring,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat (by norm_num : (0 : ℝ) ≤ 64)) hΔ0]
  linarith [Real.log_le_log hM2'_pos hM2_cmp, mul_le_mul_of_nonneg_left hM2_cmp ha2,
    mul_le_mul_of_nonneg_left hM4_cmp ha4, hM3_diff]

/-! ### Part IV: Closed KS-Segment Tightness & Continuity at `qStarD d` -/

theorem not_estimableD_ks_closed_segment_of_step {d : ℕ}
    (rgPhi : ℝ → ℝ → ℕ → ℝ) {c_ks : ℝ} (hc_ks : 0 < c_ks)
    (hPhi_nn : ∀ {p q : ℝ}, 0 < p → 0 < q → p + q < 1 → statT p q ^ 2 ≤ 3 →
      ∀ n : ℕ, 0 ≤ rgPhi p q n)
    (hstep : ∀ {p q : ℝ}, 0 < p → 0 < q → p + q < 1 →
      (d : ℝ) * (1 - p - q) ^ 2 = 1 → q ≤ p → p ^ 2 - 4 * p * q + q ^ 2 ≤ 0 →
      ∀ n : ℕ, 0 < edgeM2 d p q n → 0 < edgeM2 d p q (n + 1) →
        (Real.log (edgeM2 d p q (n + 1)) + rgPhi p q (n + 1)) -
          (Real.log (edgeM2 d p q n) + rgPhi p q n) ≤ -c_ks * edgeM2 d p q n ^ 2)
    {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hKS : (d : ℝ) * (1 - p - q) ^ 2 = 1) (hsliver : p ^ 2 - 4 * p * q + q ^ 2 ≤ 0) :
    ¬ EstimableD d p q := by
  have hhalf : ∀ {p q : ℝ}, 0 < p → 0 < q → p + q < 1 → (d : ℝ) * (1 - p - q) ^ 2 = 1 →
      q ≤ p → p ^ 2 - 4 * p * q + q ^ 2 ≤ 0 → ¬ EstimableD d p q := by
    intro p q hp0 hq0 hpq hKS hqp hsliver ⟨δ, hδ_pos, hδ_le⟩
    have hu_pos := statU_pos hp0 hq0; set m₀ := 4 * (1 - p - q) ^ 2 * δ ^ 2 / statU p q
    have hθ_pos : 0 < 1 - p - q := by linarith
    have hm₀_pos : 0 < m₀ := div_pos (by positivity) hu_pos
    have hM2_ge : ∀ n : ℕ, m₀ ≤ edgeM2 d p q n := fun n => by
      have h1 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ_pos.le (hδ_le n) 2)
        (by positivity : 0 ≤ 4 * (1 - p - q) ^ 2)).trans (tvDistD_sq_le_of_edgeM2 hp0 hq0 hpq n)
      dsimp [m₀]; rw [div_le_iff₀ hu_pos]; linarith
    have hM2_pos : ∀ n : ℕ, 0 < edgeM2 d p q n := fun n => lt_of_lt_of_le hm₀_pos (hM2_ge n)
    set γ := c_ks * m₀ ^ 2; let L : ℕ → ℝ := fun n => Real.log (edgeM2 d p q n) + rgPhi p q n
    have hiter : ∀ n : ℕ, L n ≤ L 0 - (n : ℝ) * γ := fun n => by
      induction n with
      | zero => simp
      | succ k ih =>
          have hst := hstep hp0 hq0 hpq hKS hqp hsliver k (hM2_pos k) (hM2_pos (k + 1))
          have hge := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm₀_pos.le (hM2_ge k) 2) hc_ks.le
          push_cast; dsimp [L, γ] at ih hst ⊢; linarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((L 0 - Real.log m₀) / γ)
    linarith [hiter N, hPhi_nn hp0 hq0 hpq (by linarith [statT_sq_le_two hp0 hq0 hsliver]) N,
      Real.log_le_log hm₀_pos (hM2_ge N), (div_lt_iff₀ (by dsimp [γ]; positivity)).mp hN]
  rcases le_or_gt q p with hqp | hlt
  · exact hhalf hp0 hq0 hpq hKS hqp hsliver
  · rw [← estimableD_swap d p q]
    exact hhalf hq0 hp0 (by linarith) (by convert hKS using 2; ring) hlt.le (by linarith)

theorem continuousAt_pCritD_qStarD_of_ks_closed_segment {d : ℕ} (hd : 2 ≤ d)
    (hclosed : ∀ {p q : ℝ}, 0 < p → 0 < q → p + q < 1 →
      (d : ℝ) * (1 - p - q) ^ 2 = 1 → p ^ 2 - 4 * p * q + q ^ 2 ≤ 0 → ¬ EstimableD d p q) :
    ContinuousAt (pCritD d) (qStarD d) := by
  refine continuousAt_pCritD_qStarD_of_ks_tight hd fun {q} hq_lo hq_hi => ?_
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hp_eq : pKS_D d q = pStarD d + qStarD d - q := by
    unfold pKS_D; linarith [pStarD_add_qStarD d]
  have hKS : (d : ℝ) * (1 - pKS_D d q - q) ^ 2 = 1 := by
    rw [show 1 - pKS_D d q - q = 1 / Real.sqrt (d : ℝ) by linarith [pStarD_add_qStarD d],
      div_pow, one_pow, Real.sq_sqrt hd_pos.le]; field_simp [hd_pos.ne']
  have htri : pKS_D d q ^ 2 - 4 * pKS_D d q * q + q ^ 2 ≤ 0 := by
    linarith [tricritical_poly_zero d, mul_nonneg (show 0 ≤ q - qStarD d by linarith)
        (show 0 ≤ pStarD d - q by linarith),
      show pKS_D d q ^ 2 - 4 * pKS_D d q * q + q ^ 2 =
        (pStarD d ^ 2 - 4 * pStarD d * qStarD d + qStarD d ^ 2) -
          6 * (q - qStarD d) * (pStarD d - q) by rw [hp_eq]; ring]
  exact hclosed (by linarith [qStarD_pos hd]) (lt_of_lt_of_le (qStarD_pos hd) hq_lo)
    (by linarith [div_pos one_pos hsd_pos, pStarD_add_qStarD d]) hKS htri

/-! ### Part V: Unified Off-KS Phase-1 Global Trapping Engine (`d ≥ 2`) -/

set_option maxHeartbeats 600000 in
-- Unified all-d Phase-1 global trapping Filter.Eventually assembly.
theorem phase1_trap_of_off_ks_step {d : ℕ} (hd : 2 ≤ d)
    (rgPhi : ℝ → ℝ → ℕ → ℝ)
    {c_quad C₁ c_Δ K_Φ ε_max : ℝ}
    (hc_quad : 0 < c_quad) (hC₁ : 0 < C₁) (hc_Δ : 0 ≤ c_Δ)
    (hK_Φ : 0 < K_Φ) (hε_max : 0 < ε_max)
    (hPhi_bounds : ∀ {p q : ℝ}, 0 < p → 0 < q → p + q < 1 → q ≤ p → p ≤ 4 * q →
      1 - p - q ≤ 3 / 4 → Real.sqrt 2 ≤ statT p q →
      statT p q ^ 2 - 2 ≤ min (1 / 100) ε_max →
      ∀ n : ℕ, 0 ≤ rgPhi p q n ∧ rgPhi p q n ≤ K_Φ * edgeM2 d p q n)
    (hstep_off_ks : ∀ {p q : ℝ}, 0 < p → 0 < q → p + q < 1 → q ≤ p → p ≤ 4 * q →
      1 - p - q ≤ 3 / 4 → (d : ℝ) * (1 - p - q) ^ 2 ≤ 1 →
      Real.sqrt 2 ≤ statT p q → statT p q ^ 2 - 2 ≤ min (1 / 100) ε_max →
      ∀ n : ℕ, 0 < edgeM2 d p q n → 0 < edgeM2 d p q (n + 1) →
        (Real.log (edgeM2 d p q (n + 1)) + rgPhi p q (n + 1)) -
          (Real.log (edgeM2 d p q n) + rgPhi p q n) ≤
          -c_quad * edgeM2 d p q n ^ 2 +
          C₁ * (statT p q ^ 2 - 2) * edgeM2 d p q n +
          c_Δ * (1 - (d : ℝ) * (1 - p - q) ^ 2))
    {C_tgt : ℝ} (hC_tgt : 0 < C_tgt) :
    ∃ C_trap > 0, ∃ δ₁ > 0, ∀ q : ℝ, qStarD d - δ₁ < q → q < qStarD d →
      let p := pKS_D d q + C_tgt * (qStarD d - q) ^ 2
      (∀ n : ℕ, 0 < edgeM2 d p q n) →
      ∃ N : ℕ, ∀ k : ℕ, edgeM2 d p q (N + k) ≤ C_trap * (qStarD d - q) := by
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_r : (0 : ℝ) < d := by linarith
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_r
  have hsd_sq : Real.sqrt (d : ℝ) ^ 2 = d := Real.sq_sqrt hd_r.le
  have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨C2, hC2, _, _, _, _, hK⟩ := exists_kernQ_box_bounds
  set D_ε : ℝ := dEpsD d; have hDε_pos : 0 < D_ε := dEpsD_pos hd
  set C_lo : ℝ := (2 / c_quad) * (C₁ * (2 * D_ε) + 4 * c_Δ * Real.sqrt (d : ℝ) * C_tgt + 1) + 1
  have hClo_ge1 : 1 ≤ C_lo := by
    have : 0 ≤ (2 / c_quad) * (C₁ * (2 * D_ε) + 4 * c_Δ * Real.sqrt (d : ℝ) * C_tgt + 1) := by
      positivity
    dsimp [C_lo]; linarith
  have hClo_pos : 0 < C_lo := by linarith
  set C_trap : ℝ := 4 * C_lo
  have hCtrap_pos : 0 < C_trap := by dsimp [C_trap]; positivity
  set Fq := nhdsWithin (qStarD d) (Set.Iio (qStarD d))
  let pFn : ℝ → ℝ := fun q => pKS_D d q + C_tgt * (qStarD d - q) ^ 2
  let θFn : ℝ → ℝ := fun q => 1 - pFn q - q; let tFn : ℝ → ℝ := fun q => statT (pFn q) q
  let εFn : ℝ → ℝ := fun q => tFn q ^ 2 - 2; let ΔFn : ℝ → ℝ := fun q => 1 - (d : ℝ) * θFn q ^ 2
  have hp_at : pFn (qStarD d) = pStarD d := by dsimp [pFn]; rw [pStarD_eq_pKS_D]; ring
  have hθ_at : θFn (qStarD d) = 1 / Real.sqrt (d : ℝ) := by
    dsimp [θFn]; rw [hp_at]; linarith [pStarD_add_qStarD d]
  have hε_at : εFn (qStarD d) = 0 := by
    dsimp [εFn, tFn]; rw [hp_at, statT_tricritical_eq hd, h2_sq]; ring
  have hp_cont : ContinuousAt pFn (qStarD d) := by
    dsimp [pFn]; unfold pKS_D; exact (continuousAt_const.sub continuousAt_id).add
      (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow 2))
  have hθ_cont : ContinuousAt θFn (qStarD d) := (continuousAt_const.sub hp_cont).sub continuousAt_id
  have ht_cont : ContinuousAt tFn (qStarD d) := by
    have hev : ∀ᶠ q in nhds (qStarD d), 0 < pFn q ∧ 0 < q :=
      (hp_cont.tendsto.eventually (Ioi_mem_nhds (by rw [hp_at]; exact pStarD_pos hd))).and
        (continuousAt_id.tendsto.eventually (Ioi_mem_nhds (qStarD_pos hd)))
    have hmul_pos : 0 < pFn (qStarD d) * qStarD d := by
      rw [hp_at]; exact mul_pos (pStarD_pos hd) (qStarD_pos hd)
    exact ((hp_cont.sub continuousAt_id).div (Real.continuous_sqrt.continuousAt.comp
      (show ContinuousAt (fun q => pFn q * q) (qStarD d) from hp_cont.mul continuousAt_id))
      (Real.sqrt_pos.mpr hmul_pos).ne').congr
      (hev.mono fun q ⟨hp', hq'⟩ => (statT_eq_ratio hp' hq').symm)
  have hε_cont : ContinuousAt εFn (qStarD d) := (ht_cont.pow 2).sub continuousAt_const
  have evGt : ∀ {f : ℝ → ℝ} {a : ℝ}, ContinuousAt f (qStarD d) → a < f (qStarD d) →
      ∀ᶠ q in Fq, a < f q := fun hc h =>
    (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds h)
  have evLt : ∀ {f : ℝ → ℝ} {a : ℝ}, ContinuousAt f (qStarD d) → f (qStarD d) < a →
      ∀ᶠ q in Fq, f q < a := fun hc h =>
    (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds h)
  have ev_lt : ∀ᶠ q in Fq, q < qStarD d := self_mem_nhdsWithin
  have ev_dq : ∀ {K b : ℝ}, 0 < b → ∀ᶠ q in Fq, K * (qStarD d - q) < b := fun {K _} hb =>
    evLt (f := fun q => K * (qStarD d - q))
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
      (by rw [sub_self, mul_zero]; exact hb)
  have ev_qp : ∀ᶠ q in Fq, q < pFn q := (evGt (f := fun q => pFn q - q) (a := 0)
    (hp_cont.sub continuousAt_id) (by
      rw [hp_at, pStarD_eq_ratio_qStarD]; nlinarith only [sqrt3_bounds.1, qStarD_pos hd])).mono
    fun _ h => by linarith
  have ev_4q : ∀ᶠ q in Fq, pFn q < 4 * q := (evGt (f := fun q => 4 * q - pFn q) (a := 0)
    ((continuousAt_const.mul continuousAt_id).sub hp_cont) (by
      rw [hp_at, pStarD_eq_ratio_qStarD]; nlinarith only [sqrt3_bounds.2, qStarD_pos hd])).mono
    fun _ h => by linarith
  have ev_all := ev_lt.and ((evGt (a := 0) hp_cont (by rw [hp_at]; exact pStarD_pos hd)).and
    ((evGt (f := fun q => q) (a := 0) continuousAt_id (qStarD_pos hd)).and (ev_qp.and (ev_4q.and
    ((evGt (a := 0) hθ_cont (by rw [hθ_at]; positivity)).and
    ((evLt (a := 3 / 4) hθ_cont (by
        rw [hθ_at, div_lt_div_iff₀ hsd_pos (by norm_num)]
        have hsq : (4 : ℝ) ^ 2 < (3 * Real.sqrt (d : ℝ)) ^ 2 := by
          rw [mul_pow, hsd_sq]; nlinarith only [hd_ge2]
        nlinarith only [hsq, hsd_pos])).and
    ((((tendsto_eps_div hd C_tgt).eventually (Ioi_mem_nhds hDε_pos)).and ev_lt |>.mono
        fun q ⟨h1, h2⟩ => (div_pos_iff_of_pos_right (sub_pos.mpr h2)).mp h1).and
    (((tendsto_eps_div hd C_tgt).eventually (Iio_mem_nhds (by linarith : D_ε < 2 * D_ε))).and
    ((evLt (a := min (1 / 100) ε_max) hε_cont
        (by rw [hε_at]; exact lt_min (by norm_num) hε_max)).and
    (((tendsto_Delta_div_sq hd C_tgt).eventually (Iio_mem_nhds
        (by nlinarith only [hsd_pos, hC_tgt] :
          2 * Real.sqrt (d : ℝ) * C_tgt < 4 * Real.sqrt (d : ℝ) * C_tgt))).and
    ((ev_dq (K := 2 * (d : ℝ) * C2 * C_lo) one_pos).and
      (ev_dq (K := 2 * K_Φ * C_lo) (by norm_num : (0 : ℝ) < 1 / 2)))))))))))))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at ev_all
  rcases ev_all with ⟨δ₁, hδ₁_pos, hδ₁_spec⟩
  refine ⟨C_trap, hCtrap_pos, δ₁, hδ₁_pos, fun q hq_lo hq_hi hM2_pos => ?_⟩
  rcases hδ₁_spec (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) hq_hi with
    ⟨hq_lt, hp0, hq0, hqp_lt, h4q_lt, hθ_pos, hθ34_lt, hε_pos, hε_div_hi, hε_sm, hΔ_div_hi,
      hM_sm, hKΦ_sm⟩
  have hdq_pos : 0 < qStarD d - q := sub_pos.mpr hq_lt
  have hpq : pFn q + q < 1 := by dsimp [θFn] at hθ_pos; linarith
  have hks_hi : (d : ℝ) * θFn q ^ 2 ≤ 1 := by
    have hlt : θFn q < 1 / Real.sqrt (d : ℝ) := by
      have : 0 < C_tgt * (qStarD d - q) ^ 2 := by positivity
      linarith [show θFn q = 1 / Real.sqrt (d : ℝ) - C_tgt * (qStarD d - q) ^ 2 by
        dsimp [θFn, pFn]; unfold pKS_D; ring]
    have hsq : θFn q ^ 2 < 1 / (d : ℝ) := by
      have := mul_lt_mul hlt hlt.le hθ_pos (by positivity)
      rw [← sq, ← sq, div_pow, one_pow, hsd_sq] at this; exact this
    have hm := mul_lt_mul_of_pos_left hsq hd_r; rw [mul_one_div_cancel hd_r.ne'] at hm; exact hm.le
  have ht_lo : Real.sqrt 2 ≤ tFn q := by
    nlinarith only [hε_pos, statT_nonneg hp0 hq0 hqp_lt.le, h2_sq, Real.sqrt_nonneg 2]
  have hPhi_q := hPhi_bounds hp0 hq0 hpq hqp_lt.le h4q_lt.le hθ34_lt.le ht_lo hε_sm.le
  let L : ℕ → ℝ := fun n => Real.log (edgeM2 d (pFn q) q n) + rgPhi (pFn q) q n
  set M_lo : ℝ := C_lo * (qStarD d - q); have hMlo_pos : 0 < M_lo := mul_pos hClo_pos hdq_pos
  set γ_trap : ℝ := (c_quad / 2) * M_lo ^ 2; have hγ_pos : 0 < γ_trap := by positivity
  have hstep_big : ∀ n : ℕ, M_lo ≤ edgeM2 d (pFn q) q n → L (n + 1) ≤ L n - γ_trap :=
    fun n hVn => by
    have hst := hstep_off_ks hp0 hq0 hpq hqp_lt.le h4q_lt.le hθ34_lt.le hks_hi
      ht_lo hε_sm.le n (hM2_pos n) (hM2_pos (n + 1))
    set V := edgeM2 d (pFn q) q n
    have ht1 : C₁ * εFn q * V ≤ C₁ * (2 * D_ε) * (qStarD d - q) * V :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((div_lt_iff₀ hdq_pos).mp hε_div_hi).le hC₁.le) (hM2_pos n).le).trans_eq (by ring)
    have ht2 : c_Δ * ΔFn q ≤ 4 * c_Δ * Real.sqrt (d : ℝ) * C_tgt * (qStarD d - q) ^ 2 :=
      (mul_le_mul_of_nonneg_left ((div_lt_iff₀ (sq_pos_of_pos hdq_pos)).mp hΔ_div_hi).le
        hc_Δ).trans_eq (by ring)
    have h1 : (qStarD d - q) * V ≤ V ^ 2 / C_lo := by
      rw [le_div_iff₀ hClo_pos]; dsimp [M_lo] at hVn; nlinarith only [hVn, hM2_pos n]
    have h2 : (qStarD d - q) ^ 2 ≤ V ^ 2 / C_lo :=
      ((le_div_iff₀ (sq_pos_of_pos hClo_pos)).mpr (by
        have hsq := pow_le_pow_left₀ hMlo_pos.le hVn 2; dsimp [M_lo] at hsq; linarith)).trans
        (div_le_div_of_nonneg_left (sq_nonneg V) hClo_pos (by nlinarith only [hClo_ge1, hClo_pos]))
    have hrat : (C₁ * (2 * D_ε) + 4 * c_Δ * Real.sqrt (d : ℝ) * C_tgt) / C_lo ≤ c_quad / 2 := by
      rw [div_le_iff₀ hClo_pos]
      linarith [show (c_quad / 2) * C_lo =
        (C₁ * (2 * D_ε) + 4 * c_Δ * Real.sqrt (d : ℝ) * C_tgt + 1) + c_quad / 2 by
        dsimp [C_lo]; field_simp [hc_quad.ne']]
    have hdom : C₁ * εFn q * V + c_Δ * ΔFn q ≤ (c_quad / 2) * V ^ 2 := by
      linarith [ht1, ht2, mul_le_mul_of_nonneg_left h1 (show 0 ≤ C₁ * (2 * D_ε) by positivity),
        mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * c_Δ * Real.sqrt (d : ℝ) * C_tgt by positivity),
        mul_le_mul_of_nonneg_right hrat (sq_nonneg V),
        show C₁ * (2 * D_ε) * (V ^ 2 / C_lo) + 4 * c_Δ * Real.sqrt (d : ℝ) * C_tgt * (V ^ 2 / C_lo)
          = ((C₁ * (2 * D_ε) + 4 * c_Δ * Real.sqrt (d : ℝ) * C_tgt) / C_lo) * V ^ 2 by ring]
    have hV2_ge := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hMlo_pos.le hVn 2)
      (show 0 ≤ c_quad / 2 by positivity)
    dsimp [L, γ_trap, εFn, ΔFn, θFn, tFn] at hst hdom ⊢; linarith
  have hstep_small : ∀ n : ℕ, edgeM2 d (pFn q) q n ≤ M_lo →
      edgeM2 d (pFn q) q (n + 1) ≤ 2 * M_lo := fun n hVn => by
    have hsm_n : 2 * (d : ℝ) * C2 * edgeM2 d (pFn q) q n ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left hVn (show 0 ≤ 2 * (d : ℝ) * C2 by positivity)
      dsimp only [M_lo] at hm; linarith [hm, hM_sm]
    linarith [edgeM2_succ_le_two_mul_of_small hd hp0 hq0 hpq hqp_lt.le h4q_lt.le hθ34_lt.le
      hks_hi (by linarith) (fun t x y h1 h2 h3 h4 h5 => (hK t x y h1 h2 h3 h4 h5).1) hsm_n]
  have hex_hit : ∃ N : ℕ, edgeM2 d (pFn q) q N ≤ M_lo := by
    by_contra hall; push Not at hall
    have hiter : ∀ n : ℕ, L n ≤ L 0 - (n : ℝ) * γ_trap := fun n => by
      induction n with
      | zero => simp
      | succ k ih => have hk := hstep_big k (hall k).le; push_cast; linarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((L 0 - Real.log M_lo) / γ_trap)
    linarith [hiter N, Real.log_le_log hMlo_pos (hall N).le, (hPhi_q N).1,
      (div_lt_iff₀ hγ_pos).mp hN]
  obtain ⟨N, hN_le⟩ := hex_hit
  set B_trap := Real.log (2 * M_lo) + 2 * K_Φ * M_lo
  have hinv : ∀ k : ℕ, L (N + k) ≤ B_trap := fun k => by
    induction k with
    | zero =>
        rw [add_zero]; have h2m : edgeM2 d (pFn q) q N ≤ 2 * M_lo := hN_le.trans (by linarith)
        dsimp [L, B_trap]
        linarith [Real.log_le_log (hM2_pos N) h2m, (hPhi_q N).2,
          mul_le_mul_of_nonneg_left h2m hK_Φ.le]
    | succ k ih =>
        rw [show N + (k + 1) = N + k + 1 by omega]
        rcases le_or_gt (edgeM2 d (pFn q) q (N + k)) M_lo with hsm | hbig
        · have hnext := hstep_small (N + k) hsm; dsimp [L, B_trap]
          linarith [Real.log_le_log (hM2_pos (N + k + 1)) hnext, (hPhi_q (N + k + 1)).2,
            mul_le_mul_of_nonneg_left hnext hK_Φ.le]
        · linarith [hstep_big (N + k) hbig.le]
  refine ⟨N, fun k => (Real.log_le_log_iff (hM2_pos (N + k)) (mul_pos hCtrap_pos hdq_pos)).mp ?_⟩
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have he_neg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _)
      (by nlinarith only [he_neg, hprod, Real.exp_pos (1 / 2 : ℝ)] : Real.exp (1 / 2 : ℝ) ≤ 2)
  have h3 : Real.log (2 * M_lo) + Real.log 2 = Real.log (C_trap * (qStarD d - q)) := by
    rw [← Real.log_mul (by positivity) (by norm_num)]; congr 1; dsimp [C_trap, M_lo]; ring
  have hk := hinv k; dsimp [L, B_trap, M_lo] at hk h3 ⊢
  linarith [hk, (hPhi_q (N + k)).1, hlog2, hKΦ_sm, h3]

/-! ### Part VI: Unified Phase-2 Handoff & Flagship Curvature Limit -/

theorem pCritD_tricritical_upper_asymptotic_of_phase1_trap {d : ℕ} (hd : 2 ≤ d)
    (hPhase1 : ∀ {C_tgt : ℝ}, 0 < C_tgt →
      ∃ C_trap > 0, ∃ δ₁ > 0, ∀ q : ℝ, qStarD d - δ₁ < q → q < qStarD d →
        let p := pKS_D d q + C_tgt * (qStarD d - q) ^ 2
        (∀ n : ℕ, 0 < edgeM2 d p q n) →
        ∃ N : ℕ, ∀ k : ℕ, edgeM2 d p q (N + k) ≤ C_trap * (qStarD d - q)) :
    ∀ ε > 0, ∃ δ > 0, ∀ q : ℝ, qStarD d - δ < q → q < qStarD d →
      pCritD d q ≤ pKS_D d q + (cTriD d + ε) * (qStarD d - q) ^ 2 := by
  intro ε hε; set C_tgt : ℝ := cTriD d + ε
  have hC_tgt_gt : cTriD d < C_tgt := by dsimp [C_tgt]; linarith
  obtain ⟨C_trap, hCtrap_pos, δ₁, hδ₁_pos, hP1⟩ := hPhase1 (lt_trans (cTriD_pos hd) hC_tgt_gt)
  obtain ⟨δ₂, hδ₂_pos, hP2⟩ := not_estimableD_of_phase2_trapped_all_d hd hC_tgt_gt hCtrap_pos
  set Fq := nhdsWithin (qStarD d) (Set.Iio (qStarD d))
  let pFn : ℝ → ℝ := fun q => pKS_D d q + C_tgt * (qStarD d - q) ^ 2
  have hp_at : pFn (qStarD d) = pStarD d := by dsimp [pFn]; rw [pStarD_eq_pKS_D]; ring
  have hp_cont : ContinuousAt pFn (qStarD d) := by
    dsimp [pFn]; unfold pKS_D; exact (continuousAt_const.sub continuousAt_id).add
      (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow 2))
  have ev_dom : ∀ᶠ q in Fq, 0 < q ∧ q < 1 - 1 / Real.sqrt (d : ℝ) ∧ 0 < pFn q ∧ pFn q + q < 1 :=
    ((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Ioi_mem_nhds (qStarD_pos hd))).and
    (((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by change qStarD d < _; linarith [pStarD_add_qStarD d, pStarD_pos hd]))).and
    (((hp_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Ioi_mem_nhds (by rw [hp_at]; exact pStarD_pos hd))).and
    (((hp_cont.add continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by
        change pFn (qStarD d) + qStarD d < 1; rw [hp_at, pStarD_add_qStarD]
        have : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
        linarith [show (0 : ℝ) < 1 / Real.sqrt (d : ℝ) by positivity])))))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at ev_dom
  rcases ev_dom with ⟨δ₃, hδ₃_pos, hδ₃_spec⟩
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos), fun q hq_lo hq_hi => ?_⟩
  have h123 : min δ₁ (min δ₂ δ₃) ≤ δ₁ ∧ min δ₁ (min δ₂ δ₃) ≤ δ₂ ∧ min δ₁ (min δ₂ δ₃) ≤ δ₃ :=
    ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  rcases hδ₃_spec (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [h123.2.2]) hq_hi with
    ⟨hq0, hq_ks, hp0, hpq⟩
  have hnot_est : ¬ EstimableD d (pFn q) q := fun hest => by
    have hM2_pos : ∀ n : ℕ, 0 < edgeM2 d (pFn q) q n := fun n => by
      rcases hest with ⟨δ_tv, hδ_tv_pos, hδ_tv_le⟩
      have htv : 0 < 4 * (1 - pFn q - q) ^ 2 * tvDistD d (pFn q) q n ^ 2 :=
        mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (by linarith)))
          (sq_pos_of_pos (lt_of_lt_of_le hδ_tv_pos (hδ_tv_le n)))
      nlinarith only [tvDistD_sq_le_of_edgeM2 (d := d) hp0 hq0 hpq n, htv, statU_pos hp0 hq0]
    exact hP2 q (by linarith [h123.2.1]) hq_hi (hP1 q (by linarith [h123.1]) hq_hi hM2_pos) hest
  by_contra hgt; push Not at hgt; exact hnot_est (estimableD_of_lt_pCritD hd hp0.le hq0 hq_ks hgt)

theorem pCritD_tricritical_curvature_limit_of_upper {d : ℕ} (hd : 2 ≤ d)
    (hUpper : ∀ ε > 0, ∃ δ > 0, ∀ q : ℝ, qStarD d - δ < q → q < qStarD d →
      pCritD d q ≤ pKS_D d q + (cTriD d + ε) * (qStarD d - q) ^ 2) :
    Filter.Tendsto (fun q : ℝ => (pCritD d q - pKS_D d q) / (qStarD d - q) ^ 2)
      (nhdsWithin (qStarD d) (Set.Iio (qStarD d))) (nhds (cTriD d)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  obtain ⟨δ₁, hδ₁, hlo⟩ := pCritD_tricritical_lower_asymptotic_all_d hd (ε / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, hhi⟩ := hUpper (ε / 2) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hdist hlt => ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist ⊢
  have hdq2 : 0 < (qStarD d - q) ^ 2 := sq_pos_of_pos (sub_pos.mpr hlt)
  have hL : cTriD d - ε / 2 ≤ (pCritD d q - pKS_D d q) / (qStarD d - q) ^ 2 :=
    (le_div_iff₀ hdq2).mpr (by linarith [hlo q (by linarith [min_le_left δ₁ δ₂]) hlt])
  have hU : (pCritD d q - pKS_D d q) / (qStarD d - q) ^ 2 ≤ cTriD d + ε / 2 :=
    (div_le_iff₀ hdq2).mpr (by linarith [hhi q (by linarith [min_le_right δ₁ δ₂]) hlt])
  constructor <;> linarith

end CataloguedProofsAllD.TricriticalPhase1TrapAllD
