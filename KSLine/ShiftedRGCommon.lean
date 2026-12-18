/-
Copyright (c) 2026 Root Bit Estimation Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Root Bit Estimation Contributors
-/
import Foundation.DTreeModel
import Foundation.PostEdgeLadderAllD
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Shared Shifted-RG Geometry, Ladder Bounds & First-Year Calculus Helpers

Compact shared infrastructure used by the uniform `d ≥ 5` zero-gauge book proof
(`KSLine.ShiftedRGAllD5Analytic`) and its off-KS tricritical curvature companion
(`CurvedPhaseBoundary.TricriticalUpperCurvatureAllD5`).

Contains only generic post-edge ladder geometry, Padé–Bernoulli / exponential staircase bounds,
first-year MVT monotonicity / concavity helpers, and the factored quartic numerator `masterP`:
1. Re-exports of `Foundation.PostEdgeLadderAllD`.
2. Leaf-parabola nesting (`q4_of_qd`), unconditional `q₁` ladder invariant (`ladderX_support_q1`),
   rationalized asymmetry `asymS0`, and `q₁ × q₄` box/linear envelopes.
3. Exponential/Padé–Bernoulli staircase bounds (`one_sub_pow_le_exp`, `ladderM2_lower_exp`,
   `one_sub_pow_ge_pade`).
4. First-year calculus MVT & quartic nonnegativity helpers (`nonneg_of_deriv_nonneg`,
   `nonneg_of_deriv_nonpos`, `quartic_nonneg_concave_deriv`, `quartic_nonneg_neg_half`,
   `quad_all_real_nonneg`).
5. Factored master-kernel numerator `masterP` and `masterP_eq_neg_D3_mul`.
-/

namespace CataloguedProofsAllD.ShiftedRGCommon

open scoped BigOperators
open RootBitEstimation RootBitEstimationD

/-! ### Part I: Shared Post-Edge `x`-Channel & Linear Ladder Re-Exports -/

export CataloguedProofsAllD.PostEdgeLadderAllD
  (statPi0 statPi1 statU statS statT
   edgeP edgeQ edgeMu edgeZ edgeX edgePhiX edgeM2 edgeM3 edgeM4
   statPi0_pos statPi1_pos statPi0_add_statPi1 statU_pos
   ks_theta_d_eq statT_nonneg statT_sq_le_two statT_eq_ratio
   edgeP_succ_eq edgeQ_succ_eq edgeP_edgeQ_pos edgeMu_pos
   sum_edgeP sum_edgeQ sum_edgeMu sum_edgeMu_mul_edgeZ sum_edgeMu_mul_edgeX
   edgeX_bounds edgeX_support_nonneg
   edgeM2_le_inv_d edgeM2_nonneg edgeM4_nonneg edgeM3_sq_le_M2_mul_M4
   four_div_d_tvDistD_sq_le_edgeM2
   mergeD mergeX kernQ2 kernQ3 kernQ4 kernQ2_ge_neg_two mergeX_quad_eq binary_channel_merge_id
   merge2_sum_mu_and_x merge2_defect_k2 merge2_defect_k3 merge2_defect_k4
   LadderState instFintypeLadderState ladderEquiv ladderP ladderQ ladderMu ladderX
   ladderMk ladderD ladderP_Q_pos ladderMu_pos sum_ladderState_succ
   ladderP_eq_prod ladderQ_eq_prod ladderMu_X_succ ladderMu_sum_and_mean
   ladderD_eq_sum_k2 ladderD_eq_sum_k3 ladderD_eq_sum_k4 ladderMk_eq_telescope
   edgePhiX_succ_eq_ladderMk edgeM2_succ_eq_ladder edgeM3_succ_eq_ladder edgeM4_succ_eq_ladder)

/-! ### Part II: Leaf-Parabola Nesting, `q₁` Ladder Invariant & `s₀`-Geometry -/

/-- Exact leaf-parabola nesting (`q₄` from `q_d`): for `d ≥ 4`, `t ≥ 0`,
`0 ≤ 1 / d + (t / √d) x - x² → 0 ≤ 1 / 4 + (t / 2) x - x²`. -/
theorem q4_of_qd {d t x : ℝ} (hd : 4 ≤ d) (ht0 : 0 ≤ t)
    (hx : 0 ≤ 1 / d + t / Real.sqrt d * x - x ^ 2) :
    0 ≤ 1 / 4 + (1 / 2 : ℝ) * t * x - x ^ 2 := by
  have hd_pos : 0 < d := by linarith
  have hsd_ge : (2 : ℝ) ≤ Real.sqrt d := by
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt d := Real.sqrt_le_sqrt (by linarith)
  have hsd_pos : 0 < Real.sqrt d := by linarith
  have hsd_sq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd_pos.le
  rcases le_or_gt 0 x with hx0 | hx0
  · have h1 : 1 / d ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hd
    have h2 : t / Real.sqrt d ≤ (1 / 2 : ℝ) * t := by
      have hdiv := div_le_div_of_nonneg_left ht0 (by norm_num : (0 : ℝ) < 2) hsd_ge
      linarith [hdiv, show t / (2 : ℝ) = (1 / 2 : ℝ) * t by ring]
    have h3 : t / Real.sqrt d * x ≤ (1 / 2 : ℝ) * t * x := mul_le_mul_of_nonneg_right h2 hx0
    linarith
  · have hid : 1 / 4 + (1 / 2 : ℝ) * t * x - x ^ 2 =
        ((1 / 2 : ℝ) * Real.sqrt d) * (1 / d + t / Real.sqrt d * x - x ^ 2) +
          (1 / 4 - (1 / 2 : ℝ) / Real.sqrt d) +
          ((1 / 2 : ℝ) * Real.sqrt d - 1) * x ^ 2 := by
      have hne : Real.sqrt d ≠ 0 := ne_of_gt hsd_pos
      have hd_ne : d ≠ 0 := ne_of_gt hd_pos
      field_simp [hne, hd_ne]; nlinarith [hsd_sq]
    rw [hid]
    have hterm1 : 0 ≤ ((1 / 2 : ℝ) * Real.sqrt d) * (1 / d + t / Real.sqrt d * x - x ^ 2) :=
      mul_nonneg (by positivity) hx
    have hterm2 : 0 ≤ 1 / 4 - (1 / 2 : ℝ) / Real.sqrt d := by
      have hdiv : (1 / 2 : ℝ) / Real.sqrt d ≤ (1 / 2 : ℝ) / 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsd_ge
      linarith
    have hterm3 : 0 ≤ ((1 / 2 : ℝ) * Real.sqrt d - 1) * x ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg x)
    linarith

/-- Unconditional `q₁` support invariant `0 ≤ 1 + t X^{(k+1)} - (X^{(k+1)})^2`, `d ≥ 4`. -/
lemma ladderX_support_q1 {d : ℕ} (hd : 4 ≤ d) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) (hKS : (d : ℝ) * (1 - p - q) ^ 2 = 1) (hqp : q ≤ p) (hsliver :
    p ^ 2 - 4 * p * q + q ^ 2 ≤ 0) (n : ℕ) :
    ∀ (k : ℕ) (s : LadderState d n k),
      0 ≤ 1 + statT p q * ladderX d p q n k s - ladderX d p q n k s ^ 2
  | 0, s => by
      have hd_pos : 0 < d := by omega
      have hqd := edgeX_support_nonneg hd_pos hp0 hq0 hpq hKS n s
      have hq4 := q4_of_qd (by exact_mod_cast hd) (statT_nonneg hp0 hq0 hqp) hqd
      change 0 ≤ 1 + statT p q * edgeX d p q n s - edgeX d p q n s ^ 2
      have hid : 1 + statT p q * edgeX d p q n s - edgeX d p q n s ^ 2 =
          2 * (1 / 4 + (1 / 2 : ℝ) * statT p q * edgeX d p q n s - edgeX d p q n s ^ 2) +
            1 / 2 + edgeX d p q n s ^ 2 := by ring
      rw [hid]; nlinarith [hq4, sq_nonneg (edgeX d p q n s)]
  | k + 1, (a, b) => by
      have ih_a := ladderX_support_q1 hd hp0 hq0 hpq hKS hqp hsliver n k a
      have hμ_succ := ladderMu_X_succ (d := d) hp0 hq0 hpq n k a b
      rw [hμ_succ.2]
      have hμ_pos := ladderMu_pos (d := d) hp0 hq0 hpq n (k + 1) (a, b)
      have hD_ne : 1 + ladderX d p q n k a * edgeX d p q n b ≠ 0 := by
        intro h0; have : ladderMu d p q n (k + 1) (a, b) = 0 := by
          rw [hμ_succ.1]; unfold mergeD; rw [h0, mul_zero]
        linarith
      rw [mergeX_quad_eq hD_ne]
      have hq1_b : 0 ≤ 1 + statT p q * edgeX d p q n b - edgeX d p q n b ^ 2 :=
        ladderX_support_q1 hd hp0 hq0 hpq hKS hqp hsliver n 0 b
      exact div_nonneg (mul_nonneg ih_a hq1_b) (sq_nonneg _)

/-- Exact rationalized asymmetry parameter `s₀(t) = (√(t² + 4) - t) / 2`, satisfying
`t = 1/s₀ - s₀`, `x ∈ [-s₀, 1/s₀]` on `q₁`, and `y ∈ [-s₀/2, 1/(2 s₀)]` on `q₄`. -/
noncomputable def asymS0 (t : ℝ) : ℝ := (Real.sqrt (t ^ 2 + 4) - t) / 2

lemma asymS0_props {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2) :
    let s0 := asymS0 t
    (517 / 1000 : ℝ) ≤ s0 ∧ s0 ≤ 1 ∧ 0 < s0 ∧ t = 1 / s0 - s0 ∧ s0 ^ 2 + t * s0 = 1 := by
  intro s0
  have hrad_pos : 0 < t ^ 2 + 4 := by positivity
  have hsq_rad : Real.sqrt (t ^ 2 + 4) ^ 2 = t ^ 2 + 4 := Real.sq_sqrt hrad_pos.le
  have hrad_ge2 : 2 ≤ Real.sqrt (t ^ 2 + 4) := by
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (t ^ 2 + 4) := Real.sqrt_le_sqrt (by nlinarith)
  have hs0_quad : s0 ^ 2 + t * s0 = 1 := by
    dsimp [s0, asymS0]; nlinarith [hsq_rad]
  have hs0_pos : 0 < s0 := by
    dsimp [s0, asymS0]
    have : t < Real.sqrt (t ^ 2 + 4) := by nlinarith [hrad_ge2, hsq_rad]
    linarith
  have hs0_le1 : s0 ≤ 1 := by nlinarith [hs0_quad, hs0_pos, ht0]
  have hs0_ge : (517 / 1000 : ℝ) ≤ s0 := by
    have ht_ub : t ≤ 1415 / 1000 := by nlinarith
    have h1 : (517 / 1000 : ℝ) ^ 2 + t * (517 / 1000 : ℝ) < 1 := by nlinarith
    by_contra hlt; push Not at hlt
    nlinarith [hs0_quad, hs0_pos, ht0]
  have ht_eq : t = 1 / s0 - s0 := by
    field_simp [ne_of_gt hs0_pos]; linarith [hs0_quad]
  exact ⟨hs0_ge, hs0_le1, hs0_pos, ht_eq, hs0_quad⟩

lemma q1_bounds_s0 {t x : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 1 + t * x - x ^ 2) :
    -asymS0 t ≤ x ∧ x ≤ 1 / asymS0 t := by
  have ⟨_, _, hs0_pos, ht_eq, _⟩ := asymS0_props ht0 ht2
  set s0 := asymS0 t
  have hfac : 1 + t * x - x ^ 2 = (x + s0) * (1 / s0 - x) := by
    rw [ht_eq]; field_simp [ne_of_gt hs0_pos]; ring
  rw [hfac] at hx
  constructor
  · by_contra hlt; push Not at hlt
    have h1 : x + s0 < 0 := by linarith
    have h2 : 0 < 1 / s0 - x := by
      have : 0 < s0 + 1 / s0 := by positivity
      linarith
    nlinarith
  · by_contra hlt; push Not at hlt
    have h1 : 1 / s0 - x < 0 := by linarith
    have h2 : 0 < x + s0 := by
      have : 0 < s0 + 1 / s0 := by positivity
      linarith
    nlinarith

lemma q4_bounds_s0 {t y : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hy : 0 ≤ 1 / 4 + (1 / 2 : ℝ) * t * y - y ^ 2) :
    -asymS0 t / 2 ≤ y ∧ y ≤ 1 / (2 * asymS0 t) := by
  have hx : 0 ≤ 1 + t * (2 * y) - (2 * y) ^ 2 := by linarith
  have ⟨hlo, hhi⟩ := q1_bounds_s0 ht0 ht2 hx
  constructor
  · linarith
  · have heq : 1 / (2 * asymS0 t) = (1 / asymS0 t) / 2 := by ring
    rw [heq]; linarith

/-- Every `(x, y) ∈ q₁ × q₄` satisfies `1 + 2 x y ≥ 0` and hence `D = 1 + x y ≥ 1/2`. -/
lemma mergeD_ge_half_q1_q4 {t x y : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 1 + t * x - x ^ 2) (hy : 0 ≤ 1 / 4 + (1 / 2 : ℝ) * t * y - y ^ 2) :
    0 ≤ 1 + 2 * x * y ∧ (1 / 2 : ℝ) ≤ 1 + x * y := by
  have ⟨_, _, hs0_pos, _, _⟩ := asymS0_props ht0 ht2
  have ⟨hx_lo, hx_hi⟩ := q1_bounds_s0 ht0 ht2 hx
  have ⟨hy_lo, hy_hi⟩ := q4_bounds_s0 ht0 ht2 hy
  have h12 : 0 ≤ 1 + 2 * x * y := by
    rcases le_or_gt 0 (x * y) with hxy | hxy
    · linarith
    · rcases le_or_gt 0 x with hx0 | hx0
      · have hy0 : y < 0 := by nlinarith
        have hmul : (-y) * x ≤ (asymS0 t / 2) * (1 / asymS0 t) :=
          mul_le_mul (by linarith) hx_hi hx0 (by positivity)
        have hval : (asymS0 t / 2) * (1 / asymS0 t) = 1 / 2 := by
          field_simp [ne_of_gt hs0_pos]
        linarith
      · have hy0 : 0 < y := by nlinarith
        have hmul : (-x) * y ≤ asymS0 t * (1 / (2 * asymS0 t)) :=
          mul_le_mul (by linarith) hy_hi hy0.le hs0_pos.le
        have hval : asymS0 t * (1 / (2 * asymS0 t)) = 1 / 2 := by
          field_simp [ne_of_gt hs0_pos]
        linarith
  exact ⟨h12, by linarith⟩

/-- 2-line linear envelope on `q₁`: `t/3 - 1 ≤ x ≤ 1 + (2/3) t` and `t * (-x) ≤ 3/4` for `x ≤ 0`. -/
lemma q1_linear_env {t x : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 1 + t * x - x ^ 2) :
    t / 3 - 1 ≤ x ∧ x ≤ 1 + (2 / 3 : ℝ) * t ∧ (x ≤ 0 → -(3 / 4 : ℝ) ≤ t * x) := by
  have ht_le : t ≤ 3 / 2 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · by_contra hlt; push Not at hlt
    have hfac : 1 + t * (t / 3 - 1) - (t / 3 - 1) ^ 2 = -(t * (3 - 2 * t)) / 9 := by ring
    have hneg : 1 + t * (t / 3 - 1) - (t / 3 - 1) ^ 2 ≤ 0 := by
      rw [hfac]; exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by norm_num)
    have hmono : (t / 3 - 1 - x) * (t / 3 - 1 + x - t) < 0 := by
      have h1 : 0 < t / 3 - 1 - x := by linarith
      have h2 : t / 3 - 1 + x - t < 0 := by linarith
      nlinarith
    nlinarith
  · by_contra hlt; push Not at hlt
    have hfac : 1 + t * (1 + (2 / 3 : ℝ) * t) - (1 + (2 / 3 : ℝ) * t) ^ 2 =
        -(t * (3 - 2 * t)) / 9 := by ring
    have hneg : 1 + t * (1 + (2 / 3 : ℝ) * t) - (1 + (2 / 3 : ℝ) * t) ^ 2 ≤ 0 := by
      rw [hfac]; exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by norm_num)
    have hmono : (x - (1 + (2 / 3 : ℝ) * t)) * (x + (1 + (2 / 3 : ℝ) * t) - t) > 0 := by
      have h1 : 0 < x - (1 + (2 / 3 : ℝ) * t) := by linarith
      have h2 : 0 < x + (1 + (2 / 3 : ℝ) * t) - t := by linarith
      nlinarith
    nlinarith
  · intro hx0
    rcases le_or_gt (-(1 / 2 : ℝ)) x with hge | hlt
    · have : (t * (-x)) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by nlinarith
      nlinarith
    · nlinarith

/-! ### Part III: Exponential & Padé–Bernoulli Staircase Bounds -/

lemma one_sub_pow_le_exp {u : ℝ} (hu : u ≤ 1) (k : ℕ) :
    (1 - u) ^ k ≤ Real.exp (-(k : ℝ) * u) := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  calc (1 - u) ^ k ≤ Real.exp (-u) ^ k := pow_le_pow_left₀ (by linarith) h1 k
    _ = Real.exp ((k : ℝ) * (-u)) := (Real.exp_nat_mul (-u) k).symm
    _ = Real.exp (-(k : ℝ) * u) := by ring_nf

lemma ladderM2_lower_exp {d : ℕ} (hd : 4 ≤ d) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) (hKS : (d : ℝ) * (1 - p - q) ^ 2 = 1) (_hqp : q ≤ p)
    (_hsliver : p ^ 2 - 4 * p * q + q ^ 2 ≤ 0) (n : ℕ) (hM2_pos : 0 < edgeM2 d p q n) :
    let s := (d : ℝ) * edgeM2 d p q n
    0 < edgeM2 d p q (n + 1) ∧
    ∀ i ∈ Finset.range (d - 1),
      ((1 - Real.exp (-2 * s)) / (2 * s)) * ((i + 1 : ℕ) : ℝ) * edgeM2 d p q n ≤
        ladderMk d p q n i 2 := by
  intro s
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := mul_pos hd_pos hM2_pos
  have hM2_le : edgeM2 d p q n ≤ 1 / (d : ℝ) := edgeM2_le_inv_d (by omega) hp0 hq0 hpq hKS n
  have h2M2_le1 : 2 * edgeM2 d p q n ≤ 1 := by
    have : 1 / (d : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hd_ge
    linarith
  have hgeom : ∀ k : ℕ, (1 - (1 - 2 * edgeM2 d p q n) ^ (k + 1)) / 2 ≤ ladderMk d p q n k 2 := by
    intro k
    induction k with
    | zero => change _ ≤ edgeM2 d p q n; ring_nf; linarith
    | succ k ih =>
        have hD := CataloguedProofsAllD.PostEdgeLadderAllD.ladderD2_ge_neg_two
          (d := d) hp0 hq0 hpq n k
        have hrec : ladderMk d p q n (k + 1) 2 =
            ladderMk d p q n k 2 + edgeM2 d p q n + ladderD d p q n k 2 := by
          unfold ladderD edgeM2; ring
        have hstep : (1 - 2 * edgeM2 d p q n) * ((1 - (1 - 2 * edgeM2 d p q n) ^ (k + 1)) / 2) +
            edgeM2 d p q n = (1 - (1 - 2 * edgeM2 d p q n) ^ (k + 2)) / 2 := by rw [pow_succ]; ring
        have hm := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - 2 * edgeM2 d p q n)
        linarith only [hrec, hD, hm, hstep]
  constructor
  · have hlo := hgeom (d - 1)
    have hd_sub1 : d - 1 + 1 = d := by omega
    rw [hd_sub1] at hlo
    have hexp := one_sub_pow_le_exp h2M2_le1 d
    have heq : -(d : ℝ) * (2 * edgeM2 d p q n) = -2 * s := by dsimp [s]; ring
    rw [heq] at hexp
    have hlt1 : Real.exp (-2 * s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    rw [edgeM2_succ_eq_ladder (by omega) hp0 hq0 hpq hKS n]
    exact mul_pos (div_pos one_pos hd_pos) (by linarith)
  · intro i hi
    have hi_lt : i < d - 1 := Finset.mem_range.mp hi
    have hlo := hgeom i
    have hexp := one_sub_pow_le_exp h2M2_le1 (i + 1)
    set u := 2 * ((i + 1 : ℕ) : ℝ) * edgeM2 d p q n
    have hu_eq : -((i + 1 : ℕ) : ℝ) * (2 * edgeM2 d p q n) = -u := by dsimp [u]; ring
    rw [hu_eq] at hexp
    have hu_pos : 0 < u := by dsimp [u]; positivity
    have hu_le : u ≤ 2 * s := by
      have hi_le : ((i + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show i + 1 ≤ d by omega)
      dsimp [u, s]; nlinarith
    have hconv : (1 - Real.exp (-2 * s)) / (2 * s) * u ≤ 1 - Real.exp (-u) := by
      set θ := u / (2 * s)
      have hθ0 : 0 ≤ θ := div_nonneg hu_pos.le (by linarith)
      have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr hu_le
      have h1mθ : 0 ≤ 1 - θ := by linarith
      have hcomb : -u = (1 - θ) * 0 + θ * (-2 * s) := by
        dsimp [θ]; field_simp [ne_of_gt hs0]; ring
      have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-2 * s)) h1mθ hθ0 (by ring)
      simp only [smul_eq_mul, Real.exp_zero, mul_one] at hc
      rw [← hcomb] at hc
      have hrew : (1 - Real.exp (-2 * s)) / (2 * s) * u = θ * (1 - Real.exp (-2 * s)) := by
        dsimp [θ]; ring
      linarith
    have hrew : ((1 - Real.exp (-2 * s)) / (2 * s)) * ((i + 1 : ℕ) : ℝ) * edgeM2 d p q n =
        ((1 - Real.exp (-2 * s)) / (2 * s) * u) / 2 := by dsimp [u]; ring
    linarith

/-- **3-Line Padé–Bernoulli Induction Lemma:**
For every `m ≥ 1` and `x ∈ [0, 1]`, `(1 - x)^m ≥ 1 - m x / (1 + ((m - 1)/2) x)`. -/
lemma one_sub_pow_ge_pade : ∀ (m : ℕ), 1 ≤ m → ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 →
    1 - (m : ℝ) * x / (1 + (((m : ℝ) - 1) / 2) * x) ≤ (1 - x) ^ m
  | 0, hm, _, _, _ => by omega
  | 1, _, x, _, _ => by
      simp only [Nat.cast_one, sub_self, zero_div, zero_mul, add_zero, one_mul, div_one, pow_one,
        le_refl]
  | m + 2, _, x, hx0, hx1 => by
      have ih := one_sub_pow_ge_pade (m + 1) (by omega) hx0 hx1
      have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - x)
      rw [← pow_succ] at hmul
      refine le_trans ?_ hmul
      set a : ℝ := (m : ℝ) + 1
      have ha_ge : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hd1 : 0 < 1 + ((a - 1) / 2) * x := by nlinarith
      have hd2 : 0 < 1 + (a / 2) * x := by nlinarith
      have hcast1 : ((m + 2 : ℕ) : ℝ) = a + 1 := by dsimp [a]; push_cast; ring
      have hcast2 : ((m + 1 : ℕ) : ℝ) = a := by dsimp [a]; push_cast; ring
      rw [hcast1, hcast2]
      have h1 : (a + 1 - 1) / 2 = a / 2 := by ring
      rw [h1]
      have hsub : (1 - a * x / (1 + ((a - 1) / 2) * x)) * (1 - x) -
          (1 - (a + 1) * x / (1 + (a / 2) * x)) =
          (a * (a + 1) * x ^ 3 / 4) /
            ((1 + ((a - 1) / 2) * x) * (1 + (a / 2) * x)) := by
        field_simp [ne_of_gt hd1, ne_of_gt hd2]; ring
      have hnn : 0 ≤ (a * (a + 1) * x ^ 3 / 4) /
          ((1 + ((a - 1) / 2) * x) * (1 + (a / 2) * x)) :=
        div_nonneg (by positivity) (mul_pos hd1 hd2).le
      linarith only [hsub, hnn]

/-! ### Part IV: First-Year Calculus MVT & Elementary Polynomial Toolkit -/

/-- Monotone-increasing MVT check: `f' ≥ 0` on `[a, b]` and `f(a) ≥ 0` imply `f ≥ 0` on `[a, b]`. -/
lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hfp : ∀ x ∈ Set.Icc a b, 0 ≤ f' x) (ha : 0 ≤ f a) :
    ∀ x ∈ Set.Icc a b, 0 ≤ f x := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · exact ha
  · have hcont : ContinuousOn f (Set.Icc a x) := fun y hy =>
      (hderiv y ⟨hy.1, hy.2.trans hx.2⟩).continuousAt.continuousWithinAt
    have hdiff : ∀ y ∈ Set.Ioo a x, HasDerivAt f (f' y) y := fun y hy =>
      hderiv y ⟨hy.1.le, hy.2.le.trans hx.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hax hcont hdiff
    have hfc : 0 ≤ f' c := hfp c ⟨hc.1.le, hc.2.le.trans hx.2⟩
    rw [eq_div_iff (sub_ne_zero.mpr (ne_of_gt hax))] at hslope
    nlinarith

/-- Monotone-decreasing MVT check: `f' ≤ 0` on `[a, b]` and `f(b) ≥ 0` imply `f ≥ 0` on `[a, b]`. -/
lemma nonneg_of_deriv_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hfp : ∀ x ∈ Set.Icc a b, f' x ≤ 0) (hb : 0 ≤ f b) :
    ∀ x ∈ Set.Icc a b, 0 ≤ f x := by
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hxb
  · exact hb
  · have hcont : ContinuousOn f (Set.Icc x b) := fun y hy =>
      (hderiv y ⟨hx.1.trans hy.1, hy.2⟩).continuousAt.continuousWithinAt
    have hdiff : ∀ y ∈ Set.Ioo x b, HasDerivAt f (f' y) y := fun y hy =>
      hderiv y ⟨hx.1.trans hy.1.le, hy.2.le⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hxb hcont hdiff
    have hfc : f' c ≤ 0 := hfp c ⟨hx.1.trans hc.1.le, hc.2.le⟩
    rw [eq_div_iff (sub_ne_zero.mpr (ne_of_gt hxb))] at hslope
    nlinarith

/-- **Concave-Function Endpoint Theorem:**
`f'' ≤ 0` on `[a, b]` implies `f(x) ≥ min(f(a), f(b))`. -/
lemma min_le_of_second_deriv_nonpos {f f' f'' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ Set.Icc a b, f'' x ≤ 0) (ha : 0 ≤ f a) (hb : 0 ≤ f b) :
    ∀ x ∈ Set.Icc a b, 0 ≤ f x := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · exact ha
  rcases eq_or_lt_of_le hx.2 with rfl | hxb
  · exact hb
  have hcont1 : ContinuousOn f (Set.Icc a x) := fun y hy =>
    (hf y ⟨hy.1, hy.2.trans hx.2⟩).continuousAt.continuousWithinAt
  have hcont2 : ContinuousOn f (Set.Icc x b) := fun y hy =>
    (hf y ⟨hx.1.trans hy.1, hy.2⟩).continuousAt.continuousWithinAt
  obtain ⟨c1, hc1, hs1⟩ := exists_hasDerivAt_eq_slope f f' hax hcont1
    (fun y hy => hf y ⟨hy.1.le, hy.2.le.trans hx.2⟩)
  obtain ⟨c2, hc2, hs2⟩ := exists_hasDerivAt_eq_slope f f' hxb hcont2
    (fun y hy => hf y ⟨hx.1.trans hy.1.le, hy.2.le⟩)
  have hc12 : c1 < c2 := lt_trans hc1.2 hc2.1
  have hcont' : ContinuousOn f' (Set.Icc c1 c2) := fun y hy =>
    (hf' y ⟨hc1.1.le.trans hy.1, hy.2.trans hc2.2.le⟩).continuousAt.continuousWithinAt
  obtain ⟨c3, hc3, hs3⟩ := exists_hasDerivAt_eq_slope f' f'' hc12 hcont'
    (fun y hy => hf' y ⟨hc1.1.le.trans hy.1.le, hy.2.le.trans hc2.2.le⟩)
  have hf''_le : f'' c3 ≤ 0 := hf'' c3 ⟨hc1.1.le.trans hc3.1.le, hc3.2.le.trans hc2.2.le⟩
  have hdec : f' c2 ≤ f' c1 := by
    rw [eq_div_iff (sub_ne_zero.mpr (ne_of_gt hc12))] at hs3; nlinarith
  have hslope_le : (f b - f x) / (b - x) ≤ (f x - f a) / (x - a) := by linarith
  have h1 : 0 < x - a := sub_pos.mpr hax
  have h2 : 0 < b - x := sub_pos.mpr hxb
  rw [div_le_div_iff₀ h2 h1] at hslope_le
  nlinarith

/-- **Unimodal Endpoint Theorem (`f'` concave on `[a, b]`, i.e., `f''' ≤ 0`):**
If `f''' ≤ 0` on `[a, b]` and `(f'(a) ≥ 0 ∨ f''(a) ≤ 0)`, then `f(a) ≥ 0` and `f(b) ≥ 0` imply
`f ≥ 0` everywhere on `[a, b]`. -/
lemma nonneg_of_concave_deriv {f f' f'' f''' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ Set.Icc a b, HasDerivAt f'' (f''' x) x)
    (hf''' : ∀ x ∈ Set.Icc a b, f''' x ≤ 0)
    (hstart : 0 ≤ f' a ∨ f'' a ≤ 0) (ha : 0 ≤ f a) (hb : 0 ≤ f b) :
    ∀ x ∈ Set.Icc a b, 0 ≤ f x := by
  have hf''_antitone :
      ∀ {u v : ℝ}, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u ≤ v → f'' v ≤ f'' u := by
    intro u v hu hv huv
    rcases eq_or_lt_of_le huv with rfl | hlt
    · exact le_rfl
    · have hcont : ContinuousOn f'' (Set.Icc u v) := fun y hy =>
        (hf'' y ⟨hu.1.trans hy.1, hy.2.trans hv.2⟩).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope f'' f''' hlt hcont
        (fun y hy => hf'' y ⟨hu.1.trans hy.1.le, hy.2.le.trans hv.2⟩)
      have hle := hf''' c ⟨hu.1.trans hc.1.le, hc.2.le.trans hv.2⟩
      rw [eq_div_iff (sub_ne_zero.mpr (ne_of_gt hlt))] at hs; nlinarith
  rcases hstart with hfa_nn | hf''a_np
  · intro x hx
    by_cases hfx' : 0 ≤ f' x
    · have hfp_ax : ∀ y ∈ Set.Icc a x, 0 ≤ f' y :=
        min_le_of_second_deriv_nonpos
          (fun y hy => hf' y ⟨hy.1, hy.2.trans hx.2⟩)
          (fun y hy => hf'' y ⟨hy.1, hy.2.trans hx.2⟩)
          (fun y hy => hf''' y ⟨hy.1, hy.2.trans hx.2⟩)
          hfa_nn hfx'
      exact nonneg_of_deriv_nonneg (fun y hy => hf y ⟨hy.1, hy.2.trans hx.2⟩) hfp_ax ha x
        ⟨hx.1, le_rfl⟩
    · push Not at hfx'
      have hax : a < x := by
        rcases eq_or_lt_of_le hx.1 with rfl | hlt
        · linarith
        · exact hlt
      have hcont' : ContinuousOn f' (Set.Icc a x) := fun y hy =>
        (hf' y ⟨hy.1, hy.2.trans hx.2⟩).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope f' f'' hax hcont'
        (fun y hy => hf' y ⟨hy.1.le, hy.2.le.trans hx.2⟩)
      have hf''c : f'' c ≤ 0 := by
        rw [eq_div_iff (sub_ne_zero.mpr (ne_of_gt hax))] at hs; nlinarith
      have hfp_xb : ∀ y ∈ Set.Icc x b, f' y ≤ 0 := by
        intro y hy
        rcases eq_or_lt_of_le hy.1 with rfl | hxy
        · exact hfx'.le
        · have hcont'2 : ContinuousOn f' (Set.Icc x y) := fun z hz =>
            (hf' z ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩).continuousAt.continuousWithinAt
          obtain ⟨c2, hc2, hs2⟩ := exists_hasDerivAt_eq_slope f' f'' hxy hcont'2
            (fun z hz => hf' z ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩)
          have hle2 : f'' c2 ≤ f'' c :=
            hf''_antitone ⟨hc.1.le, hc.2.le.trans hx.2⟩
              ⟨hx.1.trans hc2.1.le, hc2.2.le.trans hy.2⟩ (le_trans hc.2.le hc2.1.le)
          rw [eq_div_iff (sub_ne_zero.mpr (ne_of_gt hxy))] at hs2; nlinarith
      exact nonneg_of_deriv_nonpos (fun y hy => hf y ⟨hx.1.trans hy.1, hy.2⟩) hfp_xb hb x
        ⟨le_rfl, hx.2⟩
  · have hf''_all : ∀ x ∈ Set.Icc a b, f'' x ≤ 0 := fun x hx =>
      (hf''_antitone ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1).trans hf''a_np
    exact min_le_of_second_deriv_nonpos hf hf' hf''_all ha hb

/-- **Specialised Quartic Concave-Derivative Lemma:**
For `F(z) = a₀ + a₁ z + a₂ z² + a₃ z³ - a₄ z⁴` with `a₄ ≥ 0` on `[u, v]`:
if `a₃ ≤ 4 a₄ u` (so `F''' ≤ 0` on `[u, v]`), `(F'(u) ≥ 0 ∨ F''(u) ≤ 0)`, `F(u), F(v) ≥ 0`,
then `F(z) ≥ 0` for all `z ∈ [u, v]`. -/
lemma quartic_nonneg_concave_deriv {a0 a1 a2 a3 a4 u v z : ℝ}
    (ha4 : 0 ≤ a4) (hu : u ≤ z) (hv : z ≤ v)
    (hinf : a3 ≤ 4 * a4 * u)
    (hstart : 0 ≤ a1 + 2 * a2 * u + 3 * a3 * u ^ 2 - 4 * a4 * u ^ 3 ∨
              2 * a2 + 6 * a3 * u - 12 * a4 * u ^ 2 ≤ 0)
    (hFu : 0 ≤ a0 + a1 * u + a2 * u ^ 2 + a3 * u ^ 3 - a4 * u ^ 4)
    (hFv : 0 ≤ a0 + a1 * v + a2 * v ^ 2 + a3 * v ^ 3 - a4 * v ^ 4) :
    0 ≤ a0 + a1 * z + a2 * z ^ 2 + a3 * z ^ 3 - a4 * z ^ 4 := by
  let f : ℝ → ℝ := fun x => a0 + a1 * x + a2 * x ^ 2 + a3 * x ^ 3 - a4 * x ^ 4
  let f' : ℝ → ℝ := fun x => a1 + 2 * a2 * x + 3 * a3 * x ^ 2 - 4 * a4 * x ^ 3
  let f'' : ℝ → ℝ := fun x => 2 * a2 + 6 * a3 * x - 12 * a4 * x ^ 2
  let f''' : ℝ → ℝ := fun x => 6 * a3 - 24 * a4 * x
  have hf : ∀ x ∈ Set.Icc u v, HasDerivAt f (f' x) x := fun x _ => by
    have h1 := ((hasDerivAt_const x a0).add ((hasDerivAt_id x).const_mul a1)).add
      ((hasDerivAt_pow 2 x).const_mul a2)
    have h2 := (h1.add ((hasDerivAt_pow 3 x).const_mul a3)).sub ((hasDerivAt_pow 4 x).const_mul a4)
    have hf_eq : ((((fun _ : ℝ => a0) + (fun y : ℝ => a1 * id y)) + (fun y : ℝ => a2 * y ^ 2)) +
        (fun y : ℝ => a3 * y ^ 3)) - (fun y : ℝ => a4 * y ^ 4) = f := by funext y; simp [f]
    have hfp_eq : 0 + a1 * 1 + a2 * ((2 : ℕ) * x ^ (2 - 1)) +
        a3 * ((3 : ℕ) * x ^ (3 - 1)) - a4 * ((4 : ℕ) * x ^ (4 - 1)) = f' x := by
      dsimp [f']; norm_num; ring
    rw [hf_eq, hfp_eq] at h2; exact h2
  have hf' : ∀ x ∈ Set.Icc u v, HasDerivAt f' (f'' x) x := fun x _ => by
    have h1 := ((hasDerivAt_const x a1).add ((hasDerivAt_id x).const_mul (2 * a2))).add
      ((hasDerivAt_pow 2 x).const_mul (3 * a3))
    have h2 := h1.sub ((hasDerivAt_pow 3 x).const_mul (4 * a4))
    have hf_eq : (((fun _ : ℝ => a1) + (fun y : ℝ => 2 * a2 * id y)) +
        (fun y : ℝ => 3 * a3 * y ^ 2)) - (fun y : ℝ => 4 * a4 * y ^ 3) = f' := by
      funext y; simp [f']
    have hfp_eq : 0 + 2 * a2 * 1 + 3 * a3 * ((2 : ℕ) * x ^ (2 - 1)) -
        4 * a4 * ((3 : ℕ) * x ^ (3 - 1)) = f'' x := by
      dsimp [f'']; norm_num; ring
    rw [hf_eq, hfp_eq] at h2; exact h2
  have hf'' : ∀ x ∈ Set.Icc u v, HasDerivAt f'' (f''' x) x := fun x _ => by
    have h1 := ((hasDerivAt_const x (2 * a2)).add ((hasDerivAt_id x).const_mul (6 * a3))).sub
      ((hasDerivAt_pow 2 x).const_mul (12 * a4))
    have hf_eq : ((fun _ : ℝ => 2 * a2) + (fun y : ℝ => 6 * a3 * id y)) -
        (fun y : ℝ => 12 * a4 * y ^ 2) = f'' := by funext y; simp [f'']
    have hfp_eq : 0 + 6 * a3 * 1 - 12 * a4 * ((2 : ℕ) * x ^ (2 - 1)) = f''' x := by
      dsimp [f''']; norm_num; ring
    rw [hf_eq, hfp_eq] at h1; exact h1
  have hf''' : ∀ x ∈ Set.Icc u v, f''' x ≤ 0 := fun x hx => by dsimp [f''']; nlinarith [hx.1]
  exact nonneg_of_concave_deriv hf hf' hf'' hf''' hstart hFu hFv z ⟨hu, hv⟩

/-- **Specialised Quartic Negative-Half Lemma (on `[u, 0]` with `a₁ ≤ 0, a₃ ≥ 0, a₄ ≥ 0`):**
On `z ≤ 0`, `F''' ≥ 0` so `F'` is convex and `F'(0) = a₁ ≤ 0` forces `F(z) ≥ min(F(u), F(0))`. -/
lemma quartic_nonneg_neg_half {a0 a1 a2 a3 a4 u z : ℝ}
    (ha1 : a1 ≤ 0) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4) (hu : u ≤ z) (hz0 : z ≤ 0)
    (hFu : 0 ≤ a0 + a1 * u + a2 * u ^ 2 + a3 * u ^ 3 - a4 * u ^ 4) (hF0 : 0 ≤ a0) :
    0 ≤ a0 + a1 * z + a2 * z ^ 2 + a3 * z ^ 3 - a4 * z ^ 4 := by
  have h := quartic_nonneg_concave_deriv (a0 := a0) (a1 := -a1) (a2 := a2) (a3 := -a3) (a4 := a4)
    (u := 0) (v := -u) (z := -z) ha4 (by linarith) (by linarith) (by linarith)
    (Or.inl (by linarith)) (by ring_nf; exact hF0) (by ring_nf at hFu ⊢; linarith)
  have heq : a0 + -a1 * -z + a2 * (-z) ^ 2 + -a3 * (-z) ^ 3 - a4 * (-z) ^ 4 =
      a0 + a1 * z + a2 * z ^ 2 + a3 * z ^ 3 - a4 * z ^ 4 := by ring
  linarith

/-- Nonnegativity of `a0 + q1 y + q2 y²` on `ℝ` from `a0 ≥ 0`, `q2 ≥ 0`, and
`4 a0 q2 - q1² ≥ 0`. -/
lemma quad_all_real_nonneg {a0 q1 q2 y : ℝ}
    (ha0 : 0 ≤ a0) (hq2 : 0 ≤ q2) (hdisc : 0 ≤ 4 * a0 * q2 - q1 ^ 2) :
    0 ≤ a0 + q1 * y + q2 * y ^ 2 := by
  rcases eq_or_lt_of_le hq2 with h0 | hpos
  · subst h0
    have hq1 : q1 = 0 := by nlinarith only [hdisc, sq_nonneg q1]
    subst hq1; linarith only [ha0]
  · have hid : 4 * q2 * (a0 + q1 * y + q2 * y ^ 2) =
        (2 * q2 * y + q1) ^ 2 + (4 * a0 * q2 - q1 ^ 2) := by ring
    nlinarith only [hid, hpos, hdisc, sq_nonneg (2 * q2 * y + q1)]

/-! ### Part V: Factored Master-Kernel Quartic Numerator `masterP` -/

/-- Factored polynomial numerator `P(b₂, b₄, η, t, v, D) = -D³ (b₂ Q₂ - 2 t Q₃ + b₄ Q₄ + η)`. -/
def masterP (b2 b4 eta t v D : ℝ) : ℝ :=
  (2 * b2 - eta) * D ^ 3 - b2 * D ^ 2 * v ^ 2 - 6 * b4 * D ^ 4
    - 12 * (b4 - 1) * D ^ 3 * t * v
    + (12 * b4 * D ^ 3 - 6 * (b4 - 1) * D ^ 2 * t ^ 2) * v ^ 2
    + (4 * b4 - 2) * D * (2 * D + 1) * t * v ^ 3
    - b4 * (3 * D ^ 2 + 2 * D + 1) * v ^ 4

lemma masterP_eq_neg_D3_mul (b2 b4 eta t x y : ℝ) (hD : 1 + x * y ≠ 0) :
    -(1 + x * y) ^ 3 *
      (b2 * kernQ2 t x y - 2 * t * kernQ3 t x y + b4 * kernQ4 t x y + eta) =
      masterP b2 b4 eta t (t - x - y) (1 + x * y) := by
  unfold kernQ2 kernQ3 kernQ4 masterP
  field_simp [hD]; ring

end CataloguedProofsAllD.ShiftedRGCommon
