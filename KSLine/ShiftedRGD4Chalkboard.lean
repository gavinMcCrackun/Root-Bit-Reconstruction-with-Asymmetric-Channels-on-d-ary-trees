/-
Copyright (c) 2026 Root Bit Estimation Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Root Bit Estimation Contributors
-/
import Foundation.DTreeModel
import Foundation.PostEdgeLadderAllD
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Quaternary (`d = 4`): Zero-SOS Chalkboard & First-Year Calculus Shifted-RG Proof (`DTreeModel`)

100% self-contained Lean 4 formalization inside `Foundation.DTreeModel` and
`Foundation.PostEdgeLadderAllD` (with **ZERO SOS squares, ZERO Bernstein tables, ZERO Pell brackets,
ZERO `decide`, ZERO `√2`, and ZERO `√3`**) of exact Kesten–Stigum non-estimability
(`¬ EstimableD 4 p q`) across the **entire closed straight quaternary Kesten–Stigum segment**
`4 * (1 - p - q)^2 = 1`, `p^2 - 4 * p * q + q^2 ≤ 0` (`2 - √3 ≤ p / q ≤ 2 + √3`), placed on the
exact `(1 + √4) = 3` resonant integer potential

  `H₁₁(x) := 18 * x^2 - 12 * t * x^3 + 12 * x^4`,
  `Ψ(n)   := M₂(n) * exp(E_{μ_n}[H₁₁(X_n)])`.

## Zero-SOS Chalkboard Architecture (Dedicated `d = 4` Edge Case Alongside `d = 2, 3` and `d ≥ 5`)
1. **Balanced `2 × 2` Quaternary Merge (`edgeMu_succ_eq_bal2x2`, `edgeX_succ_eq_bal2x2_general`,
   `midX_support_nonneg_u11`, `midM2_ge_edgeM2`):**
   Splits `DTree 4 (n + 1) ≃ (DTree 4 n × DTree 4 n) × (DTree 4 n × DTree 4 n)` into two
   symmetric 2-child merges, establishing the unconditional zero-`√3` intermediate envelope
   `0 ≤ 3/4 + t x̃ - x̃^2`.
2. **First-Year Calculus Unimodality Engine (`min_le_of_deriv_nonneg_or_nonpos`,
   `quartic_unimodal_nonneg`, `quartic_lin_unimodal_nonneg`, `unimodal_of_antitone_factor_deriv`):**
   Elementary Mean Value Theorem unimodality reduces quartics directly to interval endpoints.
3. **Step 2 Zero-SOS Chalkboard Proof (`u11_step2_p3_chalkboard`):**
   Exact resonant `(a₂, a₄) = (18, 12)` collapse `K_step2 = -(3 / (4 D^3)) * P₃(v, D, t)` and
   `p3Quad_miracle_identity`, reducing `P₃ ≥ 0` to 1D boundaries (`v = 0`, `q_prod = 0`, `x = y`).
4. **Step 1 Zero-SOS Chalkboard Proof (`u11_step1_kernel_chalkboard`):**
   1-term pure-integer zero-mean gauge `g(y) = -4 t y³` plus free `2 Δ_I(μ)` slack
   (`M₂(n) ≤ 1/4`) yields `-(1/2) M₂(n)²` decay per generation.

## Flagship Theorems (`DTreeModel`)
- `not_estimableD_ks_closed_segment_d4`
- `not_estimableD_ks_of_ratio_le_tricritical_d4`
-/

namespace CataloguedProofsAllD.ShiftedRGD4Chalkboard

open scoped BigOperators
open RootBitEstimation RootBitEstimationD CataloguedProofsAllD.PostEdgeLadderAllD

/-! ### Part I: Quaternary `DTree 4` Bridges & `2 × 2` Balanced Equivalence -/

/-- Equivalence splitting a depth-`(n + 1)` quaternary tree into two balanced pairs. -/
def dTree4Equiv (n : ℕ) :
    DTree 4 (n + 1) ≃ (DTree 4 n × DTree 4 n) × (DTree 4 n × DTree 4 n) where
  toFun | .node c => ((c 0, c 1), (c 2, c 3))
  invFun | ((c0, c1), (c2, c3)) => .node ![c0, c1, c2, c3]
  left_inv := fun s => by
    cases s with
    | node c => dsimp only; congr 1; funext i; fin_cases i <;> rfl
  right_inv := fun ((_, _), (_, _)) => rfl

lemma sum_dTree4_succ {M : Type*} [AddCommMonoid M] {n : ℕ} (f : DTree 4 (n + 1) → M) :
    ∑ s : DTree 4 (n + 1), f s =
      ∑ p1 : DTree 4 n × DTree 4 n, ∑ p2 : DTree 4 n × DTree 4 n,
        f (.node ![p1.1, p1.2, p2.1, p2.2]) := by
  have h := Fintype.sum_equiv (dTree4Equiv n) f
    (fun p => f (.node ![p.1.1, p.1.2, p.2.1, p.2.2]))
    (fun s => by
      cases s with
      | node c =>
        change f (.node c) = f (.node ![c 0, c 1, c 2, c 3])
        congr 2; funext i; fin_cases i <;> rfl)
  rw [h, Fintype.sum_prod_type]

lemma ks_theta_d4_eq {p q : ℝ} (hpq : p + q < 1) (hKS : (4 : ℝ) * (1 - p - q) ^ 2 = 1) :
    1 - p - q = 1 / 2 := by
  have hpos : 0 < 1 - p - q := by linarith
  nlinarith only [hKS, hpos]

lemma edgeX_bounds_q4 {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hKS : (4 : ℝ) * (1 - p - q) ^ 2 = 1) (n : ℕ) (s : DTree 4 n) :
    -(1 / 2 : ℝ) * Real.sqrt (q / p) ≤ edgeX 4 p q n s ∧
      edgeX 4 p q n s ≤ (1 / 2 : ℝ) * Real.sqrt (p / q) := by
  have h := edgeX_bounds (d := 4) (by omega) hp0 hq0 hpq (by simpa using hKS) n s
  have h4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4] at h; exact h

lemma edgeX_support_q4 {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hKS : (4 : ℝ) * (1 - p - q) ^ 2 = 1) (n : ℕ) (s : DTree 4 n) :
    0 ≤ 1 / 4 + statT p q / 2 * edgeX 4 p q n s - edgeX 4 p q n s ^ 2 := by
  have h := edgeX_support_nonneg (d := 4) (by omega) hp0 hq0 hpq (by simpa using hKS) n s
  have h4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4] at h; norm_num at h ⊢; exact h

lemma edgeM2_d4_le_quarter {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hKS : (4 : ℝ) * (1 - p - q) ^ 2 = 1) (n : ℕ) :
    edgeM2 4 p q n ≤ 1 / 4 := by
  have h := edgeM2_le_inv_d (d := 4) (by omega) hp0 hq0 hpq (by simpa using hKS) n
  norm_num at h; exact h

lemma tvDistD4_sq_le_edgeM2 {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hKS : (4 : ℝ) * (1 - p - q) ^ 2 = 1) (n : ℕ) :
    tvDistD 4 p q n ^ 2 ≤ statU p q * edgeM2 4 p q n := by
  have h := four_div_d_tvDistD_sq_le_edgeM2 (d := 4) (by omega) hp0 hq0 hpq (by simpa using hKS) n
  norm_num at h; exact h

/-! ### Part II: Balanced `2 × 2` Merge, Unconditional `3/4 + t x̃ - x̃^2 ≥ 0` Envelope & DPI -/

/-- Intermediate 2-child pair marginal `μ̃_n(c₁, c₂) = μ(c₁) μ(c₂) (1 + x(c₁) x(c₂))`. -/
noncomputable def midMu (p q : ℝ) (n : ℕ) (c1 c2 : DTree 4 n) : ℝ :=
  edgeMu 4 p q n c1 * edgeMu 4 p q n c2 * mergeD (edgeX 4 p q n c1) (edgeX 4 p q n c2)

/-- Intermediate 2-child pair coordinate `x̃_n(c₁, c₂) = mergeX t (x(c₁)) (x(c₂))`. -/
noncomputable def midX (p q : ℝ) (n : ℕ) (c1 c2 : DTree 4 n) : ℝ :=
  mergeX (statT p q) (edgeX 4 p q n c1) (edgeX 4 p q n c2)

/-- Intermediate pair moments `M̃_f(n) = E_{μ̃_n}[f(X̃)]`. -/
noncomputable def midPhiX (p q : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑ c1 : DTree 4 n, ∑ c2 : DTree 4 n, midMu p q n c1 c2 * f (midX p q n c1 c2)

/-- Inequality-(I) defect kernel `deltaI t x y := Q₂(t, x, y) + 2 t (x + y) - 2 (x^2 + y^2) ≤ 0`. -/
noncomputable def deltaI (t x y : ℝ) : ℝ :=
  kernQ2 t x y + 2 * t * (x + y) - 2 * (x ^ 2 + y ^ 2)

private lemma prod_ge_neg_c_of_quad {c b t a y : ℝ} (hc0 : 0 ≤ c)
    (ha : 0 ≤ c + b * t * a - a ^ 2) (hy : 0 ≤ c + b * t * y - y ^ 2) : -c ≤ a * y := by
  rcases le_or_gt 0 a with ha0 | ha0 <;> rcases le_or_gt 0 y with hy0 | hy0
  · nlinarith [mul_nonneg ha0 hy0]
  · have hid : (-y) * (c + b * t * a - a ^ 2) + a * (c + b * t * y - y ^ 2) =
        (a - y) * (c + a * y) := by ring
    have hnn : 0 ≤ (a - y) * (c + a * y) := by rw [← hid]; nlinarith
    have hpos : 0 < a - y := by linarith
    have h1 : 0 ≤ c + a * y := nonneg_of_mul_nonneg_right hnn hpos
    linarith
  · have hid : (-a) * (c + b * t * y - y ^ 2) + y * (c + b * t * a - a ^ 2) =
        (y - a) * (c + a * y) := by ring
    have hnn : 0 ≤ (y - a) * (c + a * y) := by rw [← hid]; nlinarith
    have hpos : 0 < y - a := by linarith
    have h1 : 0 ≤ c + a * y := nonneg_of_mul_nonneg_right hnn hpos
    linarith
  · nlinarith [mul_pos_of_neg_of_neg ha0 hy0]

lemma abs_le_one_of_q4 {t x : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 1 / 4 + t / 2 * x - x ^ 2) : |x| ≤ 1 := by
  have ht_le : t ≤ 3 / 2 := by nlinarith
  rw [abs_le]
  constructor
  · by_contra hlt; push Not at hlt
    have htx : t / 2 * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    nlinarith
  · by_contra hgt; push Not at hgt
    have htx : t / 2 * x ≤ (3 / 4 : ℝ) * x := by nlinarith
    nlinarith

lemma pre_quad_of_q4 {t x : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 1 / 4 + t / 2 * x - x ^ 2) : 0 ≤ 1 + t * x - x ^ 2 := by
  have habs := abs_le_one_of_q4 ht0 ht2 hx
  have ht_le : t ≤ 3 / 2 := by nlinarith
  have hx_lo : -1 ≤ x := (abs_le.mp habs).1
  nlinarith

lemma mergeD_ge_three_fourths_of_q4 {t x y : ℝ}
    (hx : 0 ≤ 1 / 4 + t / 2 * x - x ^ 2) (hy : 0 ≤ 1 / 4 + t / 2 * y - y ^ 2) :
    3 / 4 ≤ mergeD x y := by
  have h1 : 0 ≤ 1 / 4 + (1 / 2 : ℝ) * t * x - x ^ 2 := by linarith
  have h2 : 0 ≤ 1 / 4 + (1 / 2 : ℝ) * t * y - y ^ 2 := by linarith
  have hp := prod_ge_neg_c_of_quad (by norm_num : (0 : ℝ) ≤ 1 / 4) h1 h2
  unfold mergeD; linarith

lemma mergeD_ge_one_fourth_of_u11 {t x y : ℝ}
    (hx : 0 ≤ 3 / 4 + t * x - x ^ 2) (hy : 0 ≤ 3 / 4 + t * y - y ^ 2) :
    1 / 4 ≤ mergeD x y := by
  have h1 : 0 ≤ 3 / 4 + 1 * t * x - x ^ 2 := by linarith
  have h2 : 0 ≤ 3 / 4 + 1 * t * y - y ^ 2 := by linarith
  have hp := prod_ge_neg_c_of_quad (by norm_num : (0 : ℝ) ≤ 3 / 4) h1 h2
  unfold mergeD; linarith

private lemma mergeX_mono_left {t x1 x1' x2 : ℝ}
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

private lemma mergeX_comm (t x1 x2 : ℝ) : mergeX t x1 x2 = mergeX t x2 x1 := by
  unfold mergeX; ring

/-- Pure real-algebra `U11` intermediate envelope: for EVERY `t ≥ 0`, if `x₁, x₂` lie on the
quaternary parabola `q₄ : 0 ≤ 1 / 4 + (t / 2) x - x²`, then `mergeX t x₁ x₂` lies on
`0 ≤ 3 / 4 + t x̃ - x̃²`. -/
theorem mergeX_support_u11_of_q4 {t x1 x2 : ℝ} (ht0 : 0 ≤ t)
    (hq4_1 : 0 ≤ 1 / 4 + t / 2 * x1 - x1 ^ 2)
    (hq4_2 : 0 ≤ 1 / 4 + t / 2 * x2 - x2 ^ 2) :
    0 ≤ 3 / 4 + t * mergeX t x1 x2 - mergeX t x1 x2 ^ 2 := by
  have hrad_pos : 0 < t ^ 2 + 4 := by positivity
  have hsq_rad : Real.sqrt (t ^ 2 + 4) ^ 2 = t ^ 2 + 4 := Real.sq_sqrt hrad_pos.le
  have hrad_ge2 : 2 ≤ Real.sqrt (t ^ 2 + 4) := by
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (t ^ 2 + 4) := Real.sqrt_le_sqrt (by nlinarith)
  set s := (Real.sqrt (t ^ 2 + 4) - t) / 2
  have hs_quad : s ^ 2 + t * s = 1 := by dsimp [s]; nlinarith [hsq_rad]
  have hs_pos : 0 < s := by
    dsimp [s]; have : t < Real.sqrt (t ^ 2 + 4) := by nlinarith [hrad_ge2, hsq_rad]
    linarith
  have hs_le1 : s ≤ 1 := by nlinarith [hs_quad, hs_pos, ht0]
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have ht_eq : t = 1 / s - s := by field_simp [hs_ne]; linarith [hs_quad]
  set r := 1 / s ^ 2
  have hr_ge1 : 1 ≤ r := by
    dsimp [r]; rw [one_le_div (sq_pos_of_pos hs_pos)]; nlinarith [hs_pos, hs_le1]
  have hr_ne : r ≠ 0 := by linarith
  set xlo := -s / 2
  set xhi := 1 / (2 * s)
  have htxlo : t * xlo = -(1 / 2 : ℝ) * (1 - 1 / r) := by
    dsimp [xlo, r]; rw [ht_eq]; field_simp [hs_ne]
  have hxlo2 : xlo ^ 2 = 1 / (4 * r) := by dsimp [xlo, r]; field_simp [hs_ne]; ring
  have htxhi : t * xhi = (1 / 2 : ℝ) * (r - 1) := by
    dsimp [xhi, r]; rw [ht_eq]; field_simp [hs_ne]
  have hxhi2 : xhi ^ 2 = r / 4 := by dsimp [xhi, r]; field_simp [hs_ne]; ring
  have hfac : ∀ y : ℝ, 1 / 4 + t / 2 * y - y ^ 2 = (y - xlo) * (xhi - y) := fun y => by
    dsimp [xlo, xhi]; rw [ht_eq]; field_simp [hs_ne]; ring
  have hbounds : ∀ {y : ℝ}, 0 ≤ 1 / 4 + t / 2 * y - y ^ 2 → xlo ≤ y ∧ y ≤ xhi := fun {y} hy => by
    rw [hfac] at hy
    have hgap : 0 < xhi - xlo := by
      dsimp [xlo, xhi]
      have h1 : 0 < 1 / (2 * s) := by positivity
      linarith
    constructor
    · by_contra hlt; push Not at hlt; nlinarith
    · by_contra hlt; push Not at hlt; nlinarith
  have ⟨hx1_lo, hx1_hi⟩ := hbounds hq4_1
  have ⟨hx2_lo, hx2_hi⟩ := hbounds hq4_2
  have hq4_lo : 0 ≤ 1 / 4 + t / 2 * xlo - xlo ^ 2 := by rw [hfac]; simp
  have hq4_hi : 0 ≤ 1 / 4 + t / 2 * xhi - xhi ^ 2 := by rw [hfac]; simp
  have hpre_of_q4 : ∀ y, xlo ≤ y → 0 ≤ 1 / 4 + t / 2 * y - y ^ 2 → 0 ≤ 1 + t * y - y ^ 2 := by
    intro y hylo hqy
    have htx_ge : -(1 / 2 : ℝ) ≤ t * y := by
      have h1 : t * xlo ≤ t * y := mul_le_mul_of_nonneg_left hylo ht0
      have h2 : 0 ≤ 1 / r := by positivity
      linarith only [h1, htxlo, h2]
    linarith only [hqy, htx_ge]
  set xt_lo := mergeX t xlo xlo
  set xt_hi := mergeX t xhi xhi
  set xt := mergeX t x1 x2
  have hD_pos : ∀ a b, (0 ≤ 1 / 4 + t / 2 * a - a ^ 2) → (0 ≤ 1 / 4 + t / 2 * b - b ^ 2) →
      0 < 1 + a * b := fun a b ha hb => by
    have := mergeD_ge_three_fourths_of_q4 ha hb; unfold mergeD at this; linarith
  have hxt_lo_le : xt_lo ≤ xt := by
    have h1 := mergeX_mono_left (hD_pos xlo xlo hq4_lo hq4_lo) (hD_pos x1 xlo hq4_1 hq4_lo)
      (hpre_of_q4 xlo le_rfl hq4_lo) hx1_lo
    have h2 := mergeX_mono_left (hD_pos xlo x1 hq4_lo hq4_1) (hD_pos x2 x1 hq4_2 hq4_1)
      (hpre_of_q4 x1 hx1_lo hq4_1) hx2_lo
    rw [mergeX_comm t xlo x1, mergeX_comm t x2 x1] at h2
    exact le_trans h1 h2
  have hxt_le_hi : xt ≤ xt_hi := by
    have h1 := mergeX_mono_left (hD_pos x1 x2 hq4_1 hq4_2) (hD_pos xhi x2 hq4_hi hq4_2)
      (hpre_of_q4 x2 hx2_lo hq4_2) hx1_hi
    have h2 := mergeX_mono_left (hD_pos x2 xhi hq4_2 hq4_hi) (hD_pos xhi xhi hq4_hi hq4_hi)
      (hpre_of_q4 xhi (le_trans hx1_lo hx1_hi) hq4_hi) hx2_hi
    rw [mergeX_comm t x2 xhi] at h2
    exact le_trans h1 h2
  have hflo_nn : 0 ≤ 3 / 4 + t * xt_lo - xt_lo ^ 2 := by
    have hDlo_ne : 1 + xlo * xlo ≠ 0 := by nlinarith only [mul_self_nonneg xlo]
    have hq := mergeX_quad_eq (t := t) hDlo_ne
    change 1 + t * xt_lo - xt_lo ^ 2 = _ at hq
    have hq_val : (1 + t * xlo - xlo ^ 2) * (1 + t * xlo - xlo ^ 2) / (1 + xlo * xlo) ^ 2 =
        (2 * r + 1) ^ 2 / (4 * r + 1) ^ 2 := by
      rw [show xlo * xlo = xlo ^ 2 by ring, htxlo, hxlo2]
      have hden1 : 1 + 1 / (4 * r) ≠ 0 := by positivity
      field_simp [hden1, hr_ne, show 4 * r + 1 ≠ 0 by linarith only [hr_ge1]]; ring
    have heq : 3 / 4 + t * xt_lo - xt_lo ^ 2 = (8 * r + 3) / (4 * (4 * r + 1) ^ 2) := by
      rw [show 3 / 4 + t * xt_lo - xt_lo ^ 2 = (1 + t * xt_lo - xt_lo ^ 2) - 1 / 4 by ring,
        hq, hq_val]
      field_simp [show 4 * r + 1 ≠ 0 by linarith only [hr_ge1]]; ring
    rw [heq]; positivity
  have hfhi_nn : 0 ≤ 3 / 4 + t * xt_hi - xt_hi ^ 2 := by
    have hDhi_ne : 1 + xhi * xhi ≠ 0 := by nlinarith only [mul_self_nonneg xhi]
    have hq := mergeX_quad_eq (t := t) hDhi_ne
    change 1 + t * xt_hi - xt_hi ^ 2 = _ at hq
    have hq_val : (1 + t * xhi - xhi ^ 2) * (1 + t * xhi - xhi ^ 2) / (1 + xhi * xhi) ^ 2 =
        (r + 2) ^ 2 / (r + 4) ^ 2 := by
      rw [show xhi * xhi = xhi ^ 2 by ring, htxhi, hxhi2]
      have hden1 : 1 + r / 4 ≠ 0 := by positivity
      field_simp [hden1, show r + 4 ≠ 0 by linarith only [hr_ge1]]; ring
    have heq : 3 / 4 + t * xt_hi - xt_hi ^ 2 = r * (3 * r + 8) / (4 * (r + 4) ^ 2) := by
      rw [show 3 / 4 + t * xt_hi - xt_hi ^ 2 = (1 + t * xt_hi - xt_hi ^ 2) - 1 / 4 by ring,
        hq, hq_val]
      field_simp [show r + 4 ≠ 0 by linarith only [hr_ge1]]; ring
    rw [heq]; positivity
  rcases eq_or_lt_of_le (le_trans hxt_lo_le hxt_le_hi) with heq | hlt
  · have : xt = xt_lo := le_antisymm (heq ▸ hxt_le_hi) hxt_lo_le
    rw [this]; exact hflo_nn
  · have hconc :
        (xt_hi - xt_lo) * (3 / 4 + t * xt - xt ^ 2) =
        (xt_hi - xt) * (3 / 4 + t * xt_lo - xt_lo ^ 2) +
        (xt - xt_lo) * (3 / 4 + t * xt_hi - xt_hi ^ 2) +
        (xt_hi - xt_lo) * (xt - xt_lo) * (xt_hi - xt) := by ring
    have hpos : 0 < xt_hi - xt_lo := by linarith
    have hrhs : 0 ≤ (xt_hi - xt_lo) * (3 / 4 + t * xt - xt ^ 2) := by
      rw [hconc]
      have hA : 0 ≤ (xt_hi - xt) * (3 / 4 + t * xt_lo - xt_lo ^ 2) :=
        mul_nonneg (by linarith) hflo_nn
      have hB : 0 ≤ (xt - xt_lo) * (3 / 4 + t * xt_hi - xt_hi ^ 2) :=
        mul_nonneg (by linarith) hfhi_nn
      have hC : 0 ≤ (xt_hi - xt_lo) * (xt - xt_lo) * (xt_hi - xt) :=
        mul_nonneg (mul_nonneg hpos.le (by linarith)) (by linarith)
      linarith
    exact nonneg_of_mul_nonneg_right hrhs hpos

/-- **Unconditional Zero-`√3` Intermediate Envelope (`U11`, `DTree 4`):**
For EVERY `(p, q)` on the straight quaternary KS half-line (`0 < q ≤ p`, `4 (1 - p - q)^2 = 1`,
WITHOUT even requiring the tricritical sliver `p^2 - 4 p q + q^2 ≤ 0`!), every pair-merge
value `x̃ = midX p q n c₁ c₂` satisfies `0 ≤ 3 / 4 + t * x̃ - x̃^2`. -/
theorem midX_support_nonneg_u11 {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hKS : (4 : ℝ) * (1 - p - q) ^ 2 = 1) (hqp : q ≤ p) (n : ℕ) (c1 c2 : DTree 4 n) :
    0 ≤ 3 / 4 + statT p q * midX p q n c1 c2 - midX p q n c1 c2 ^ 2 :=
  mergeX_support_u11_of_q4 (statT_nonneg hp0 hq0 hqp)
    (edgeX_support_q4 hp0 hq0 hpq hKS n c1) (edgeX_support_q4 hp0 hq0 hpq hKS n c2)

/-- Pairwise intermediate factorization via `binary_channel_merge_id` (all `p, q > 0`, `p + q < 1`). -/
private lemma pair_channel_eq_mid {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n : ℕ) (c1 c2 : DTree 4 n) :
    let P12 := edgeP 4 p q n c1 * edgeP 4 p q n c2
    let Q12 := edgeQ 4 p q n c1 * edgeQ 4 p q n c2
    0 < midMu p q n c1 c2 ∧
    statPi0 p q * P12 + statPi1 p q * Q12 = midMu p q n c1 c2 ∧
    Real.sqrt (statU p q) * (statPi0 p q * statPi1 p q * (P12 - Q12) /
      (statPi0 p q * P12 + statPi1 p q * Q12)) = midX p q n c1 c2 := by
  intro P12 Q12
  have h1 := edgeP_edgeQ_pos (d := 4) hp0 hq0 hpq n c1
  have h2 := edgeP_edgeQ_pos (d := 4) hp0 hq0 hpq n c2
  have hμ1 := edgeMu_pos (d := 4) hp0 hq0 hpq n c1
  have hμ2 := edgeMu_pos (d := 4) hp0 hq0 hpq n c2
  have hπ0 := statPi0_pos hp0 hq0; have hπ1 := statPi1_pos hp0 hq0
  have hμ12_pos : 0 < statPi0 p q * P12 + statPi1 p q * Q12 := by
    dsimp [P12, Q12]; have := h1.1; have := h1.2; have := h2.1; have := h2.2; positivity
  have ⟨hm, hx⟩ := binary_channel_merge_id hp0 hq0 hμ1 hμ2
  have hm' : statPi0 p q * P12 + statPi1 p q * Q12 = midMu p q n c1 c2 := hm
  have hmid_pos : 0 < midMu p q n c1 c2 := hm' ▸ hμ12_pos
  have hD_ne : mergeD (edgeX 4 p q n c1) (edgeX 4 p q n c2) ≠ 0 := by
    intro h0; unfold midMu at hmid_pos; rw [h0, mul_zero] at hmid_pos; exact lt_irrefl 0 hmid_pos
  refine ⟨hmid_pos, hm', ?_⟩
  rw [hm', ← mul_div_assoc]
  have hx' : Real.sqrt (statU p q) * (statPi0 p q * statPi1 p q * (P12 - Q12)) =
      edgeMu 4 p q n c1 * edgeMu 4 p q n c2 *
        (edgeX 4 p q n c1 + edgeX 4 p q n c2 +
          statT p q * edgeX 4 p q n c1 * edgeX 4 p q n c2) := hx
  rw [hx']
  unfold mergeD at hD_ne
  unfold midMu midX mergeD mergeX
  field_simp [hμ1.ne', hμ2.ne', hD_ne]

/-- Exact balanced `2 × 2` marginal factorization (all `p, q > 0`, `p + q < 1`, on & off KS!). -/
lemma edgeMu_succ_eq_bal2x2 {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n : ℕ) (c1 c2 c3 c4 : DTree 4 n) :
    edgeMu 4 p q (n + 1) (.node ![c1, c2, c3, c4]) =
      midMu p q n c1 c2 * midMu p q n c3 c4 *
        mergeD (midX p q n c1 c2) (midX p q n c3 c4) := by
  have ⟨h12_pos, h12_m, h12_x⟩ := pair_channel_eq_mid hp0 hq0 hpq n c1 c2
  have ⟨h34_pos, h34_m, h34_x⟩ := pair_channel_eq_mid hp0 hq0 hpq n c3 c4
  have h12_pos' : 0 < statPi0 p q * (edgeP 4 p q n c1 * edgeP 4 p q n c2) +
      statPi1 p q * (edgeQ 4 p q n c1 * edgeQ 4 p q n c2) := by rwa [h12_m]
  have h34_pos' : 0 < statPi0 p q * (edgeP 4 p q n c3 * edgeP 4 p q n c4) +
      statPi1 p q * (edgeQ 4 p q n c3 * edgeQ 4 p q n c4) := by rwa [h34_m]
  have ⟨hm, _⟩ := binary_channel_merge_id hp0 hq0 h12_pos' h34_pos'
  rw [h12_x, h34_x, h12_m, h34_m] at hm
  have hpq0 : p + q ≠ 0 := (add_pos hp0 hq0).ne'
  have hst0 : statPi0 p q * (1 - p) + statPi1 p q * q = statPi0 p q := by
    unfold statPi0 statPi1; field_simp [hpq0]; ring
  have hst1 : statPi0 p q * p + statPi1 p q * (1 - q) = statPi1 p q := by
    unfold statPi0 statPi1; field_simp [hpq0]; ring
  have hprodP : ∏ i : Fin 4, edgeP 4 p q n (![c1, c2, c3, c4] i) =
      (edgeP 4 p q n c1 * edgeP 4 p q n c2) * (edgeP 4 p q n c3 * edgeP 4 p q n c4) := by
    rw [Fin.prod_univ_four]; simp [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hprodQ : ∏ i : Fin 4, edgeQ 4 p q n (![c1, c2, c3, c4] i) =
      (edgeQ 4 p q n c1 * edgeQ 4 p q n c2) * (edgeQ 4 p q n c3 * edgeQ 4 p q n c4) := by
    rw [Fin.prod_univ_four]; simp [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  unfold edgeMu
  rw [edgeP_succ_eq, edgeQ_succ_eq, hprodP, hprodQ]
  rw [show statPi0 p q * ((1 - p) * ((edgeP 4 p q n c1 * edgeP 4 p q n c2) *
          (edgeP 4 p q n c3 * edgeP 4 p q n c4)) +
        p * ((edgeQ 4 p q n c1 * edgeQ 4 p q n c2) *
          (edgeQ 4 p q n c3 * edgeQ 4 p q n c4))) +
      statPi1 p q * (q * ((edgeP 4 p q n c1 * edgeP 4 p q n c2) *
          (edgeP 4 p q n c3 * edgeP 4 p q n c4)) +
        (1 - q) * ((edgeQ 4 p q n c1 * edgeQ 4 p q n c2) *
          (edgeQ 4 p q n c3 * edgeQ 4 p q n c4))) =
      statPi0 p q * ((edgeP 4 p q n c1 * edgeP 4 p q n c2) *
          (edgeP 4 p q n c3 * edgeP 4 p q n c4)) +
      statPi1 p q * ((edgeQ 4 p q n c1 * edgeQ 4 p q n c2) *
          (edgeQ 4 p q n c3 * edgeQ 4 p q n c4)) by
    linear_combination
      ((edgeP 4 p q n c1 * edgeP 4 p q n c2) * (edgeP 4 p q n c3 * edgeP 4 p q n c4)) * hst0 +
      ((edgeQ 4 p q n c1 * edgeQ 4 p q n c2) * (edgeQ 4 p q n c3 * edgeQ 4 p q n c4)) * hst1]
  exact hm

/-- General balanced `2 × 2` coordinate factorization (all `p, q > 0`, `p + q < 1`, on & off KS!). -/
lemma edgeX_succ_eq_bal2x2_general {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n : ℕ) (c1 c2 c3 c4 : DTree 4 n) :
    edgeX 4 p q (n + 1) (.node ![c1, c2, c3, c4]) =
      (1 - p - q) * mergeX (statT p q) (midX p q n c1 c2) (midX p q n c3 c4) := by
  have ⟨h12_pos, h12_m, h12_x⟩ := pair_channel_eq_mid hp0 hq0 hpq n c1 c2
  have ⟨h34_pos, h34_m, h34_x⟩ := pair_channel_eq_mid hp0 hq0 hpq n c3 c4
  have h12_pos' : 0 < statPi0 p q * (edgeP 4 p q n c1 * edgeP 4 p q n c2) +
      statPi1 p q * (edgeQ 4 p q n c1 * edgeQ 4 p q n c2) := by rwa [h12_m]
  have h34_pos' : 0 < statPi0 p q * (edgeP 4 p q n c3 * edgeP 4 p q n c4) +
      statPi1 p q * (edgeQ 4 p q n c3 * edgeQ 4 p q n c4) := by rwa [h34_m]
  have ⟨_, hx⟩ := binary_channel_merge_id hp0 hq0 h12_pos' h34_pos'
  rw [h12_x, h34_x, h12_m, h34_m] at hx
  have hμs := edgeMu_succ_eq_bal2x2 hp0 hq0 hpq n c1 c2 c3 c4
  have hμ' := (edgeMu_pos (d := 4) hp0 hq0 hpq (n + 1) (.node ![c1, c2, c3, c4])).ne'
  have hDm_ne : mergeD (midX p q n c1 c2) (midX p q n c3 c4) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hμs; exact hμ' hμs
  have hprodP : ∏ i : Fin 4, edgeP 4 p q n (![c1, c2, c3, c4] i) =
      (edgeP 4 p q n c1 * edgeP 4 p q n c2) * (edgeP 4 p q n c3 * edgeP 4 p q n c4) := by
    rw [Fin.prod_univ_four]; simp [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hprodQ : ∏ i : Fin 4, edgeQ 4 p q n (![c1, c2, c3, c4] i) =
      (edgeQ 4 p q n c1 * edgeQ 4 p q n c2) * (edgeQ 4 p q n c3 * edgeQ 4 p q n c4) := by
    rw [Fin.prod_univ_four]; simp [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hdiff : edgeP 4 p q (n + 1) (.node ![c1, c2, c3, c4]) -
        edgeQ 4 p q (n + 1) (.node ![c1, c2, c3, c4]) =
      (1 - p - q) *
        ((edgeP 4 p q n c1 * edgeP 4 p q n c2) * (edgeP 4 p q n c3 * edgeP 4 p q n c4) -
         (edgeQ 4 p q n c1 * edgeQ 4 p q n c2) * (edgeQ 4 p q n c3 * edgeQ 4 p q n c4)) := by
    rw [edgeP_succ_eq, edgeQ_succ_eq, hprodP, hprodQ]; ring
  unfold edgeX edgeZ
  rw [hμs, hdiff, ← mul_div_assoc]
  rw [show Real.sqrt (statU p q) * (statPi0 p q * statPi1 p q * ((1 - p - q) *
        ((edgeP 4 p q n c1 * edgeP 4 p q n c2) * (edgeP 4 p q n c3 * edgeP 4 p q n c4) -
         (edgeQ 4 p q n c1 * edgeQ 4 p q n c2) * (edgeQ 4 p q n c3 * edgeQ 4 p q n c4)))) =
      (1 - p - q) * (Real.sqrt (statU p q) * (statPi0 p q * statPi1 p q *
        ((edgeP 4 p q n c1 * edgeP 4 p q n c2) * (edgeP 4 p q n c3 * edgeP 4 p q n c4) -
         (edgeQ 4 p q n c1 * edgeQ 4 p q n c2) * (edgeQ 4 p q n c3 * edgeQ 4 p q n c4)))) by ring,
    hx]
  unfold mergeD at hDm_ne
  unfold mergeD mergeX
  field_simp [h12_pos.ne', h34_pos.ne', hDm_ne]

/-- Exact balanced `2 × 2` coordinate factorization on the KS line (`1 / 2` rational scaling!). -/
lemma edgeX_succ_eq_bal2x2 {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hKS : (4 : ℝ) * (1 - p - q) ^ 2 = 1) (n : ℕ) (c1 c2 c3 c4 : DTree 4 n) :
    edgeX 4 p q (n + 1) (.node ![c1, c2, c3, c4]) =
      (1 / 2 : ℝ) * mergeX (statT p q) (midX p q n c1 c2) (midX p q n c3 c4) := by
  rw [edgeX_succ_eq_bal2x2_general hp0 hq0 hpq n c1 c2 c3 c4, ks_theta_d4_eq hpq hKS]

lemma sum_midMu {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (n : ℕ) :
    ∑ c1 : DTree 4 n, ∑ c2 : DTree 4 n, midMu p q n c1 c2 = 1 := by
  have hterm : ∀ c1 c2 : DTree 4 n,
      midMu p q n c1 c2 = edgeMu 4 p q n c1 * edgeMu 4 p q n c2 +
        (edgeMu 4 p q n c1 * edgeX 4 p q n c1) * (edgeMu 4 p q n c2 * edgeX 4 p q n c2) := by
    intro c1 c2; unfold midMu mergeD; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    sum_edgeMu (d := 4) hp0 hq0 n, sum_edgeMu_mul_edgeX (d := 4) hp0 hq0 hpq n]
  ring

lemma midMu_pos {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n : ℕ) (c1 c2 : DTree 4 n) : 0 < midMu p q n c1 c2 :=
  (pair_channel_eq_mid hp0 hq0 hpq n c1 c2).1

lemma sum_midMu_mul_midX_general {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n : ℕ) :
    ∑ c1 : DTree 4 n, ∑ c2 : DTree 4 n, midMu p q n c1 c2 * midX p q n c1 c2 = 0 := by
  have hterm : ∀ c1 c2 : DTree 4 n,
      midMu p q n c1 c2 * midX p q n c1 c2 =
        (edgeMu 4 p q n c1 * edgeX 4 p q n c1) * edgeMu 4 p q n c2 +
        edgeMu 4 p q n c1 * (edgeMu 4 p q n c2 * edgeX 4 p q n c2) +
        statT p q * ((edgeMu 4 p q n c1 * edgeX 4 p q n c1) *
          (edgeMu 4 p q n c2 * edgeX 4 p q n c2)) := by
    intro c1 c2
    have hD : mergeD (edgeX 4 p q n c1) (edgeX 4 p q n c2) ≠ 0 := by
      have hm := midMu_pos hp0 hq0 hpq n c1 c2
      intro h0; unfold midMu at hm; rw [h0, mul_zero] at hm; exact lt_irrefl 0 hm
    unfold mergeD at hD; unfold midMu midX mergeD mergeX; field_simp [hD]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    sum_edgeMu (d := 4) hp0 hq0 n, sum_edgeMu_mul_edgeX (d := 4) hp0 hq0 hpq n]
  ring

lemma sum_midMu_mul_midX {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (_hKS : (4 : ℝ) * (1 - p - q) ^ 2 = 1) (n : ℕ) :
    ∑ c1 : DTree 4 n, ∑ c2 : DTree 4 n, midMu p q n c1 c2 * midX p q n c1 c2 = 0 :=
  sum_midMu_mul_midX_general hp0 hq0 hpq n

/-- **1-Line Channel DPI Identity for Binary Merge (`M̃₂ ≥ M₂`, general on & off KS!).** -/
theorem midM2_ge_edgeM2_general {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n : ℕ) :
    edgeM2 4 p q n ≤ midPhiX p q (fun x => x ^ 2) n := by
  set t := statT p q
  set μ := edgeMu 4 p q n
  set x := edgeX 4 p q n
  have hμ1 : ∑ s : DTree 4 n, μ s = 1 := sum_edgeMu (d := 4) hp0 hq0 n
  have hμ0 : ∑ s : DTree 4 n, μ s * x s = 0 := sum_edgeMu_mul_edgeX (d := 4) hp0 hq0 hpq n
  have hD_pos : ∀ a b : DTree 4 n, 0 < 1 + x a * x b := fun a b => by
    have hm := midMu_pos hp0 hq0 hpq n a b
    unfold midMu mergeD at hm
    have hμab : 0 < μ a * μ b :=
      mul_pos (edgeMu_pos (d := 4) hp0 hq0 hpq n a) (edgeMu_pos (d := 4) hp0 hq0 hpq n b)
    exact pos_of_mul_pos_right hm hμab.le
  have hpt : ∀ a b : DTree 4 n,
      mergeD (x a) (x b) * mergeX t (x a) (x b) ^ 2 - x a ^ 2 =
        x b ^ 2 * (1 + t * x a - x a ^ 2) ^ 2 / (1 + x a * x b) +
        x b * (2 * x a + 2 * t * x a ^ 2 - x a ^ 3) := fun a b => by
    unfold mergeD mergeX; field_simp [ne_of_gt (hD_pos a b)]; ring
  have hdiff : midPhiX p q (fun y => y ^ 2) n - edgeM2 4 p q n =
      ∑ a : DTree 4 n, ∑ b : DTree 4 n,
        μ a * μ b * (x b ^ 2 * (1 + t * x a - x a ^ 2) ^ 2 / (1 + x a * x b)) := by
    have hlhs : ∑ a : DTree 4 n, ∑ b : DTree 4 n,
        μ a * μ b * (mergeD (x a) (x b) * mergeX t (x a) (x b) ^ 2 - x a ^ 2) =
        midPhiX p q (fun y => y ^ 2) n - edgeM2 4 p q n := by
      have hs : ∀ a b : DTree 4 n,
          μ a * μ b * (mergeD (x a) (x b) * mergeX t (x a) (x b) ^ 2 - x a ^ 2) =
          midMu p q n a b * midX p q n a b ^ 2 - (μ a * x a ^ 2) * μ b := fun _ _ => by
        unfold midMu midX; ring
      simp_rw [hs, Finset.sum_sub_distrib, ← Finset.mul_sum, hμ1, mul_one]; rfl
    have hrhs : ∑ a : DTree 4 n, ∑ b : DTree 4 n,
        μ a * μ b * (mergeD (x a) (x b) * mergeX t (x a) (x b) ^ 2 - x a ^ 2) =
        ∑ a : DTree 4 n, ∑ b : DTree 4 n,
          μ a * μ b * (x b ^ 2 * (1 + t * x a - x a ^ 2) ^ 2 / (1 + x a * x b)) := by
      have hs : ∀ a b : DTree 4 n,
          μ a * μ b * (mergeD (x a) (x b) * mergeX t (x a) (x b) ^ 2 - x a ^ 2) =
          μ a * μ b * (x b ^ 2 * (1 + t * x a - x a ^ 2) ^ 2 / (1 + x a * x b)) +
          (μ a * (2 * x a + 2 * t * x a ^ 2 - x a ^ 3)) * (μ b * x b) := fun a b => by
        rw [hpt a b]; ring
      simp_rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum, hμ0, mul_zero,
        Finset.sum_const_zero, add_zero]
    linarith
  have hnn : 0 ≤ ∑ a : DTree 4 n, ∑ b : DTree 4 n,
      μ a * μ b * (x b ^ 2 * (1 + t * x a - x a ^ 2) ^ 2 / (1 + x a * x b)) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (edgeMu_pos (d := 4) hp0 hq0 hpq n a).le
          (edgeMu_pos (d := 4) hp0 hq0 hpq n b).le)
        (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hD_pos a b).le)
  linarith

/-- **1-Line Channel DPI Identity for Binary Merge (`M̃₂ ≥ M₂`).** -/
theorem midM2_ge_edgeM2 {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (_hKS : (4 : ℝ) * (1 - p - q) ^ 2 = 1) (n : ℕ) :
    edgeM2 4 p q n ≤ midPhiX p q (fun x => x ^ 2) n :=
  midM2_ge_edgeM2_general hp0 hq0 hpq n

/-! ### Part III: Universal 4-Case Inequality (I) & Exact `d = 2` `P₃` Step-2 Collapse -/

/-- **Inequality (I) — Exact 4-Case Chalkboard Proof for Symmetric 2-Child Merges.** -/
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
  · have hid : 2 * D * (3 - 2 * D) - 2 * D * t * v + (2 * D - 1) * v ^ 2 =
        (2 - t ^ 2) * D + (x - y) ^ 2 * D + (D - 1) * v ^ 2 := by dsimp [D, v]; ring
    rw [hid]
    have h1 : 0 ≤ (2 - t ^ 2) * D := mul_nonneg (by linarith) hD.le
    have h2 : 0 ≤ (x - y) ^ 2 * D := mul_nonneg (sq_nonneg _) hD.le
    have h3 : 0 ≤ (D - 1) * v ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  · rcases le_or_gt (3 / 4 : ℝ) D with hD34 | hD34
    · have hpos : 0 < 2 * D - 1 := by linarith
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
      · have hpos : 0 < 4 * D - 1 := by linarith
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
      · have hid : 2 * D * (3 - 2 * D) - 2 * D * t * v + (2 * D - 1) * v ^ 2 =
            gxy + D * ((3 / 2) * (v - t) ^ 2 + (1 / 2) * v ^ 2 +
              (3 / 2) * (2 - t ^ 2) + (3 - 5 * D)) := by
          rw [hgxy_vD]; ring
        rw [hid]
        have h1 : 0 ≤ (3 / 2) * (v - t) ^ 2 + (1 / 2) * v ^ 2 +
            (3 / 2) * (2 - t ^ 2) + (3 - 5 * D) := by
          nlinarith [sq_nonneg (v - t), sq_nonneg v]
        nlinarith [mul_nonneg hD.le h1]

/-- Pointwise nonpositivity of the Inequality-(I) defect `deltaI t x y ≤ 0`. -/
lemma deltaI_le_zero {t x y : ℝ} (ht2 : t ^ 2 ≤ 2) (hD : 0 < 1 + x * y)
    (hx : 0 ≤ 1 + t * x - x ^ 2) (hy : 0 ≤ 1 + t * y - y ^ 2) : deltaI t x y ≤ 0 := by
  unfold deltaI
  linarith [ineq_I_merge2 ht2 hD hx hy]

/-- Shifted-RG Step-2 polynomial `64 D^3 (-(a₂/4 Q₂ - 3/2 t Q₃ + a₄/16 Q₄))` in `(v, D, t)`. -/
def shiftedStep2PolyQuad (a2 a4 v D t : ℝ) : ℝ :=
  8 * D ^ 3 * (4 * a2 - 3 * a4 * D) - 48 * D ^ 3 * t * (a4 - 12) * v -
  8 * D ^ 2 * (2 * a2 - 6 * a4 * D + 3 * (a4 - 12) * t ^ 2) * v ^ 2 +
  16 * D * t * (2 * D + 1) * (a4 - 6) * v ^ 3 -
  4 * a4 * (3 * D ^ 2 + 2 * D + 1) * v ^ 4

/-- Exact `d = 2` four-term integer Shifted-RG polynomial `P₃(v, D, t)`. -/
def p3Quad (v D t : ℝ) : ℝ :=
  6 * D ^ 3 * (2 - D) + 6 * D ^ 2 * (2 * D - 1) * v ^ 2 +
  2 * D * (2 * D + 1) * t * v ^ 3 - (3 * D ^ 2 + 2 * D + 1) * v ^ 4

/-- **Exact `d = 2` Four-Term Integer `P₃` Step-2 Collapse (`1 + √4 = 3` Resonance):**
1. For ALL `(a₂, a₄)`, `-64 D^3 ((a₂/4) Q₂ - (3/2) t Q₃ + (a₄/16) Q₄) = shiftedStep2PolyQuad`.
2. At the exact `(1 + √4) = 3` resonant point `(a₂, a₄) = (18, 12) = 3 * (6, 4)`, the entire
   Step-2 numerator collapses **identically** to `48 * p3Quad v D t`, i.e.,
   `K_step2 = -(3 / (4 D^3)) * P₃(v, D, t)` — literally `d = 2` U11's 4-term polynomial! -/
theorem shifted_rg_quad_step2_p3_collapse {a2 a4 t x y : ℝ} (hD : 1 + x * y ≠ 0) :
    -64 * (1 + x * y) ^ 3 *
        ((a2 / 4) * kernQ2 t x y - (3 / 2) * t * kernQ3 t x y + (a4 / 16) * kernQ4 t x y) =
      shiftedStep2PolyQuad a2 a4 (t - (x + y)) (1 + x * y) t ∧
    shiftedStep2PolyQuad 18 12 (t - (x + y)) (1 + x * y) t =
      48 * p3Quad (t - (x + y)) (1 + x * y) t := by
  constructor
  · unfold kernQ2 kernQ3 kernQ4 shiftedStep2PolyQuad; field_simp [hD]; ring
  · unfold shiftedStep2PolyQuad p3Quad; ring


/-! ### Part IV: First-Year Calculus Unimodality Engine -/

/-- **First-Year Calculus Unimodality Principle (General Form):**
If `f` has derivative `f'` on `[a, b]`, and for a given `x ∈ [a, b]` either `f' ≥ 0` on `[a, x]`
or `f' ≤ 0` on `[x, b]`, then `min (f a) (f b) ≤ f x`. -/
private lemma min_le_of_deriv_nonneg_or_nonpos {f f' : ℝ → ℝ} {a x b : ℝ}
    (hax : a ≤ x) (hxb : x ≤ b)
    (hderiv : ∀ u ∈ Set.Icc a b, HasDerivAt f (f' u) u)
    (hsign : (∀ u ∈ Set.Icc a x, 0 ≤ f' u) ∨ (∀ u ∈ Set.Icc x b, f' u ≤ 0)) :
    min (f a) (f b) ≤ f x := by
  rcases hsign with hpos | hneg
  · have hmono : MonotoneOn f (Set.Icc a x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a x) ?_ ?_ ?_
      · exact fun u hu => (hderiv u ⟨hu.1, le_trans hu.2 hxb⟩).continuousAt.continuousWithinAt
      · exact fun u hu =>
          (hderiv u ⟨(interior_subset hu).1,
            le_trans (interior_subset hu).2 hxb⟩).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [(hderiv u ⟨(interior_subset hu).1, le_trans (interior_subset hu).2 hxb⟩).deriv]
        exact hpos u (interior_subset hu)
    exact le_trans (min_le_left _ _) (hmono ⟨le_rfl, hax⟩ ⟨hax, le_rfl⟩ hax)
  · have hanti : AntitoneOn f (Set.Icc x b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc x b) ?_ ?_ ?_
      · exact fun u hu => (hderiv u ⟨le_trans hax hu.1, hu.2⟩).continuousAt.continuousWithinAt
      · exact fun u hu =>
          (hderiv u ⟨le_trans hax (interior_subset hu).1,
            (interior_subset hu).2⟩).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [(hderiv u ⟨le_trans hax (interior_subset hu).1, (interior_subset hu).2⟩).deriv]
        exact hneg u (interior_subset hu)
    exact le_trans (min_le_right _ _) (hanti ⟨le_rfl, hxb⟩ ⟨hxb, le_rfl⟩ hxb)

/-- **Calculus Unimodality for Quartics `a + c v² + d v³ - e v⁴` on `[0, ∞)` (`c ≥ 0, e ≥ 0`):**
Since `f'(v) = v * g(v)` with `g(v) = 2 c + 3 d v - 4 e v²` concave and `g(0) = 2 c ≥ 0`,
`f` is unimodal on `[0, ∞)`: `0 ≤ v₁ ≤ v ≤ v₂ → min (f v₁) (f v₂) ≤ f v`. -/
private lemma quartic_unimodal_nonneg {a c d e v1 v v2 : ℝ}
    (hc : 0 ≤ c) (he : 0 ≤ e) (hv1 : 0 ≤ v1) (h1 : v1 ≤ v) (h2 : v ≤ v2) :
    min (a + c * v1 ^ 2 + d * v1 ^ 3 - e * v1 ^ 4)
        (a + c * v2 ^ 2 + d * v2 ^ 3 - e * v2 ^ 4) ≤
      a + c * v ^ 2 + d * v ^ 3 - e * v ^ 4 := by
  rcases eq_or_lt_of_le (le_trans hv1 h1) with hv0 | hv_pos
  · have hv10 : v1 = 0 := le_antisymm (hv0 ▸ h1) hv1
    rw [← hv0, hv10]; exact min_le_left _ _
  · set f : ℝ → ℝ := fun u => a + c * u ^ 2 + d * u ^ 3 - e * u ^ 4
    set g : ℝ → ℝ := fun u => 2 * c + 3 * d * u - 4 * e * u ^ 2
    have hderiv : ∀ u ∈ Set.Icc v1 v2, HasDerivAt f (u * g u) u := fun u _ => by
      have h1' : HasDerivAt (fun u : ℝ => a + c * u ^ 2 + d * u ^ 3 - e * u ^ 4)
          (0 + c * (2 * u ^ 1) + d * (3 * u ^ 2) - e * (4 * u ^ 3)) u := by
        exact (((hasDerivAt_const u a).add ((hasDerivAt_pow 2 u).const_mul c)).add
          ((hasDerivAt_pow 3 u).const_mul d)).sub ((hasDerivAt_pow 4 u).const_mul e)
      convert h1' using 1; dsimp [g]; ring
    apply min_le_of_deriv_nonneg_or_nonpos h1 h2 hderiv
    rcases le_or_gt 0 (g v) with hgv | hgv
    · left; intro u hu
      have hu0 : 0 ≤ u := le_trans hv1 hu.1
      have hvg : v * g u = (v - u) * (2 * c) + u * g v + 4 * e * u * v * (v - u) := by
        dsimp [g]; ring
      have hrhs : 0 ≤ v * g u := by
        rw [hvg]
        have t1 : 0 ≤ (v - u) * (2 * c) := mul_nonneg (by linarith [hu.2]) (by linarith)
        have t2 : 0 ≤ u * g v := mul_nonneg hu0 hgv
        have t3 : 0 ≤ 4 * e * u * v * (v - u) := by
          have : 0 ≤ v - u := by linarith [hu.2]
          positivity
        linarith
      exact mul_nonneg hu0 (nonneg_of_mul_nonneg_right hrhs hv_pos)
    · right; intro u hu
      have hu0 : 0 ≤ u := le_trans hv_pos.le hu.1
      have hvg : v * g u = u * g v - (u - v) * (2 * c) - 4 * e * u * v * (u - v) := by
        dsimp [g]; ring
      have hrhs : v * g u ≤ 0 := by
        rw [hvg]
        have t1 : u * g v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu0 hgv.le
        have t2 : 0 ≤ (u - v) * (2 * c) := mul_nonneg (by linarith [hu.1]) (by linarith)
        have t3 : 0 ≤ 4 * e * u * v * (u - v) := by
          have : 0 ≤ u - v := by linarith [hu.1]
          positivity
        linarith
      have hgu : g u ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos hu0 hgu

/-- **Calculus Unimodality for Quartics with Linear Term `a + b u + c u² - d u³ - e u⁴`
on `[0, ∞)` (`b, d, e ≥ 0`):** Used for Step 1 (`v ≤ 0`, `u = -v ≥ 0`). -/
private lemma quartic_lin_unimodal_nonneg {a b c d e u1 u u2 : ℝ}
    (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hu1 : 0 ≤ u1) (h1 : u1 ≤ u) (h2 : u ≤ u2) :
    min (a + b * u1 + c * u1 ^ 2 - d * u1 ^ 3 - e * u1 ^ 4)
        (a + b * u2 + c * u2 ^ 2 - d * u2 ^ 3 - e * u2 ^ 4) ≤
      a + b * u + c * u ^ 2 - d * u ^ 3 - e * u ^ 4 := by
  rcases eq_or_lt_of_le (le_trans hu1 h1) with hu0 | hu_pos
  · have hu10 : u1 = 0 := le_antisymm (hu0 ▸ h1) hu1
    rw [← hu0, hu10]; exact min_le_left _ _
  · set f : ℝ → ℝ := fun s => a + b * s + c * s ^ 2 - d * s ^ 3 - e * s ^ 4
    set f' : ℝ → ℝ := fun s => b + 2 * c * s - 3 * d * s ^ 2 - 4 * e * s ^ 3
    have hderiv : ∀ s ∈ Set.Icc u1 u2, HasDerivAt f (f' s) s := fun s _ => by
      have h1' : HasDerivAt (fun s : ℝ => a + b * s + c * s ^ 2 - d * s ^ 3 - e * s ^ 4)
          (0 + b * 1 + c * (2 * s ^ 1) - d * (3 * s ^ 2) - e * (4 * s ^ 3)) s := by
        exact ((((hasDerivAt_const s a).add ((hasDerivAt_id s).const_mul b)).add
          ((hasDerivAt_pow 2 s).const_mul c)).sub
          ((hasDerivAt_pow 3 s).const_mul d)).sub ((hasDerivAt_pow 4 s).const_mul e)
      convert h1' using 1; dsimp [f']; ring
    apply min_le_of_deriv_nonneg_or_nonpos h1 h2 hderiv
    rcases le_or_gt 0 (f' u) with hfu | hfu
    · left; intro s hs
      have hs0 : 0 ≤ s := le_trans hu1 hs.1
      have huf : u * f' s = (u - s) * b + s * f' u +
          3 * d * s * u * (u - s) + 4 * e * s * u * (u ^ 2 - s ^ 2) := by
        dsimp [f']; ring
      have hrhs : 0 ≤ u * f' s := by
        rw [huf]
        have t1 : 0 ≤ (u - s) * b := mul_nonneg (by linarith [hs.2]) hb
        have t2 : 0 ≤ s * f' u := mul_nonneg hs0 hfu
        have t3 : 0 ≤ 3 * d * s * u * (u - s) := by
          have : 0 ≤ u - s := by linarith [hs.2]
          positivity
        have t4 : 0 ≤ 4 * e * s * u * (u ^ 2 - s ^ 2) := by
          have : 0 ≤ u ^ 2 - s ^ 2 := by nlinarith [hs.2, hs0, hu_pos]
          positivity
        linarith
      exact nonneg_of_mul_nonneg_right hrhs hu_pos
    · right; intro s hs
      have hs0 : 0 ≤ s := le_trans hu_pos.le hs.1
      have huf : u * f' s = s * f' u - (s - u) * b -
          3 * d * s * u * (s - u) - 4 * e * s * u * (s ^ 2 - u ^ 2) := by
        dsimp [f']; ring
      have hrhs : u * f' s ≤ 0 := by
        rw [huf]
        have t1 : s * f' u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0 hfu.le
        have t2 : 0 ≤ (s - u) * b := mul_nonneg (by linarith [hs.1]) hb
        have t3 : 0 ≤ 3 * d * s * u * (s - u) := by
          have : 0 ≤ s - u := by linarith [hs.1]
          positivity
        have t4 : 0 ≤ 4 * e * s * u * (s ^ 2 - u ^ 2) := by
          have : 0 ≤ s ^ 2 - u ^ 2 := by nlinarith [hs.1, hu_pos]
          positivity
        linarith
      nlinarith

/-- **Calculus Unimodality from Factored Derivative `f'(t) = m(t) * g(t)` (`m ≥ 0`, `g` antitone):**
Used for the Step-2 diagonal `P₃(t - 2 x, 1 + x², t)` on both `x ≥ 1` and `x ≤ 0`. -/
private lemma unimodal_of_antitone_factor_deriv {f m g : ℝ → ℝ} {a x b : ℝ}
    (hax : a ≤ x) (hxb : x ≤ b)
    (hderiv : ∀ u ∈ Set.Icc a b, HasDerivAt f (m u * g u) u)
    (hm : ∀ u ∈ Set.Icc a b, 0 ≤ m u)
    (hg : AntitoneOn g (Set.Icc a b)) :
    min (f a) (f b) ≤ f x := by
  apply min_le_of_deriv_nonneg_or_nonpos hax hxb hderiv
  rcases le_or_gt 0 (g x) with hgx | hgx
  · left; intro u hu
    have hgu : g x ≤ g u := hg ⟨hu.1, le_trans hu.2 hxb⟩ ⟨hax, hxb⟩ hu.2
    exact mul_nonneg (hm u ⟨hu.1, le_trans hu.2 hxb⟩) (le_trans hgx hgu)
  · right; intro u hu
    have hgu : g u ≤ g x := hg ⟨hax, hxb⟩ ⟨le_trans hax hu.1, hu.2⟩ hu.1
    exact mul_nonpos_of_nonneg_of_nonpos (hm u ⟨le_trans hax hu.1, hu.2⟩) (le_trans hgu hgx.le)

/-! ### Part V: Zero-SOS Chalkboard Proof of Step 2 (`P₃(v, D, t) ≥ 0`) -/

/-- **Exact Step-2 Miracle Identity (1-Line `ring`!):**
Eliminates `t`, `v⁴`, `v³`, and `v` simultaneously from `P₃(v, D, t)` using the exact sum and
product of the unconditional intermediate support parabola `q_mid(x) = 3/4 + t x - x²`. -/
theorem p3Quad_miracle_identity (t x y : ℝ) :
    let D := 1 + x * y
    let v := t - (x + y)
    let qSum := (3 / 4 + t * x - x ^ 2) + (3 / 4 + t * y - y ^ 2)
    let qProd := (3 / 4 + t * x - x ^ 2) * (3 / 4 + t * y - y ^ 2)
    p3Quad v D t =
      ((12 * D ^ 2 + 5 * D + 1) / 4) * qSum * v ^ 2 +
      (D + 1) * qProd * v ^ 2 +
      6 * D ^ 3 * (2 - D) +
      (5 * D ^ 3 - (15 / 2 : ℝ) * D ^ 2 + (9 / 16 : ℝ) * D + (1 / 16 : ℝ)) * v ^ 2 := by
  dsimp only; unfold p3Quad; ring

/-- Step 2 Case A (`1/4 ≤ D ≤ 3/4`): pure rational `v² ≤ 6 (D - 1/4)²` collapses `P₃` to a
univariate degree-5 polynomial with exact minimum `21 / 128` at `D = 1/4`. -/
private lemma step2_caseA_corner {t x y : ℝ} (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 3 / 4 + t * x - x ^ 2) (hy : 0 ≤ 3 / 4 + t * y - y ^ 2)
    (hDlo : 1 / 4 ≤ 1 + x * y) (hDhi : 1 + x * y ≤ 3 / 4) :
    0 ≤ p3Quad (t - (x + y)) (1 + x * y) t := by
  set D := 1 + x * y
  set v := t - (x + y)
  set qSum := (3 / 4 + t * x - x ^ 2) + (3 / 4 + t * y - y ^ 2)
  set qProd := (3 / 4 + t * x - x ^ 2) * (3 / 4 + t * y - y ^ 2)
  have hqs : 0 ≤ qSum := by dsimp [qSum]; linarith
  have hqp : 0 ≤ qProd := mul_nonneg hx hy
  have hqp_eq : qProd = (D - 1 / 4) ^ 2 + (D - 1 / 4) * t * v - (3 / 4 : ℝ) * v ^ 2 := by
    dsimp [qProd, D, v]; ring
  set u := D - 1 / 4
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu_le : u ≤ 1 / 2 := by dsimp [u]; linarith
  -- Pure rational proof of `v² ≤ 6 u²` (ZERO `√`!):
  have hv2_le : v ^ 2 ≤ 6 * u ^ 2 := by
    by_contra hgt; push Not at hgt
    have h1 : (3 / 4 : ℝ) * v ^ 2 - u ^ 2 ≤ u * t * v := by
      have : (3 / 4 : ℝ) * v ^ 2 - u ^ 2 - u * t * v = -qProd := by
        rw [hqp_eq]; dsimp [u]; ring
      linarith
    have hpos : 0 < (3 / 4 : ℝ) * v ^ 2 - u ^ 2 := by nlinarith only [hgt, sq_nonneg u]
    have hsq : ((3 / 4 : ℝ) * v ^ 2 - u ^ 2) ^ 2 ≤ u ^ 2 * t ^ 2 * v ^ 2 := by
      have : (u * t * v) ^ 2 = u ^ 2 * t ^ 2 * v ^ 2 := by ring
      nlinarith only [h1, hpos, this]
    have hsq2 : u ^ 2 * t ^ 2 * v ^ 2 ≤ 2 * u ^ 2 * v ^ 2 := by
      have h1' : u ^ 2 * t ^ 2 * v ^ 2 = (u ^ 2 * v ^ 2) * t ^ 2 := by ring
      have h2' : 2 * u ^ 2 * v ^ 2 = (u ^ 2 * v ^ 2) * 2 := by ring
      rw [h1', h2']
      exact mul_le_mul_of_nonneg_left ht2 (by positivity)
    have hdiff : ((3 / 4 : ℝ) * v ^ 2 - u ^ 2) ^ 2 - 2 * u ^ 2 * v ^ 2 =
        (v ^ 2 - 6 * u ^ 2) * ((9 / 16 : ℝ) * v ^ 2 - (1 / 8 : ℝ) * u ^ 2) +
        (1 / 4 : ℝ) * u ^ 4 := by ring
    have hfac : 0 < (9 / 16 : ℝ) * v ^ 2 - (1 / 8 : ℝ) * u ^ 2 := by
      nlinarith only [hgt, sq_nonneg u]
    have hmul : 0 < (v ^ 2 - 6 * u ^ 2) * ((9 / 16 : ℝ) * v ^ 2 - (1 / 8 : ℝ) * u ^ 2) :=
      mul_pos (by linarith only [hgt]) hfac
    have hu4 : 0 ≤ (1 / 4 : ℝ) * u ^ 4 := by positivity
    linarith only [hsq, hsq2, hdiff, hmul, hu4]
  -- `c_res(D) ≤ 0` on `D ∈ [1/4, 3/4]`:
  have hcres_le : 5 * D ^ 3 - (15 / 2 : ℝ) * D ^ 2 + (9 / 16 : ℝ) * D + 1 / 16 ≤ 0 := by
    have hid : -(5 * D ^ 3 - (15 / 2 : ℝ) * D ^ 2 + (9 / 16 : ℝ) * D + 1 / 16) =
        3 / 16 + (9 / 4 : ℝ) * u + u ^ 2 * (15 / 4 - 5 * u) := by dsimp [u]; ring
    have h1 : 0 ≤ 15 / 4 - 5 * u := by linarith
    have h2 : 0 ≤ u ^ 2 * (15 / 4 - 5 * u) := mul_nonneg (sq_nonneg u) h1
    linarith
  -- Univariate degree-5 lower bound in `u = D - 1/4 ∈ [0, 1/2]` (`min = 21/128`):
  have h1d : 0 ≤ 6 * D ^ 3 * (2 - D) +
      (5 * D ^ 3 - (15 / 2 : ℝ) * D ^ 2 + (9 / 16 : ℝ) * D + 1 / 16) * (6 * u ^ 2) := by
    have hpoly : 6 * D ^ 3 * (2 - D) +
        (5 * D ^ 3 - (15 / 2 : ℝ) * D ^ 2 + (9 / 16 : ℝ) * D + 1 / 16) * (6 * u ^ 2) =
        21 / 128 + (15 / 8 : ℝ) * u * (1 - 4 * u ^ 2) +
        u ^ 2 * (45 / 8 - (57 / 2 : ℝ) * u ^ 2 + 30 * u ^ 3) := by
      dsimp [u]; ring
    rw [hpoly]
    have ht1 : 0 ≤ (15 / 8 : ℝ) * u * (1 - 4 * u ^ 2) := by
      have : 0 ≤ 1 - 4 * u ^ 2 := by nlinarith only [hu0, hu_le]
      positivity
    have ht2 : 0 ≤ 45 / 8 - (57 / 2 : ℝ) * u ^ 2 + 30 * u ^ 3 := by
      rcases le_or_gt u (1 / 4) with hu4 | hu4
      · nlinarith only [hu0, hu4, sq_nonneg u, pow_nonneg hu0 3]
      · have hlin : 57 / 2 - 30 * u ≤ 21 := by linarith only [hu4]
        have hu2_le : u ^ 2 ≤ 1 / 4 := by nlinarith only [hu0, hu_le]
        have hnn : 0 ≤ 57 / 2 - 30 * u := by linarith only [hu_le]
        have hprod : u ^ 2 * (57 / 2 - 30 * u) ≤ (1 / 4 : ℝ) * 21 := by
          nlinarith only [hu2_le, hlin, hnn, sq_nonneg u]
        have hrew : 45 / 8 - (57 / 2 : ℝ) * u ^ 2 + 30 * u ^ 3 =
            45 / 8 - u ^ 2 * (57 / 2 - 30 * u) := by ring
        linarith only [hrew, hprod]
    have ht3 : 0 ≤ u ^ 2 * (45 / 8 - (57 / 2 : ℝ) * u ^ 2 + 30 * u ^ 3) :=
      mul_nonneg (sq_nonneg u) ht2
    linarith only [ht1, ht3]
  have hmir : p3Quad v D t =
      ((12 * D ^ 2 + 5 * D + 1) / 4) * qSum * v ^ 2 + (D + 1) * qProd * v ^ 2 +
      6 * D ^ 3 * (2 - D) +
      (5 * D ^ 3 - (15 / 2 : ℝ) * D ^ 2 + (9 / 16 : ℝ) * D + 1 / 16) * v ^ 2 :=
    p3Quad_miracle_identity t x y
  have hq1 : 0 ≤ ((12 * D ^ 2 + 5 * D + 1) / 4) * qSum * v ^ 2 := by
    have : 0 ≤ (12 * D ^ 2 + 5 * D + 1) / 4 := by nlinarith only [hDlo, sq_nonneg D]
    positivity
  have hq2 : 0 ≤ (D + 1) * qProd * v ^ 2 := by
    have : 0 ≤ D + 1 := by linarith only [hDlo]
    positivity
  have hmul : (5 * D ^ 3 - (15 / 2 : ℝ) * D ^ 2 + (9 / 16 : ℝ) * D + 1 / 16) * (6 * u ^ 2) ≤
      (5 * D ^ 3 - (15 / 2 : ℝ) * D ^ 2 + (9 / 16 : ℝ) * D + 1 / 16) * v ^ 2 :=
    mul_le_mul_of_nonpos_left hv2_le hcres_le
  linarith only [hmir, hq1, hq2, hmul, h1d]

/-- Step 2 Case B (ii): Boundary `q_prod = 0` (`D ∈ [3/4, 13/3]`, `q_sum ≥ 0`, `t² ≤ 2`).
Setting `z = v² / (D - 1/4)²` eliminates `t` completely (`3/10 ≤ z ≤ 6` and `(D - 1) z ≤ 1`),
reducing `P₃` to a pure rational quadratic in `z` closed by 1D polynomials in `D`! -/
private lemma step2_boundary_qprod {t v D : ℝ} (ht2 : t ^ 2 ≤ 2)
    (hDlo : 3 / 4 ≤ D) (hDhi : D ≤ 9 / 2)
    (hqs : 0 ≤ (2 * D - 1 / 2) + t * v - v ^ 2)
    (hqp : (D - 1 / 4) ^ 2 + (D - 1 / 4) * t * v - (3 / 4 : ℝ) * v ^ 2 = 0) :
    0 ≤ p3Quad v D t := by
  set u := D - 1 / 4
  have hu_pos : 0 < u := by dsimp [u]; linarith only [hDlo]
  have hu_ne : u ≠ 0 := ne_of_gt hu_pos
  set z := v ^ 2 / u ^ 2
  have hv2_eq : v ^ 2 = u ^ 2 * z := by dsimp [z]; field_simp [hu_ne]
  have htv_eq : u * t * v = (3 / 4 : ℝ) * v ^ 2 - u ^ 2 := by linarith only [hqp]
  -- Pure rational bounds `3/10 ≤ z ≤ 6` from `((3/4) z - 1)² = t² z ≤ 2 z` (ZERO `√2`!):
  have hz_quad : ((3 / 4 : ℝ) * z - 1) ^ 2 ≤ 2 * z := by
    have hsq : (u * t * v) ^ 2 = (u ^ 2 * v ^ 2) * t ^ 2 := by ring
    have h1 : ((3 / 4 : ℝ) * v ^ 2 - u ^ 2) ^ 2 ≤ 2 * u ^ 2 * v ^ 2 := by
      have hmul : (u ^ 2 * v ^ 2) * t ^ 2 ≤ (u ^ 2 * v ^ 2) * 2 :=
        mul_le_mul_of_nonneg_left ht2 (by positivity)
      rw [← htv_eq, hsq]; linarith only [hmul]
    have hu4 : 0 < u ^ 4 := by positivity
    rw [hv2_eq] at h1
    have h2 : u ^ 4 * (((3 / 4 : ℝ) * z - 1) ^ 2 - 2 * z) ≤ 0 := by
      have : u ^ 4 * (((3 / 4 : ℝ) * z - 1) ^ 2 - 2 * z) =
          ((3 / 4 : ℝ) * (u ^ 2 * z) - u ^ 2) ^ 2 - 2 * u ^ 2 * (u ^ 2 * z) := by ring
      linarith only [this, h1]
    have h3 : ((3 / 4 : ℝ) * z - 1) ^ 2 - 2 * z ≤ 0 := nonpos_of_mul_nonpos_right h2 hu4
    linarith only [h3]
  have hz_lo : 3 / 10 ≤ z := by
    by_contra hlt; push Not at hlt
    have : 2 * z < ((3 / 4 : ℝ) * z - 1) ^ 2 := by nlinarith only [hlt]
    linarith only [this, hz_quad]
  have hz_hi : z ≤ 6 := by
    by_contra hgt; push Not at hgt
    have : 2 * z < ((3 / 4 : ℝ) * z - 1) ^ 2 := by nlinarith only [hgt]
    linarith only [this, hz_quad]
  -- `q_sum = u * (1 - (D - 1) * z) ≥ 0 ⇒ (D - 1) * z ≤ 1`!
  have hqs_eq : (2 * D - 1 / 2) + t * v - v ^ 2 = u * (1 - (D - 1) * z) := by
    have h2 : u * ((2 * D - 1 / 2) + t * v - v ^ 2) = u ^ 2 * (1 - (D - 1) * z) := by
      calc u * ((2 * D - 1 / 2) + t * v - v ^ 2)
          = u * (2 * D - 1 / 2) + u * t * v - u * v ^ 2 := by ring
        _ = u * (2 * D - 1 / 2) + ((3 / 4 : ℝ) * v ^ 2 - u ^ 2) - u * v ^ 2 := by rw [htv_eq]
        _ = u * (2 * D - 1 / 2) + ((3 / 4 : ℝ) * (u ^ 2 * z) - u ^ 2) - u * (u ^ 2 * z) := by
            rw [hv2_eq]
        _ = u ^ 2 * (1 - (D - 1) * z) := by dsimp [u]; ring
    have h3 : u * ((2 * D - 1 / 2) + t * v - v ^ 2 - u * (1 - (D - 1) * z)) = 0 := by
      linarith only [h2]
    rcases mul_eq_zero.mp h3 with h0 | h0
    · exact absurd h0 hu_ne
    · linarith only [h0]
  have hDz_le : (D - 1) * z ≤ 1 := by
    rw [hqs_eq] at hqs
    have := nonneg_of_mul_nonneg_right hqs hu_pos
    linarith
  -- Express `P₃(v, D, t)` as a pure rational quadratic `c0 + c1 * z - c2 * z²` (ZERO `t`!):
  have hp3_quad : p3Quad v D t =
      6 * D ^ 3 * (2 - D) +
      (D * (4 * D - 1) ^ 2 * (16 * D ^ 2 - 14 * D + 1) / 32) * z -
      ((D - 1) * (4 * D - 1) ^ 3 * (12 * D ^ 2 + 5 * D + 1) / 256) * z ^ 2 := by
    have hmir : p3Quad v D t =
        ((12 * D ^ 2 + 5 * D + 1) / 4) * ((2 * D - 1 / 2) + t * v - v ^ 2) * v ^ 2 +
        (D + 1) * ((D - 1 / 4) ^ 2 + (D - 1 / 4) * t * v - (3 / 4 : ℝ) * v ^ 2) * v ^ 2 +
        6 * D ^ 3 * (2 - D) +
        (5 * D ^ 3 - (15 / 2 : ℝ) * D ^ 2 + (9 / 16 : ℝ) * D + (1 / 16 : ℝ)) * v ^ 2 := by
      unfold p3Quad; ring
    rw [hmir, hqp, hqs_eq, hv2_eq]; dsimp [u]; ring
  rw [hp3_quad]
  set c0 := 6 * D ^ 3 * (2 - D)
  set c1 := D * (4 * D - 1) ^ 2 * (16 * D ^ 2 - 14 * D + 1) / 32
  set c2 := (D - 1) * (4 * D - 1) ^ 3 * (12 * D ^ 2 + 5 * D + 1) / 256
  -- Split `D ∈ [3/4, 1]` (convex in `z`) vs `D ∈ (1, 13/3]` (concave in `z`)!
  rcases le_or_gt D 1 with hD1 | hD1
  · have hc2_le : c2 ≤ 0 := by
      dsimp [c2]
      have h1 : D - 1 ≤ 0 := by linarith
      have h2 : 0 ≤ (4 * D - 1) ^ 3 := by
        have : 0 ≤ 4 * D - 1 := by linarith
        positivity
      have h3 : 0 ≤ 12 * D ^ 2 + 5 * D + 1 := by nlinarith only [hDlo, sq_nonneg D]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1 h2) h3) (by norm_num)
    set w := D - 3 / 4
    have hw0 : 0 ≤ w := by dsimp [w]; linarith only [hDlo]
    have hw1 : w ≤ 1 / 4 := by dsimp [w]; linarith only [hD1]
    have hat6 : 0 ≤ c0 + c1 * 6 := by
      have hid : c0 + c1 * 6 = 369 / 128 + (57 / 4 : ℝ) * w + (345 / 8 : ℝ) * w ^ 2 +
          93 * w ^ 3 + 108 * w ^ 4 + 48 * w ^ 5 := by dsimp [c0, c1, w]; ring
      rw [hid]; positivity
    have hat310 : 0 ≤ c0 + c1 * (3 / 10) := by
      have hid : c0 + c1 * (3 / 10) = 63 / 20 + (1653 / 160 : ℝ) * w +
          w ^ 2 * ((1371 / 160 : ℝ) - (21 / 20 : ℝ) * w - (3 / 10 : ℝ) * w ^ 2) +
          (12 / 5 : ℝ) * w ^ 5 := by dsimp [c0, c1, w]; ring
      rw [hid]
      have hq : 0 ≤ (1371 / 160 : ℝ) - (21 / 20 : ℝ) * w - (3 / 10 : ℝ) * w ^ 2 := by
        nlinarith only [hw0, hw1, sq_nonneg w]
      have h1 : 0 ≤ w ^ 2 * ((1371 / 160 : ℝ) - (21 / 20 : ℝ) * w - (3 / 10 : ℝ) * w ^ 2) :=
        mul_nonneg (sq_nonneg w) hq
      have h2 : 0 ≤ (12 / 5 : ℝ) * w ^ 5 := by positivity
      linarith only [hw0, h1, h2]
    have hlin : 0 ≤ c0 + c1 * z := by
      have hid : (6 - 3 / 10 : ℝ) * (c0 + c1 * z) =
          (6 - z) * (c0 + c1 * (3 / 10)) + (z - 3 / 10) * (c0 + c1 * 6) := by ring
      have hrhs : 0 ≤ (6 - z) * (c0 + c1 * (3 / 10)) + (z - 3 / 10) * (c0 + c1 * 6) := by
        have p1 := mul_nonneg (by linarith only [hz_hi] : 0 ≤ 6 - z) hat310
        have p2 := mul_nonneg (by linarith only [hz_lo] : 0 ≤ z - 3 / 10) hat6
        linarith only [p1, p2]
      linarith only [hid, hrhs]
    have hcz : c2 * z ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc2_le (sq_nonneg z)
    linarith only [hlin, hcz]
  · have hc2_nn : 0 ≤ c2 := by
      dsimp [c2]
      have : 0 ≤ D - 1 := by linarith only [hD1]
      have : 0 ≤ 4 * D - 1 := by linarith only [hDlo]
      have : 0 ≤ 12 * D ^ 2 + 5 * D + 1 := by nlinarith only [hDlo, sq_nonneg D]
      positivity
    set w := D - 1
    have hw0 : 0 < w := by dsimp [w]; linarith only [hD1]
    have hw_hi : w ≤ 7 / 2 := by dsimp [w]; linarith only [hDhi]
    have h_at_310 : 0 ≤ c0 + c1 * (3 / 10) - c2 * (3 / 10) ^ 2 := by
      have hid : c0 + c1 * (3 / 10) - c2 * (3 / 10) ^ 2 =
          2001 / 320 + (182733 / 12800 : ℝ) * w +
          w ^ 2 * ((297 / 800 : ℝ) * w ^ 2 - (1581 / 800 : ℝ) * w + (181377 / 25600 : ℝ)) +
          w ^ 5 * ((57 / 50 : ℝ) - (27 / 100 : ℝ) * w) := by
        dsimp [c0, c1, c2, w]; ring
      rw [hid]
      have hq : 0 ≤ (297 / 800 : ℝ) * w ^ 2 - (1581 / 800 : ℝ) * w + (181377 / 25600 : ℝ) := by
        have hsq : (297 / 800 : ℝ) * w ^ 2 - (1581 / 800 : ℝ) * w + (181377 / 25600 : ℝ) =
            (297 / 800 : ℝ) * (w - 527 / 198) ^ 2 + (3763609 / 844800 : ℝ) := by ring
        rw [hsq]; positivity
      have h1 : 0 ≤ w ^ 2 *
          ((297 / 800 : ℝ) * w ^ 2 - (1581 / 800 : ℝ) * w + (181377 / 25600 : ℝ)) :=
        mul_nonneg (sq_nonneg w) hq
      have h2 : 0 ≤ w ^ 5 * ((57 / 50 : ℝ) - (27 / 100 : ℝ) * w) :=
        mul_nonneg (pow_nonneg hw0.le 5) (by linarith)
      linarith
    have hconc : ∀ z2 : ℝ, z ≤ z2 → 0 ≤ c0 + c1 * z2 - c2 * z2 ^ 2 →
        0 ≤ c0 + c1 * z - c2 * z ^ 2 := fun z2 hz2 hf2 => by
      rcases eq_or_lt_of_le (le_trans hz_lo hz2) with heq | hlt
      · have : z = 3 / 10 := le_antisymm (heq ▸ hz2) hz_lo
        rw [this]; exact h_at_310
      · have hid : (z2 - 3 / 10) * (c0 + c1 * z - c2 * z ^ 2) =
            (z2 - z) * (c0 + c1 * (3 / 10) - c2 * (3 / 10) ^ 2) +
            (z - 3 / 10) * (c0 + c1 * z2 - c2 * z2 ^ 2) +
            c2 * (z2 - 3 / 10) * (z - 3 / 10) * (z2 - z) := by ring
        have hpos : 0 < z2 - 3 / 10 := by linarith
        have hrhs : 0 ≤ (z2 - 3 / 10) * (c0 + c1 * z - c2 * z ^ 2) := by
          rw [hid]
          have t1 := mul_nonneg (by linarith : 0 ≤ z2 - z) h_at_310
          have t2 := mul_nonneg (by linarith : 0 ≤ z - 3 / 10) hf2
          have t3 : 0 ≤ c2 * (z2 - 3 / 10) * (z - 3 / 10) * (z2 - z) := by
            have : 0 ≤ z - 3 / 10 := by linarith
            have : 0 ≤ z2 - z := by linarith
            positivity
          linarith
        exact nonneg_of_mul_nonneg_right hrhs hpos
    rcases le_or_gt D (7 / 6) with hD76 | hD76
    · apply hconc 6 hz_hi
      have hw76 : w ≤ 1 / 6 := by dsimp [w]; linarith
      have hid : c0 + c1 * 6 - c2 * 6 ^ 2 =
          177 / 16 - (237 / 32 : ℝ) * w - (14247 / 64 : ℝ) * w ^ 2 -
          (1239 / 2 : ℝ) * w ^ 3 - (1527 / 2 : ℝ) * w ^ 4 - 456 * w ^ 5 - 108 * w ^ 6 := by
        dsimp [c0, c1, c2, w]; ring
      rw [hid]
      have h1 : w ^ 2 ≤ (1 / 6 : ℝ) ^ 2 := by nlinarith only [hw0, hw76]
      have h2 : w ^ 3 ≤ (1 / 6 : ℝ) ^ 3 := by nlinarith only [hw0, hw76, h1]
      have h3 : w ^ 4 ≤ (1 / 6 : ℝ) ^ 4 := by nlinarith only [hw0, hw76, h2]
      have h4 : w ^ 5 ≤ (1 / 6 : ℝ) ^ 5 := by nlinarith only [hw0, hw76, h3]
      have h5 : w ^ 6 ≤ (1 / 6 : ℝ) ^ 6 := by nlinarith only [hw0, hw76, h4]
      linarith only [hw76, h1, h2, h3, h4, h5]
    · have hz_inv : z ≤ 1 / w := by
        rw [le_div_iff₀ hw0]; dsimp [w]; linarith only [hDz_le]
      apply hconc (1 / w) hz_inv
      set s := D - 7 / 6
      have hs0 : 0 ≤ s := by dsimp [s]; linarith only [hD76]
      have hs_hi : s ≤ 10 / 3 := by dsimp [s]; linarith only [hDhi]
      have hw_ne : w ≠ 0 := ne_of_gt hw0
      have hmul : w * (c0 + c1 * (1 / w) - c2 * (1 / w) ^ 2) =
          2621 / 124416 + (203977 / 20736 : ℝ) * s + (2479 / 108 : ℝ) * s ^ 2 +
          s ^ 3 * (1177 / 72 + (13 / 6 : ℝ) * s - s ^ 2) := by
        dsimp [c0, c1, c2, w, s]; field_simp [hw_ne]; ring
      have hq : 0 ≤ 1177 / 72 + (13 / 6 : ℝ) * s - s ^ 2 := by nlinarith only [hs0, hs_hi]
      have hrhs : 0 ≤ w * (c0 + c1 * (1 / w) - c2 * (1 / w) ^ 2) := by
        rw [hmul]
        have : 0 ≤ s ^ 3 * (1177 / 72 + (13 / 6 : ℝ) * s - s ^ 2) :=
          mul_nonneg (pow_nonneg hs0 3) hq
        nlinarith only [hs0, sq_nonneg s, this]
      exact nonneg_of_mul_nonneg_right hrhs hw0

/-- Step 2 Case B (iii): Diagonal `x = y` (`0 ≤ 3/4 + t x - x²`, `0 ≤ t`, `t² ≤ 2`).
Splits cleanly into `0 ≤ x ≤ 1` (1-line positivity!), `x ≥ 1` (`t`-unimodality!), and
`x ≤ 0` (`t`-unimodality + strict monotonicity at `t = 283/200`!). -/
private lemma step2_boundary_diag {t x : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 3 / 4 + t * x - x ^ 2) :
    0 ≤ p3Quad (t - 2 * x) (1 + x ^ 2) t := by
  have ht_le_32 : t ≤ 3 / 2 := by nlinarith
  have ht_le_283 : t ≤ 283 / 200 := by nlinarith
  rcases le_or_gt 0 x with hx0 | hx0
  · rcases le_or_gt x 1 with hx1 | hx1
    · -- **1-Line Diagonal Identity on `0 ≤ x ≤ 1`!**
      have hid : p3Quad (t - 2 * x) (1 + x ^ 2) t =
          6 * (1 + x ^ 2) ^ 3 * (1 - x ^ 2) +
          (t - 2 * x) ^ 2 *
            (x ^ 2 * (x ^ 2 + 2) * t ^ 2 + 4 * x * (x ^ 4 + 3 * x ^ 2 + 3) * t +
              2 * (3 - x ^ 4)) := by
        unfold p3Quad; ring
      rw [hid]
      have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith
      have h2 : 0 ≤ 3 - x ^ 4 := by
        have : x ^ 4 ≤ 1 := by nlinarith [sq_nonneg x]
        linarith
      positivity
    · -- **`x > 1` (`1 < x ≤ 19/10`): Unimodal in `t ∈ [x - 3/(4x), 3/2]`!**
      have hx_le : x ≤ 19 / 10 := by
        by_contra hgt; push Not at hgt
        have : t * x ≤ (3 / 2 : ℝ) * x := by nlinarith
        nlinarith
      set t1 := x - 3 / (4 * x)
      have hx_ne : x ≠ 0 := by linarith
      have ht1_le : t1 ≤ t := by
        dsimp [t1]; rw [sub_le_iff_le_add]
        have h1 : x ^ 2 ≤ 3 / 4 + t * x := by linarith
        have h2 : x * (t + 3 / (4 * x)) = t * x + 3 / 4 := by field_simp [hx_ne]
        nlinarith only [h1, h2, hx1]
      set f : ℝ → ℝ := fun s => p3Quad (s - 2 * x) (1 + x ^ 2) s
      set m : ℝ → ℝ := fun s => 4 * (2 * x - s)
      set g : ℝ → ℝ := fun s =>
        2 * x ^ 6 + 7 * x ^ 4 + 6 * x ^ 2 - 3 - s * x * (2 * x ^ 4 + 7 * x ^ 2 + 9) -
        s ^ 2 * x ^ 2 * (x ^ 2 + 2)
      have hderiv : ∀ s ∈ Set.Icc t1 (3 / 2), HasDerivAt f (m s * g s) s := fun s _ => by
        have hpol : f = fun s : ℝ =>
            x ^ 2 * (x ^ 2 + 2) * s ^ 4 + 4 * x * (x ^ 2 + 3) * s ^ 3 -
            6 * (2 * x ^ 6 + 7 * x ^ 4 + 8 * x ^ 2 - 1) * s ^ 2 +
            8 * x * (2 * x ^ 6 + 7 * x ^ 4 + 6 * x ^ 2 - 3) * s -
            2 * (3 * x ^ 8 + 10 * x ^ 6 - 18 * x ^ 2 - 3) := by
          funext u; dsimp [f]; unfold p3Quad; ring
        rw [hpol]
        have hd' : HasDerivAt (fun u : ℝ =>
            x ^ 2 * (x ^ 2 + 2) * u ^ 4 + 4 * x * (x ^ 2 + 3) * u ^ 3 -
            6 * (2 * x ^ 6 + 7 * x ^ 4 + 8 * x ^ 2 - 1) * u ^ 2 +
            8 * x * (2 * x ^ 6 + 7 * x ^ 4 + 6 * x ^ 2 - 3) * u -
            2 * (3 * x ^ 8 + 10 * x ^ 6 - 18 * x ^ 2 - 3))
            (x ^ 2 * (x ^ 2 + 2) * (4 * s ^ 3) + 4 * x * (x ^ 2 + 3) * (3 * s ^ 2) -
            6 * (2 * x ^ 6 + 7 * x ^ 4 + 8 * x ^ 2 - 1) * (2 * s ^ 1) +
            8 * x * (2 * x ^ 6 + 7 * x ^ 4 + 6 * x ^ 2 - 3) * 1 - 0) s := by
          exact (((((hasDerivAt_pow 4 s).const_mul _).add
            ((hasDerivAt_pow 3 s).const_mul _)).sub
            ((hasDerivAt_pow 2 s).const_mul _)).add
            ((hasDerivAt_id s).const_mul _)).sub (hasDerivAt_const s _)
        convert hd' using 1; dsimp [m, g]; ring
      have hm : ∀ s ∈ Set.Icc t1 (3 / 2), 0 ≤ m s := fun s hs => by
        dsimp [m]; linarith [hs.2]
      have ht1_nn : 0 ≤ t1 := by
        dsimp [t1]; rw [sub_nonneg, div_le_iff₀ (by linarith : 0 < 4 * x)]; nlinarith
      have hg : AntitoneOn g (Set.Icc t1 (3 / 2)) := by
        intro s1 hs1 s2 hs2 hle
        dsimp [g]
        have hs1_nn : 0 ≤ s1 := le_trans ht1_nn hs1.1
        have hs2_nn : 0 ≤ s2 := le_trans ht1_nn hs2.1
        have hA : 0 ≤ x * (2 * x ^ 4 + 7 * x ^ 2 + 9) := by positivity
        have hB : 0 ≤ x ^ 2 * (x ^ 2 + 2) := by positivity
        have h1 : s1 * (x * (2 * x ^ 4 + 7 * x ^ 2 + 9)) ≤
            s2 * (x * (2 * x ^ 4 + 7 * x ^ 2 + 9)) := mul_le_mul_of_nonneg_right hle hA
        have h2 : s1 ^ 2 * (x ^ 2 * (x ^ 2 + 2)) ≤ s2 ^ 2 * (x ^ 2 * (x ^ 2 + 2)) :=
          mul_le_mul_of_nonneg_right (by nlinarith) hB
        linarith
      have huni := unimodal_of_antitone_factor_deriv ht1_le ht_le_32 hderiv hm hg
      have hf1 : 0 ≤ f t1 := by
        set u := x ^ 2 - 1
        have hu0 : 0 ≤ u := by dsimp [u]; nlinarith
        have hu_le : u ≤ 3 := by dsimp [u]; nlinarith
        have hmul : x ^ 2 * f t1 =
            8771 / 256 + (21697 / 256 : ℝ) * u + (1073 / 16 : ℝ) * u ^ 2 +
            u ^ 3 * (133 / 8 - 2 * u - u ^ 2) := by
          dsimp [f, t1, u]; unfold p3Quad; field_simp [hx_ne]; ring
        have hq : 0 ≤ 133 / 8 - 2 * u - u ^ 2 := by nlinarith
        have hrhs : 0 ≤ x ^ 2 * f t1 := by
          rw [hmul]
          have : 0 ≤ u ^ 3 * (133 / 8 - 2 * u - u ^ 2) := mul_nonneg (pow_nonneg hu0 3) hq
          nlinarith [sq_nonneg u]
        exact nonneg_of_mul_nonneg_right hrhs (by positivity)
      have hf2 : 0 ≤ f (3 / 2) := by
        set u := x - 1
        have hu0 : 0 ≤ u := by dsimp [u]; linarith
        have hu_le : u ≤ 9 / 10 := by dsimp [u]; linarith
        have hid : f (3 / 2) =
            211 / 16 + (75 / 2 : ℝ) * u + 129 * u ^ 2 +
            u ^ 3 * (527 / 4 + (729 / 16 : ℝ) * u - 30 * u ^ 2 - 47 * u ^ 3 -
              24 * u ^ 4 - 6 * u ^ 5) := by
          dsimp [f, u]; unfold p3Quad; ring
        rw [hid]
        have hu2 : u ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := by nlinarith only [hu0, hu_le]
        have hu3 : u ^ 3 ≤ (9 / 10 : ℝ) ^ 3 := by nlinarith only [hu0, hu_le, hu2]
        have hu4 : u ^ 4 ≤ (9 / 10 : ℝ) ^ 4 := by nlinarith only [hu0, hu_le, hu3]
        have hu5 : u ^ 5 ≤ (9 / 10 : ℝ) ^ 5 := by nlinarith only [hu0, hu_le, hu4]
        have hq : 0 ≤ 527 / 4 + (729 / 16 : ℝ) * u - 30 * u ^ 2 - 47 * u ^ 3 -
            24 * u ^ 4 - 6 * u ^ 5 := by linarith only [hu0, hu2, hu3, hu4, hu5]
        have h3 : 0 ≤ u ^ 3 * (527 / 4 + (729 / 16 : ℝ) * u - 30 * u ^ 2 - 47 * u ^ 3 -
            24 * u ^ 4 - 6 * u ^ 5) := mul_nonneg (pow_nonneg hu0 3) hq
        nlinarith only [hu0, sq_nonneg u, h3]
      exact le_trans (le_min hf1 hf2) huni
  · -- **`x < 0` (`a = -x > 0`, `a² + t a ≤ 3/4`): unimodal in `t ∈ [0, t_top]`!**
    set a := -x
    have ha_pos : 0 < a := by dsimp [a]; linarith
    have ha_ne : a ≠ 0 := ne_of_gt ha_pos
    have hqa : a ^ 2 + t * a ≤ 3 / 4 := by
      have : 3 / 4 + t * x - x ^ 2 = 3 / 4 - t * a - a ^ 2 := by dsimp [a]; ring
      linarith
    have ha2_le : a ^ 2 ≤ 3 / 4 := by nlinarith [mul_nonneg ht0 ha_pos.le]
    set t_top := min (283 / 200 : ℝ) ((3 / 4 - a ^ 2) / a)
    have ht_le_top : t ≤ t_top := by
      refine le_min ht_le_283 ?_
      rw [le_div_iff₀ ha_pos]; linarith
    set f : ℝ → ℝ := fun s => p3Quad (s + 2 * a) (1 + a ^ 2) s
    set m : ℝ → ℝ := fun s => 4 * (s + 2 * a)
    set g : ℝ → ℝ := fun s =>
      -(2 * a ^ 6 + 7 * a ^ 4 + 6 * a ^ 2 - 3) - s * a * (2 * a ^ 4 + 7 * a ^ 2 + 9) +
      s ^ 2 * a ^ 2 * (a ^ 2 + 2)
    have hf_eq : f t = p3Quad (t - 2 * x) (1 + x ^ 2) t := by
      dsimp [f, a]; congr 1 <;> ring
    rw [← hf_eq]
    have hderiv : ∀ s ∈ Set.Icc 0 t_top, HasDerivAt f (m s * g s) s := fun s _ => by
      have hpol : f = fun s : ℝ =>
          a ^ 2 * (a ^ 2 + 2) * s ^ 4 - 4 * a * (a ^ 2 + 3) * s ^ 3 -
          6 * (2 * a ^ 6 + 7 * a ^ 4 + 8 * a ^ 2 - 1) * s ^ 2 -
          8 * a * (2 * a ^ 6 + 7 * a ^ 4 + 6 * a ^ 2 - 3) * s -
          2 * (3 * a ^ 8 + 10 * a ^ 6 - 18 * a ^ 2 - 3) := by
        funext u; dsimp [f]; unfold p3Quad; ring
      rw [hpol]
      have hd' : HasDerivAt (fun u : ℝ =>
          a ^ 2 * (a ^ 2 + 2) * u ^ 4 - 4 * a * (a ^ 2 + 3) * u ^ 3 -
          6 * (2 * a ^ 6 + 7 * a ^ 4 + 8 * a ^ 2 - 1) * u ^ 2 -
          8 * a * (2 * a ^ 6 + 7 * a ^ 4 + 6 * a ^ 2 - 3) * u -
          2 * (3 * a ^ 8 + 10 * a ^ 6 - 18 * a ^ 2 - 3))
          (a ^ 2 * (a ^ 2 + 2) * (4 * s ^ 3) - 4 * a * (a ^ 2 + 3) * (3 * s ^ 2) -
          6 * (2 * a ^ 6 + 7 * a ^ 4 + 8 * a ^ 2 - 1) * (2 * s ^ 1) -
          8 * a * (2 * a ^ 6 + 7 * a ^ 4 + 6 * a ^ 2 - 3) * 1 - 0) s := by
        exact (((((hasDerivAt_pow 4 s).const_mul _).sub
          ((hasDerivAt_pow 3 s).const_mul _)).sub
          ((hasDerivAt_pow 2 s).const_mul _)).sub
          ((hasDerivAt_id s).const_mul _)).sub (hasDerivAt_const s _)
      convert hd' using 1; dsimp [m, g]; ring
    have hm : ∀ s ∈ Set.Icc 0 t_top, 0 ≤ m s := fun s hs => by
      dsimp [m]; linarith [hs.1]
    have hg : AntitoneOn g (Set.Icc 0 t_top) := by
      intro s1 hs1 s2 hs2 hle
      have hdiff : g s1 - g s2 =
          (s2 - s1) * a * (2 * a ^ 4 + 7 * a ^ 2 + 9 - (s1 + s2) * a * (a ^ 2 + 2)) := by
        dsimp [g]; ring
      have hs1_a : s1 * a ≤ 3 / 4 := by
        have h1 : s1 ≤ (3 / 4 - a ^ 2) / a := le_trans hs1.2 (min_le_right _ _)
        have h2 := (le_div_iff₀ ha_pos).mp h1
        nlinarith [sq_nonneg a]
      have hs2_a : s2 * a ≤ 3 / 4 := by
        have h1 : s2 ≤ (3 / 4 - a ^ 2) / a := le_trans hs2.2 (min_le_right _ _)
        have h2 := (le_div_iff₀ ha_pos).mp h1
        nlinarith [sq_nonneg a]
      have hbr : 0 ≤ 2 * a ^ 4 + 7 * a ^ 2 + 9 - (s1 + s2) * a * (a ^ 2 + 2) := by
        have hsum : (s1 + s2) * a ≤ 3 / 2 := by linarith
        have ha2_2 : a ^ 2 + 2 ≤ 11 / 4 := by linarith
        have hprod : (s1 + s2) * a * (a ^ 2 + 2) ≤ (3 / 2 : ℝ) * (11 / 4) := by
          have : 0 ≤ (s1 + s2) * a := by nlinarith [hs1.1, hs2.1]
          nlinarith
        nlinarith [sq_nonneg (a ^ 2), sq_nonneg a]
      have hnn : 0 ≤ g s1 - g s2 := by
        rw [hdiff]
        have : 0 ≤ s2 - s1 := by linarith
        positivity
      linarith
    have huni := unimodal_of_antitone_factor_deriv ht0 ht_le_top hderiv hm hg
    have hf0 : 0 ≤ f 0 := by
      have hid : f 0 = 6 + 2 * a ^ 2 * (18 - 10 * a ^ 4 - 3 * a ^ 6) := by
        dsimp [f]; unfold p3Quad; ring
      rw [hid]
      have ha4 : a ^ 4 ≤ (3 / 4 : ℝ) ^ 2 := by nlinarith only [ha2_le, sq_nonneg a]
      have ha6 : a ^ 6 ≤ (3 / 4 : ℝ) ^ 3 := by nlinarith only [ha2_le, ha4, sq_nonneg a]
      have hbr : 0 ≤ 18 - 10 * a ^ 4 - 3 * a ^ 6 := by linarith only [ha4, ha6]
      have : 0 ≤ 2 * a ^ 2 * (18 - 10 * a ^ 4 - 3 * a ^ 6) := mul_nonneg (by positivity) hbr
      linarith only [this]
    have hftop : 0 ≤ f t_top := by
      rcases le_or_gt (283 / 200 : ℝ) ((3 / 4 - a ^ 2) / a) with hcase | hcase
      · have htt : t_top = 283 / 200 := min_eq_left hcase
        rw [htt]
        have ha_ineq : a ^ 2 + (283 / 200 : ℝ) * a ≤ 3 / 4 := by
          have := (le_div_iff₀ ha_pos).mp hcase; linarith only [this]
        have ha_le : a ≤ 411 / 1000 := by
          by_contra hgt; push Not at hgt; nlinarith only [hgt, ha_ineq]
        have hid : f (283 / 200) =
            360267 / 20000 - (75561 / 2000000 : ℝ) * a -
            (41671192079 / 800000000 : ℝ) * a ^ 2 - (158505187 / 2000000 : ℝ) * a ^ 3 -
            (128135272079 / 1600000000 : ℝ) * a ^ 4 - (1981 / 25 : ℝ) * a ^ 5 -
            (440267 / 10000 : ℝ) * a ^ 6 - (566 / 25 : ℝ) * a ^ 7 - 6 * a ^ 8 := by
          dsimp [f]; unfold p3Quad; ring
        rw [hid]
        have h2 : a ^ 2 ≤ (411 / 1000 : ℝ) ^ 2 := by nlinarith only [ha_pos, ha_le]
        have h3 : a ^ 3 ≤ (411 / 1000 : ℝ) ^ 3 := by nlinarith only [ha_pos, ha_le, h2]
        have h4 : a ^ 4 ≤ (411 / 1000 : ℝ) ^ 4 := by nlinarith only [ha_pos, ha_le, h3]
        have h5 : a ^ 5 ≤ (411 / 1000 : ℝ) ^ 5 := by nlinarith only [ha_pos, ha_le, h4]
        have h6 : a ^ 6 ≤ (411 / 1000 : ℝ) ^ 6 := by nlinarith only [ha_pos, ha_le, h5]
        have h7 : a ^ 7 ≤ (411 / 1000 : ℝ) ^ 7 := by nlinarith only [ha_pos, ha_le, h6]
        have h8 : a ^ 8 ≤ (411 / 1000 : ℝ) ^ 8 := by nlinarith only [ha_pos, ha_le, h7]
        linarith only [ha_le, h2, h3, h4, h5, h6, h7, h8]
      · have htt : t_top = (3 / 4 - a ^ 2) / a := min_eq_right hcase.le
        rw [htt]
        set t' := (3 / 4 - a ^ 2) / a
        set X := a ^ 2
        have hX_lo : 1 / 6 ≤ X := by
          by_contra hlt; push Not at hlt
          have ha_lt : a < 41 / 100 := by
            by_contra hge; push Not at hge; nlinarith only [hge, hlt]
          have : (3 / 4 - a ^ 2) / a > 283 / 200 := by
            rw [gt_iff_lt, lt_div_iff₀ ha_pos]; nlinarith only [ha_pos, ha_lt]
          linarith only [this, hcase]
        have hmul : X * f t' =
            -(256 * X ^ 5 - 768 * X ^ 4 - 3744 * X ^ 3 - 3888 * X ^ 2 - 897 * X + 270) / 256 := by
          dsimp [f, t', X]; unfold p3Quad; field_simp [ha_ne]; ring
        have hnum : 0 ≤ -256 * X ^ 5 + 768 * X ^ 4 + 3744 * X ^ 3 +
            3888 * X ^ 2 + 897 * X - 270 := by
          have h1 : 256 * X ^ 5 ≤ 256 * (3 / 4 : ℝ) * X ^ 4 := by
            have : 0 ≤ X ^ 4 := by positivity
            nlinarith only [ha2_le, this]
          have h2 : 0 ≤ 3744 * X ^ 3 := by positivity
          have h3 : 0 ≤ X ^ 4 := by positivity
          nlinarith only [h1, h2, h3, hX_lo, sq_nonneg X]
        have hrhs : 0 ≤ X * f t' := by rw [hmul]; linarith only [hnum]
        exact nonneg_of_mul_nonneg_right hrhs (by positivity)
    exact le_trans (le_min hf0 hftop) huni

/-- **Step 2 Zero-SOS Chalkboard Main Theorem (`u11_step2_p3_chalkboard`):**
For ALL `0 ≤ t`, `t² ≤ 2`, and ALL `x, y` on the unconditional intermediate support
`0 ≤ 3/4 + t x - x²`, `0 ≤ 3/4 + t y - y²`, we have `p3Quad (t - (x + y)) (1 + x y) t ≥ 0`
and hence `(18/4) Q₂ - (3/2) t Q₃ + (12/16) Q₄ ≤ 0` — with **ZERO SOS squares**! -/
theorem u11_step2_p3_chalkboard {t x y : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 3 / 4 + t * x - x ^ 2) (hy : 0 ≤ 3 / 4 + t * y - y ^ 2) :
    0 ≤ p3Quad (t - (x + y)) (1 + x * y) t ∧
      (18 / 4 : ℝ) * kernQ2 t x y - (3 / 2 : ℝ) * t * kernQ3 t x y +
        (12 / 16 : ℝ) * kernQ4 t x y ≤ 0 := by
  set D := 1 + x * y
  set v := t - (x + y)
  have hD_ge : 1 / 4 ≤ D := mergeD_ge_one_fourth_of_u11 hx hy
  have hD_pos : 0 < D := by linarith
  have hp3_nn : 0 ≤ p3Quad v D t := by
    rcases le_or_gt D (3 / 4) with hD34 | hD34
    · exact step2_caseA_corner ht2 hx hy hD_ge hD34
    · have hD_hi : D ≤ 9 / 2 := by
        have ht_le : t ≤ 283 / 200 := by nlinarith only [ht0, ht2]
        have hx_le : x ≤ 11 / 6 := by
          by_contra hgt; push Not at hgt
          have : t * x ≤ (283 / 200 : ℝ) * x := by nlinarith only [ht_le, hgt]
          nlinarith only [hx, this, hgt]
        have hy_le : y ≤ 11 / 6 := by
          by_contra hgt; push Not at hgt
          have : t * y ≤ (283 / 200 : ℝ) * y := by nlinarith only [ht_le, hgt]
          nlinarith only [hy, this, hgt]
        have hx_lo : -1 ≤ x := by
          by_contra hlt; push Not at hlt
          have : t * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 (by linarith only [hlt])
          nlinarith only [hx, this, hlt]
        have hy_lo : -1 ≤ y := by
          by_contra hlt; push Not at hlt
          have : t * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 (by linarith only [hlt])
          nlinarith only [hy, this, hlt]
        have hxy_le : x * y ≤ (11 / 6 : ℝ) ^ 2 := by
          rcases le_or_gt 0 x with hx0 | hx0 <;> rcases le_or_gt 0 y with hy0 | hy0
          · nlinarith only [hx0, hy0, hx_le, hy_le]
          · nlinarith only [mul_nonpos_of_nonneg_of_nonpos hx0 hy0.le]
          · nlinarith only [mul_nonpos_of_nonpos_of_nonneg hx0.le hy0]
          · nlinarith only [hx0, hy0, hx_lo, hy_lo]
        dsimp [D]; linarith only [hxy_le]
      set u := D - 1 / 4
      have hu_pos : 0 < u := by dsimp [u]; linarith
      have hqs_v : 0 ≤ (2 * D - 1 / 2) + t * v - v ^ 2 := by
        have : (2 * D - 1 / 2) + t * v - v ^ 2 =
            (3 / 4 + t * x - x ^ 2) + (3 / 4 + t * y - y ^ 2) := by dsimp [D, v]; ring
        linarith
      have hqp_v : 0 ≤ u ^ 2 + u * t * v - (3 / 4 : ℝ) * v ^ 2 := by
        have : u ^ 2 + u * t * v - (3 / 4 : ℝ) * v ^ 2 =
            (3 / 4 + t * x - x ^ 2) * (3 / 4 + t * y - y ^ 2) := by dsimp [u, D, v]; ring
        rw [this]; exact mul_nonneg hx hy
      have hdel_v : 0 ≤ (t - v) ^ 2 - 4 * (D - 1) := by
        have : (t - v) ^ 2 - 4 * (D - 1) = (x - y) ^ 2 := by dsimp [D, v]; ring
        rw [this]; exact sq_nonneg _
      set S := Real.sqrt (t ^ 2 + 3)
      have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
      have hS_sq : S ^ 2 = t ^ 2 + 3 := Real.sq_sqrt (by positivity)
      set vm := u * (2 * t - 2 * S) / 3
      set vp := u * (2 * t + 2 * S) / 3
      have hvm_neg : vm < 0 := by
        have : t < S := by nlinarith only [hS_sq, hS_pos, ht0]
        dsimp [vm]
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hu_pos (by linarith only [this]))
          (by norm_num)
      have hvp_pos : 0 < vp := by
        dsimp [vp]; exact div_pos (mul_pos hu_pos (by linarith only [ht0, hS_pos])) (by norm_num)
      have hqp_fac : ∀ w : ℝ, u ^ 2 + u * t * w - (3 / 4 : ℝ) * w ^ 2 =
          (3 / 4 : ℝ) * (w - vm) * (vp - w) := fun w => by
        dsimp [vm, vp]; ring_nf; rw [hS_sq]; ring
      have hv_ge_vm : vm ≤ v := by
        rw [hqp_fac v] at hqp_v
        by_contra hlt; push Not at hlt
        nlinarith only [hqp_v, show v - vm < 0 by linarith only [hlt],
          show 0 < vp - v by linarith only [hlt, hvm_neg, hvp_pos]]
      have hv_le_vp : v ≤ vp := by
        rw [hqp_fac v] at hqp_v
        by_contra hgt; push Not at hgt
        nlinarith only [hqp_v, show 0 < v - vm by linarith only [hgt, hvm_neg, hvp_pos],
          show vp - v < 0 by linarith only [hgt]]
      have hqp_vm : (D - 1 / 4) ^ 2 + (D - 1 / 4) * t * vm - (3 / 4 : ℝ) * vm ^ 2 = 0 := by
        change u ^ 2 + u * t * vm - (3 / 4 : ℝ) * vm ^ 2 = 0; rw [hqp_fac]; ring
      have hqp_vp : (D - 1 / 4) ^ 2 + (D - 1 / 4) * t * vp - (3 / 4 : ℝ) * vp ^ 2 = 0 := by
        change u ^ 2 + u * t * vp - (3 / 4 : ℝ) * vp ^ 2 = 0; rw [hqp_fac]; ring
      have hc_nn : 0 ≤ 6 * D ^ 2 * (2 * D - 1) := by
        have : 0 ≤ 2 * D - 1 := by linarith only [hD34]
        positivity
      have he_nn : 0 ≤ 3 * D ^ 2 + 2 * D + 1 := by nlinarith only [hD34, sq_nonneg D]
      have huni_pos : ∀ v1 v2 : ℝ, 0 ≤ v1 → v1 ≤ v → v ≤ v2 →
          0 ≤ p3Quad v1 D t → 0 ≤ p3Quad v2 D t → 0 ≤ p3Quad v D t := by
        intro v1 v2 hv1 h1 h2 hp1 hp2
        have hq := quartic_unimodal_nonneg (a := 6 * D ^ 3 * (2 - D))
          (c := 6 * D ^ 2 * (2 * D - 1)) (d := 2 * D * (2 * D + 1) * t)
          (e := 3 * D ^ 2 + 2 * D + 1) hc_nn he_nn hv1 h1 h2
        unfold p3Quad at hp1 hp2 ⊢
        exact le_trans (le_min hp1 hp2) hq
      have huni_neg : ∀ v1 v2 : ℝ, v1 ≤ v → v ≤ v2 → v2 ≤ 0 →
          0 ≤ p3Quad v1 D t → 0 ≤ p3Quad v2 D t → 0 ≤ p3Quad v D t := by
        intro v1 v2 h1 h2 hv2 hp1 hp2
        have hq := quartic_unimodal_nonneg (a := 6 * D ^ 3 * (2 - D))
          (c := 6 * D ^ 2 * (2 * D - 1)) (d := -(2 * D * (2 * D + 1) * t))
          (e := 3 * D ^ 2 + 2 * D + 1) hc_nn he_nn (by linarith : 0 ≤ -v2)
          (by linarith : -v2 ≤ -v) (by linarith : -v ≤ -v1)
        have hf : ∀ w : ℝ, p3Quad w D t = 6 * D ^ 3 * (2 - D) +
            6 * D ^ 2 * (2 * D - 1) * (-w) ^ 2 +
            -(2 * D * (2 * D + 1) * t) * (-w) ^ 3 - (3 * D ^ 2 + 2 * D + 1) * (-w) ^ 4 :=
          fun w => by unfold p3Quad; ring
        rw [hf v]; rw [hf v1] at hp1; rw [hf v2] at hp2
        exact le_trans (le_min hp2 hp1) hq
      rcases le_or_gt D 1 with hD1 | hD1
      · have hp0 : 0 ≤ p3Quad 0 D t := by
          unfold p3Quad
          have : 0 ≤ 6 * D ^ 3 * (2 - D) := mul_nonneg (by positivity) (by linarith only [hD1])
          linarith only [this]
        have hqs_of_qp : ∀ w : ℝ,
            (D - 1 / 4) ^ 2 + (D - 1 / 4) * t * w - (3 / 4 : ℝ) * w ^ 2 = 0 →
            0 ≤ (2 * D - 1 / 2) + t * w - w ^ 2 := fun w hw => by
          have hid : u * ((2 * D - 1 / 2) + t * w - w ^ 2) =
              ((D - 1 / 4) ^ 2 + (D - 1 / 4) * t * w - (3 / 4 : ℝ) * w ^ 2) +
              u ^ 2 + (1 - D) * w ^ 2 := by dsimp [u]; ring
          have hrhs : 0 ≤ u * ((2 * D - 1 / 2) + t * w - w ^ 2) := by
            rw [hid, hw]
            have t1 : 0 ≤ (1 - D) * w ^ 2 := mul_nonneg (by linarith only [hD1]) (sq_nonneg w)
            linarith only [sq_nonneg u, t1]
          exact nonneg_of_mul_nonneg_right hrhs hu_pos
        rcases le_or_gt 0 v with hv0 | hv0
        · exact huni_pos 0 vp le_rfl hv0 hv_le_vp hp0
            (step2_boundary_qprod ht2 hD34.le hD_hi (hqs_of_qp vp hqp_vp) hqp_vp)
        · exact huni_neg vm 0 hv_ge_vm hv0.le le_rfl
            (step2_boundary_qprod ht2 hD34.le hD_hi (hqs_of_qp vm hqp_vm) hqp_vm) hp0
      · set r := Real.sqrt (D - 1)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
        have hr_sq : r ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
        have hD_eq : D = 1 + r ^ 2 := by linarith
        have hdel_cases : v ≤ t - 2 * r ∨ t + 2 * r ≤ v := by
          have hsq : (2 * r) ^ 2 ≤ (t - v) ^ 2 := by linarith only [hdel_v, hr_sq]
          rcases le_or_gt (t - v) 0 with htv | htv
          · right; nlinarith only [hsq, htv, hr_pos]
          · left; nlinarith only [hsq, htv, hr_pos]
        have hdisc_id : ∀ w : ℝ,
            ((2 * D - 1 / 2) + t * w - w ^ 2) ^ 2 =
            4 * (u ^ 2 + u * t * w - (3 / 4 : ℝ) * w ^ 2) +
            ((t - w) ^ 2 - 4 * (D - 1)) * w ^ 2 := fun w => by dsimp [u]; ring
        have hqs_root : ∀ w1 : ℝ, vm < w1 → w1 < vp →
            ((2 * D - 1 / 2) + t * w1 - w1 ^ 2 = 0) →
            0 ≤ (t - w1) ^ 2 - 4 * (D - 1) → False := fun w1 h1 h2 hq0 hd0 => by
          have hqp_pos : 0 < u ^ 2 + u * t * w1 - (3 / 4 : ℝ) * w1 ^ 2 := by
            rw [hqp_fac]; nlinarith only [h1, h2]
          have h := hdisc_id w1
          rw [hq0] at h
          nlinarith only [h, hqp_pos, hd0, sq_nonneg w1]
        set T := Real.sqrt (t ^ 2 + 8 * D - 2)
        have hT_pos : 0 < T := Real.sqrt_pos.mpr (by nlinarith only [hD1, sq_nonneg t])
        have hT_sq : T ^ 2 = t ^ 2 + 8 * D - 2 :=
          Real.sq_sqrt (by nlinarith only [hD1, sq_nonneg t])
        set wm := (t - T) / 2
        set wp := (t + T) / 2
        have hwm_neg : wm < 0 := by
          have : t < T := by nlinarith only [hT_sq, hT_pos, hD1, ht0]
          dsimp [wm]; linarith only [this]
        have hwp_pos : 0 < wp := by dsimp [wp]; linarith only [ht0, hT_pos]
        have hqs_fac : ∀ w : ℝ, (2 * D - 1 / 2) + t * w - w ^ 2 = (w - wm) * (wp - w) :=
          fun w => by dsimp [wm, wp]; ring_nf; rw [hT_sq]; ring
        have hqs_wm : (2 * D - 1 / 2) + t * wm - wm ^ 2 = 0 := by rw [hqs_fac]; ring
        have hqs_wp : (2 * D - 1 / 2) + t * wp - wp ^ 2 = 0 := by rw [hqs_fac]; ring
        have hv_ge_wm : wm ≤ v := by
          rw [hqs_fac v] at hqs_v
          by_contra hlt; push Not at hlt
          nlinarith only [hqs_v, show v - wm < 0 by linarith only [hlt],
            show 0 < wp - v by linarith only [hlt, hwm_neg, hwp_pos]]
        have hv_le_wp : v ≤ wp := by
          rw [hqs_fac v] at hqs_v
          by_contra hgt; push Not at hgt
          nlinarith only [hqs_v, show 0 < v - wm by linarith only [hgt, hwm_neg, hwp_pos],
            show wp - v < 0 by linarith only [hgt]]
        rcases hdel_cases with hv_left | hv_right
        · have hqr : 0 ≤ 3 / 4 + t * r - r ^ 2 := by
            have hqs_diag : (2 * D - 1 / 2) + t * (t - 2 * r) - (t - 2 * r) ^ 2 =
                2 * (3 / 4 + t * r - r ^ 2) := by rw [hD_eq]; ring
            rcases le_or_gt 0 (t - 2 * r) with ht2r | ht2r
            · nlinarith only [hr_pos, ht2r]
            · have : 0 ≤ (t - 2 * r - wm) * (wp - (t - 2 * r)) :=
                mul_nonneg (by linarith only [hv_ge_wm, hv_left])
                  (by linarith only [ht2r, hwp_pos])
              rw [← hqs_fac] at this; linarith only [hqs_diag, this]
          have hp_diag : 0 ≤ p3Quad (t - 2 * r) D t := by
            rw [hD_eq]; exact step2_boundary_diag ht0 ht2 hqr
          rcases le_or_gt 0 v with hv0 | hv0
          · have hD_le : D ≤ 3 / 2 := by rw [hD_eq]; nlinarith only [hr_pos, hv0, hv_left, ht2]
            have hp0 : 0 ≤ p3Quad 0 D t := by
              unfold p3Quad
              have : 0 ≤ 6 * D ^ 3 * (2 - D) :=
                mul_nonneg (by positivity) (by linarith only [hD_le])
              linarith only [this]
            exact huni_pos 0 (t - 2 * r) le_rfl hv0 hv_left hp0 hp_diag
          · have hqs_vm : 0 ≤ (2 * D - 1 / 2) + t * vm - vm ^ 2 := by
              rw [hqs_fac]
              refine mul_nonneg ?_ (by linarith only [hvm_neg, hwp_pos])
              by_contra hlt; push Not at hlt
              have hwm_lt : vm < wm := by linarith only [hlt]
              have hdel_wm : 0 ≤ (t - wm) ^ 2 - 4 * (D - 1) := by
                have : t - wm ≥ 2 * r := by linarith only [hv_ge_wm, hv_left]
                nlinarith only [this, hr_sq, hr_pos]
              exact hqs_root wm hwm_lt (lt_trans hwm_neg hvp_pos) hqs_wm hdel_wm
            have hp_vm := step2_boundary_qprod ht2 hD34.le hD_hi hqs_vm hqp_vm
            rcases le_or_gt 0 (t - 2 * r) with ht2r | ht2r
            · have hD_le : D ≤ 3 / 2 := by rw [hD_eq]; nlinarith only [hr_pos, ht2r, ht2]
              have hp0 : 0 ≤ p3Quad 0 D t := by
                unfold p3Quad
                have : 0 ≤ 6 * D ^ 3 * (2 - D) :=
                  mul_nonneg (by positivity) (by linarith only [hD_le])
                linarith only [this]
              exact huni_neg vm 0 hv_ge_vm hv0.le le_rfl hp_vm hp0
            · exact huni_neg vm (t - 2 * r) hv_ge_vm hv_left ht2r.le hp_vm hp_diag
        · have ht2r_pos : 0 < t + 2 * r := by linarith only [ht0, hr_pos]
          have hqnr : 0 ≤ 3 / 4 + t * (-r) - (-r) ^ 2 := by
            have hqs_diag : (2 * D - 1 / 2) + t * (t + 2 * r) - (t + 2 * r) ^ 2 =
                2 * (3 / 4 + t * (-r) - (-r) ^ 2) := by rw [hD_eq]; ring
            have : 0 ≤ (t + 2 * r - wm) * (wp - (t + 2 * r)) :=
              mul_nonneg (by linarith only [ht2r_pos, hwm_neg])
                (by linarith only [hv_right, hv_le_wp])
            rw [← hqs_fac] at this; linarith only [hqs_diag, this]
          have hp_diag : 0 ≤ p3Quad (t + 2 * r) D t := by
            have h1 : t + 2 * r = t - 2 * (-r) := by ring
            have h2 : D = 1 + (-r) ^ 2 := by rw [hD_eq]; ring
            rw [h1, h2]; exact step2_boundary_diag ht0 ht2 hqnr
          have hqs_vp : 0 ≤ (2 * D - 1 / 2) + t * vp - vp ^ 2 := by
            rw [hqs_fac]
            refine mul_nonneg (by linarith only [hwm_neg, hvp_pos]) ?_
            by_contra hlt; push Not at hlt
            have hwp_lt : wp < vp := by linarith only [hlt]
            have hdel_wp : 0 ≤ (t - wp) ^ 2 - 4 * (D - 1) := by
              have : wp - t ≥ 2 * r := by linarith only [hv_right, hv_le_wp]
              nlinarith only [this, hr_sq, hr_pos]
            exact hqs_root wp (lt_trans hvm_neg hwp_pos) hwp_lt hqs_wp hdel_wp
          have hp_vp := step2_boundary_qprod ht2 hD34.le hD_hi hqs_vp hqp_vp
          exact huni_pos (t + 2 * r) vp ht2r_pos.le hv_right hv_le_vp hp_diag hp_vp
  refine ⟨hp3_nn, ?_⟩
  have ⟨hc1, hc2⟩ :=
    shifted_rg_quad_step2_p3_collapse (a2 := 18) (a4 := 12) (t := t) (ne_of_gt hD_pos)
  have hD3_pos : 0 < 64 * (1 + x * y) ^ 3 := by positivity
  have hp3_nn' : 0 ≤ p3Quad (t - (x + y)) (1 + x * y) t := hp3_nn
  nlinarith only [hp3_nn', hc1, hc2, hD3_pos]

/-! ### Part VI: Zero-SOS Chalkboard Proof of Step 1 (`g(y) = -4 t y³`) -/

/-- Exact `2 D³ * (-K₁_core)` polynomial in `(v = t - (x + y), D = 1 + x y, t)`. -/
def step1CoreNegV (v D t : ℝ) : ℝ :=
  2 * D ^ 3 * (30 - 29 * D) - 32 * D ^ 3 * t * v +
  2 * D ^ 2 * (46 * D - 6 * t ^ 2 - 11) * v ^ 2 +
  18 * D * t * (2 * D + 1) * v ^ 3 - 7 * (3 * D ^ 2 + 2 * D + 1) * v ^ 4

/-- Exact `2 D³ * (-K₁_core) - 7 (3 D² + 2 D + 1) q₄_sum w²` cubic remainder in
`w = t/2 - (x + y)` (eliminating `w⁴` in one `ring` identity!). -/
noncomputable def step1Rem3W (w D t : ℝ) : ℝ :=
  -58 * D ^ 4 + 60 * D ^ 3 + t ^ 2 * (7 * D ^ 3 - (11 / 2 : ℝ) * D ^ 2) +
  t ^ 4 * ((3 / 16 : ℝ) * D ^ 2 + (11 / 8 : ℝ) * D - 7 / 16) +
  (t * (60 * D ^ 3 - 22 * D ^ 2) + t ^ 3 * ((9 / 2 : ℝ) * D ^ 2 + (13 / 2 : ℝ) * D - 7 / 2)) * w +
  (50 * D ^ 3 - (37 / 2 : ℝ) * D ^ 2 + 7 * D + 21 / 2 +
    t ^ 2 * ((21 / 2 : ℝ) * D ^ 2 + 6 * D - 21 / 2)) * w ^ 2 -
  t * ((33 / 2 : ℝ) * D ^ 2 + 17 * D + 35 / 2) * w ^ 3

private lemma step1CoreNegV_eq {t x y : ℝ} (hD : 1 + x * y ≠ 0) :
    -2 * (1 + x * y) ^ 3 *
        (9 * kernQ2 t x y - 5 * t * kernQ3 t x y + (7 / 2 : ℝ) * kernQ4 t x y +
          2 * deltaI t x y) =
      step1CoreNegV (t - (x + y)) (1 + x * y) t := by
  unfold deltaI
  unfold kernQ2 kernQ3 kernQ4 step1CoreNegV
  field_simp [hD]; ring

/-- **Exact Step-1 Cubic Reduction Identity (1-Line `ring`!):**
Eliminates `w⁴` from `-2 D³ K₁_core` via `7 (3 D² + 2 D + 1) q₄_sum w²`. -/
theorem step1CoreNegV_eq_rem3 (t x y : ℝ) :
    let D := 1 + x * y
    let w := t / 2 - (x + y)
    let q4Sum := (1 / 4 + t / 2 * x - x ^ 2) + (1 / 4 + t / 2 * y - y ^ 2)
    step1CoreNegV (t - (x + y)) D t =
      7 * (3 * D ^ 2 + 2 * D + 1) * q4Sum * w ^ 2 + step1Rem3W w D t := by
  dsimp only; unfold step1CoreNegV step1Rem3W; ring

/-- Helper 1 for Step 1 Case 1A (`w ≥ 0` endpoint cubic in `t`, plain variables `(t, u)`). -/
private lemma step1_case1A_wpos_end {t u : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hu0 : 0 ≤ u) (hu_le : u ≤ 1 / 4) :
    0 ≤ (100 * u ^ 4 - 313 * u ^ 3 + (743 / 2 : ℝ) * u ^ 2 - 218 * u + 49) +
        (-66 * u ^ 4 + 234 * u ^ 3 - (693 / 2 : ℝ) * u ^ 2 + 202 * u - 41) * t +
        (-21 * u ^ 3 + (129 / 2 : ℝ) * u ^ 2 - 39 * u + 6) * t ^ 2 +
        ((9 / 2 : ℝ) * u ^ 2 - (31 / 2 : ℝ) * u + 15 / 2) * t ^ 3 := by
  have ht_le : t ≤ 3 / 2 := by nlinarith only [ht0, ht2]
  have hf3_nn : 0 ≤ (9 / 2 : ℝ) * u ^ 2 - (31 / 2 : ℝ) * u + 15 / 2 := by
    nlinarith only [hu0, hu_le, sq_nonneg u]
  have ht3_ge : 3 * t - 2 ≤ t ^ 3 := by nlinarith only [ht0, sq_nonneg (t - 1)]
  have hstep : ((9 / 2 : ℝ) * u ^ 2 - (31 / 2 : ℝ) * u + 15 / 2) * (3 * t - 2) ≤
      ((9 / 2 : ℝ) * u ^ 2 - (31 / 2 : ℝ) * u + 15 / 2) * t ^ 3 :=
    mul_le_mul_of_nonneg_left ht3_ge hf3_nn
  have hlin_comb :
      (100 * u ^ 4 - 313 * u ^ 3 + (743 / 2 : ℝ) * u ^ 2 - 218 * u + 49) +
      (-66 * u ^ 4 + 234 * u ^ 3 - (693 / 2 : ℝ) * u ^ 2 + 202 * u - 41) * t +
      (-21 * u ^ 3 + (129 / 2 : ℝ) * u ^ 2 - 39 * u + 6) * t ^ 2 +
      ((9 / 2 : ℝ) * u ^ 2 - (31 / 2 : ℝ) * u + 15 / 2) * (3 * t - 2) =
      (34 - 187 * u + (725 / 2 : ℝ) * u ^ 2 - 313 * u ^ 3 + 100 * u ^ 4) +
      (-37 / 2 + (311 / 2 : ℝ) * u - (666 / 2 : ℝ) * u ^ 2 + 234 * u ^ 3 - 66 * u ^ 4) * t +
      (6 - 39 * u + (129 / 2 : ℝ) * u ^ 2 - 21 * u ^ 3) * t ^ 2 := by ring
  have hu3_le : u ^ 3 ≤ (1 / 4 : ℝ) * u ^ 2 := by nlinarith only [hu0, hu_le, sq_nonneg u]
  have hu4_le : u ^ 4 ≤ (1 / 16 : ℝ) * u ^ 2 := by nlinarith only [hu0, hu_le, hu3_le, sq_nonneg u]
  have hA_ge : 34 - 187 * u + 284 * u ^ 2 ≤
      34 - 187 * u + (725 / 2 : ℝ) * u ^ 2 - 313 * u ^ 3 + 100 * u ^ 4 := by
    linarith only [hu3_le, sq_nonneg u, pow_nonneg hu0 4]
  have hB_ge : -37 / 2 + (311 / 2 : ℝ) * u - 338 * u ^ 2 ≤
      -37 / 2 + (311 / 2 : ℝ) * u - (666 / 2 : ℝ) * u ^ 2 + 234 * u ^ 3 - 66 * u ^ 4 := by
    linarith only [hu4_le, sq_nonneg u, pow_nonneg hu0 3]
  have hC_ge : 6 - 39 * u + 59 * u ^ 2 ≤
      6 - 39 * u + (129 / 2 : ℝ) * u ^ 2 - 21 * u ^ 3 := by
    linarith only [hu3_le, sq_nonneg u]
  have hquad_t : 0 ≤ (34 - 187 * u + 284 * u ^ 2) +
      (-37 / 2 + (311 / 2 : ℝ) * u - 338 * u ^ 2) * t +
      (6 - 39 * u + 59 * u ^ 2) * t ^ 2 := by
    rcases le_or_gt u (1 / 8) with hu8 | hu8
    · have h1 : 34 - 187 * u ≤ 34 - 187 * u + 284 * u ^ 2 := by linarith only [sq_nonneg u]
      have h2 : -37 / 2 + 113 * u ≤ -37 / 2 + (311 / 2 : ℝ) * u - 338 * u ^ 2 := by
        nlinarith only [hu0, hu8, sq_nonneg u]
      have h3 : 6 - 39 * u ≤ 6 - 39 * u + 59 * u ^ 2 := by linarith only [sq_nonneg u]
      have hu_at0 : 0 ≤ 34 + (-37 / 2 : ℝ) * t + 6 * t ^ 2 := by
        nlinarith only [sq_nonneg (t - 37 / 24)]
      have hu_at8 : 0 ≤ (34 - 187 * (1 / 8 : ℝ)) + (-37 / 2 + 113 * (1 / 8 : ℝ)) * t +
          (6 - 39 * (1 / 8 : ℝ)) * t ^ 2 := by nlinarith only [sq_nonneg (t - 35 / 18)]
      have hlin_u : (34 - 187 * u) + (-37 / 2 + 113 * u) * t + (6 - 39 * u) * t ^ 2 =
          (1 - 8 * u) * (34 + (-37 / 2 : ℝ) * t + 6 * t ^ 2) +
          (8 * u) * ((34 - 187 * (1 / 8 : ℝ)) + (-37 / 2 + 113 * (1 / 8 : ℝ)) * t +
            (6 - 39 * (1 / 8 : ℝ)) * t ^ 2) := by ring
      have hlin_nn :
          0 ≤ (34 - 187 * u) + (-37 / 2 + 113 * u) * t + (6 - 39 * u) * t ^ 2 := by
        rw [hlin_u]
        have p1 := mul_nonneg (by linarith only [hu8] : 0 ≤ 1 - 8 * u) hu_at0
        have p2 := mul_nonneg (by linarith only [hu0] : 0 ≤ 8 * u) hu_at8
        linarith only [p1, p2]
      have hb_m := mul_le_mul_of_nonneg_right h2 ht0
      have hc_m := mul_le_mul_of_nonneg_right h3 (sq_nonneg t)
      linarith only [h1, hb_m, hc_m, hlin_nn]
    · have h1 : 24 - (161 / 2 : ℝ) * u ≤ 34 - 187 * u + 284 * u ^ 2 := by
        nlinarith only [sq_nonneg (u - 3 / 16)]
      have h2 : -(127 / 16 : ℝ) + (115 / 4 : ℝ) * u ≤
          -37 / 2 + (311 / 2 : ℝ) * u - 338 * u ^ 2 := by
        have hsec : (-37 / 2 + (311 / 2 : ℝ) * u - 338 * u ^ 2) -
            (-(127 / 16 : ℝ) + (115 / 4 : ℝ) * u) = 338 * (u - 1 / 8) * (1 / 4 - u) := by ring
        have hprod : 0 ≤ 338 * (u - 1 / 8) * (1 / 4 - u) :=
          mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hu8]))
            (by linarith only [hu_le])
        linarith only [hsec, hprod]
      have h3 : 1005 / 256 - (135 / 8 : ℝ) * u ≤ 6 - 39 * u + 59 * u ^ 2 := by
        nlinarith only [sq_nonneg (u - 3 / 16)]
      have ha8 : 0 ≤ (24 - (161 / 2 : ℝ) * (1 / 8 : ℝ)) +
          (-(127 / 16 : ℝ) + (115 / 4 : ℝ) * (1 / 8 : ℝ)) * t +
          (1005 / 256 - (135 / 8 : ℝ) * (1 / 8 : ℝ)) * t ^ 2 := by
        nlinarith only [sq_nonneg (t - 6 / 5)]
      have ha4 : 0 ≤ (24 - (161 / 2 : ℝ) * (1 / 4 : ℝ)) +
          (-(127 / 16 : ℝ) + (115 / 4 : ℝ) * (1 / 4 : ℝ)) * t +
          (1005 / 256 - (135 / 8 : ℝ) * (1 / 4 : ℝ)) * t ^ 2 := by
        linarith only [ht_le, ht2]
      have hlin_u : (24 - (161 / 2 : ℝ) * u) +
          (-(127 / 16 : ℝ) + (115 / 4 : ℝ) * u) * t +
          (1005 / 256 - (135 / 8 : ℝ) * u) * t ^ 2 =
          (2 - 8 * u) * ((24 - (161 / 2 : ℝ) * (1 / 8 : ℝ)) +
            (-(127 / 16 : ℝ) + (115 / 4 : ℝ) * (1 / 8 : ℝ)) * t +
            (1005 / 256 - (135 / 8 : ℝ) * (1 / 8 : ℝ)) * t ^ 2) +
          (8 * u - 1) * ((24 - (161 / 2 : ℝ) * (1 / 4 : ℝ)) +
            (-(127 / 16 : ℝ) + (115 / 4 : ℝ) * (1 / 4 : ℝ)) * t +
            (1005 / 256 - (135 / 8 : ℝ) * (1 / 4 : ℝ)) * t ^ 2) := by ring
      have hlin_nn : 0 ≤ (24 - (161 / 2 : ℝ) * u) +
          (-(127 / 16 : ℝ) + (115 / 4 : ℝ) * u) * t +
          (1005 / 256 - (135 / 8 : ℝ) * u) * t ^ 2 := by
        rw [hlin_u]
        have p1 := mul_nonneg (by linarith only [hu_le] : 0 ≤ 2 - 8 * u) ha8
        have p2 := mul_nonneg (by linarith only [hu8] : 0 ≤ 8 * u - 1) ha4
        linarith only [p1, p2]
      have hb_m := mul_le_mul_of_nonneg_right h2 ht0
      have hc_m := mul_le_mul_of_nonneg_right h3 (sq_nonneg t)
      linarith only [h1, hb_m, hc_m, hlin_nn]
  have hb_m := mul_le_mul_of_nonneg_right hB_ge ht0
  have hc_m := mul_le_mul_of_nonneg_right hC_ge (sq_nonneg t)
  linarith only [hstep, hlin_comb, hA_ge, hb_m, hc_m, hquad_t]

/-- Helper 2 for Step 1 Case 1A (`w < 0` discriminant cubic in `s = t²`, plain variables). -/
private lemma step1_case1A_wneg_disc {s u : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hu0 : 0 ≤ u) (hu_le : u ≤ 1 / 4) :
    0 ≤ (2000 * u ^ 7 - 11260 * u ^ 6 + 26580 * u ^ 5 - 34140 * u ^ 4 +
          25540 * u ^ 3 - 10680 * u ^ 2 + 1960 * u) +
        (-44 * u ^ 6 + 294 * u ^ 5 - 31 * u ^ 4 - 1656 * u ^ 3 +
          2643 * u ^ 2 - 1400 * u + 194) * s +
        (-(87 / 2 : ℝ) * u ^ 5 + (1581 / 8 : ℝ) * u ^ 4 - (511 / 2 : ℝ) * u ^ 3 +
          (343 / 2 : ℝ) * u ^ 2 - 195 * u + 213 / 2) * s ^ 2 +
        (-(99 / 8 : ℝ) * u ^ 4 + (183 / 4 : ℝ) * u ^ 3 - 67 * u ^ 2 + 69 * u - 117 / 4) *
          s ^ 3 := by
  set d0 := 2000 * u ^ 7 - 11260 * u ^ 6 + 26580 * u ^ 5 - 34140 * u ^ 4 +
      25540 * u ^ 3 - 10680 * u ^ 2 + 1960 * u
  set d1 := -44 * u ^ 6 + 294 * u ^ 5 - 31 * u ^ 4 - 1656 * u ^ 3 +
      2643 * u ^ 2 - 1400 * u + 194
  set d2 := -(87 / 2 : ℝ) * u ^ 5 + (1581 / 8 : ℝ) * u ^ 4 - (511 / 2 : ℝ) * u ^ 3 +
      (343 / 2 : ℝ) * u ^ 2 - 195 * u + 213 / 2
  set d3 := -(99 / 8 : ℝ) * u ^ 4 + (183 / 4 : ℝ) * u ^ 3 - 67 * u ^ 2 + 69 * u - 117 / 4
  have hd3_le : d3 ≤ 0 := by
    dsimp [d3]
    have hu3 : u ^ 3 ≤ (1 / 4 : ℝ) * u ^ 2 := by nlinarith only [hu0, hu_le, sq_nonneg u]
    linarith only [hu_le, hu3, sq_nonneg u, pow_nonneg hu0 4]
  have hd23_nn : 0 ≤ d2 + 2 * d3 := by
    have hid : d2 + 2 * d3 = 48 - 57 * u + (75 / 2 : ℝ) * u ^ 2 - (328 / 2 : ℝ) * u ^ 3 +
        (1383 / 8 : ℝ) * u ^ 4 - (87 / 2 : ℝ) * u ^ 5 := by dsimp [d2, d3]; ring
    rw [hid]
    have hu2 : u ^ 2 ≤ 1 / 16 := by nlinarith only [hu0, hu_le]
    have hu3 : u ^ 3 ≤ 1 / 64 := by nlinarith only [hu0, hu_le, hu2]
    have hu4 : u ^ 4 ≤ 1 / 256 := by nlinarith only [hu0, hu_le, hu3]
    have hu5 : u ^ 5 ≤ 1 / 1024 := by nlinarith only [hu0, hu_le, hu4]
    linarith only [hu_le, hu3, hu5, sq_nonneg u, pow_nonneg hu0 4]
  have hd0_nn : 0 ≤ d0 := by
    have hid : d0 = 20 * u * (1 - u) ^ 3 * (98 - 240 * u + 263 * u ^ 2 - 100 * u ^ 3) := by
      dsimp [d0]; ring
    rw [hid]
    have h1 : 0 ≤ 98 - 240 * u + 263 * u ^ 2 - 100 * u ^ 3 := by
      have : u ^ 3 ≤ (1 / 4 : ℝ) * u ^ 2 := by nlinarith only [hu0, hu_le, sq_nonneg u]
      linarith only [hu_le, this, sq_nonneg u]
    have h2 : 0 ≤ (1 - u) ^ 3 := pow_nonneg (by linarith only [hu_le]) 3
    positivity
  have hlin_nn : 0 ≤ d0 + d1 * s := by
    rcases le_or_gt 0 d1 with hd1 | hd1
    · have := mul_nonneg hd1 hs0; linarith only [hd0_nn, this]
    · have hu_gt : 1 / 5 ≤ u := by
        by_contra hlt; push Not at hlt
        have hu3 : u ^ 3 ≤ (1 / 5 : ℝ) * u ^ 2 := by nlinarith only [hu0, hlt, sq_nonneg u]
        have hu4 : u ^ 4 ≤ (1 / 25 : ℝ) * u ^ 2 := by nlinarith only [hu0, hlt, hu3, sq_nonneg u]
        have hu5 : u ^ 5 ≤ (1 / 125 : ℝ) * u ^ 2 := by nlinarith only [hu0, hlt, hu4, sq_nonneg u]
        have hu6 : u ^ 6 ≤ (1 / 625 : ℝ) * u ^ 2 := by nlinarith only [hu0, hlt, hu5, sq_nonneg u]
        have hquad_u : 0 ≤ 194 - 1400 * u + 2310 * u ^ 2 := by
          have hfac : 194 - 1400 * u + 2310 * u ^ 2 =
              32 / 5 + (1 / 5 - u) * (476 + 2310 * (1 / 5 - u)) := by ring
          rw [hfac]
          have h1 : 0 ≤ 1 / 5 - u := by linarith only [hlt]
          positivity
        have hd1_nn : 0 ≤ d1 := by
          dsimp [d1]; linarith only [hquad_u, hu3, hu4, hu6, pow_nonneg hu0 5, sq_nonneg u]
        linarith only [hd1, hd1_nn]
      have hd0_2d1 : 0 ≤ d0 + 2 * d1 := by
        have hd0_ge : 80 ≤ d0 := by
          have hid :
              d0 = 20 * u * (1 - u) ^ 3 * (98 - 240 * u + 263 * u ^ 2 - 100 * u ^ 3) := by
            dsimp [d0]; ring
          rw [hid]
          have h1 : 52 ≤ 98 - 240 * u + 263 * u ^ 2 - 100 * u ^ 3 := by
            have hu3 : u ^ 3 ≤ (1 / 4 : ℝ) * u ^ 2 := by nlinarith only [hu0, hu_le, sq_nonneg u]
            have hfac : 98 - 240 * u + 238 * u ^ 2 - 52 =
                7 / 8 + (1 / 4 - u) * (121 + 238 * (1 / 4 - u)) := by ring
            have hnn : 0 ≤ 7 / 8 + (1 / 4 - u) * (121 + 238 * (1 / 4 - u)) := by
              have : 0 ≤ 1 / 4 - u := by linarith only [hu_le]
              positivity
            linarith only [hu3, hfac, hnn]
          have h2 : 27 / 64 ≤ (1 - u) ^ 3 := by
            have h1u : 3 / 4 ≤ 1 - u := by linarith only [hu_le]
            have h2u : 9 / 16 ≤ (1 - u) ^ 2 := by nlinarith only [h1u]
            nlinarith only [h1u, h2u]
          have h3 : 4 ≤ 20 * u := by linarith only [hu_gt]
          have h4 : (27 / 64 : ℝ) * 52 ≤
              (1 - u) ^ 3 * (98 - 240 * u + 263 * u ^ 2 - 100 * u ^ 3) := by
            nlinarith only [h1, h2]
          nlinarith only [h3, h4]
        have hd1_ge : -30 ≤ d1 := by
          dsimp [d1]
          have hu3 : u ^ 3 ≤ (1 / 4 : ℝ) * u ^ 2 := by nlinarith only [hu0, hu_le, sq_nonneg u]
          have hu4 : u ^ 4 ≤ (1 / 16 : ℝ) * u ^ 2 := by
            nlinarith only [hu0, hu_le, hu3, sq_nonneg u]
          have hu5 : u ^ 5 ≤ (1 / 64 : ℝ) * u ^ 2 := by
            nlinarith only [hu0, hu_le, hu4, sq_nonneg u]
          have hu6 : u ^ 6 ≤ (1 / 256 : ℝ) * u ^ 2 := by
            nlinarith only [hu0, hu_le, hu5, sq_nonneg u]
          have hquad_u : -30 ≤ 194 - 1400 * u + 2226 * u ^ 2 := by
            nlinarith only [sq_nonneg (2226 * u - 700)]
          linarith only [hquad_u, hu3, hu4, hu6, pow_nonneg hu0 5, sq_nonneg u]
        linarith only [hd0_ge, hd1_ge]
      nlinarith only [hd0_2d1, hd1, hs2]
  have hd23_s : 0 ≤ d2 + d3 * s := by nlinarith only [hd23_nn, hd3_le, hs2]
  have hterm : 0 ≤ s ^ 2 * (d2 + d3 * s) := mul_nonneg (sq_nonneg s) hd23_s
  have hrew : d0 + d1 * s + d2 * s ^ 2 + d3 * s ^ 3 =
      (d0 + d1 * s) + s ^ 2 * (d2 + d3 * s) := by ring
  linarith only [hrew, hlin_nn, hterm]

/-- Helper 3 for Step 1 Case 1A (exact 2-square `t`-discriminant on plain `(t, a, b)`). -/
private lemma step1_case1A_t_quad {t a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hab_le : a * b ≤ 1 / 4) :
    0 ≤ (3 / 2 : ℝ) * (a ^ 4 + b ^ 4) - 4 * t * a * b * (a ^ 2 + b ^ 2) +
        a ^ 2 * b ^ 2 * (1 / 2 + 24 * (a * b) + 14 * t * (t / 2 + a - b)) := by
  rcases eq_or_lt_of_le (mul_nonneg ha0 hb0) with hab0 | hab_pos
  · have h0 : a * b = 0 := hab0.symm
    have hmid : 4 * t * a * b * (a ^ 2 + b ^ 2) = 4 * t * (a * b) * (a ^ 2 + b ^ 2) := by ring
    rw [hmid, show a ^ 2 * b ^ 2 = (a * b) ^ 2 by ring, h0]
    norm_num; positivity
  · set A_t := 7 * (a * b) ^ 2
    set B_t := -4 * a * b * (a ^ 2 + b ^ 2) + 14 * a ^ 2 * b ^ 2 * (a - b)
    set C_t := (3 / 2 : ℝ) * (a ^ 4 + b ^ 4) + (1 / 2 : ℝ) * a ^ 2 * b ^ 2 + 24 * a ^ 3 * b ^ 3
    have hA_pos : 0 < A_t := by dsimp [A_t]; positivity
    have hquad_eq : (3 / 2 : ℝ) * (a ^ 4 + b ^ 4) - 4 * t * a * b * (a ^ 2 + b ^ 2) +
        a ^ 2 * b ^ 2 * (1 / 2 + 24 * (a * b) + 14 * t * (t / 2 + a - b)) =
        A_t * t ^ 2 + B_t * t + C_t := by dsimp [A_t, B_t, C_t]; ring
    rw [hquad_eq]
    set d := b - a
    set p := a * b
    have hp0 : 0 ≤ p := hab_pos.le
    have hdisc_id : 4 * A_t * C_t - B_t ^ 2 = a ^ 2 * b ^ 2 *
        (20 * p * (d - (28 / 5 : ℝ) * p) ^ 2 +
         26 * (d ^ 2 - (28 / 13 : ℝ) * p * d) ^ 2 +
         d ^ 2 * p * (84 - (4116 / 13 : ℝ) * p) + 34 * p ^ 2 + (224 / 5 : ℝ) * p ^ 3) := by
      dsimp [A_t, B_t, C_t, d, p]; ring
    have hdisc_nn : 0 ≤ 4 * A_t * C_t - B_t ^ 2 := by
      rw [hdisc_id]
      have hrem : 0 ≤ 84 - (4116 / 13 : ℝ) * p := by linarith only [hab_le]
      positivity
    have hcomp : 4 * A_t * (A_t * t ^ 2 + B_t * t + C_t) =
        (2 * A_t * t + B_t) ^ 2 + (4 * A_t * C_t - B_t ^ 2) := by ring
    have hnn : 0 ≤ 4 * A_t * (A_t * t ^ 2 + B_t * t + C_t) := by
      rw [hcomp]; linarith only [hdisc_nn, sq_nonneg (2 * A_t * t + B_t)]
    exact nonneg_of_mul_nonneg_right hnn (by positivity)

/-- Step 1 Case 1A (`x ≤ 0 ≤ y`, Opposite Sign):
1. `rem3(w, D, t) ≥ 2 D³ (1 + 24 (1 - D) + 14 t w)` (universal upper bound on `K₁_core`),
2. Substituting into `-K₁ - (1/2) x² y²` yields a quadratic in `t` whose discriminant factors
   identically into two elementary squares + a positive remainder! -/
private lemma step1_case1A_opposite {t x y : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 1 / 4 + t / 2 * x - x ^ 2) (hy : 0 ≤ 1 / 4 + t / 2 * y - y ^ 2)
    (hx0 : x ≤ 0) (hy0 : 0 ≤ y) :
    -(3 / 2 : ℝ) * (x ^ 4 + y ^ 4) +
      x ^ 2 * y ^ 2 * (9 * kernQ2 t x y - 5 * t * kernQ3 t x y +
        (7 / 2 : ℝ) * kernQ4 t x y + 2 * deltaI t x y) +
      x * (-4 * t * y ^ 3) + y * (-4 * t * x ^ 3) ≤ -(1 / 2 : ℝ) * x ^ 2 * y ^ 2 := by
  set a := -x
  set b := y
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have hb0 : 0 ≤ b := hy0
  set D := 1 + x * y
  set u := 1 - D
  have hD_ge : 3 / 4 ≤ D := mergeD_ge_three_fourths_of_q4 hx hy
  have hD_le : D ≤ 1 := by dsimp [D]; nlinarith
  have hD_pos : 0 < D := by linarith
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu_le : u ≤ 1 / 4 := by dsimp [u]; linarith
  have hu_eq : u = a * b := by dsimp [u, D, a, b]; ring
  set w := t / 2 - (x + y)
  have hw_eq : w = t / 2 + a - b := by dsimp [w, a, b]; ring
  have ht_le : t ≤ 3 / 2 := by nlinarith
  have hqa : 0 ≤ 1 / 4 - t / 2 * a - a ^ 2 := by
    have : 1 / 4 + t / 2 * x - x ^ 2 = 1 / 4 - t / 2 * a - a ^ 2 := by dsimp [a]; ring
    linarith
  have ha_le_half : a ≤ 1 / 2 := by
    by_contra hgt; push Not at hgt
    have : 0 ≤ t / 2 * a := by positivity
    nlinarith
  have ha_le_sub : t / 2 + a ≤ 1 := by
    by_contra hgt; push Not at hgt
    have h1 : 1 - t / 2 < a := by linarith
    have h2 : 0 < 1 - t / 2 := by linarith
    have h3 : (1 - t / 2) ^ 2 < a ^ 2 := by nlinarith
    have h4 : (t / 2) * (1 - t / 2) ≤ (t / 2) * a := by nlinarith
    nlinarith
  -- Step A: Universal upper bound `rem3(w, D, t) ≥ 2 D³ (1 + 24 u + 14 t w)`!
  have hrem3_ge : 2 * D ^ 3 * (1 + 24 * u + 14 * t * w) ≤ step1Rem3W w D t := by
    set s := t ^ 2
    have hs0 : 0 ≤ s := sq_nonneg t
    have hs2 : s ≤ 2 := ht2
    set C0 := -10 * u ^ 4 + 30 * u ^ 3 - 30 * u ^ 2 + 10 * u +
        s * (-7 * u ^ 3 + (31 / 2 : ℝ) * u ^ 2 - 10 * u + 3 / 2) +
        s ^ 2 * ((3 / 16 : ℝ) * u ^ 2 - (7 / 4 : ℝ) * u + 9 / 8)
    set Bn := 32 * D ^ 3 - 22 * D ^ 2 + s * ((9 / 2 : ℝ) * D ^ 2 + (13 / 2 : ℝ) * D - 7 / 2)
    set An := 50 * D ^ 3 - (37 / 2 : ℝ) * D ^ 2 + 7 * D + 21 / 2 +
        s * ((21 / 2 : ℝ) * D ^ 2 + 6 * D - 21 / 2)
    set K3 := (33 / 2 : ℝ) * D ^ 2 + 17 * D + 35 / 2
    have hdiff_eq : step1Rem3W w D t - 2 * D ^ 3 * (1 + 24 * u + 14 * t * w) =
        C0 + t * Bn * w + An * w ^ 2 - t * K3 * w ^ 3 := by
      unfold step1Rem3W; dsimp [C0, Bn, An, K3, s, u]; ring
    have hC0_nn : 0 ≤ C0 := by
      have hid : C0 = D ^ 2 * u * (10 * D - 2 * s) +
          s * D ^ 2 * (5 * D - 7 / 2) + s ^ 2 * ((3 * D ^ 2 + 22 * D - 7) / 16) := by
        dsimp [C0, u]; ring
      rw [hid]
      have t1 : 0 ≤ 10 * D - 2 * s := by linarith only [hD_ge, hs2]
      have t2 : 0 ≤ 5 * D - 7 / 2 := by linarith only [hD_ge]
      have t3 : 0 ≤ (3 * D ^ 2 + 22 * D - 7) / 16 := by nlinarith only [hD_ge, sq_nonneg D]
      positivity
    have hBn_nn : 0 ≤ Bn := by
      dsimp [Bn]
      have h1 : 0 ≤ 32 * D ^ 3 - 22 * D ^ 2 := by
        have : 32 * D ^ 3 - 22 * D ^ 2 = D ^ 2 * (32 * D - 22) := by ring
        rw [this]; exact mul_nonneg (sq_nonneg D) (by linarith only [hD_ge])
      have h2 : 0 ≤ (9 / 2 : ℝ) * D ^ 2 + (13 / 2 : ℝ) * D - 7 / 2 := by
        nlinarith only [hD_ge, sq_nonneg D]
      nlinarith only [h1, h2, hs0]
    have hAn_pos : 0 < An := by
      dsimp [An]
      have h1 : 26 ≤ 50 * D ^ 3 - (37 / 2 : ℝ) * D ^ 2 + 7 * D + 21 / 2 := by
        have : 50 * D ^ 3 - (37 / 2 : ℝ) * D ^ 2 + 7 * D + 21 / 2 - 26 =
            (D - 3 / 4) * (50 * D ^ 2 + 19 * D + 85 / 4) + 7 / 16 := by ring
        have hpos : 0 ≤ 50 * D ^ 2 + 19 * D + 85 / 4 := by nlinarith only [hD_ge, sq_nonneg D]
        have hmul := mul_nonneg (by linarith only [hD_ge] : 0 ≤ D - 3 / 4) hpos
        linarith only [this, hmul]
      have h2 : -(1 / 2 : ℝ) ≤ (21 / 2 : ℝ) * D ^ 2 + 6 * D - 21 / 2 := by
        nlinarith only [hD_ge, sq_nonneg D]
      nlinarith only [h1, h2, hs0, hs2]
    have hK3_nn : 0 ≤ K3 := by dsimp [K3]; nlinarith only [hD_ge, sq_nonneg D]
    rw [← sub_nonneg, hdiff_eq]
    rcases le_or_gt 0 w with hw_nn | hw_neg
    · -- **`w ≥ 0`: `w ≤ 1 - 2 u`, and `t Bn + An w - t K3 w²` is concave on `[0, 1 - 2 u]`!**
      have hw_hi : w ≤ 1 - 2 * u := by
        have h2ab : 2 * u ≤ b := by rw [hu_eq]; nlinarith only [ha_le_half, hb0]
        linarith only [hw_eq, ha_le_sub, h2ab]
      have h1m2u : 0 < 1 - 2 * u := by linarith only [hu_le]
      suffices hquad : 0 ≤ t * Bn + An * w - t * K3 * w ^ 2 by
        have : C0 + t * Bn * w + An * w ^ 2 - t * K3 * w ^ 3 =
            C0 + w * (t * Bn + An * w - t * K3 * w ^ 2) := by ring
        have hmul := mul_nonneg hw_nn hquad
        linarith only [this, hC0_nn, hmul]
      have hconc : (1 - 2 * u) * (t * Bn + An * w - t * K3 * w ^ 2) =
          (1 - 2 * u - w) * (t * Bn) +
          w * (t * Bn + An * (1 - 2 * u) - t * K3 * (1 - 2 * u) ^ 2) +
          t * K3 * (1 - 2 * u) * w * (1 - 2 * u - w) := by ring
      have h_end : 0 ≤ t * Bn + An * (1 - 2 * u) - t * K3 * (1 - 2 * u) ^ 2 := by
        have hpoly : t * Bn + An * (1 - 2 * u) - t * K3 * (1 - 2 * u) ^ 2 =
            (100 * u ^ 4 - 313 * u ^ 3 + (743 / 2 : ℝ) * u ^ 2 - 218 * u + 49) +
            (-66 * u ^ 4 + 234 * u ^ 3 - (693 / 2 : ℝ) * u ^ 2 + 202 * u - 41) * t +
            (-21 * u ^ 3 + (129 / 2 : ℝ) * u ^ 2 - 39 * u + 6) * t ^ 2 +
            ((9 / 2 : ℝ) * u ^ 2 - (31 / 2 : ℝ) * u + 15 / 2) * t ^ 3 := by
          dsimp [Bn, An, K3, s, u]; ring
        rw [hpoly]
        exact step1_case1A_wpos_end ht0 ht2 hu0 hu_le
      have hrhs : 0 ≤ (1 - 2 * u) * (t * Bn + An * w - t * K3 * w ^ 2) := by
        rw [hconc]
        have p1 : 0 ≤ (1 - 2 * u - w) * (t * Bn) :=
          mul_nonneg (by linarith only [hw_hi]) (mul_nonneg ht0 hBn_nn)
        have p2 : 0 ≤ w * (t * Bn + An * (1 - 2 * u) - t * K3 * (1 - 2 * u) ^ 2) :=
          mul_nonneg hw_nn h_end
        have p3 : 0 ≤ t * K3 * (1 - 2 * u) * w * (1 - 2 * u - w) := by
          have : 0 ≤ 1 - 2 * u - w := by linarith only [hw_hi]
          positivity
        linarith only [p1, p2, p3]
      exact nonneg_of_mul_nonneg_right hrhs h1m2u
    · -- **`w < 0`: drop `-t K3 w³ ≥ 0`, leaving `An w² + t Bn w + C0` (`4 An C0 ≥ t² Bn²`)!**
      have hw3 : 0 ≤ -t * K3 * w ^ 3 := by
        have : w ^ 3 ≤ 0 := by nlinarith only [hw_neg, sq_nonneg w]
        nlinarith only [this, mul_nonneg ht0 hK3_nn]
      suffices hdisc : t ^ 2 * Bn ^ 2 ≤ 4 * An * C0 by
        have hsq : 4 * An * (C0 + t * Bn * w + An * w ^ 2) =
            (2 * An * w + t * Bn) ^ 2 + (4 * An * C0 - t ^ 2 * Bn ^ 2) := by ring
        have hnn : 0 ≤ 4 * An * (C0 + t * Bn * w + An * w ^ 2) := by
          rw [hsq]; linarith only [hdisc, sq_nonneg (2 * An * w + t * Bn)]
        have hq : 0 ≤ C0 + t * Bn * w + An * w ^ 2 :=
          nonneg_of_mul_nonneg_right hnn (by positivity)
        linarith only [hq, hw3]
      have hdisc_eq : 4 * An * C0 - t ^ 2 * Bn ^ 2 =
          (2000 * u ^ 7 - 11260 * u ^ 6 + 26580 * u ^ 5 - 34140 * u ^ 4 +
            25540 * u ^ 3 - 10680 * u ^ 2 + 1960 * u) +
          (-44 * u ^ 6 + 294 * u ^ 5 - 31 * u ^ 4 - 1656 * u ^ 3 +
            2643 * u ^ 2 - 1400 * u + 194) * s +
          (-(87 / 2 : ℝ) * u ^ 5 + (1581 / 8 : ℝ) * u ^ 4 - (511 / 2 : ℝ) * u ^ 3 +
            (343 / 2 : ℝ) * u ^ 2 - 195 * u + 213 / 2) * s ^ 2 +
          (-(99 / 8 : ℝ) * u ^ 4 + (183 / 4 : ℝ) * u ^ 3 - 67 * u ^ 2 + 69 * u - 117 / 4) *
            s ^ 3 := by
        dsimp [An, C0, Bn, s, u]; ring
      rw [← sub_nonneg, hdisc_eq]
      exact step1_case1A_wneg_disc hs0 hs2 hu0 hu_le
  -- Convert `rem3 ≥ 2 D³ (1 + 24 u + 14 t w)` into `K₁_core ≤ -1 - 24 a b - 14 t w`:
  have hcore_ub :
      9 * kernQ2 t x y - 5 * t * kernQ3 t x y + (7 / 2 : ℝ) * kernQ4 t x y + 2 * deltaI t x y ≤
        -1 - 24 * (a * b) - 14 * t * (t / 2 + a - b) := by
    have hq4s : 0 ≤ (1 / 4 + t / 2 * x - x ^ 2) + (1 / 4 + t / 2 * y - y ^ 2) := by
      linarith only [hx, hy]
    have hneg_ge : 2 * D ^ 3 * (1 + 24 * u + 14 * t * w) ≤ step1CoreNegV (t - (x + y)) D t := by
      have hm : step1CoreNegV (t - (x + y)) D t =
          7 * (3 * D ^ 2 + 2 * D + 1) *
            ((1 / 4 + t / 2 * x - x ^ 2) + (1 / 4 + t / 2 * y - y ^ 2)) * w ^ 2 +
          step1Rem3W w D t := step1CoreNegV_eq_rem3 t x y
      have hterm : 0 ≤ 7 * (3 * D ^ 2 + 2 * D + 1) *
          ((1 / 4 + t / 2 * x - x ^ 2) + (1 / 4 + t / 2 * y - y ^ 2)) * w ^ 2 := by
        have : 0 ≤ 3 * D ^ 2 + 2 * D + 1 := by nlinarith only [hD_ge, sq_nonneg D]
        positivity
      linarith only [hm, hrem3_ge, hterm]
    have heq : -2 * D ^ 3 * (9 * kernQ2 t x y - 5 * t * kernQ3 t x y +
        (7 / 2 : ℝ) * kernQ4 t x y + 2 * deltaI t x y) = step1CoreNegV (t - (x + y)) D t :=
      step1CoreNegV_eq (t := t) (x := x) (y := y) (ne_of_gt hD_pos)
    have h2D3 : 0 < 2 * D ^ 3 := by positivity
    rw [← hu_eq, ← hw_eq]
    nlinarith only [hneg_ge, heq, h2D3]
  -- Step B: Pure quadratic in `t` with exact 2-square discriminant!
  have hquad_t : 0 ≤ (3 / 2 : ℝ) * (a ^ 4 + b ^ 4) - 4 * t * a * b * (a ^ 2 + b ^ 2) +
      a ^ 2 * b ^ 2 * (1 / 2 + 24 * (a * b) + 14 * t * (t / 2 + a - b)) :=
    step1_case1A_t_quad ha0 hb0 (by rw [← hu_eq]; exact hu_le)
  have hxy_ab : x ^ 4 + y ^ 4 = a ^ 4 + b ^ 4 ∧ x ^ 2 * y ^ 2 = a ^ 2 * b ^ 2 ∧
      x * (-4 * t * y ^ 3) + y * (-4 * t * x ^ 3) = 4 * t * a * b * (a ^ 2 + b ^ 2) := by
    dsimp [a, b]; refine ⟨by ring, by ring, by ring⟩
  have hmul := mul_le_mul_of_nonneg_left hcore_ub (show 0 ≤ a ^ 2 * b ^ 2 by positivity)
  linarith only [hquad_t, hmul, hxy_ab.1, hxy_ab.2.1, hxy_ab.2.2]

/-- Step 1 Case 1B (`x ≤ 0, y ≤ 0`): 5-line `nlinarith` proof via `q₄_sum` cubic reduction! -/
private lemma step1_case1B_neg_quad {t x y : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 1 / 4 + t / 2 * x - x ^ 2) (hy : 0 ≤ 1 / 4 + t / 2 * y - y ^ 2)
    (hx0 : x ≤ 0) (hy0 : y ≤ 0) :
    0 ≤ 2 * (1 + x * y) ^ 3 * (5 / 2 + 8 * t) + step1CoreNegV (t - (x + y)) (1 + x * y) t := by
  set a := -x; set b := -y
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have hb0 : 0 ≤ b := by dsimp [b]; linarith
  set s := a + b
  set P := a * b
  set D := 1 + x * y
  have hD_eq : D = 1 + P := by dsimp [D, P, a, b]; ring
  set w := t / 2 - (x + y)
  have hw_eq : w = t / 2 + s := by dsimp [w, s, a, b]; ring
  have hw0 : 0 ≤ w := by rw [hw_eq]; linarith
  have ha_le : a ≤ 1 / 2 := by
    have : 0 ≤ 1 / 4 - t / 2 * a - a ^ 2 := by
      have h : 1 / 4 + t / 2 * x - x ^ 2 = 1 / 4 - t / 2 * a - a ^ 2 := by dsimp [a]; ring
      linarith
    by_contra hgt; push Not at hgt; nlinarith [mul_nonneg ht0 ha0]
  have hb_le : b ≤ 1 / 2 := by
    have : 0 ≤ 1 / 4 - t / 2 * b - b ^ 2 := by
      have h : 1 / 4 + t / 2 * y - y ^ 2 = 1 / 4 - t / 2 * b - b ^ 2 := by dsimp [b]; ring
      linarith
    by_contra hgt; push Not at hgt; nlinarith [mul_nonneg ht0 hb0]
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hs_le : s ≤ 1 := by dsimp [s]; linarith
  have hP0 : 0 ≤ P := mul_nonneg ha0 hb0
  have hP_le_s2 : P ≤ s ^ 2 / 4 := by dsimp [P, s]; nlinarith [sq_nonneg (a - b)]
  have hP_le_q : P ≤ 1 / 4 := by nlinarith
  set q4s := (1 / 4 + t / 2 * x - x ^ 2) + (1 / 4 + t / 2 * y - y ^ 2)
  have hq4s : 0 ≤ q4s := by dsimp [q4s]; linarith
  have hred : 2 * D ^ 3 * (5 / 2 + 8 * t) + step1CoreNegV (t - (x + y)) D t =
      7 * (3 * D ^ 2 + 2 * D + 1) * q4s * w ^ 2 +
      t * ((33 / 2 : ℝ) * D ^ 2 + 17 * D + 35 / 2) * q4s * w +
      ((-58) * P ^ 4 +
       (50 * s ^ 2 + 77 * s * t + 33 * t ^ 2 + 16 * t - 167) * P ^ 3 +
       (s ^ 2 * ((9 / 4 : ℝ) * t ^ 2 + 263 / 2) + s * ((27 / 4 : ℝ) * t ^ 3 + (725 / 4 : ℝ) * t) +
         3 * t ^ 4 + (293 / 4 : ℝ) * t ^ 2 + 48 * t - 153) * P ^ 2 +
       (s ^ 2 * (2 * t ^ 2 + 120) + s * ((35 / 2 : ℝ) * t ^ 3 + 129 * t) +
         10 * t ^ 4 + (89 / 2 : ℝ) * t ^ 2 + 48 * t - 37) * P +
       (s ^ 2 * (49 - (39 / 2 : ℝ) * t ^ 2) + s * ((123 / 2 : ℝ) * t - 12 * t ^ 3) +
         20 * t ^ 2 + 16 * t + 7)) := by
    have hm := step1CoreNegV_eq_rem3 t x y
    dsimp only at hm
    rw [hm]; unfold step1Rem3W; dsimp [D, w, q4s, s, P, a, b]; ring
  rw [hred]
  have hD_nn : 0 ≤ D := by rw [hD_eq]; linarith
  have hq1 : 0 ≤ 7 * (3 * D ^ 2 + 2 * D + 1) * q4s * w ^ 2 := by positivity
  have hq2 : 0 ≤ t * ((33 / 2 : ℝ) * D ^ 2 + 17 * D + 35 / 2) * q4s * w := by positivity
  have hP2 : P ^ 2 ≤ (1 / 4 : ℝ) * P := by nlinarith only [hP0, hP_le_q]
  have hP3 : P ^ 3 ≤ (1 / 16 : ℝ) * P := by nlinarith only [hP0, hP_le_q, hP2]
  have hP4 : P ^ 4 ≤ (1 / 64 : ℝ) * P := by nlinarith only [hP0, hP_le_q, hP3]
  have hneg : -(22 * s ^ 2) ≤ -(37 * P + 153 * P ^ 2 + 167 * P ^ 3 + 58 * P ^ 4) := by
    linarith only [hP0, hP_le_s2, hP2, hP3, hP4]
  have hpos_P : 0 ≤ (50 * s ^ 2 + 77 * s * t + 33 * t ^ 2 + 16 * t) * P ^ 3 +
      (s ^ 2 * ((9 / 4 : ℝ) * t ^ 2 + 263 / 2) + s * ((27 / 4 : ℝ) * t ^ 3 + (725 / 4 : ℝ) * t) +
        3 * t ^ 4 + (293 / 4 : ℝ) * t ^ 2 + 48 * t) * P ^ 2 +
      (s ^ 2 * (2 * t ^ 2 + 120) + s * ((35 / 2 : ℝ) * t ^ 3 + 129 * t) +
        10 * t ^ 4 + (89 / 2 : ℝ) * t ^ 2 + 48 * t) * P := by positivity
  have hts : 0 ≤ s * ((123 / 2 : ℝ) * t - 12 * t ^ 3) := by
    have h1 : 0 ≤ t * (123 / 2 - 12 * t ^ 2) := mul_nonneg ht0 (by linarith)
    have h2 : s * ((123 / 2 : ℝ) * t - 12 * t ^ 3) = s * (t * (123 / 2 - 12 * t ^ 2)) := by ring
    rw [h2]; exact mul_nonneg hs0 h1
  have hcore : 0 ≤ 27 * s ^ 2 + (1 / 2 : ℝ) * t ^ 2 + (39 / 2 : ℝ) * t ^ 2 * (1 - s ^ 2) := by
    have : 0 ≤ 1 - s ^ 2 := by nlinarith only [hs0, hs_le]
    positivity
  linarith only [hq1, hq2, hneg, hpos_P, hts, hcore, ht0]

/-- Step 1 Case 1C-i (`x ≥ 0, y ≥ 0`, `v = t - (x + y) ≥ 0`):
1. `v³` eats `-v⁴` in 1 line since `0 ≤ v ≤ t, D ≥ 1`.
2. Remaining quadratic is concave in `D ∈ [1, 1 + (t - v)²/4]`, closed at both endpoints! -/
private lemma step1_case1C_vpos {t x y : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hv0 : 0 ≤ t - (x + y)) :
    0 ≤ 2 * (1 + x * y) ^ 3 * (5 / 2 + 8 * t) + step1CoreNegV (t - (x + y)) (1 + x * y) t := by
  set D := 1 + x * y
  set v := t - (x + y)
  have hD1 : 1 ≤ D := by dsimp [D]; nlinarith
  have hv_le : v ≤ t := by dsimp [v]; linarith
  have hv34 : 0 ≤ 18 * D * t * (2 * D + 1) * v ^ 3 - 7 * (3 * D ^ 2 + 2 * D + 1) * v ^ 4 := by
    have h1 : 7 * (3 * D ^ 2 + 2 * D + 1) * v ≤ 18 * D * (2 * D + 1) * t := by
      have hcoeff : 7 * (3 * D ^ 2 + 2 * D + 1) ≤ 18 * D * (2 * D + 1) := by nlinarith
      have hpos : 0 ≤ 7 * (3 * D ^ 2 + 2 * D + 1) := by positivity
      exact le_trans (mul_le_mul_of_nonneg_left hv_le hpos)
        (mul_le_mul_of_nonneg_right hcoeff ht0)
    have h2 : 18 * D * t * (2 * D + 1) * v ^ 3 - 7 * (3 * D ^ 2 + 2 * D + 1) * v ^ 4 =
        v ^ 3 * (18 * D * (2 * D + 1) * t - 7 * (3 * D ^ 2 + 2 * D + 1) * v) := by ring
    rw [h2]; exact mul_nonneg (pow_nonneg hv0 3) (by linarith)
  set u := x + y
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu_le : u ≤ t := by dsimp [u]; linarith
  have hv_eq : v = t - u := rfl
  have hD_le : D ≤ 1 + u ^ 2 / 4 := by dsimp [D, u]; nlinarith [sq_nonneg (x - y)]
  set Q : ℝ → ℝ := fun d =>
    d * (65 + 16 * t - 58 * d) - 32 * d * t * v + 2 * (46 * d - 6 * t ^ 2 - 11) * v ^ 2
  have hsplit : 2 * D ^ 3 * (5 / 2 + 8 * t) + step1CoreNegV v D t =
      D ^ 2 * Q D + (18 * D * t * (2 * D + 1) * v ^ 3 - 7 * (3 * D ^ 2 + 2 * D + 1) * v ^ 4) := by
    unfold step1CoreNegV; dsimp [Q]; ring
  suffices hQ_nn : 0 ≤ Q D by rw [hsplit]; nlinarith [sq_nonneg D]
  have hQ1 : 0 ≤ Q 1 := by
    have hid : Q 1 = 7 + 16 * t - 32 * t * v + (70 - 12 * t ^ 2) * v ^ 2 := by dsimp [Q]; ring
    rw [hid]
    have h46 : 46 ≤ 70 - 12 * t ^ 2 := by linarith
    have h1 : 46 * v ^ 2 ≤ (70 - 12 * t ^ 2) * v ^ 2 :=
      mul_le_mul_of_nonneg_right h46 (sq_nonneg v)
    have hcomp : 46 * (7 + 16 * t - 32 * t * v + 46 * v ^ 2) =
        (46 * v - 16 * t) ^ 2 + 322 + 736 * t - 256 * t ^ 2 := by ring
    have ht_le : t ≤ 3 / 2 := by nlinarith
    have hnn : 0 ≤ 46 * (7 + 16 * t - 32 * t * v + 46 * v ^ 2) := by
      rw [hcomp]; nlinarith [sq_nonneg (46 * v - 16 * t)]
    linarith
  have hQtop : 0 ≤ Q (1 + u ^ 2 / 4) := by
    rcases eq_or_lt_of_le ht0 with ht_z | ht_pos
    · have hu_z : u = 0 := by linarith
      have hv_z : v = 0 := by linarith
      dsimp [Q]; rw [← ht_z, hu_z, hv_z]; norm_num
    · set th := u / t
      have hth0 : 0 ≤ th := div_nonneg hu0 ht_pos.le
      have hth1 : th ≤ 1 := (div_le_one ht_pos).mpr hu_le
      have hu_th : u = th * t := by dsimp [th]; field_simp [ne_of_gt ht_pos]
      set c4 := (155 * th ^ 4 - 304 * th ^ 3 + 24 * th ^ 2 + 192 * th - 96) / 8
      set c2 := (229 * th ^ 2 - 432 * th + 152) / 4
      have hQ_eq : Q (1 + u ^ 2 / 4) =
          7 + 16 * t + c2 * t ^ 2 + 4 * th ^ 2 * t ^ 3 + c4 * t ^ 4 := by
        dsimp [Q, c2, c4]; rw [hv_eq, hu_th]; ring
      rw [hQ_eq]
      have hc4_le : c4 ≤ 0 := by
        have h_pos : 0 ≤ 96 - 192 * th - 24 * th ^ 2 + 304 * th ^ 3 - 155 * th ^ 4 := by
          rcases le_or_gt th (3 / 4) with hth34 | hth34
          · have hid4 : 96 - 192 * th - 24 * th ^ 2 + 304 * th ^ 3 - 155 * th ^ 4 =
                (1 - th) ^ 2 * (96 - 120 * th ^ 2) + th ^ 3 * (64 - 35 * th) := by ring
            rw [hid4]
            have h1 : 0 ≤ 96 - 120 * th ^ 2 := by nlinarith only [hth0, hth34]
            have h2 : 0 ≤ 64 - 35 * th := by linarith only [hth34]
            positivity
          · set r := 1 - th
            have hr0 : 0 ≤ r := by dsimp [r]; linarith only [hth1]
            have hr4 : r ≤ 1 / 4 := by dsimp [r]; linarith only [hth34]
            have hid4 : 96 - 192 * th - 24 * th ^ 2 + 304 * th ^ 3 - 155 * th ^ 4 =
                29 - 52 * r - 42 * r ^ 2 + 316 * r ^ 3 - 155 * r ^ 4 := by
              dsimp [r]; ring
            rw [hid4]
            have hr2 : r ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith only [hr0, hr4]
            have hr4' : r ^ 4 ≤ (1 / 4 : ℝ) ^ 4 := by nlinarith only [hr0, hr2]
            have hr3 : 0 ≤ 316 * r ^ 3 := by positivity
            linarith only [hr4, hr2, hr4', hr3]
        dsimp [c4]; linarith only [h_pos]
      have hstep1 : c4 * (2 * t ^ 2) ≤ c4 * t ^ 4 := by
        have : t ^ 4 ≤ 2 * t ^ 2 := by nlinarith only [ht2, sq_nonneg t]
        exact mul_le_mul_of_nonpos_left this hc4_le
      have hlb : 14 - 62 * th + 28 * th ^ 2 ≤ c2 + 2 * c4 := by
        have hfac : c2 + 2 * c4 - (14 - 62 * th + 28 * th ^ 2) =
            th * (1 - th) * (8 + 149 * th - 155 * th ^ 2) / 4 := by dsimp [c2, c4]; ring
        have hq : 0 ≤ 8 + 149 * th - 155 * th ^ 2 := by nlinarith only [hth0, hth1]
        have hnn : 0 ≤ th * (1 - th) * (8 + 149 * th - 155 * th ^ 2) / 4 := by
          have : 0 ≤ 1 - th := by linarith only [hth1]
          positivity
        linarith only [hfac, hnn]
      have hquad_th :
          0 ≤ 7 + 16 * t + (14 - 62 * th + 28 * th ^ 2) * t ^ 2 + 4 * th ^ 2 * t ^ 3 := by
        set A := (28 + 4 * t) * t ^ 2
        have hA_pos : 0 < A := by positivity
        have hcomp :
            4 * A * (7 + 16 * t + (14 - 62 * th + 28 * th ^ 2) * t ^ 2 + 4 * th ^ 2 * t ^ 3) =
            (2 * A * th - 62 * t ^ 2) ^ 2 +
              t ^ 2 * (224 * t ^ 3 - 2020 * t ^ 2 + 1904 * t + 784) := by
          dsimp [A]; ring
        have hpoly_t : 0 ≤ 224 * t ^ 3 - 2020 * t ^ 2 + 1904 * t + 784 := by
          rcases le_or_gt t 1 with ht1 | ht1
          · nlinarith only [ht0, ht1, pow_nonneg ht0 3]
          · set s := t ^ 2
            have hs1 : 1 ≤ s := by dsimp [s]; nlinarith only [ht1]
            have hs2 : s ≤ 2 := ht2
            have hdiff : s * (224 * s + 1904) ^ 2 - (2020 * s - 784) ^ 2 =
                50176 * s ^ 3 - 3227408 * s ^ 2 + 6792576 * s - 614656 := by ring
            have hpos_sq : 0 ≤ 50176 * s ^ 3 - 3227408 * s ^ 2 + 6792576 * s - 614656 := by
              have hv_eq' : 50176 * s ^ 3 - 3227408 * s ^ 2 + 6792576 * s - 614656 =
                  3000688 + 488288 * (s - 1) - 3076880 * (s - 1) ^ 2 + 50176 * (s - 1) ^ 3 := by
                ring
              rw [hv_eq']
              have hle1 : (s - 1) ^ 2 ≤ s - 1 := by nlinarith only [hs1, hs2]
              have h3 : 0 ≤ (s - 1) ^ 3 := pow_nonneg (by linarith only [hs1]) 3
              linarith only [hs2, hle1, h3]
            have hsq : (2020 * s - 784) ^ 2 ≤ (t * (224 * s + 1904)) ^ 2 := by
              have : (t * (224 * s + 1904)) ^ 2 = s * (224 * s + 1904) ^ 2 := by dsimp [s]; ring
              linarith only [this, hdiff, hpos_sq]
            have hrt : 2020 * s - 784 ≤ t * (224 * s + 1904) := by
              have hpos_r : 0 ≤ t * (224 * s + 1904) := by positivity
              by_contra hlt; push Not at hlt
              nlinarith only [hsq, hpos_r, hlt]
            have heq' : 224 * t ^ 3 - 2020 * t ^ 2 + 1904 * t + 784 =
                t * (224 * s + 1904) - (2020 * s - 784) := by dsimp [s]; ring
            linarith only [heq', hrt]
        have hnn : 0 ≤ 4 * A *
            (7 + 16 * t + (14 - 62 * th + 28 * th ^ 2) * t ^ 2 + 4 * th ^ 2 * t ^ 3) := by
          rw [hcomp]
          nlinarith only [hpoly_t, sq_nonneg (2 * A * th - 62 * t ^ 2), sq_nonneg t]
        exact nonneg_of_mul_nonneg_right hnn (by positivity)
      have hstep2 : (14 - 62 * th + 28 * th ^ 2) * t ^ 2 ≤ (c2 + 2 * c4) * t ^ 2 :=
        mul_le_mul_of_nonneg_right hlb (sq_nonneg t)
      linarith only [hstep1, hstep2, hquad_th]
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ u ^ 2 / 4 by positivity) with hu0' | hu_pos
  · have hD_eq : D = 1 := le_antisymm (by linarith) hD1
    rw [hD_eq]; exact hQ1
  · have hconc : (u ^ 2 / 4) * Q D = (1 + u ^ 2 / 4 - D) * Q 1 + (D - 1) * Q (1 + u ^ 2 / 4) +
        58 * (u ^ 2 / 4) * (D - 1) * (1 + u ^ 2 / 4 - D) := by dsimp [Q]; ring
    have hrhs : 0 ≤ (u ^ 2 / 4) * Q D := by
      rw [hconc]
      have t1 := mul_nonneg (by linarith : 0 ≤ 1 + u ^ 2 / 4 - D) hQ1
      have t2 := mul_nonneg (by linarith : 0 ≤ D - 1) hQtop
      have t3 : 0 ≤ 58 * (u ^ 2 / 4) * (D - 1) * (1 + u ^ 2 / 4 - D) := by
        have : 0 ≤ D - 1 := by linarith
        have : 0 ≤ 1 + u ^ 2 / 4 - D := by linarith
        positivity
      linarith
    exact nonneg_of_mul_nonneg_right hrhs hu_pos

/-- Helper for Step 1 Case 1C-ii (`u = u_hi` boundary `q₄(xhi) = 0`, plain variables `(xhi, s)`). -/
private lemma step1_case1C_vneg_hi {xhi s D t u : ℝ}
    (hxhi_ge : 1 / 2 ≤ xhi) (hxhi_le : xhi ≤ 97 / 100) (hs0 : 0 ≤ s) (hs_le : s ≤ 1 / 2)
    (hD_s : D = 1 / 2 + xhi ^ 2 + s)
    (h2xt : 2 * xhi * t = 4 * xhi ^ 2 - 1)
    (h2xu : 2 * xhi * u = 2 * s) :
    0 ≤ D ^ 3 * (65 + 16 * t - 58 * D) + 32 * D ^ 3 * t * u +
        2 * D ^ 2 * (46 * D - 6 * t ^ 2 - 11) * u ^ 2 -
        18 * D * t * (2 * D + 1) * u ^ 3 - 7 * (3 * D ^ 2 + 2 * D + 1) * u ^ 4 := by
  have hxhi_pos : 0 < xhi := by linarith only [hxhi_ge]
  set k4 := 1104 * xhi ^ 4 + 272 * xhi ^ 2 + 76
  set k3 := 1088 * xhi ^ 6 + 512 * xhi ^ 5 + 2224 * xhi ^ 4 - 128 * xhi ^ 3 +
      512 * xhi ^ 2 + 96
  set k2 := -1792 * xhi ^ 8 + 1536 * xhi ^ 7 + 1328 * xhi ^ 6 + 384 * xhi ^ 5 +
      1064 * xhi ^ 4 - 192 * xhi ^ 3 - 48 * xhi ^ 2 - 12
  set k1 := -2688 * xhi ^ 10 + 1536 * xhi ^ 9 - 1168 * xhi ^ 8 + 1152 * xhi ^ 7 +
      720 * xhi ^ 6 + 252 * xhi ^ 4 - 96 * xhi ^ 3 - 32 * xhi ^ 2
  set k0 := -928 * xhi ^ 12 + 512 * xhi ^ 11 - 816 * xhi ^ 10 + 640 * xhi ^ 9 +
      168 * xhi ^ 8 + 192 * xhi ^ 7 + 316 * xhi ^ 6 - 32 * xhi ^ 5 + 72 * xhi ^ 4 - 16 * xhi ^ 3
  have hmul : (2 * xhi) ^ 4 * (D ^ 3 * (65 + 16 * t - 58 * D) + 32 * D ^ 3 * t * u +
      2 * D ^ 2 * (46 * D - 6 * t ^ 2 - 11) * u ^ 2 -
      18 * D * t * (2 * D + 1) * u ^ 3 - 7 * (3 * D ^ 2 + 2 * D + 1) * u ^ 4) =
      k4 * s ^ 4 + k3 * s ^ 3 + k2 * s ^ 2 + k1 * s + k0 -
      (352 * xhi ^ 2 + 272) * s ^ 5 - 336 * s ^ 6 := by
    have hclear : (2 * xhi) ^ 4 * (D ^ 3 * (65 + 16 * t - 58 * D) + 32 * D ^ 3 * t * u +
        2 * D ^ 2 * (46 * D - 6 * t ^ 2 - 11) * u ^ 2 -
        18 * D * t * (2 * D + 1) * u ^ 3 - 7 * (3 * D ^ 2 + 2 * D + 1) * u ^ 4) =
        D ^ 3 * (65 * (2 * xhi) ^ 4 + 16 * (2 * xhi) ^ 3 * (2 * xhi * t) -
          58 * D * (2 * xhi) ^ 4) +
        32 * D ^ 3 * (2 * xhi) ^ 2 * (2 * xhi * t) * (2 * xhi * u) +
        2 * D ^ 2 * (46 * D * (2 * xhi) ^ 2 - 6 * (2 * xhi * t) ^ 2 - 11 * (2 * xhi) ^ 2) *
          (2 * xhi * u) ^ 2 -
        18 * D * (2 * xhi * t) * (2 * D + 1) * (2 * xhi * u) ^ 3 -
        7 * (3 * D ^ 2 + 2 * D + 1) * (2 * xhi * u) ^ 4 := by ring
    rw [hclear, h2xt, h2xu, hD_s]; dsimp [k4, k3, k2, k1, k0]; ring
  have hk4 : 0 ≤ k4 := by dsimp [k4]; positivity
  have hk3 : 0 ≤ k3 := by
    have hid : k3 = 1088 * xhi ^ 6 + 512 * xhi ^ 5 + 2224 * xhi ^ 4 +
        128 * xhi ^ 2 * (4 - xhi) + 96 := by dsimp [k3]; ring
    rw [hid]; have : 0 ≤ 4 - xhi := by linarith only [hxhi_le]
    positivity
  have hk2_ge : 1072 * xhi ^ 6 ≤ k2 := by
    have hid : k2 - 1072 * xhi ^ 6 =
        xhi ^ 6 * (256 + 1536 * xhi - 1792 * xhi ^ 2) +
        xhi ^ 2 * (1064 * xhi ^ 2 - 192 * xhi - 48) + (384 * xhi ^ 5 - 12) := by
      dsimp [k2]; ring
    have h1 : 0 ≤ 256 + 1536 * xhi - 1792 * xhi ^ 2 := by nlinarith only [hxhi_ge, hxhi_le]
    have h2 : 0 ≤ 1064 * xhi ^ 2 - 192 * xhi - 48 := by nlinarith only [hxhi_ge]
    have h3 : 0 ≤ 384 * xhi ^ 5 - 12 := by
      have hx2 : 1 / 4 ≤ xhi ^ 2 := by nlinarith only [hxhi_ge]
      have hx4 : 1 / 16 ≤ xhi ^ 4 := by nlinarith only [hx2]
      have hx5 : 1 / 32 ≤ xhi ^ 5 := by nlinarith only [hx4, hxhi_ge]
      linarith only [hx5]
    have hnn : 0 ≤ k2 - 1072 * xhi ^ 6 := by rw [hid]; positivity
    linarith only [hnn]
  have hk0_ge : 84 * xhi ^ 11 ≤ k0 := by
    have hid : k0 - 84 * xhi ^ 11 =
        xhi ^ 3 * (32 * (xhi - 1 / 2) * (1 - xhi) + 24 * xhi) +
        xhi ^ 6 * (192 * xhi * (1 - xhi ^ 3) + 624 * xhi ^ 3 * (1 - xhi) +
          16 * xhi ^ 3 * (1 - xhi ^ 2) + 316 * (1 - xhi ^ 6) +
          168 * xhi ^ 2 * (1 - xhi ^ 4) + 444 * xhi ^ 5 * (1 - xhi)) := by
      dsimp [k0]; ring
    have hx1 : 0 ≤ 1 - xhi := by linarith only [hxhi_le]
    have hx2 : 0 ≤ 1 - xhi ^ 2 := by nlinarith only [hxhi_pos, hxhi_le]
    have hx3 : 0 ≤ 1 - xhi ^ 3 := by nlinarith only [hxhi_pos, hxhi_le, hx2]
    have hx4 : 0 ≤ 1 - xhi ^ 4 := by nlinarith only [hxhi_pos, hxhi_le, hx3]
    have hx5 : 0 ≤ 1 - xhi ^ 5 := by nlinarith only [hxhi_pos, hxhi_le, hx4]
    have hx6 : 0 ≤ 1 - xhi ^ 6 := by nlinarith only [hxhi_pos, hxhi_le, hx5]
    have h1 : 0 ≤ 32 * (xhi - 1 / 2) * (1 - xhi) + 24 * xhi := by
      have : 0 ≤ xhi - 1 / 2 := by linarith only [hxhi_ge]
      positivity
    have hnn : 0 ≤ k0 - 84 * xhi ^ 11 := by rw [hid]; positivity
    linarith only [hnn]
  have hquad_s : 0 ≤ k2 * s ^ 2 + k1 * s + k0 := by
    rcases le_or_gt xhi (4 / 5) with hx45 | hx45
    · have hk1 : 0 ≤ k1 := by
        have hid : k1 = xhi ^ 2 * (394 * xhi ^ 4 + 252 * xhi ^ 2 - 96 * xhi - 32) +
            xhi ^ 6 * (326 + 1152 * xhi * (1 - xhi) - 16 * xhi ^ 2 +
              xhi ^ 3 * (1536 - 2688 * xhi)) := by dsimp [k1]; ring
        rw [hid]
        set q := xhi - 1 / 2
        have hq0 : 0 ≤ q := by dsimp [q]; linarith only [hxhi_ge]
        have hp1 : 0 ≤ 394 * xhi ^ 4 + 252 * xhi ^ 2 - 96 * xhi - 32 := by
          have hsh : 394 * xhi ^ 4 + 252 * xhi ^ 2 - 96 * xhi - 32 =
              61 / 8 + 353 * q + 843 * q ^ 2 + 788 * q ^ 3 + 394 * q ^ 4 := by dsimp [q]; ring
          rw [hsh]; positivity
        have hp2 : 0 ≤ 326 + 1152 * xhi * (1 - xhi) - 16 * xhi ^ 2 +
            xhi ^ 3 * (1536 - 2688 * xhi) := by
          have hlin : -620 ≤ 1536 - 2688 * xhi := by linarith only [hx45]
          have hx2 : xhi ^ 2 ≤ 16 / 25 := by nlinarith only [hxhi_pos, hx45]
          have hx3 : xhi ^ 3 ≤ 512 / 1000 := by nlinarith only [hxhi_pos, hx45, hx2]
          have hmul3 : -620 * (512 / 1000 : ℝ) ≤ xhi ^ 3 * (1536 - 2688 * xhi) := by
            nlinarith only [hlin, hx3, pow_nonneg hxhi_pos.le 3]
          have hx1 : 184 ≤ 1152 * xhi * (1 - xhi) := by nlinarith only [hxhi_ge, hx45]
          linarith only [hmul3, hx1, hx2]
        positivity
      have hk2_nn : 0 ≤ k2 := by linarith only [hk2_ge, pow_nonneg hxhi_pos.le 6]
      have hk0_nn : 0 ≤ k0 := by linarith only [hk0_ge, pow_nonneg hxhi_pos.le 11]
      positivity
    · have hk0_25 : 25 * xhi ^ 6 ≤ k0 := by
        have hx5 : 25 / 84 ≤ xhi ^ 5 := by
          have h2 : 16 / 25 ≤ xhi ^ 2 := by nlinarith only [hx45]
          have h4 : 256 / 625 ≤ xhi ^ 4 := by nlinarith only [h2]
          have h5 : 1024 / 3125 ≤ xhi ^ 5 := by nlinarith only [h4, hx45]
          linarith only [h5]
        have : 25 * xhi ^ 6 ≤ 84 * xhi ^ 11 := by
          have : 84 * xhi ^ 11 = (84 * xhi ^ 5) * xhi ^ 6 := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right (by linarith only [hx5]) (by positivity)
        linarith only [this, hk0_ge]
      have hk1_ge : -250 * xhi ^ 6 ≤ k1 := by
        have hid : k1 + 250 * xhi ^ 6 =
            xhi ^ 2 * (252 * xhi ^ 2 - 96 * xhi - 32) +
            xhi ^ 6 * (970 + 1152 * xhi - 1168 * xhi ^ 2 + 1536 * xhi ^ 3 - 2688 * xhi ^ 4) := by
          dsimp [k1]; ring
        have h1 : 0 ≤ 252 * xhi ^ 2 - 96 * xhi - 32 := by nlinarith only [hx45]
        set q := 97 / 100 - xhi
        have hq0 : 0 ≤ q := by dsimp [q]; linarith only [hxhi_le]
        have hq_le : q ≤ 17 / 100 := by dsimp [q]; linarith only [hx45]
        have h2 : 0 ≤ 970 + 1152 * xhi - 1168 * xhi ^ 2 + 1536 * xhi ^ 3 - 2688 * xhi ^ 4 := by
          have hsh : 970 + 1152 * xhi - 1168 * xhi ^ 2 + 1536 * xhi ^ 3 - 2688 * xhi ^ 4 =
              8333949 / 781250 + (102989264 / 15625 : ℝ) * q - (7420672 / 625 : ℝ) * q ^ 2 +
              (222336 / 25 : ℝ) * q ^ 3 - 2688 * q ^ 4 := by dsimp [q]; ring
          rw [hsh]
          have hq2 : q ^ 2 ≤ (17 / 100 : ℝ) * q := by nlinarith only [hq0, hq_le]
          have hq3 : q ^ 3 ≤ (17 / 100 : ℝ) ^ 2 * q := by nlinarith only [hq0, hq_le, hq2]
          have hq4 : q ^ 4 ≤ (17 / 100 : ℝ) ^ 3 * q := by nlinarith only [hq0, hq_le, hq3]
          linarith only [hq0, hq2, hq4, pow_nonneg hq0 3]
        have hnn : 0 ≤ k1 + 250 * xhi ^ 6 := by rw [hid]; positivity
        linarith only [hnn]
      have hcomp : 0 ≤ xhi ^ 6 * (1072 * s ^ 2 - 250 * s + 25) := by
        have : 0 ≤ 1072 * s ^ 2 - 250 * s + 25 := by
          nlinarith only [sq_nonneg (1072 * s - 125)]
        positivity
      have hcomp_eq : xhi ^ 6 * (1072 * s ^ 2 - 250 * s + 25) =
          (1072 * xhi ^ 6) * s ^ 2 + (-250 * xhi ^ 6) * s + 25 * xhi ^ 6 := by ring
      have t1 : (1072 * xhi ^ 6) * s ^ 2 ≤ k2 * s ^ 2 :=
        mul_le_mul_of_nonneg_right hk2_ge (sq_nonneg s)
      have t2 : (-250 * xhi ^ 6) * s ≤ k1 * s := mul_le_mul_of_nonneg_right hk1_ge hs0
      linarith only [t1, t2, hk0_25, hcomp, hcomp_eq]
  have hrhs : 0 ≤ (2 * xhi) ^ 4 * (D ^ 3 * (65 + 16 * t - 58 * D) + 32 * D ^ 3 * t * u +
      2 * D ^ 2 * (46 * D - 6 * t ^ 2 - 11) * u ^ 2 -
      18 * D * t * (2 * D + 1) * u ^ 3 - 7 * (3 * D ^ 2 + 2 * D + 1) * u ^ 4) := by
    rw [hmul]
    have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith only [hs0, hs_le]
    have hs3 : s ^ 3 ≤ 1 / 8 := by nlinarith only [hs0, hs_le, hs2]
    have hsub : 0 ≤ k3 - (352 * xhi ^ 2 + 272) * (1 / 4 : ℝ) - 336 * (1 / 8 : ℝ) := by
      have hid : k3 - (352 * xhi ^ 2 + 272) * (1 / 4 : ℝ) - 336 * (1 / 8 : ℝ) =
          1088 * xhi ^ 6 + 512 * xhi ^ 5 + 2224 * xhi ^ 4 +
          128 * xhi ^ 2 * (1 - xhi) + (296 * xhi ^ 2 - 14) := by dsimp [k3]; ring
      rw [hid]
      have h1 : 0 ≤ 1 - xhi := by linarith only [hxhi_le]
      have h2 : 0 ≤ 296 * xhi ^ 2 - 14 := by nlinarith only [hxhi_ge]
      positivity
    have hbr : 0 ≤ k3 - (352 * xhi ^ 2 + 272) * s ^ 2 - 336 * s ^ 3 := by
      nlinarith only [hsub, hs2, hs3, sq_nonneg xhi]
    have hfac : k3 * s ^ 3 - (352 * xhi ^ 2 + 272) * s ^ 5 - 336 * s ^ 6 =
        s ^ 3 * (k3 - (352 * xhi ^ 2 + 272) * s ^ 2 - 336 * s ^ 3) := by ring
    have h3 : 0 ≤ k3 * s ^ 3 - (352 * xhi ^ 2 + 272) * s ^ 5 - 336 * s ^ 6 := by
      rw [hfac]; exact mul_nonneg (pow_nonneg hs0 3) hbr
    have h4 : 0 ≤ k4 * s ^ 4 := by positivity
    linarith only [h3, h4, hquad_s]
  exact nonneg_of_mul_nonneg_right hrhs (by positivity)

/-- Step 1 Case 1C-ii (`x ≥ 0, y ≥ 0`, `v = t - (x + y) ≤ 0`):
Calculus unimodality in `u = -v ≥ 0` reduces directly to three 1D boundaries:
`v = 0`, diagonal `x = y`, and boundary `q₄(y) = 0`! -/
private lemma step1_case1C_vneg {t x y : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 1 / 4 + t / 2 * x - x ^ 2) (hy : 0 ≤ 1 / 4 + t / 2 * y - y ^ 2)
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hv0 : t - (x + y) ≤ 0) :
    0 ≤ 2 * (1 + x * y) ^ 3 * (5 / 2 + 8 * t) + step1CoreNegV (t - (x + y)) (1 + x * y) t := by
  set D := 1 + x * y
  set u := (x + y) - t
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hD1 : 1 ≤ D := by dsimp [D]; nlinarith
  have hD_pos : 0 < D := by linarith
  set a := D ^ 3 * (65 + 16 * t - 58 * D)
  set b := 32 * D ^ 3 * t
  set c := 2 * D ^ 2 * (46 * D - 6 * t ^ 2 - 11)
  set d := 18 * D * t * (2 * D + 1)
  set e := 7 * (3 * D ^ 2 + 2 * D + 1)
  have hf_eq : ∀ w : ℝ, 2 * D ^ 3 * (5 / 2 + 8 * t) + step1CoreNegV (-w) D t =
      a + b * w + c * w ^ 2 - d * w ^ 3 - e * w ^ 4 := fun w => by
    unfold step1CoreNegV; dsimp [a, b, c, d, e]; ring
  have hrew : t - (x + y) = -u := by dsimp [u]; ring
  rw [hrew, hf_eq u]
  set r := Real.sqrt (D - 1)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
  have hxy_ge : 2 * r ≤ x + y := by
    have : (x + y) ^ 2 ≥ 4 * (D - 1) := by dsimp [D]; nlinarith [sq_nonneg (x - y)]
    nlinarith [hr_sq]
  set rt := Real.sqrt (t ^ 2 / 4 + 1)
  set xhi := (t / 2 + rt) / 2
  have hrt_pos : 0 < rt := Real.sqrt_pos.mpr (by positivity)
  have hrt_sq : rt ^ 2 = t ^ 2 / 4 + 1 := Real.sq_sqrt (by positivity)
  have hxhi_ge : 1 / 2 ≤ xhi := by
    have : 1 ≤ rt := by nlinarith only [hrt_sq, hrt_pos, sq_nonneg t]
    dsimp [xhi]; linarith only [this, ht0]
  have hxhi_pos : 0 < xhi := by linarith only [hxhi_ge]
  have hxhi_ne : xhi ≠ 0 := ne_of_gt hxhi_pos
  have hq4_xhi : 1 / 4 + t / 2 * xhi - xhi ^ 2 = 0 := by
    have h1 : 1 / 4 + t / 2 * ((t / 2 + rt) / 2) - ((t / 2 + rt) / 2) ^ 2 =
        (t ^ 2 / 4 + 1 - rt ^ 2) / 4 := by ring
    dsimp [xhi]; rw [h1, hrt_sq]; ring
  have ht_xhi : t = 2 * xhi - 1 / (2 * xhi) := by
    field_simp [hxhi_ne]; linarith only [hq4_xhi]
  have hxhi_le : xhi ≤ 97 / 100 := by
    have h1 : (2 * xhi - 1 / (2 * xhi)) ^ 2 ≤ 2 := by rw [← ht_xhi]; exact ht2
    have h2 : 16 * xhi ^ 4 - 16 * xhi ^ 2 + 1 ≤ 0 := by
      have heq : (2 * xhi) ^ 2 * ((2 * xhi - 1 / (2 * xhi)) ^ 2 - 2) =
          16 * xhi ^ 4 - 16 * xhi ^ 2 + 1 := by field_simp [hxhi_ne]; ring
      have hmul := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (2 * xhi))
        (by linarith only [h1] : (2 * xhi - 1 / (2 * xhi)) ^ 2 - 2 ≤ 0)
      linarith only [heq, hmul]
    by_contra hgt; push Not at hgt
    have hid : 16 * xhi ^ 4 - 16 * xhi ^ 2 + 1 = 16 * (xhi ^ 2 - 1 / 2) ^ 2 - 3 := by ring
    have hsq : (97 / 100 : ℝ) ^ 2 < xhi ^ 2 := by nlinarith only [hgt]
    nlinarith only [h2, hid, hsq]
  have htxhi : t / 2 ≤ xhi := by
    have : t / 2 ≤ rt := by nlinarith only [hrt_sq, hrt_pos, ht0]
    dsimp [xhi]; linarith only [this]
  have hx_le : x ≤ xhi := by
    by_contra hgt; push Not at hgt
    have hid : (1 / 4 + t / 2 * x - x ^ 2) - (1 / 4 + t / 2 * xhi - xhi ^ 2) =
        (xhi - x) * (x + xhi - t / 2) := by ring
    have hprod : (xhi - x) * (x + xhi - t / 2) < 0 :=
      mul_neg_of_neg_of_pos (by linarith only [hgt]) (by linarith only [hgt, htxhi, hxhi_pos])
    linarith only [hx, hq4_xhi, hid, hprod]
  have hy_le : y ≤ xhi := by
    by_contra hgt; push Not at hgt
    have hid : (1 / 4 + t / 2 * y - y ^ 2) - (1 / 4 + t / 2 * xhi - xhi ^ 2) =
        (xhi - y) * (y + xhi - t / 2) := by ring
    have hprod : (xhi - y) * (y + xhi - t / 2) < 0 :=
      mul_neg_of_neg_of_pos (by linarith only [hgt]) (by linarith only [hgt, htxhi, hxhi_pos])
    linarith only [hy, hq4_xhi, hid, hprod]
  set u_lo := max 0 (2 * r - t)
  set u_hi := xhi + (D - 1) / xhi - t
  have hu_lo_nn : 0 ≤ u_lo := le_max_left _ _
  have hu_ge_lo : u_lo ≤ u := max_le hu0 (by dsimp [u]; linarith)
  have hu_le_hi : u ≤ u_hi := by
    have hprod : 0 ≤ (xhi - x) * (xhi - y) :=
      mul_nonneg (by linarith only [hx_le]) (by linarith only [hy_le])
    have hsum : xhi * (x + y) ≤ xhi ^ 2 + (D - 1) := by dsimp [D]; nlinarith only [hprod]
    have hdiv : x + y ≤ xhi + (D - 1) / xhi := by
      have : xhi * (xhi + (D - 1) / xhi) = xhi ^ 2 + (D - 1) := by field_simp [hxhi_ne]
      nlinarith only [hsum, this, hxhi_pos]
    dsimp [u, u_hi]; linarith only [hdiv]
  have hb_nn : 0 ≤ b := by dsimp [b]; positivity
  have hd_nn : 0 ≤ d := by dsimp [d]; positivity
  have he_nn : 0 ≤ e := by dsimp [e]; positivity
  have huni :=
    quartic_lin_unimodal_nonneg (a := a) (c := c) hb_nn hd_nn he_nn hu_lo_nn hu_ge_lo hu_le_hi
  -- Endpoint 1 (`u = u_lo`): either `v = 0` or diagonal `x = y = r`!
  have h_end_lo : 0 ≤ a + b * u_lo + c * u_lo ^ 2 - d * u_lo ^ 3 - e * u_lo ^ 4 := by
    rcases le_or_gt (2 * r - t) 0 with hr_le | hr_gt
    · have hulo : u_lo = 0 := max_eq_left hr_le
      rw [hulo]; simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0),
        zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 4 ≠ 0), add_zero, sub_zero]
      have hD_le : D ≤ 1 + t ^ 2 / 4 := by nlinarith only [hr_sq, hr_le, hr0, ht0]
      suffices h65 : 0 ≤ 7 + 16 * t - (29 / 2 : ℝ) * t ^ 2 by
        dsimp [a]; exact mul_nonneg (pow_nonneg hD_pos.le 3) (by linarith only [hD_le, h65])
      rcases le_or_gt ((29 / 2 : ℝ) * t ^ 2) 7 with hsm | hbg
      · linarith only [hsm, ht0]
      · have hsq : ((29 / 2 : ℝ) * t ^ 2 - 7) ^ 2 ≤ (16 * t) ^ 2 := by
          have hid : (16 * t) ^ 2 - ((29 / 2 : ℝ) * t ^ 2 - 7) ^ 2 =
              (2 - t ^ 2) * ((841 / 4 : ℝ) * t ^ 2 - 77 / 2) + 28 := by ring
          have h1 : 0 ≤ (841 / 4 : ℝ) * t ^ 2 - 77 / 2 := by linarith only [hbg]
          nlinarith only [hid, ht2, h1]
        nlinarith only [hsq, hbg, ht0]
    · have hulo : u_lo = 2 * r - t := max_eq_right hr_gt.le
      rw [hulo]
      set w := 2 * r - t
      have hw0 : 0 ≤ w := hr_gt.le
      have hr_le : r ≤ xhi := by
        have h1 : r ^ 2 ≤ xhi ^ 2 := by
          rw [hr_sq]; dsimp [D]; nlinarith only [hx0, hy0, hx_le, hy_le]
        nlinarith only [h1, hr0, hxhi_pos]
      have hq4r : 0 ≤ 1 / 4 + t / 2 * r - r ^ 2 := by
        have hid : 1 / 4 + t / 2 * r - r ^ 2 =
            (1 / 4 + t / 2 * xhi - xhi ^ 2) + (xhi - r) * (r + xhi - t / 2) := by ring
        rw [hid, hq4_xhi, zero_add]
        exact mul_nonneg (by linarith only [hr_le]) (by linarith only [hr0, htxhi])
      have hrw_le : r * w ≤ 1 / 2 := by
        have : 1 / 4 + t / 2 * r - r ^ 2 = 1 / 4 - r * w / 2 := by dsimp [w]; ring
        linarith
      have hD_r : D = 1 + r ^ 2 := by linarith [hr_sq]
      have ht_rw : t = 2 * r - w := by dsimp [w]; ring
      have hid_diag : a + b * w + c * w ^ 2 - d * w ^ 3 - e * w ^ 4 =
          r ^ 2 * (3 * r ^ 2 + 10) * w ^ 4 +
          12 * (r ^ 2 + 1) * (2 * r ^ 2 + 5) * w ^ 2 * (1 / 2 - r * w) +
          (-(r ^ 2 + 1) ^ 3 * (58 * r ^ 2 - 32 * r - 7) +
           16 * (4 * r - 1) * (r ^ 2 + 1) ^ 3 * w +
           2 * (r ^ 2 + 1) * (6 * r ^ 4 + 19 * r ^ 2 + 4) * w ^ 2) := by
        dsimp [a, b, c, d, e]; rw [hD_r, ht_rw]; ring
      rw [hid_diag]
      have hterm1 : 0 ≤ r ^ 2 * (3 * r ^ 2 + 10) * w ^ 4 := by positivity
      have hterm2 : 0 ≤ 12 * (r ^ 2 + 1) * (2 * r ^ 2 + 5) * w ^ 2 * (1 / 2 - r * w) := by
        have : 0 ≤ 1 / 2 - r * w := by linarith
        positivity
      suffices hq_diag : 0 ≤ -(r ^ 2 + 1) ^ 3 * (58 * r ^ 2 - 32 * r - 7) +
          16 * (4 * r - 1) * (r ^ 2 + 1) ^ 3 * w +
          2 * (r ^ 2 + 1) * (6 * r ^ 4 + 19 * r ^ 2 + 4) * w ^ 2 by linarith
      rcases le_or_gt r (1 / 4) with hr4 | hr4
      · have hw_le2r : w ≤ 2 * r := by dsimp [w]; linarith only [ht0]
        have h1 : 0 ≤ -(58 * r ^ 2 - 32 * r - 7) + 16 * (4 * r - 1) * w := by
          have hm : (4 * r - 1) * (2 * r) ≤ (4 * r - 1) * w :=
            mul_le_mul_of_nonpos_left hw_le2r (by linarith only [hr4])
          nlinarith only [hm, sq_nonneg r]
        have h2 : 0 ≤ (r ^ 2 + 1) ^ 3 * (-(58 * r ^ 2 - 32 * r - 7) + 16 * (4 * r - 1) * w) :=
          mul_nonneg (by positivity) h1
        have h3 : 0 ≤ 2 * (r ^ 2 + 1) * (6 * r ^ 4 + 19 * r ^ 2 + 4) * w ^ 2 := by positivity
        linarith only [h2, h3]
      · rcases le_or_gt r (17 / 24) with hr17 | hr17
        · have h1 : 0 ≤ -(58 * r ^ 2 - 32 * r - 7) := by nlinarith only [hr0, hr17]
          have h2 : 0 ≤ 16 * (4 * r - 1) * (r ^ 2 + 1) ^ 3 * w := by
            have : 0 ≤ 4 * r - 1 := by linarith only [hr4]
            positivity
          have h3 : 0 ≤ 2 * (r ^ 2 + 1) * (6 * r ^ 4 + 19 * r ^ 2 + 4) * w ^ 2 := by positivity
          have h0 : 0 ≤ (r ^ 2 + 1) ^ 3 * (-(58 * r ^ 2 - 32 * r - 7)) :=
            mul_nonneg (by positivity) h1
          linarith only [h0, h2, h3]
        · have ht17 : t ≤ 17 / 12 := by nlinarith only [ht0, ht2]
          have hw_ge : 2 * r - 17 / 12 ≤ w := by dsimp [w]; linarith only [ht17]
          set w0 := 2 * r - 17 / 12
          have hw0_nn : 0 ≤ w0 := by dsimp [w0]; linarith only [hr17]
          have hmono : -(r ^ 2 + 1) ^ 3 * (58 * r ^ 2 - 32 * r - 7) +
              16 * (4 * r - 1) * (r ^ 2 + 1) ^ 3 * w0 +
              2 * (r ^ 2 + 1) * (6 * r ^ 4 + 19 * r ^ 2 + 4) * w0 ^ 2 ≤
              -(r ^ 2 + 1) ^ 3 * (58 * r ^ 2 - 32 * r - 7) +
              16 * (4 * r - 1) * (r ^ 2 + 1) ^ 3 * w +
              2 * (r ^ 2 + 1) * (6 * r ^ 4 + 19 * r ^ 2 + 4) * w ^ 2 := by
            have h1 : 0 ≤ 16 * (4 * r - 1) * (r ^ 2 + 1) ^ 3 := by
              have : 0 ≤ 4 * r - 1 := by linarith only [hr4]
              positivity
            have h2 : 0 ≤ 2 * (r ^ 2 + 1) * (6 * r ^ 4 + 19 * r ^ 2 + 4) := by positivity
            have hsq : w0 ^ 2 ≤ w ^ 2 := by nlinarith only [hw0_nn, hw_ge]
            nlinarith only [h1, h2, hw_ge, hsq]
          set q := r - 17 / 24
          have hq0 : 0 ≤ q := by dsimp [q]; linarith only [hr17]
          have hpos_val : 0 ≤ -(r ^ 2 + 1) ^ 3 * (58 * r ^ 2 - 32 * r - 7) +
              16 * (4 * r - 1) * (r ^ 2 + 1) ^ 3 * w0 +
              2 * (r ^ 2 + 1) * (6 * r ^ 4 + 19 * r ^ 2 + 4) * w0 ^ 2 := by
            have hid : -(r ^ 2 + 1) ^ 3 * (58 * r ^ 2 - 32 * r - 7) +
                16 * (4 * r - 1) * (r ^ 2 + 1) ^ 3 * w0 +
                2 * (r ^ 2 + 1) * (6 * r ^ 4 + 19 * r ^ 2 + 4) * w0 ^ 2 =
                105495983875 / 55037657088 + (3268995025 / 95551488 : ℝ) * q +
                (12140229155 / 23887872 : ℝ) * q ^ 2 + (701935151 / 497664 : ℝ) * q ^ 3 +
                (61170479 / 27648 : ℝ) * q ^ 4 + (1807729 / 864 : ℝ) * q ^ 5 +
                (96103 / 72 : ℝ) * q ^ 6 + 510 * q ^ 7 + 118 * q ^ 8 := by
              dsimp [w0, q]; ring
            rw [hid]; positivity
          linarith only [hmono, hpos_val]
  -- Endpoint 2 (`u = u_hi`): boundary `q₄(xhi) = 0`, parameterized by `s = xhi * u_hi ≥ 0`!
  have h_end_hi : 0 ≤ a + b * u_hi + c * u_hi ^ 2 - d * u_hi ^ 3 - e * u_hi ^ 4 := by
    set s := xhi * u_hi
    have hs0 : 0 ≤ s := mul_nonneg hxhi_pos.le (le_trans hu0 hu_le_hi)
    have h2xt : 2 * xhi * t = 4 * xhi ^ 2 - 1 := by linarith only [hq4_xhi]
    have hD_s : D = 1 / 2 + xhi ^ 2 + s := by
      have h1 : s = xhi ^ 2 + (D - 1) - xhi * t := by dsimp [s, u_hi]; field_simp [hxhi_ne]
      linarith only [h1, h2xt]
    have h2xu : 2 * xhi * u_hi = 2 * s := by dsimp [s]; ring
    have hs_le : s ≤ 1 / 2 := by
      have hD_le : D - 1 ≤ xhi ^ 2 := by dsimp [D]; nlinarith only [hx0, hy0, hx_le, hy_le]
      linarith only [hD_s, hD_le]
    exact step1_case1C_vneg_hi hxhi_ge hxhi_le hs0 hs_le hD_s h2xt h2xu
  exact le_trans (le_min h_end_lo h_end_hi) huni

/-- **Step 1 Zero-SOS Chalkboard Main Theorem (`u11_step1_kernel_chalkboard`):**
With the **1-term degree-4 pure-integer gauge** `g(y) = -4 t y³`, for ALL `0 ≤ t`, `t² ≤ 2`,
and ALL `x, y` with `0 ≤ 1/4 + (t/2) x - x²`, `0 ≤ 1/4 + (t/2) y - y²`, we have:
  `-(3/2)(x⁴ + y⁴) + x² y² (9 Q₂ - 5 t Q₃ + (7/2) Q₄ + 2 Δ_I) + x (-4 t y³) + y (-4 t x³)`
  `  ≤ -(1/2) x² y²`
with **ZERO SOS squares**! -/
theorem u11_step1_kernel_chalkboard {t x y : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 1 / 4 + t / 2 * x - x ^ 2) (hy : 0 ≤ 1 / 4 + t / 2 * y - y ^ 2) :
    -(3 / 2 : ℝ) * (x ^ 4 + y ^ 4) +
      x ^ 2 * y ^ 2 * (9 * kernQ2 t x y - 5 * t * kernQ3 t x y +
        (7 / 2 : ℝ) * kernQ4 t x y + 2 * deltaI t x y) +
      x * (-4 * t * y ^ 3) + y * (-4 * t * x ^ 3) ≤ -(1 / 2 : ℝ) * x ^ 2 * y ^ 2 := by
  have hD_pos : 0 < 1 + x * y := by
    have := mergeD_ge_three_fourths_of_q4 hx hy; unfold mergeD at this; linarith
  have hsame : ∀ a b : ℝ, 0 ≤ a * b →
      0 ≤ 2 * (1 + a * b) ^ 3 * (5 / 2 + 8 * t) + step1CoreNegV (t - (a + b)) (1 + a * b) t →
      0 < 1 + a * b →
      -(3 / 2 : ℝ) * (a ^ 4 + b ^ 4) +
        a ^ 2 * b ^ 2 * (9 * kernQ2 t a b - 5 * t * kernQ3 t a b +
          (7 / 2 : ℝ) * kernQ4 t a b + 2 * deltaI t a b) +
        a * (-4 * t * b ^ 3) + b * (-4 * t * a ^ 3) ≤ -(1 / 2 : ℝ) * a ^ 2 * b ^ 2 := by
    intro a b hab hRs hDa
    have hcore : 9 * kernQ2 t a b - 5 * t * kernQ3 t a b +
        (7 / 2 : ℝ) * kernQ4 t a b + 2 * deltaI t a b ≤ 5 / 2 + 8 * t := by
      have heq := step1CoreNegV_eq (t := t) (x := a) (y := b) (ne_of_gt hDa)
      have h2D3 : 0 < 2 * (1 + a * b) ^ 3 := by positivity
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hcore (show 0 ≤ a ^ 2 * b ^ 2 by positivity)
    have hamgm : -(3 / 2 : ℝ) * (a ^ 4 + b ^ 4) + a * (-4 * t * b ^ 3) + b * (-4 * t * a ^ 3) +
        (3 + 8 * t) * a ^ 2 * b ^ 2 =
        -(3 / 2 : ℝ) * (a ^ 2 - b ^ 2) ^ 2 - 4 * t * (a * b) * (a - b) ^ 2 := by ring
    have hle : -(3 / 2 : ℝ) * (a ^ 4 + b ^ 4) + a * (-4 * t * b ^ 3) + b * (-4 * t * a ^ 3) ≤
        -(3 + 8 * t) * a ^ 2 * b ^ 2 := by
      have t1 : 0 ≤ (3 / 2 : ℝ) * (a ^ 2 - b ^ 2) ^ 2 := by positivity
      have t2 : 0 ≤ 4 * t * (a * b) * (a - b) ^ 2 := by positivity
      linarith
    linarith
  rcases le_or_gt 0 x with hx0 | hx0 <;> rcases le_or_gt 0 y with hy0 | hy0
  · apply hsame x y (mul_nonneg hx0 hy0) _ hD_pos
    rcases le_or_gt 0 (t - (x + y)) with hv0 | hv0
    · exact step1_case1C_vpos ht0 ht2 hx0 hy0 hv0
    · exact step1_case1C_vneg ht0 ht2 hx hy hx0 hy0 hv0.le
  · have hsym := step1_case1A_opposite ht0 ht2 hy hx hy0.le hx0
    have hQ2 : kernQ2 t y x = kernQ2 t x y := by unfold kernQ2; ring
    have hQ3 : kernQ3 t y x = kernQ3 t x y := by unfold kernQ3; ring
    have hQ4 : kernQ4 t y x = kernQ4 t x y := by unfold kernQ4; ring
    have hdI : deltaI t y x = deltaI t x y := by unfold deltaI; rw [hQ2]; ring
    rw [hQ2, hQ3, hQ4, hdI] at hsym
    linarith
  · exact step1_case1A_opposite ht0 ht2 hx hy hx0.le hy0
  · apply hsame x y (mul_pos_of_neg_of_neg hx0 hy0).le _ hD_pos
    exact step1_case1B_neg_quad ht0 ht2 hx hy hx0.le hy0.le


/-! ### Part VII: Zero-SOS Resonant `(1 + √4) = 3` Contraction Engine & Flagships (`DTreeModel`) -/

/-- Exact `d = 4` skewness-annihilating cubic coefficient `h₃*(4) = -12 t` (pure integer!). -/
noncomputable def h3StarQuad (p q : ℝ) : ℝ := -12 * statT p q

/-- U11 exact `(1 + √4) = 3` resonant integer potential `H₁₁(x) = 3 * (6 x² - 4 t x³ + 4 x⁴)`. -/
noncomputable def resonantH11 (p q x : ℝ) : ℝ :=
  18 * x ^ 2 + h3StarQuad p q * x ^ 3 + 12 * x ^ 4

/-- **Core Zero-SOS Chalkboard Resonant Shifted-RG Engine (`0` SOS Squares, `g(y) = -4 t y³`):**
Combines exact multiplicative telescoping (`midM2_ge_edgeM2`), free `2 Δ_I(μ)` slack
(`edgeM2_d4_le_quarter`), zero-SOS Step-2 calculus proof (`u11_step2_p3_chalkboard`), and zero-SOS
Step-1 chalkboard proof (`u11_step1_kernel_chalkboard`) to prove `¬ EstimableD 4 p q` across
`q ≤ p`, `p² - 4 p q + q² ≤ 0`. -/
theorem not_estimableD_of_shifted_rg_chalkboard_d4 {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hKS : (4 : ℝ) * (1 - p - q) ^ 2 = 1)
    (hqp : q ≤ p) (hsliver : p ^ 2 - 4 * p * q + q ^ 2 ≤ 0) :
    ¬ EstimableD 4 p q := by
  intro ⟨ε, hε_pos, hε_est⟩
  set t := statT p q
  have ht0 : 0 ≤ t := statT_nonneg hp0 hq0 hqp
  have ht2 : t ^ 2 ≤ 2 := statT_sq_le_two hp0 hq0 hsliver
  have ht_le : t ≤ 3 / 2 := by nlinarith
  have hu_pos : 0 < statU p q := statU_pos hp0 hq0
  set M := edgeM2 4 p q
  set M3 := edgeM3 4 p q
  set M4 := edgeM4 4 p q
  set Φ := edgePhiX 4 p q (resonantH11 p q)
  set Ψ : ℕ → ℝ := fun n => M n * Real.exp (Φ n)
  set m₀ := ε ^ 2 / statU p q
  have hm₀_pos : 0 < m₀ := div_pos (sq_pos_of_pos hε_pos) hu_pos
  have hM_ge : ∀ n : ℕ, m₀ ≤ M n := fun n => by
    have htv := tvDistD4_sq_le_edgeM2 hp0 hq0 hpq hKS n
    have hεn := hε_est n
    have hsq : ε ^ 2 ≤ tvDistD 4 p q n ^ 2 := by nlinarith
    rw [div_le_iff₀ hu_pos]; linarith
  set B_H : ℝ := 48
  have hΦ_abs : ∀ n : ℕ, |Φ n| ≤ B_H := fun n => by
    have hpt : ∀ s : DTree 4 n, |resonantH11 p q (edgeX 4 p q n s)| ≤ B_H := fun s => by
      have hx_abs := abs_le_one_of_q4 ht0 ht2 (edgeX_support_q4 hp0 hq0 hpq hKS n s)
      set x := edgeX 4 p q n s
      have hx2 : |x ^ 2| ≤ 1 := by rw [abs_pow]; nlinarith [abs_nonneg x]
      have hx3 : |x ^ 3| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx_abs (n := 3)
      have hx4 : |x ^ 4| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx_abs (n := 4)
      unfold resonantH11 h3StarQuad
      have htri : |18 * x ^ 2 + -12 * t * x ^ 3 + 12 * x ^ 4| ≤
          |18 * x ^ 2| + |-12 * t * x ^ 3| + |12 * x ^ 4| := by
        linarith [abs_add_le (18 * x ^ 2 + -12 * t * x ^ 3) (12 * x ^ 4),
          abs_add_le (18 * x ^ 2) (-12 * t * x ^ 3)]
      have h1 : |18 * x ^ 2| ≤ 18 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
      have h2 : |-12 * t * x ^ 3| ≤ 18 := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num), abs_of_nonneg ht0]
        nlinarith [abs_nonneg (x ^ 3)]
      have h3 : |12 * x ^ 4| ≤ 12 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
      dsimp [B_H]; linarith
    calc |Φ n| = |∑ s : DTree 4 n, edgeMu 4 p q n s * resonantH11 p q (edgeX 4 p q n s)| := rfl
      _ ≤ ∑ s : DTree 4 n, |edgeMu 4 p q n s * resonantH11 p q (edgeX 4 p q n s)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s : DTree 4 n, edgeMu 4 p q n s * B_H := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [abs_mul, abs_of_pos (edgeMu_pos (d := 4) hp0 hq0 hpq n s)]
          exact mul_le_mul_of_nonneg_left (hpt s) (edgeMu_pos (d := 4) hp0 hq0 hpq n s).le
      _ = B_H := by rw [← Finset.sum_mul, sum_edgeMu (d := 4) hp0 hq0 n, one_mul]
  set γ := (1 / 2 : ℝ) * m₀ ^ 2
  have hγ_pos : 0 < γ := by positivity
  have hstep : ∀ n : ℕ, Ψ (n + 1) ≤ Real.exp (-γ) * Ψ n := fun n => by
    have hMn_pos : 0 < M n := lt_of_lt_of_le hm₀_pos (hM_ge n)
    have hMn_le : M n ≤ 1 / 4 := edgeM2_d4_le_quarter hp0 hq0 hpq hKS n
    set μ := edgeMu 4 p q n
    set x := edgeX 4 p q n
    set μt : DTree 4 n × DTree 4 n → ℝ := fun p' => midMu p q n p'.1 p'.2
    set xt : DTree 4 n × DTree 4 n → ℝ := fun p' => midX p q n p'.1 p'.2
    have hμ_pos : ∀ s, 0 < μ s := edgeMu_pos (d := 4) hp0 hq0 hpq n
    have hμ1 : ∑ s, μ s = 1 := sum_edgeMu (d := 4) hp0 hq0 n
    have hμ0 : ∑ s, μ s * x s = 0 := sum_edgeMu_mul_edgeX (d := 4) hp0 hq0 hpq n
    have hμt1 : ∑ p', μt p' = 1 := by
      rw [Fintype.sum_prod_type]; exact sum_midMu hp0 hq0 hpq n
    have hμt0 : ∑ p', μt p' * xt p' = 0 := by
      rw [Fintype.sum_prod_type]; exact sum_midMu_mul_midX hp0 hq0 hpq hKS n
    have hμt_pos : ∀ p', 0 < μt p' := fun p' => by
      dsimp [μt]; unfold midMu
      have hD := mergeD_ge_three_fourths_of_q4 (edgeX_support_q4 hp0 hq0 hpq hKS n p'.1)
        (edgeX_support_q4 hp0 hq0 hpq hKS n p'.2)
      exact mul_pos (mul_pos (hμ_pos p'.1) (hμ_pos p'.2)) (by linarith only [hD])
    have hD1_ne : ∀ a b : DTree 4 n, 1 + x a * x b ≠ 0 := fun a b => by
      have hD := mergeD_ge_three_fourths_of_q4 (edgeX_support_q4 hp0 hq0 hpq hKS n a)
        (edgeX_support_q4 hp0 hq0 hpq hKS n b)
      unfold mergeD at hD; linarith only [hD]
    have hD2_ne : ∀ p1 p2 : DTree 4 n × DTree 4 n, 1 + xt p1 * xt p2 ≠ 0 := fun p1 p2 => by
      have hD := mergeD_ge_one_fourth_of_u11
        (midX_support_nonneg_u11 hp0 hq0 hpq hKS hqp n p1.1 p1.2)
        (midX_support_nonneg_u11 hp0 hq0 hpq hKS hqp n p2.1 p2.2)
      unfold mergeD at hD; linarith only [hD]
    set D1_2 := ∑ a, ∑ b, μ a * μ b * (x a ^ 2 * x b ^ 2 * kernQ2 t (x a) (x b))
    set D1_3 := ∑ a, ∑ b, μ a * μ b * (x a ^ 2 * x b ^ 2 * kernQ3 t (x a) (x b))
    set D1_4 := ∑ a, ∑ b, μ a * μ b * (x a ^ 2 * x b ^ 2 * kernQ4 t (x a) (x b))
    set ΔI := ∑ a, ∑ b, μ a * μ b * (x a ^ 2 * x b ^ 2 * deltaI t (x a) (x b))
    set D2_2 := ∑ p1, ∑ p2, μt p1 * μt p2 * (xt p1 ^ 2 * xt p2 ^ 2 * kernQ2 t (xt p1) (xt p2))
    set D2_3 := ∑ p1, ∑ p2, μt p1 * μt p2 * (xt p1 ^ 2 * xt p2 ^ 2 * kernQ3 t (xt p1) (xt p2))
    set D2_4 := ∑ p1, ∑ p2, μt p1 * μt p2 * (xt p1 ^ 2 * xt p2 ^ 2 * kernQ4 t (xt p1) (xt p2))
    set Mt2 := ∑ p', μt p' * xt p' ^ 2
    set Mt3 := ∑ p', μt p' * xt p' ^ 3
    set Mt4 := ∑ p', μt p' * xt p' ^ 4
    have hMt2_pos : 0 < Mt2 := by
      have hdpi := midM2_ge_edgeM2 hp0 hq0 hpq hKS n
      have hMt : Mt2 = midPhiX p q (fun y => y ^ 2) n := by
        dsimp [Mt2, μt, xt]; rw [Fintype.sum_prod_type]; rfl
      linarith
    have hMt2_eq : Mt2 = 2 * M n + D1_2 := by
      have h := merge2_defect_k2 t μ x μ x hμ1 hμ0 hμ1 hμ0 hD1_ne
      have hMt : Mt2 = ∑ a, ∑ b, μ a * μ b * mergeD (x a) (x b) * mergeX t (x a) (x b) ^ 2 := by
        dsimp [Mt2, μt, xt]; rw [Fintype.sum_prod_type]; rfl
      have hM_eq : ∑ a, μ a * x a ^ 2 = M n := rfl
      rw [hM_eq] at h; linarith only [h, hMt]
    have hMt3_eq : Mt3 = 2 * M3 n + D1_3 := by
      have h := merge2_defect_k3 t μ x μ x hμ1 hμ0 hμ1 hμ0 hD1_ne
      have hMt : Mt3 = ∑ a, ∑ b, μ a * μ b * mergeD (x a) (x b) * mergeX t (x a) (x b) ^ 3 := by
        dsimp [Mt3, μt, xt]; rw [Fintype.sum_prod_type]; rfl
      have hM_eq : ∑ a, μ a * x a ^ 3 = M3 n := rfl
      rw [hM_eq] at h; linarith only [h, hMt]
    have hMt4_eq : Mt4 = 2 * M4 n + D1_4 := by
      have h := merge2_defect_k4 t μ x μ x hμ1 hμ0 hμ1 hμ0 hD1_ne
      have hMt : Mt4 = ∑ a, ∑ b, μ a * μ b * mergeD (x a) (x b) * mergeX t (x a) (x b) ^ 4 := by
        dsimp [Mt4, μt, xt]; rw [Fintype.sum_prod_type]; rfl
      have hM_eq : ∑ a, μ a * x a ^ 4 = M4 n := rfl
      rw [hM_eq] at h; linarith only [h, hMt]
    have hM2_mid : M (n + 1) = (1 / 2 : ℝ) * Mt2 + (1 / 4 : ℝ) * D2_2 := by
      have h2 := merge2_defect_k2 t μt xt μt xt hμt1 hμt0 hμt1 hμt0 hD2_ne
      have hnext : M (n + 1) = (1 / 4 : ℝ) *
          ∑ p1, ∑ p2, μt p1 * μt p2 * mergeD (xt p1) (xt p2) * mergeX t (xt p1) (xt p2) ^ 2 := by
        dsimp [M]; unfold edgeM2 edgePhiX
        rw [sum_dTree4_succ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p2 _ => ?_
        rw [edgeMu_succ_eq_bal2x2 hp0 hq0 hpq n p1.1 p1.2 p2.1 p2.2,
          edgeX_succ_eq_bal2x2 hp0 hq0 hpq hKS n p1.1 p1.2 p2.1 p2.2]
        dsimp [μt, xt]; ring
      linarith only [hnext, h2]
    have hM2_succ : M (n + 1) - M n = (1 / 2 : ℝ) * D1_2 + (1 / 4 : ℝ) * D2_2 := by
      linarith only [hM2_mid, hMt2_eq]
    have hM3_succ : M3 (n + 1) - M3 n =
        -(1 / 2 : ℝ) * M3 n + (1 / 4 : ℝ) * D1_3 + (1 / 8 : ℝ) * D2_3 := by
      have h3m := merge2_defect_k3 t μt xt μt xt hμt1 hμt0 hμt1 hμt0 hD2_ne
      have hnext : M3 (n + 1) = (1 / 8 : ℝ) *
          ∑ p1, ∑ p2, μt p1 * μt p2 * mergeD (xt p1) (xt p2) * mergeX t (xt p1) (xt p2) ^ 3 := by
        dsimp [M3]; unfold edgeM3 edgePhiX
        rw [sum_dTree4_succ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p2 _ => ?_
        rw [edgeMu_succ_eq_bal2x2 hp0 hq0 hpq n p1.1 p1.2 p2.1 p2.2,
          edgeX_succ_eq_bal2x2 hp0 hq0 hpq hKS n p1.1 p1.2 p2.1 p2.2]
        dsimp [μt, xt]; ring
      linarith only [hnext, h3m, hMt3_eq]
    have hM4_succ : M4 (n + 1) - M4 n =
        -(3 / 4 : ℝ) * M4 n + (1 / 8 : ℝ) * D1_4 + (1 / 16 : ℝ) * D2_4 := by
      have h4m := merge2_defect_k4 t μt xt μt xt hμt1 hμt0 hμt1 hμt0 hD2_ne
      have hnext : M4 (n + 1) = (1 / 16 : ℝ) *
          ∑ p1, ∑ p2, μt p1 * μt p2 * mergeD (xt p1) (xt p2) * mergeX t (xt p1) (xt p2) ^ 4 := by
        dsimp [M4]; unfold edgeM4 edgePhiX
        rw [sum_dTree4_succ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p2 _ => ?_
        rw [edgeMu_succ_eq_bal2x2 hp0 hq0 hpq n p1.1 p1.2 p2.1 p2.2,
          edgeX_succ_eq_bal2x2 hp0 hq0 hpq hKS n p1.1 p1.2 p2.1 p2.2]
        dsimp [μt, xt]; ring
      linarith only [hnext, h4m, hMt4_eq]
    have hD1_2_eq : D1_2 = (-4 * t * M3 n + 4 * M4 n) * M n + ΔI := by
      have hlin : ∑ a, ∑ b, μ a * μ b *
          (x a ^ 2 * x b ^ 2 * (-2 * t * (x a + x b) + 2 * (x a ^ 2 + x b ^ 2))) =
          (-4 * t * M3 n + 4 * M4 n) * M n := by
        have hs : ∀ a b : DTree 4 n,
            μ a * μ b * (x a ^ 2 * x b ^ 2 *
              (-2 * t * (x a + x b) + 2 * (x a ^ 2 + x b ^ 2))) =
            (-2 * t) * ((μ a * x a ^ 3) * (μ b * x b ^ 2)) +
            (-2 * t) * ((μ a * x a ^ 2) * (μ b * x b ^ 3)) +
            2 * ((μ a * x a ^ 4) * (μ b * x b ^ 2)) +
            2 * ((μ a * x a ^ 2) * (μ b * x b ^ 4)) := fun _ _ => by ring
        simp_rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        change (-2 * t) * (M3 n * M n) + (-2 * t) * (M n * M3 n) +
          2 * (M4 n * M n) + 2 * (M n * M4 n) = _; ring
      rw [← hlin]; dsimp [D1_2, ΔI]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      unfold deltaI; ring
    have hΔI_nonpos : ΔI ≤ 0 := by
      refine Finset.sum_nonpos fun a _ => Finset.sum_nonpos fun b _ => ?_
      have hwt : 0 ≤ μ a * μ b * (x a ^ 2 * x b ^ 2) := by
        have := mul_pos (hμ_pos a) (hμ_pos b); positivity
      have hD := mergeD_ge_three_fourths_of_q4
        (edgeX_support_q4 hp0 hq0 hpq hKS n a) (edgeX_support_q4 hp0 hq0 hpq hKS n b)
      have hdi := deltaI_le_zero ht2 (by unfold mergeD at hD; linarith only [hD])
        (pre_quad_of_q4 ht0 ht2 (edgeX_support_q4 hp0 hq0 hpq hKS n a))
        (pre_quad_of_q4 ht0 ht2 (edgeX_support_q4 hp0 hq0 hpq hKS n b))
      have hmul := mul_nonpos_of_nonneg_of_nonpos hwt hdi
      linarith only [hmul]
    have hR1_le : D1_2 / (2 * M n) ≤ -2 * t * M3 n + 2 * M4 n + 2 * ΔI := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * M n), hD1_2_eq]
      have hmul : 4 * M n * ΔI ≥ ΔI := by nlinarith only [hMn_le, hΔI_nonpos]
      linarith only [hmul]
    have hD2_2_le : D2_2 ≤ (-4 * t * Mt3 + 4 * Mt4) * Mt2 := by
      calc D2_2 ≤ ∑ p1, ∑ p2, μt p1 * μt p2 *
              (xt p1 ^ 2 * xt p2 ^ 2 *
                (-2 * t * (xt p1 + xt p2) + 2 * (xt p1 ^ 2 + xt p2 ^ 2))) := by
            refine Finset.sum_le_sum fun p1 _ => Finset.sum_le_sum fun p2 _ => ?_
            have hwt : 0 ≤ μt p1 * μt p2 * (xt p1 ^ 2 * xt p2 ^ 2) := by
              have := mul_pos (hμt_pos p1) (hμt_pos p2); positivity
            have hm1 := midX_support_nonneg_u11 hp0 hq0 hpq hKS hqp n p1.1 p1.2
            have hm2 := midX_support_nonneg_u11 hp0 hq0 hpq hKS hqp n p2.1 p2.2
            have hD := mergeD_ge_one_fourth_of_u11 hm1 hm2
            have hI := ineq_I_merge2 (t := t) (x := xt p1) (y := xt p2) ht2
              (by unfold mergeD at hD; change 0 < 1 + midX p q n p1.1 p1.2 * midX p q n p2.1 p2.2;
                  linarith only [hD])
              (by change 0 ≤ 1 + statT p q * midX p q n p1.1 p1.2 - midX p q n p1.1 p1.2 ^ 2;
                  linarith only [hm1])
              (by change 0 ≤ 1 + statT p q * midX p q n p2.1 p2.2 - midX p q n p2.1 p2.2 ^ 2;
                  linarith only [hm2])
            have hmul := mul_le_mul_of_nonneg_left hI hwt
            linarith only [hmul]
        _ = (-4 * t * Mt3 + 4 * Mt4) * Mt2 := by
            have hs : ∀ p1 p2 : DTree 4 n × DTree 4 n,
                μt p1 * μt p2 * (xt p1 ^ 2 * xt p2 ^ 2 *
                  (-2 * t * (xt p1 + xt p2) + 2 * (xt p1 ^ 2 + xt p2 ^ 2))) =
                (-2 * t) * ((μt p1 * xt p1 ^ 3) * (μt p2 * xt p2 ^ 2)) +
                (-2 * t) * ((μt p1 * xt p1 ^ 2) * (μt p2 * xt p2 ^ 3)) +
                2 * ((μt p1 * xt p1 ^ 4) * (μt p2 * xt p2 ^ 2)) +
                2 * ((μt p1 * xt p1 ^ 2) * (μt p2 * xt p2 ^ 4)) := fun _ _ => by ring
            simp_rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
            change (-2 * t) * (Mt3 * Mt2) + (-2 * t) * (Mt2 * Mt3) +
              2 * (Mt4 * Mt2) + 2 * (Mt2 * Mt4) = _; ring
    have hR2_le : D2_2 / (2 * Mt2) ≤ -4 * t * M3 n + 4 * M4 n - 2 * t * D1_3 + 2 * D1_4 := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * Mt2)]
      have : (-4 * t * M3 n + 4 * M4 n - 2 * t * D1_3 + 2 * D1_4) * (2 * Mt2) =
          (-4 * t * Mt3 + 4 * Mt4) * Mt2 := by rw [hMt3_eq, hMt4_eq]; ring
      linarith only [hD2_2_le, this]
    have hΦ_diff : Φ (n + 1) - Φ n =
        6 * t * M3 n - 9 * M4 n +
        9 * D1_2 - 3 * t * D1_3 + (3 / 2 : ℝ) * D1_4 +
        ((18 / 4 : ℝ) * D2_2 - (3 / 2 : ℝ) * t * D2_3 + (12 / 16 : ℝ) * D2_4) := by
      have hlin : ∀ k, Φ k = 18 * M k - 12 * t * M3 k + 12 * M4 k := fun k => by
        dsimp [Φ, M, M3, M4]; unfold edgeM2 edgeM3 edgeM4 edgePhiX resonantH11 h3StarQuad
        have hs : ∀ s : DTree 4 k,
            edgeMu 4 p q k s * (18 * edgeX 4 p q k s ^ 2 + -12 * statT p q * edgeX 4 p q k s ^ 3 +
              12 * edgeX 4 p q k s ^ 4) =
            18 * (edgeMu 4 p q k s * edgeX 4 p q k s ^ 2) +
            (-12 * statT p q) * (edgeMu 4 p q k s * edgeX 4 p q k s ^ 3) +
            12 * (edgeMu 4 p q k s * edgeX 4 p q k s ^ 4) := fun _ => by ring
        simp_rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp [t]; ring
      rw [hlin (n + 1), hlin n]
      have hcomb : 18 * (M (n + 1) - M n) - 12 * t * (M3 (n + 1) - M3 n) +
          12 * (M4 (n + 1) - M4 n) =
          18 * M (n + 1) - 12 * t * M3 (n + 1) + 12 * M4 (n + 1) -
          (18 * M n - 12 * t * M3 n + 12 * M4 n) := by ring
      rw [← hcomb, hM2_succ, hM3_succ, hM4_succ]; ring
    -- Step 1 (`u11_step1_kernel_chalkboard` + 1-term gauge `-4 t y³`): `≤ -(1/2) M(n)²`!
    have hK1_le : -3 * M4 n + 9 * D1_2 - 5 * t * D1_3 + (7 / 2 : ℝ) * D1_4 + 2 * ΔI ≤
        -(1 / 2 : ℝ) * M n ^ 2 := by
      have hM4_sym : -3 * M4 n = ∑ a, ∑ b, μ a * μ b * (-(3 / 2 : ℝ) * (x a ^ 4 + x b ^ 4)) := by
        have hs : ∀ a b : DTree 4 n,
            μ a * μ b * (-(3 / 2 : ℝ) * (x a ^ 4 + x b ^ 4)) =
            -(3 / 2 : ℝ) * ((μ a * x a ^ 4) * μ b + μ a * (μ b * x b ^ 4)) := fun _ _ => by ring
        simp_rw [hs, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          hμ1]
        change _ = -(3 / 2 : ℝ) * (M4 n * 1 + 1 * M4 n); ring
      have hgauge0 :
          ∑ a, ∑ b, μ a * μ b * (x a * (-4 * t * x b ^ 3) + x b * (-4 * t * x a ^ 3)) = 0 := by
        have hs : ∀ a b : DTree 4 n,
            μ a * μ b * (x a * (-4 * t * x b ^ 3) + x b * (-4 * t * x a ^ 3)) =
            (μ a * x a) * (μ b * (-4 * t * x b ^ 3)) +
            (μ a * (-4 * t * x a ^ 3)) * (μ b * x b) := fun _ _ => by ring
        simp_rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hμ0]; ring
      have hsum_eq : -3 * M4 n + 9 * D1_2 - 5 * t * D1_3 + (7 / 2 : ℝ) * D1_4 + 2 * ΔI =
          ∑ a, ∑ b, μ a * μ b *
            (-(3 / 2 : ℝ) * (x a ^ 4 + x b ^ 4) +
              x a ^ 2 * x b ^ 2 * (9 * kernQ2 t (x a) (x b) - 5 * t * kernQ3 t (x a) (x b) +
                (7 / 2 : ℝ) * kernQ4 t (x a) (x b) + 2 * deltaI t (x a) (x b)) +
              x a * (-4 * t * x b ^ 3) + x b * (-4 * t * x a ^ 3)) := by
        rw [← add_zero (-3 * M4 n + 9 * D1_2 - 5 * t * D1_3 + (7 / 2 : ℝ) * D1_4 + 2 * ΔI),
          ← hgauge0, hM4_sym]
        dsimp [D1_2, D1_3, D1_4, ΔI]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hsum_eq]
      calc _ ≤ ∑ a, ∑ b, -(1 / 2 : ℝ) * ((μ a * x a ^ 2) * (μ b * x b ^ 2)) := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            have hwt : 0 ≤ μ a * μ b := mul_nonneg (hμ_pos a).le (hμ_pos b).le
            have hk1 := u11_step1_kernel_chalkboard ht0 ht2
              (edgeX_support_q4 hp0 hq0 hpq hKS n a)
              (edgeX_support_q4 hp0 hq0 hpq hKS n b)
            have hmul := mul_le_mul_of_nonneg_left hk1 hwt
            linarith only [hmul]
        _ = -(1 / 2 : ℝ) * M n ^ 2 := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
            change -(1 / 2 : ℝ) * (M n * M n) = _; ring
    -- Step 2 (`u11_step2_p3_chalkboard` — ZERO SOS squares!): `≤ 0`!
    have hK2_le : (18 / 4 : ℝ) * D2_2 - (3 / 2 : ℝ) * t * D2_3 + (12 / 16 : ℝ) * D2_4 ≤ 0 := by
      have hsum_eq : (18 / 4 : ℝ) * D2_2 - (3 / 2 : ℝ) * t * D2_3 + (12 / 16 : ℝ) * D2_4 =
          ∑ p1, ∑ p2, μt p1 * μt p2 * (xt p1 ^ 2 * xt p2 ^ 2 *
            ((18 / 4 : ℝ) * kernQ2 t (xt p1) (xt p2) -
              (3 / 2 : ℝ) * t * kernQ3 t (xt p1) (xt p2) +
              (12 / 16 : ℝ) * kernQ4 t (xt p1) (xt p2))) := by
        dsimp [D2_2, D2_3, D2_4]
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => by ring
      rw [hsum_eq]
      refine Finset.sum_nonpos fun p1 _ => Finset.sum_nonpos fun p2 _ => ?_
      have hwt1 : 0 ≤ μt p1 * μt p2 := mul_nonneg (hμt_pos p1).le (hμt_pos p2).le
      have hwt2 : 0 ≤ xt p1 ^ 2 * xt p2 ^ 2 := by positivity
      have hk2 := (u11_step2_p3_chalkboard ht0 ht2
        (midX_support_nonneg_u11 hp0 hq0 hpq hKS hqp n p1.1 p1.2)
        (midX_support_nonneg_u11 hp0 hq0 hpq hKS hqp n p2.1 p2.2)).2
      exact mul_nonpos_of_nonneg_of_nonpos hwt1 (mul_nonpos_of_nonneg_of_nonpos hwt2 hk2)
    have hsq_ge : m₀ ^ 2 ≤ M n ^ 2 := by nlinarith only [hM_ge n, hm₀_pos]
    have hexp_arg : D1_2 / (2 * M n) + D2_2 / (2 * Mt2) + (Φ (n + 1) - Φ n) ≤ -γ := by
      dsimp [γ]; linarith only [hR1_le, hR2_le, hΦ_diff, hK1_le, hK2_le, hsq_ge]
    have hM_le_exp : M (n + 1) ≤ M n * Real.exp (D1_2 / (2 * M n) + D2_2 / (2 * Mt2)) := by
      have he1 := Real.add_one_le_exp (D1_2 / (2 * M n))
      have he2 := Real.add_one_le_exp (D2_2 / (2 * Mt2))
      have hMt2_le : Mt2 ≤ 2 * M n * Real.exp (D1_2 / (2 * M n)) := by
        have h1 : 2 * M n * (D1_2 / (2 * M n) + 1) = Mt2 := by
          rw [hMt2_eq]; field_simp [ne_of_gt hMn_pos]; ring
        have h2 := mul_le_mul_of_nonneg_left he1 (by positivity : 0 ≤ 2 * M n)
        linarith only [h1, h2]
      have hMnext_le : M (n + 1) ≤ (1 / 2 : ℝ) * Mt2 * Real.exp (D2_2 / (2 * Mt2)) := by
        have h1 : (1 / 2 : ℝ) * Mt2 * (D2_2 / (2 * Mt2) + 1) = M (n + 1) := by
          rw [hM2_mid]; field_simp [ne_of_gt hMt2_pos]; ring
        have h2 := mul_le_mul_of_nonneg_left he2 (by positivity : 0 ≤ (1 / 2 : ℝ) * Mt2)
        linarith only [h1, h2]
      have hchain := mul_le_mul_of_nonneg_right hMt2_le
        (by positivity : 0 ≤ (1 / 2 : ℝ) * Real.exp (D2_2 / (2 * Mt2)))
      rw [Real.exp_add]; linarith only [hMnext_le, hchain]
    calc Ψ (n + 1) = M (n + 1) * Real.exp (Φ (n + 1)) := rfl
      _ ≤ (M n * Real.exp (D1_2 / (2 * M n) + D2_2 / (2 * Mt2))) * Real.exp (Φ (n + 1)) :=
          mul_le_mul_of_nonneg_right hM_le_exp (le_of_lt (Real.exp_pos _))
      _ = M n * Real.exp (D1_2 / (2 * M n) + D2_2 / (2 * Mt2) + (Φ (n + 1) - Φ n)) *
            Real.exp (Φ n) := by
          rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ M n * Real.exp (-γ) * Real.exp (Φ n) := by
          have := Real.exp_le_exp.mpr hexp_arg
          have h1 := mul_le_mul_of_nonneg_left this (le_of_lt hMn_pos)
          exact mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-γ) * Ψ n := by dsimp [Ψ]; ring
  set δ := m₀ * Real.exp (-B_H)
  have hδ_pos : 0 < δ := by positivity
  have hΨ_ge : ∀ n : ℕ, δ ≤ Ψ n := fun n => by
    have hΦ_ge : -B_H ≤ Φ n := (abs_le.mp (hΦ_abs n)).1
    exact mul_le_mul (hM_ge n) (Real.exp_le_exp.mpr hΦ_ge)
      (le_of_lt (Real.exp_pos _)) (le_trans (le_of_lt hm₀_pos) (hM_ge n))
  have hbound : ∀ k : ℕ, Real.exp ((k : ℝ) * γ) * Ψ k ≤ Ψ 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hmul := mul_le_mul_of_nonneg_left (hstep k)
          (le_of_lt (Real.exp_pos (((k + 1 : ℕ) : ℝ) * γ)))
        have hexp : Real.exp (((k + 1 : ℕ) : ℝ) * γ) * (Real.exp (-γ) * Ψ k) =
            Real.exp ((k : ℝ) * γ) * Ψ k := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
        linarith only [hmul, hexp, ih]
  obtain ⟨k, hk⟩ := exists_nat_gt (Ψ 0 / (γ * δ))
  have hk' : Ψ 0 < (k : ℝ) * γ * δ := by
    have h1 := (div_lt_iff₀ (mul_pos hγ_pos hδ_pos)).mp hk
    linarith only [h1]
  have h1 : (1 + (k : ℝ) * γ) * δ ≤ Real.exp ((k : ℝ) * γ) * Ψ k := by
    have he := Real.add_one_le_exp ((k : ℝ) * γ)
    have hΨk := hΨ_ge k
    nlinarith only [he, hΨk, hδ_pos, Real.exp_pos ((k : ℝ) * γ), hγ_pos,
      (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
  linarith only [h1, hbound k, hk', hδ_pos]

/-- **Flagship Theorem 1 (Entire Closed Straight Quaternary KS Segment, Zero-SOS Chalkboard):**
On `4 * (1 - p - q)^2 = 1`, throughout `p^2 - 4 * p * q + q^2 ≤ 0`
(`2 - √3 ≤ p / q ≤ 2 + √3`), root-bit estimation is impossible (`¬ EstimableD 4 p q`), proved
with **ZERO SOS squares, ZERO Bernstein tables, ZERO `decide`, and ZERO Pell brackets**. -/
theorem not_estimableD_ks_closed_segment_d4 {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hKS : (4 : ℝ) * (1 - p - q) ^ 2 = 1) (hsliver : p ^ 2 - 4 * p * q + q ^ 2 ≤ 0) :
    ¬ EstimableD 4 p q := by
  rcases le_or_gt q p with hqp | hpq_lt
  · exact not_estimableD_of_shifted_rg_chalkboard_d4 hp0 hq0 hpq hKS hqp hsliver
  · intro hest
    have hest_swap : EstimableD 4 q p := (estimableD_swap 4 p q).mpr hest
    have hKS_swap : (4 : ℝ) * (1 - q - p) ^ 2 = 1 := by
      linarith [show (1 - q - p) ^ 2 = (1 - p - q) ^ 2 by ring]
    have hsliver_swap : q ^ 2 - 4 * q * p + p ^ 2 ≤ 0 := by linarith
    exact not_estimableD_of_shifted_rg_chalkboard_d4 hq0 hp0 (by linarith) hKS_swap
      (le_of_lt hpq_lt) hsliver_swap hest_swap

/-- **Flagship Theorem 2 (Ratio Form up to Exact Tricriticality `p / q ≤ 2 + √3`, Zero-SOS):**
For `0 < q ≤ p`, `p + q < 1`, `4 * (1 - p - q)^2 = 1`, and `p / q ≤ 2 + √3`,
`¬ EstimableD 4 p q`. -/
theorem not_estimableD_ks_of_ratio_le_tricritical_d4 {p q : ℝ}
    (hq0 : 0 < q) (hqp : q ≤ p) (hpq : p + q < 1)
    (hKS : (4 : ℝ) * (1 - p - q) ^ 2 = 1) (hratio : p / q ≤ 2 + Real.sqrt 3) :
    ¬ EstimableD 4 p q := by
  have hp0 : 0 < p := lt_of_lt_of_le hq0 hqp
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : p ≤ (2 + Real.sqrt 3) * q := (div_le_iff₀ hq0).mp hratio
  have h2 : (2 - Real.sqrt 3) * q ≤ p := by
    have : 2 - Real.sqrt 3 ≤ 1 := by nlinarith [h3, Real.sqrt_nonneg 3]
    nlinarith
  have hsliver : p ^ 2 - 4 * p * q + q ^ 2 ≤ 0 := by
    have hid : p ^ 2 - 4 * p * q + q ^ 2 =
        (p - (2 + Real.sqrt 3) * q) * (p - (2 - Real.sqrt 3) * q) := by
      ring_nf; rw [h3]; ring
    rw [hid]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact not_estimableD_ks_closed_segment_d4 hp0 hq0 hpq hKS hsliver

end CataloguedProofsAllD.ShiftedRGD4Chalkboard
