/-
Copyright (c) 2026 Root Bit Estimation Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Root Bit Estimation Contributors
-/
import Foundation.DTreeModel
import CurvedPhaseBoundary.BlackwellContinuityAllD
import Foundation.PostEdgeLadderAllD
import CurvedPhaseBoundary.TricriticalCurvatureAllD

/-!
# Uniform All-`d` (`d ≥ 2`) 4-Moment Phase-2 Exact-Curvature Absorber & Compact-Box Rescaling

This module establishes the **shared off-KS machinery** used by BOTH the `d ≥ 4`
(`TricriticalUpperCurvatureAllD.lean`) and `d = 3` (`TricriticalUpperCurvatureD3.lean`) upper-bound
curvature proofs:

1. **Part I — Compact-Box Lipschitz Algebra (`BoxLip`) & Linear Rescaling:**
   - Closure lemmas for Lipschitz continuity on `triCompactBox` (`0 ≤ t ≤ 2`, `|x|, |y| ≤ 2`,
     `1/4 ≤ 1 + x y`), proving `BoxLip kernQ2`, `BoxLip kernQ3`, and `BoxLip kernQ4` in 1 line each.
   - Exact linear rescaling `λ = r₀ / r ∈ (0, 1]` (`1 - λ ≤ 2 (t² - 2)`) mapping off-KS support
     `q₁(t, x) ≥ 0`, `q_d(t, y) ≥ 0` strictly inside the tricritical `t = √2` support.
   - Off-KS post-edge parabola support `edgeX_support_qd_off_ks` and `edgeM2_le_inv_d_off_ks`
     whenever `d * (1 - p - q)² ≤ 1`.
2. **Part II — Uniform All-`d` (`d ≥ 2`) 4-Moment `(M₂, M₃, M₄, M₆)` Phase-2 Exact-Curvature
   Absorber (`not_estimableD_of_phase2_trapped_all_d`):**
   - Introduces the sixth moment `edgeM6` with exact zero-mean gauge
     `g₆(t, x) = 6 x⁵ + 6 t x⁶ - 5 x⁷`, proving `|ladderD k 6| ≤ C₆ (M₄(k) M₂ + M₂(k) M₄)`.
   - Uses Cauchy–Schwarz `M₄² ≤ M₂ M₆` to absorb the 8th-order `x⁴ y⁴` remainder of `kernQ2`
     cleanly into `-α₆ (1 - d θ⁶) M₆`, without any `R_max` kurtosis assumption or rational `H(z)`.
   - Proves that for EVERY `d ≥ 2`, EVERY `C_tgt > cTriD d`, and EVERY trapping slope `C_trap > 0`,
     if `edgeM2 d (pKS_D d q + C_tgt (qStarD d - q)²) q (N + k) ≤ C_trap (qStarD d - q)` eventually,
     then `¬ EstimableD d (pKS_D d q + C_tgt (qStarD d - q)²) q`.
-/

namespace CataloguedProofsAllD.TricriticalPhase2AllD

open scoped BigOperators Topology
open RootBitEstimationD
open CataloguedProofsAllD.CurvedWingDetachmentAllD
  (pKS_D qStarD pStarD pCritD sqrt_d_gt_one one_sub_inv_sqrt_d_pos sqrt3_bounds)
open CataloguedProofsAllD.BlackwellContinuityAllD
open CataloguedProofsAllD.PostEdgeLadderAllD
open CataloguedProofsAllD.TricriticalCurvatureAllD

/-! ### Part I: Compact-Box Lipschitz Algebra (`BoxLip`) & Off-KS Linear Rescaling -/

/-- Bounded Lipschitz continuity on `triCompactBox` (`t ∈ [0, 2]`, `|x|, |y| ≤ 2`,
`1/4 ≤ 1 + xy`). -/
def BoxLip (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∃ M ≥ (0 : ℝ), ∀ t x y : ℝ,
    0 ≤ t → t ≤ 2 → |x| ≤ 2 → |y| ≤ 2 → (1 / 4 : ℝ) ≤ 1 + x * y → |f t x y| ≤ M) ∧
  (∃ L ≥ (0 : ℝ), ∀ t₁ t₂ x₁ x₂ y₁ y₂ : ℝ,
    0 ≤ t₁ → t₁ ≤ 2 → 0 ≤ t₂ → t₂ ≤ 2 → |x₁| ≤ 2 → |x₂| ≤ 2 → |y₁| ≤ 2 → |y₂| ≤ 2 →
    (1 / 4 : ℝ) ≤ 1 + x₁ * y₁ → (1 / 4 : ℝ) ≤ 1 + x₂ * y₂ →
    |f t₁ x₁ y₁ - f t₂ x₂ y₂| ≤ L * (|t₁ - t₂| + |x₁ - x₂| + |y₁ - y₂|))

lemma boxLip_const (c : ℝ) : BoxLip (fun _ _ _ => c) := by
  refine ⟨⟨|c|, abs_nonneg c, fun _ _ _ _ _ _ _ _ => le_rfl⟩,
    ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by simp⟩⟩

lemma boxLip_t : BoxLip (fun t _ _ => t) := by
  refine ⟨⟨2, by norm_num, fun t _ _ ht0 ht2 _ _ _ => by rw [abs_of_nonneg ht0]; exact ht2⟩,
    ⟨1, by norm_num, fun t₁ t₂ x₁ x₂ y₁ y₂ _ _ _ _ _ _ _ _ _ _ => by
      linarith [abs_nonneg (x₁ - x₂), abs_nonneg (y₁ - y₂)]⟩⟩

lemma boxLip_x : BoxLip (fun _ x _ => x) := by
  refine ⟨⟨2, by norm_num, fun _ x _ _ _ hx _ _ => hx⟩,
    ⟨1, by norm_num, fun t₁ t₂ x₁ x₂ y₁ y₂ _ _ _ _ _ _ _ _ _ _ => by
      linarith [abs_nonneg (t₁ - t₂), abs_nonneg (y₁ - y₂)]⟩⟩

lemma boxLip_y : BoxLip (fun _ _ y => y) := by
  refine ⟨⟨2, by norm_num, fun _ _ y _ _ _ hy _ => hy⟩,
    ⟨1, by norm_num, fun t₁ t₂ x₁ x₂ y₁ y₂ _ _ _ _ _ _ _ _ _ _ => by
      linarith [abs_nonneg (t₁ - t₂), abs_nonneg (x₁ - x₂)]⟩⟩

lemma boxLip_add {f g : ℝ → ℝ → ℝ → ℝ} (hf : BoxLip f) (hg : BoxLip g) :
    BoxLip (fun t x y => f t x y + g t x y) := by
  rcases hf with ⟨⟨Mf, hMf, hfb⟩, ⟨Lf, hLf, hfl⟩⟩
  rcases hg with ⟨⟨Mg, hMg, hgb⟩, ⟨Lg, hLg, hgl⟩⟩
  refine ⟨⟨Mf + Mg, by linarith, fun t x y ht0 ht2 hx hy hD =>
      (abs_add_le _ _).trans (add_le_add (hfb t x y ht0 ht2 hx hy hD)
        (hgb t x y ht0 ht2 hx hy hD))⟩,
    ⟨Lf + Lg, by linarith, fun t₁ t₂ x₁ x₂ y₁ y₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => ?_⟩⟩
  have hrew : (f t₁ x₁ y₁ + g t₁ x₁ y₁) - (f t₂ x₂ y₂ + g t₂ x₂ y₂) =
      (f t₁ x₁ y₁ - f t₂ x₂ y₂) + (g t₁ x₁ y₁ - g t₂ x₂ y₂) := by ring
  rw [hrew]
  have hf1 := hfl t₁ t₂ x₁ x₂ y₁ y₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hg1 := hgl t₁ t₂ x₁ x₂ y₁ y₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  linarith [abs_add_le (f t₁ x₁ y₁ - f t₂ x₂ y₂) (g t₁ x₁ y₁ - g t₂ x₂ y₂)]

lemma boxLip_neg {f : ℝ → ℝ → ℝ → ℝ} (hf : BoxLip f) :
    BoxLip (fun t x y => -f t x y) := by
  rcases hf with ⟨⟨Mf, hMf, hfb⟩, ⟨Lf, hLf, hfl⟩⟩
  refine ⟨⟨Mf, hMf, fun t x y ht0 ht2 hx hy hD => by
      rw [abs_neg]; exact hfb t x y ht0 ht2 hx hy hD⟩,
    ⟨Lf, hLf, fun t₁ t₂ x₁ x₂ y₁ y₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by
      rw [show -f t₁ x₁ y₁ - -f t₂ x₂ y₂ = -(f t₁ x₁ y₁ - f t₂ x₂ y₂) by ring, abs_neg]
      exact hfl t₁ t₂ x₁ x₂ y₁ y₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10⟩⟩

lemma boxLip_sub {f g : ℝ → ℝ → ℝ → ℝ} (hf : BoxLip f) (hg : BoxLip g) :
    BoxLip (fun t x y => f t x y - g t x y) := by
  simpa only [sub_eq_add_neg] using boxLip_add hf (boxLip_neg hg)

lemma boxLip_mul {f g : ℝ → ℝ → ℝ → ℝ} (hf : BoxLip f) (hg : BoxLip g) :
    BoxLip (fun t x y => f t x y * g t x y) := by
  rcases hf with ⟨⟨Mf, hMf, hfb⟩, ⟨Lf, hLf, hfl⟩⟩
  rcases hg with ⟨⟨Mg, hMg, hgb⟩, ⟨Lg, hLg, hgl⟩⟩
  refine ⟨⟨Mf * Mg, mul_nonneg hMf hMg, fun t x y ht0 ht2 hx hy hD => by
      rw [abs_mul]
      exact mul_le_mul (hfb t x y ht0 ht2 hx hy hD) (hgb t x y ht0 ht2 hx hy hD)
        (abs_nonneg _) hMf⟩,
    ⟨Mf * Lg + Mg * Lf, by positivity,
      fun t₁ t₂ x₁ x₂ y₁ y₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => ?_⟩⟩
  have hrew : f t₁ x₁ y₁ * g t₁ x₁ y₁ - f t₂ x₂ y₂ * g t₂ x₂ y₂ =
      f t₁ x₁ y₁ * (g t₁ x₁ y₁ - g t₂ x₂ y₂) + (f t₁ x₁ y₁ - f t₂ x₂ y₂) * g t₂ x₂ y₂ := by ring
  rw [hrew]
  have hf1 := hfb t₁ x₁ y₁ h1 h2 h5 h7 h9
  have hg2 := hgb t₂ x₂ y₂ h3 h4 h6 h8 h10
  have hdlf := hfl t₁ t₂ x₁ x₂ y₁ y₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hdlg := hgl t₁ t₂ x₁ x₂ y₁ y₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have ht1 : |f t₁ x₁ y₁ * (g t₁ x₁ y₁ - g t₂ x₂ y₂)| ≤
      Mf * (Lg * (|t₁ - t₂| + |x₁ - x₂| + |y₁ - y₂|)) := by
    rw [abs_mul]; exact mul_le_mul hf1 hdlg (abs_nonneg _) hMf
  have ht2 : |(f t₁ x₁ y₁ - f t₂ x₂ y₂) * g t₂ x₂ y₂| ≤
      Lf * (|t₁ - t₂| + |x₁ - x₂| + |y₁ - y₂|) * Mg := by
    rw [abs_mul]
    exact mul_le_mul hdlf hg2 (abs_nonneg _) (by positivity)
  have htri := abs_add_le (f t₁ x₁ y₁ * (g t₁ x₁ y₁ - g t₂ x₂ y₂))
    ((f t₁ x₁ y₁ - f t₂ x₂ y₂) * g t₂ x₂ y₂)
  linarith

lemma boxLip_pow {f : ℝ → ℝ → ℝ → ℝ} (hf : BoxLip f) :
    ∀ k : ℕ, BoxLip (fun t x y => f t x y ^ k)
  | 0 => by simpa only [pow_zero] using boxLip_const 1
  | k + 1 => by simpa only [pow_succ] using boxLip_mul (boxLip_pow hf k) hf

lemma boxLip_inv_D : BoxLip (fun _ x y => (1 + x * y)⁻¹) := by
  have hD : BoxLip (fun _ x y => 1 + x * y) :=
    boxLip_add (boxLip_const 1) (boxLip_mul boxLip_x boxLip_y)
  rcases hD with ⟨_, ⟨LD, hLD, hDl⟩⟩
  refine ⟨⟨4, by norm_num, fun _ x y _ _ _ _ hD => by
      have hpos : 0 < 1 + x * y := by linarith
      rw [abs_inv, abs_of_pos hpos, inv_le_comm₀ hpos (by norm_num)]; linarith⟩,
    ⟨16 * LD, by positivity,
      fun t₁ t₂ x₁ x₂ y₁ y₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => ?_⟩⟩
  have hp1 : 0 < 1 + x₁ * y₁ := by linarith
  have hp2 : 0 < 1 + x₂ * y₂ := by linarith
  have hrew : (1 + x₁ * y₁)⁻¹ - (1 + x₂ * y₂)⁻¹ =
      -((1 + x₁ * y₁) - (1 + x₂ * y₂)) / ((1 + x₁ * y₁) * (1 + x₂ * y₂)) := by
    field_simp [hp1.ne', hp2.ne']; ring
  rw [hrew, abs_div, abs_neg, abs_of_pos (mul_pos hp1 hp2), div_le_iff₀ (mul_pos hp1 hp2)]
  have hd := hDl t₁ t₂ x₁ x₂ y₁ y₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hprod : (1 / 16 : ℝ) ≤ (1 + x₁ * y₁) * (1 + x₂ * y₂) := by nlinarith
  have hnn : 0 ≤ LD * (|t₁ - t₂| + |x₁ - x₂| + |y₁ - y₂|) := by positivity
  nlinarith

lemma boxLip_kernQ2 : BoxLip kernQ2 := by
  have hnum : BoxLip (fun t x y =>
      t ^ 2 - 2 * t * x - 2 * t * y + x ^ 2 + y ^ 2 - 2) :=
    boxLip_sub
      (boxLip_add
        (boxLip_add
          (boxLip_sub
            (boxLip_sub (boxLip_pow boxLip_t 2)
              (boxLip_mul (boxLip_mul (boxLip_const 2) boxLip_t) boxLip_x))
            (boxLip_mul (boxLip_mul (boxLip_const 2) boxLip_t) boxLip_y))
          (boxLip_pow boxLip_x 2))
        (boxLip_pow boxLip_y 2))
      (boxLip_const 2)
  have h := boxLip_mul hnum boxLip_inv_D
  convert h using 1
  ext t x y; simp only [kernQ2, div_eq_mul_inv]

lemma boxLip_kernQ3 : BoxLip kernQ3 := by
  have p1 := boxLip_mul (boxLip_mul (boxLip_pow boxLip_t 3) boxLip_x) boxLip_y
  have p2 := boxLip_mul (boxLip_mul (boxLip_const 3) (boxLip_pow boxLip_t 2)) boxLip_x
  have p3 := boxLip_mul (boxLip_mul (boxLip_const 3) (boxLip_pow boxLip_t 2)) boxLip_y
  have p4 := boxLip_mul (boxLip_mul (boxLip_mul (boxLip_const 3) boxLip_t)
    (boxLip_pow boxLip_x 3)) boxLip_y
  have p5 := boxLip_mul (boxLip_mul (boxLip_const 6) boxLip_t) (boxLip_pow boxLip_x 2)
  have p6 := boxLip_mul (boxLip_mul (boxLip_mul (boxLip_const 3) boxLip_t) boxLip_x)
    (boxLip_pow boxLip_y 3)
  have p7 := boxLip_mul (boxLip_mul (boxLip_const 6) boxLip_t) (boxLip_pow boxLip_y 2)
  have p8 := boxLip_mul (boxLip_const 6) boxLip_t
  have p9 := boxLip_mul (boxLip_mul (boxLip_const 2) (boxLip_pow boxLip_x 4)) boxLip_y
  have p10 := boxLip_mul (boxLip_const 3) (boxLip_pow boxLip_x 3)
  have p11 := boxLip_mul (boxLip_mul (boxLip_const 3) (boxLip_pow boxLip_x 2)) boxLip_y
  have p12 := boxLip_mul (boxLip_mul (boxLip_const 2) boxLip_x) (boxLip_pow boxLip_y 4)
  have p13 := boxLip_mul (boxLip_mul (boxLip_const 3) boxLip_x) (boxLip_pow boxLip_y 2)
  have p14 := boxLip_mul (boxLip_const 6) boxLip_x
  have p15 := boxLip_mul (boxLip_const 3) (boxLip_pow boxLip_y 3)
  have p16 := boxLip_mul (boxLip_const 6) boxLip_y
  have s1 := boxLip_sub (boxLip_sub (boxLip_sub (boxLip_sub
    (boxLip_add (boxLip_add p1 p2) p3) p4) p5) p6) p7
  have s2 := boxLip_sub (boxLip_add (boxLip_add (boxLip_add s1 p8) p9) p10) p11
  have hnum := boxLip_sub (boxLip_add (boxLip_sub (boxLip_sub (boxLip_add s2 p12) p13) p14) p15) p16
  have h := boxLip_mul hnum (boxLip_pow boxLip_inv_D 2)
  convert h using 1
  ext t x y; simp only [kernQ3, div_eq_mul_inv, inv_pow]

lemma boxLip_kernQ4 : BoxLip kernQ4 := by
  have q1 := boxLip_mul (boxLip_mul (boxLip_pow boxLip_t 4) (boxLip_pow boxLip_x 2))
    (boxLip_pow boxLip_y 2)
  have q2 := boxLip_mul (boxLip_mul (boxLip_mul (boxLip_const 4) (boxLip_pow boxLip_t 3))
    (boxLip_pow boxLip_x 2)) boxLip_y
  have q3 := boxLip_mul (boxLip_mul (boxLip_mul (boxLip_const 4) (boxLip_pow boxLip_t 3))
    boxLip_x) (boxLip_pow boxLip_y 2)
  have q4 := boxLip_mul (boxLip_mul (boxLip_const 6) (boxLip_pow boxLip_t 2))
    (boxLip_pow boxLip_x 2)
  have q5 := boxLip_mul (boxLip_mul (boxLip_mul (boxLip_const 12) (boxLip_pow boxLip_t 2))
    boxLip_x) boxLip_y
  have q6 := boxLip_mul (boxLip_mul (boxLip_const 6) (boxLip_pow boxLip_t 2))
    (boxLip_pow boxLip_y 2)
  have q7 := boxLip_mul (boxLip_mul (boxLip_mul (boxLip_const 4) boxLip_t)
    (boxLip_pow boxLip_x 5)) (boxLip_pow boxLip_y 2)
  have q8 := boxLip_mul (boxLip_mul (boxLip_mul (boxLip_const 12) boxLip_t)
    (boxLip_pow boxLip_x 4)) boxLip_y
  have q9 := boxLip_mul (boxLip_mul (boxLip_const 12) boxLip_t) (boxLip_pow boxLip_x 3)
  have q10 := boxLip_mul (boxLip_mul (boxLip_mul (boxLip_const 4) boxLip_t)
    (boxLip_pow boxLip_x 2)) (boxLip_pow boxLip_y 5)
  have q11 := boxLip_mul (boxLip_mul (boxLip_mul (boxLip_const 12) boxLip_t) boxLip_x)
    (boxLip_pow boxLip_y 4)
  have q12 := boxLip_mul (boxLip_mul (boxLip_const 12) boxLip_t) boxLip_x
  have q13 := boxLip_mul (boxLip_mul (boxLip_const 12) boxLip_t) (boxLip_pow boxLip_y 3)
  have q14 := boxLip_mul (boxLip_mul (boxLip_const 12) boxLip_t) boxLip_y
  have q15 := boxLip_mul (boxLip_mul (boxLip_const 3) (boxLip_pow boxLip_x 6))
    (boxLip_pow boxLip_y 2)
  have q16 := boxLip_mul (boxLip_mul (boxLip_const 8) (boxLip_pow boxLip_x 5)) boxLip_y
  have q17 := boxLip_mul (boxLip_mul (boxLip_const 4) (boxLip_pow boxLip_x 4))
    (boxLip_pow boxLip_y 2)
  have q18 := boxLip_mul (boxLip_const 6) (boxLip_pow boxLip_x 4)
  have q19 := boxLip_mul (boxLip_mul (boxLip_const 12) (boxLip_pow boxLip_x 3)) boxLip_y
  have q20 := boxLip_mul (boxLip_mul (boxLip_const 3) (boxLip_pow boxLip_x 2))
    (boxLip_pow boxLip_y 6)
  have q21 := boxLip_mul (boxLip_mul (boxLip_const 4) (boxLip_pow boxLip_x 2))
    (boxLip_pow boxLip_y 4)
  have q22 := boxLip_mul (boxLip_const 12) (boxLip_pow boxLip_x 2)
  have q23 := boxLip_mul (boxLip_mul (boxLip_const 8) boxLip_x) (boxLip_pow boxLip_y 5)
  have q24 := boxLip_mul (boxLip_mul (boxLip_const 12) boxLip_x) (boxLip_pow boxLip_y 3)
  have q25 := boxLip_mul (boxLip_const 6) (boxLip_pow boxLip_y 4)
  have q26 := boxLip_mul (boxLip_const 12) (boxLip_pow boxLip_y 2)
  have q27 := boxLip_const 6
  have s1 := boxLip_add (boxLip_add (boxLip_add (boxLip_add (boxLip_add q1 q2) q3) q4) q5) q6
  have s2 := boxLip_sub (boxLip_sub (boxLip_sub (boxLip_sub (boxLip_sub s1 q7) q8) q9) q10) q11
  have s3 := boxLip_add (boxLip_add (boxLip_add (boxLip_sub (boxLip_add s2 q12) q13) q14) q15) q16
  have s4 := boxLip_sub (boxLip_sub (boxLip_add (boxLip_sub (boxLip_add
    (boxLip_sub s3 q17) q18) q19) q20) q21) q22
  have hnum := boxLip_add (boxLip_sub (boxLip_add (boxLip_sub (boxLip_add s4 q23) q24) q25) q26) q27
  have h := boxLip_mul hnum (boxLip_pow boxLip_inv_D 3)
  convert h using 1
  ext t x y; simp only [kernQ4, div_eq_mul_inv, inv_pow]

/-- Exact tricritical root `r₀ = √(2 + √3)` satisfying `r₀ - 1 / r₀ = √2`. -/
noncomputable def r0Tri : ℝ := Real.sqrt (2 + Real.sqrt 3)

lemma r0Tri_pos : 0 < r0Tri := Real.sqrt_pos.mpr (by linarith [sqrt3_bounds.1])

lemma r0Tri_sq : r0Tri ^ 2 = 2 + Real.sqrt 3 := Real.sq_sqrt (by linarith [sqrt3_bounds.1])

lemma r0Tri_sub_inv : r0Tri - 1 / r0Tri = Real.sqrt 2 := by
  have hr0 := r0Tri_pos
  have hsq : (r0Tri - 1 / r0Tri) ^ 2 = 2 := by
    have h1 : (r0Tri - 1 / r0Tri) ^ 2 = r0Tri ^ 2 - 2 + 1 / r0Tri ^ 2 := by
      field_simp [hr0.ne']; ring
    rw [h1, r0Tri_sq]
    have h2 : (2 + Real.sqrt 3) * (2 - Real.sqrt 3) = 1 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have h3 : 1 / (2 + Real.sqrt 3) = 2 - Real.sqrt 3 := by
      rw [div_eq_iff (by linarith [sqrt3_bounds.1])]; linarith
    rw [h3]; ring
  have hge1 : 1 ≤ r0Tri := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith [sqrt3_bounds.1])
  have hnn : 0 ≤ r0Tri - 1 / r0Tri := by
    rw [sub_nonneg, div_le_iff₀ hr0]; nlinarith
  nlinarith [hsq, hnn, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

/-- **Linear Rescaling into Exact Tricritical Support (`t = √2`):**
For any `t ∈ [√2, 2]`, `λ = r₀ / r ∈ (0, 1]` satisfies `1 - λ ≤ 2 (t² - 2)` and maps EVERY
`q₁(t, x) ≥ 0` into `q₁(√2, λ x) ≥ 0` and EVERY `q_d(t, y) ≥ 0` into `q_d(√2, λ y) ≥ 0`! -/
lemma rescale_lambda_q1_qd {t : ℝ} (ht_lo : Real.sqrt 2 ≤ t) (ht_hi : t ≤ 2) :
    let r := (t + Real.sqrt (t ^ 2 + 4)) / 2
    let lam := r0Tri / r
    0 < lam ∧ lam ≤ 1 ∧ 1 - lam ≤ 2 * (t ^ 2 - 2) ∧
    (∀ x : ℝ, 0 ≤ 1 + t * x - x ^ 2 → 0 ≤ 1 + Real.sqrt 2 * (lam * x) - (lam * x) ^ 2) ∧
    (∀ (d : ℝ), 0 < d → ∀ y : ℝ,
      0 ≤ 1 / d + t / Real.sqrt d * y - y ^ 2 →
      0 ≤ 1 / d + Real.sqrt 2 / Real.sqrt d * (lam * y) - (lam * y) ^ 2) := by
  intro r lam
  have ht0 : 0 ≤ t := le_trans (Real.sqrt_nonneg 2) ht_lo
  have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht2_ge : 2 ≤ t ^ 2 := by nlinarith [ht_lo, h2_sq, Real.sqrt_nonneg 2]
  have hrad_sq : Real.sqrt (t ^ 2 + 4) ^ 2 = t ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hr_pos : 0 < r := by
    have : 0 < Real.sqrt (t ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
    dsimp [r]; linarith
  have hr_eq : r - 1 / r = t := by
    have hmul : r * (Real.sqrt (t ^ 2 + 4) - t) / 2 = 1 := by
      dsimp [r]; nlinarith [hrad_sq]
    have hinv : 1 / r = (Real.sqrt (t ^ 2 + 4) - t) / 2 := by
      rw [div_eq_iff hr_pos.ne']; linarith
    rw [hinv]; dsimp [r]; ring
  have hr0 := r0Tri_pos
  have hr_ge_r0 : r0Tri ≤ r := by
    by_contra hlt; push Not at hlt
    have h1 : 1 / r0Tri < 1 / r := one_div_lt_one_div_of_lt hr_pos hlt
    linarith [r0Tri_sub_inv, hr_eq, ht_lo]
  have hlam_pos : 0 < lam := div_pos hr0 hr_pos
  have hlam_le1 : lam ≤ 1 := (div_le_one hr_pos).mpr hr_ge_r0
  have h1mlam : 1 - lam ≤ 2 * (t ^ 2 - 2) := by
    have hdiff : r - r0Tri ≤ t - Real.sqrt 2 := by
      have hinv : 1 / r ≤ 1 / r0Tri := one_div_le_one_div_of_le hr0 hr_ge_r0
      linarith [r0Tri_sub_inv, hr_eq]
    have hr_ge1 : 1 ≤ r := by
      have : 1 ≤ r0Tri := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt (by linarith [sqrt3_bounds.1])
      linarith
    have h1 : 1 - lam = (r - r0Tri) / r := by dsimp [lam]; field_simp [hr_pos.ne']
    have h2 : (r - r0Tri) / r ≤ r - r0Tri := div_le_self (by linarith) hr_ge1
    have h3 : t - Real.sqrt 2 ≤ t ^ 2 - 2 := by
      have hfac : t ^ 2 - 2 = (t - Real.sqrt 2) * (t + Real.sqrt 2) := by
        nlinarith [h2_sq]
      have hsum : 1 ≤ t + Real.sqrt 2 := by nlinarith [ht_lo, h2_sq, Real.sqrt_nonneg 2]
      nlinarith [hfac, hsum, ht_lo]
    linarith
  have hq1 : ∀ x : ℝ, 0 ≤ 1 + t * x - x ^ 2 →
      0 ≤ 1 + Real.sqrt 2 * (lam * x) - (lam * x) ^ 2 := fun x hx => by
    have hfac : 1 + t * x - x ^ 2 = (r - x) * (x + 1 / r) := by
      rw [← hr_eq]; field_simp [hr_pos.ne']; ring
    have hfac0 : 1 + Real.sqrt 2 * (lam * x) - (lam * x) ^ 2 =
        (r0Tri - lam * x) * (lam * x + 1 / r0Tri) := by
      rw [← r0Tri_sub_inv]; field_simp [hr0.ne']; ring
    have hprod_nn : 0 ≤ (r - x) * (x + 1 / r) := by linarith
    have hx_le : x ≤ r := by
      by_contra hgt; push Not at hgt
      have hpos : 0 < x + 1 / r := by
        have : 0 < 1 / r := by positivity
        linarith
      nlinarith
    have hx_ge : -(1 / r) ≤ x := by
      by_contra hlt; push Not at hlt
      have hpos : 0 < r - x := by
        have : 0 < 1 / r := by positivity
        linarith
      nlinarith
    have h1 : 0 ≤ r0Tri - lam * x := by
      have hmul := mul_le_mul_of_nonneg_left hx_le hlam_pos.le
      have hc : lam * r = r0Tri := by dsimp [lam]; field_simp [hr_pos.ne']
      linarith
    have h2 : 0 ≤ lam * x + 1 / r0Tri := by
      have hmul := mul_le_mul_of_nonneg_left hx_ge hlam_pos.le
      have hcmp : lam * (1 / r) ≤ 1 / r0Tri := by
        dsimp [lam]
        have : r0Tri / r * (1 / r) = r0Tri / r ^ 2 := by field_simp [hr_pos.ne']
        rw [this, div_le_div_iff₀ (sq_pos_of_pos hr_pos) hr0]
        nlinarith [hr_ge_r0, hr0]
      linarith
    rw [hfac0]; exact mul_nonneg h1 h2
  refine ⟨hlam_pos, hlam_le1, h1mlam, hq1, fun d hd_pos y hy => ?_⟩
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hsd_sq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd_pos.le
  have hx : 0 ≤ 1 + t * (Real.sqrt d * y) - (Real.sqrt d * y) ^ 2 := by
    have hm := mul_nonneg hd_pos.le hy
    have heq : d * (1 / d + t / Real.sqrt d * y - y ^ 2) =
        1 + t * (Real.sqrt d * y) - (Real.sqrt d * y) ^ 2 := by
      have h1 : d * (1 / d) = 1 := by field_simp [hd_pos.ne']
      have h2 : d * (t / Real.sqrt d * y) = t * (Real.sqrt d * y) := by
        have : d / Real.sqrt d = Real.sqrt d := by
          rw [div_eq_iff hsd_pos.ne', ← sq, hsd_sq]
        calc d * (t / Real.sqrt d * y) = t * ((d / Real.sqrt d) * y) := by ring
          _ = t * (Real.sqrt d * y) := by rw [this]
      have h3 : d * y ^ 2 = (Real.sqrt d * y) ^ 2 := by rw [mul_pow, hsd_sq]
      linarith [show d * (1 / d + t / Real.sqrt d * y - y ^ 2) =
        d * (1 / d) + d * (t / Real.sqrt d * y) - d * y ^ 2 by ring]
    linarith
  have hq := hq1 (Real.sqrt d * y) hx
  have heq2 : d * (1 / d + Real.sqrt 2 / Real.sqrt d * (lam * y) - (lam * y) ^ 2) =
      1 + Real.sqrt 2 * (lam * (Real.sqrt d * y)) - (lam * (Real.sqrt d * y)) ^ 2 := by
    have h1 : d * (1 / d) = 1 := by field_simp [hd_pos.ne']
    have h2 : d * (Real.sqrt 2 / Real.sqrt d * (lam * y)) =
        Real.sqrt 2 * (lam * (Real.sqrt d * y)) := by
      have : d / Real.sqrt d = Real.sqrt d := by
        rw [div_eq_iff hsd_pos.ne', ← sq, hsd_sq]
      calc d * (Real.sqrt 2 / Real.sqrt d * (lam * y))
          = Real.sqrt 2 * (lam * ((d / Real.sqrt d) * y)) := by ring
        _ = Real.sqrt 2 * (lam * (Real.sqrt d * y)) := by rw [this]
    have h3 : d * (lam * y) ^ 2 = (lam * (Real.sqrt d * y)) ^ 2 := by
      calc d * (lam * y) ^ 2 = lam ^ 2 * (d * y ^ 2) := by ring
        _ = lam ^ 2 * (Real.sqrt d * y) ^ 2 := by rw [mul_pow, hsd_sq]
        _ = (lam * (Real.sqrt d * y)) ^ 2 := by ring
    linarith [show d * (1 / d + Real.sqrt 2 / Real.sqrt d * (lam * y) - (lam * y) ^ 2) =
      d * (1 / d) + d * (Real.sqrt 2 / Real.sqrt d * (lam * y)) - d * (lam * y) ^ 2 by ring]
  nlinarith [hq, heq2, hd_pos]

/-- Off-KS post-edge parabola support `0 ≤ 1/d + (t/√d) y - y²` whenever `d θ² ≤ 1`! -/
lemma edgeX_support_qd_off_ks {d : ℕ} (hd : 0 < d) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) (hks_hi : (d : ℝ) * (1 - p - q) ^ 2 ≤ 1) (n : ℕ) (s : DTree d n) :
    0 ≤ 1 / (d : ℝ) + statT p q / Real.sqrt (d : ℝ) * edgeX d p q n s -
      edgeX d p q n s ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hsd_sq : Real.sqrt (d : ℝ) ^ 2 = d := Real.sq_sqrt hd_pos.le
  have hθ_pos : 0 < 1 - p - q := by linarith
  have hθ_le : 1 - p - q ≤ 1 / Real.sqrt (d : ℝ) := by
    have hsq : (1 - p - q) ^ 2 ≤ (1 / Real.sqrt (d : ℝ)) ^ 2 := by
      rw [div_pow, one_pow, hsd_sq, le_div_iff₀ hd_pos]; linarith
    nlinarith [hθ_pos, show (0 : ℝ) ≤ 1 / Real.sqrt (d : ℝ) by positivity]
  have ⟨hlo, hhi⟩ := PostEdgeLadderAllD.edgeX_bounds_general (d := d) hp0 hq0 hpq n s
  have hpq_pos : 0 < p * q := mul_pos hp0 hq0
  have hr_pos : 0 < Real.sqrt (p / q) := Real.sqrt_pos.mpr (div_pos hp0 hq0)
  have hri_pos : 0 < Real.sqrt (q / p) := Real.sqrt_pos.mpr (div_pos hq0 hp0)
  have hlo' : -(1 / Real.sqrt (d : ℝ)) * Real.sqrt (q / p) ≤ edgeX d p q n s := by
    have := mul_le_mul_of_nonneg_right hθ_le hri_pos.le; linarith
  have hhi' : edgeX d p q n s ≤ (1 / Real.sqrt (d : ℝ)) * Real.sqrt (p / q) :=
    hhi.trans (mul_le_mul_of_nonneg_right hθ_le hr_pos.le)
  have hprod : Real.sqrt (p / q) * Real.sqrt (q / p) = 1 := by
    rw [← Real.sqrt_mul (div_pos hp0 hq0).le]
    have : p / q * (q / p) = 1 := by field_simp [hp0.ne', hq0.ne']
    rw [this, Real.sqrt_one]
  have hdiff : Real.sqrt (p / q) - Real.sqrt (q / p) = statT p q := by
    rw [statT_eq_ratio hp0 hq0]
    have h1 : Real.sqrt (p / q) = p / Real.sqrt (p * q) := by
      rw [Real.sqrt_div hp0.le, Real.sqrt_mul hp0.le]
      field_simp [(Real.sqrt_pos.mpr hp0).ne', (Real.sqrt_pos.mpr hq0).ne']
      rw [Real.sq_sqrt hp0.le]
    have h2 : Real.sqrt (q / p) = q / Real.sqrt (p * q) := by
      rw [Real.sqrt_div hq0.le, Real.sqrt_mul hp0.le]
      field_simp [(Real.sqrt_pos.mpr hp0).ne', (Real.sqrt_pos.mpr hq0).ne']
      rw [Real.sq_sqrt hq0.le]
    rw [h1, h2]; ring
  have hfac : 1 / (d : ℝ) + statT p q / Real.sqrt (d : ℝ) * edgeX d p q n s -
      edgeX d p q n s ^ 2 =
      ((1 / Real.sqrt (d : ℝ)) * Real.sqrt (p / q) - edgeX d p q n s) *
      (edgeX d p q n s + (1 / Real.sqrt (d : ℝ)) * Real.sqrt (q / p)) := by
    rw [← hdiff]
    have hmul : ((1 / Real.sqrt (d : ℝ)) * Real.sqrt (p / q)) *
        ((1 / Real.sqrt (d : ℝ)) * Real.sqrt (q / p)) = 1 / (d : ℝ) := by
      calc _ = (1 / Real.sqrt (d : ℝ) ^ 2) * (Real.sqrt (p / q) * Real.sqrt (q / p)) := by ring
        _ = 1 / (d : ℝ) := by rw [hsd_sq, hprod, mul_one]
    linear_combination -hmul
  rw [hfac]; exact mul_nonneg (by linarith) (by linarith)

/-- Off-KS variance cap `edgeM2 d p q n ≤ 1 / d` whenever `d * (1 - p - q)² ≤ 1`! -/
lemma edgeM2_le_inv_d_off_ks {d : ℕ} (hd : 0 < d) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) (hks_hi : (d : ℝ) * (1 - p - q) ^ 2 ≤ 1) (n : ℕ) :
    edgeM2 d p q n ≤ 1 / (d : ℝ) := by
  have hsum1 := sum_edgeMu (d := d) hp0 hq0 n
  have hmean0 := sum_edgeMu_mul_edgeX (d := d) hp0 hq0 hpq n
  have h0 : 0 ≤ ∑ s : DTree d n, edgeMu d p q n s *
      (1 / (d : ℝ) + statT p q / Real.sqrt (d : ℝ) * edgeX d p q n s - edgeX d p q n s ^ 2) :=
    Finset.sum_nonneg fun s _ =>
      mul_nonneg (edgeMu_pos (d := d) hp0 hq0 hpq n s).le
        (edgeX_support_qd_off_ks hd hp0 hq0 hpq hks_hi n s)
  have hsplit : ∑ s : DTree d n, edgeMu d p q n s *
      (1 / (d : ℝ) + statT p q / Real.sqrt (d : ℝ) * edgeX d p q n s - edgeX d p q n s ^ 2) =
      (1 / (d : ℝ)) * (∑ s : DTree d n, edgeMu d p q n s) +
      (statT p q / Real.sqrt (d : ℝ)) * (∑ s : DTree d n, edgeMu d p q n s * edgeX d p q n s) -
      edgeM2 d p q n := by
    unfold edgeM2 edgePhiX
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => by ring
  rw [hsplit, hsum1, hmean0] at h0; linarith

/-! ### Part II: Sixth-Moment Zero-Mean Gauge `g₆` & Cauchy–Schwarz `M₄² ≤ M₂ M₆` -/

/-- Sixth post-edge moment `M₆(n) = E_{μ_n}[X_n^6]`. -/
noncomputable def edgeM6 (d : ℕ) (p q : ℝ) (n : ℕ) : ℝ := edgePhiX d p q (fun x => x ^ 6) n

lemma edgeM6_nonneg {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (n : ℕ) :
    0 ≤ edgeM6 d p q n :=
  Finset.sum_nonneg fun s _ =>
    mul_nonneg (edgeMu_pos (d := d) hp0 hq0 hpq n s).le (by positivity)

/-- Cauchy–Schwarz `M₄² ≤ M₂ * M₆` (eliminating `M₄² / M₂` in the 8th-order `kernQ2`
upper bound!). -/
lemma edgeM4_sq_le_M2_mul_M6 {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n : ℕ) : edgeM4 d p q n ^ 2 ≤ edgeM2 d p q n * edgeM6 d p q n := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (DTree d n))
    (fun s => Real.sqrt (edgeMu d p q n s) * edgeX d p q n s)
    (fun s => Real.sqrt (edgeMu d p q n s) * edgeX d p q n s ^ 3)
  have hlhs : ∑ s : DTree d n, (Real.sqrt (edgeMu d p q n s) * edgeX d p q n s) *
      (Real.sqrt (edgeMu d p q n s) * edgeX d p q n s ^ 3) = edgeM4 d p q n := by
    unfold edgeM4 edgePhiX
    refine Finset.sum_congr rfl fun s _ => ?_
    have hsq := Real.mul_self_sqrt (edgeMu_pos (d := d) hp0 hq0 hpq n s).le
    calc _ = (Real.sqrt (edgeMu d p q n s) * Real.sqrt (edgeMu d p q n s)) *
          edgeX d p q n s ^ 4 := by ring
      _ = _ := by rw [hsq]
  have hr1 : ∑ s : DTree d n, (Real.sqrt (edgeMu d p q n s) * edgeX d p q n s) ^ 2 =
      edgeM2 d p q n := by
    unfold edgeM2 edgePhiX
    refine Finset.sum_congr rfl fun s _ => by
      rw [mul_pow, Real.sq_sqrt (edgeMu_pos (d := d) hp0 hq0 hpq n s).le]
  have hr2 : ∑ s : DTree d n, (Real.sqrt (edgeMu d p q n s) * edgeX d p q n s ^ 3) ^ 2 =
      edgeM6 d p q n := by
    unfold edgeM6 edgePhiX
    refine Finset.sum_congr rfl fun s _ => by
      rw [mul_pow, Real.sq_sqrt (edgeMu_pos (d := d) hp0 hq0 hpq n s).le]; ring
  rw [hlhs, hr1, hr2] at hcs; exact hcs

/-- Exact zero-mean gauge polynomial `g₆(t, x) = 6 x⁵ + 6 t x⁶ - 5 x⁷` for `M₆`. -/
def gaugeG6 (t x : ℝ) : ℝ := 6 * x ^ 5 + 6 * t * x ^ 6 - 5 * x ^ 7

/-- Pure `x⁴ y²` quotient polynomial (12 terms) in the exact `F₆` numerator decomposition. -/
def poly6Pure (t x y : ℝ) : ℝ :=
  15 - 30 * x ^ 2 - 60 * x ^ 3 * y + 15 * x ^ 4 + 40 * x ^ 5 * y + 60 * t * y + 30 * t * x -
    30 * t * x ^ 3 - 60 * t * x ^ 4 * y + 60 * t ^ 2 * x * y + 15 * t ^ 2 * x ^ 2 +
    20 * t ^ 3 * x ^ 2 * y

/-- Balanced `x⁴ y⁴` quotient polynomial (27 terms) in the exact `F₆` numerator decomposition. -/
def poly6Mid (t x y : ℝ) : ℝ :=
  -60 * y ^ 4 + 45 * y ^ 6 - 30 * x * y ^ 5 + 24 * x * y ^ 7 - 6 * x ^ 2 * y ^ 6 +
    5 * x ^ 2 * y ^ 8 - 60 * x ^ 4 - 30 * x ^ 5 * y + 45 * x ^ 6 - 6 * x ^ 6 * y ^ 2 +
    24 * x ^ 7 * y + 5 * x ^ 8 * y ^ 2 - 60 * t * y ^ 5 - 30 * t * x * y ^ 6 -
    6 * t * x ^ 2 * y ^ 7 - 60 * t * x ^ 5 - 30 * t * x ^ 6 * y - 6 * t * x ^ 7 * y ^ 2 +
    90 * t ^ 2 + 60 * t ^ 3 * y + 60 * t ^ 3 * x + 15 * t ^ 4 * y ^ 2 +
    30 * t ^ 4 * x * y + 15 * t ^ 4 * x ^ 2 + 6 * t ^ 5 * x * y ^ 2 +
    6 * t ^ 5 * x ^ 2 * y + t ^ 6 * x ^ 2 * y ^ 2

lemma num6_decomp_eq (t x y : ℝ) :
    (x + y + t * x * y) ^ 6 -
      (1 + x * y) ^ 5 * (x ^ 6 + y ^ 6 + y * gaugeG6 t x + x * gaugeG6 t y) =
    x ^ 4 * y ^ 2 * poly6Pure t x y + x ^ 2 * y ^ 4 * poly6Pure t y x +
      x ^ 4 * y ^ 4 * poly6Mid t x y + 20 * x ^ 3 * y ^ 3 := by
  unfold gaugeG6 poly6Pure poly6Mid; ring

/-- Uniform compact-box bound `|(1 + xy) mergeX^6 - x^6 - y^6 - y g₆(x) - x g₆(y)| ≤
`C₆ * (x^4 y^2 + x^2 y^4)` on `triCompactBox` (zero manual casework!). -/
lemma exists_F6_box_bound :
    ∃ C6 ≥ (1 : ℝ), ∀ t x y : ℝ,
      0 ≤ t → t ≤ 2 → |x| ≤ 2 → |y| ≤ 2 → (1 / 4 : ℝ) ≤ 1 + x * y →
      |(1 + x * y) * mergeX t x y ^ 6 - x ^ 6 - y ^ 6 - y * gaugeG6 t x - x * gaugeG6 t y| ≤
        C6 * (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4) := by
  have hP_lip : BoxLip poly6Pure := by
    have hmon : ∀ (c : ℝ) (a b k : ℕ), BoxLip (fun t x y => c * t ^ a * x ^ b * y ^ k) :=
      fun c a b k =>
        boxLip_mul (boxLip_mul (boxLip_mul (boxLip_const c) (boxLip_pow boxLip_t a))
          (boxLip_pow boxLip_x b)) (boxLip_pow boxLip_y k)
    have h1 := boxLip_add (boxLip_add (boxLip_add (boxLip_add (hmon 15 0 0 0) (hmon (-30) 0 2 0))
      (hmon (-60) 0 3 1)) (hmon 15 0 4 0)) (hmon 40 0 5 1)
    have h2 := boxLip_add (boxLip_add (boxLip_add (boxLip_add h1 (hmon 60 1 0 1))
      (hmon 30 1 1 0)) (hmon (-30) 1 3 0)) (hmon (-60) 1 4 1)
    have h3 := boxLip_add (boxLip_add (boxLip_add h2 (hmon 60 2 1 1)) (hmon 15 2 2 0))
      (hmon 20 3 2 1)
    convert h3 using 1
    ext t x y; unfold poly6Pure; ring
  have hM_lip : BoxLip poly6Mid := by
    have hmon : ∀ (c : ℝ) (a b k : ℕ), BoxLip (fun t x y => c * t ^ a * x ^ b * y ^ k) :=
      fun c a b k =>
        boxLip_mul (boxLip_mul (boxLip_mul (boxLip_const c) (boxLip_pow boxLip_t a))
          (boxLip_pow boxLip_x b)) (boxLip_pow boxLip_y k)
    have h1 := boxLip_add (boxLip_add (boxLip_add (boxLip_add (boxLip_add
      (hmon (-60) 0 0 4) (hmon 45 0 0 6)) (hmon (-30) 0 1 5)) (hmon 24 0 1 7))
      (hmon (-6) 0 2 6)) (hmon 5 0 2 8)
    have h2 := boxLip_add (boxLip_add (boxLip_add (boxLip_add (boxLip_add (boxLip_add
      h1 (hmon (-60) 0 4 0)) (hmon (-30) 0 5 1)) (hmon 45 0 6 0)) (hmon (-6) 0 6 2))
      (hmon 24 0 7 1)) (hmon 5 0 8 2)
    have h3 := boxLip_add (boxLip_add (boxLip_add (boxLip_add (boxLip_add (boxLip_add
      h2 (hmon (-60) 1 0 5)) (hmon (-30) 1 1 6)) (hmon (-6) 1 2 7)) (hmon (-60) 1 5 0))
      (hmon (-30) 1 6 1)) (hmon (-6) 1 7 2)
    have h4 := boxLip_add (boxLip_add (boxLip_add (boxLip_add (boxLip_add (boxLip_add
      h3 (hmon 90 2 0 0)) (hmon 60 3 0 1)) (hmon 60 3 1 0)) (hmon 15 4 0 2))
      (hmon 30 4 1 1)) (hmon 15 4 2 0)
    have h5 := boxLip_add (boxLip_add (boxLip_add h4 (hmon 6 5 1 2)) (hmon 6 5 2 1))
      (hmon 1 6 2 2)
    convert h5 using 1
    ext t x y; unfold poly6Mid; ring
  obtain ⟨MP, hMP0, hMP⟩ := hP_lip.1
  obtain ⟨MM, hMM0, hMM⟩ := hM_lip.1
  set C6 : ℝ := 1024 * MP + 4 * (1024 * MM) + 10240 + 1
  refine ⟨C6, by dsimp [C6]; linarith, fun t x y ht0 ht2 hx hy hD => ?_⟩
  have hD_pos : 0 < 1 + x * y := by linarith
  have hexact : (1 + x * y) * mergeX t x y ^ 6 - x ^ 6 - y ^ 6 -
      y * gaugeG6 t x - x * gaugeG6 t y =
      x ^ 4 * y ^ 2 * (poly6Pure t x y / (1 + x * y) ^ 5) +
      x ^ 2 * y ^ 4 * (poly6Pure t y x / (1 + x * y) ^ 5) +
      x ^ 4 * y ^ 4 * (poly6Mid t x y / (1 + x * y) ^ 5) +
      20 * x ^ 3 * y ^ 3 / (1 + x * y) ^ 5 := by
    have hnum := num6_decomp_eq t x y
    unfold mergeX
    have h1 : (1 + x * y) * ((x + y + t * x * y) / (1 + x * y)) ^ 6 - x ^ 6 - y ^ 6 -
        y * gaugeG6 t x - x * gaugeG6 t y =
        ((x + y + t * x * y) ^ 6 -
          (1 + x * y) ^ 5 * (x ^ 6 + y ^ 6 + y * gaugeG6 t x + x * gaugeG6 t y)) /
          (1 + x * y) ^ 5 := by field_simp [hD_pos.ne']; ring
    rw [h1, hnum]; field_simp [hD_pos.ne']
  rw [hexact]
  have hD5 : (1 / 1024 : ℝ) ≤ (1 + x * y) ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) hD 5; norm_num at this; exact this
  have hP1 : |poly6Pure t x y / (1 + x * y) ^ 5| ≤ 1024 * MP := by
    rw [abs_div, abs_of_pos (pow_pos hD_pos 5), div_le_iff₀ (pow_pos hD_pos 5)]
    exact (hMP t x y ht0 ht2 hx hy hD).trans (by nlinarith)
  have hP2 : |poly6Pure t y x / (1 + x * y) ^ 5| ≤ 1024 * MP := by
    rw [abs_div, abs_of_pos (pow_pos hD_pos 5), div_le_iff₀ (pow_pos hD_pos 5)]
    exact (hMP t y x ht0 ht2 hy hx (by linarith [mul_comm x y])).trans (by nlinarith)
  have hM1 : |poly6Mid t x y / (1 + x * y) ^ 5| ≤ 1024 * MM := by
    rw [abs_div, abs_of_pos (pow_pos hD_pos 5), div_le_iff₀ (pow_pos hD_pos 5)]
    exact (hMM t x y ht0 ht2 hx hy hD).trans (by nlinarith)
  have hx2_le4 : x ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  have hy2_le4 : y ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
  have h33 : |x ^ 3 * y ^ 3| ≤ (1 / 2 : ℝ) * (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4) := by
    rw [abs_mul, abs_pow, abs_pow]
    have hsq : 0 ≤ (|x| ^ 2 * |y| - |x| * |y| ^ 2) ^ 2 := sq_nonneg _
    have hid : (|x| ^ 2 * |y| - |x| * |y| ^ 2) ^ 2 =
        |x| ^ 4 * |y| ^ 2 + |x| ^ 2 * |y| ^ 4 - 2 * (|x| ^ 3 * |y| ^ 3) := by ring
    have hx4 : |x| ^ 4 = x ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
    have hy4 : |y| ^ 4 = y ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
    rw [hid, hx4, hy4, sq_abs, sq_abs] at hsq; linarith
  have h44 : x ^ 4 * y ^ 4 ≤ 4 * (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4) := by
    have h1 := mul_le_mul_of_nonneg_left hy2_le4 (show 0 ≤ x ^ 4 * y ^ 2 by positivity)
    linarith [h1, show 0 ≤ x ^ 2 * y ^ 4 by positivity,
      show x ^ 4 * y ^ 2 * y ^ 2 = x ^ 4 * y ^ 4 by ring]
  have ht1 : |x ^ 4 * y ^ 2 * (poly6Pure t x y / (1 + x * y) ^ 5)| ≤
      1024 * MP * (x ^ 4 * y ^ 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hP1 (show 0 ≤ x ^ 4 * y ^ 2 by positivity),
      show x ^ 4 * y ^ 2 * (1024 * MP) = 1024 * MP * (x ^ 4 * y ^ 2) by ring]
  have ht2 : |x ^ 2 * y ^ 4 * (poly6Pure t y x / (1 + x * y) ^ 5)| ≤
      1024 * MP * (x ^ 2 * y ^ 4) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hP2 (show 0 ≤ x ^ 2 * y ^ 4 by positivity),
      show x ^ 2 * y ^ 4 * (1024 * MP) = 1024 * MP * (x ^ 2 * y ^ 4) by ring]
  have ht3 : |x ^ 4 * y ^ 4 * (poly6Mid t x y / (1 + x * y) ^ 5)| ≤
      4 * (1024 * MM) * (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hM1 (show 0 ≤ x ^ 4 * y ^ 4 by positivity)
    have h2 := mul_le_mul_of_nonneg_left h44 (show 0 ≤ 1024 * MM by positivity)
    linarith [h1, h2,
      show x ^ 4 * y ^ 4 * (1024 * MM) = 1024 * MM * (x ^ 4 * y ^ 4) by ring,
      show 1024 * MM * (4 * (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4)) =
        4 * (1024 * MM) * (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4) by ring]
  have ht4 : |20 * x ^ 3 * y ^ 3 / (1 + x * y) ^ 5| ≤
      10240 * (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4) := by
    rw [abs_div, abs_of_pos (pow_pos hD_pos 5), div_le_iff₀ (pow_pos hD_pos 5)]
    rw [show 20 * x ^ 3 * y ^ 3 = 20 * (x ^ 3 * y ^ 3) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 20)]
    have hnn : 0 ≤ x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 := by positivity
    nlinarith [h33, hD5, hnn]
  have htri1 := abs_add_le
    (x ^ 4 * y ^ 2 * (poly6Pure t x y / (1 + x * y) ^ 5) +
      x ^ 2 * y ^ 4 * (poly6Pure t y x / (1 + x * y) ^ 5) +
      x ^ 4 * y ^ 4 * (poly6Mid t x y / (1 + x * y) ^ 5))
    (20 * x ^ 3 * y ^ 3 / (1 + x * y) ^ 5)
  have htri2 := abs_add_le
    (x ^ 4 * y ^ 2 * (poly6Pure t x y / (1 + x * y) ^ 5) +
      x ^ 2 * y ^ 4 * (poly6Pure t y x / (1 + x * y) ^ 5))
    (x ^ 4 * y ^ 4 * (poly6Mid t x y / (1 + x * y) ^ 5))
  have htri3 := abs_add_le
    (x ^ 4 * y ^ 2 * (poly6Pure t x y / (1 + x * y) ^ 5))
    (x ^ 2 * y ^ 4 * (poly6Pure t y x / (1 + x * y) ^ 5))
  dsimp [C6]; nlinarith [show 0 ≤ x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 by positivity]

/-- Exact zero-mean-gauged binary-merge sixth-moment defect bound! -/
lemma ladderD_k6_abs_le {d : ℕ} {p q C6 : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hqp : q ≤ p) (h4q : p ≤ 4 * q) (hθ34 : 1 - p - q ≤ 3 / 4)
    (hC6 : ∀ t x y : ℝ, 0 ≤ t → t ≤ 2 → |x| ≤ 2 → |y| ≤ 2 → (1 / 4 : ℝ) ≤ 1 + x * y →
      |(1 + x * y) * mergeX t x y ^ 6 - x ^ 6 - y ^ 6 - y * gaugeG6 t x - x * gaugeG6 t y| ≤
        C6 * (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4)) (n k : ℕ) :
    |ladderD d p q n k 6| ≤
      C6 * (ladderMk d p q n k 4 * edgeM2 d p q n + ladderMk d p q n k 2 * edgeM4 d p q n) := by
  have ⟨hA1, hA0⟩ := ladderMu_sum_and_mean (d := d) hp0 hq0 hpq n k
  have hB1 := sum_edgeMu (d := d) hp0 hq0 n
  have hB0 := sum_edgeMu_mul_edgeX (d := d) hp0 hq0 hpq n
  have hsum_eq : ladderD d p q n k 6 =
      ∑ a : LadderState d n k, ∑ b : DTree d n,
        ladderMu d p q n k a * edgeMu d p q n b *
          ((1 + ladderX d p q n k a * edgeX d p q n b) *
              mergeX (statT p q) (ladderX d p q n k a) (edgeX d p q n b) ^ 6 -
            ladderX d p q n k a ^ 6 - edgeX d p q n b ^ 6 -
            edgeX d p q n b * gaugeG6 (statT p q) (ladderX d p q n k a) -
            ladderX d p q n k a * gaugeG6 (statT p q) (edgeX d p q n b)) := by
    have hM6_succ : ladderMk d p q n (k + 1) 6 =
        ∑ a : LadderState d n k, ∑ b : DTree d n,
          ladderMu d p q n k a * edgeMu d p q n b *
            ((1 + ladderX d p q n k a * edgeX d p q n b) *
              mergeX (statT p q) (ladderX d p q n k a) (edgeX d p q n b) ^ 6) := by
      unfold ladderMk
      dsimp only [LadderState]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have ⟨hμ_eq, hx_eq⟩ := ladderMu_X_succ (d := d) hp0 hq0 hpq n k a b
      rw [hμ_eq, hx_eq]; unfold mergeD; ring
    have hg1 : ∑ a : LadderState d n k, ∑ b : DTree d n,
        ladderMu d p q n k a * edgeMu d p q n b *
          (edgeX d p q n b * gaugeG6 (statT p q) (ladderX d p q n k a)) = 0 := by
      have hrew : ∀ a b, ladderMu d p q n k a * edgeMu d p q n b *
          (edgeX d p q n b * gaugeG6 (statT p q) (ladderX d p q n k a)) =
          (ladderMu d p q n k a * gaugeG6 (statT p q) (ladderX d p q n k a)) *
          (edgeMu d p q n b * edgeX d p q n b) := fun _ _ => by ring
      simp_rw [hrew, ← Finset.mul_sum, hB0, mul_zero, Finset.sum_const_zero]
    have hg2 : ∑ a : LadderState d n k, ∑ b : DTree d n,
        ladderMu d p q n k a * edgeMu d p q n b *
          (ladderX d p q n k a * gaugeG6 (statT p q) (edgeX d p q n b)) = 0 := by
      have hrew : ∀ a b, ladderMu d p q n k a * edgeMu d p q n b *
          (ladderX d p q n k a * gaugeG6 (statT p q) (edgeX d p q n b)) =
          (ladderMu d p q n k a * ladderX d p q n k a) *
          (edgeMu d p q n b * gaugeG6 (statT p q) (edgeX d p q n b)) := fun _ _ => by ring
      simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul, hA0, zero_mul]
    have hxa : ∑ a : LadderState d n k, ∑ b : DTree d n,
        ladderMu d p q n k a * edgeMu d p q n b * ladderX d p q n k a ^ 6 =
        ladderMk d p q n k 6 := by
      have hrew : ∀ a b, ladderMu d p q n k a * edgeMu d p q n b * ladderX d p q n k a ^ 6 =
          (ladderMu d p q n k a * ladderX d p q n k a ^ 6) * edgeMu d p q n b := fun _ _ => by ring
      simp_rw [hrew, ← Finset.mul_sum, hB1, mul_one]; rfl
    have hyb : ∑ a : LadderState d n k, ∑ b : DTree d n,
        ladderMu d p q n k a * edgeMu d p q n b * edgeX d p q n b ^ 6 =
        edgePhiX d p q (fun x => x ^ 6) n := by
      have hrew : ∀ a b, ladderMu d p q n k a * edgeMu d p q n b * edgeX d p q n b ^ 6 =
          ladderMu d p q n k a * (edgeMu d p q n b * edgeX d p q n b ^ 6) := fun _ _ => by ring
      simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul, hA1, one_mul]; rfl
    unfold ladderD
    rw [hM6_succ, ← hxa, ← hyb]
    have hsub : ∀ a b, ladderMu d p q n k a * edgeMu d p q n b *
        ((1 + ladderX d p q n k a * edgeX d p q n b) *
            mergeX (statT p q) (ladderX d p q n k a) (edgeX d p q n b) ^ 6 -
          ladderX d p q n k a ^ 6 - edgeX d p q n b ^ 6 -
          edgeX d p q n b * gaugeG6 (statT p q) (ladderX d p q n k a) -
          ladderX d p q n k a * gaugeG6 (statT p q) (edgeX d p q n b)) =
        ladderMu d p q n k a * edgeMu d p q n b *
            ((1 + ladderX d p q n k a * edgeX d p q n b) *
              mergeX (statT p q) (ladderX d p q n k a) (edgeX d p q n b) ^ 6) -
        ladderMu d p q n k a * edgeMu d p q n b * ladderX d p q n k a ^ 6 -
        ladderMu d p q n k a * edgeMu d p q n b * edgeX d p q n b ^ 6 -
        ladderMu d p q n k a * edgeMu d p q n b *
          (edgeX d p q n b * gaugeG6 (statT p q) (ladderX d p q n k a)) -
        ladderMu d p q n k a * edgeMu d p q n b *
          (ladderX d p q n k a * gaugeG6 (statT p q) (edgeX d p q n b)) := fun _ _ => by ring
    simp_rw [hsub, Finset.sum_sub_distrib, hg1, hg2]; ring
  rw [hsum_eq]
  calc |∑ a, ∑ b, _|
      ≤ ∑ a, ∑ b, ladderMu d p q n k a * edgeMu d p q n b *
          (C6 * (ladderX d p q n k a ^ 4 * edgeX d p q n b ^ 2 +
            ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 4)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_))
        have hb := tricritical_box_bounds (d := d) hp0 hq0 hpq hqp h4q hθ34 n k a b
        have hμ := mul_nonneg (ladderMu_pos (d := d) hp0 hq0 hpq n k a).le
          (edgeMu_pos (d := d) hp0 hq0 hpq n b).le
        rw [abs_mul, abs_of_nonneg hμ]
        exact mul_le_mul_of_nonneg_left
          (hC6 _ _ _ hb.2.2.1 hb.2.2.2.1 hb.1 hb.2.1 hb.2.2.2.2) hμ
    _ = C6 * (ladderMk d p q n k 4 * edgeM2 d p q n +
          ladderMk d p q n k 2 * edgeM4 d p q n) := by
        have hrew : ∀ a b, ladderMu d p q n k a * edgeMu d p q n b *
            (C6 * (ladderX d p q n k a ^ 4 * edgeX d p q n b ^ 2 +
              ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 4)) =
            C6 * ((ladderMu d p q n k a * ladderX d p q n k a ^ 4) *
                (edgeMu d p q n b * edgeX d p q n b ^ 2) +
              (ladderMu d p q n k a * ladderX d p q n k a ^ 2) *
                (edgeMu d p q n b * edgeX d p q n b ^ 4)) := fun _ _ => by ring
        simp_rw [hrew, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul]; rfl

/-- **4-Line 8th-Order Pointwise Upper Bound on `x^2 y^2 kernQ2(t, x, y)`:**
Exact mirror of `kernQ2_eighth_lower`:
`x^2 y^2 kernQ2(t, x, y) ≤ (t^2 - 2) x^2 y^2 - 2 t (x^3 y^2 + x^2 y^3)`
`  + (1 + 2 η + (t^2 - 2)/2) (x^4 y^2 + x^2 y^4) + (104 + 10 / η) x^4 y^4`. -/
lemma kernQ2_eighth_upper {t x y η : ℝ} (hη : 0 < η) (ht0 : 0 ≤ t) (ht2 : t ≤ 2)
    (hε : 0 ≤ t ^ 2 - 2) (hx : |x| ≤ 2) (hy : |y| ≤ 2) (hD : (1 / 4 : ℝ) ≤ 1 + x * y) :
    x ^ 2 * y ^ 2 * kernQ2 t x y ≤
      (t ^ 2 - 2) * (x ^ 2 * y ^ 2) - 2 * t * (x ^ 3 * y ^ 2 + x ^ 2 * y ^ 3) +
      (1 + 2 * η + (t ^ 2 - 2) / 2) * (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4) +
      (104 + 10 / η) * (x ^ 4 * y ^ 4) := by
  have hD_pos : 0 < 1 + x * y := by linarith
  have hexact : x ^ 2 * y ^ 2 * kernQ2 t x y =
      (t ^ 2 - 2) * (x ^ 2 * y ^ 2) - 2 * t * (x ^ 3 * y ^ 2 + x ^ 2 * y ^ 3) +
      (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4) - (t ^ 2 - 2) * (x ^ 3 * y ^ 3) +
      2 * t * (x ^ 4 * y ^ 3 + x ^ 3 * y ^ 4) - (x ^ 5 * y ^ 3 + x ^ 3 * y ^ 5) +
      x ^ 4 * y ^ 4 * (t ^ 2 - 2 - 2 * t * (x + y) + x ^ 2 + y ^ 2) / (1 + x * y) := by
    unfold kernQ2; field_simp [hD_pos.ne']; ring
  rw [hexact]
  have h1 : -((t ^ 2 - 2) * (x ^ 3 * y ^ 3)) ≤
      ((t ^ 2 - 2) / 2) * (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4) := by
    have hxy : -(x ^ 3 * y ^ 3) ≤ (1 / 2 : ℝ) * (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4) := by
      have : 0 ≤ x ^ 2 * y ^ 2 * (x + y) ^ 2 := by positivity
      linarith [show x ^ 2 * y ^ 2 * (x + y) ^ 2 = x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 + 2 * x ^ 3 * y ^ 3
        by ring]
    have hm := mul_le_mul_of_nonneg_left hxy hε
    linarith
  have hamgm : ∀ (c u v : ℝ), c * u ^ 4 * v ^ 3 ≤ η * (u ^ 4 * v ^ 2) +
      (c ^ 2 / (4 * η)) * (u ^ 4 * v ^ 4) := fun c u v => by
    have hsq : 0 ≤ (2 * η * u ^ 2 * v - c * u ^ 2 * v ^ 2) ^ 2 / (4 * η) := by positivity
    have hid : (2 * η * u ^ 2 * v - c * u ^ 2 * v ^ 2) ^ 2 / (4 * η) =
        η * (u ^ 4 * v ^ 2) - c * u ^ 4 * v ^ 3 + (c ^ 2 / (4 * η)) * (u ^ 4 * v ^ 4) := by
      field_simp [hη.ne']; ring
    linarith
  have h2a : 2 * t * (x ^ 4 * y ^ 3) ≤ η * (x ^ 4 * y ^ 2) + (4 / η) * (x ^ 4 * y ^ 4) := by
    have h := hamgm (2 * t) x y
    have hc : (2 * t) ^ 2 / (4 * η) ≤ 4 / η := by
      rw [show (2 * t) ^ 2 / (4 * η) = t ^ 2 / η by field_simp [hη.ne']; ring]
      exact div_le_div_of_nonneg_right (by nlinarith only [ht0, ht2]) hη.le
    have hm := mul_le_mul_of_nonneg_right hc (show 0 ≤ x ^ 4 * y ^ 4 by positivity)
    linarith [h, hm, show 2 * t * x ^ 4 * y ^ 3 = 2 * t * (x ^ 4 * y ^ 3) by ring]
  have h2b : 2 * t * (x ^ 3 * y ^ 4) ≤ η * (x ^ 2 * y ^ 4) + (4 / η) * (x ^ 4 * y ^ 4) := by
    have h := hamgm (2 * t) y x
    have hc : (2 * t) ^ 2 / (4 * η) ≤ 4 / η := by
      rw [show (2 * t) ^ 2 / (4 * η) = t ^ 2 / η by field_simp [hη.ne']; ring]
      exact div_le_div_of_nonneg_right (by nlinarith only [ht0, ht2]) hη.le
    have hm := mul_le_mul_of_nonneg_right hc (show 0 ≤ y ^ 4 * x ^ 4 by positivity)
    linarith [h, hm, show 2 * t * y ^ 4 * x ^ 3 = 2 * t * (x ^ 3 * y ^ 4) by ring,
      show y ^ 4 * x ^ 2 = x ^ 2 * y ^ 4 by ring, show y ^ 4 * x ^ 4 = x ^ 4 * y ^ 4 by ring]
  have h3a : -(x ^ 5 * y ^ 3) ≤ η * (x ^ 4 * y ^ 2) + (1 / η) * (x ^ 4 * y ^ 4) := by
    have h := hamgm (-x) x y
    have hsq : (-x) ^ 2 ≤ 4 := by rw [neg_sq, ← sq_abs]; nlinarith only [hx, abs_nonneg x]
    have hc : (-x) ^ 2 / (4 * η) ≤ 1 / η := by
      rw [show (1 : ℝ) / η = 4 / (4 * η) by field_simp [hη.ne']]
      exact div_le_div_of_nonneg_right hsq (by positivity)
    have hrew : -x * x ^ 4 * y ^ 3 = -(x ^ 5 * y ^ 3) := by ring
    rw [hrew] at h
    linarith [h, mul_le_mul_of_nonneg_right hc (show 0 ≤ x ^ 4 * y ^ 4 by positivity)]
  have h3b : -(x ^ 3 * y ^ 5) ≤ η * (x ^ 2 * y ^ 4) + (1 / η) * (x ^ 4 * y ^ 4) := by
    have h := hamgm (-y) y x
    have hsq : (-y) ^ 2 ≤ 4 := by rw [neg_sq, ← sq_abs]; nlinarith only [hy, abs_nonneg y]
    have hc : (-y) ^ 2 / (4 * η) ≤ 1 / η := by
      rw [show (1 : ℝ) / η = 4 / (4 * η) by field_simp [hη.ne']]
      exact div_le_div_of_nonneg_right hsq (by positivity)
    have hrew : -y * y ^ 4 * x ^ 3 = -(x ^ 3 * y ^ 5) := by ring
    rw [hrew] at h
    linarith [h, mul_le_mul_of_nonneg_right hc (show 0 ≤ y ^ 4 * x ^ 4 by positivity),
      show y ^ 4 * x ^ 2 = x ^ 2 * y ^ 4 by ring, show y ^ 4 * x ^ 4 = x ^ 4 * y ^ 4 by ring]
  have h4 : x ^ 4 * y ^ 4 * (t ^ 2 - 2 - 2 * t * (x + y) + x ^ 2 + y ^ 2) / (1 + x * y) ≤
      104 * (x ^ 4 * y ^ 4) := by
    have hnum_le : t ^ 2 - 2 - 2 * t * (x + y) + x ^ 2 + y ^ 2 ≤ 26 := by
      have hxy : -4 ≤ x + y := by linarith [(abs_le.mp hx).1, (abs_le.mp hy).1]
      have hx2 : x ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith only [hx, abs_nonneg x]
      have hy2 : y ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith only [hy, abs_nonneg y]
      nlinarith only [ht0, ht2, hxy, hx2, hy2]
    rw [div_le_iff₀ hD_pos]
    have hfac : 26 ≤ 104 * (1 + x * y) := by linarith
    have hm := mul_le_mul_of_nonneg_left (hnum_le.trans hfac)
      (show 0 ≤ x ^ 4 * y ^ 4 by positivity)
    linarith [hm, show x ^ 4 * y ^ 4 * (104 * (1 + x * y)) =
      104 * (x ^ 4 * y ^ 4) * (1 + x * y) by ring]
  have hd1 : 2 * t * (x ^ 4 * y ^ 3 + x ^ 3 * y ^ 4) =
      2 * t * (x ^ 4 * y ^ 3) + 2 * t * (x ^ 3 * y ^ 4) := by ring
  have hd2 : (1 + 2 * η + (t ^ 2 - 2) / 2) * (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4) =
      (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4) + 2 * η * (x ^ 4 * y ^ 2) + 2 * η * (x ^ 2 * y ^ 4) +
      ((t ^ 2 - 2) / 2) * (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4) := by ring
  have hd3 : (104 + 10 / η) * (x ^ 4 * y ^ 4) =
      104 * (x ^ 4 * y ^ 4) + 2 * ((4 / η) * (x ^ 4 * y ^ 4)) +
      2 * ((1 / η) * (x ^ 4 * y ^ 4)) := by ring
  linarith [h1, h2a, h2b, h3a, h3b, h4, hd1, hd2, hd3]

/-! ### Part III: Uniform All-`d` (`d ≥ 2`) 4-Moment Phase-2 Exact-Curvature Contraction -/

set_option maxHeartbeats 1200000 in
-- Four-moment `(M₂, M₃, M₄, M₆)` ladder cancellation needs extra heartbeats.
/-- **One-Step Uniform All-`d` (`d ≥ 2`) 4-Moment `(M₂, M₃, M₄, M₆)` Phase-2 Contraction:**
Without ANY kurtosis ratio assumption `M₄ ≤ R_max M₂`, whenever `0 < V ≤ M_trap`,
`log Ψ₂(n + 1) - log Ψ₂(n) ≤ -Δ + ((d-1)/2)(d θ²) ε V - A_up V² - B_F F`! -/
private lemma phase2_four_moment_step_all_d {d : ℕ} (hd : 2 ≤ d)
    {p q η η4 C2 C3 C4 C6 cF α3 α4 α6 E3_err E4_err A_main err_V2 err_F : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hqp : q ≤ p) (h4q : p ≤ 4 * q)
    (hθ34 : 1 - p - q ≤ 3 / 4) (hθ_pos : 0 < 1 - p - q)
    (hks_hi : (d : ℝ) * (1 - p - q) ^ 2 ≤ 1)
    (hε0 : 0 ≤ statT p q ^ 2 - 2) (hε_le : statT p q ^ 2 - 2 ≤ 1 / 4)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 8) (hη4_pos : 0 < η4)
    (hC2 : 1 ≤ C2) (hC3 : 1 ≤ C3) (hC4 : 1 ≤ C4) (hC6 : 1 ≤ C6)
    (hK : ∀ t x y : ℝ, 0 ≤ t → t ≤ 2 → |x| ≤ 2 → |y| ≤ 2 → (1 / 4 : ℝ) ≤ 1 + x * y →
      |kernQ2 t x y| ≤ C2 ∧ |kernQ3 t x y - 6 * t| ≤ C3 * (|x| + |y|) ∧
      |kernQ4 t x y - 6| ≤ C4 * (|x| + |y|))
    (hK6 : ∀ t x y : ℝ, 0 ≤ t → t ≤ 2 → |x| ≤ 2 → |y| ≤ 2 → (1 / 4 : ℝ) ≤ 1 + x * y →
      |(1 + x * y) * mergeX t x y ^ 6 - x ^ 6 - y ^ 6 - y * gaugeG6 t x - x * gaugeG6 t y| ≤
        C6 * (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4))
    (n : ℕ) (hV_pos : 0 < edgeM2 d p q n) (hV'_pos : 0 < edgeM2 d p q (n + 1))
    (hV_small : 2 * (d : ℝ) * C2 * edgeM2 d p q n ≤ 1)
    (h1m3 : 0 < 1 - (d : ℝ) * (1 - p - q) ^ 3)
    (h1m4 : 0 < 1 - (d : ℝ) * (1 - p - q) ^ 4)
    (h1m6 : 0 < 1 - (d : ℝ) * (1 - p - q) ^ 6)
    (hcF_eq : cF = 1 + 2 * η + (statT p q ^ 2 - 2) / 2)
    (hα3_eq : α3 = -(2 * statT p q * ((d : ℝ) - 1) * ((d : ℝ) * (1 - p - q) ^ 2)) /
      (1 - (d : ℝ) * (1 - p - q) ^ 3))
    (hα4_eq : α4 = (cF * ((d : ℝ) - 1) * ((d : ℝ) * (1 - p - q) ^ 2)) /
      (1 - (d : ℝ) * (1 - p - q) ^ 4) + η4)
    (hα6_eq : α6 = (104 + 10 / η) * (d : ℝ) / (1 - (d : ℝ) * (1 - p - q) ^ 6))
    (hE3_eq : E3_err = 24 * (d : ℝ) ^ 2 * C2 * edgeM2 d p q n +
      C3 * (2 * (d : ℝ) + 2 * (d : ℝ) ^ 2 * (6 + 4 * C4)) * Real.sqrt (edgeM2 d p q n))
    (hE4_eq : E4_err = 12 * (d : ℝ) ^ 2 * C2 * edgeM2 d p q n +
      C4 * (2 * (d : ℝ) + 2 * (d : ℝ) ^ 2 * (6 + 4 * C4)) * Real.sqrt (edgeM2 d p q n))
    (hAmain_eq : A_main =
      3 * ((d : ℝ) - 1) * ((d : ℝ) - 2) * ((d : ℝ) * (1 - p - q) ^ 2) *
        ((2 * statT p q ^ 2 - cF) / 3) -
      α3 * (3 * statT p q * (d : ℝ) * ((d : ℝ) - 1) * (1 - p - q) ^ 3) -
      α4 * (3 * (d : ℝ) * ((d : ℝ) - 1) * (1 - p - q) ^ 4))
    (herrV2_eq : err_V2 =
      2 * (d : ℝ) ^ 3 * C2 * (statT p q ^ 2 - 2) +
      6 * (d : ℝ) ^ 3 * (E3_err + E4_err + 4 * (d : ℝ) * C2 * Real.sqrt (edgeM2 d p q n)) +
      (|α3| * E3_err + |α4| * E4_err) * (d : ℝ) +
      2 * α6 * (d : ℝ) ^ 3 * C6 * (6 + 4 * C4) * edgeM2 d p q n)
    (herrF_eq : err_F =
      6 * (d : ℝ) ^ 3 * (E3_err + E4_err + 4 * (d : ℝ) * C2 * Real.sqrt (edgeM2 d p q n)) +
      4 * (d : ℝ) ^ 3 * C2 * edgeM2 d p q n +
      2 * (104 + 10 / η) * (d : ℝ) ^ 3 * (6 + 4 * C4) * edgeM2 d p q n +
      (|α3| * E3_err + |α4| * E4_err) * (d : ℝ) +
      3 * α6 * (d : ℝ) ^ 2 * C6 * edgeM2 d p q n) :
    (Real.log (edgeM2 d p q (n + 1)) + α3 * edgeM3 d p q (n + 1) +
        α4 * edgeM4 d p q (n + 1) + α6 * edgeM6 d p q (n + 1)) -
      (Real.log (edgeM2 d p q n) + α3 * edgeM3 d p q n +
        α4 * edgeM4 d p q n + α6 * edgeM6 d p q n) ≤
      -(1 - (d : ℝ) * (1 - p - q) ^ 2) +
      (((d : ℝ) - 1) / 2) * ((d : ℝ) * (1 - p - q) ^ 2) * (statT p q ^ 2 - 2) * edgeM2 d p q n -
      (A_main - err_V2) * edgeM2 d p q n ^ 2 -
      (η4 * (1 - (d : ℝ) * (1 - p - q) ^ 4) - err_F) * edgeM4 d p q n := by
  set θ := 1 - p - q
  set t := statT p q
  set ε := t ^ 2 - 2
  set Δ := 1 - (d : ℝ) * θ ^ 2
  set V := edgeM2 d p q n
  set S := edgeM3 d p q n
  set F := edgeM4 d p q n
  set H := edgeM6 d p q n
  set C4_abs := 6 + 4 * C4
  set K_2 := 104 + 10 / η
  set K_cub := 2 * (d : ℝ) + 2 * (d : ℝ) ^ 2 * C4_abs
  have hd_pos : 0 < d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_r : (0 : ℝ) < d := by linarith
  have hdm1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have hdm1_c : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := Nat.cast_sub (by omega)
  have ht_box := tricritical_box_bounds (d := d) hp0 hq0 hpq hqp h4q hθ34 n 0
    (dTreeZero d n) (dTreeZero d n)
  have ht0 : 0 ≤ t := ht_box.2.2.1
  have ht2 : t ≤ 2 := ht_box.2.2.2.1
  have hV_nn : 0 ≤ V := hV_pos.le
  have hF_nn : 0 ≤ F := edgeM4_nonneg (d := d) hp0 hq0 hpq n
  have hH_nn : 0 ≤ H := edgeM6_nonneg (d := d) hp0 hq0 hpq n
  have hθ2_le1 : θ ^ 2 ≤ 1 := pow_le_one₀ hθ_pos.le (by linarith)
  have hθ3_le1 : θ ^ 3 ≤ 1 := pow_le_one₀ hθ_pos.le (by linarith)
  have hθ4_le1 : θ ^ 4 ≤ 1 := pow_le_one₀ hθ_pos.le (by linarith)
  have hθ6_le1 : θ ^ 6 ≤ 1 := pow_le_one₀ hθ_pos.le (by linarith)
  have hC4abs_pos : 1 ≤ C4_abs := by dsimp [C4_abs]; linarith
  have hK2_pos : 0 < K_2 := by dsimp [K_2]; positivity
  have hcF_lo : 1 ≤ cF := by rw [hcF_eq]; linarith
  have hcF_hi : cF ≤ 2 := by rw [hcF_eq]; linarith
  have hα3_neg : α3 ≤ 0 := by
    rw [hα3_eq]
    have hnum : 0 ≤ 2 * t * ((d : ℝ) - 1) * ((d : ℝ) * θ ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht0) hdm1) (by positivity)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) h1m3.le
  have hα4_pos : 0 < α4 := by rw [hα4_eq]; positivity
  have hα6_pos : 0 < α6 := by rw [hα6_eq]; positivity
  have hE3_nn : 0 ≤ E3_err := by rw [hE3_eq]; positivity
  have hE4_nn : 0 ≤ E4_err := by rw [hE4_eq]; positivity
  -- Step 1: Uniform ladder moment bounds without ANY `R_max` assumption!
  have hEst0 := ladder_moment_estimates_all_d hd hp0 hq0 hpq hqp h4q hθ34 hC2 hC3 hC4
    (by norm_num : (0 : ℝ) ≤ 4) hK n hV_small (by
      unfold edgeM4 edgeM2 edgePhiX; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      have hxb := (tricritical_box_bounds (d := d) hp0 hq0 hpq hqp h4q hθ34 n 0 s s).2.1
      have hx2 : edgeX d p q n s ^ 2 ≤ 4 := by
        rw [← sq_abs]; nlinarith only [hxb, abs_nonneg (edgeX d p q n s)]
      have hx4 : edgeX d p q n s ^ 4 ≤ 4 * edgeX d p q n s ^ 2 := by
        nlinarith only [hx2, sq_nonneg (edgeX d p q n s)]
      dsimp only
      linarith [mul_le_mul_of_nonneg_left hx4 (edgeMu_pos (d := d) hp0 hq0 hpq n s).le])
  have hM2_le : ∀ k < d, ladderMk d p q n k 2 ≤ 2 * (d : ℝ) * V := fun k hk => (hEst0.1 k hk).2.1
  have hM2_dev : ∀ k < d,
      |ladderMk d p q n k 2 - ((k : ℝ) + 1) * V| ≤ 2 * (d : ℝ) ^ 2 * C2 * V ^ 2 :=
    fun k hk => (hEst0.1 k hk).1
  have hD2_abs : ∀ k < d, |ladderD d p q n k 2| ≤ 2 * (d : ℝ) * C2 * V ^ 2 := fun k hk => by
    rw [ladderD_eq_sum_k2 hp0 hq0 hpq n k]
    calc |∑ a, ∑ b, _|
        ≤ ∑ a, ∑ b, C2 * (ladderMu d p q n k a * ladderX d p q n k a ^ 2) *
            (edgeMu d p q n b * edgeX d p q n b ^ 2) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_))
          have hb := tricritical_box_bounds (d := d) hp0 hq0 hpq hqp h4q hθ34 n k a b
          have hk2 := (hK _ _ _ hb.2.2.1 hb.2.2.2.1 hb.1 hb.2.1 hb.2.2.2.2).1
          have hμ_nn := mul_nonneg (ladderMu_pos (d := d) hp0 hq0 hpq n k a).le
            (edgeMu_pos (d := d) hp0 hq0 hpq n b).le
          have hsq_nn := mul_nonneg (sq_nonneg (ladderX d p q n k a)) (sq_nonneg (edgeX d p q n b))
          rw [abs_mul, abs_of_nonneg hμ_nn, abs_mul, abs_of_nonneg hsq_nn]
          have hm := mul_le_mul_of_nonneg_left hk2 (mul_nonneg hμ_nn hsq_nn)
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
      _ ≤ 2 * (d : ℝ) * C2 * V ^ 2 := by
          have hm := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hM2_le k hk) (show 0 ≤ C2 by linarith)) hV_nn
          linarith [hm, show C2 * (2 * (d : ℝ) * V) * V = 2 * (d : ℝ) * C2 * V ^ 2 by ring]
  have hD4_abs : ∀ k < d, |ladderD d p q n k 4| ≤ 2 * (d : ℝ) * C4_abs * V ^ 2 := fun k hk => by
    rw [ladderD_eq_sum_k4 hp0 hq0 hpq n k]
    calc |∑ a, ∑ b, _|
        ≤ ∑ a, ∑ b, C4_abs * (ladderMu d p q n k a * ladderX d p q n k a ^ 2) *
            (edgeMu d p q n b * edgeX d p q n b ^ 2) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_))
          have hb := tricritical_box_bounds (d := d) hp0 hq0 hpq hqp h4q hθ34 n k a b
          have hk4 := (hK _ _ _ hb.2.2.1 hb.2.2.2.1 hb.1 hb.2.1 hb.2.2.2.2).2.2
          have hq4 : |kernQ4 (statT p q) (ladderX d p q n k a) (edgeX d p q n b)| ≤ C4_abs := by
            have hsub := abs_sub_abs_le_abs_sub
              (kernQ4 (statT p q) (ladderX d p q n k a) (edgeX d p q n b)) 6
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 6)] at hsub
            have hm := mul_le_mul_of_nonneg_left
              (show |ladderX d p q n k a| + |edgeX d p q n b| ≤ 4 by linarith [hb.1, hb.2.1])
              (show 0 ≤ C4 by linarith)
            dsimp [C4_abs]; linarith [hsub, hk4, hm]
          have hμ_nn := mul_nonneg (ladderMu_pos (d := d) hp0 hq0 hpq n k a).le
            (edgeMu_pos (d := d) hp0 hq0 hpq n b).le
          have hsq_nn := mul_nonneg (sq_nonneg (ladderX d p q n k a)) (sq_nonneg (edgeX d p q n b))
          rw [abs_mul, abs_of_nonneg hμ_nn, abs_mul, abs_of_nonneg hsq_nn]
          have hm := mul_le_mul_of_nonneg_left hq4 (mul_nonneg hμ_nn hsq_nn)
          linarith [hm, show ladderMu d p q n k a * edgeMu d p q n b *
              (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2) * C4_abs =
            C4_abs * (ladderMu d p q n k a * ladderX d p q n k a ^ 2) *
              (edgeMu d p q n b * edgeX d p q n b ^ 2) by ring]
      _ = C4_abs * ladderMk d p q n k 2 * V := by
          have hrw : ∀ a b, C4_abs * (ladderMu d p q n k a * ladderX d p q n k a ^ 2) *
              (edgeMu d p q n b * edgeX d p q n b ^ 2) =
              C4_abs * ((ladderMu d p q n k a * ladderX d p q n k a ^ 2) *
                (edgeMu d p q n b * edgeX d p q n b ^ 2)) := fun _ _ => by ring
          simp_rw [hrw, ← Finset.mul_sum, ← Finset.sum_mul]
          change C4_abs * (ladderMk d p q n k 2 * V) = C4_abs * ladderMk d p q n k 2 * V; ring
      _ ≤ 2 * (d : ℝ) * C4_abs * V ^ 2 := by
          have hm := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hM2_le k hk) (show 0 ≤ C4_abs by linarith)) hV_nn
          linarith [hm, show C4_abs * (2 * (d : ℝ) * V) * V = 2 * (d : ℝ) * C4_abs * V ^ 2 by ring]
  have hM4_le : ∀ k < d, ladderMk d p q n k 4 ≤ (d : ℝ) * F + 2 * (d : ℝ) ^ 2 * C4_abs * V ^ 2 :=
    fun k hk => by
      rw [ladderMk_eq_telescope d p q n 4 k]
      change ((k : ℝ) + 1) * F + ∑ i ∈ Finset.range k, ladderD d p q n i 4 ≤ _
      have hk1 : (k : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hk
      have hsum : ∑ i ∈ Finset.range k, ladderD d p q n i 4 ≤
          2 * (d : ℝ) ^ 2 * C4_abs * V ^ 2 := by
        calc ∑ i ∈ Finset.range k, ladderD d p q n i 4
            ≤ ∑ _i ∈ Finset.range k, 2 * (d : ℝ) * C4_abs * V ^ 2 :=
              Finset.sum_le_sum fun i hi =>
                (le_abs_self _).trans (hD4_abs i (lt_trans (Finset.mem_range.mp hi) hk))
          _ = (k : ℝ) * (2 * (d : ℝ) * C4_abs * V ^ 2) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ 2 * (d : ℝ) ^ 2 * C4_abs * V ^ 2 := by
              have hkd : (k : ℝ) ≤ (d : ℝ) := by linarith
              have hm := mul_le_mul_of_nonneg_right hkd
                (show 0 ≤ 2 * (d : ℝ) * C4_abs * V ^ 2 by positivity)
              linarith [hm, show (d : ℝ) * (2 * (d : ℝ) * C4_abs * V ^ 2) =
                2 * (d : ℝ) ^ 2 * C4_abs * V ^ 2 by ring]
      have hF1 := mul_le_mul_of_nonneg_right hk1 hF_nn
      linarith [hsum, hF1]
  -- Step 2: `O(√V)(F + V²)` bounds on `D_k(3) - 6 t (k+1) V²` and `D_k(4) - 6 (k+1) V²`!
  have hY3_le : ∑ b : DTree d n, edgeMu d p q n b * |edgeX d p q n b| ^ 3 ≤
      Real.sqrt V * Real.sqrt F := by
    have hcs := sum_abs_cube_le_sqrt (edgeMu d p q n) (edgeX d p q n)
      (fun b => (edgeMu_pos (d := d) hp0 hq0 hpq n b).le)
    rw [← Real.sqrt_mul hV_nn]; exact hcs
  have hCub_comb : ∀ k < d,
      (∑ a : LadderState d n k, ladderMu d p q n k a * |ladderX d p q n k a| ^ 3) * V +
      ladderMk d p q n k 2 *
        (∑ b : DTree d n, edgeMu d p q n b * |edgeX d p q n b| ^ 3) ≤
      K_cub * Real.sqrt V * (F + V ^ 2) := fun k hk => by
    have ht2 : ladderMk d p q n k 2 *
        (∑ b : DTree d n, edgeMu d p q n b * |edgeX d p q n b| ^ 3) ≤
        (d : ℝ) * Real.sqrt V * (F + V ^ 2) := by
      have h1 : 2 * V * Real.sqrt F ≤ F + V ^ 2 := by
        nlinarith only [sq_nonneg (Real.sqrt F - V), Real.sq_sqrt hF_nn]
      have h2 := mul_le_mul (hM2_le k hk) hY3_le
        (Finset.sum_nonneg fun b _ =>
          mul_nonneg (edgeMu_pos (d := d) hp0 hq0 hpq n b).le (by positivity)) (by positivity)
      have hrew : 2 * (d : ℝ) * V * (Real.sqrt V * Real.sqrt F) =
          (d : ℝ) * Real.sqrt V * (2 * V * Real.sqrt F) := by ring
      have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (d : ℝ) * Real.sqrt V by positivity)
      linarith [h2, h3, hrew]
    have ht1 : (∑ a : LadderState d n k, ladderMu d p q n k a * |ladderX d p q n k a| ^ 3) * V ≤
        ((d : ℝ) + 2 * (d : ℝ) ^ 2 * C4_abs) * Real.sqrt V * (F + V ^ 2) := by
      have hcs := sum_abs_cube_le_sqrt (ladderMu d p q n k) (ladderX d p q n k)
        (fun a => (ladderMu_pos (d := d) hp0 hq0 hpq n k a).le)
      have hm4_nn : 0 ≤ ladderMk d p q n k 4 :=
        Finset.sum_nonneg fun a _ =>
          mul_nonneg (ladderMu_pos (d := d) hp0 hq0 hpq n k a).le (by positivity)
      have hmul := mul_le_mul (hM2_le k hk) (hM4_le k hk) hm4_nn (by positivity)
      have hsq_le : 2 * (d : ℝ) ^ 2 * V ^ 2 * F + 4 * (d : ℝ) ^ 3 * C4_abs * V ^ 4 ≤
          (((d : ℝ) + 2 * (d : ℝ) ^ 2 * C4_abs) * (F + V ^ 2)) ^ 2 := by
        have h1 : 2 * (d : ℝ) ^ 2 * V ^ 2 * F ≤
            2 * ((d : ℝ) + 2 * (d : ℝ) ^ 2 * C4_abs) ^ 2 * (V ^ 2 * F) := by
          have hle : (d : ℝ) ^ 2 ≤ ((d : ℝ) + 2 * (d : ℝ) ^ 2 * C4_abs) ^ 2 := by
            have h0 : 0 ≤ 2 * (d : ℝ) ^ 2 * C4_abs := by positivity
            exact pow_le_pow_left₀ hd_r.le (by linarith) 2
          have hm := mul_le_mul_of_nonneg_right hle (show 0 ≤ 2 * (V ^ 2 * F) by positivity)
          linarith [hm, show (d : ℝ) ^ 2 * (2 * (V ^ 2 * F)) = 2 * (d : ℝ) ^ 2 * V ^ 2 * F by ring,
            show ((d : ℝ) + 2 * (d : ℝ) ^ 2 * C4_abs) ^ 2 * (2 * (V ^ 2 * F)) =
              2 * ((d : ℝ) + 2 * (d : ℝ) ^ 2 * C4_abs) ^ 2 * (V ^ 2 * F) by ring]
        have h2 : 4 * (d : ℝ) ^ 3 * C4_abs * V ^ 4 ≤
            ((d : ℝ) + 2 * (d : ℝ) ^ 2 * C4_abs) ^ 2 * V ^ 4 := by
          have hle : 4 * (d : ℝ) ^ 3 * C4_abs ≤ ((d : ℝ) + 2 * (d : ℝ) ^ 2 * C4_abs) ^ 2 := by
            have hnn1 : 0 ≤ (d : ℝ) ^ 2 := sq_nonneg _
            have hnn2 : 0 ≤ 4 * (d : ℝ) ^ 4 * C4_abs ^ 2 := by positivity
            linarith [hnn1, hnn2, show ((d : ℝ) + 2 * (d : ℝ) ^ 2 * C4_abs) ^ 2 =
              (d : ℝ) ^ 2 + 4 * (d : ℝ) ^ 3 * C4_abs + 4 * (d : ℝ) ^ 4 * C4_abs ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right hle (by positivity)
        have hexp : (((d : ℝ) + 2 * (d : ℝ) ^ 2 * C4_abs) * (F + V ^ 2)) ^ 2 =
            ((d : ℝ) + 2 * (d : ℝ) ^ 2 * C4_abs) ^ 2 * F ^ 2 +
            2 * ((d : ℝ) + 2 * (d : ℝ) ^ 2 * C4_abs) ^ 2 * (V ^ 2 * F) +
            ((d : ℝ) + 2 * (d : ℝ) ^ 2 * C4_abs) ^ 2 * V ^ 4 := by ring
        have hF2 : 0 ≤ ((d : ℝ) + 2 * (d : ℝ) ^ 2 * C4_abs) ^ 2 * F ^ 2 := by positivity
        linarith [h1, h2, hexp, hF2]
      have hrad : Real.sqrt (ladderMk d p q n k 2 * ladderMk d p q n k 4) * V ≤
          Real.sqrt V * (((d : ℝ) + 2 * (d : ℝ) ^ 2 * C4_abs) * (F + V ^ 2)) := by
        have hm2_nn : 0 ≤ ladderMk d p q n k 2 :=
          Finset.sum_nonneg fun a _ =>
            mul_nonneg (ladderMu_pos (d := d) hp0 hq0 hpq n k a).le (sq_nonneg _)
        have h1 : Real.sqrt (ladderMk d p q n k 2 * ladderMk d p q n k 4) * V =
            Real.sqrt (ladderMk d p q n k 2 * ladderMk d p q n k 4 * V ^ 2) := by
          rw [Real.sqrt_mul (mul_nonneg hm2_nn hm4_nn), Real.sqrt_sq hV_nn]
        rw [h1]
        have h2 : ladderMk d p q n k 2 * ladderMk d p q n k 4 * V ^ 2 ≤
            V * (((d : ℝ) + 2 * (d : ℝ) ^ 2 * C4_abs) * (F + V ^ 2)) ^ 2 := by
          have ha : 2 * (d : ℝ) * V * ((d : ℝ) * F + 2 * (d : ℝ) ^ 2 * C4_abs * V ^ 2) * V ^ 2 =
              V * (2 * (d : ℝ) ^ 2 * V ^ 2 * F + 4 * (d : ℝ) ^ 3 * C4_abs * V ^ 4) := by ring
          have hm1 := mul_le_mul_of_nonneg_right hmul (sq_nonneg V)
          have hm2 := mul_le_mul_of_nonneg_left hsq_le hV_nn
          linarith [hm1, ha, hm2]
        calc Real.sqrt (ladderMk d p q n k 2 * ladderMk d p q n k 4 * V ^ 2)
            ≤ Real.sqrt (V * (((d : ℝ) + 2 * (d : ℝ) ^ 2 * C4_abs) * (F + V ^ 2)) ^ 2) :=
              Real.sqrt_le_sqrt h2
          _ = Real.sqrt V * (((d : ℝ) + 2 * (d : ℝ) ^ 2 * C4_abs) * (F + V ^ 2)) := by
              rw [Real.sqrt_mul hV_nn, Real.sqrt_sq (by positivity)]
      have hmul_V := mul_le_mul_of_nonneg_right hcs hV_nn
      exact (hmul_V.trans hrad).trans_eq (by ring)
    dsimp [K_cub]; linarith
  have hD3_est : ∀ k < d,
      |ladderD d p q n k 3 - 6 * t * ((k : ℝ) + 1) * V ^ 2| ≤ E3_err * (F + V ^ 2) :=
    fun k hk => by
      have htail : |ladderD d p q n k 3 - 6 * t * ladderMk d p q n k 2 * V| ≤
          C3 * K_cub * Real.sqrt V * (F + V ^ 2) := by
        rw [ladderD_eq_sum_k3 hp0 hq0 hpq n k]
        have hprod : 6 * t * ladderMk d p q n k 2 * V =
            ∑ a : LadderState d n k, ∑ b : DTree d n,
              ladderMu d p q n k a * edgeMu d p q n b *
                (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 * (6 * t)) := by
          dsimp only [V]; unfold ladderMk edgeM2 edgePhiX
          have h1 : ∀ a b, ladderMu d p q n k a * edgeMu d p q n b *
              (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 * (6 * t)) =
              (6 * t) * ((ladderMu d p q n k a * ladderX d p q n k a ^ 2) *
                (edgeMu d p q n b * edgeX d p q n b ^ 2)) := fun _ _ => by ring
          simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul]; ring
        rw [hprod, ← Finset.sum_sub_distrib]
        calc |∑ a, ((∑ b, _) - (∑ b, _))|
            ≤ ∑ a, ∑ b, ladderMu d p q n k a * edgeMu d p q n b *
                (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 *
                  (C3 * (|ladderX d p q n k a| + |edgeX d p q n b|))) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
              rw [← Finset.sum_sub_distrib]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
              have hb := tricritical_box_bounds (d := d) hp0 hq0 hpq hqp h4q hθ34 n k a b
              have hk3 := (hK _ _ _ hb.2.2.1 hb.2.2.2.1 hb.1 hb.2.1 hb.2.2.2.2).2.1
              have hwt : 0 ≤ ladderMu d p q n k a * edgeMu d p q n b *
                  (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2) :=
                mul_nonneg (mul_nonneg (ladderMu_pos (d := d) hp0 hq0 hpq n k a).le
                  (edgeMu_pos (d := d) hp0 hq0 hpq n b).le) (by positivity)
              have hsub : ladderMu d p q n k a * edgeMu d p q n b *
                    (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 *
                      kernQ3 (statT p q) (ladderX d p q n k a) (edgeX d p q n b)) -
                  ladderMu d p q n k a * edgeMu d p q n b *
                    (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 * (6 * t)) =
                  (ladderMu d p q n k a * edgeMu d p q n b *
                    (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2)) *
                    (kernQ3 (statT p q) (ladderX d p q n k a) (edgeX d p q n b) - 6 * t) := by
                dsimp [t]; ring
              rw [hsub, abs_mul, abs_of_nonneg hwt]
              linarith [mul_le_mul_of_nonneg_left hk3 hwt]
          _ = C3 * ((∑ a, ladderMu d p q n k a * |ladderX d p q n k a| ^ 3) * V +
                ladderMk d p q n k 2 *
                  (∑ b, edgeMu d p q n b * |edgeX d p q n b| ^ 3)) := by
              have hrw : ∀ a b, ladderMu d p q n k a * edgeMu d p q n b *
                  (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 *
                    (C3 * (|ladderX d p q n k a| + |edgeX d p q n b|))) =
                  C3 * ((ladderMu d p q n k a * |ladderX d p q n k a| ^ 3) *
                      (edgeMu d p q n b * edgeX d p q n b ^ 2) +
                    (ladderMu d p q n k a * ladderX d p q n k a ^ 2) *
                      (edgeMu d p q n b * |edgeX d p q n b| ^ 3)) := fun a b => by
                have ha : ladderX d p q n k a ^ 2 * |ladderX d p q n k a| =
                    |ladderX d p q n k a| ^ 3 := by rw [← sq_abs]; ring
                have hb : edgeX d p q n b ^ 2 * |edgeX d p q n b| =
                    |edgeX d p q n b| ^ 3 := by rw [← sq_abs]; ring
                linear_combination
                  C3 * ladderMu d p q n k a * edgeMu d p q n b * edgeX d p q n b ^ 2 * ha +
                  C3 * ladderMu d p q n k a * edgeMu d p q n b * ladderX d p q n k a ^ 2 * hb
              simp_rw [hrw, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
                ← Finset.sum_mul]; rfl
          _ ≤ C3 * K_cub * Real.sqrt V * (F + V ^ 2) := by
              exact (mul_le_mul_of_nonneg_left (hCub_comb k hk) (by linarith)).trans_eq (by ring)
      have hdev : |6 * t * ladderMk d p q n k 2 * V - 6 * t * ((k : ℝ) + 1) * V ^ 2| ≤
          24 * (d : ℝ) ^ 2 * C2 * V ^ 3 := by
        rw [show 6 * t * ladderMk d p q n k 2 * V - 6 * t * ((k : ℝ) + 1) * V ^ 2 =
            (6 * t * V) * (ladderMk d p q n k 2 - ((k : ℝ) + 1) * V) by ring,
          abs_mul, abs_of_nonneg (by positivity)]
        have h1 := mul_le_mul_of_nonneg_left (hM2_dev k hk) (show 0 ≤ 6 * t * V by positivity)
        have h2 := mul_le_mul_of_nonneg_right ht2
          (show 0 ≤ 12 * (d : ℝ) ^ 2 * C2 * V ^ 3 by positivity)
        linarith [h1, h2,
          show 6 * t * V * (2 * (d : ℝ) ^ 2 * C2 * V ^ 2) =
            t * (12 * (d : ℝ) ^ 2 * C2 * V ^ 3) by ring,
          show 2 * (12 * (d : ℝ) ^ 2 * C2 * V ^ 3) = 24 * (d : ℝ) ^ 2 * C2 * V ^ 3 by ring]
      have htri := abs_add_le (ladderD d p q n k 3 - 6 * t * ladderMk d p q n k 2 * V)
        (6 * t * ladderMk d p q n k 2 * V - 6 * t * ((k : ℝ) + 1) * V ^ 2)
      rw [sub_add_sub_cancel] at htri
      have hV3_le : 24 * (d : ℝ) ^ 2 * C2 * V ^ 3 ≤ 24 * (d : ℝ) ^ 2 * C2 * V * (F + V ^ 2) := by
        have h0 : 0 ≤ 24 * (d : ℝ) ^ 2 * C2 * V * F := by positivity
        linarith [show 24 * (d : ℝ) ^ 2 * C2 * V * (F + V ^ 2) =
          24 * (d : ℝ) ^ 2 * C2 * V * F + 24 * (d : ℝ) ^ 2 * C2 * V ^ 3 by ring]
      rw [hE3_eq]; dsimp only [V, K_cub, C4_abs]
      linarith [htri, htail, hdev, hV3_le,
        show (24 * (d : ℝ) ^ 2 * C2 * V + C3 * K_cub * Real.sqrt V) * (F + V ^ 2) =
          24 * (d : ℝ) ^ 2 * C2 * V * (F + V ^ 2) + C3 * K_cub * Real.sqrt V * (F + V ^ 2) by ring]
  have hD4_est : ∀ k < d,
      |ladderD d p q n k 4 - 6 * ((k : ℝ) + 1) * V ^ 2| ≤ E4_err * (F + V ^ 2) :=
    fun k hk => by
      have htail : |ladderD d p q n k 4 - 6 * ladderMk d p q n k 2 * V| ≤
          C4 * K_cub * Real.sqrt V * (F + V ^ 2) := by
        rw [ladderD_eq_sum_k4 hp0 hq0 hpq n k]
        have hprod : 6 * ladderMk d p q n k 2 * V =
            ∑ a : LadderState d n k, ∑ b : DTree d n,
              ladderMu d p q n k a * edgeMu d p q n b *
                (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 * 6) := by
          dsimp only [V]; unfold ladderMk edgeM2 edgePhiX
          have h1 : ∀ a b, ladderMu d p q n k a * edgeMu d p q n b *
              (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 * 6) =
              6 * ((ladderMu d p q n k a * ladderX d p q n k a ^ 2) *
                (edgeMu d p q n b * edgeX d p q n b ^ 2)) := fun _ _ => by ring
          simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul]; ring
        rw [hprod, ← Finset.sum_sub_distrib]
        calc |∑ a, ((∑ b, _) - (∑ b, _))|
            ≤ ∑ a, ∑ b, ladderMu d p q n k a * edgeMu d p q n b *
                (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 *
                  (C4 * (|ladderX d p q n k a| + |edgeX d p q n b|))) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
              rw [← Finset.sum_sub_distrib]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
              have hb := tricritical_box_bounds (d := d) hp0 hq0 hpq hqp h4q hθ34 n k a b
              have hk4 := (hK _ _ _ hb.2.2.1 hb.2.2.2.1 hb.1 hb.2.1 hb.2.2.2.2).2.2
              have hwt : 0 ≤ ladderMu d p q n k a * edgeMu d p q n b *
                  (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2) :=
                mul_nonneg (mul_nonneg (ladderMu_pos (d := d) hp0 hq0 hpq n k a).le
                  (edgeMu_pos (d := d) hp0 hq0 hpq n b).le) (by positivity)
              have hsub : ladderMu d p q n k a * edgeMu d p q n b *
                    (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 *
                      kernQ4 (statT p q) (ladderX d p q n k a) (edgeX d p q n b)) -
                  ladderMu d p q n k a * edgeMu d p q n b *
                    (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 * 6) =
                  (ladderMu d p q n k a * edgeMu d p q n b *
                    (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2)) *
                    (kernQ4 (statT p q) (ladderX d p q n k a) (edgeX d p q n b) - 6) := by ring
              rw [hsub, abs_mul, abs_of_nonneg hwt]
              linarith [mul_le_mul_of_nonneg_left hk4 hwt]
          _ = C4 * ((∑ a, ladderMu d p q n k a * |ladderX d p q n k a| ^ 3) * V +
                ladderMk d p q n k 2 *
                  (∑ b, edgeMu d p q n b * |edgeX d p q n b| ^ 3)) := by
              have hrw : ∀ a b, ladderMu d p q n k a * edgeMu d p q n b *
                  (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 *
                    (C4 * (|ladderX d p q n k a| + |edgeX d p q n b|))) =
                  C4 * ((ladderMu d p q n k a * |ladderX d p q n k a| ^ 3) *
                      (edgeMu d p q n b * edgeX d p q n b ^ 2) +
                    (ladderMu d p q n k a * ladderX d p q n k a ^ 2) *
                      (edgeMu d p q n b * |edgeX d p q n b| ^ 3)) := fun a b => by
                have ha : ladderX d p q n k a ^ 2 * |ladderX d p q n k a| =
                    |ladderX d p q n k a| ^ 3 := by rw [← sq_abs]; ring
                have hb : edgeX d p q n b ^ 2 * |edgeX d p q n b| =
                    |edgeX d p q n b| ^ 3 := by rw [← sq_abs]; ring
                linear_combination
                  C4 * ladderMu d p q n k a * edgeMu d p q n b * edgeX d p q n b ^ 2 * ha +
                  C4 * ladderMu d p q n k a * edgeMu d p q n b * ladderX d p q n k a ^ 2 * hb
              simp_rw [hrw, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
                ← Finset.sum_mul]; rfl
          _ ≤ C4 * K_cub * Real.sqrt V * (F + V ^ 2) := by
              exact (mul_le_mul_of_nonneg_left (hCub_comb k hk) (by linarith)).trans_eq (by ring)
      have hdev : |6 * ladderMk d p q n k 2 * V - 6 * ((k : ℝ) + 1) * V ^ 2| ≤
          12 * (d : ℝ) ^ 2 * C2 * V ^ 3 := by
        rw [show 6 * ladderMk d p q n k 2 * V - 6 * ((k : ℝ) + 1) * V ^ 2 =
            (6 * V) * (ladderMk d p q n k 2 - ((k : ℝ) + 1) * V) by ring,
          abs_mul, abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left (hM2_dev k hk) (show 0 ≤ 6 * V by positivity)).trans_eq
          (by ring)
      have htri := abs_add_le (ladderD d p q n k 4 - 6 * ladderMk d p q n k 2 * V)
        (6 * ladderMk d p q n k 2 * V - 6 * ((k : ℝ) + 1) * V ^ 2)
      rw [sub_add_sub_cancel] at htri
      have hV3_le : 12 * (d : ℝ) ^ 2 * C2 * V ^ 3 ≤ 12 * (d : ℝ) ^ 2 * C2 * V * (F + V ^ 2) := by
        have h0 : 0 ≤ 12 * (d : ℝ) ^ 2 * C2 * V * F := by positivity
        linarith [show 12 * (d : ℝ) ^ 2 * C2 * V * (F + V ^ 2) =
          12 * (d : ℝ) ^ 2 * C2 * V * F + 12 * (d : ℝ) ^ 2 * C2 * V ^ 3 by ring]
      rw [hE4_eq]; dsimp only [V, K_cub, C4_abs]
      linarith [htri, htail, hdev, hV3_le,
        show (12 * (d : ℝ) ^ 2 * C2 * V + C4 * K_cub * Real.sqrt V) * (F + V ^ 2) =
          12 * (d : ℝ) ^ 2 * C2 * V * (F + V ^ 2) + C4 * K_cub * Real.sqrt V * (F + V ^ 2) by ring]
  -- Step 3: Exact `D_k(2) / V` upper bound via `kernQ2_eighth_upper` + `M₄²/V ≤ H`!
  have hS_le : |S| ≤ Real.sqrt V * Real.sqrt F := by
    have h1 := edgeM3_sq_le_M2_mul_M4 (d := d) hp0 hq0 hpq n
    rw [← sq_abs] at h1
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (abs_nonneg _), Real.sqrt_mul hV_nn] at h2; exact h2
  have hF2_div : F ^ 2 / V ≤ H := by
    rw [div_le_iff₀ hV_pos, mul_comm]; exact edgeM4_sq_le_M2_mul_M6 hp0 hq0 hpq n
  have hD2_up : ∀ k ∈ Finset.range (d - 1),
      ladderD d p q n k 2 / V ≤
        ((k : ℝ) + 1) * ε * V - 4 * t * ((k : ℝ) + 1) * S + 2 * cF * ((k : ℝ) + 1) * F -
        ((k : ℝ) * ((k : ℝ) + 1) * (6 * t ^ 2 - 3 * cF)) * V ^ 2 +
        K_2 * (d : ℝ) * H +
        2 * (d : ℝ) ^ 2 * C2 * ε * V ^ 2 +
        6 * (d : ℝ) ^ 2 * (E3_err + E4_err + 4 * (d : ℝ) * C2 * Real.sqrt V) * (F + V ^ 2) +
        (4 * (d : ℝ) ^ 2 * C2 + 2 * K_2 * (d : ℝ) ^ 2 * C4_abs) * V * F := fun k hk => by
    have hk_lt : k < d - 1 := Finset.mem_range.mp hk
    have hk_d : k < d := by omega
    have hpt : ladderD d p q n k 2 ≤
        ε * (ladderMk d p q n k 2 * V) -
        2 * t * (ladderMk d p q n k 3 * V + ladderMk d p q n k 2 * S) +
        cF * (ladderMk d p q n k 4 * V + ladderMk d p q n k 2 * F) +
        K_2 * (ladderMk d p q n k 4 * F) := by
      rw [ladderD_eq_sum_k2 hp0 hq0 hpq n k]
      calc ∑ a, ∑ b, _
          ≤ ∑ a, ∑ b, ladderMu d p q n k a * edgeMu d p q n b *
              (ε * (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2) -
                2 * t * (ladderX d p q n k a ^ 3 * edgeX d p q n b ^ 2 +
                  ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 3) +
                cF * (ladderX d p q n k a ^ 4 * edgeX d p q n b ^ 2 +
                  ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 4) +
                K_2 * (ladderX d p q n k a ^ 4 * edgeX d p q n b ^ 4)) := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            have hb := tricritical_box_bounds (d := d) hp0 hq0 hpq hqp h4q hθ34 n k a b
            have hq2 := kernQ2_eighth_upper hη_pos hb.2.2.1 hb.2.2.2.1 hε0 hb.1 hb.2.1 hb.2.2.2.2
            rw [← hcF_eq] at hq2
            exact mul_le_mul_of_nonneg_left hq2
              (mul_nonneg (ladderMu_pos (d := d) hp0 hq0 hpq n k a).le
                (edgeMu_pos (d := d) hp0 hq0 hpq n b).le)
        _ = _ := by
            have hrw : ∀ a b, ladderMu d p q n k a * edgeMu d p q n b *
                (ε * (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2) -
                  2 * t * (ladderX d p q n k a ^ 3 * edgeX d p q n b ^ 2 +
                    ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 3) +
                  cF * (ladderX d p q n k a ^ 4 * edgeX d p q n b ^ 2 +
                    ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 4) +
                  K_2 * (ladderX d p q n k a ^ 4 * edgeX d p q n b ^ 4)) =
                ε * ((ladderMu d p q n k a * ladderX d p q n k a ^ 2) *
                    (edgeMu d p q n b * edgeX d p q n b ^ 2)) -
                2 * t * ((ladderMu d p q n k a * ladderX d p q n k a ^ 3) *
                    (edgeMu d p q n b * edgeX d p q n b ^ 2) +
                  (ladderMu d p q n k a * ladderX d p q n k a ^ 2) *
                    (edgeMu d p q n b * edgeX d p q n b ^ 3)) +
                cF * ((ladderMu d p q n k a * ladderX d p q n k a ^ 4) *
                    (edgeMu d p q n b * edgeX d p q n b ^ 2) +
                  (ladderMu d p q n k a * ladderX d p q n k a ^ 2) *
                    (edgeMu d p q n b * edgeX d p q n b ^ 4)) +
                K_2 * ((ladderMu d p q n k a * ladderX d p q n k a ^ 4) *
                    (edgeMu d p q n b * edgeX d p q n b ^ 4)) := fun _ _ => by ring
            simp only [hrw, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              ← Finset.sum_mul]; rfl
    have hdiv := div_le_div_of_nonneg_right hpt hV_pos.le
    have hsplit : (ε * (ladderMk d p q n k 2 * V) -
          2 * t * (ladderMk d p q n k 3 * V + ladderMk d p q n k 2 * S) +
          cF * (ladderMk d p q n k 4 * V + ladderMk d p q n k 2 * F) +
          K_2 * (ladderMk d p q n k 4 * F)) / V =
        ε * ladderMk d p q n k 2 -
        2 * t * (ladderMk d p q n k 3 + ladderMk d p q n k 2 * S / V) +
        cF * (ladderMk d p q n k 4 + ladderMk d p q n k 2 * F / V) +
        K_2 * (ladderMk d p q n k 4 * F / V) := by field_simp [hV_pos.ne']
    rw [hsplit] at hdiv
    -- Bound each of the 6 pieces!
    have h1 : ε * ladderMk d p q n k 2 ≤
        ((k : ℝ) + 1) * ε * V + 2 * (d : ℝ) ^ 2 * C2 * ε * V ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left (abs_le.mp (hM2_dev k hk_d)).2 hε0
      linarith [hm, show ε * (ladderMk d p q n k 2 - ((k : ℝ) + 1) * V) =
        ε * ladderMk d p q n k 2 - ((k : ℝ) + 1) * ε * V by ring,
        show ε * (2 * (d : ℝ) ^ 2 * C2 * V ^ 2) = 2 * (d : ℝ) ^ 2 * C2 * ε * V ^ 2 by ring]
    have h2 : -2 * t * ladderMk d p q n k 3 ≤
        -2 * t * ((k : ℝ) + 1) * S - 6 * t ^ 2 * ((k : ℝ) * ((k : ℝ) + 1)) * V ^ 2 +
        4 * (d : ℝ) * E3_err * (F + V ^ 2) := by
      rw [ladderMk_eq_telescope d p q n 3 k]
      change -2 * t * (((k : ℝ) + 1) * S + ∑ i ∈ Finset.range k, ladderD d p q n i 3) ≤ _
      have hsum : 6 * t * ((k : ℝ) * ((k : ℝ) + 1) / 2) * V ^ 2 -
          (k : ℝ) * E3_err * (F + V ^ 2) ≤ ∑ i ∈ Finset.range k, ladderD d p q n i 3 := by
        have ha : ∑ i ∈ Finset.range k, (6 * t * ((i : ℝ) + 1) * V ^ 2 - E3_err * (F + V ^ 2)) ≤
            ∑ i ∈ Finset.range k, ladderD d p q n i 3 :=
          Finset.sum_le_sum fun i hi => by
            have := (abs_le.mp (hD3_est i (lt_trans (Finset.mem_range.mp hi) hk_d))).1; linarith
        have hb : ∑ i ∈ Finset.range k, (6 * t * ((i : ℝ) + 1) * V ^ 2 - E3_err * (F + V ^ 2)) =
            6 * t * (∑ i ∈ Finset.range k, ((i : ℝ) + 1)) * V ^ 2 -
            (k : ℝ) * E3_err * (F + V ^ 2) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          congr 1
          · have : ∀ i, 6 * t * ((i : ℝ) + 1) * V ^ 2 = (6 * t * V ^ 2) * ((i : ℝ) + 1) :=
              fun _ => by ring
            simp_rw [this, ← Finset.mul_sum]; ring
          · ring
        rw [hb, sum_range_succ_real] at ha; exact ha
      have hkd : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hk_d.le
      have hEnn : 0 ≤ E3_err * (F + V ^ 2) := by positivity
      have hm1 := mul_le_mul_of_nonpos_left hsum (show -2 * t ≤ 0 by linarith)
      have hm2 := mul_le_mul_of_nonneg_right (show 2 * t * (k : ℝ) ≤ 4 * (d : ℝ) by
        nlinarith only [ht0, ht2, hkd, hd_r]) hEnn
      linarith [hm1, hm2,
        show -2 * t * (((k : ℝ) + 1) * S + ∑ i ∈ Finset.range k, ladderD d p q n i 3) =
          -2 * t * ((k : ℝ) + 1) * S + -2 * t * ∑ i ∈ Finset.range k, ladderD d p q n i 3 by ring,
        show -2 * t * (6 * t * ((k : ℝ) * ((k : ℝ) + 1) / 2) * V ^ 2 -
            (k : ℝ) * E3_err * (F + V ^ 2)) =
          -6 * t ^ 2 * ((k : ℝ) * ((k : ℝ) + 1)) * V ^ 2 +
            2 * t * (k : ℝ) * (E3_err * (F + V ^ 2)) by ring,
        show 4 * (d : ℝ) * (E3_err * (F + V ^ 2)) = 4 * (d : ℝ) * E3_err * (F + V ^ 2) by ring]
    have h3 : -2 * t * (ladderMk d p q n k 2 * S / V) ≤
        -2 * t * ((k : ℝ) + 1) * S + 4 * (d : ℝ) ^ 2 * C2 * Real.sqrt V * (F + V ^ 2) := by
      have hrew : ladderMk d p q n k 2 * S / V =
          ((k : ℝ) + 1) * S + (ladderMk d p q n k 2 - ((k : ℝ) + 1) * V) * S / V := by
        field_simp [hV_pos.ne']; ring
      rw [hrew]
      have herr : |(-2 * t) * ((ladderMk d p q n k 2 - ((k : ℝ) + 1) * V) * S / V)| ≤
          4 * (d : ℝ) ^ 2 * C2 * Real.sqrt V * (F + V ^ 2) := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg ht0, abs_div, abs_mul, abs_of_pos hV_pos]
        have h1 : (2 * t) * (|ladderMk d p q n k 2 - ((k : ℝ) + 1) * V| * |S| / V) ≤
            4 * (2 * (d : ℝ) ^ 2 * C2 * V ^ 2 * (Real.sqrt V * Real.sqrt F) / V) := by
          refine mul_le_mul (by linarith) (div_le_div_of_nonneg_right
            (mul_le_mul (hM2_dev k hk_d) hS_le (abs_nonneg _) (by positivity)) hV_pos.le)
            (by positivity) (by norm_num)
        have h2 : 4 * (2 * (d : ℝ) ^ 2 * C2 * V ^ 2 * (Real.sqrt V * Real.sqrt F) / V) =
            4 * (d : ℝ) ^ 2 * C2 * Real.sqrt V * (2 * V * Real.sqrt F) := by
          field_simp [hV_pos.ne']
        have h3 : 2 * V * Real.sqrt F ≤ F + V ^ 2 := by
          nlinarith only [sq_nonneg (Real.sqrt F - V), Real.sq_sqrt hF_nn]
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      linarith [(abs_le.mp herr).2]
    have h4 : cF * ladderMk d p q n k 4 ≤
        cF * ((k : ℝ) + 1) * F + 3 * cF * ((k : ℝ) * ((k : ℝ) + 1)) * V ^ 2 +
        2 * (d : ℝ) * E4_err * (F + V ^ 2) := by
      rw [ladderMk_eq_telescope d p q n 4 k]
      change cF * (((k : ℝ) + 1) * F + ∑ i ∈ Finset.range k, ladderD d p q n i 4) ≤ _
      have hsum : ∑ i ∈ Finset.range k, ladderD d p q n i 4 ≤
          6 * ((k : ℝ) * ((k : ℝ) + 1) / 2) * V ^ 2 + (k : ℝ) * E4_err * (F + V ^ 2) := by
        have ha : ∑ i ∈ Finset.range k, ladderD d p q n i 4 ≤
            ∑ i ∈ Finset.range k, (6 * ((i : ℝ) + 1) * V ^ 2 + E4_err * (F + V ^ 2)) :=
          Finset.sum_le_sum fun i hi => by
            have := (abs_le.mp (hD4_est i (lt_trans (Finset.mem_range.mp hi) hk_d))).2; linarith
        have hb : ∑ i ∈ Finset.range k, (6 * ((i : ℝ) + 1) * V ^ 2 + E4_err * (F + V ^ 2)) =
            6 * (∑ i ∈ Finset.range k, ((i : ℝ) + 1)) * V ^ 2 +
            (k : ℝ) * E4_err * (F + V ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          congr 1
          · have : ∀ i, 6 * ((i : ℝ) + 1) * V ^ 2 = (6 * V ^ 2) * ((i : ℝ) + 1) :=
              fun _ => by ring
            simp_rw [this, ← Finset.mul_sum]; ring
          · ring
        rw [hb, sum_range_succ_real] at ha; exact ha
      have hkd : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hk_d.le
      have hEnn : 0 ≤ E4_err * (F + V ^ 2) := by positivity
      have hm1 := mul_le_mul_of_nonneg_left hsum (show 0 ≤ cF by linarith)
      have hm2 := mul_le_mul_of_nonneg_right (show cF * (k : ℝ) ≤ 2 * (d : ℝ) by
        nlinarith only [hcF_lo, hcF_hi, hkd, hd_r]) hEnn
      linarith [hm1, hm2,
        show cF * (((k : ℝ) + 1) * F + ∑ i ∈ Finset.range k, ladderD d p q n i 4) =
          cF * ((k : ℝ) + 1) * F + cF * ∑ i ∈ Finset.range k, ladderD d p q n i 4 by ring,
        show cF * (6 * ((k : ℝ) * ((k : ℝ) + 1) / 2) * V ^ 2 + (k : ℝ) * E4_err * (F + V ^ 2)) =
          3 * cF * ((k : ℝ) * ((k : ℝ) + 1)) * V ^ 2 + cF * (k : ℝ) * (E4_err * (F + V ^ 2)) by
          ring,
        show 2 * (d : ℝ) * (E4_err * (F + V ^ 2)) = 2 * (d : ℝ) * E4_err * (F + V ^ 2) by ring]
    have h5 : cF * (ladderMk d p q n k 2 * F / V) ≤
        cF * ((k : ℝ) + 1) * F + 4 * (d : ℝ) ^ 2 * C2 * V * F := by
      have hrew : ladderMk d p q n k 2 * F / V =
          ((k : ℝ) + 1) * F + (ladderMk d p q n k 2 - ((k : ℝ) + 1) * V) * F / V := by
        field_simp [hV_pos.ne']; ring
      rw [hrew]
      have herr : (ladderMk d p q n k 2 - ((k : ℝ) + 1) * V) * F / V ≤
          2 * (d : ℝ) ^ 2 * C2 * V * F := by
        rw [div_le_iff₀ hV_pos]
        have hm := mul_le_mul_of_nonneg_right (abs_le.mp (hM2_dev k hk_d)).2 hF_nn
        linarith [hm, show 2 * (d : ℝ) ^ 2 * C2 * V ^ 2 * F =
          2 * (d : ℝ) ^ 2 * C2 * V * F * V by ring]
      have hm1 := mul_le_mul_of_nonneg_left herr (show 0 ≤ cF by linarith)
      have hm2 := mul_le_mul_of_nonneg_right hcF_hi
        (show 0 ≤ 2 * (d : ℝ) ^ 2 * C2 * V * F by positivity)
      linarith [hm1, hm2,
        show cF * (((k : ℝ) + 1) * F + (ladderMk d p q n k 2 - ((k : ℝ) + 1) * V) * F / V) =
          cF * ((k : ℝ) + 1) * F +
            cF * ((ladderMk d p q n k 2 - ((k : ℝ) + 1) * V) * F / V) by ring,
        show 2 * (2 * (d : ℝ) ^ 2 * C2 * V * F) = 4 * (d : ℝ) ^ 2 * C2 * V * F by ring]
    have h6 : K_2 * (ladderMk d p q n k 4 * F / V) ≤
        K_2 * (d : ℝ) * H + 2 * K_2 * (d : ℝ) ^ 2 * C4_abs * V * F := by
      have h1 : ladderMk d p q n k 4 * F / V ≤
          ((d : ℝ) * F + 2 * (d : ℝ) ^ 2 * C4_abs * V ^ 2) * F / V :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hM4_le k hk_d) hF_nn) hV_pos.le
      have h2 : ((d : ℝ) * F + 2 * (d : ℝ) ^ 2 * C4_abs * V ^ 2) * F / V =
          (d : ℝ) * (F ^ 2 / V) + 2 * (d : ℝ) ^ 2 * C4_abs * V * F := by
        field_simp [hV_pos.ne']
      rw [h2] at h1
      have h3 := add_le_add (mul_le_mul_of_nonneg_left hF2_div hd_r.le)
        (le_refl (2 * (d : ℝ) ^ 2 * C4_abs * V * F))
      have h4 := mul_le_mul_of_nonneg_left (h1.trans h3) hK2_pos.le
      linarith [h4, show K_2 * ((d : ℝ) * H + 2 * (d : ℝ) ^ 2 * C4_abs * V * F) =
        K_2 * (d : ℝ) * H + 2 * K_2 * (d : ℝ) ^ 2 * C4_abs * V * F by ring]
    have hsum_err : 4 * (d : ℝ) * E3_err * (F + V ^ 2) +
        4 * (d : ℝ) ^ 2 * C2 * Real.sqrt V * (F + V ^ 2) +
        2 * (d : ℝ) * E4_err * (F + V ^ 2) ≤
        6 * (d : ℝ) ^ 2 * (E3_err + E4_err + 4 * (d : ℝ) * C2 * Real.sqrt V) * (F + V ^ 2) := by
      have hFV_nn : 0 ≤ F + V ^ 2 := by positivity
      have h1 : 4 * (d : ℝ) * E3_err + 4 * (d : ℝ) ^ 2 * C2 * Real.sqrt V + 2 * (d : ℝ) * E4_err ≤
          6 * (d : ℝ) ^ 2 * (E3_err + E4_err + 4 * (d : ℝ) * C2 * Real.sqrt V) := by
        have hd_le : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hd2]
        have hd2_le : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := by nlinarith only [hd2, hd_le]
        have h1a := mul_le_mul_of_nonneg_right hd_le hE3_nn
        have h1b := mul_le_mul_of_nonneg_right hd_le hE4_nn
        have h1c := mul_le_mul_of_nonneg_right hd2_le (show 0 ≤ C2 * Real.sqrt V by positivity)
        have h1nn : 0 ≤ (d : ℝ) ^ 2 * E3_err := by positivity
        have h2nn : 0 ≤ (d : ℝ) ^ 2 * E4_err := by positivity
        have h3nn : 0 ≤ (d : ℝ) ^ 3 * (C2 * Real.sqrt V) := by positivity
        linarith [h1a, h1b, h1c, h1nn, h2nn, h3nn,
          show 6 * (d : ℝ) ^ 2 * (E3_err + E4_err + 4 * (d : ℝ) * C2 * Real.sqrt V) =
            6 * ((d : ℝ) ^ 2 * E3_err) + 6 * ((d : ℝ) ^ 2 * E4_err) +
              24 * ((d : ℝ) ^ 3 * (C2 * Real.sqrt V)) by ring,
          show 4 * (d : ℝ) ^ 2 * C2 * Real.sqrt V =
            4 * ((d : ℝ) ^ 2 * (C2 * Real.sqrt V)) by ring]
      linarith [mul_le_mul_of_nonneg_right h1 hFV_nn,
        show (4 * (d : ℝ) * E3_err + 4 * (d : ℝ) ^ 2 * C2 * Real.sqrt V + 2 * (d : ℝ) * E4_err) *
            (F + V ^ 2) =
          4 * (d : ℝ) * E3_err * (F + V ^ 2) + 4 * (d : ℝ) ^ 2 * C2 * Real.sqrt V * (F + V ^ 2) +
            2 * (d : ℝ) * E4_err * (F + V ^ 2) by ring]
    linarith [hdiv, h1, h2, h3, h4, h5, h6, hsum_err]
  -- Step 4: Sum `hD2_up` over `k ∈ range (d - 1)` and combine with `M₃'`, `M₄'`, `M₆'`!
  have hlog_le : Real.log (edgeM2 d p q (n + 1)) - Real.log V ≤
      -Δ + θ ^ 2 * ∑ k ∈ Finset.range (d - 1), (ladderD d p q n k 2 / V) := by
    rw [← Real.log_div hV'_pos.ne' hV_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hV'_pos hV_pos)
    have hM2' : edgeM2 d p q (n + 1) =
        θ ^ 2 * ((d : ℝ) * V + ∑ k ∈ Finset.range (d - 1), ladderD d p q n k 2) := by
      change edgePhiX d p q (fun x => x ^ 2) (n + 1) = _
      rw [edgePhiX_succ_eq_ladderMk_general hd_pos hp0 hq0 hpq n 2,
        ladderMk_eq_telescope d p q n 2 (d - 1), hdm1_c]
      change θ ^ 2 * (((d : ℝ) - 1 + 1) * V + _) = _; ring
    have h2 : edgeM2 d p q (n + 1) / V - 1 =
        -Δ + θ ^ 2 * ∑ k ∈ Finset.range (d - 1), (ladderD d p q n k 2 / V) := by
      rw [hM2', ← Finset.sum_div]; dsimp [Δ]; field_simp [hV_pos.ne']; ring
    linarith
  have hsum_D2 := Finset.sum_le_sum hD2_up
  have hsum_k1 : ∑ k ∈ Finset.range (d - 1), ((k : ℝ) + 1) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
    rw [sum_range_succ_real, hdm1_c]; ring
  have hsum_kk1 : ∑ k ∈ Finset.range (d - 1), (k : ℝ) * ((k : ℝ) + 1) =
      ((d : ℝ) - 2) * ((d : ℝ) - 1) * (d : ℝ) / 3 := by
    rw [sum_range_mul_succ_real, hdm1_c]; ring
  have hsum_D2_eval : θ ^ 2 * ∑ k ∈ Finset.range (d - 1), (ladderD d p q n k 2 / V) ≤
      (((d : ℝ) - 1) / 2) * ((d : ℝ) * θ ^ 2) * ε * V -
      2 * t * ((d : ℝ) - 1) * ((d : ℝ) * θ ^ 2) * S +
      cF * ((d : ℝ) - 1) * ((d : ℝ) * θ ^ 2) * F -
      3 * ((d : ℝ) - 1) * ((d : ℝ) - 2) * ((d : ℝ) * θ ^ 2) * ((2 * t ^ 2 - cF) / 3) * V ^ 2 +
      K_2 * (d : ℝ) * H +
      2 * (d : ℝ) ^ 3 * C2 * ε * V ^ 2 +
      6 * (d : ℝ) ^ 3 * (E3_err + E4_err + 4 * (d : ℝ) * C2 * Real.sqrt V) * (F + V ^ 2) +
      (4 * (d : ℝ) ^ 3 * C2 + 2 * K_2 * (d : ℝ) ^ 3 * C4_abs) * V * F := by
    have hrhs_eq : ∑ k ∈ Finset.range (d - 1),
        (((k : ℝ) + 1) * ε * V - 4 * t * ((k : ℝ) + 1) * S + 2 * cF * ((k : ℝ) + 1) * F -
          ((k : ℝ) * ((k : ℝ) + 1) * (6 * t ^ 2 - 3 * cF)) * V ^ 2 +
          K_2 * (d : ℝ) * H +
          2 * (d : ℝ) ^ 2 * C2 * ε * V ^ 2 +
          6 * (d : ℝ) ^ 2 * (E3_err + E4_err + 4 * (d : ℝ) * C2 * Real.sqrt V) * (F + V ^ 2) +
          (4 * (d : ℝ) ^ 2 * C2 + 2 * K_2 * (d : ℝ) ^ 2 * C4_abs) * V * F) =
        ((d : ℝ) * ((d : ℝ) - 1) / 2) * (ε * V - 4 * t * S + 2 * cF * F) -
        (((d : ℝ) - 2) * ((d : ℝ) - 1) * (d : ℝ) / 3) * ((6 * t ^ 2 - 3 * cF) * V ^ 2) +
        ((d : ℝ) - 1) * (K_2 * (d : ℝ) * H + 2 * (d : ℝ) ^ 2 * C2 * ε * V ^ 2 +
          6 * (d : ℝ) ^ 2 * (E3_err + E4_err + 4 * (d : ℝ) * C2 * Real.sqrt V) * (F + V ^ 2) +
          (4 * (d : ℝ) ^ 2 * C2 + 2 * K_2 * (d : ℝ) ^ 2 * C4_abs) * V * F) := by
      have hre : ∀ k : ℕ,
          ((k : ℝ) + 1) * ε * V - 4 * t * ((k : ℝ) + 1) * S + 2 * cF * ((k : ℝ) + 1) * F -
            ((k : ℝ) * ((k : ℝ) + 1) * (6 * t ^ 2 - 3 * cF)) * V ^ 2 +
            K_2 * (d : ℝ) * H +
            2 * (d : ℝ) ^ 2 * C2 * ε * V ^ 2 +
            6 * (d : ℝ) ^ 2 * (E3_err + E4_err + 4 * (d : ℝ) * C2 * Real.sqrt V) * (F + V ^ 2) +
            (4 * (d : ℝ) ^ 2 * C2 + 2 * K_2 * (d : ℝ) ^ 2 * C4_abs) * V * F =
          ((k : ℝ) + 1) * (ε * V - 4 * t * S + 2 * cF * F) -
            ((k : ℝ) * ((k : ℝ) + 1)) * ((6 * t ^ 2 - 3 * cF) * V ^ 2) +
            (K_2 * (d : ℝ) * H + 2 * (d : ℝ) ^ 2 * C2 * ε * V ^ 2 +
              6 * (d : ℝ) ^ 2 * (E3_err + E4_err + 4 * (d : ℝ) * C2 * Real.sqrt V) * (F + V ^ 2) +
              (4 * (d : ℝ) ^ 2 * C2 + 2 * K_2 * (d : ℝ) ^ 2 * C4_abs) * V * F) := fun _ => by ring
      simp_rw [hre, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, hdm1_c, hsum_k1, hsum_kk1]
      ring
    rw [hrhs_eq] at hsum_D2
    have hm := mul_le_mul_of_nonneg_left hsum_D2 (sq_nonneg θ)
    have hH_drop : θ ^ 2 * (((d : ℝ) - 1) * (K_2 * (d : ℝ) * H)) ≤ K_2 * (d : ℝ) * H := by
      have h1 : θ ^ 2 * ((d : ℝ) - 1) ≤ 1 := by
        have hle := mul_le_mul_of_nonneg_right
          (show (d : ℝ) - 1 ≤ (d : ℝ) by linarith) (sq_nonneg θ)
        linarith [hle, hks_hi, show θ ^ 2 * ((d : ℝ) - 1) = ((d : ℝ) - 1) * θ ^ 2 by ring]
      have hnn : 0 ≤ K_2 * (d : ℝ) * H := by positivity
      linarith [mul_le_mul_of_nonneg_right h1 hnn,
        show θ ^ 2 * (((d : ℝ) - 1) * (K_2 * (d : ℝ) * H)) =
          θ ^ 2 * ((d : ℝ) - 1) * (K_2 * (d : ℝ) * H) by ring]
    have herr_drop : θ ^ 2 * (((d : ℝ) - 1) * (2 * (d : ℝ) ^ 2 * C2 * ε * V ^ 2 +
          6 * (d : ℝ) ^ 2 * (E3_err + E4_err + 4 * (d : ℝ) * C2 * Real.sqrt V) * (F + V ^ 2) +
          (4 * (d : ℝ) ^ 2 * C2 + 2 * K_2 * (d : ℝ) ^ 2 * C4_abs) * V * F)) ≤
        2 * (d : ℝ) ^ 3 * C2 * ε * V ^ 2 +
        6 * (d : ℝ) ^ 3 * (E3_err + E4_err + 4 * (d : ℝ) * C2 * Real.sqrt V) * (F + V ^ 2) +
        (4 * (d : ℝ) ^ 3 * C2 + 2 * K_2 * (d : ℝ) ^ 3 * C4_abs) * V * F := by
      have hnn : 0 ≤ 2 * (d : ℝ) ^ 2 * C2 * ε * V ^ 2 +
          6 * (d : ℝ) ^ 2 * (E3_err + E4_err + 4 * (d : ℝ) * C2 * Real.sqrt V) * (F + V ^ 2) +
          (4 * (d : ℝ) ^ 2 * C2 + 2 * K_2 * (d : ℝ) ^ 2 * C4_abs) * V * F := by positivity
      have h1 : θ ^ 2 * ((d : ℝ) - 1) ≤ (d : ℝ) := by
        have := mul_le_mul_of_nonneg_right hθ2_le1 hdm1; linarith
      linarith [mul_le_mul_of_nonneg_right h1 hnn,
        show θ ^ 2 * (((d : ℝ) - 1) * (2 * (d : ℝ) ^ 2 * C2 * ε * V ^ 2 +
            6 * (d : ℝ) ^ 2 * (E3_err + E4_err + 4 * (d : ℝ) * C2 * Real.sqrt V) * (F + V ^ 2) +
            (4 * (d : ℝ) ^ 2 * C2 + 2 * K_2 * (d : ℝ) ^ 2 * C4_abs) * V * F)) =
          θ ^ 2 * ((d : ℝ) - 1) * (2 * (d : ℝ) ^ 2 * C2 * ε * V ^ 2 +
            6 * (d : ℝ) ^ 2 * (E3_err + E4_err + 4 * (d : ℝ) * C2 * Real.sqrt V) * (F + V ^ 2) +
            (4 * (d : ℝ) ^ 2 * C2 + 2 * K_2 * (d : ℝ) ^ 2 * C4_abs) * V * F) by ring,
        show (d : ℝ) * (2 * (d : ℝ) ^ 2 * C2 * ε * V ^ 2 +
            6 * (d : ℝ) ^ 2 * (E3_err + E4_err + 4 * (d : ℝ) * C2 * Real.sqrt V) * (F + V ^ 2) +
            (4 * (d : ℝ) ^ 2 * C2 + 2 * K_2 * (d : ℝ) ^ 2 * C4_abs) * V * F) =
          2 * (d : ℝ) ^ 3 * C2 * ε * V ^ 2 +
          6 * (d : ℝ) ^ 3 * (E3_err + E4_err + 4 * (d : ℝ) * C2 * Real.sqrt V) * (F + V ^ 2) +
          (4 * (d : ℝ) ^ 3 * C2 + 2 * K_2 * (d : ℝ) ^ 3 * C4_abs) * V * F by ring]
    linarith [hm, hH_drop, herr_drop, show
      θ ^ 2 * (((d : ℝ) * ((d : ℝ) - 1) / 2) * (ε * V - 4 * t * S + 2 * cF * F) -
          (((d : ℝ) - 2) * ((d : ℝ) - 1) * (d : ℝ) / 3) * ((6 * t ^ 2 - 3 * cF) * V ^ 2) +
          ((d : ℝ) - 1) * (K_2 * (d : ℝ) * H + 2 * (d : ℝ) ^ 2 * C2 * ε * V ^ 2 +
            6 * (d : ℝ) ^ 2 * (E3_err + E4_err + 4 * (d : ℝ) * C2 * Real.sqrt V) * (F + V ^ 2) +
            (4 * (d : ℝ) ^ 2 * C2 + 2 * K_2 * (d : ℝ) ^ 2 * C4_abs) * V * F)) =
      (((d : ℝ) - 1) / 2) * ((d : ℝ) * θ ^ 2) * ε * V -
      2 * t * ((d : ℝ) - 1) * ((d : ℝ) * θ ^ 2) * S +
      cF * ((d : ℝ) - 1) * ((d : ℝ) * θ ^ 2) * F -
      3 * ((d : ℝ) - 1) * ((d : ℝ) - 2) * ((d : ℝ) * θ ^ 2) * ((2 * t ^ 2 - cF) / 3) * V ^ 2 +
      θ ^ 2 * (((d : ℝ) - 1) * (K_2 * (d : ℝ) * H)) +
      θ ^ 2 * (((d : ℝ) - 1) * (2 * (d : ℝ) ^ 2 * C2 * ε * V ^ 2 +
        6 * (d : ℝ) ^ 2 * (E3_err + E4_err + 4 * (d : ℝ) * C2 * Real.sqrt V) * (F + V ^ 2) +
        (4 * (d : ℝ) ^ 2 * C2 + 2 * K_2 * (d : ℝ) ^ 2 * C4_abs) * V * F)) by ring]
  -- Step 5: Exact bounds on `α3 (M₃' - S)`, `α4 (M₄' - F)`, `α6 (M₆' - H)`!
  have hM3_step : α3 * (edgeM3 d p q (n + 1) - S) ≤
      2 * t * ((d : ℝ) - 1) * ((d : ℝ) * θ ^ 2) * S +
      α3 * (3 * t * (d : ℝ) * ((d : ℝ) - 1) * θ ^ 3) * V ^ 2 +
      |α3| * E3_err * (d : ℝ) * (F + V ^ 2) := by
    have hM3' : edgeM3 d p q (n + 1) - S =
        -(1 - (d : ℝ) * θ ^ 3) * S +
        θ ^ 3 * ∑ k ∈ Finset.range (d - 1), ladderD d p q n k 3 := by
      change edgePhiX d p q (fun x => x ^ 3) (n + 1) - S = _
      rw [edgePhiX_succ_eq_ladderMk_general hd_pos hp0 hq0 hpq n 3,
        ladderMk_eq_telescope d p q n 3 (d - 1), hdm1_c]
      change θ ^ 3 * (((d : ℝ) - 1 + 1) * S + _) - S = _; ring
    have hsum : 3 * t * (d : ℝ) * ((d : ℝ) - 1) * V ^ 2 - ((d : ℝ) - 1) * E3_err * (F + V ^ 2) ≤
        ∑ k ∈ Finset.range (d - 1), ladderD d p q n k 3 := by
      have ha : ∑ k ∈ Finset.range (d - 1), (6 * t * ((k : ℝ) + 1) * V ^ 2 - E3_err * (F + V ^ 2)) ≤
          ∑ k ∈ Finset.range (d - 1), ladderD d p q n k 3 :=
        Finset.sum_le_sum fun k hk => by
          have hk_d : k < d := by have := Finset.mem_range.mp hk; omega
          have := (abs_le.mp (hD3_est k hk_d)).1; linarith
      have hb : ∑ k ∈ Finset.range (d - 1), (6 * t * ((k : ℝ) + 1) * V ^ 2 - E3_err * (F + V ^ 2)) =
          6 * t * (∑ k ∈ Finset.range (d - 1), ((k : ℝ) + 1)) * V ^ 2 -
          ((d : ℝ) - 1) * E3_err * (F + V ^ 2) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hdm1_c]
        congr 1
        · have : ∀ k : ℕ, 6 * t * ((k : ℝ) + 1) * V ^ 2 = (6 * t * V ^ 2) * ((k : ℝ) + 1) :=
            fun _ => by ring
          simp_rw [this, ← Finset.mul_sum]; ring
        · ring
      rw [hb, hsum_k1] at ha; linarith
    have hc : -(α3 * (1 - (d : ℝ) * θ ^ 3)) = 2 * t * ((d : ℝ) - 1) * ((d : ℝ) * θ ^ 2) := by
      rw [hα3_eq]; field_simp [h1m3.ne']
    rw [hM3']
    have hmul := mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left hsum (pow_nonneg hθ_pos.le 3))
      hα3_neg
    have habs : -α3 = |α3| := (abs_of_nonpos hα3_neg).symm
    have herr : |α3| * (θ ^ 3 * (((d : ℝ) - 1) * E3_err * (F + V ^ 2))) ≤
        |α3| * E3_err * (d : ℝ) * (F + V ^ 2) := by
      have hnn : 0 ≤ |α3| * E3_err * (F + V ^ 2) := by positivity
      have h1 : θ ^ 3 * ((d : ℝ) - 1) ≤ (d : ℝ) := by
        have := mul_le_mul_of_nonneg_right hθ3_le1 hdm1; linarith
      linarith [mul_le_mul_of_nonneg_right h1 hnn,
        show θ ^ 3 * ((d : ℝ) - 1) * (|α3| * E3_err * (F + V ^ 2)) =
          |α3| * (θ ^ 3 * (((d : ℝ) - 1) * E3_err * (F + V ^ 2))) by ring,
        show (d : ℝ) * (|α3| * E3_err * (F + V ^ 2)) = |α3| * E3_err * (d : ℝ) * (F + V ^ 2) by
          ring]
    linarith [hmul, herr,
      show α3 * (-(1 - (d : ℝ) * θ ^ 3) * S +
          θ ^ 3 * ∑ k ∈ Finset.range (d - 1), ladderD d p q n k 3) =
        2 * t * ((d : ℝ) - 1) * ((d : ℝ) * θ ^ 2) * S +
          α3 * (θ ^ 3 * ∑ k ∈ Finset.range (d - 1), ladderD d p q n k 3) by
        rw [mul_add, show α3 * (-(1 - (d : ℝ) * θ ^ 3) * S) = -(α3 * (1 - (d : ℝ) * θ ^ 3)) * S by
          ring, hc],
      show α3 * (θ ^ 3 * (3 * t * (d : ℝ) * ((d : ℝ) - 1) * V ^ 2 -
          ((d : ℝ) - 1) * E3_err * (F + V ^ 2))) =
        α3 * (3 * t * (d : ℝ) * ((d : ℝ) - 1) * θ ^ 3) * V ^ 2 +
          |α3| * (θ ^ 3 * (((d : ℝ) - 1) * E3_err * (F + V ^ 2))) by rw [← habs]; ring]
  have hM4_step : α4 * (edgeM4 d p q (n + 1) - F) ≤
      -(cF * ((d : ℝ) - 1) * ((d : ℝ) * θ ^ 2) + η4 * (1 - (d : ℝ) * θ ^ 4)) * F +
      α4 * (3 * (d : ℝ) * ((d : ℝ) - 1) * θ ^ 4) * V ^ 2 +
      |α4| * E4_err * (d : ℝ) * (F + V ^ 2) := by
    have hM4' : edgeM4 d p q (n + 1) - F =
        -(1 - (d : ℝ) * θ ^ 4) * F +
        θ ^ 4 * ∑ k ∈ Finset.range (d - 1), ladderD d p q n k 4 := by
      change edgePhiX d p q (fun x => x ^ 4) (n + 1) - F = _
      rw [edgePhiX_succ_eq_ladderMk_general hd_pos hp0 hq0 hpq n 4,
        ladderMk_eq_telescope d p q n 4 (d - 1), hdm1_c]
      change θ ^ 4 * (((d : ℝ) - 1 + 1) * F + _) - F = _; ring
    have hsum : ∑ k ∈ Finset.range (d - 1), ladderD d p q n k 4 ≤
        3 * (d : ℝ) * ((d : ℝ) - 1) * V ^ 2 + ((d : ℝ) - 1) * E4_err * (F + V ^ 2) := by
      have ha : ∑ k ∈ Finset.range (d - 1), ladderD d p q n k 4 ≤
          ∑ k ∈ Finset.range (d - 1), (6 * ((k : ℝ) + 1) * V ^ 2 + E4_err * (F + V ^ 2)) :=
        Finset.sum_le_sum fun k hk => by
          have hk_d : k < d := by have := Finset.mem_range.mp hk; omega
          have := (abs_le.mp (hD4_est k hk_d)).2; linarith
      have hb : ∑ k ∈ Finset.range (d - 1), (6 * ((k : ℝ) + 1) * V ^ 2 + E4_err * (F + V ^ 2)) =
          6 * (∑ k ∈ Finset.range (d - 1), ((k : ℝ) + 1)) * V ^ 2 +
          ((d : ℝ) - 1) * E4_err * (F + V ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hdm1_c]
        congr 1
        · have : ∀ k : ℕ, 6 * ((k : ℝ) + 1) * V ^ 2 = (6 * V ^ 2) * ((k : ℝ) + 1) :=
            fun _ => by ring
          simp_rw [this, ← Finset.mul_sum]; ring
        · ring
      rw [hb, hsum_k1] at ha; linarith
    have hc : α4 * (1 - (d : ℝ) * θ ^ 4) =
        cF * ((d : ℝ) - 1) * ((d : ℝ) * θ ^ 2) + η4 * (1 - (d : ℝ) * θ ^ 4) := by
      rw [hα4_eq]; field_simp [h1m4.ne']
    rw [hM4']
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (pow_nonneg hθ_pos.le 4))
      hα4_pos.le
    have habs : α4 = |α4| := (abs_of_pos hα4_pos).symm
    have herr : |α4| * (θ ^ 4 * (((d : ℝ) - 1) * E4_err * (F + V ^ 2))) ≤
        |α4| * E4_err * (d : ℝ) * (F + V ^ 2) := by
      have hnn : 0 ≤ |α4| * E4_err * (F + V ^ 2) := by positivity
      have h1 : θ ^ 4 * ((d : ℝ) - 1) ≤ (d : ℝ) := by
        have := mul_le_mul_of_nonneg_right hθ4_le1 hdm1; linarith
      linarith [mul_le_mul_of_nonneg_right h1 hnn,
        show θ ^ 4 * ((d : ℝ) - 1) * (|α4| * E4_err * (F + V ^ 2)) =
          |α4| * (θ ^ 4 * (((d : ℝ) - 1) * E4_err * (F + V ^ 2))) by ring,
        show (d : ℝ) * (|α4| * E4_err * (F + V ^ 2)) = |α4| * E4_err * (d : ℝ) * (F + V ^ 2) by
          ring]
    linarith [hmul, herr,
      show α4 * (-(1 - (d : ℝ) * θ ^ 4) * F +
          θ ^ 4 * ∑ k ∈ Finset.range (d - 1), ladderD d p q n k 4) =
        -(cF * ((d : ℝ) - 1) * ((d : ℝ) * θ ^ 2) + η4 * (1 - (d : ℝ) * θ ^ 4)) * F +
          α4 * (θ ^ 4 * ∑ k ∈ Finset.range (d - 1), ladderD d p q n k 4) by
        rw [mul_add, show α4 * (-(1 - (d : ℝ) * θ ^ 4) * F) = -(α4 * (1 - (d : ℝ) * θ ^ 4)) * F by
          ring, hc],
      show α4 * (θ ^ 4 * (3 * (d : ℝ) * ((d : ℝ) - 1) * V ^ 2 +
          ((d : ℝ) - 1) * E4_err * (F + V ^ 2))) =
        α4 * (3 * (d : ℝ) * ((d : ℝ) - 1) * θ ^ 4) * V ^ 2 +
          |α4| * (θ ^ 4 * (((d : ℝ) - 1) * E4_err * (F + V ^ 2))) by rw [← habs]; ring]
  have hM6_step : α6 * (edgeM6 d p q (n + 1) - H) ≤
      -(K_2 * (d : ℝ)) * H +
      α6 * (d : ℝ) * C6 * (3 * (d : ℝ) * V * F + 2 * (d : ℝ) ^ 2 * C4_abs * V ^ 3) := by
    have hM6' : edgeM6 d p q (n + 1) - H =
        -(1 - (d : ℝ) * θ ^ 6) * H +
        θ ^ 6 * ∑ k ∈ Finset.range (d - 1), ladderD d p q n k 6 := by
      change edgePhiX d p q (fun x => x ^ 6) (n + 1) - H = _
      rw [edgePhiX_succ_eq_ladderMk_general hd_pos hp0 hq0 hpq n 6,
        ladderMk_eq_telescope d p q n 6 (d - 1), hdm1_c]
      change θ ^ 6 * (((d : ℝ) - 1 + 1) * H + _) - H = _; ring
    have hsum : ∑ k ∈ Finset.range (d - 1), ladderD d p q n k 6 ≤
        ((d : ℝ) - 1) * C6 * (3 * (d : ℝ) * V * F + 2 * (d : ℝ) ^ 2 * C4_abs * V ^ 3) := by
      calc ∑ k ∈ Finset.range (d - 1), ladderD d p q n k 6
          ≤ ∑ _k ∈ Finset.range (d - 1),
              C6 * (3 * (d : ℝ) * V * F + 2 * (d : ℝ) ^ 2 * C4_abs * V ^ 3) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_d : k < d := lt_trans (Finset.mem_range.mp hk) (by omega)
            have hd6 : ladderD d p q n k 6 ≤
                C6 * (ladderMk d p q n k 4 * V + ladderMk d p q n k 2 * F) :=
              (le_abs_self _).trans (ladderD_k6_abs_le (d := d) hp0 hq0 hpq hqp h4q hθ34 hK6 n k)
            have hm4 := mul_le_mul_of_nonneg_right (hM4_le k hk_d) hV_nn
            have hm2 := mul_le_mul_of_nonneg_right (hM2_le k hk_d) hF_nn
            have hsum1 : ladderMk d p q n k 4 * V + ladderMk d p q n k 2 * F ≤
                3 * (d : ℝ) * V * F + 2 * (d : ℝ) ^ 2 * C4_abs * V ^ 3 := by
              linarith [hm4, hm2, show ((d : ℝ) * F + 2 * (d : ℝ) ^ 2 * C4_abs * V ^ 2) * V +
                  2 * (d : ℝ) * V * F = 3 * (d : ℝ) * V * F + 2 * (d : ℝ) ^ 2 * C4_abs * V ^ 3 by
                ring]
            exact hd6.trans (mul_le_mul_of_nonneg_left hsum1 (show 0 ≤ C6 by linarith))
        _ = ((d : ℝ) - 1) * C6 * (3 * (d : ℝ) * V * F + 2 * (d : ℝ) ^ 2 * C4_abs * V ^ 3) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hdm1_c]; ring
    have hc : α6 * (1 - (d : ℝ) * θ ^ 6) = K_2 * (d : ℝ) := by
      rw [hα6_eq]; field_simp [h1m6.ne']
    rw [hM6']
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (pow_nonneg hθ_pos.le 6))
      hα6_pos.le
    have hdrop : θ ^ 6 * ((d : ℝ) - 1) ≤ (d : ℝ) := by
      have := mul_le_mul_of_nonneg_right hθ6_le1 hdm1; linarith
    have hnn : 0 ≤ α6 * C6 * (3 * (d : ℝ) * V * F + 2 * (d : ℝ) ^ 2 * C4_abs * V ^ 3) := by
      positivity
    linarith [hmul, mul_le_mul_of_nonneg_right hdrop hnn,
      show α6 * (-(1 - (d : ℝ) * θ ^ 6) * H +
          θ ^ 6 * ∑ k ∈ Finset.range (d - 1), ladderD d p q n k 6) =
        -(K_2 * (d : ℝ)) * H + α6 * (θ ^ 6 * ∑ k ∈ Finset.range (d - 1), ladderD d p q n k 6) by
        rw [mul_add, show α6 * (-(1 - (d : ℝ) * θ ^ 6) * H) = -(α6 * (1 - (d : ℝ) * θ ^ 6)) * H by
          ring, hc],
      show α6 * (θ ^ 6 * (((d : ℝ) - 1) * C6 *
          (3 * (d : ℝ) * V * F + 2 * (d : ℝ) ^ 2 * C4_abs * V ^ 3))) =
        θ ^ 6 * ((d : ℝ) - 1) * (α6 * C6 *
          (3 * (d : ℝ) * V * F + 2 * (d : ℝ) ^ 2 * C4_abs * V ^ 3)) by ring,
      show (d : ℝ) * (α6 * C6 * (3 * (d : ℝ) * V * F + 2 * (d : ℝ) ^ 2 * C4_abs * V ^ 3)) =
        α6 * (d : ℝ) * C6 * (3 * (d : ℝ) * V * F + 2 * (d : ℝ) ^ 2 * C4_abs * V ^ 3) by ring]
  -- Combine all 4 steps: `S` and `H` cancel IDENTICALLY!
  have hcomb :
      (-Δ +
        ((((d : ℝ) - 1) / 2) * ((d : ℝ) * θ ^ 2) * ε * V -
          2 * t * ((d : ℝ) - 1) * ((d : ℝ) * θ ^ 2) * S +
          cF * ((d : ℝ) - 1) * ((d : ℝ) * θ ^ 2) * F -
          3 * ((d : ℝ) - 1) * ((d : ℝ) - 2) * ((d : ℝ) * θ ^ 2) * ((2 * t ^ 2 - cF) / 3) * V ^ 2 +
          K_2 * (d : ℝ) * H +
          2 * (d : ℝ) ^ 3 * C2 * ε * V ^ 2 +
          6 * (d : ℝ) ^ 3 * (E3_err + E4_err + 4 * (d : ℝ) * C2 * Real.sqrt V) * (F + V ^ 2) +
          (4 * (d : ℝ) ^ 3 * C2 + 2 * K_2 * (d : ℝ) ^ 3 * C4_abs) * V * F)) +
      (2 * t * ((d : ℝ) - 1) * ((d : ℝ) * θ ^ 2) * S +
        α3 * (3 * t * (d : ℝ) * ((d : ℝ) - 1) * θ ^ 3) * V ^ 2 +
        |α3| * E3_err * (d : ℝ) * (F + V ^ 2)) +
      (-(cF * ((d : ℝ) - 1) * ((d : ℝ) * θ ^ 2) + η4 * (1 - (d : ℝ) * θ ^ 4)) * F +
        α4 * (3 * (d : ℝ) * ((d : ℝ) - 1) * θ ^ 4) * V ^ 2 +
        |α4| * E4_err * (d : ℝ) * (F + V ^ 2)) +
      (-(K_2 * (d : ℝ)) * H +
        α6 * (d : ℝ) * C6 * (3 * (d : ℝ) * V * F + 2 * (d : ℝ) ^ 2 * C4_abs * V ^ 3)) =
      -Δ + (((d : ℝ) - 1) / 2) * ((d : ℝ) * θ ^ 2) * ε * V -
      (A_main - err_V2) * V ^ 2 - (η4 * (1 - (d : ℝ) * θ ^ 4) - err_F) * F := by
    rw [hAmain_eq, herrV2_eq, herrF_eq]; ring
  linarith [hlog_le, hsum_D2_eval, hM3_step, hM4_step, hM6_step, hcomb]

/-- Pointwise Phase-2 iteration at a fixed `(p, q)`: uniform negative quadratic discriminant
forces `log Ψ₂(N + k) ≤ log Ψ₂(N) - k γ`, contradicting `EstimableD d p q`. -/
private lemma phase2_trapped_at_q_all_d {d : ℕ} (hd : 2 ≤ d)
    {p q η η4 C2 C3 C4 C6 M_trap cF α3 α4 α6 E3_ub E4_ub A_main err_V2_ub err_F_ub γ : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hqp : q ≤ p) (h4q : p ≤ 4 * q)
    (hθ34 : 1 - p - q ≤ 3 / 4) (hθ_pos : 0 < 1 - p - q)
    (hks_hi : (d : ℝ) * (1 - p - q) ^ 2 ≤ 1)
    (hε0 : 0 ≤ statT p q ^ 2 - 2) (hε_le : statT p q ^ 2 - 2 ≤ 1 / 4)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 8) (hη4_pos : 0 < η4)
    (hC2 : 1 ≤ C2) (hC3 : 1 ≤ C3) (hC4 : 1 ≤ C4) (hC6 : 1 ≤ C6)
    (hK : ∀ t x y : ℝ, 0 ≤ t → t ≤ 2 → |x| ≤ 2 → |y| ≤ 2 → (1 / 4 : ℝ) ≤ 1 + x * y →
      |kernQ2 t x y| ≤ C2 ∧ |kernQ3 t x y - 6 * t| ≤ C3 * (|x| + |y|) ∧
      |kernQ4 t x y - 6| ≤ C4 * (|x| + |y|))
    (hK6 : ∀ t x y : ℝ, 0 ≤ t → t ≤ 2 → |x| ≤ 2 → |y| ≤ 2 → (1 / 4 : ℝ) ≤ 1 + x * y →
      |(1 + x * y) * mergeX t x y ^ 6 - x ^ 6 - y ^ 6 - y * gaugeG6 t x - x * gaugeG6 t y| ≤
        C6 * (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4))
    (h1m3 : 0 < 1 - (d : ℝ) * (1 - p - q) ^ 3)
    (h1m4 : 0 < 1 - (d : ℝ) * (1 - p - q) ^ 4)
    (h1m6 : 0 < 1 - (d : ℝ) * (1 - p - q) ^ 6)
    (hMsmall : 2 * (d : ℝ) * C2 * M_trap ≤ 1)
    (hcF_eq : cF = 1 + 2 * η + (statT p q ^ 2 - 2) / 2)
    (hα3_eq : α3 = -(2 * statT p q * ((d : ℝ) - 1) * ((d : ℝ) * (1 - p - q) ^ 2)) /
      (1 - (d : ℝ) * (1 - p - q) ^ 3))
    (hα4_eq : α4 = (cF * ((d : ℝ) - 1) * ((d : ℝ) * (1 - p - q) ^ 2)) /
      (1 - (d : ℝ) * (1 - p - q) ^ 4) + η4)
    (hα6_eq : α6 = (104 + 10 / η) * (d : ℝ) / (1 - (d : ℝ) * (1 - p - q) ^ 6))
    (hE3_eq : E3_ub = 24 * (d : ℝ) ^ 2 * C2 * M_trap +
      C3 * (2 * (d : ℝ) + 2 * (d : ℝ) ^ 2 * (6 + 4 * C4)) * Real.sqrt M_trap)
    (hE4_eq : E4_ub = 12 * (d : ℝ) ^ 2 * C2 * M_trap +
      C4 * (2 * (d : ℝ) + 2 * (d : ℝ) ^ 2 * (6 + 4 * C4)) * Real.sqrt M_trap)
    (hAmain_eq : A_main =
      3 * ((d : ℝ) - 1) * ((d : ℝ) - 2) * ((d : ℝ) * (1 - p - q) ^ 2) *
        ((2 * statT p q ^ 2 - cF) / 3) -
      α3 * (3 * statT p q * (d : ℝ) * ((d : ℝ) - 1) * (1 - p - q) ^ 3) -
      α4 * (3 * (d : ℝ) * ((d : ℝ) - 1) * (1 - p - q) ^ 4))
    (herrV2_eq : err_V2_ub =
      2 * (d : ℝ) ^ 3 * C2 * (statT p q ^ 2 - 2) +
      6 * (d : ℝ) ^ 3 * (E3_ub + E4_ub + 4 * (d : ℝ) * C2 * Real.sqrt M_trap) +
      (|α3| * E3_ub + |α4| * E4_ub) * (d : ℝ) +
      2 * α6 * (d : ℝ) ^ 3 * C6 * (6 + 4 * C4) * M_trap)
    (herrF_eq : err_F_ub =
      6 * (d : ℝ) ^ 3 * (E3_ub + E4_ub + 4 * (d : ℝ) * C2 * Real.sqrt M_trap) +
      4 * (d : ℝ) ^ 3 * C2 * M_trap +
      2 * (104 + 10 / η) * (d : ℝ) ^ 3 * (6 + 4 * C4) * M_trap +
      (|α3| * E3_ub + |α4| * E4_ub) * (d : ℝ) +
      3 * α6 * (d : ℝ) ^ 2 * C6 * M_trap)
    (hAup_pos : 0 < A_main - err_V2_ub)
    (hBF_pos : 0 < η4 * (1 - (d : ℝ) * (1 - p - q) ^ 4) - err_F_ub)
    (hγ_pos : 0 < γ)
    (hdisc : -(1 - (d : ℝ) * (1 - p - q) ^ 2) +
      ((((d : ℝ) - 1) / 2) * ((d : ℝ) * (1 - p - q) ^ 2) * (statT p q ^ 2 - 2)) ^ 2 /
        (4 * (A_main - err_V2_ub)) = -γ)
    (htrap : ∃ N : ℕ, ∀ k : ℕ, edgeM2 d p q (N + k) ≤ M_trap) :
    ¬ EstimableD d p q := by
  intro hest
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_r : (0 : ℝ) < d := by linarith
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  set θ := 1 - p - q
  set t := statT p q
  set ε := t ^ 2 - 2
  set Δ := 1 - (d : ℝ) * θ ^ 2
  set C4_abs := 6 + 4 * C4
  set K_2 := 104 + 10 / η
  set K_cub := 2 * (d : ℝ) + 2 * (d : ℝ) ^ 2 * C4_abs
  rcases hest with ⟨δ_tv, hδ_tv_pos, hδ_tv_le⟩
  have hu_pos : 0 < statU p q := statU_pos hp0 hq0
  set m₀ : ℝ := 4 * θ ^ 2 * δ_tv ^ 2 / statU p q
  have hm₀_pos : 0 < m₀ := by dsimp [m₀]; positivity
  have hM2_ge : ∀ n : ℕ, m₀ ≤ edgeM2 d p q n := fun n => by
    have hbr := tvDistD_sq_le_of_edgeM2 (d := d) hp0 hq0 hpq n
    have htv := pow_le_pow_left₀ hδ_tv_pos.le (hδ_tv_le n) 2
    have h1 : 4 * θ ^ 2 * δ_tv ^ 2 ≤ statU p q * edgeM2 d p q n :=
      (mul_le_mul_of_nonneg_left htv (by positivity)).trans hbr
    dsimp [m₀]; rw [div_le_iff₀ hu_pos]; linarith
  have hM2_pos : ∀ n : ℕ, 0 < edgeM2 d p q n := fun n => lt_of_lt_of_le hm₀_pos (hM2_ge n)
  rcases htrap with ⟨N, hN_trap⟩
  set logΨ₂ : ℕ → ℝ := fun n =>
    Real.log (edgeM2 d p q n) + α3 * edgeM3 d p q n +
      α4 * edgeM4 d p q n + α6 * edgeM6 d p q n
  have hα6_nn : 0 ≤ α6 := by rw [hα6_eq]; positivity
  have hKcub_nn : 0 ≤ K_cub := by dsimp [K_cub, C4_abs]; positivity
  have hstep : ∀ k : ℕ, logΨ₂ (N + k + 1) ≤ logΨ₂ (N + k) - γ := fun k => by
    set V := edgeM2 d p q (N + k)
    have hVk : V ≤ M_trap := hN_trap k
    have hVsm : 2 * (d : ℝ) * C2 * V ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left hVk (show 0 ≤ 2 * (d : ℝ) * C2 by positivity)
      linarith
    have hsq_V : Real.sqrt V ≤ Real.sqrt M_trap := Real.sqrt_le_sqrt hVk
    set E3_raw := 24 * (d : ℝ) ^ 2 * C2 * V + C3 * K_cub * Real.sqrt V
    set E4_raw := 12 * (d : ℝ) ^ 2 * C2 * V + C4 * K_cub * Real.sqrt V
    set errV2_raw :=
      2 * (d : ℝ) ^ 3 * C2 * ε +
      6 * (d : ℝ) ^ 3 * (E3_raw + E4_raw + 4 * (d : ℝ) * C2 * Real.sqrt V) +
      (|α3| * E3_raw + |α4| * E4_raw) * (d : ℝ) +
      2 * α6 * (d : ℝ) ^ 3 * C6 * C4_abs * V
    set errF_raw :=
      6 * (d : ℝ) ^ 3 * (E3_raw + E4_raw + 4 * (d : ℝ) * C2 * Real.sqrt V) +
      4 * (d : ℝ) ^ 3 * C2 * V +
      2 * K_2 * (d : ℝ) ^ 3 * C4_abs * V +
      (|α3| * E3_raw + |α4| * E4_raw) * (d : ℝ) +
      3 * α6 * (d : ℝ) ^ 2 * C6 * V
    have hE3_le : E3_raw ≤ E3_ub := by
      rw [hE3_eq]
      have h1 := mul_le_mul_of_nonneg_left hVk (show 0 ≤ 24 * (d : ℝ) ^ 2 * C2 by positivity)
      have h2 := mul_le_mul_of_nonneg_left hsq_V (show 0 ≤ C3 * K_cub by positivity)
      dsimp only [E3_raw, K_cub, C4_abs]; linarith
    have hE4_le : E4_raw ≤ E4_ub := by
      rw [hE4_eq]
      have h1 := mul_le_mul_of_nonneg_left hVk (show 0 ≤ 12 * (d : ℝ) ^ 2 * C2 by positivity)
      have h2 := mul_le_mul_of_nonneg_left hsq_V (show 0 ≤ C4 * K_cub by positivity)
      dsimp only [E4_raw, K_cub, C4_abs]; linarith
    have hst' := phase2_four_moment_step_all_d hd
      (cF := cF) (α3 := α3) (α4 := α4) (α6 := α6)
      (E3_err := E3_raw) (E4_err := E4_raw) (A_main := A_main)
      (err_V2 := errV2_raw) (err_F := errF_raw)
      hp0 hq0 hpq hqp h4q hθ34 hθ_pos hks_hi hε0 hε_le hη_pos hη_le hη4_pos
      hC2 hC3 hC4 hC6 hK hK6 (N + k) (hM2_pos (N + k)) (hM2_pos (N + k + 1)) hVsm
      h1m3 h1m4 h1m6 hcF_eq hα3_eq hα4_eq hα6_eq rfl rfl hAmain_eq rfl rfl
    have herrV2_le : errV2_raw ≤ err_V2_ub := by
      rw [herrV2_eq]; dsimp only [errV2_raw]
      have h0a := mul_le_mul_of_nonneg_left hsq_V (show 0 ≤ 4 * (d : ℝ) * C2 by positivity)
      have h0b := mul_le_mul_of_nonneg_left
        (show E3_raw + E4_raw + 4 * (d : ℝ) * C2 * Real.sqrt V ≤
          E3_ub + E4_ub + 4 * (d : ℝ) * C2 * Real.sqrt M_trap by linarith)
        (show 0 ≤ 6 * (d : ℝ) ^ 3 by positivity)
      have h1 := mul_le_mul_of_nonneg_left hE3_le (abs_nonneg α3)
      have h2 := mul_le_mul_of_nonneg_left hE4_le (abs_nonneg α4)
      have h12 := mul_le_mul_of_nonneg_right (add_le_add h1 h2) hd_r.le
      have h3 := mul_le_mul_of_nonneg_left hVk
        (show 0 ≤ 2 * α6 * (d : ℝ) ^ 3 * C6 * C4_abs by dsimp [C4_abs]; positivity)
      dsimp only [C4_abs] at h3 ⊢; linarith
    have herrF_le : errF_raw ≤ err_F_ub := by
      rw [herrF_eq]; dsimp only [errF_raw]
      have h0a := mul_le_mul_of_nonneg_left hsq_V (show 0 ≤ 4 * (d : ℝ) * C2 by positivity)
      have h0b := mul_le_mul_of_nonneg_left
        (show E3_raw + E4_raw + 4 * (d : ℝ) * C2 * Real.sqrt V ≤
          E3_ub + E4_ub + 4 * (d : ℝ) * C2 * Real.sqrt M_trap by linarith)
        (show 0 ≤ 6 * (d : ℝ) ^ 3 by positivity)
      have h1 := mul_le_mul_of_nonneg_left hE3_le (abs_nonneg α3)
      have h2 := mul_le_mul_of_nonneg_left hE4_le (abs_nonneg α4)
      have h12 := mul_le_mul_of_nonneg_right (add_le_add h1 h2) hd_r.le
      have h3 := mul_le_mul_of_nonneg_left hVk (show 0 ≤ 4 * (d : ℝ) ^ 3 * C2 by positivity)
      have h4 := mul_le_mul_of_nonneg_left hVk
        (show 0 ≤ 2 * K_2 * (d : ℝ) ^ 3 * C4_abs by dsimp [K_2, C4_abs]; positivity)
      have h5 := mul_le_mul_of_nonneg_left hVk
        (show 0 ≤ 3 * α6 * (d : ℝ) ^ 2 * C6 by positivity)
      dsimp only [K_2, C4_abs] at h4 ⊢; linarith
    have hF_nn := edgeM4_nonneg (d := d) hp0 hq0 hpq (N + k)
    have hF_drop : 0 ≤ (η4 * (1 - (d : ℝ) * θ ^ 4) - err_F_ub) * edgeM4 d p q (N + k) :=
      mul_nonneg hBF_pos.le hF_nn
    have hquad_le :
        -Δ + (((d : ℝ) - 1) / 2) * ((d : ℝ) * θ ^ 2) * ε * V -
          (A_main - err_V2_ub) * V ^ 2 ≤ -γ := by
      set B := (((d : ℝ) - 1) / 2) * ((d : ℝ) * θ ^ 2) * ε
      set A := A_main - err_V2_ub
      have hcomp : B * V - A * V ^ 2 ≤ B ^ 2 / (4 * A) := by
        have hsq : 0 ≤ (2 * A * V - B) ^ 2 / (4 * A) := by positivity
        have hid : (2 * A * V - B) ^ 2 / (4 * A) = A * V ^ 2 - B * V + B ^ 2 / (4 * A) := by
          field_simp [hAup_pos.ne']; ring
        linarith
      linarith [hcomp, hdisc]
    have hV2_mul : (A_main - err_V2_ub) * V ^ 2 ≤ (A_main - errV2_raw) * V ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [herrV2_le]) (sq_nonneg V)
    have hF_mul : 0 ≤ (η4 * (1 - (d : ℝ) * θ ^ 4) - errF_raw) * edgeM4 d p q (N + k) :=
      le_trans hF_drop (mul_le_mul_of_nonneg_right (by linarith [herrF_le]) hF_nn)
    dsimp only [logΨ₂, Δ, θ, ε, t, V] at hquad_le hV2_mul hF_mul ⊢
    linarith [hst', hV2_mul, hF_mul, hquad_le]
  have hiter : ∀ k : ℕ, logΨ₂ (N + k) ≤ logΨ₂ N - (k : ℝ) * γ := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
        have hk := hstep k
        rw [show N + (k + 1) = N + k + 1 by omega]; push_cast; linarith
  have hlb : ∀ k : ℕ, Real.log m₀ - 8 * |α3| ≤ logΨ₂ (N + k) := fun k => by
    have hlog : Real.log m₀ ≤ Real.log (edgeM2 d p q (N + k)) :=
      Real.log_le_log hm₀_pos (hM2_ge (N + k))
    have hS_bd : -8 * |α3| ≤ α3 * edgeM3 d p q (N + k) := by
      have hM3_le8 : |edgeM3 d p q (N + k)| ≤ 8 := by
        unfold edgeM3 edgePhiX
        calc |∑ s : DTree d (N + k), _|
            ≤ ∑ s : DTree d (N + k), edgeMu d p q (N + k) s * 8 :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => by
                have hxb := (tricritical_box_bounds (d := d) hp0 hq0 hpq hqp h4q hθ34
                  (N + k) 0 s s).2.1
                rw [abs_mul, abs_of_nonneg (edgeMu_pos (d := d) hp0 hq0 hpq (N + k) s).le, abs_pow]
                exact mul_le_mul_of_nonneg_left
                  ((pow_le_pow_left₀ (abs_nonneg _) hxb 3).trans (by norm_num))
                  (edgeMu_pos (d := d) hp0 hq0 hpq (N + k) s).le)
          _ = 8 := by rw [← Finset.sum_mul, sum_edgeMu (d := d) hp0 hq0 (N + k), one_mul]
      have h1 : |α3 * edgeM3 d p q (N + k)| ≤ 8 * |α3| := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hM3_le8 (abs_nonneg _)).trans_eq (mul_comm _ _)
      linarith [(abs_le.mp h1).1]
    have hα4_nn : 0 ≤ α4 := by rw [hα4_eq, hcF_eq]; positivity
    have hM4_nn := mul_nonneg hα4_nn (edgeM4_nonneg (d := d) hp0 hq0 hpq (N + k))
    have hM6_nn := mul_nonneg hα6_nn (edgeM6_nonneg (d := d) hp0 hq0 hpq (N + k))
    dsimp [logΨ₂]; linarith
  obtain ⟨K, hK_gt⟩ := exists_nat_gt ((logΨ₂ N - (Real.log m₀ - 8 * |α3|)) / γ)
  have hK' : logΨ₂ N - (Real.log m₀ - 8 * |α3|) < (K : ℝ) * γ :=
    (div_lt_iff₀ hγ_pos).mp hK_gt
  linarith [hiter K, hlb K]

set_option maxHeartbeats 800000 in
-- Uniform all-d asymptotic Phase-2 Filter.Eventually assembly needs extra heartbeats.
/-- **Uniform All-`d` (`d ≥ 2`) Flagship Phase-2 Exact-Curvature Absorber Theorem:**
For EVERY integer branching degree `d ≥ 2`, EVERY `C_tgt > cTriD d`, and EVERY trapping slope
`C_trap > 0`, there exists `δ > 0` such that for all `q ∈ (qStarD d - δ, qStarD d)` at
`p = pKS_D d q + C_tgt (qStarD d - q)²`: if `edgeM2 d p q (N + k) ≤ C_trap (qStarD d - q)`
eventually, then `¬ EstimableD d p q`! -/
theorem not_estimableD_of_phase2_trapped_all_d {d : ℕ} (hd : 2 ≤ d)
    {C_tgt C_trap : ℝ} (hC_tgt : cTriD d < C_tgt) (_hC_trap : 0 < C_trap) :
    ∃ δ > 0, ∀ q : ℝ, qStarD d - δ < q → q < qStarD d →
      let p := pKS_D d q + C_tgt * (qStarD d - q) ^ 2
      (∃ N : ℕ, ∀ k : ℕ, edgeM2 d p q (N + k) ≤ C_trap * (qStarD d - q)) →
      ¬ EstimableD d p q := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_r : (0 : ℝ) < d := by linarith
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_r
  have hsd_sq : Real.sqrt (d : ℝ) ^ 2 = d := Real.sq_sqrt hd_r.le
  have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1m_inv_sd : 0 < 1 - 1 / Real.sqrt (d : ℝ) := one_sub_inv_sqrt_d_pos hd
  have h1m_inv_d : 0 < 1 - 1 / (d : ℝ) := by
    rw [sub_pos, div_lt_one hd_r]; linarith
  have h1m_inv_d2 : 0 < 1 - 1 / (d : ℝ) ^ 2 := by
    rw [sub_pos, div_lt_one (sq_pos_of_pos hd_r)]; nlinarith only [hd2]
  have haCub_pos : 0 < aCubD d := aCubD_pos hd
  have hdeps_pos : 0 < dEpsD d := dEpsD_pos hd
  have hcTri_pos : 0 < cTriD d := cTriD_pos hd
  have hC_tgt_pos : 0 < C_tgt := lt_trans hcTri_pos hC_tgt
  obtain ⟨C2, hC2, C3, hC3, C4, hC4, hK⟩ := exists_kernQ_box_bounds
  obtain ⟨C6, hC6, hK6⟩ := exists_F6_box_bound
  -- Choose `A_tgt < aCubD d` still strictly above the fold curvature required by `C_tgt > cTriD d`!
  set b_lin : ℝ := (((d : ℝ) - 1) / 2) * dEpsD d
  have hb_pos : 0 < b_lin := by dsimp [b_lin]; positivity
  have hdisc_at : b_lin ^ 2 / (4 * aCubD d) = 2 * Real.sqrt (d : ℝ) * cTriD d :=
    (cTriD_fold_identity hd).symm
  have hgap_pos : 0 < 2 * Real.sqrt (d : ℝ) * C_tgt - b_lin ^ 2 / (4 * aCubD d) := by
    rw [hdisc_at]; nlinarith only [hsd_pos, hC_tgt]
  -- Pick `δ_A ∈ (0, aCubD d / 2)` so `b_lin² / (4 (aCubD d - δ_A)) < 2 √d C_tgt`.
  set δ_A : ℝ := min (aCubD d / 2)
    (aCubD d * (2 * Real.sqrt (d : ℝ) * C_tgt - b_lin ^ 2 / (4 * aCubD d)) /
      (4 * Real.sqrt (d : ℝ) * C_tgt + 1))
  have hδA_pos : 0 < δ_A :=
    lt_min (by positivity) (div_pos (mul_pos haCub_pos hgap_pos) (by positivity))
  have hδA_half : δ_A ≤ aCubD d / 2 := min_le_left _ _
  have hA_lo_pos : 0 < aCubD d - δ_A := by linarith
  have hdisc_strict : b_lin ^ 2 / (4 * (aCubD d - δ_A)) < 2 * Real.sqrt (d : ℝ) * C_tgt := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : δ_A ≤ aCubD d * (2 * Real.sqrt (d : ℝ) * C_tgt - b_lin ^ 2 / (4 * aCubD d)) /
        (4 * Real.sqrt (d : ℝ) * C_tgt + 1) := min_le_right _ _
    have h2 : δ_A * (4 * Real.sqrt (d : ℝ) * C_tgt + 1) ≤
        aCubD d * (2 * Real.sqrt (d : ℝ) * C_tgt - b_lin ^ 2 / (4 * aCubD d)) :=
      (le_div_iff₀ (by positivity)).mp h1
    have h3 : aCubD d * (b_lin ^ 2 / (4 * aCubD d)) = b_lin ^ 2 / 4 := by
      field_simp [haCub_pos.ne']
    have h2' : δ_A * (4 * Real.sqrt (d : ℝ) * C_tgt + 1) ≤
        aCubD d * (2 * Real.sqrt (d : ℝ) * C_tgt) - b_lin ^ 2 / 4 := by
      rw [mul_sub, h3] at h2; exact h2
    have hpos : 0 < 8 * Real.sqrt (d : ℝ) * C_tgt * δ_A + 4 * δ_A := by positivity
    linarith [h2', hpos]
  -- Exact tricritical limit of `A_main` as `(η, η4) → (0, 0)`!
  set α3_0 : ℝ := -(2 * Real.sqrt 2 * ((d : ℝ) - 1)) / (1 - 1 / Real.sqrt (d : ℝ))
  have hlim_aCub :
      3 * ((d : ℝ) - 1) * ((d : ℝ) - 2) * 1 * ((2 * Real.sqrt 2 ^ 2 - 1) / 3) -
      α3_0 * (3 * Real.sqrt 2 * (d : ℝ) * ((d : ℝ) - 1) * (1 / Real.sqrt (d : ℝ)) ^ 3) -
      (((d : ℝ) - 1) / (1 - 1 / (d : ℝ))) *
        (3 * (d : ℝ) * ((d : ℝ) - 1) * (1 / (d : ℝ) ^ 2)) =
      aCubD d := by
    have h1 : (1 / Real.sqrt (d : ℝ)) ^ 3 = 1 / ((d : ℝ) * Real.sqrt (d : ℝ)) := by
      rw [div_pow, one_pow,
        show Real.sqrt (d : ℝ) ^ 3 = Real.sqrt (d : ℝ) ^ 2 * Real.sqrt (d : ℝ) by ring, hsd_sq]
    have h2 : (1 - 1 / Real.sqrt (d : ℝ)) * (Real.sqrt (d : ℝ) + 1) =
        ((d : ℝ) - 1) / Real.sqrt (d : ℝ) := by
      field_simp [hsd_pos.ne']; nlinarith only [hsd_sq]
    have h3 : ((d : ℝ) - 1) / (1 - 1 / (d : ℝ)) = (d : ℝ) := by
      rw [div_eq_iff h1m_inv_d.ne']; field_simp [hd_r.ne']
    have hα3 : α3_0 = -2 * Real.sqrt 2 * Real.sqrt (d : ℝ) * (Real.sqrt (d : ℝ) + 1) := by
      dsimp [α3_0]
      rw [div_eq_iff h1m_inv_sd.ne']
      calc -(2 * Real.sqrt 2 * ((d : ℝ) - 1))
          = -2 * Real.sqrt 2 * Real.sqrt (d : ℝ) * (((d : ℝ) - 1) / Real.sqrt (d : ℝ)) := by
            field_simp [hsd_pos.ne']
        _ = -2 * Real.sqrt 2 * Real.sqrt (d : ℝ) * (Real.sqrt (d : ℝ) + 1) *
            (1 - 1 / Real.sqrt (d : ℝ)) := by rw [← h2]; ring
    have ht2 : α3_0 * (3 * Real.sqrt 2 * (d : ℝ) * ((d : ℝ) - 1) * (1 / Real.sqrt (d : ℝ)) ^ 3) =
        -12 * (Real.sqrt (d : ℝ) + 1) * ((d : ℝ) - 1) := by
      rw [h1, hα3]
      have hcancel : (d : ℝ) * Real.sqrt (d : ℝ) * (1 / ((d : ℝ) * Real.sqrt (d : ℝ))) = 1 := by
        field_simp [hd_r.ne', hsd_pos.ne']
      calc -2 * Real.sqrt 2 * Real.sqrt (d : ℝ) * (Real.sqrt (d : ℝ) + 1) *
            (3 * Real.sqrt 2 * (d : ℝ) * ((d : ℝ) - 1) * (1 / ((d : ℝ) * Real.sqrt (d : ℝ))))
          = -6 * (Real.sqrt 2 ^ 2) * (Real.sqrt (d : ℝ) + 1) * ((d : ℝ) - 1) *
              ((d : ℝ) * Real.sqrt (d : ℝ) * (1 / ((d : ℝ) * Real.sqrt (d : ℝ)))) := by ring
        _ = -12 * (Real.sqrt (d : ℝ) + 1) * ((d : ℝ) - 1) := by rw [h2_sq, hcancel]; ring
    have ht3 : (((d : ℝ) - 1) / (1 - 1 / (d : ℝ))) *
        (3 * (d : ℝ) * ((d : ℝ) - 1) * (1 / (d : ℝ) ^ 2)) = 3 * ((d : ℝ) - 1) := by
      rw [h3]; field_simp [hd_r.ne']
    rw [ht2, ht3, h2_sq]; unfold aCubD; ring
  -- Pick tiny `η ∈ (0, 1/8]` and `η4 > 0` so `A_main(q*) > aCubD d - δ_A / 2`!
  set η : ℝ := min (1 / 8) (δ_A / (30 * ((d : ℝ) ^ 2 + 1)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le : η ≤ 1 / 8 := min_le_left _ _
  set η4 : ℝ := δ_A / (24 * ((d : ℝ) ^ 2 + 1))
  have hη4_pos : 0 < η4 := by dsimp [η4]; positivity
  -- Define continuous functions along `q → qStarD d⁻` (deep curves opaque for kernel speed)!
  set Fq := nhdsWithin (qStarD d) (Set.Iio (qStarD d))
  let pFn : ℝ → ℝ := fun q => pKS_D d q + C_tgt * (qStarD d - q) ^ 2
  let θFn : ℝ → ℝ := fun q => 1 - pFn q - q
  let tFn : ℝ → ℝ := fun q => statT (pFn q) q
  let εFn : ℝ → ℝ := fun q => tFn q ^ 2 - 2
  let ΔFn : ℝ → ℝ := fun q => 1 - (d : ℝ) * θFn q ^ 2
  let MtrapFn : ℝ → ℝ := fun q => C_trap * (qStarD d - q)
  let C4_abs : ℝ := 6 + 4 * C4
  let K_2 : ℝ := 104 + 10 / η
  let K_cub : ℝ := 2 * (d : ℝ) + 2 * (d : ℝ) ^ 2 * C4_abs
  obtain ⟨cFFn, hcF_def⟩ : ∃ f : ℝ → ℝ, f = fun q => 1 + 2 * η + εFn q / 2 := ⟨_, rfl⟩
  obtain ⟨α3Fn, hα3_def⟩ : ∃ f : ℝ → ℝ, f = fun q =>
      -(2 * tFn q * ((d : ℝ) - 1) * ((d : ℝ) * θFn q ^ 2)) / (1 - (d : ℝ) * θFn q ^ 3) := ⟨_, rfl⟩
  obtain ⟨α4Fn, hα4_def⟩ : ∃ f : ℝ → ℝ, f = fun q =>
      (cFFn q * ((d : ℝ) - 1) * ((d : ℝ) * θFn q ^ 2)) / (1 - (d : ℝ) * θFn q ^ 4) + η4 :=
    ⟨_, rfl⟩
  obtain ⟨α6Fn, hα6_def⟩ : ∃ f : ℝ → ℝ, f = fun q =>
      K_2 * (d : ℝ) / (1 - (d : ℝ) * θFn q ^ 6) := ⟨_, rfl⟩
  obtain ⟨E3Fn, hE3_def⟩ : ∃ f : ℝ → ℝ, f = fun q =>
      24 * (d : ℝ) ^ 2 * C2 * MtrapFn q + C3 * K_cub * Real.sqrt (MtrapFn q) := ⟨_, rfl⟩
  obtain ⟨E4Fn, hE4_def⟩ : ∃ f : ℝ → ℝ, f = fun q =>
      12 * (d : ℝ) ^ 2 * C2 * MtrapFn q + C4 * K_cub * Real.sqrt (MtrapFn q) := ⟨_, rfl⟩
  obtain ⟨AmainFn, hAmain_def⟩ : ∃ f : ℝ → ℝ, f = fun q =>
      3 * ((d : ℝ) - 1) * ((d : ℝ) - 2) * ((d : ℝ) * θFn q ^ 2) *
        ((2 * tFn q ^ 2 - cFFn q) / 3) -
      α3Fn q * (3 * tFn q * (d : ℝ) * ((d : ℝ) - 1) * θFn q ^ 3) -
      α4Fn q * (3 * (d : ℝ) * ((d : ℝ) - 1) * θFn q ^ 4) := ⟨_, rfl⟩
  obtain ⟨errV2Fn, herrV2_def⟩ : ∃ f : ℝ → ℝ, f = fun q =>
      2 * (d : ℝ) ^ 3 * C2 * εFn q +
      6 * (d : ℝ) ^ 3 * (E3Fn q + E4Fn q + 4 * (d : ℝ) * C2 * Real.sqrt (MtrapFn q)) +
      (|α3Fn q| * E3Fn q + |α4Fn q| * E4Fn q) * (d : ℝ) +
      2 * α6Fn q * (d : ℝ) ^ 3 * C6 * C4_abs * MtrapFn q := ⟨_, rfl⟩
  obtain ⟨errFFn, herrF_def⟩ : ∃ f : ℝ → ℝ, f = fun q =>
      6 * (d : ℝ) ^ 3 * (E3Fn q + E4Fn q + 4 * (d : ℝ) * C2 * Real.sqrt (MtrapFn q)) +
      4 * (d : ℝ) ^ 3 * C2 * MtrapFn q +
      2 * K_2 * (d : ℝ) ^ 3 * C4_abs * MtrapFn q +
      (|α3Fn q| * E3Fn q + |α4Fn q| * E4Fn q) * (d : ℝ) +
      3 * α6Fn q * (d : ℝ) ^ 2 * C6 * MtrapFn q := ⟨_, rfl⟩
  -- Evaluate at `q = qStarD d`!
  have hp_at : pFn (qStarD d) = pStarD d := by dsimp [pFn]; rw [pStarD_eq_pKS_D]; ring
  have hθ_at : θFn (qStarD d) = 1 / Real.sqrt (d : ℝ) := by
    dsimp [θFn]; rw [hp_at]; linarith [pStarD_add_qStarD d]
  have hθ2_at : θFn (qStarD d) ^ 2 = 1 / (d : ℝ) := by rw [hθ_at, div_pow, one_pow, hsd_sq]
  have hθ3_at : (d : ℝ) * θFn (qStarD d) ^ 3 = 1 / Real.sqrt (d : ℝ) := by
    rw [hθ_at, show (1 / Real.sqrt (d : ℝ)) ^ 3 = (1 / Real.sqrt (d : ℝ)) ^ 2 *
      (1 / Real.sqrt (d : ℝ)) by ring, div_pow, one_pow, hsd_sq]
    field_simp [hd_r.ne', hsd_pos.ne']
  have hθ4_at : (d : ℝ) * θFn (qStarD d) ^ 4 = 1 / (d : ℝ) := by
    rw [show θFn (qStarD d) ^ 4 = (θFn (qStarD d) ^ 2) ^ 2 by ring, hθ2_at]
    field_simp [hd_r.ne']
  have hθ6_at : (d : ℝ) * θFn (qStarD d) ^ 6 = 1 / (d : ℝ) ^ 2 := by
    rw [show θFn (qStarD d) ^ 6 = (θFn (qStarD d) ^ 2) ^ 3 by ring, hθ2_at]
    field_simp [hd_r.ne']
  have ht_at : tFn (qStarD d) = Real.sqrt 2 := by
    dsimp [tFn]; rw [hp_at]; exact statT_tricritical_eq hd
  have hε_at : εFn (qStarD d) = 0 := by dsimp [εFn]; rw [ht_at, h2_sq]; ring
  have hMtrap_at : MtrapFn (qStarD d) = 0 := by dsimp [MtrapFn]; ring
  have hE3_at : E3Fn (qStarD d) = 0 := by rw [hE3_def]; dsimp only; rw [hMtrap_at]; simp
  have hE4_at : E4Fn (qStarD d) = 0 := by rw [hE4_def]; dsimp only; rw [hMtrap_at]; simp
  have herrV2_at : errV2Fn (qStarD d) = 0 := by
    rw [herrV2_def]; dsimp only; rw [hε_at, hE3_at, hE4_at, hMtrap_at]; simp
  have herrF_at : errFFn (qStarD d) = 0 := by
    rw [herrF_def]; dsimp only; rw [hE3_at, hE4_at, hMtrap_at]; simp
  have hAmain_at_gt : aCubD d - δ_A < AmainFn (qStarD d) := by
    rw [hAmain_def, hα3_def, hα4_def, hcF_def]; dsimp only
    rw [hθ2_at, ht_at, hε_at, hθ3_at, hθ4_at]
    have hd_inv : (d : ℝ) * (1 / (d : ℝ)) = 1 := by field_simp [hd_r.ne']
    rw [hd_inv, hθ_at]
    have hθ4_s : (1 / Real.sqrt (d : ℝ)) ^ 4 = 1 / (d : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, div_pow, one_pow, hsd_sq]; ring
    have hrew :
        3 * ((d : ℝ) - 1) * ((d : ℝ) - 2) * 1 *
          ((2 * Real.sqrt 2 ^ 2 - (1 + 2 * η + 0 / 2)) / 3) -
        -(2 * Real.sqrt 2 * ((d : ℝ) - 1) * 1) / (1 - 1 / Real.sqrt (d : ℝ)) *
          (3 * Real.sqrt 2 * (d : ℝ) * ((d : ℝ) - 1) * (1 / Real.sqrt (d : ℝ)) ^ 3) -
        ((1 + 2 * η + 0 / 2) * ((d : ℝ) - 1) * 1 / (1 - 1 / (d : ℝ)) + η4) *
          (3 * (d : ℝ) * ((d : ℝ) - 1) * (1 / Real.sqrt (d : ℝ)) ^ 4) =
        aCubD d -
        (2 * η) * ((d : ℝ) - 1) * ((d : ℝ) - 2) -
        (2 * η) * ((d : ℝ) - 1) / (1 - 1 / (d : ℝ)) *
          (3 * (d : ℝ) * ((d : ℝ) - 1) / (d : ℝ) ^ 2) -
        η4 * (3 * (d : ℝ) * ((d : ℝ) - 1) / (d : ℝ) ^ 2) := by
      rw [← hlim_aCub, hθ4_s]; dsimp [α3_0]; ring
    rw [hrew]
    have h1 : 1 / (1 - 1 / (d : ℝ)) ≤ 2 := by
      rw [div_le_iff₀ h1m_inv_d]
      have : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd2
      linarith
    have h2 : 3 * (d : ℝ) * ((d : ℝ) - 1) / (d : ℝ) ^ 2 ≤ 3 := by
      rw [div_le_iff₀ (sq_pos_of_pos hd_r)]; nlinarith only [hd_r]
    have h3 : (2 * η) * ((d : ℝ) - 1) / (1 - 1 / (d : ℝ)) *
        (3 * (d : ℝ) * ((d : ℝ) - 1) / (d : ℝ) ^ 2) ≤ 12 * η * (d : ℝ) := by
      have ha : 0 ≤ (2 * η) * ((d : ℝ) - 1) := mul_nonneg (by positivity) hdm1_pos.le
      have hb : (2 * η) * ((d : ℝ) - 1) / (1 - 1 / (d : ℝ)) ≤ 4 * η * ((d : ℝ) - 1) := by
        rw [div_eq_mul_one_div]
        have hm := mul_le_mul_of_nonneg_left h1 ha
        linarith
      have hc : 0 ≤ 3 * (d : ℝ) * ((d : ℝ) - 1) / (d : ℝ) ^ 2 :=
        div_nonneg (by positivity) (sq_nonneg _)
      have hm1 := mul_le_mul_of_nonneg_right hb hc
      have hm2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * η * ((d : ℝ) - 1) by positivity)
      have hm3 : 4 * η * ((d : ℝ) - 1) * 3 ≤ 12 * η * (d : ℝ) := by nlinarith only [hη_pos]
      linarith
    have h4 : (2 * η) * ((d : ℝ) - 1) * ((d : ℝ) - 2) + 12 * η * (d : ℝ) ≤
        5 * η * ((d : ℝ) ^ 2 + 1) := by
      have hpoly : 2 * ((d : ℝ) - 1) * ((d : ℝ) - 2) + 12 * (d : ℝ) ≤
          5 * ((d : ℝ) ^ 2 + 1) := by nlinarith only [hd2, sq_nonneg ((d : ℝ) - 2)]
      have hm := mul_le_mul_of_nonneg_left hpoly hη_pos.le
      linarith
    have h5 : 5 * η * ((d : ℝ) ^ 2 + 1) ≤ δ_A / 6 := by
      have hη_bd : η ≤ δ_A / (30 * ((d : ℝ) ^ 2 + 1)) := min_le_right _ _
      have hm := mul_le_mul_of_nonneg_right hη_bd
        (show 0 ≤ 5 * ((d : ℝ) ^ 2 + 1) by positivity)
      have heq : δ_A / (30 * ((d : ℝ) ^ 2 + 1)) * (5 * ((d : ℝ) ^ 2 + 1)) = δ_A / 6 := by
        field_simp [show (d : ℝ) ^ 2 + 1 ≠ 0 by positivity]; ring
      linarith
    have h6 : η4 * (3 * (d : ℝ) * ((d : ℝ) - 1) / (d : ℝ) ^ 2) ≤ δ_A / 8 := by
      have hm := mul_le_mul_of_nonneg_left h2 hη4_pos.le
      have h7 : η4 * 3 ≤ δ_A / 8 := by
        dsimp [η4]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [hδA_pos, hd2]
      linarith
    linarith
  -- Continuity at `qStarD d` (explicit combinators, zero `fun_prop` overhead)!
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
  have hMtrap_cont : ContinuousAt MtrapFn (qStarD d) :=
    continuousAt_const.mul (continuousAt_const.sub continuousAt_id)
  have hden3_ne : 1 - (d : ℝ) * θFn (qStarD d) ^ 3 ≠ 0 := by rw [hθ3_at]; exact h1m_inv_sd.ne'
  have hden4_ne : 1 - (d : ℝ) * θFn (qStarD d) ^ 4 ≠ 0 := by rw [hθ4_at]; exact h1m_inv_d.ne'
  have hden6_ne : 1 - (d : ℝ) * θFn (qStarD d) ^ 6 ≠ 0 := by rw [hθ6_at]; exact h1m_inv_d2.ne'
  have hcF_cont : ContinuousAt cFFn (qStarD d) := by
    rw [hcF_def]; exact continuousAt_const.add (hε_cont.div_const 2)
  have hα3_cont : ContinuousAt α3Fn (qStarD d) := by
    rw [hα3_def]
    exact ((((continuousAt_const.mul ht_cont).mul continuousAt_const).mul
      (continuousAt_const.mul (hθ_cont.pow 2))).neg).div
      (continuousAt_const.sub (continuousAt_const.mul (hθ_cont.pow 3))) hden3_ne
  have hα4_cont : ContinuousAt α4Fn (qStarD d) := by
    rw [hα4_def]
    exact (((hcF_cont.mul continuousAt_const).mul (continuousAt_const.mul (hθ_cont.pow 2))).div
      (continuousAt_const.sub (continuousAt_const.mul (hθ_cont.pow 4))) hden4_ne).add
      continuousAt_const
  have hα6_cont : ContinuousAt α6Fn (qStarD d) := by
    rw [hα6_def]
    exact continuousAt_const.div
      (continuousAt_const.sub (continuousAt_const.mul (hθ_cont.pow 6))) hden6_ne
  have hsqM_cont : ContinuousAt (fun q => Real.sqrt (MtrapFn q)) (qStarD d) :=
    Real.continuous_sqrt.continuousAt.comp hMtrap_cont
  have hE3_cont : ContinuousAt E3Fn (qStarD d) := by
    rw [hE3_def]; exact (continuousAt_const.mul hMtrap_cont).add (continuousAt_const.mul hsqM_cont)
  have hE4_cont : ContinuousAt E4Fn (qStarD d) := by
    rw [hE4_def]; exact (continuousAt_const.mul hMtrap_cont).add (continuousAt_const.mul hsqM_cont)
  have hAmain_cont : ContinuousAt AmainFn (qStarD d) := by
    rw [hAmain_def]
    have hA1 : ContinuousAt (fun q =>
        3 * ((d : ℝ) - 1) * ((d : ℝ) - 2) * ((d : ℝ) * θFn q ^ 2) *
          ((2 * tFn q ^ 2 - cFFn q) / 3)) (qStarD d) :=
      (continuousAt_const.mul (continuousAt_const.mul (hθ_cont.pow 2))).mul
        (((continuousAt_const.mul (ht_cont.pow 2)).sub hcF_cont).div_const 3)
    have hA2 : ContinuousAt (fun q =>
        α3Fn q * (3 * tFn q * (d : ℝ) * ((d : ℝ) - 1) * θFn q ^ 3)) (qStarD d) :=
      hα3_cont.mul ((((continuousAt_const.mul ht_cont).mul continuousAt_const).mul
        continuousAt_const).mul (hθ_cont.pow 3))
    have hA3 : ContinuousAt (fun q =>
        α4Fn q * (3 * (d : ℝ) * ((d : ℝ) - 1) * θFn q ^ 4)) (qStarD d) :=
      hα4_cont.mul (continuousAt_const.mul (hθ_cont.pow 4))
    exact (hA1.sub hA2).sub hA3
  have herrV2_cont : ContinuousAt errV2Fn (qStarD d) := by
    rw [herrV2_def]
    have hV1 : ContinuousAt (fun q => 2 * (d : ℝ) ^ 3 * C2 * εFn q) (qStarD d) :=
      continuousAt_const.mul hε_cont
    have hV2 : ContinuousAt (fun q =>
        6 * (d : ℝ) ^ 3 * (E3Fn q + E4Fn q + 4 * (d : ℝ) * C2 * Real.sqrt (MtrapFn q)))
        (qStarD d) :=
      continuousAt_const.mul ((hE3_cont.add hE4_cont).add (continuousAt_const.mul hsqM_cont))
    have hV3 : ContinuousAt (fun q =>
        (|α3Fn q| * E3Fn q + |α4Fn q| * E4Fn q) * (d : ℝ)) (qStarD d) :=
      ((hα3_cont.abs.mul hE3_cont).add (hα4_cont.abs.mul hE4_cont)).mul continuousAt_const
    have hV4 : ContinuousAt (fun q =>
        2 * α6Fn q * (d : ℝ) ^ 3 * C6 * C4_abs * MtrapFn q) (qStarD d) :=
      ((((continuousAt_const.mul hα6_cont).mul continuousAt_const).mul continuousAt_const).mul
        continuousAt_const).mul hMtrap_cont
    exact ((hV1.add hV2).add hV3).add hV4
  have herrF_cont : ContinuousAt errFFn (qStarD d) := by
    rw [herrF_def]
    have hF1 : ContinuousAt (fun q =>
        6 * (d : ℝ) ^ 3 * (E3Fn q + E4Fn q + 4 * (d : ℝ) * C2 * Real.sqrt (MtrapFn q)))
        (qStarD d) :=
      continuousAt_const.mul ((hE3_cont.add hE4_cont).add (continuousAt_const.mul hsqM_cont))
    have hF2 : ContinuousAt (fun q => 4 * (d : ℝ) ^ 3 * C2 * MtrapFn q) (qStarD d) :=
      continuousAt_const.mul hMtrap_cont
    have hF3 : ContinuousAt (fun q => 2 * K_2 * (d : ℝ) ^ 3 * C4_abs * MtrapFn q) (qStarD d) :=
      continuousAt_const.mul hMtrap_cont
    have hF4 : ContinuousAt (fun q =>
        (|α3Fn q| * E3Fn q + |α4Fn q| * E4Fn q) * (d : ℝ)) (qStarD d) :=
      ((hα3_cont.abs.mul hE3_cont).add (hα4_cont.abs.mul hE4_cont)).mul continuousAt_const
    have hF5 : ContinuousAt (fun q =>
        3 * α6Fn q * (d : ℝ) ^ 2 * C6 * MtrapFn q) (qStarD d) :=
      (((continuousAt_const.mul hα6_cont).mul continuousAt_const).mul continuousAt_const).mul
        hMtrap_cont
    exact (((hF1.add hF2).add hF3).add hF4).add hF5
  -- Directional limits along `Fq = nhdsWithin (qStarD d) (Iio (qStarD d))`!
  have hlim_Δ := tendsto_Delta_div_sq hd C_tgt
  have hlim_ε := tendsto_eps_div hd C_tgt
  have hlim_dθ2 : Filter.Tendsto (fun q => (d : ℝ) * θFn q ^ 2) Fq (nhds 1) := by
    have hc : ContinuousAt (fun q => (d : ℝ) * θFn q ^ 2) (qStarD d) :=
      continuousAt_const.mul (hθ_cont.pow 2)
    have h1 : (d : ℝ) * θFn (qStarD d) ^ 2 = 1 := by rw [hθ2_at]; field_simp [hd_r.ne']
    rw [← h1]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_B : Filter.Tendsto
      (fun q => (((d : ℝ) - 1) / 2) * ((d : ℝ) * θFn q ^ 2) * (εFn q / (qStarD d - q))) Fq
      (nhds b_lin) := by
    have h := ((tendsto_const_nhds (x := ((d : ℝ) - 1) / 2)).mul hlim_dθ2).mul hlim_ε
    simpa only [mul_one, b_lin] using h
  have hlim_Aup : Filter.Tendsto (fun q => AmainFn q - errV2Fn q) Fq
      (nhds (AmainFn (qStarD d))) := by
    have hc : ContinuousAt (fun q => AmainFn q - errV2Fn q) (qStarD d) :=
      hAmain_cont.sub herrV2_cont
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (qStarD d)))
    simpa only [herrV2_at, sub_zero] using h
  have hlim_BF : Filter.Tendsto (fun q => η4 * (1 - (d : ℝ) * θFn q ^ 4) - errFFn q) Fq
      (nhds (η4 * (1 - 1 / (d : ℝ)))) := by
    have hc : ContinuousAt (fun q => η4 * (1 - (d : ℝ) * θFn q ^ 4) - errFFn q) (qStarD d) :=
      (continuousAt_const.mul (continuousAt_const.sub
        (continuousAt_const.mul (hθ_cont.pow 4)))).sub herrF_cont
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (qStarD d)))
    simpa only [hθ4_at, herrF_at, sub_zero] using h
  have hlim_disc : Filter.Tendsto
      (fun q => -(ΔFn q / (qStarD d - q) ^ 2) +
        ((((d : ℝ) - 1) / 2) * ((d : ℝ) * θFn q ^ 2) * (εFn q / (qStarD d - q))) ^ 2 /
          (4 * (AmainFn q - errV2Fn q))) Fq
      (nhds (-(2 * Real.sqrt (d : ℝ) * C_tgt) + b_lin ^ 2 / (4 * AmainFn (qStarD d)))) := by
    have hne : 4 * AmainFn (qStarD d) ≠ 0 := by linarith
    exact hlim_Δ.neg.add ((hlim_B.pow 2).div (hlim_Aup.const_mul 4) hne)
  have hdisc_neg :
      -(2 * Real.sqrt (d : ℝ) * C_tgt) + b_lin ^ 2 / (4 * AmainFn (qStarD d)) < 0 := by
    have hcmp : b_lin ^ 2 / (4 * AmainFn (qStarD d)) ≤ b_lin ^ 2 / (4 * (aCubD d - δ_A)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    linarith [hdisc_strict]
  -- Collect `Filter.Eventually` hypotheses!
  have ev_lt : ∀ᶠ q in Fq, q < qStarD d := self_mem_nhdsWithin
  have ev_p0 : ∀ᶠ q in Fq, 0 < pFn q :=
    (hp_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Ioi_mem_nhds (by rw [hp_at]; exact pStarD_pos hd))
  have ev_q0 : ∀ᶠ q in Fq, 0 < q :=
    (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds (qStarD_pos hd))
  have ev_qp : ∀ᶠ q in Fq, q < pFn q := by
    have hc : ContinuousAt (fun q => pFn q - q) (qStarD d) := hp_cont.sub continuousAt_id
    have hpos : 0 < pFn (qStarD d) - qStarD d := by
      rw [hp_at, pStarD_eq_ratio_qStarD]
      have := sqrt3_bounds.1; nlinarith only [this, qStarD_pos hd]
    exact ((hc.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hpos)).mono
      fun _ h => by linarith
  have ev_4q : ∀ᶠ q in Fq, pFn q < 4 * q := by
    have hc : ContinuousAt (fun q => 4 * q - pFn q) (qStarD d) :=
      (continuousAt_const.mul continuousAt_id).sub hp_cont
    have hpos : 0 < 4 * qStarD d - pFn (qStarD d) := by
      rw [hp_at, pStarD_eq_ratio_qStarD]
      have := sqrt3_bounds.2; nlinarith only [this, qStarD_pos hd]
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
  have ev_1m6 : ∀ᶠ q in Fq, 0 < 1 - (d : ℝ) * θFn q ^ 6 := by
    have hc : ContinuousAt (fun q => 1 - (d : ℝ) * θFn q ^ 6) (qStarD d) :=
      continuousAt_const.sub (continuousAt_const.mul (hθ_cont.pow 6))
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Ioi_mem_nhds (by rw [hθ6_at]; exact h1m_inv_d2))
  have ev_ε_pos : ∀ᶠ q in Fq, 0 < εFn q :=
    (hlim_ε.eventually (Ioi_mem_nhds hdeps_pos)).and ev_lt |>.mono fun q ⟨h1, h2⟩ =>
      (div_pos_iff_of_pos_right (sub_pos.mpr h2)).mp h1
  have ev_ε_le : ∀ᶠ q in Fq, εFn q < 1 / 4 :=
    (hε_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by rw [hε_at]; norm_num))
  have ev_Msmall : ∀ᶠ q in Fq, 2 * (d : ℝ) * C2 * MtrapFn q < 1 := by
    have hc : ContinuousAt (fun q => 2 * (d : ℝ) * C2 * MtrapFn q) (qStarD d) :=
      continuousAt_const.mul hMtrap_cont
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by rw [hMtrap_at, mul_zero]; norm_num))
  have ev_Aup : ∀ᶠ q in Fq, 0 < AmainFn q - errV2Fn q :=
    hlim_Aup.eventually (Ioi_mem_nhds (by linarith))
  have ev_BF : ∀ᶠ q in Fq, 0 < η4 * (1 - (d : ℝ) * θFn q ^ 4) - errFFn q :=
    hlim_BF.eventually (Ioi_mem_nhds (mul_pos hη4_pos h1m_inv_d))
  have ev_disc : ∀ᶠ q in Fq,
      -(ΔFn q / (qStarD d - q) ^ 2) +
        ((((d : ℝ) - 1) / 2) * ((d : ℝ) * θFn q ^ 2) * (εFn q / (qStarD d - q))) ^ 2 /
          (4 * (AmainFn q - errV2Fn q)) < 0 :=
    hlim_disc.eventually (Iio_mem_nhds hdisc_neg)
  have ev_all := ev_lt.and (ev_p0.and (ev_q0.and (ev_qp.and (ev_4q.and (ev_θ_pos.and
    (ev_θ34.and (ev_1m3.and (ev_1m4.and (ev_1m6.and (ev_ε_pos.and (ev_ε_le.and
      (ev_Msmall.and (ev_Aup.and (ev_BF.and ev_disc))))))))))))))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at ev_all
  rcases ev_all with ⟨δ, hδ_pos, hδ_spec⟩
  refine ⟨δ, hδ_pos, fun q hq_lo hq_hi htrap => ?_⟩
  have hmem : dist q (qStarD d) < δ := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  rcases hδ_spec hmem hq_hi with ⟨hq_lt, hp0, hq0, hqp_lt, h4q_lt, hθ_pos, hθ34_lt,
    h1m3, h1m4, h1m6, hε_pos, hε_lt, hMsmall, hAup_pos, hBF_pos, hdisc_q⟩
  have hdq_pos : 0 < qStarD d - q := sub_pos.mpr hq_lt
  have hpq : pFn q + q < 1 := by dsimp [θFn] at hθ_pos; linarith
  have hks_hi : (d : ℝ) * θFn q ^ 2 ≤ 1 := by
    have hθ_eq : θFn q = 1 / Real.sqrt (d : ℝ) - C_tgt * (qStarD d - q) ^ 2 := by
      dsimp [θFn, pFn]; unfold pKS_D; ring
    have hlt : θFn q < 1 / Real.sqrt (d : ℝ) := by
      have hpos_sq : 0 < C_tgt * (qStarD d - q) ^ 2 := by positivity
      linarith
    have hsq : θFn q ^ 2 < 1 / (d : ℝ) := by
      have := mul_lt_mul hlt hlt.le hθ_pos (by positivity)
      rw [← sq, ← sq, div_pow, one_pow, hsd_sq] at this; exact this
    have hm := mul_lt_mul_of_pos_left hsq hd_r
    rw [mul_one_div_cancel hd_r.ne'] at hm; exact hm.le
  set γ_q : ℝ := -(qStarD d - q) ^ 2 *
    (-(ΔFn q / (qStarD d - q) ^ 2) +
      ((((d : ℝ) - 1) / 2) * ((d : ℝ) * θFn q ^ 2) * (εFn q / (qStarD d - q))) ^ 2 /
        (4 * (AmainFn q - errV2Fn q)))
  have hγ_pos : 0 < γ_q := by
    dsimp [γ_q]
    exact mul_pos_of_neg_of_neg (by nlinarith only [sq_pos_of_pos hdq_pos]) hdisc_q
  have hdisc_eq : -(1 - (d : ℝ) * (1 - pFn q - q) ^ 2) +
      ((((d : ℝ) - 1) / 2) * ((d : ℝ) * (1 - pFn q - q) ^ 2) * (statT (pFn q) q ^ 2 - 2)) ^ 2 /
        (4 * (AmainFn q - errV2Fn q)) = -γ_q := by
    dsimp only [γ_q, ΔFn, θFn, εFn, tFn]
    field_simp [hdq_pos.ne', hAup_pos.ne']
  exact phase2_trapped_at_q_all_d hd
    (M_trap := MtrapFn q) (cF := cFFn q) (α3 := α3Fn q) (α4 := α4Fn q) (α6 := α6Fn q)
    (E3_ub := E3Fn q) (E4_ub := E4Fn q) (A_main := AmainFn q)
    (err_V2_ub := errV2Fn q) (err_F_ub := errFFn q) (γ := γ_q)
    hp0 hq0 hpq hqp_lt.le h4q_lt.le hθ34_lt.le hθ_pos hks_hi hε_pos.le hε_lt.le
    hη_pos hη_le hη4_pos hC2 hC3 hC4 hC6 hK hK6 h1m3 h1m4 h1m6 hMsmall.le
    (by rw [hcF_def]) (by rw [hα3_def]) (by rw [hα4_def]) (by rw [hα6_def])
    (by rw [hE3_def]) (by rw [hE4_def]) (by rw [hAmain_def])
    (by rw [herrV2_def]) (by rw [herrF_def])
    hAup_pos hBF_pos hγ_pos hdisc_eq htrap

end CataloguedProofsAllD.TricriticalPhase2AllD
