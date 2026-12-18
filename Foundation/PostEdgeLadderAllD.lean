/-
Copyright (c) 2026 Root Bit Estimation Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Root Bit Estimation Contributors
-/
import Foundation.DTreeModel
import Mathlib.Analysis.Real.Sqrt

/-!
# Unified Post-Edge Coordinates & `d`-ary Linear Ladder Core (All `d ≥ 2`)

Pure elementary algebra and finite-probability core shared across the all-`d` curved-wing
on-boundary estimability, detachment, shifted-RG non-estimability, and tricritical curvature
formalizations.
-/

namespace CataloguedProofsAllD.PostEdgeLadderAllD

open scoped BigOperators
open RootBitEstimation RootBitEstimationD

/-! ### Part I: Stationary Channel Parameters & Post-Edge Coordinates -/

/-- Stationary weight `π₀ = q / (p + q)`. -/
noncomputable def statPi0 (p q : ℝ) : ℝ := q / (p + q)

/-- Stationary weight `π₁ = p / (p + q)`. -/
noncomputable def statPi1 (p q : ℝ) : ℝ := p / (p + q)

/-- Inverse stationary variance `u = 1 / (π₀ π₁) = (p + q)^2 / (p q)`. -/
noncomputable def statU (p q : ℝ) : ℝ := (p + q) ^ 2 / (p * q)

/-- Stationary skewness ratio `s = (π₁ - π₀) / (π₀ π₁) = (p^2 - q^2) / (p q)`. -/
noncomputable def statS (p q : ℝ) : ℝ := (p ^ 2 - q ^ 2) / (p * q)

/-- Scale-free asymmetry parameter `t = s / √u = (p - q) / √(p q)`. -/
noncomputable def statT (p q : ℝ) : ℝ := statS p q / Real.sqrt (statU p q)

/-- Post-edge conditional probability given root `0` on `DTree d n`. -/
def edgeP (d : ℕ) (p q : ℝ) (n : ℕ) (s : DTree d n) : ℝ :=
  (1 - p) * probDTree d p q n .zero s + p * probDTree d p q n .one s

/-- Post-edge conditional probability given root `1` on `DTree d n`. -/
def edgeQ (d : ℕ) (p q : ℝ) (n : ℕ) (s : DTree d n) : ℝ :=
  q * probDTree d p q n .zero s + (1 - q) * probDTree d p q n .one s

/-- Stationary post-edge marginal `μ_n(s) = π₀ * edgeP(s) + π₁ * edgeQ(s)`. -/
noncomputable def edgeMu (d : ℕ) (p q : ℝ) (n : ℕ) (s : DTree d n) : ℝ :=
  statPi0 p q * edgeP d p q n s + statPi1 p q * edgeQ d p q n s

/-- Centered post-edge coordinate `z_n(s) = π₀ π₁ (edgeP(s) - edgeQ(s)) / μ_n(s)`. -/
noncomputable def edgeZ (d : ℕ) (p q : ℝ) (n : ℕ) (s : DTree d n) : ℝ :=
  statPi0 p q * statPi1 p q * (edgeP d p q n s - edgeQ d p q n s) / edgeMu d p q n s

/-- Standardized centered post-edge coordinate `x_n(s) = √u * z_n(s)`. -/
noncomputable def edgeX (d : ℕ) (p q : ℝ) (n : ℕ) (s : DTree d n) : ℝ :=
  Real.sqrt (statU p q) * edgeZ d p q n s

/-- Post-edge expectation `Φ_f(n) = ∑_s μ_n(s) * f(x_n(s))`. -/
noncomputable def edgePhiX (d : ℕ) (p q : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑ s : DTree d n, edgeMu d p q n s * f (edgeX d p q n s)

/-- Dimensionless second moment `M₂(n) = E_{μ_n}[X_n^2]`. -/
noncomputable def edgeM2 (d : ℕ) (p q : ℝ) (n : ℕ) : ℝ := edgePhiX d p q (fun x => x ^ 2) n

/-- Dimensionless third moment `M₃(n) = E_{μ_n}[X_n^3]`. -/
noncomputable def edgeM3 (d : ℕ) (p q : ℝ) (n : ℕ) : ℝ := edgePhiX d p q (fun x => x ^ 3) n

/-- Dimensionless fourth moment `M₄(n) = E_{μ_n}[X_n^4]`. -/
noncomputable def edgeM4 (d : ℕ) (p q : ℝ) (n : ℕ) : ℝ := edgePhiX d p q (fun x => x ^ 4) n

lemma statPi0_pos {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) : 0 < statPi0 p q :=
  div_pos hq0 (add_pos hp0 hq0)

lemma statPi1_pos {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) : 0 < statPi1 p q :=
  div_pos hp0 (add_pos hp0 hq0)

lemma statPi0_add_statPi1 {p q : ℝ} (hpq0 : p + q ≠ 0) : statPi0 p q + statPi1 p q = 1 := by
  unfold statPi0 statPi1; field_simp [hpq0]; ring

lemma statU_pos {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) : 0 < statU p q :=
  div_pos (pow_pos (add_pos hp0 hq0) 2) (mul_pos hp0 hq0)

lemma statU_ge_four {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) : 4 ≤ statU p q := by
  unfold statU; rw [le_div_iff₀ (mul_pos hp0 hq0)]; nlinarith [sq_nonneg (p - q)]

lemma statU_mul_pi {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) :
    statU p q * (statPi0 p q * statPi1 p q) = 1 := by
  unfold statU statPi0 statPi1; field_simp [hp0.ne', hq0.ne', (add_pos hp0 hq0).ne']

/-- Exact `d`-ary KS eigenvalue `θ = 1 - p - q = 1 / √d` on `d (1 - p - q)^2 = 1` (`p + q < 1`). -/
lemma ks_theta_d_eq {d : ℕ} (hd : 0 < d) {p q : ℝ} (hpq : p + q < 1)
    (hKS : (d : ℝ) * (1 - p - q) ^ 2 = 1) : 1 - p - q = 1 / Real.sqrt d := by
  have hsd := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hsq : (Real.sqrt d * (1 - p - q)) ^ 2 = 1 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), hKS]
  have hmul : Real.sqrt d * (1 - p - q) = 1 := by
    nlinarith [mul_pos hsd (show 0 < 1 - p - q by linarith)]
  rw [eq_div_iff hsd.ne']; linarith

lemma statT_nonneg {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hqp : q ≤ p) : 0 ≤ statT p q := by
  unfold statT statS
  exact div_nonneg (div_nonneg (by nlinarith) (mul_pos hp0 hq0).le) (Real.sqrt_nonneg _)

lemma statT_sq_eq {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) :
    statT p q ^ 2 = (p - q) ^ 2 / (p * q) := by
  unfold statT; rw [div_pow, Real.sq_sqrt (statU_pos hp0 hq0).le]; unfold statS statU
  field_simp [(add_pos hp0 hq0).ne', (mul_pos hp0 hq0).ne']; ring

lemma statT_sq_sub_two_eq {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) :
    statT p q ^ 2 - 2 = (p ^ 2 - 4 * p * q + q ^ 2) / (p * q) := by
  rw [statT_sq_eq hp0 hq0]; field_simp [(mul_pos hp0 hq0).ne']; ring

lemma statT_sq_le_two {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hsliver : p ^ 2 - 4 * p * q + q ^ 2 ≤ 0) : statT p q ^ 2 ≤ 2 := by
  have h := statT_sq_sub_two_eq hp0 hq0
  have hnp := div_nonpos_of_nonpos_of_nonneg hsliver (mul_pos hp0 hq0).le
  linarith

lemma statT_sq_le_statU {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) : statT p q ^ 2 ≤ statU p q := by
  rw [statT_sq_eq hp0 hq0]; unfold statU
  rw [div_le_div_iff_of_pos_right (mul_pos hp0 hq0)]; nlinarith

lemma statT_abs_le_sqrt_statU {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) :
    |statT p q| ≤ Real.sqrt (statU p q) := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (statT_sq_le_statU hp0 hq0)

lemma statT_eq_ratio {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) :
    statT p q = (p - q) / Real.sqrt (p * q) := by
  have hpq := add_pos hp0 hq0; have hmul := mul_pos hp0 hq0
  have hsu : Real.sqrt (statU p q) = (p + q) / Real.sqrt (p * q) := by
    unfold statU; rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hpq.le]
  unfold statT statS; rw [hsu]
  field_simp [hpq.ne', hmul.ne', (Real.sqrt_pos.mpr hmul).ne']
  rw [Real.sq_sqrt hmul.le]; ring

/-- Rewrites `statT` and `statU` in terms of `α := √(p / q)`. -/
lemma alpha_channel_ids {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) :
    let α := Real.sqrt (p / q)
    0 < α ∧ 1 / α = Real.sqrt (q / p) ∧
      α - 1 / α = statT p q ∧ (α + 1 / α) ^ 2 = statU p q := by
  set α := Real.sqrt (p / q)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hp0 hq0)
  have hα_sq : α ^ 2 = p / q := Real.sq_sqrt (div_pos hp0 hq0).le
  have hinv : 1 / α = Real.sqrt (q / p) := by
    rw [← Real.sqrt_sq (div_pos one_pos hα_pos).le, div_pow, one_pow, hα_sq]
    congr 1; field_simp [hp0.ne', hq0.ne']
  have ht_eq : α - 1 / α = statT p q := by
    rw [statT_eq_ratio hp0 hq0, hinv]; dsimp only [α]
    rw [Real.sqrt_div hp0.le, Real.sqrt_div hq0.le, Real.sqrt_mul hp0.le]
    have hp_ne := (Real.sqrt_pos.mpr hp0).ne'; have hq_ne := (Real.sqrt_pos.mpr hq0).ne'
    field_simp [hp_ne, hq_ne]; rw [Real.sq_sqrt hp0.le, Real.sq_sqrt hq0.le]
  have hu_eq : (α + 1 / α) ^ 2 = statU p q := by
    have h1 : (α + 1 / α) ^ 2 = α ^ 2 + 2 + 1 / α ^ 2 := by field_simp [hα_pos.ne']; ring
    rw [h1, hα_sq]; unfold statU; field_simp [hp0.ne', hq0.ne']; ring
  exact ⟨hα_pos, hinv, ht_eq, hu_eq⟩

private lemma sqrt_statU_mul_statPi {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) :
    Real.sqrt (statU p q) * statPi0 p q = Real.sqrt (q / p) ∧
    Real.sqrt (statU p q) * statPi1 p q = Real.sqrt (p / q) := by
  have hu := statU_pos hp0 hq0; have hpq := (add_pos hp0 hq0).ne'
  constructor
  · rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (statPi0_pos hp0 hq0).le),
      mul_pow, Real.sq_sqrt hu.le]
    congr 1; unfold statU statPi0; field_simp [hp0.ne', hq0.ne', hpq]
  · rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (statPi1_pos hp0 hq0).le),
      mul_pow, Real.sq_sqrt hu.le]
    congr 1; unfold statU statPi1; field_simp [hp0.ne', hq0.ne', hpq]

lemma edgeP_succ_eq (d : ℕ) (p q : ℝ) (n : ℕ) (c : Fin d → DTree d n) :
    edgeP d p q (n + 1) (.node c) =
      (1 - p) * (∏ i : Fin d, edgeP d p q n (c i)) +
      p * (∏ i : Fin d, edgeQ d p q n (c i)) := by
  simp only [edgeP, edgeQ, probDTree, childProb]

lemma edgeQ_succ_eq (d : ℕ) (p q : ℝ) (n : ℕ) (c : Fin d → DTree d n) :
    edgeQ d p q (n + 1) (.node c) =
      q * (∏ i : Fin d, edgeP d p q n (c i)) +
      (1 - q) * (∏ i : Fin d, edgeQ d p q n (c i)) := by
  simp only [edgeP, edgeQ, probDTree, childProb]

lemma edgeP_edgeQ_pos {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) :
    ∀ (n : ℕ) (s : DTree d n), 0 < edgeP d p q n s ∧ 0 < edgeQ d p q n s
  | 0, .leaf .zero => ⟨by change 0 < (1 - p) * 1 + p * 0; linarith,
      by change 0 < q * 1 + (1 - q) * 0; linarith⟩
  | 0, .leaf .one => ⟨by change 0 < (1 - p) * 0 + p * 1; linarith,
      by change 0 < q * 0 + (1 - q) * 1; linarith⟩
  | n + 1, .node c => by
      have hP : 0 < ∏ i : Fin d, edgeP d p q n (c i) :=
        Finset.prod_pos fun i _ => (edgeP_edgeQ_pos hp0 hq0 hpq n (c i)).1
      have hQ : 0 < ∏ i : Fin d, edgeQ d p q n (c i) :=
        Finset.prod_pos fun i _ => (edgeP_edgeQ_pos hp0 hq0 hpq n (c i)).2
      have : 0 < 1 - p := by linarith
      have : 0 < 1 - q := by linarith
      rw [edgeP_succ_eq, edgeQ_succ_eq]; exact ⟨by positivity, by positivity⟩

lemma edgeMu_pos {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n : ℕ) (s : DTree d n) : 0 < edgeMu d p q n s := by
  have ⟨hP, hQ⟩ := edgeP_edgeQ_pos (d := d) hp0 hq0 hpq n s
  have := statPi0_pos hp0 hq0; have := statPi1_pos hp0 hq0
  unfold edgeMu; positivity

lemma sum_edgeP (d : ℕ) (p q : ℝ) (n : ℕ) : ∑ s : DTree d n, edgeP d p q n s = 1 := by
  unfold edgeP; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_probDTree]; ring

lemma sum_edgeQ (d : ℕ) (p q : ℝ) (n : ℕ) : ∑ s : DTree d n, edgeQ d p q n s = 1 := by
  unfold edgeQ; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_probDTree]; ring

lemma sum_edgeMu {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (n : ℕ) :
    ∑ s : DTree d n, edgeMu d p q n s = 1 := by
  unfold edgeMu
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_edgeP, sum_edgeQ, mul_one]
  exact statPi0_add_statPi1 (add_pos hp0 hq0).ne'

lemma sum_edgeMu_mul_edgeZ {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) (n : ℕ) :
    ∑ s : DTree d n, edgeMu d p q n s * edgeZ d p q n s = 0 := by
  have ht : ∀ s, edgeMu d p q n s * edgeZ d p q n s =
      statPi0 p q * statPi1 p q * (edgeP d p q n s - edgeQ d p q n s) := fun s => by
    unfold edgeZ; field_simp [(edgeMu_pos (d := d) hp0 hq0 hpq n s).ne']
  simp_rw [ht, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_edgeP, sum_edgeQ, sub_self, mul_zero]

lemma sum_edgeMu_mul_edgeX {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) (n : ℕ) :
    ∑ s : DTree d n, edgeMu d p q n s * edgeX d p q n s = 0 := by
  have ht : ∀ s, edgeMu d p q n s * edgeX d p q n s =
      Real.sqrt (statU p q) * (edgeMu d p q n s * edgeZ d p q n s) := fun _ => by
    unfold edgeX; ring
  simp_rw [ht, ← Finset.mul_sum, sum_edgeMu_mul_edgeZ (d := d) hp0 hq0 hpq n, mul_zero]

lemma edgeMu_eq_raw {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (n : ℕ) (s : DTree d n) :
    edgeMu d p q n s =
      statPi0 p q * probDTree d p q n .zero s + statPi1 p q * probDTree d p q n .one s := by
  unfold edgeMu edgeP edgeQ statPi0 statPi1; field_simp [(add_pos hp0 hq0).ne']; ring

lemma edgeP_sub_edgeQ (d : ℕ) (p q : ℝ) (n : ℕ) (s : DTree d n) :
    edgeP d p q n s - edgeQ d p q n s =
      (1 - p - q) * (probDTree d p q n .zero s - probDTree d p q n .one s) := by
  unfold edgeP edgeQ; ring

/-- Exact post-edge bounds `-θ π₀ ≤ Z_n(s) ≤ θ π₁` (valid for all `p, q > 0`, `p + q < 1`). -/
lemma edgeZ_bounds {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n : ℕ) (s : DTree d n) :
    -(1 - p - q) * statPi0 p q ≤ edgeZ d p q n s ∧
      edgeZ d p q n s ≤ (1 - p - q) * statPi1 p q := by
  have hP0 := probDTree_nonneg hp0.le (by linarith) hq0.le (by linarith) n .zero s
  have hQ0 := probDTree_nonneg hp0.le (by linarith) hq0.le (by linarith) n .one s
  have hπ0 := statPi0_pos hp0 hq0; have hπ1 := statPi1_pos hp0 hq0
  have hμ := edgeMu_pos (d := d) hp0 hq0 hpq n s
  have hθ : 0 < 1 - p - q := by linarith
  have hsumπ := statPi0_add_statPi1 (add_pos hp0 hq0).ne'
  unfold edgeZ
  rw [edgeP_sub_edgeQ, le_div_iff₀ hμ, div_le_iff₀ hμ, edgeMu_eq_raw hp0 hq0 n s]
  exact ⟨by nlinarith [mul_nonneg hP0 (mul_pos hθ (mul_pos hπ0 (add_pos hπ0 hπ1))).le],
         by nlinarith [mul_nonneg hQ0 (mul_pos hθ (mul_pos hπ1 (add_pos hπ0 hπ1))).le]⟩

/-- General post-edge bounds `-θ √(q / p) ≤ X_n(s) ≤ θ √(p / q)`. -/
lemma edgeX_bounds_general {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n : ℕ) (s : DTree d n) :
    -(1 - p - q) * Real.sqrt (q / p) ≤ edgeX d p q n s ∧
      edgeX d p q n s ≤ (1 - p - q) * Real.sqrt (p / q) := by
  have ⟨hlo, hhi⟩ := edgeZ_bounds (d := d) hp0 hq0 hpq n s
  have ⟨h0, h1⟩ := sqrt_statU_mul_statPi hp0 hq0
  have hsu := Real.sqrt_nonneg (statU p q)
  unfold edgeX
  exact ⟨by rw [← h0, show -(1 - p - q) * (Real.sqrt (statU p q) * statPi0 p q) =
              Real.sqrt (statU p q) * (-(1 - p - q) * statPi0 p q) by ring]
            exact mul_le_mul_of_nonneg_left hlo hsu,
         by rw [← h1, show (1 - p - q) * (Real.sqrt (statU p q) * statPi1 p q) =
              Real.sqrt (statU p q) * ((1 - p - q) * statPi1 p q) by ring]
            exact mul_le_mul_of_nonneg_left hhi hsu⟩

/-- KS-specialized post-edge bounds `-(1/√d) √(q/p) ≤ X_n(s) ≤ (1/√d) √(p/q)`. -/
lemma edgeX_bounds {d : ℕ} (hd : 0 < d) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) (hKS : (d : ℝ) * (1 - p - q) ^ 2 = 1) (n : ℕ) (s : DTree d n) :
    -(1 / Real.sqrt d) * Real.sqrt (q / p) ≤ edgeX d p q n s ∧
      edgeX d p q n s ≤ (1 / Real.sqrt d) * Real.sqrt (p / q) := by
  rw [← ks_theta_d_eq hd hpq hKS]; exact edgeX_bounds_general (d := d) hp0 hq0 hpq n s

/-- General-`d` post-edge support parabola `0 ≤ 1 / d + (t / √d) x - x^2`. -/
lemma edgeX_support_nonneg {d : ℕ} (hd : 0 < d) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) (hKS : (d : ℝ) * (1 - p - q) ^ 2 = 1) (n : ℕ) (s : DTree d n) :
    0 ≤ 1 / (d : ℝ) + statT p q / Real.sqrt d * edgeX d p q n s - edgeX d p q n s ^ 2 := by
  have ⟨hlo, hhi⟩ := edgeX_bounds hd hp0 hq0 hpq hKS n s
  have ⟨hα_pos, hinv, ht_eq, _⟩ := alpha_channel_ids hp0 hq0
  set α := Real.sqrt (p / q); set x := edgeX d p q n s
  have hsd := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hprod : 0 ≤ (x + (1 / Real.sqrt d) * (1 / α)) * ((1 / Real.sqrt d) * α - x) :=
    mul_nonneg (by rw [hinv]; linarith) (by linarith)
  have hid : (x + (1 / Real.sqrt d) * (1 / α)) * ((1 / Real.sqrt d) * α - x) =
      1 / (d : ℝ) + statT p q / Real.sqrt d * x - x ^ 2 := by
    rw [← ht_eq]
    have h1 : (x + (1 / Real.sqrt d) * (1 / α)) * ((1 / Real.sqrt d) * α - x) =
        1 / Real.sqrt d ^ 2 + (α - 1 / α) / Real.sqrt d * x - x ^ 2 := by
      field_simp [hsd.ne', hα_pos.ne']; ring
    rw [h1, Real.sq_sqrt (Nat.cast_nonneg d)]
  linarith

private lemma edgeX_abs_le {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n : ℕ) (s : DTree d n) : |edgeX d p q n s| ≤ (1 - p - q) * Real.sqrt (statU p q) := by
  have hπ0 := statPi0_pos hp0 hq0; have hπ1 := statPi1_pos hp0 hq0
  have hsumπ := statPi0_add_statPi1 (add_pos hp0 hq0).ne'
  have ⟨hlo, hhi⟩ := edgeZ_bounds (d := d) hp0 hq0 hpq n s
  have hz : |edgeZ d p q n s| ≤ 1 - p - q := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  unfold edgeX; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm (1 - p - q)]
  exact mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _)

/-- Pure-rational formula for `V_n(p, q)` (no square roots), used for continuity in `(p, q)`. -/
lemma edgeM2_eq_rational {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n : ℕ) :
    edgeM2 d p q n =
      statPi0 p q * statPi1 p q *
        ∑ s : DTree d n, (edgeP d p q n s - edgeQ d p q n s) ^ 2 / edgeMu d p q n s := by
  have hsu_sq : Real.sqrt (statU p q) ^ 2 = statU p q := Real.sq_sqrt (statU_pos hp0 hq0).le
  have hπu := statU_mul_pi hp0 hq0
  unfold edgeM2 edgePhiX; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hμ_ne := (edgeMu_pos (d := d) hp0 hq0 hpq n s).ne'
  dsimp only; unfold edgeX edgeZ; rw [mul_pow, hsu_sq]
  calc edgeMu d p q n s *
        (statU p q * (statPi0 p q * statPi1 p q * (edgeP d p q n s - edgeQ d p q n s) /
          edgeMu d p q n s) ^ 2)
      = (statU p q * (statPi0 p q * statPi1 p q)) * (statPi0 p q * statPi1 p q) *
          ((edgeP d p q n s - edgeQ d p q n s) ^ 2 / edgeMu d p q n s) := by field_simp [hμ_ne]
    _ = _ := by rw [hπu, one_mul]

/-- Universal variance bounds `0 ≤ V_n(p, q) ≤ θ^2 < 1` at every depth `n ≥ 0`. -/
lemma edgeM2_nonneg_and_le_theta_sq {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) (n : ℕ) :
    0 ≤ edgeM2 d p q n ∧ edgeM2 d p q n ≤ (1 - p - q) ^ 2 := by
  constructor
  · exact Finset.sum_nonneg fun s _ =>
      mul_nonneg (edgeMu_pos (d := d) hp0 hq0 hpq n s).le (sq_nonneg _)
  · have hu := statU_pos hp0 hq0
    have hpt : ∀ s : DTree d n,
        edgeMu d p q n s * edgeX d p q n s ^ 2 ≤
          (1 - p - q) ^ 2 * edgeMu d p q n s +
            statU p q * (1 - p - q) * (statPi1 p q - statPi0 p q) *
              (edgeMu d p q n s * edgeZ d p q n s) := fun s => by
      have ⟨hlo, hhi⟩ := edgeZ_bounds (d := d) hp0 hq0 hpq n s
      have hquad : 0 ≤ (edgeZ d p q n s + (1 - p - q) * statPi0 p q) *
          ((1 - p - q) * statPi1 p q - edgeZ d p q n s) := mul_nonneg (by linarith) (by linarith)
      have hz2 : edgeZ d p q n s ^ 2 ≤
          (1 - p - q) ^ 2 * (statPi0 p q * statPi1 p q) +
            (1 - p - q) * (statPi1 p q - statPi0 p q) * edgeZ d p q n s := by linarith
      have hx2 : edgeX d p q n s ^ 2 = statU p q * edgeZ d p q n s ^ 2 := by
        unfold edgeX; rw [mul_pow, Real.sq_sqrt hu.le]
      have hμ := (edgeMu_pos (d := d) hp0 hq0 hpq n s).le
      have hπu := statU_mul_pi hp0 hq0
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz2 hu.le) hμ
      rw [hx2]
      calc edgeMu d p q n s * (statU p q * edgeZ d p q n s ^ 2)
          ≤ edgeMu d p q n s * (statU p q * ((1 - p - q) ^ 2 * (statPi0 p q * statPi1 p q) +
              (1 - p - q) * (statPi1 p q - statPi0 p q) * edgeZ d p q n s)) := h1
        _ = (1 - p - q) ^ 2 * (statU p q * (statPi0 p q * statPi1 p q)) * edgeMu d p q n s +
              statU p q * (1 - p - q) * (statPi1 p q - statPi0 p q) *
                (edgeMu d p q n s * edgeZ d p q n s) := by ring
        _ = _ := by rw [hπu, mul_one]
    calc edgeM2 d p q n
        ≤ ∑ s : DTree d n, ((1 - p - q) ^ 2 * edgeMu d p q n s +
            statU p q * (1 - p - q) * (statPi1 p q - statPi0 p q) *
              (edgeMu d p q n s * edgeZ d p q n s)) := Finset.sum_le_sum fun s _ => hpt s
      _ = (1 - p - q) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              sum_edgeMu hp0 hq0 n, sum_edgeMu_mul_edgeZ hp0 hq0 hpq n]; ring

/-- Immediate `d`-ary second-moment ceiling `M₂(n) ≤ 1 / d` on the KS line. -/
lemma edgeM2_le_inv_d {d : ℕ} (hd : 0 < d) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) (hKS : (d : ℝ) * (1 - p - q) ^ 2 = 1) (n : ℕ) :
    edgeM2 d p q n ≤ 1 / (d : ℝ) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  rw [show (1 : ℝ) / d = (1 - p - q) ^ 2 by field_simp [hd_ne]; linarith]
  exact (edgeM2_nonneg_and_le_theta_sq (d := d) hp0 hq0 hpq n).2

lemma edgeM2_nonneg {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n : ℕ) : 0 ≤ edgeM2 d p q n :=
  (edgeM2_nonneg_and_le_theta_sq (d := d) hp0 hq0 hpq n).1

lemma edgeM4_nonneg {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n : ℕ) : 0 ≤ edgeM4 d p q n :=
  Finset.sum_nonneg fun s _ =>
    mul_nonneg (edgeMu_pos (d := d) hp0 hq0 hpq n s).le (by positivity)

/-- Elementary Cauchy–Schwarz `M₃^2 ≤ M₂ * M₄` on any finite nonnegative measure. -/
lemma moment3_sq_le_moment2_mul_moment4 {α : Type*} [Fintype α]
    (μ x : α → ℝ) (hμ : ∀ a, 0 ≤ μ a) :
    (∑ a, μ a * x a ^ 3) ^ 2 ≤ (∑ a, μ a * x a ^ 2) * (∑ a, μ a * x a ^ 4) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun a => Real.sqrt (μ a) * x a) (fun a => Real.sqrt (μ a) * x a ^ 2)
  have hlhs : ∑ a : α, (Real.sqrt (μ a) * x a) * (Real.sqrt (μ a) * x a ^ 2) =
      ∑ a : α, μ a * x a ^ 3 := Finset.sum_congr rfl fun a _ => by
    calc _ = (Real.sqrt (μ a) * Real.sqrt (μ a)) * x a ^ 3 := by ring
      _ = μ a * x a ^ 3 := by rw [Real.mul_self_sqrt (hμ a)]
  have hr1 : ∑ a : α, (Real.sqrt (μ a) * x a) ^ 2 = ∑ a : α, μ a * x a ^ 2 :=
    Finset.sum_congr rfl fun a _ => by rw [mul_pow, Real.sq_sqrt (hμ a)]
  have hr2 : ∑ a : α, (Real.sqrt (μ a) * x a ^ 2) ^ 2 = ∑ a : α, μ a * x a ^ 4 :=
    Finset.sum_congr rfl fun a _ => by rw [mul_pow, Real.sq_sqrt (hμ a)]; ring
  rw [hlhs, hr1, hr2] at hcs; exact hcs

lemma edgeM3_sq_le_M2_mul_M4 {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) (n : ℕ) : edgeM3 d p q n ^ 2 ≤ edgeM2 d p q n * edgeM4 d p q n :=
  moment3_sq_le_moment2_mul_moment4 (edgeMu d p q n) (edgeX d p q n)
    fun s => (edgeMu_pos (d := d) hp0 hq0 hpq n s).le

/-- Exact depth-`0` standardized variance `edgeM2 d p q 0 = (1 - p - q)^2`. -/
lemma edgeM2_zero_eq_theta_sq {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) :
    edgeM2 d p q 0 = (1 - p - q) ^ 2 := by
  have hpq := (add_pos hp0 hq0).ne'
  have hp00 : edgeP d p q 0 (.leaf .zero) = 1 - p := by simp [edgeP, probDTree]
  have hq00 : edgeQ d p q 0 (.leaf .zero) = q := by simp [edgeQ, probDTree]
  have hp01 : edgeP d p q 0 (.leaf .one) = p := by simp [edgeP, probDTree]
  have hq01 : edgeQ d p q 0 (.leaf .one) = 1 - q := by simp [edgeQ, probDTree]
  have hμ0 : edgeMu d p q 0 (.leaf .zero) = statPi0 p q := by
    unfold edgeMu statPi0 statPi1; rw [hp00, hq00]; field_simp [hpq]; ring
  have hμ1 : edgeMu d p q 0 (.leaf .one) = statPi1 p q := by
    unfold edgeMu statPi0 statPi1; rw [hp01, hq01]; field_simp [hpq]; ring
  have hsu_sq : Real.sqrt (statU p q) ^ 2 = statU p q := Real.sq_sqrt (statU_pos hp0 hq0).le
  unfold edgeM2 edgePhiX; rw [sum_dTree_zero]; dsimp only
  unfold edgeX edgeZ; rw [hμ0, hμ1, hp00, hq00, hp01, hq01]
  have hπ0 := (statPi0_pos hp0 hq0).ne'; have hπ1 := (statPi1_pos hp0 hq0).ne'
  rw [mul_pow, mul_pow, hsu_sq]
  have hsimp :
      statPi0 p q * (statU p q * (statPi0 p q * statPi1 p q * (1 - p - q) / statPi0 p q) ^ 2) +
      statPi1 p q * (statU p q * (statPi0 p q * statPi1 p q * (p - (1 - q)) / statPi1 p q) ^ 2) =
      (statU p q * (statPi0 p q * statPi1 p q)) *
        (statPi0 p q + statPi1 p q) * (1 - p - q) ^ 2 := by
    field_simp [hπ0, hπ1]; ring
  rw [hsimp, statU_mul_pi hp0 hq0, statPi0_add_statPi1 hpq]; ring

/-- Exact identity `2 θ TV_n = √u E_{μ_n}[|X_n|]`. -/
lemma two_theta_tvDistD_eq {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n : ℕ) :
    2 * (1 - p - q) * tvDistD d p q n =
      Real.sqrt (statU p q) * ∑ s : DTree d n, edgeMu d p q n s * |edgeX d p q n s| := by
  have hu := statU_pos hp0 hq0
  have hterm : ∀ s : DTree d n,
      (1 - p - q) * |probDTree d p q n .zero s - probDTree d p q n .one s| =
        Real.sqrt (statU p q) * (edgeMu d p q n s * |edgeX d p q n s|) := fun s => by
    have hμ := edgeMu_pos (d := d) hp0 hq0 hpq n s
    have hEq : Real.sqrt (statU p q) * (edgeMu d p q n s * edgeX d p q n s) =
        edgeP d p q n s - edgeQ d p q n s := by
      unfold edgeX edgeZ
      have h1 : Real.sqrt (statU p q) * (edgeMu d p q n s * (Real.sqrt (statU p q) *
          (statPi0 p q * statPi1 p q * (edgeP d p q n s - edgeQ d p q n s) / edgeMu d p q n s))) =
          Real.sqrt (statU p q) ^ 2 * (statPi0 p q * statPi1 p q) *
            (edgeP d p q n s - edgeQ d p q n s) := by field_simp [hμ.ne']
      rw [h1, Real.sq_sqrt hu.le, statU_mul_pi hp0 hq0, one_mul]
    have habs := congr_arg abs hEq
    rw [abs_mul, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hu), abs_of_pos hμ, edgeP_sub_edgeQ,
      abs_mul, abs_of_pos (by linarith : 0 < 1 - p - q)] at habs
    exact habs.symm
  unfold tvDistD
  rw [← mul_assoc, show 2 * (1 - p - q) * (1 / 2 : ℝ) = 1 - p - q by ring, Finset.mul_sum]
  simp_rw [hterm, ← Finset.mul_sum]

/-- Forward Cauchy–Schwarz bridge: `4 θ^2 TV_n^2 ≤ u V_n`. -/
lemma forward_tv_sq_le_edgeM2 {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n : ℕ) :
    4 * (1 - p - q) ^ 2 * tvDistD d p q n ^ 2 ≤ statU p q * edgeM2 d p q n := by
  have hu := statU_pos hp0 hq0
  have hcs : (∑ s : DTree d n, edgeMu d p q n s * |edgeX d p q n s|) ^ 2 ≤ edgeM2 d p q n := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (DTree d n))
      (fun s => Real.sqrt (edgeMu d p q n s))
      (fun s => Real.sqrt (edgeMu d p q n s) * |edgeX d p q n s|)
    have hlhs : ∑ s, Real.sqrt (edgeMu d p q n s) * (Real.sqrt (edgeMu d p q n s) *
        |edgeX d p q n s|) = ∑ s, edgeMu d p q n s * |edgeX d p q n s| :=
      Finset.sum_congr rfl fun s _ => by
        rw [← mul_assoc, Real.mul_self_sqrt (edgeMu_pos (d := d) hp0 hq0 hpq n s).le]
    have hr1 : ∑ s : DTree d n, Real.sqrt (edgeMu d p q n s) ^ 2 = 1 := by
      simp_rw [fun s => Real.sq_sqrt (edgeMu_pos (d := d) hp0 hq0 hpq n s).le]
      exact sum_edgeMu hp0 hq0 n
    have hr2 : ∑ s, (Real.sqrt (edgeMu d p q n s) * |edgeX d p q n s|) ^ 2 = edgeM2 d p q n :=
      Finset.sum_congr rfl fun s _ => by
        rw [mul_pow, Real.sq_sqrt (edgeMu_pos (d := d) hp0 hq0 hpq n s).le, sq_abs]
    rw [hlhs, hr1, hr2, one_mul] at h1; exact h1
  have h2 := congr_arg (fun z : ℝ => z ^ 2) (two_theta_tvDistD_eq (d := d) hp0 hq0 hpq n)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hu.le] at h2
  rw [show 4 * (1 - p - q) ^ 2 * tvDistD d p q n ^ 2 =
      2 ^ 2 * (1 - p - q) ^ 2 * tvDistD d p q n ^ 2 by ring, h2]
  exact mul_le_mul_of_nonneg_left hcs hu.le

/-- Exact Cauchy–Schwarz bridge `(4 / d) * tvDistD(n)^2 ≤ u * M₂(n)` on `d (1 - p - q)^2 = 1`. -/
theorem four_div_d_tvDistD_sq_le_edgeM2 {d : ℕ} (hd : 0 < d) {p q : ℝ} (hp0 : 0 < p)
    (hq0 : 0 < q) (hpq : p + q < 1) (hKS : (d : ℝ) * (1 - p - q) ^ 2 = 1) (n : ℕ) :
    (4 / (d : ℝ)) * tvDistD d p q n ^ 2 ≤ statU p q * edgeM2 d p q n := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  rw [show (4 / (d : ℝ)) * tvDistD d p q n ^ 2 = 4 * (1 - p - q) ^ 2 * tvDistD d p q n ^ 2 by
    calc _ = (4 / (d : ℝ)) * ((d : ℝ) * (1 - p - q) ^ 2) * tvDistD d p q n ^ 2 := by rw [hKS]; ring
      _ = _ := by field_simp [hd_ne]]
  exact forward_tv_sq_le_edgeM2 (d := d) hp0 hq0 hpq n

/-- Reverse TV lower bound: `V_n ≤ 2 θ^2 TV_n` (from `|X_n| ≤ θ √u`). -/
lemma edgeM2_le_two_theta_sq_tvDistD {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) (n : ℕ) :
    edgeM2 d p q n ≤ 2 * (1 - p - q) ^ 2 * tvDistD d p q n := by
  calc edgeM2 d p q n
      = ∑ s : DTree d n, edgeMu d p q n s * (|edgeX d p q n s| * |edgeX d p q n s|) :=
          Finset.sum_congr rfl fun _ _ => by rw [← sq, sq_abs]
    _ ≤ ∑ s : DTree d n, edgeMu d p q n s *
          (((1 - p - q) * Real.sqrt (statU p q)) * |edgeX d p q n s|) :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (edgeX_abs_le hp0 hq0 hpq n s) (abs_nonneg _))
            (edgeMu_pos (d := d) hp0 hq0 hpq n s).le
    _ = (1 - p - q) *
          (Real.sqrt (statU p q) * ∑ s : DTree d n, edgeMu d p q n s * |edgeX d p q n s|) := by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = (1 - p - q) * (2 * (1 - p - q) * tvDistD d p q n) := by
          rw [← two_theta_tvDistD_eq (d := d) hp0 hq0 hpq n]
    _ = 2 * (1 - p - q) ^ 2 * tvDistD d p q n := by ring

/-- At every depth `n`, `edgeM4 ≤ θ^2 * u * edgeM2` (from `|X_n| ≤ θ √u`). -/
lemma edgeM4_le_theta_sq_statU_mul_edgeM2 {d : ℕ} {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (n : ℕ) :
    edgeM4 d p q n ≤ (1 - p - q) ^ 2 * statU p q * edgeM2 d p q n := by
  unfold edgeM4 edgeM2 edgePhiX; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  have hx2 : edgeX d p q n s ^ 2 ≤ (1 - p - q) ^ 2 * statU p q := by
    have h := edgeX_abs_le (d := d) hp0 hq0 hpq n s
    calc edgeX d p q n s ^ 2 = |edgeX d p q n s| ^ 2 := (sq_abs _).symm
      _ ≤ ((1 - p - q) * Real.sqrt (statU p q)) ^ 2 :=
            sq_le_sq' (by linarith [abs_nonneg (edgeX d p q n s)]) h
      _ = (1 - p - q) ^ 2 * statU p q := by rw [mul_pow, Real.sq_sqrt (statU_pos hp0 hq0).le]
  have h1 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hx2 (sq_nonneg (edgeX d p q n s)))
    (edgeMu_pos (d := d) hp0 hq0 hpq n s).le
  linarith [show edgeX d p q n s ^ 4 = edgeX d p q n s ^ 2 * edgeX d p q n s ^ 2 by ring]

/-! ### Part II: Universal 2-Child Merge Operators & Exact Defect Identities -/

/-- Universal 2-child merge denominator `D(x, y) = 1 + x y`. -/
def mergeD (x y : ℝ) : ℝ := 1 + x * y

/-- Universal 2-child merge coordinate `x ⋆ y = (x + y + t x y) / (1 + x y)`. -/
noncomputable def mergeX (t x y : ℝ) : ℝ := (x + y + t * x * y) / (1 + x * y)

/-- Universal quadratic kernel `Q₂(t, x, y)`. -/
noncomputable def kernQ2 (t x y : ℝ) : ℝ :=
  (t ^ 2 - 2 * t * x - 2 * t * y + x ^ 2 + y ^ 2 - 2) / (1 + x * y)

/-- Universal cubic kernel `Q₃(t, x, y)`. -/
noncomputable def kernQ3 (t x y : ℝ) : ℝ :=
  (t ^ 3 * x * y + 3 * t ^ 2 * x + 3 * t ^ 2 * y - 3 * t * x ^ 3 * y - 6 * t * x ^ 2 -
    3 * t * x * y ^ 3 - 6 * t * y ^ 2 + 6 * t + 2 * x ^ 4 * y + 3 * x ^ 3 - 3 * x ^ 2 * y +
    2 * x * y ^ 4 - 3 * x * y ^ 2 - 6 * x + 3 * y ^ 3 - 6 * y) / (1 + x * y) ^ 2

/-- Universal quartic kernel `Q₄(t, x, y)`. -/
noncomputable def kernQ4 (t x y : ℝ) : ℝ :=
  (t ^ 4 * x ^ 2 * y ^ 2 + 4 * t ^ 3 * x ^ 2 * y + 4 * t ^ 3 * x * y ^ 2 + 6 * t ^ 2 * x ^ 2 +
    12 * t ^ 2 * x * y + 6 * t ^ 2 * y ^ 2 - 4 * t * x ^ 5 * y ^ 2 - 12 * t * x ^ 4 * y -
    12 * t * x ^ 3 - 4 * t * x ^ 2 * y ^ 5 - 12 * t * x * y ^ 4 + 12 * t * x -
    12 * t * y ^ 3 + 12 * t * y + 3 * x ^ 6 * y ^ 2 + 8 * x ^ 5 * y - 4 * x ^ 4 * y ^ 2 +
    6 * x ^ 4 - 12 * x ^ 3 * y + 3 * x ^ 2 * y ^ 6 - 4 * x ^ 2 * y ^ 4 - 12 * x ^ 2 +
    8 * x * y ^ 5 - 12 * x * y ^ 3 + 6 * y ^ 4 - 12 * y ^ 2 + 6) / (1 + x * y) ^ 3

lemma mergeX_quad_eq {t x y : ℝ} (hD : 1 + x * y ≠ 0) :
    1 + t * mergeX t x y - mergeX t x y ^ 2 =
      (1 + t * x - x ^ 2) * (1 + t * y - y ^ 2) / (1 + x * y) ^ 2 := by
  unfold mergeX; field_simp [hD]; ring

lemma kernQ2_eq_sq_sub (t x y : ℝ) :
    kernQ2 t x y = ((t - x - y) ^ 2 - 2 * (1 + x * y)) / (1 + x * y) := by
  unfold kernQ2; congr 1; ring

/-- Universal lower bound `kernQ2 t x y ≥ -2` on `D > 0` (1-line `sq_nonneg`). -/
lemma kernQ2_ge_neg_two {t x y : ℝ} (hD : 0 < 1 + x * y) : -2 ≤ kernQ2 t x y := by
  rw [kernQ2_eq_sq_sub, le_div_iff₀ hD]; nlinarith [sq_nonneg (t - x - y)]

/-- Universal `Q₂` upper bound on `x ∈ [-β/α, β α]`, `y ∈ [-θ/α, θ α]`. -/
lemma kernQ2_le_of_interval {α θ β x y : ℝ}
    (hα : 0 < α) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hx_lo : -β / α ≤ x) (hx_hi : x ≤ β * α)
    (hy_lo : -θ / α ≤ y) (hy_hi : y ≤ θ * α) :
    1 - β * θ ≤ 1 + x * y ∧
      kernQ2 (α - 1 / α) x y ≤ (α + 1 / α) ^ 2 / (1 - β * θ) := by
  have hD_floor : 1 - β * θ ≤ 1 + x * y := by
    rcases le_or_gt 0 x with hx0 | hx0 <;> rcases le_or_gt 0 y with hy0 | hy0
    · nlinarith [mul_nonneg hx0 hy0, mul_pos hβ0 hθ0]
    · have : x * (-y) ≤ (β * α) * (θ / α) :=
        mul_le_mul hx_hi (by rw [neg_div] at hy_lo; linarith) (by linarith) (by positivity)
      have : (β * α) * (θ / α) = β * θ := by field_simp [hα.ne']
      linarith
    · have : (-x) * y ≤ (β / α) * (θ * α) :=
        mul_le_mul (by rw [neg_div] at hx_lo; linarith) hy_hi hy0 (by positivity)
      have : (β / α) * (θ * α) = β * θ := by field_simp [hα.ne']
      linarith
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos hx0.le hy0.le, mul_pos hβ0 hθ0]
  have hden_pos : 0 < 1 - β * θ := by nlinarith
  have hD_pos : 0 < 1 + x * y := by linarith
  have hv_sq : ((α - 1 / α) - x - y) ^ 2 ≤ (α + 1 / α) ^ 2 := by
    have h1 : β / α ≤ 1 / α := div_le_div_of_nonneg_right hβ1 hα.le
    have h2 : θ / α ≤ 1 / α := div_le_div_of_nonneg_right hθ1.le hα.le
    have h3 : β * α ≤ α := by nlinarith
    have h4 : θ * α ≤ α := by nlinarith
    rw [neg_div] at hx_lo hy_lo; nlinarith
  refine ⟨hD_floor, ?_⟩
  rw [kernQ2_eq_sq_sub]
  calc ((α - 1 / α - x - y) ^ 2 - 2 * (1 + x * y)) / (1 + x * y)
      ≤ (α - 1 / α - x - y) ^ 2 / (1 + x * y) := by
          rw [div_le_div_iff_of_pos_right hD_pos]; linarith
    _ ≤ (α + 1 / α) ^ 2 / (1 - β * θ) := by
          rw [div_le_div_iff₀ hD_pos hden_pos]
          exact le_trans (mul_le_mul_of_nonneg_right hv_sq hden_pos.le)
            (mul_le_mul_of_nonneg_left hD_floor (sq_nonneg _))

/-- General 2-way binary channel merge factorization. -/
lemma binary_channel_merge_id {p q P1 Q1 P2 Q2 : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q)
    (hμ1_pos : 0 < statPi0 p q * P1 + statPi1 p q * Q1)
    (hμ2_pos : 0 < statPi0 p q * P2 + statPi1 p q * Q2) :
    let π0 := statPi0 p q; let π1 := statPi1 p q
    let su := Real.sqrt (statU p q); let t := statT p q
    let μ1 := π0 * P1 + π1 * Q1; let μ2 := π0 * P2 + π1 * Q2
    let x1 := su * (π0 * π1 * (P1 - Q1) / μ1)
    let x2 := su * (π0 * π1 * (P2 - Q2) / μ2)
    (π0 * (P1 * P2) + π1 * (Q1 * Q2) = μ1 * μ2 * mergeD x1 x2) ∧
    (su * (π0 * π1 * (P1 * P2 - Q1 * Q2)) = μ1 * μ2 * (x1 + x2 + t * x1 * x2)) := by
  intro π0 π1 su t μ1 μ2 x1 x2
  have hpq0 := (add_pos hp0 hq0).ne'
  have hπ0_ne := (statPi0_pos hp0 hq0).ne'; have hπ1_ne := (statPi1_pos hp0 hq0).ne'
  have hu_pos := statU_pos hp0 hq0; have hsu_ne : su ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
  have hμ1_ne : μ1 ≠ 0 := hμ1_pos.ne'; have hμ2_ne : μ2 ≠ 0 := hμ2_pos.ne'
  have hsu_sq : su ^ 2 = statU p q := Real.sq_sqrt hu_pos.le
  have hu_eq : statU p q = 1 / (π0 * π1) := by
    dsimp [π0, π1]; unfold statU statPi0 statPi1; field_simp [hp0.ne', hq0.ne', hpq0]
  have hs_eq : statS p q = (π1 - π0) / (π0 * π1) := by
    dsimp [π0, π1]; unfold statS statPi0 statPi1; field_simp [hp0.ne', hq0.ne', hpq0]; ring
  have hsumπ : π0 + π1 = 1 := statPi0_add_statPi1 hpq0
  constructor
  · dsimp [mergeD, x1, x2]
    rw [show μ1 * μ2 * (1 + su * (π0 * π1 * (P1 - Q1) / μ1) *
          (su * (π0 * π1 * (P2 - Q2) / μ2))) =
        μ1 * μ2 + su ^ 2 * (π0 * π1) ^ 2 * (P1 - Q1) * (P2 - Q2) by
          field_simp [hμ1_ne, hμ2_ne], hsu_sq, hu_eq]
    rw [show μ1 * μ2 + 1 / (π0 * π1) * (π0 * π1) ^ 2 * (P1 - Q1) * (P2 - Q2) =
        (π0 + π1) * (π0 * (P1 * P2) + π1 * (Q1 * Q2)) by
          dsimp [μ1, μ2]; field_simp [hπ0_ne, hπ1_ne]; ring, hsumπ, one_mul]
  · dsimp [x1, x2]; change _ = μ1 * μ2 * (_ + _ + statS p q / su * _ * _)
    rw [show μ1 * μ2 * (su * (π0 * π1 * (P1 - Q1) / μ1) + su * (π0 * π1 * (P2 - Q2) / μ2) +
          statS p q / su * (su * (π0 * π1 * (P1 - Q1) / μ1)) *
            (su * (π0 * π1 * (P2 - Q2) / μ2))) =
        su * (π0 * π1 * (μ2 * (P1 - Q1) + μ1 * (P2 - Q2)) +
          statS p q * (π0 * π1) ^ 2 * (P1 - Q1) * (P2 - Q2)) by
          field_simp [hμ1_ne, hμ2_ne, hsu_ne], hs_eq]
    rw [show π0 * π1 * (μ2 * (P1 - Q1) + μ1 * (P2 - Q2)) +
          (π1 - π0) / (π0 * π1) * (π0 * π1) ^ 2 * (P1 - Q1) * (P2 - Q2) =
        (π0 + π1) * (π0 * π1 * (P1 * P2 - Q1 * Q2)) by
          dsimp [μ1, μ2]; field_simp [hπ0_ne, hπ1_ne]; ring, hsumπ, one_mul]

/-- Universal 2-child merge mass conservation and zero mean. -/
lemma merge2_sum_mu_and_x {α β : Type*} [Fintype α] [Fintype β]
    (t : ℝ) (μA : α → ℝ) (xA : α → ℝ) (μB : β → ℝ) (xB : β → ℝ)
    (hA1 : ∑ a, μA a = 1) (hA0 : ∑ a, μA a * xA a = 0)
    (hB1 : ∑ b, μB b = 1) (hB0 : ∑ b, μB b * xB b = 0)
    (hD : ∀ a b, 1 + xA a * xB b ≠ 0) :
    (∑ a, ∑ b, μA a * μB b * mergeD (xA a) (xB b) = 1) ∧
    (∑ a, ∑ b, μA a * μB b * mergeD (xA a) (xB b) * mergeX t (xA a) (xB b) = 0) := by
  constructor
  · have ht : ∀ a b, μA a * μB b * mergeD (xA a) (xB b) =
        μA a * μB b + (μA a * xA a) * (μB b * xB b) := fun _ _ => by unfold mergeD; ring
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hA1, hB1, hA0, hB0]
    ring
  · have ht : ∀ a b, μA a * μB b * mergeD (xA a) (xB b) * mergeX t (xA a) (xB b) =
        (μA a * xA a) * μB b + μA a * (μB b * xB b) +
          t * ((μA a * xA a) * (μB b * xB b)) := fun a b => by
      unfold mergeD mergeX; field_simp [hD a b]
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hA1, hB1, hA0, hB0]
    ring

private lemma merge2_defect_of_gauge {α β : Type*} [Fintype α] [Fintype β]
    (t : ℝ) (m : ℕ) (μA xA : α → ℝ) (μB xB : β → ℝ) (Q : ℝ → ℝ → ℝ) (gA gB : ℝ → ℝ)
    (hA1 : ∑ a, μA a = 1) (hA0 : ∑ a, μA a * xA a = 0)
    (hB1 : ∑ b, μB b = 1) (hB0 : ∑ b, μB b * xB b = 0)
    (hpt : ∀ a b,
      mergeD (xA a) (xB b) * mergeX t (xA a) (xB b) ^ m - xA a ^ m - xB b ^ m =
        xA a ^ 2 * xB b ^ 2 * Q (xA a) (xB b) + xA a * gB (xB b) + gA (xA a) * xB b) :
    ∑ a, ∑ b, μA a * μB b * mergeD (xA a) (xB b) * mergeX t (xA a) (xB b) ^ m -
      (∑ a, μA a * xA a ^ m) - (∑ b, μB b * xB b ^ m) =
      ∑ a, ∑ b, μA a * μB b * (xA a ^ 2 * xB b ^ 2 * Q (xA a) (xB b)) := by
  have hrew : ∀ a b, μA a * μB b * mergeD (xA a) (xB b) * mergeX t (xA a) (xB b) ^ m =
      (μA a * xA a ^ m) * μB b + μA a * (μB b * xB b ^ m) +
        μA a * μB b * (xA a ^ 2 * xB b ^ 2 * Q (xA a) (xB b)) +
        (μA a * xA a) * (μB b * gB (xB b)) + (μA a * gA (xA a)) * (μB b * xB b) := fun a b => by
    have := hpt a b
    linear_combination μA a * μB b * this
  simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hA1, hB1, hA0, hB0]
  ring

lemma merge2_defect_k2 {α β : Type*} [Fintype α] [Fintype β]
    (t : ℝ) (μA : α → ℝ) (xA : α → ℝ) (μB : β → ℝ) (xB : β → ℝ)
    (hA1 : ∑ a, μA a = 1) (hA0 : ∑ a, μA a * xA a = 0)
    (hB1 : ∑ b, μB b = 1) (hB0 : ∑ b, μB b * xB b = 0)
    (hD : ∀ a b, 1 + xA a * xB b ≠ 0) :
    ∑ a, ∑ b, μA a * μB b * mergeD (xA a) (xB b) * mergeX t (xA a) (xB b) ^ 2 -
      (∑ a, μA a * xA a ^ 2) - (∑ b, μB b * xB b ^ 2) =
      ∑ a, ∑ b, μA a * μB b * (xA a ^ 2 * xB b ^ 2 * kernQ2 t (xA a) (xB b)) :=
  merge2_defect_of_gauge t 2 μA xA μB xB (kernQ2 t)
    (fun x => 2 * t * x ^ 2 - x ^ 3) (fun y => 2 * y + 2 * t * y ^ 2 - y ^ 3)
    hA1 hA0 hB1 hB0 fun a b => by unfold mergeD mergeX kernQ2; field_simp [hD a b]; ring

lemma merge2_defect_k3 {α β : Type*} [Fintype α] [Fintype β]
    (t : ℝ) (μA : α → ℝ) (xA : α → ℝ) (μB : β → ℝ) (xB : β → ℝ)
    (hA1 : ∑ a, μA a = 1) (hA0 : ∑ a, μA a * xA a = 0)
    (hB1 : ∑ b, μB b = 1) (hB0 : ∑ b, μB b * xB b = 0)
    (hD : ∀ a b, 1 + xA a * xB b ≠ 0) :
    ∑ a, ∑ b, μA a * μB b * mergeD (xA a) (xB b) * mergeX t (xA a) (xB b) ^ 3 -
      (∑ a, μA a * xA a ^ 3) - (∑ b, μB b * xB b ^ 3) =
      ∑ a, ∑ b, μA a * μB b * (xA a ^ 2 * xB b ^ 2 * kernQ3 t (xA a) (xB b)) :=
  merge2_defect_of_gauge t 3 μA xA μB xB (kernQ3 t)
    (fun z => 3 * z ^ 2 + 3 * t * z ^ 3 - 2 * z ^ 4)
    (fun z => 3 * z ^ 2 + 3 * t * z ^ 3 - 2 * z ^ 4)
    hA1 hA0 hB1 hB0 fun a b => by unfold mergeD mergeX kernQ3; field_simp [hD a b]; ring

lemma merge2_defect_k4 {α β : Type*} [Fintype α] [Fintype β]
    (t : ℝ) (μA : α → ℝ) (xA : α → ℝ) (μB : β → ℝ) (xB : β → ℝ)
    (hA1 : ∑ a, μA a = 1) (hA0 : ∑ a, μA a * xA a = 0)
    (hB1 : ∑ b, μB b = 1) (hB0 : ∑ b, μB b * xB b = 0)
    (hD : ∀ a b, 1 + xA a * xB b ≠ 0) :
    ∑ a, ∑ b, μA a * μB b * mergeD (xA a) (xB b) * mergeX t (xA a) (xB b) ^ 4 -
      (∑ a, μA a * xA a ^ 4) - (∑ b, μB b * xB b ^ 4) =
      ∑ a, ∑ b, μA a * μB b * (xA a ^ 2 * xB b ^ 2 * kernQ4 t (xA a) (xB b)) :=
  merge2_defect_of_gauge t 4 μA xA μB xB (kernQ4 t)
    (fun z => 4 * z ^ 3 + 4 * t * z ^ 4 - 3 * z ^ 5)
    (fun z => 4 * z ^ 3 + 4 * t * z ^ 4 - 3 * z ^ 5)
    hA1 hA0 hB1 hB0 fun a b => by unfold mergeD mergeX kernQ4; field_simp [hD a b]; ring

/-! ### Part III: Inductive `d`-ary Linear Ladder -/

/-- Linear ladder state type (`k + 1` leaves combined sequentially). -/
def LadderState (d n : ℕ) : ℕ → Type
  | 0 => DTree d n
  | k + 1 => LadderState d n k × DTree d n

instance instFintypeLadderState (d n : ℕ) : ∀ k : ℕ, Fintype (LadderState d n k)
  | 0 => inferInstanceAs (Fintype (DTree d n))
  | k + 1 =>
      @instFintypeProd _ _ (instFintypeLadderState d n k) (inferInstanceAs (Fintype (DTree d n)))

/-- Equivalence `(Fin (k + 1) → DTree d n) ≃ LadderState d n k`. -/
def ladderEquiv (d n : ℕ) : ∀ k : ℕ, (Fin (k + 1) → DTree d n) ≃ LadderState d n k
  | 0 =>
      { toFun := fun f => f 0, invFun := fun s _ => s
        left_inv := fun f => by funext i; fin_cases i; rfl, right_inv := fun _ => rfl }
  | k + 1 =>
      { toFun := fun f => (ladderEquiv d n k (Fin.init f), f (Fin.last (k + 1)))
        invFun := fun p => Fin.snoc ((ladderEquiv d n k).symm p.1) p.2
        left_inv := fun f => by simp only [Equiv.symm_apply_apply, Fin.snoc_init_self]
        right_inv := fun ⟨a, b⟩ => by
          simp only [Fin.init_snoc, Equiv.apply_symm_apply, Fin.snoc_last]; rfl }

def ladderP (d : ℕ) (p q : ℝ) (n : ℕ) : (k : ℕ) → LadderState d n k → ℝ
  | 0, s => edgeP d p q n s
  | k + 1, (a, b) => ladderP d p q n k a * edgeP d p q n b

def ladderQ (d : ℕ) (p q : ℝ) (n : ℕ) : (k : ℕ) → LadderState d n k → ℝ
  | 0, s => edgeQ d p q n s
  | k + 1, (a, b) => ladderQ d p q n k a * edgeQ d p q n b

noncomputable def ladderMu (d : ℕ) (p q : ℝ) (n : ℕ) (k : ℕ) (s : LadderState d n k) : ℝ :=
  statPi0 p q * ladderP d p q n k s + statPi1 p q * ladderQ d p q n k s

noncomputable def ladderX (d : ℕ) (p q : ℝ) (n : ℕ) (k : ℕ) (s : LadderState d n k) : ℝ :=
  Real.sqrt (statU p q) *
    (statPi0 p q * statPi1 p q * (ladderP d p q n k s - ladderQ d p q n k s) /
      ladderMu d p q n k s)

noncomputable def ladderMk (d : ℕ) (p q : ℝ) (n k m : ℕ) : ℝ :=
  ∑ s : LadderState d n k, ladderMu d p q n k s * ladderX d p q n k s ^ m

noncomputable def ladderD (d : ℕ) (p q : ℝ) (n k m : ℕ) : ℝ :=
  ladderMk d p q n (k + 1) m - ladderMk d p q n k m - edgePhiX d p q (fun x => x ^ m) n

lemma ladderP_Q_pos {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n : ℕ) : ∀ (k : ℕ) (s : LadderState d n k),
    0 < ladderP d p q n k s ∧ 0 < ladderQ d p q n k s
  | 0, s => edgeP_edgeQ_pos (d := d) hp0 hq0 hpq n s
  | k + 1, (a, b) =>
      let ⟨hPa, hQa⟩ := ladderP_Q_pos hp0 hq0 hpq n k a
      let ⟨hPb, hQb⟩ := edgeP_edgeQ_pos (d := d) hp0 hq0 hpq n b
      ⟨mul_pos hPa hPb, mul_pos hQa hQb⟩

lemma ladderMu_pos {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n k : ℕ) (s : LadderState d n k) : 0 < ladderMu d p q n k s := by
  have ⟨hP, hQ⟩ := ladderP_Q_pos (d := d) hp0 hq0 hpq n k s
  have := statPi0_pos hp0 hq0; have := statPi1_pos hp0 hq0
  unfold ladderMu; positivity

/-- Universal ladder support bounds `-√(q / p) ≤ X^{(k)} ≤ √(p / q)`. -/
lemma ladderX_bounds {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n k : ℕ) (s : LadderState d n k) :
    -Real.sqrt (q / p) ≤ ladderX d p q n k s ∧ ladderX d p q n k s ≤ Real.sqrt (p / q) := by
  have ⟨hP, hQ⟩ := ladderP_Q_pos (d := d) hp0 hq0 hpq n k s
  have hπ0 := statPi0_pos hp0 hq0; have hπ1 := statPi1_pos hp0 hq0
  have hμ := ladderMu_pos (d := d) hp0 hq0 hpq n k s
  have hsumπ := statPi0_add_statPi1 (add_pos hp0 hq0).ne'
  have ⟨h0, h1⟩ := sqrt_statU_mul_statPi hp0 hq0
  have hsu := Real.sqrt_nonneg (statU p q)
  have hz_lo : -statPi0 p q ≤
      statPi0 p q * statPi1 p q * (ladderP d p q n k s - ladderQ d p q n k s) /
        ladderMu d p q n k s := by
    rw [le_div_iff₀ hμ]; unfold ladderMu; nlinarith [mul_pos hP (mul_pos hπ0 (add_pos hπ0 hπ1))]
  have hz_hi : statPi0 p q * statPi1 p q * (ladderP d p q n k s - ladderQ d p q n k s) /
      ladderMu d p q n k s ≤ statPi1 p q := by
    rw [div_le_iff₀ hμ]; unfold ladderMu; nlinarith [mul_pos hQ (mul_pos hπ1 (add_pos hπ0 hπ1))]
  unfold ladderX
  exact ⟨by rw [← h0, show -(Real.sqrt (statU p q) * statPi0 p q) =
              Real.sqrt (statU p q) * (-statPi0 p q) by ring]
            exact mul_le_mul_of_nonneg_left hz_lo hsu,
         by rw [← h1]; exact mul_le_mul_of_nonneg_left hz_hi hsu⟩

lemma sum_ladderState_succ {M : Type*} [AddCommMonoid M] {d n k : ℕ}
    (f : LadderState d n (k + 1) → M) :
    ∑ s : LadderState d n (k + 1), f s =
      ∑ a : LadderState d n k, ∑ b : DTree d n, f (a, b) :=
  Fintype.sum_prod_type (fun p : LadderState d n k × DTree d n => f p)

lemma ladderP_eq_prod (d : ℕ) (p q : ℝ) (n : ℕ) :
    ∀ (k : ℕ) (f : Fin (k + 1) → DTree d n),
      ladderP d p q n k (ladderEquiv d n k f) = ∏ i : Fin (k + 1), edgeP d p q n (f i)
  | 0, f => (Fin.prod_univ_one (fun i : Fin 1 => edgeP d p q n (f i))).symm
  | k + 1, f => by
      change ladderP d p q n k (ladderEquiv d n k (Fin.init f)) *
          edgeP d p q n (f (Fin.last (k + 1))) = ∏ i : Fin (k + 1 + 1), edgeP d p q n (f i)
      rw [ladderP_eq_prod d p q n k (Fin.init f),
        Fin.prod_univ_castSucc (fun i : Fin (k + 1 + 1) => edgeP d p q n (f i))]; rfl

lemma ladderQ_eq_prod (d : ℕ) (p q : ℝ) (n : ℕ) :
    ∀ (k : ℕ) (f : Fin (k + 1) → DTree d n),
      ladderQ d p q n k (ladderEquiv d n k f) = ∏ i : Fin (k + 1), edgeQ d p q n (f i)
  | 0, f => (Fin.prod_univ_one (fun i : Fin 1 => edgeQ d p q n (f i))).symm
  | k + 1, f => by
      change ladderQ d p q n k (ladderEquiv d n k (Fin.init f)) *
          edgeQ d p q n (f (Fin.last (k + 1))) = ∏ i : Fin (k + 1 + 1), edgeQ d p q n (f i)
      rw [ladderQ_eq_prod d p q n k (Fin.init f),
        Fin.prod_univ_castSucc (fun i : Fin (k + 1 + 1) => edgeQ d p q n (f i))]; rfl

lemma ladderMu_X_succ {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n k : ℕ) (a : LadderState d n k) (b : DTree d n) :
    ladderMu d p q n (k + 1) (a, b) =
      ladderMu d p q n k a * edgeMu d p q n b * mergeD (ladderX d p q n k a) (edgeX d p q n b) ∧
    ladderX d p q n (k + 1) (a, b) =
      mergeX (statT p q) (ladderX d p q n k a) (edgeX d p q n b) := by
  have hμa := ladderMu_pos (d := d) hp0 hq0 hpq n k a
  have hμb := edgeMu_pos (d := d) hp0 hq0 hpq n b
  have hm := binary_channel_merge_id hp0 hq0 hμa hμb
  have hm1 : ladderMu d p q n (k + 1) (a, b) =
      ladderMu d p q n k a * edgeMu d p q n b *
        mergeD (ladderX d p q n k a) (edgeX d p q n b) := hm.1
  refine ⟨hm1, ?_⟩
  have hμab := ladderMu_pos (d := d) hp0 hq0 hpq n (k + 1) (a, b)
  have hD_ne : 1 + ladderX d p q n k a * edgeX d p q n b ≠ 0 := by
    intro h0; have : ladderMu d p q n (k + 1) (a, b) = 0 := by
      rw [hm1]; unfold mergeD; rw [h0, mul_zero]
    linarith
  change Real.sqrt (statU p q) *
      (statPi0 p q * statPi1 p q *
        (ladderP d p q n k a * edgeP d p q n b - ladderQ d p q n k a * edgeQ d p q n b) /
        ladderMu d p q n (k + 1) (a, b)) = _
  rw [← mul_div_assoc, hm1, show Real.sqrt (statU p q) *
      (statPi0 p q * statPi1 p q *
        (ladderP d p q n k a * edgeP d p q n b - ladderQ d p q n k a * edgeQ d p q n b)) =
      ladderMu d p q n k a * edgeMu d p q n b *
        (ladderX d p q n k a + edgeX d p q n b +
          statT p q * ladderX d p q n k a * edgeX d p q n b) from hm.2]
  unfold mergeD mergeX; field_simp [hμa.ne', hμb.ne', hD_ne]

lemma ladder_mergeD_pos {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n k : ℕ) (a : LadderState d n k) (b : DTree d n) :
    0 < 1 + ladderX d p q n k a * edgeX d p q n b := by
  have hpos := ladderMu_pos (d := d) hp0 hq0 hpq n (k + 1) (a, b)
  rw [(ladderMu_X_succ (d := d) hp0 hq0 hpq n k a b).1] at hpos
  exact pos_of_mul_pos_right hpos
    (mul_pos (ladderMu_pos (d := d) hp0 hq0 hpq n k a) (edgeMu_pos (d := d) hp0 hq0 hpq n b)).le

lemma ladder_mergeD_ne_zero {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n k : ℕ) (a : LadderState d n k) (b : DTree d n) :
    1 + ladderX d p q n k a * edgeX d p q n b ≠ 0 :=
  (ladder_mergeD_pos (d := d) hp0 hq0 hpq n k a b).ne'

lemma ladderMu_sum_and_mean {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) (n : ℕ) :
    ∀ k : ℕ, (∑ s : LadderState d n k, ladderMu d p q n k s = 1) ∧
      (∑ s : LadderState d n k, ladderMu d p q n k s * ladderX d p q n k s = 0)
  | 0 => ⟨sum_edgeMu (d := d) hp0 hq0 n, sum_edgeMu_mul_edgeX (d := d) hp0 hq0 hpq n⟩
  | k + 1 => by
      have ⟨hA1, hA0⟩ := ladderMu_sum_and_mean (d := d) hp0 hq0 hpq n k
      have hm := merge2_sum_mu_and_x (statT p q) (ladderMu d p q n k) (ladderX d p q n k)
        (edgeMu d p q n) (edgeX d p q n) hA1 hA0
        (sum_edgeMu (d := d) hp0 hq0 n) (sum_edgeMu_mul_edgeX (d := d) hp0 hq0 hpq n)
        (ladder_mergeD_ne_zero (d := d) hp0 hq0 hpq n k)
      rw [sum_ladderState_succ, sum_ladderState_succ]
      exact ⟨by simpa only [fun a b => (ladderMu_X_succ (d := d) hp0 hq0 hpq n k a b).1] using hm.1,
        by simpa only [fun a b => (ladderMu_X_succ (d := d) hp0 hq0 hpq n k a b).1,
            fun a b => (ladderMu_X_succ (d := d) hp0 hq0 hpq n k a b).2] using hm.2⟩

lemma ladderMk_succ_eq_merge {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n k m : ℕ) :
    ladderMk d p q n (k + 1) m =
      ∑ a : LadderState d n k, ∑ b : DTree d n,
        ladderMu d p q n k a * edgeMu d p q n b *
          mergeD (ladderX d p q n k a) (edgeX d p q n b) *
          mergeX (statT p q) (ladderX d p q n k a) (edgeX d p q n b) ^ m := by
  unfold ladderMk; rw [sum_ladderState_succ]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h := ladderMu_X_succ (d := d) hp0 hq0 hpq n k a b; rw [h.1, h.2]

lemma ladderD_eq_sum_k2 {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n k : ℕ) :
    ladderD d p q n k 2 =
      ∑ a : LadderState d n k, ∑ b : DTree d n,
        ladderMu d p q n k a * edgeMu d p q n b *
          (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 *
            kernQ2 (statT p q) (ladderX d p q n k a) (edgeX d p q n b)) := by
  have ⟨hA1, hA0⟩ := ladderMu_sum_and_mean (d := d) hp0 hq0 hpq n k
  unfold ladderD; rw [ladderMk_succ_eq_merge (d := d) hp0 hq0 hpq n k 2]
  exact merge2_defect_k2 (statT p q) (ladderMu d p q n k) (ladderX d p q n k)
    (edgeMu d p q n) (edgeX d p q n) hA1 hA0
    (sum_edgeMu hp0 hq0 n) (sum_edgeMu_mul_edgeX hp0 hq0 hpq n)
    (ladder_mergeD_ne_zero hp0 hq0 hpq n k)

lemma ladderD_eq_sum_k3 {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n k : ℕ) :
    ladderD d p q n k 3 =
      ∑ a : LadderState d n k, ∑ b : DTree d n,
        ladderMu d p q n k a * edgeMu d p q n b *
          (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 *
            kernQ3 (statT p q) (ladderX d p q n k a) (edgeX d p q n b)) := by
  have ⟨hA1, hA0⟩ := ladderMu_sum_and_mean (d := d) hp0 hq0 hpq n k
  unfold ladderD; rw [ladderMk_succ_eq_merge (d := d) hp0 hq0 hpq n k 3]
  exact merge2_defect_k3 (statT p q) (ladderMu d p q n k) (ladderX d p q n k)
    (edgeMu d p q n) (edgeX d p q n) hA1 hA0
    (sum_edgeMu hp0 hq0 n) (sum_edgeMu_mul_edgeX hp0 hq0 hpq n)
    (ladder_mergeD_ne_zero hp0 hq0 hpq n k)

lemma ladderD_eq_sum_k4 {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n k : ℕ) :
    ladderD d p q n k 4 =
      ∑ a : LadderState d n k, ∑ b : DTree d n,
        ladderMu d p q n k a * edgeMu d p q n b *
          (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 *
            kernQ4 (statT p q) (ladderX d p q n k a) (edgeX d p q n b)) := by
  have ⟨hA1, hA0⟩ := ladderMu_sum_and_mean (d := d) hp0 hq0 hpq n k
  unfold ladderD; rw [ladderMk_succ_eq_merge (d := d) hp0 hq0 hpq n k 4]
  exact merge2_defect_k4 (statT p q) (ladderMu d p q n k) (ladderX d p q n k)
    (edgeMu d p q n) (edgeX d p q n) hA1 hA0
    (sum_edgeMu hp0 hq0 n) (sum_edgeMu_mul_edgeX hp0 hq0 hpq n)
    (ladder_mergeD_ne_zero hp0 hq0 hpq n k)

lemma ladder_quad_sum_factor (d : ℕ) (p q : ℝ) (n k : ℕ) (C : ℝ) :
    ∑ a : LadderState d n k, ∑ b : DTree d n,
        ladderMu d p q n k a * edgeMu d p q n b *
          (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 * C) =
      C * ladderMk d p q n k 2 * edgeM2 d p q n := by
  unfold ladderMk edgeM2 edgePhiX
  have hrew : ∀ a b, ladderMu d p q n k a * edgeMu d p q n b *
      (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 * C) =
      (C * (ladderMu d p q n k a * ladderX d p q n k a ^ 2)) *
        (edgeMu d p q n b * edgeX d p q n b ^ 2) := fun _ _ => by ring
  simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]

/-- Generic `Q₂` upper bound transfer along a single ladder step. -/
lemma ladderD2_le_of_kernQ2_le {d : ℕ} {p q C : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n k : ℕ)
    (hQ : ∀ a b, kernQ2 (statT p q) (ladderX d p q n k a) (edgeX d p q n b) ≤ C) :
    ladderD d p q n k 2 ≤ C * ladderMk d p q n k 2 * edgeM2 d p q n := by
  rw [ladderD_eq_sum_k2 hp0 hq0 hpq n k, ← ladder_quad_sum_factor]
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hQ a b) (by positivity))
      (mul_nonneg (ladderMu_pos (d := d) hp0 hq0 hpq n k a).le
        (edgeMu_pos (d := d) hp0 hq0 hpq n b).le)

/-- Unconditional quadratic ladder defect floor `-2 * ladderMk(k, 2) * V_n ≤ ladderD(k, 2)`. -/
lemma ladderD2_ge_neg_two {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n k : ℕ) :
    -2 * ladderMk d p q n k 2 * edgeM2 d p q n ≤ ladderD d p q n k 2 := by
  rw [ladderD_eq_sum_k2 hp0 hq0 hpq n k, ← ladder_quad_sum_factor]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (kernQ2_ge_neg_two (ladder_mergeD_pos (d := d) hp0 hq0 hpq n k a b)) (by positivity))
    (mul_nonneg (ladderMu_pos (d := d) hp0 hq0 hpq n k a).le
      (edgeMu_pos (d := d) hp0 hq0 hpq n b).le)

/-- Universal one-step `M₂` ladder upper bound:
`ladderMk(k + 1, 2) ≤ ladderMk(k, 2) + V_n + (u / (p + q)) * ladderMk(k, 2) * V_n`. -/
lemma ladderMk2_succ_le {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n k : ℕ) :
    ladderMk d p q n (k + 1) 2 ≤
      ladderMk d p q n k 2 + edgeM2 d p q n +
        (statU p q / (p + q)) * ladderMk d p q n k 2 * edgeM2 d p q n := by
  have ⟨hα_pos, hinv, ht_eq, hu_eq⟩ := alpha_channel_ids hp0 hq0
  have hsum := ladderD2_le_of_kernQ2_le (d := d) (C := statU p q / (p + q)) hp0 hq0 hpq n k
    fun a b => by
      have ⟨hxa_lo, hxa_hi⟩ := ladderX_bounds (d := d) hp0 hq0 hpq n k a
      have ⟨hyb_lo, hyb_hi⟩ := edgeX_bounds_general (d := d) hp0 hq0 hpq n b
      have h := (kernQ2_le_of_interval (x := ladderX d p q n k a) (y := edgeX d p q n b)
        hα_pos (by linarith) (by linarith) zero_lt_one le_rfl
        (by rw [neg_div, hinv]; exact hxa_lo)
        (by simpa using hxa_hi)
        (by rw [show -(1 - p - q) / Real.sqrt (p / q) = -(1 - p - q) * (1 / Real.sqrt (p / q)) by
              ring, hinv]; exact hyb_lo)
        hyb_hi).2
      rw [ht_eq, hu_eq, show 1 - 1 * (1 - p - q) = p + q by ring] at h; exact h
  unfold ladderD at hsum; unfold edgeM2 at hsum ⊢; linarith

lemma ladderMk_eq_telescope (d : ℕ) (p q : ℝ) (n m : ℕ) :
    ∀ j : ℕ, ladderMk d p q n j m =
      ((j : ℝ) + 1) * edgePhiX d p q (fun x => x ^ m) n +
        ∑ i ∈ Finset.range j, ladderD d p q n i m
  | 0 => by
      simp only [Nat.cast_zero, zero_add, one_mul, Finset.range_zero, Finset.sum_empty, add_zero]
      rfl
  | j + 1 => by
      rw [Finset.sum_range_succ]
      have ih := ladderMk_eq_telescope d p q n m j
      have hd : ladderD d p q n j m =
          ladderMk d p q n (j + 1) m - ladderMk d p q n j m -
            edgePhiX d p q (fun x => x ^ m) n := rfl
      push_cast; linarith

/-- General one-generation ladder relation `Φ_{x^m}(n + 1) = θ^m * ladderMk(d - 1, m)`. -/
lemma edgePhiX_succ_eq_theta_pow_ladderMk {d : ℕ} (hd : 0 < d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (n m : ℕ) :
    edgePhiX d p q (fun x => x ^ m) (n + 1) =
      (1 - p - q) ^ m * ladderMk d p q n (d - 1) m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  change edgePhiX (k + 1) p q (fun x => x ^ m) (n + 1) =
    (1 - p - q) ^ m * ladderMk (k + 1) p q n k m
  have hpq0 := (add_pos hp0 hq0).ne'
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
      linear_combination (∏ i : Fin (k + 1), edgeP (k + 1) p q n (c i)) * hst0 +
        (∏ i : Fin (k + 1), edgeQ (k + 1) p q n (c i)) * hst1
    have hdiff : edgeP (k + 1) p q (n + 1) (.node c) - edgeQ (k + 1) p q (n + 1) (.node c) =
        (1 - p - q) * (ladderP (k + 1) p q n k (ladderEquiv (k + 1) n k c) -
          ladderQ (k + 1) p q n k (ladderEquiv (k + 1) n k c)) := by
      rw [edgeP_succ_eq, edgeQ_succ_eq, hP, hQ]; ring
    have hX_eq : edgeX (k + 1) p q (n + 1) (.node c) =
        (1 - p - q) * ladderX (k + 1) p q n k (ladderEquiv (k + 1) n k c) := by
      unfold edgeX edgeZ ladderX; rw [hμ_eq, hdiff]; ring
    rw [hμ_eq, hX_eq, mul_pow]; ring
  simp_rw [hpt, ← Finset.mul_sum]; congr 1
  exact Fintype.sum_equiv (ladderEquiv (k + 1) n k) _ _ (fun _ => rfl)

lemma edgePhiX_succ_eq_ladderMk {d : ℕ} (hd : 0 < d) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) (hKS : (d : ℝ) * (1 - p - q) ^ 2 = 1) (n m : ℕ) :
    edgePhiX d p q (fun x => x ^ m) (n + 1) =
      (1 / Real.sqrt d) ^ m * ladderMk d p q n (d - 1) m := by
  rw [← ks_theta_d_eq hd hpq hKS]; exact edgePhiX_succ_eq_theta_pow_ladderMk hd hp0 hq0 n m

lemma edgeM2_succ_eq_ladder {d : ℕ} (hd : 0 < d) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) (hKS : (d : ℝ) * (1 - p - q) ^ 2 = 1) (n : ℕ) :
    edgeM2 d p q (n + 1) = (1 / (d : ℝ)) * ladderMk d p q n (d - 1) 2 := by
  rw [edgeM2, edgePhiX_succ_eq_ladderMk hd hp0 hq0 hpq hKS n 2, div_pow, one_pow,
    Real.sq_sqrt (Nat.cast_nonneg d)]

lemma edgeM3_succ_eq_ladder {d : ℕ} (hd : 0 < d) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) (hKS : (d : ℝ) * (1 - p - q) ^ 2 = 1) (n : ℕ) :
    edgeM3 d p q (n + 1) = (1 / ((d : ℝ) * Real.sqrt d)) * ladderMk d p q n (d - 1) 3 := by
  rw [edgeM3, edgePhiX_succ_eq_ladderMk hd hp0 hq0 hpq hKS n 3]
  have hsd := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
  rw [show (1 / Real.sqrt d) ^ 3 = 1 / ((d : ℝ) * Real.sqrt d) by
    rw [show (1 / Real.sqrt d) ^ 3 = 1 / (Real.sqrt d ^ 2 * Real.sqrt d) by field_simp [hsd],
      Real.sq_sqrt (Nat.cast_nonneg d)]]

lemma edgeM4_succ_eq_ladder {d : ℕ} (hd : 0 < d) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) (hKS : (d : ℝ) * (1 - p - q) ^ 2 = 1) (n : ℕ) :
    edgeM4 d p q (n + 1) = (1 / (d : ℝ) ^ 2) * ladderMk d p q n (d - 1) 4 := by
  rw [edgeM4, edgePhiX_succ_eq_ladderMk hd hp0 hq0 hpq hKS n 4]
  rw [show (1 / Real.sqrt d) ^ 4 = 1 / (d : ℝ) ^ 2 by
    calc (1 / Real.sqrt d) ^ 4 = ((1 / Real.sqrt d) ^ 2) ^ 2 := by ring
      _ = (1 / (d : ℝ)) ^ 2 := by rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      _ = 1 / (d : ℝ) ^ 2 := by ring]

end CataloguedProofsAllD.PostEdgeLadderAllD
