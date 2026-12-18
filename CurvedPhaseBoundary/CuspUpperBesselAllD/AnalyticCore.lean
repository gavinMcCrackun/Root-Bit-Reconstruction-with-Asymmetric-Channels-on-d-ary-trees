/-
Copyright (c) 2026 Root Bit Estimation Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Root Bit Estimation Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import CurvedPhaseBoundary.BesselCusp
import Foundation.BlackwellLorenzCore

/-!
# Self-Contained 1D Analytic & Channel Core for the All-`d` Bessel Cusp Theorems

This module collects the exact pure-1D Bessel/Volterra lemmas, Rényi power-divergence DPI bounds,
and finite-channel hockey-stick Blackwell bridges used by `CuspBesselLowerAllD` and
`CuspUpperBesselAllD`, depending **exclusively** on `RootBitEstimation.BesselCusp` and
`BlackwellLorenzCore` (zero legacy SOS, zero `BoundaryCompleteness`,
zero `MountainSlide`, zero `CurveToHalf`, zero `TricriticalCurvature`).
-/

namespace RootBitEstimation

open scoped BigOperators

/-! ### Part I: Elementary KL Pinsker Bound & Single-Edge Channel Step -/

/-- Forward KL pointwise integrand `φ₁(r) = r log r - (r - 1)`. -/
noncomputable def klPhi1 (r : ℝ) : ℝ := r * Real.log r - (r - 1)


/-- Helper: if `g 1 = 0`, `g' 1 = 0`, `g` has derivative `g'` on `(0, ∞)`, and `g'` has
nonnegative derivative `g'' ≥ 0` on `(0, ∞)`, then `g r ≥ 0` for all `r > 0`. -/
lemma nonneg_of_second_deriv_nonneg {g g' g'' : ℝ → ℝ}
    (hg1 : g 1 = 0) (hg'1 : g' 1 = 0)
    (hderiv1 : ∀ r > 0, HasDerivAt g (g' r) r)
    (hderiv2 : ∀ r > 0, HasDerivAt g' (g'' r) r)
    (hnn2 : ∀ r > 0, 0 ≤ g'' r) :
    ∀ r > 0, 0 ≤ g r := by
  have hmono' : MonotoneOn g' (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun x hx => (hderiv2 x hx).continuousAt.continuousWithinAt
    · exact fun x hx =>
        (hderiv2 x (by simpa [interior_Ioi] using hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 < x := by simpa [interior_Ioi] using hx
      rw [(hderiv2 x hx0).deriv]
      exact hnn2 x hx0
  intro r hr
  rcases le_or_gt 1 r with h1r | hr1
  · have hmono : MonotoneOn g (Set.Ici 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
      · exact fun x hx => (hderiv1 x (lt_of_lt_of_le one_pos hx)).continuousAt.continuousWithinAt
      · exact fun x hx => (hderiv1 x (by
          have : 1 < x := by simpa [interior_Ici] using hx
          linarith)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx1 : 1 < x := by simpa [interior_Ici] using hx
        have hx0 : 0 < x := by linarith
        rw [(hderiv1 x hx0).deriv, ← hg'1]
        exact hmono' (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) hx0 (le_of_lt hx1)
    rw [← hg1]
    exact hmono (Set.mem_Ici.mpr (le_refl (1 : ℝ))) h1r h1r
  · have hanti : AntitoneOn g (Set.Ioc 0 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
      · exact fun x hx => (hderiv1 x hx.1).continuousAt.continuousWithinAt
      · exact fun x hx => (hderiv1 x (by
          have : x ∈ Set.Ioo 0 1 := by simpa [interior_Ioc] using hx
          exact this.1)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxoo : x ∈ Set.Ioo 0 1 := by simpa [interior_Ioc] using hx
        rw [(hderiv1 x hxoo.1).deriv, ← hg'1]
        exact hmono' hxoo.1 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (le_of_lt hxoo.2)
    rw [← hg1]
    exact hanti ⟨hr, le_of_lt hr1⟩ ⟨one_pos, le_rfl⟩ (le_of_lt hr1)

lemma hasDerivAt_klPhi1 {x : ℝ} (hx : 0 < x) : HasDerivAt klPhi1 (Real.log x) x := by
  have hxne : x ≠ 0 := ne_of_gt hx
  have h1 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id' x).mul (Real.hasDerivAt_log hxne)
  have h2 : HasDerivAt (fun t : ℝ => t - 1) 1 x := (hasDerivAt_id' x).sub_const 1
  exact (h1.sub h2).congr_deriv (by field_simp [hxne]; ring)


/-- Elementary quadratic lower bound for `klPhi1`:
`(r - 1)^2 / (2 * (r + 1)) ≤ klPhi1 r` for all `r > 0`. -/
lemma klPhi1_ge_quad {r : ℝ} (hr : 0 < r) :
    (r - 1) ^ 2 / (2 * (r + 1)) ≤ klPhi1 r := by
  let g : ℝ → ℝ := fun x => klPhi1 x - (x - 1) ^ 2 / (2 * (x + 1))
  let g' : ℝ → ℝ := fun x => Real.log x - (x - 1) * (x + 3) / (2 * (x + 1) ^ 2)
  let g'' : ℝ → ℝ := fun x => 1 / x - 4 / (x + 1) ^ 3
  have hg : 0 ≤ g r := nonneg_of_second_deriv_nonneg
    (g := g) (g' := g') (g'' := g'')
    (by simp [g, klPhi1])
    (by simp [g'])
    (fun x hx => by
      have hxp1 : x + 1 ≠ 0 := by linarith
      have h2xp1 : 2 * (x + 1) ≠ 0 := by linarith
      have hnum : HasDerivAt (fun t : ℝ => (t - 1) ^ 2) (2 * (x - 1)) x :=
        (((hasDerivAt_id' x).sub_const (1 : ℝ)).pow 2).congr_deriv (by ring)
      have hden : HasDerivAt (fun t : ℝ => 2 * (t + 1)) 2 x :=
        (((hasDerivAt_id' x).add_const (1 : ℝ)).const_mul (2 : ℝ)).congr_deriv (by ring)
      have hq : HasDerivAt (fun t : ℝ => (t - 1) ^ 2 / (2 * (t + 1)))
          ((x - 1) * (x + 3) / (2 * (x + 1) ^ 2)) x :=
        (hnum.div hden h2xp1).congr_deriv (by field_simp [hxp1]; ring)
      exact (hasDerivAt_klPhi1 hx).sub hq)
    (fun x hx => by
      have hxne : x ≠ 0 := ne_of_gt hx
      have hxp1 : x + 1 ≠ 0 := by linarith
      have hden_ne : 2 * (x + 1) ^ 2 ≠ 0 := by positivity
      have hlog : HasDerivAt Real.log (1 / x) x :=
        (Real.hasDerivAt_log hxne).congr_deriv (by rw [one_div])
      have hnum : HasDerivAt (fun t : ℝ => (t - 1) * (t + 3)) (2 * x + 2) x :=
        (((hasDerivAt_id' x).sub_const (1 : ℝ)).mul
          ((hasDerivAt_id' x).add_const (3 : ℝ))).congr_deriv (by ring)
      have hden : HasDerivAt (fun t : ℝ => 2 * (t + 1) ^ 2) (4 * (x + 1)) x :=
        ((((hasDerivAt_id' x).add_const (1 : ℝ)).pow 2).const_mul (2 : ℝ)).congr_deriv (by ring)
      have hq : HasDerivAt (fun t : ℝ => (t - 1) * (t + 3) / (2 * (t + 1) ^ 2))
          (4 / (x + 1) ^ 3) x :=
        (hnum.div hden hden_ne).congr_deriv (by field_simp [hxp1]; ring)
      exact hlog.sub hq)
    (fun x hx => by
      have hxp1 : 0 < x + 1 := by linarith
      have hnum : 0 ≤ x ^ 3 + 2 * x ^ 2 + (x - 1) ^ 2 + x := by positivity
      have heq : 1 / x - 4 / (x + 1) ^ 3 =
          (x ^ 3 + 2 * x ^ 2 + (x - 1) ^ 2 + x) / (x * (x + 1) ^ 3) := by
        field_simp [ne_of_gt hx, ne_of_gt hxp1]
        ring
      dsimp [g'']
      rw [heq]
      exact div_nonneg hnum (by positivity))
    r hr
  dsimp [g] at hg
  linarith


/-- Forward KL divergence `D_KL(P || Q)` of a discrete binary channel. -/
noncomputable def chanKL1 {α : Type*} [Fintype α] (c : BinChan α) : ℝ :=
  ∑ x : α, c.P x * Real.log (c.P x / c.Q x)


lemma chanKL1_eq_sum_klPhi1 {α : Type*} [Fintype α] (c : BinChan α)
    (hQ : ∀ x, 0 < c.Q x) :
    chanKL1 c = ∑ x : α, c.Q x * klPhi1 (c.P x / c.Q x) := by
  unfold chanKL1 klPhi1
  have hterm : ∀ x : α,
      c.Q x * (c.P x / c.Q x * Real.log (c.P x / c.Q x) - (c.P x / c.Q x - 1)) =
      c.P x * Real.log (c.P x / c.Q x) - (c.P x - c.Q x) := by
    intro x
    field_simp [ne_of_gt (hQ x)]
  simp_rw [hterm, Finset.sum_sub_distrib, c.sum_P, c.sum_Q, sub_self, sub_zero]


/-- **Elementary Pinsker Bound (`TV^2 ≤ D_KL(P || Q)`):**
Proved directly from `klPhi1_ge_quad` and Cauchy-Schwarz. -/
theorem chanTV_sq_le_chanKL1 {α : Type*} [Fintype α] (c : BinChan α)
    (hP : ∀ x, 0 < c.P x) (hQ : ∀ x, 0 < c.Q x) :
    chanTV c ^ 2 ≤ chanKL1 c := by
  have hcs :
      (∑ x : α, Real.sqrt (c.P x + c.Q x) * (|c.P x - c.Q x| / Real.sqrt (c.P x + c.Q x))) ^ 2 ≤
      (∑ x : α, Real.sqrt (c.P x + c.Q x) ^ 2) *
      (∑ x : α, (|c.P x - c.Q x| / Real.sqrt (c.P x + c.Q x)) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have h1 :
      ∑ x : α, Real.sqrt (c.P x + c.Q x) * (|c.P x - c.Q x| / Real.sqrt (c.P x + c.Q x)) =
      ∑ x : α, |c.P x - c.Q x| := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hpos : 0 < c.P x + c.Q x := add_pos (hP x) (hQ x)
    have hne : Real.sqrt (c.P x + c.Q x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    field_simp [hne]
  have h2 : ∑ x : α, Real.sqrt (c.P x + c.Q x) ^ 2 = 2 := by
    calc
      ∑ x : α, Real.sqrt (c.P x + c.Q x) ^ 2 = ∑ x : α, (c.P x + c.Q x) :=
        Finset.sum_congr rfl fun x _ => Real.sq_sqrt (le_of_lt (add_pos (hP x) (hQ x)))
      _ = (∑ x, c.P x) + (∑ x, c.Q x) := Finset.sum_add_distrib
      _ = 2 := by rw [c.sum_P, c.sum_Q]; norm_num
  have h3 :
      ∑ x : α, (|c.P x - c.Q x| / Real.sqrt (c.P x + c.Q x)) ^ 2 ≤ 2 * chanKL1 c := by
    rw [chanKL1_eq_sum_klPhi1 c hQ, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hpx := hP x
    have hqx := hQ x
    have hpos : 0 < c.P x + c.Q x := add_pos hpx hqx
    have hquad := klPhi1_ge_quad (div_pos hpx hqx)
    have hsq_eq :
        (|c.P x - c.Q x| / Real.sqrt (c.P x + c.Q x)) ^ 2 =
        2 * (c.Q x * ((c.P x / c.Q x - 1) ^ 2 / (2 * (c.P x / c.Q x + 1)))) := by
      rw [div_pow, sq_abs, Real.sq_sqrt (le_of_lt hpos)]
      have hrp1 : c.P x / c.Q x + 1 ≠ 0 := ne_of_gt (add_pos (div_pos hpx hqx) one_pos)
      field_simp [ne_of_gt hqx, ne_of_gt hpos, hrp1]
    rw [hsq_eq]
    nlinarith [hqx]
  rw [h1, h2] at hcs
  unfold chanTV
  have h4 : (∑ x : α, |c.P x - c.Q x|) ^ 2 ≤ 4 * chanKL1 c := by linarith
  nlinarith


/-- Single-edge noisy propagation `edgeStep p q c` (`a_n = (1-p) A_n + p B_n`,
`b_n = q A_n + (1-q) B_n`). -/
def edgeStep {α : Type*} [Fintype α] {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (c : BinChan α) : BinChan α where
  P := childProb p q c.P c.Q .zero
  Q := childProb p q c.P c.Q .one
  P_nonneg := childProb_nonneg hp0 hp1 hq0 hq1 c.P_nonneg c.Q_nonneg .zero
  Q_nonneg := childProb_nonneg hp0 hp1 hq0 hq1 c.P_nonneg c.Q_nonneg .one
  sum_P := sum_childProb p q c.sum_P c.sum_Q .zero
  sum_Q := sum_childProb p q c.sum_P c.sum_Q .one


/-! ### Part II: Rényi `(1 + ε)` Power-Divergence Potential -/

/-- Power-divergence (Rényi-`(1 + ε)`) potential
`Φ_ε(c) = ∑ x, Q(x) * ((P(x) / Q(x))^(1 + ε) - 1)`. -/
noncomputable def renyiPowerPhi {α : Type*} [Fintype α] (ε : ℝ) (c : BinChan α) : ℝ :=
  ∑ x : α, c.Q x * ((c.P x / c.Q x) ^ (1 + ε) - 1)

lemma one_add_renyiPowerPhi_eq {α : Type*} [Fintype α] (ε : ℝ) (c : BinChan α) :
    1 + renyiPowerPhi ε c = ∑ x : α, c.Q x * (c.P x / c.Q x) ^ (1 + ε) := by
  unfold renyiPowerPhi
  have hsub : ∑ x : α, c.Q x * ((c.P x / c.Q x) ^ (1 + ε) - 1) =
      (∑ x : α, c.Q x * (c.P x / c.Q x) ^ (1 + ε)) - ∑ x : α, c.Q x := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hsub, c.sum_Q]
  ring


/-- **4-Line Rényi Monotonicity (`ε * D_KL(P || Q) ≤ log(1 + Φ_ε(c))`):**
Proved without calculus via `Real.log_le_sub_one_of_pos`, yielding nonnegativity and Pinsker! -/
theorem mul_chanKL1_le_log_one_add_renyiPowerPhi {α : Type*} [Fintype α] (ε : ℝ)
    (c : BinChan α) (hP : ∀ x, 0 < c.P x) (hQ : ∀ x, 0 < c.Q x) :
    ε * chanKL1 c ≤ Real.log (1 + renyiPowerPhi ε c) := by
  set A : ℝ := 1 + renyiPowerPhi ε c
  have hA_eq : A = ∑ x : α, c.P x * (c.P x / c.Q x) ^ ε := by
    dsimp [A]
    rw [one_add_renyiPowerPhi_eq]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hr_pos : 0 < c.P x / c.Q x := div_pos (hP x) (hQ x)
    rw [Real.rpow_add hr_pos, Real.rpow_one]
    field_simp [ne_of_gt (hQ x)]
  have hA_pos : 0 < A := by
    rw [hA_eq]
    have hsum_pos : 0 < ∑ x : α, c.P x := by rw [c.sum_P]; norm_num
    have hne : (Finset.univ : Finset α).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hsum_pos
    exact Finset.sum_pos
      (fun x _ => mul_pos (hP x) (Real.rpow_pos_of_pos (div_pos (hP x) (hQ x)) ε)) hne
  have hlog_le : ∑ x : α, c.P x * Real.log ((c.P x / c.Q x) ^ ε / A) ≤ 0 := by
    calc ∑ x : α, c.P x * Real.log ((c.P x / c.Q x) ^ ε / A)
        ≤ ∑ x : α, c.P x * ((c.P x / c.Q x) ^ ε / A - 1) := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (le_of_lt (hP x))
          exact Real.log_le_sub_one_of_pos
            (div_pos (Real.rpow_pos_of_pos (div_pos (hP x) (hQ x)) ε) hA_pos)
      _ = (∑ x : α, c.P x * (c.P x / c.Q x) ^ ε) / A - ∑ x : α, c.P x := by
          rw [Finset.sum_div, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ = A / A - 1 := by rw [← hA_eq, c.sum_P]
      _ = 0 := by rw [div_self (ne_of_gt hA_pos), sub_self]
  have hlog_eq : ∑ x : α, c.P x * Real.log ((c.P x / c.Q x) ^ ε / A) =
      ε * chanKL1 c - Real.log A := by
    have hterm : ∀ x : α, c.P x * Real.log ((c.P x / c.Q x) ^ ε / A) =
        ε * (c.P x * Real.log (c.P x / c.Q x)) - c.P x * Real.log A := by
      intro x
      have hr_pos : 0 < c.P x / c.Q x := div_pos (hP x) (hQ x)
      rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hr_pos ε)) (ne_of_gt hA_pos),
        Real.log_rpow hr_pos]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, c.sum_P, one_mul]
    rfl
  linarith

lemma log_one_add_renyiPowerPhi_le {α : Type*} [Fintype α] (ε : ℝ)
    (c : BinChan α) (hP : ∀ x, 0 < c.P x) (hQ : ∀ x, 0 < c.Q x) :
    Real.log (1 + renyiPowerPhi ε c) ≤ renyiPowerPhi ε c := by
  have h1 : 0 < 1 + renyiPowerPhi ε c := by
    rw [one_add_renyiPowerPhi_eq]
    have hsum_pos : 0 < ∑ x : α, c.Q x := by rw [c.sum_Q]; norm_num
    have hne : (Finset.univ : Finset α).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hsum_pos
    exact Finset.sum_pos
      (fun x _ => mul_pos (hQ x) (Real.rpow_pos_of_pos (div_pos (hP x) (hQ x)) (1 + ε))) hne
  have hlog := Real.log_le_sub_one_of_pos h1
  linarith

lemma mul_chanTV_sq_le_renyiPowerPhi {α : Type*} [Fintype α] {ε : ℝ} (hε : 0 < ε)
    (c : BinChan α) (hP : ∀ x, 0 < c.P x) (hQ : ∀ x, 0 < c.Q x) :
    ε * chanTV c ^ 2 ≤ renyiPowerPhi ε c := by
  have hkl := chanTV_sq_le_chanKL1 c hP hQ
  have h1 := mul_chanKL1_le_log_one_add_renyiPowerPhi ε c hP hQ
  have h2 := log_one_add_renyiPowerPhi_le ε c hP hQ
  nlinarith

lemma renyiPowerPhi_nonneg {α : Type*} [Fintype α] {ε : ℝ} (hε : 0 < ε)
    (c : BinChan α) (hP : ∀ x, 0 < c.P x) (hQ : ∀ x, 0 < c.Q x) :
    0 ≤ renyiPowerPhi ε c :=
  le_trans (by positivity) (mul_chanTV_sq_le_renyiPowerPhi hε c hP hQ)


/-! ### Part III: Survival-Tail PMF, Differentiated Volterra Identity & Exact Bessel Fold -/

/-- Convert a survival tail vector `F : Fin K → ℝ` into its point-mass differences. -/
def tailToPmfK (K : ℕ) (F : Fin K → ℝ) (i : Fin K) : ℝ :=
  F i - if h : i.val + 1 < K then F ⟨i.val + 1, h⟩ else 0


private lemma sum_Ico_diff (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    (∑ n ∈ Finset.Ico a b, (f n - f (n + 1))) = f a - f b := by
  induction b with
  | zero =>
      have ha : a = 0 := by omega
      subst ha; simp
  | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
        rw [Finset.sum_Ico_succ_top hab', ih hab']
        ring

/-- Telescoping sum of `tailToPmfK` above threshold `m` recovers `F m` (or `0` if `m ≥ K`). -/
lemma sum_tailToPmfK_ge (K : ℕ) (F : Fin K → ℝ) (m : ℕ) :
    (∑ j : Fin K, if m ≤ j.val then tailToPmfK K F j else 0) =
      if h : m < K then F ⟨m, h⟩ else 0 := by
  let f : ℕ → ℝ := fun n => if h : n < K then F ⟨n, h⟩ else 0
  have hrew : (∑ j : Fin K, if m ≤ j.val then tailToPmfK K F j else 0) =
      ∑ n ∈ Finset.range K, if m ≤ n then f n - f (n + 1) else 0 := by
    have hcongr : (∑ j : Fin K, if m ≤ j.val then tailToPmfK K F j else 0) =
        ∑ j : Fin K, (fun n => if m ≤ n then f n - f (n + 1) else 0) j.val := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [tailToPmfK, f, j.isLt]
    exact hcongr.trans
      (Fin.sum_univ_eq_sum_range (fun n => if m ≤ n then f n - f (n + 1) else 0) K)
  rw [hrew]
  by_cases h : m < K
  · simp only [h, ↓reduceDIte]
    have hsplit : (∑ n ∈ Finset.range K, if m ≤ n then f n - f (n + 1) else 0) =
        ∑ n ∈ Finset.Ico m K, (f n - f (n + 1)) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hsplit, sum_Ico_diff f m K (le_of_lt h)]
    simp [f, h]
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun n hn => ?_
    have hlt : n < K := Finset.mem_range.mp hn
    have hnot : ¬ (m ≤ n) := by omega
    simp [hnot]


lemma continuous_cuspH (m : ℝ) : Continuous (cuspH m) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_cuspH_t m t).continuousAt

lemma continuous_cuspVolterraDeriv {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (k : ℕ) :
    Continuous (cuspVolterraDeriv k m) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_cuspVolterraDeriv hm0 hm1 k t).continuousAt

lemma cuspVolterraDeriv_one_eq_neg_cuspIntegrand {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (t : ℝ) :
    cuspVolterraDeriv 1 m t = -cuspIntegrand m t := by
  have heq : cuspVolterraDeriv 0 m = cuspH m :=
    funext fun x => (cuspH_eq_cuspVolterra hm0 hm1 x).symm
  have hd1 := hasDerivAt_cuspVolterraDeriv hm0 hm1 0 t
  rw [heq] at hd1
  exact hd1.unique (hasDerivAt_cuspH_t m t)

lemma hasDerivAt_neg_cuspIntegrand_t {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (t : ℝ) :
    HasDerivAt (fun x => -cuspIntegrand m x) (cuspVolterraDeriv 2 m t) t := by
  have heq : (fun x => -cuspIntegrand m x) = cuspVolterraDeriv 1 m :=
    funext fun x => (cuspVolterraDeriv_one_eq_neg_cuspIntegrand hm0 hm1 x).symm
  rw [heq]
  exact hasDerivAt_cuspVolterraDeriv hm0 hm1 1 t

/-- **Exact Differentiated Volterra Identity for `cuspH m`:**
For every `m ∈ [0, 1]` and `t : ℝ`,
`H'(t) + H(t) - m * H(t) - ∫ u in 0..t, H'(u) * H(t - u) = 0`, where `H' u = -cuspIntegrand m u`. -/
theorem cuspH_volterra_deriv {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (t : ℝ) :
    -cuspIntegrand m t + cuspH m t - m * cuspH m t -
      (∫ u in (0 : ℝ)..t, (-cuspIntegrand m u) * cuspH m (t - u)) = 0 := by
  let H : ℝ → ℝ := cuspH m
  let H' : ℝ → ℝ := fun u => -cuspIntegrand m u
  have hH_cont : Continuous H := continuous_cuspH m
  have hH'_cont : Continuous H' := (continuous_cuspIntegrand_u m).neg
  -- Step 1: Differentiate `x ↦ ∫ u in 0..t, H (x - u) * H u` at `x = t`.
  have hF'_cont : Continuous (fun p : ℝ × ℝ => H' (p.1 - p.2) * H p.2) :=
    (hH'_cont.comp (continuous_fst.sub continuous_snd)).mul (hH_cont.comp continuous_snd)
  have hcomp1 : IsCompact (Set.Icc (t - 1) (t + 1) ×ˢ Set.uIcc 0 t) :=
    isCompact_Icc.prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hcomp1.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hG1 : HasDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..t, H (x - u) * H u)
      (∫ u in (0 : ℝ)..t, H' (t - u) * H u) t := by
    have hleib := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := MeasureTheory.volume) (a := 0) (b := t)
      (F := fun x u => H (x - u) * H u)
      (F' := fun x u => H' (x - u) * H u)
      (bound := fun _ => M) (x₀ := t) (s := Metric.ball t 1)
      (Metric.ball_mem_nhds t one_pos)
      (Filter.Eventually.of_forall fun x =>
        ((hH_cont.comp (continuous_const.sub continuous_id)).mul hH_cont).aestronglyMeasurable)
      (((hH_cont.comp (continuous_const.sub continuous_id)).mul hH_cont).intervalIntegrable 0 t)
      (((hH'_cont.comp (continuous_const.sub continuous_id)).mul hH_cont).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u hu x hx => by
        have hxIcc : x ∈ Set.Icc (t - 1) (t + 1) := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
          exact ⟨by linarith, by linarith⟩
        exact hM (x, u) ⟨hxIcc, Set.uIoc_subset_uIcc hu⟩)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun u _ x _ => by
        have hlin : HasDerivAt (fun y : ℝ => y - u) 1 x := (hasDerivAt_id' x).sub_const u
        have hcomp := (hasDerivAt_cuspH_t m (x - u)).comp x hlin
        simpa [H, H', mul_one] using hcomp.mul_const (H u))
    exact hleib.2
  -- Step 2: Differentiate `x ↦ ∫ u in t..x, H 0 * H u` at `x = t`.
  have hG2 : HasDerivAt (fun x : ℝ => ∫ u in t..x, H 0 * H u) (H 0 * H t) t := by
    have hc : Continuous (fun u : ℝ => H 0 * H u) := continuous_const.mul hH_cont
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable t t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  -- Step 3: Differentiate `x ↦ ∫ u in t..x, (H (x - u) - H 0) * H u` at `x = t` (deriv = 0).
  have hG3 : HasDerivAt (fun x : ℝ => ∫ u in t..x, (H (x - u) - H 0) * H u) 0 t := by
    obtain ⟨B0, hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (t - 1) (t + 1)) hH_cont.continuousOn
    obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (-1 : ℝ) 1) hH'_cont.continuousOn
    have hB0_nn : 0 ≤ B0 := le_trans (norm_nonneg _) (hB0 t ⟨by linarith, by linarith⟩)
    have hB1_nn : 0 ≤ B1 := le_trans (norm_nonneg _) (hB1 0 ⟨by norm_num, by norm_num⟩)
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [intervalIntegral.integral_same, sub_zero, smul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    set r : ℝ := min 1 (c / (B1 * B0 + 1))
    have hr_pos : 0 < r := lt_min one_pos (div_pos hc (by positivity))
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_pos] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    have hh1 : |h| < 1 := lt_of_lt_of_le hh (min_le_left _ _)
    have hhc : |h| < c / (B1 * B0 + 1) := lt_of_lt_of_le hh (min_le_right _ _)
    have hnorm : ‖∫ u in t..(t + h), (H (t + h - u) - H 0) * H u‖ ≤
        (B1 * |h| * B0) * |(t + h) - t| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
      have hu' := Set.uIoc_subset_uIcc hu
      have hdist_le : |t + h - u| ≤ |h| := by
        rcases le_total t (t + h) with hle | hle
        · rw [Set.uIcc_of_le hle] at hu'
          rw [abs_of_nonneg (by linarith [hu'.2]), abs_of_nonneg (by linarith)]
          linarith [hu'.1]
        · rw [Set.uIcc_of_ge hle] at hu'
          rw [abs_of_nonpos (by linarith [hu'.1]), abs_of_nonpos (by linarith)]
          linarith [hu'.2]
      have huIcc : u ∈ Set.Icc (t - 1) (t + 1) := by
        have h1 : |u - t| ≤ |h| := by
          rcases le_total t (t + h) with hle | hle
          · rw [Set.uIcc_of_le hle] at hu'
            rw [abs_of_nonneg (by linarith [hu'.1]), abs_of_nonneg (by linarith)]
            linarith [hu'.2]
          · rw [Set.uIcc_of_ge hle] at hu'
            rw [abs_of_nonpos (by linarith [hu'.2]), abs_of_nonpos (by linarith)]
            linarith [hu'.1]
        rw [abs_le] at h1
        exact ⟨by linarith [h1.1, hh1], by linarith [h1.2, hh1]⟩
      have hftc : H (t + h - u) - H 0 = ∫ s in (0 : ℝ)..(t + h - u), H' s :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hasDerivAt_cuspH_t m s) (hH'_cont.intervalIntegrable 0 _)).symm
      have hHdiff : ‖H (t + h - u) - H 0‖ ≤ B1 * |h| := by
        rw [hftc]
        have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t + h - u)
          (f := H') (C := B1) (fun s hs => by
            have hs' := Set.uIoc_subset_uIcc hs
            have hs_abs : |s| ≤ |t + h - u| := by
              rcases le_total 0 (t + h - u) with h0 | h0
              · rw [Set.uIcc_of_le h0] at hs'
                rw [abs_of_nonneg hs'.1, abs_of_nonneg h0]; exact hs'.2
              · rw [Set.uIcc_of_ge h0] at hs'
                rw [abs_of_nonpos hs'.2, abs_of_nonpos h0]; linarith [hs'.1]
            have hs1 : |s| ≤ 1 := le_trans hs_abs (le_trans hdist_le (le_of_lt hh1))
            exact hB1 s (abs_le.mp hs1))
        rw [sub_zero] at hint
        exact hint.trans (mul_le_mul_of_nonneg_left hdist_le hB1_nn)
      rw [norm_mul]
      exact mul_le_mul hHdiff (hB0 u huIcc) (norm_nonneg _) (mul_nonneg hB1_nn (abs_nonneg h))
    rw [show (t + h) - t = h by ring] at hnorm
    have hmul_c : (B1 * |h| * B0) * |h| ≤ c * |h| := by
      have h1 : B1 * B0 * |h| ≤ c := by
        have hpos : (0 : ℝ) < B1 * B0 + 1 := by positivity
        have hlt := (lt_div_iff₀ hpos).mp hhc
        nlinarith [abs_nonneg h]
      have hrew : B1 * |h| * B0 * |h| = (B1 * B0 * |h|) * |h| := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg h)
    simpa [Real.norm_eq_abs] using hnorm.trans hmul_c
  -- Step 4: Combine `G1 + G2 + G3` to differentiate `x ↦ ∫ u in 0..x, H (x - u) * H u`.
  have hG_eq : (fun x : ℝ => ∫ u in (0 : ℝ)..x, H (x - u) * H u) =
      fun x => (∫ u in (0 : ℝ)..t, H (x - u) * H u) +
        (∫ u in t..x, H 0 * H u) + (∫ u in t..x, (H (x - u) - H 0) * H u) := by
    funext x
    have hc_full : Continuous (fun u : ℝ => H (x - u) * H u) :=
      (hH_cont.comp (continuous_const.sub continuous_id)).mul hH_cont
    have hc_c : Continuous (fun u : ℝ => H 0 * H u) := continuous_const.mul hH_cont
    have hc_d : Continuous (fun u : ℝ => (H (x - u) - H 0) * H u) :=
      ((hH_cont.comp (continuous_const.sub continuous_id)).sub continuous_const).mul hH_cont
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hc_full.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
      (hc_full.intervalIntegrable (μ := MeasureTheory.volume) t x)).symm
    have hadd := (intervalIntegral.integral_add
      (hc_c.intervalIntegrable (μ := MeasureTheory.volume) t x)
      (hc_d.intervalIntegrable (μ := MeasureTheory.volume) t x)).symm
    have hcongr : (∫ u in t..x, H (x - u) * H u) =
        ∫ u in t..x, (H 0 * H u + (H (x - u) - H 0) * H u) :=
      intervalIntegral.integral_congr fun u _ => by ring
    linarith
  have hG : HasDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..x, H (x - u) * H u)
      ((∫ u in (0 : ℝ)..t, H' (t - u) * H u) + H 0 * H t) t := by
    have hsum := ((hG1.add hG2).add hG3).congr_deriv (add_zero _)
    exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
      dsimp only [Pi.add_apply]; exact congrFun hG_eq x)
  have hI : HasDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..x, H u) (H t) t :=
    intervalIntegral.integral_hasDerivAt_right (hH_cont.intervalIntegrable 0 t)
      (hH_cont.stronglyMeasurableAtFilter _ _) hH_cont.continuousAt
  have hrhs_deriv : HasDerivAt (fun x : ℝ => H x - m)
      ((∫ u in (0 : ℝ)..t, H' (t - u) * H u) + H 0 * H t - H t) t := by
    have heq : (fun x : ℝ => H x - m) =
        fun x => (∫ u in (0 : ℝ)..x, H (x - u) * H u) - ∫ u in (0 : ℝ)..x, H u :=
      funext fun x => cuspH_volterra hm0 hm1 x
    rw [heq]
    exact hG.sub hI
  have hlhs_deriv : HasDerivAt (fun x : ℝ => H x - m) (H' t) t :=
    (hasDerivAt_cuspH_t m t).sub_const m
  have heq_deriv := hlhs_deriv.unique hrhs_deriv
  have hH0 : H 0 = m := cuspH_zero m
  have hswap : (∫ u in (0 : ℝ)..t, H' (t - u) * H u) =
      ∫ u in (0 : ℝ)..t, H' u * H (t - u) := by
    have hc := intervalIntegral.integral_comp_sub_left
      (fun u => H' u * H (t - u)) t (a := 0) (b := t)
    simpa [sub_self, sub_zero, sub_sub_cancel] using hc
  rw [hH0, hswap] at heq_deriv
  dsimp [H, H'] at heq_deriv
  linarith


/-! ### Part IV.B: First-Principles Existence of the Exact Bessel Fold `(m*, t₀*)` -/

private lemma besselJ1Term_even_odd_nonneg {z : ℝ} (hz0 : 0 ≤ z) (hz12 : z ≤ 12)
    (m : ℕ) (hm : 1 ≤ m) :
    0 ≤ besselJ1Term z (2 * m) + besselJ1Term z (2 * m + 1) := by
  unfold besselJ1Term
  have heven : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
  have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, heven]; norm_num
  rw [heven, hodd]
  have hfac1 : ((2 * m + 1).factorial : ℝ) = ((2 * m + 1 : ℕ) : ℝ) * ((2 * m).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ (2 * m)
  have hfac2 : ((2 * m + 2).factorial : ℝ) =
      ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ (2 * m + 1)
  have h4 : (4 : ℝ) ^ (2 * m + 1) = (4 : ℝ) ^ (2 * m) * 4 := pow_succ 4 (2 * m)
  have hge : z ≤ ((2 * m + 1 : ℕ) : ℝ) * ((2 * m + 2 : ℕ) : ℝ) * 4 := by
    have h1 : (3 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ 2 * m + 1 by omega)
    have h2 : (4 : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ 2 * m + 2 by omega)
    nlinarith
  have hne0 : ((2 * m).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2 * m)
  have hne1 : ((2 * m + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2 * m + 1)
  have hne_a : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne_b : ((2 * m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne4 : (4 : ℝ) ^ (2 * m) ≠ 0 := by positivity
  have hfac_eq :
      1 / (((2 * m).factorial : ℝ) * ((2 * m + 1).factorial : ℝ) * 2 * (4 : ℝ) ^ (2 * m)) *
        z ^ (2 * m) +
      (-1) / (((2 * m + 1).factorial : ℝ) * ((2 * m + 2).factorial : ℝ) * 2 *
        (4 : ℝ) ^ (2 * m + 1)) * z ^ (2 * m + 1) =
      (z ^ (2 * m) / (((2 * m).factorial : ℝ) * ((2 * m + 1).factorial : ℝ) * 2 *
        (4 : ℝ) ^ (2 * m))) *
        (1 - z / (((2 * m + 1 : ℕ) : ℝ) * ((2 * m + 2 : ℕ) : ℝ) * 4)) := by
    rw [hfac2, h4, pow_succ z]
    rw [show (2 * m + 1).factorial = (2 * m + 1) * (2 * m).factorial from
      Nat.factorial_succ (2 * m)]
    push_cast
    field_simp [hne0, hne_a, hne_b, hne4]
    ring
  rw [hfac_eq]
  have h1 : 0 ≤ 1 - z / (((2 * m + 1 : ℕ) : ℝ) * ((2 * m + 2 : ℕ) : ℝ) * 4) := by
    rw [sub_nonneg, div_le_one (by positivity)]; exact hge
  positivity

private lemma besselJ1Term_odd_even_nonpos {z : ℝ} (hz0 : 0 ≤ z) (hz12 : z ≤ 12)
    (m : ℕ) (hm : 1 ≤ m) :
    besselJ1Term z (2 * m + 1) + besselJ1Term z (2 * m + 2) ≤ 0 := by
  unfold besselJ1Term
  have heven : (-1 : ℝ) ^ (2 * m + 2) = 1 := by
    rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]; norm_num
  have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
    rw [pow_succ, show (-1 : ℝ) ^ (2 * m) = 1 by rw [pow_mul]; norm_num]; norm_num
  rw [heven, hodd]
  have hfac2 : ((2 * m + 2).factorial : ℝ) =
      ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ (2 * m + 1)
  have hfac3 : ((2 * m + 3).factorial : ℝ) =
      ((2 * m + 3 : ℕ) : ℝ) * ((2 * m + 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ (2 * m + 2)
  have h4 : (4 : ℝ) ^ (2 * m + 2) = (4 : ℝ) ^ (2 * m + 1) * 4 := pow_succ 4 (2 * m + 1)
  have hge : z ≤ ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 3 : ℕ) : ℝ) * 4 := by
    have h1 : (4 : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ 2 * m + 2 by omega)
    have h2 : (5 : ℝ) ≤ ((2 * m + 3 : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ 2 * m + 3 by omega)
    nlinarith
  have hne1 : ((2 * m + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2 * m + 1)
  have hne_a : ((2 * m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne_b : ((2 * m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne4 : (4 : ℝ) ^ (2 * m + 1) ≠ 0 := by positivity
  have hfac_eq :
      (-1) / (((2 * m + 1).factorial : ℝ) * ((2 * m + 2).factorial : ℝ) * 2 *
        (4 : ℝ) ^ (2 * m + 1)) * z ^ (2 * m + 1) +
      1 / (((2 * m + 2).factorial : ℝ) * ((2 * m + 3).factorial : ℝ) * 2 *
        (4 : ℝ) ^ (2 * m + 2)) * z ^ (2 * m + 2) =
      -(z ^ (2 * m + 1) / (((2 * m + 1).factorial : ℝ) * ((2 * m + 2).factorial : ℝ) * 2 *
        (4 : ℝ) ^ (2 * m + 1))) *
        (1 - z / (((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 3 : ℕ) : ℝ) * 4)) := by
    rw [hfac3, h4, pow_succ z]
    rw [show (2 * m + 2).factorial = (2 * m + 2) * (2 * m + 1).factorial from
      Nat.factorial_succ (2 * m + 1)]
    push_cast
    field_simp [hne1, hne_a, hne_b, hne4]
    ring
  rw [hfac_eq]
  have h1 : 0 ≤ 1 - z / (((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 3 : ℕ) : ℝ) * 4) := by
    rw [sub_nonneg, div_le_one (by positivity)]; exact hge
  have h2 : 0 ≤ z ^ (2 * m + 1) / (((2 * m + 1).factorial : ℝ) *
      ((2 * m + 2).factorial : ℝ) * 2 * (4 : ℝ) ^ (2 * m + 1)) := by positivity
  nlinarith

/-- Lower bound `1 / 2 - z / 16 ≤ besselJ1Sq z` for all `0 ≤ z ≤ 12`. -/
lemma besselJ1Sq_ge_partial2 {z : ℝ} (hz0 : 0 ≤ z) (hz12 : z ≤ 12) :
    1 / 2 - z / 16 ≤ besselJ1Sq z := by
  have hsum := summable_besselJ1Term z
  rw [besselJ1Sq, ← hsum.sum_add_tsum_nat_add 2]
  have hpart : (∑ k ∈ Finset.range 2, besselJ1Term z k) = 1 / 2 - z / 16 := by
    simp [Finset.sum_range_succ, besselJ1Term, Nat.factorial]; ring
  rw [hpart]
  suffices htail : 0 ≤ ∑' k : ℕ, besselJ1Term z (k + 2) by linarith
  have hsum2 : Summable (fun k : ℕ => besselJ1Term z (k + 2)) := (summable_nat_add_iff 2).mpr hsum
  rw [tsum_eq_tsum_pairs hsum2]
  refine tsum_nonneg fun m => ?_
  have h := besselJ1Term_even_odd_nonneg hz0 hz12 (m + 1) (by omega)
  simpa [show 2 * (m + 1) = 2 * m + 2 by omega,
         show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega] using h

/-- Upper bound `besselJ1Sq z ≤ 1 / 2 - z / 16 + z^2 / 384` for all `0 ≤ z ≤ 12`. -/
lemma besselJ1Sq_le_partial3 {z : ℝ} (hz0 : 0 ≤ z) (hz12 : z ≤ 12) :
    besselJ1Sq z ≤ 1 / 2 - z / 16 + z ^ 2 / 384 := by
  have hsum := summable_besselJ1Term z
  rw [besselJ1Sq, ← hsum.sum_add_tsum_nat_add 3]
  have hpart : (∑ k ∈ Finset.range 3, besselJ1Term z k) = 1 / 2 - z / 16 + z ^ 2 / 384 := by
    simp [Finset.sum_range_succ, besselJ1Term, Nat.factorial]; ring
  rw [hpart]
  suffices htail : (∑' k : ℕ, besselJ1Term z (k + 3)) ≤ 0 by linarith
  have hsum3 : Summable (fun k : ℕ => besselJ1Term z (k + 3)) := (summable_nat_add_iff 3).mpr hsum
  rw [tsum_eq_tsum_pairs hsum3]
  have hsum_pair : Summable (fun m : ℕ =>
      besselJ1Term z (2 * m + 3) + besselJ1Term z (2 * m + 1 + 3)) :=
    (hsum3.comp_injective fun a b h => by omega).add (hsum3.comp_injective fun a b h => by omega)
  have hle : ∑' m : ℕ, (besselJ1Term z (2 * m + 3) + besselJ1Term z (2 * m + 1 + 3)) ≤
      ∑' _ : ℕ, (0 : ℝ) := by
    refine hsum_pair.tsum_le_tsum (fun m => ?_) summable_zero
    have h := besselJ1Term_odd_even_nonpos hz0 hz12 (m + 1) (by omega)
    simpa [show 2 * (m + 1) + 1 = 2 * m + 3 by omega,
           show 2 * (m + 1) + 2 = 2 * m + 1 + 3 by omega] using h
  simpa using hle

/-- Strict positivity `0 < besselJ1Sq z` for all `0 ≤ z ≤ 7` (in particular all `x ≤ 2.41`!). -/
lemma besselJ1Sq_pos_of_le_seven {z : ℝ} (hz0 : 0 ≤ z) (hz7 : z ≤ 7) :
    0 < besselJ1Sq z := by
  linarith [besselJ1Sq_ge_partial2 hz0 (by linarith)]

/-- Strict anti-monotonicity of `besselJ0` on `[0, 2.41]`: since
`J₀'(x) = -x * besselJ1Sq (x ^ 2) < 0` on `(0, 2.41)`, `j_{0,1}` is the unique zero on
`[0, 2.41]`. -/
lemma besselJ0_strictAntiOn_Icc_241 :
    StrictAntiOn besselJ0 (Set.Icc (0 : ℝ) (241 / 100)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (0 : ℝ) (241 / 100)) ?_ ?_
  · exact (continuous_besselJ0Sq.comp (continuous_pow 2)).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_besselJ0 x).deriv]
    unfold besselJ1
    have hz0 : 0 ≤ x ^ 2 := sq_nonneg x
    have hz7 : x ^ 2 ≤ 7 := by nlinarith [hx.1, hx.2]
    have hj1 := besselJ1Sq_pos_of_le_seven hz0 hz7
    nlinarith [hx.1]

/-- Lower bound by the `4`-term partial sum (`k = 0..3`) for `0 ≤ z ≤ 12`. -/
lemma besselJ1Sq_ge_partial4 {z : ℝ} (hz0 : 0 ≤ z) (hz12 : z ≤ 12) :
    (∑ k ∈ Finset.range 4, besselJ1Term z k) ≤ besselJ1Sq z := by
  have hsum := summable_besselJ1Term z
  rw [besselJ1Sq, ← hsum.sum_add_tsum_nat_add 4]
  suffices htail : 0 ≤ ∑' k : ℕ, besselJ1Term z (k + 4) by linarith
  have hsum4 : Summable (fun k : ℕ => besselJ1Term z (k + 4)) := (summable_nat_add_iff 4).mpr hsum
  rw [tsum_eq_tsum_pairs hsum4]
  refine tsum_nonneg fun m => ?_
  have h := besselJ1Term_even_odd_nonneg hz0 hz12 (m + 2) (by omega)
  simpa [show 2 * (m + 2) = 2 * m + 4 by omega,
         show 2 * (m + 2) + 1 = 2 * m + 1 + 4 by omega] using h

/-- Upper bound by the `5`-term partial sum (`k = 0..4`) for `0 ≤ z ≤ 12`. -/
lemma besselJ1Sq_le_partial5 {z : ℝ} (hz0 : 0 ≤ z) (hz12 : z ≤ 12) :
    besselJ1Sq z ≤ ∑ k ∈ Finset.range 5, besselJ1Term z k := by
  have hsum := summable_besselJ1Term z
  rw [besselJ1Sq, ← hsum.sum_add_tsum_nat_add 5]
  suffices htail : (∑' k : ℕ, besselJ1Term z (k + 5)) ≤ 0 by linarith
  have hsum5 : Summable (fun k : ℕ => besselJ1Term z (k + 5)) := (summable_nat_add_iff 5).mpr hsum
  rw [tsum_eq_tsum_pairs hsum5]
  have hsum_pair : Summable (fun m : ℕ =>
      besselJ1Term z (2 * m + 5) + besselJ1Term z (2 * m + 1 + 5)) :=
    (hsum5.comp_injective fun a b h => by omega).add (hsum5.comp_injective fun a b h => by omega)
  have hle : ∑' m : ℕ, (besselJ1Term z (2 * m + 5) + besselJ1Term z (2 * m + 1 + 5)) ≤
      ∑' _ : ℕ, (0 : ℝ) := by
    refine hsum_pair.tsum_le_tsum (fun m => ?_) summable_zero
    have h := besselJ1Term_odd_even_nonpos hz0 hz12 (m + 2) (by omega)
    simpa [show 2 * (m + 2) + 1 = 2 * m + 5 by omega,
           show 2 * (m + 2) + 2 = 2 * m + 1 + 5 by omega] using h
  simpa using hle

private lemma besselJ1Sq_partial4_nonneg {z : ℝ} (hz8 : z ≤ 8) :
    0 ≤ ∑ k ∈ Finset.range 4, besselJ1Term z k := by
  have heq : (∑ k ∈ Finset.range 4, besselJ1Term z k) =
      (1 / 2 - z / 16) + z ^ 2 * (48 - z) / 18432 := by
    simp [Finset.sum_range_succ, besselJ1Term, Nat.factorial]; ring
  rw [heq]
  have h1 : 0 ≤ 1 / 2 - z / 16 := by linarith
  have h2 : 0 ≤ z ^ 2 * (48 - z) / 18432 :=
    div_nonneg (mul_nonneg (sq_nonneg z) (by linarith)) (by norm_num)
  linarith

/-- Elementary degree-5 Taylor upper bound for `exp x` on `[0, 5/2]`:
`exp x ≤ 1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/60`. -/
private lemma exp_le_poly5 {x : ℝ} (hx0 : 0 ≤ x) (hx52 : x ≤ 5 / 2) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 60 := by
  let P : ℝ → ℝ := fun t => 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 60
  let g : ℝ → ℝ := fun t => P t * Real.exp (-t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (t ^ 4 * (5 - 2 * t) / 120 * Real.exp (-t)) t := by
    intro t
    have hP : HasDerivAt P (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 12) t := by
      have h0 := hasDerivAt_const t (1 : ℝ)
      have h1 := hasDerivAt_id' t
      have h2 := (hasDerivAt_pow_id 2 t).div_const 2
      have h3 := (hasDerivAt_pow_id 3 t).div_const 6
      have h4 := (hasDerivAt_pow_id 4 t).div_const 24
      have h5 := (hasDerivAt_pow_id 5 t).div_const 60
      exact (((((h0.add h1).add h2).add h3).add h4).add h5).congr_deriv (by ring)
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using ((hasDerivAt_id' t).neg).exp
    exact (hP.mul hexp).congr_deriv (by dsimp [P]; ring)
  have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) (5 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (5 / 2))
      (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    rw [interior_Icc] at ht
    rw [(hg_deriv t).deriv]
    exact mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg ht.1.le 4) (by linarith [ht.2]))
      (by norm_num)) (Real.exp_pos (-t)).le
  have h1le : 1 ≤ P x * Real.exp (-x) := by
    have h0 : g 0 = 1 := by simp [g, P]
    rw [← h0]
    exact hg_mono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx52⟩ hx0
  have hmul := mul_le_mul_of_nonneg_right h1le (Real.exp_pos x).le
  have hexp_cancel : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [one_mul, mul_assoc, hexp_cancel, mul_one] at hmul
  exact hmul

private lemma continuous_sum_range {N : ℕ} {f : ℕ → ℝ → ℝ}
    (hf : ∀ k, Continuous (f k)) : Continuous (fun u : ℝ => ∑ k ∈ Finset.range N, f k u) := by
  induction N with
  | zero => simpa using continuous_const
  | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (hf N)

private lemma integral_sum_range {N : ℕ} {f : ℕ → ℝ → ℝ} (hf : ∀ k, Continuous (f k)) (t : ℝ) :
    (∫ u in (0 : ℝ)..t, ∑ k ∈ Finset.range N, f k u) =
      ∑ k ∈ Finset.range N, ∫ u in (0 : ℝ)..t, f k u := by
  induction N with
  | zero => simp
  | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      rw [intervalIntegral.integral_add
        ((continuous_sum_range hf).intervalIntegrable 0 t)
        ((hf N).intervalIntegrable 0 t), ih]

/-- Exact integration of a product of two finite power-series polynomials on `[0, t]`. -/
private lemma integral_sum_mul_sum_pow (a b : ℕ → ℝ) (N₁ N₂ : ℕ) (t : ℝ) :
    (∫ u in (0 : ℝ)..t,
      (∑ k ∈ Finset.range N₁, a k * u ^ k) * (∑ j ∈ Finset.range N₂, b j * u ^ (2 * j))) =
    ∑ k ∈ Finset.range N₁, ∑ j ∈ Finset.range N₂,
      a k * b j * (t ^ (k + 2 * j + 1) / ((k + 2 * j + 1 : ℕ) : ℝ)) := by
  have hrew : ∀ u : ℝ,
      (∑ k ∈ Finset.range N₁, a k * u ^ k) * (∑ j ∈ Finset.range N₂, b j * u ^ (2 * j)) =
      ∑ k ∈ Finset.range N₁, ∑ j ∈ Finset.range N₂, (a k * b j) * u ^ (k + 2 * j) := by
    intro u
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]; ring
  simp_rw [hrew]
  rw [integral_sum_range (f := fun k u => ∑ j ∈ Finset.range N₂, a k * b j * u ^ (k + 2 * j))
    fun k => continuous_sum_range fun j => continuous_const.mul (continuous_pow (k + 2 * j))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_sum_range (f := fun j u => a k * b j * u ^ (k + 2 * j))
    fun j => continuous_const.mul (continuous_pow (k + 2 * j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun s : ℝ => s ^ (k + 2 * j + 1) / ((k + 2 * j + 1 : ℕ) : ℝ))
        (x ^ (k + 2 * j)) x := fun x _ => by
    refine ((hasDerivAt_pow_id (k + 2 * j + 1) x).div_const _).congr_deriv ?_
    have hne : ((k + 2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.add_sub_cancel]; field_simp [hne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_pow _).intervalIntegrable 0 t),
    zero_pow (Nat.succ_ne_zero _), zero_div, sub_zero]

private lemma cuspH_39_59_pos : 0 < cuspH (39 / 59 : ℝ) (94 / 37 : ℝ) := by
  unfold cuspH
  set m : ℝ := 39 / 59
  set c : ℝ := 2 * m - 1
  set a : ℝ := 4 * m * (1 - m)
  set t : ℝ := 94 / 37
  let ec : ℕ → ℝ := fun k => (if k = 5 then 2 else 1) * c ^ k / (k.factorial : ℝ)
  let jc : ℕ → ℝ := fun j =>
    (-1 : ℝ) ^ j / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ) * 2 * (4 : ℝ) ^ j) * a ^ j
  have hmono : (∫ u in (0 : ℝ)..t, cuspIntegrand m u) ≤
      (2 * m * (1 - m)) * ∫ u in (0 : ℝ)..t,
        (∑ k ∈ Finset.range 6, ec k * u ^ k) * (∑ j ∈ Finset.range 5, jc j * u ^ (2 * j)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by dsimp [t]; norm_num)
      ((continuous_cuspIntegrand_u m).intervalIntegrable 0 t)
      ((continuous_const.mul ((continuous_sum_range fun k =>
        continuous_const.mul (continuous_pow k)).mul
        (continuous_sum_range fun j =>
          continuous_const.mul (continuous_pow (2 * j))))).intervalIntegrable 0 t) fun u hu => ?_
    unfold cuspIntegrand
    have hcu0 : 0 ≤ c * u := mul_nonneg (by dsimp [c, m]; norm_num) hu.1
    have hcu52 : c * u ≤ 5 / 2 :=
      (mul_le_mul_of_nonneg_left hu.2 (by dsimp [c, m]; norm_num)).trans
        (by dsimp [c, m, t]; norm_num)
    have hexp_le : Real.exp (-(1 - 2 * m) * u) ≤ ∑ k ∈ Finset.range 6, ec k * u ^ k := by
      rw [show -(1 - 2 * m) * u = c * u by dsimp [c]; ring]
      have h1 := exp_le_poly5 hcu0 hcu52
      have hsum : (∑ k ∈ Finset.range 6, ec k * u ^ k) =
          1 + c * u + (c * u) ^ 2 / 2 + (c * u) ^ 3 / 6 + (c * u) ^ 4 / 24 +
            (c * u) ^ 5 / 60 := by
        simp [Finset.sum_range_succ, ec, Nat.factorial]; ring
      exact h1.trans_eq hsum.symm
    have hz0 : 0 ≤ a * u ^ 2 := mul_nonneg (by dsimp [a, m]; norm_num) (sq_nonneg u)
    have hz7 : a * u ^ 2 ≤ 7 := by
      have hu2 : u ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hu.1 hu.2 2
      have hat : a * t ^ 2 ≤ 7 := by dsimp [a, m, t]; norm_num
      exact (mul_le_mul_of_nonneg_left hu2 (by dsimp [a, m]; norm_num)).trans hat
    have hj1_pos : 0 ≤ besselJ1Sq (a * u ^ 2) := (besselJ1Sq_pos_of_le_seven hz0 hz7).le
    have hj1_le : besselJ1Sq (a * u ^ 2) ≤ ∑ j ∈ Finset.range 5, jc j * u ^ (2 * j) := by
      have h1 := besselJ1Sq_le_partial5 hz0 (by linarith)
      have hsum : (∑ j ∈ Finset.range 5, besselJ1Term (a * u ^ 2) j) =
          ∑ j ∈ Finset.range 5, jc j * u ^ (2 * j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [besselJ1Term, jc]
        rw [mul_pow, ← pow_mul]; ring
      exact h1.trans_eq hsum
    have hexp_sum_nn : 0 ≤ ∑ k ∈ Finset.range 6, ec k * u ^ k :=
      le_trans (Real.exp_pos _).le hexp_le
    have hmul := mul_le_mul hexp_le hj1_le hj1_pos hexp_sum_nn
    have hrew : 4 * m * (1 - m) * u ^ 2 = a * u ^ 2 := rfl
    rw [hrew]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmul
      (show (0 : ℝ) ≤ 2 * m * (1 - m) by dsimp [m]; norm_num)
  rw [integral_sum_mul_sum_pow] at hmono
  have hval : (2 * m * (1 - m)) *
      (∑ k ∈ Finset.range 6, ∑ j ∈ Finset.range 5,
        ec k * jc j * (t ^ (k + 2 * j + 1) / ((k + 2 * j + 1 : ℕ) : ℝ))) < m := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, ec, jc, m, c, a, t, Nat.factorial]
    norm_num
  exact sub_pos.mpr (lt_of_le_of_lt hmono hval)

private lemma cuspH_133_200_neg : cuspH (133 / 200 : ℝ) (28 / 11 : ℝ) < 0 := by
  unfold cuspH
  set m : ℝ := 133 / 200
  set c : ℝ := 2 * m - 1
  set a : ℝ := 4 * m * (1 - m)
  set t : ℝ := 28 / 11
  let ec : ℕ → ℝ := fun k => c ^ k / (k.factorial : ℝ)
  let jc : ℕ → ℝ := fun j =>
    (-1 : ℝ) ^ j / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ) * 2 * (4 : ℝ) ^ j) * a ^ j
  have hmono : (2 * m * (1 - m)) * (∫ u in (0 : ℝ)..t,
        (∑ k ∈ Finset.range 5, ec k * u ^ k) * (∑ j ∈ Finset.range 4, jc j * u ^ (2 * j))) ≤
      ∫ u in (0 : ℝ)..t, cuspIntegrand m u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by dsimp [t]; norm_num)
      ((continuous_const.mul ((continuous_sum_range fun k =>
        continuous_const.mul (continuous_pow k)).mul
        (continuous_sum_range fun j =>
          continuous_const.mul (continuous_pow (2 * j))))).intervalIntegrable 0 t)
      ((continuous_cuspIntegrand_u m).intervalIntegrable 0 t) fun u hu => ?_
    unfold cuspIntegrand
    have hcu0 : 0 ≤ c * u := mul_nonneg (by dsimp [c, m]; norm_num) hu.1
    have hexp_ge : (∑ k ∈ Finset.range 5, ec k * u ^ k) ≤ Real.exp (-(1 - 2 * m) * u) := by
      rw [show -(1 - 2 * m) * u = c * u by dsimp [c]; ring]
      have h1 := Real.sum_le_exp_of_nonneg hcu0 5
      have hsum : (∑ k ∈ Finset.range 5, (c * u) ^ k / (k.factorial : ℝ)) =
          ∑ k ∈ Finset.range 5, ec k * u ^ k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [ec]; rw [mul_pow]; ring
      exact hsum.symm.trans_le h1
    have hz0 : 0 ≤ a * u ^ 2 := mul_nonneg (by dsimp [a, m]; norm_num) (sq_nonneg u)
    have hz8 : a * u ^ 2 ≤ 8 := by
      have hu2 : u ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hu.1 hu.2 2
      have hat : a * t ^ 2 ≤ 8 := by dsimp [a, m, t]; norm_num
      exact (mul_le_mul_of_nonneg_left hu2 (by dsimp [a, m]; norm_num)).trans hat
    have hsum_j : (∑ j ∈ Finset.range 4, besselJ1Term (a * u ^ 2) j) =
        ∑ j ∈ Finset.range 4, jc j * u ^ (2 * j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [besselJ1Term, jc]; rw [mul_pow, ← pow_mul]; ring
    have hj1_nn : 0 ≤ ∑ j ∈ Finset.range 4, jc j * u ^ (2 * j) := by
      rw [← hsum_j]; exact besselJ1Sq_partial4_nonneg hz8
    have hj1_ge : (∑ j ∈ Finset.range 4, jc j * u ^ (2 * j)) ≤ besselJ1Sq (a * u ^ 2) := by
      rw [← hsum_j]; exact besselJ1Sq_ge_partial4 hz0 (by linarith)
    have hmul := mul_le_mul hexp_ge hj1_ge hj1_nn (Real.exp_pos _).le
    have hrew : 4 * m * (1 - m) * u ^ 2 = a * u ^ 2 := rfl
    rw [hrew]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmul
      (show (0 : ℝ) ≤ 2 * m * (1 - m) by dsimp [m]; norm_num)
  rw [integral_sum_mul_sum_pow] at hmono
  have hval : m < (2 * m * (1 - m)) *
      (∑ k ∈ Finset.range 5, ∑ j ∈ Finset.range 4,
        ec k * jc j * (t ^ (k + 2 * j + 1) / ((k + 2 * j + 1 : ℕ) : ℝ))) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, ec, jc, m, c, a, t, Nat.factorial]
    norm_num
  exact sub_neg.mpr (lt_of_lt_of_le hval hmono)

private lemma continuous_cuspIntegrand_pair :
    Continuous (fun p : ℝ × ℝ => cuspIntegrand p.1 p.2) := by
  unfold cuspIntegrand
  have h1 : Continuous (fun p : ℝ × ℝ => 2 * p.1 * (1 - p.1) *
      Real.exp (-(1 - 2 * p.1) * p.2)) :=
    ((continuous_const.mul continuous_fst).mul (continuous_const.sub continuous_fst)).mul
      (Real.continuous_exp.comp
        (((continuous_const.sub (continuous_const.mul continuous_fst)).neg).mul continuous_snd))
  have h2 : Continuous (fun p : ℝ × ℝ => besselJ1Sq (4 * p.1 * (1 - p.1) * p.2 ^ 2)) :=
    continuous_besselJ1Sq.comp
      (((continuous_const.mul continuous_fst).mul (continuous_const.sub continuous_fst)).mul
        (continuous_snd.pow 2))
  exact h1.mul h2

private lemma continuousOn_cuspH_fold {j01 : ℝ}
    (hj_mem : j01 ∈ Set.Ioo (240 / 100 : ℝ) (241 / 100)) :
    ContinuousOn (fun m : ℝ => cuspH m (j01 / (2 * Real.sqrt (m * (1 - m)))))
      (Set.Icc (1 / 2 : ℝ) (4 / 5)) := by
  let tOfM : ℝ → ℝ := fun m => j01 / (2 * Real.sqrt (m * (1 - m)))
  have htOfM_cont : ContinuousOn tOfM (Set.Icc (1 / 2 : ℝ) (4 / 5)) := by
    refine continuousOn_const.div ?_ fun m hm => ?_
    · exact continuousOn_const.mul
        ((continuous_id.mul (continuous_const.sub continuous_id)).sqrt).continuousOn
    · have hprod : 0 < m * (1 - m) := by nlinarith [hm.1, hm.2]
      exact mul_ne_zero (show (2 : ℝ) ≠ 0 by norm_num) (ne_of_gt (Real.sqrt_pos.mpr hprod))
  have hcomp : IsCompact (Set.Icc (1 / 2 : ℝ) (4 / 5) ×ˢ Set.Icc (0 : ℝ) 4) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn continuous_cuspIntegrand_pair.continuousOn
  have hC_nn : 0 ≤ C := le_trans (norm_nonneg _) (hC (1 / 2, 0)
    ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩)
  have htOfM_bounds : ∀ m ∈ Set.Icc (1 / 2 : ℝ) (4 / 5), tOfM m ∈ Set.Icc (0 : ℝ) 4 := by
    intro m hm
    have hprod_ge : (4 / 25 : ℝ) ≤ m * (1 - m) := by nlinarith [hm.1, hm.2]
    have hsq_ge : (2 / 5 : ℝ) ≤ Real.sqrt (m * (1 - m)) := by
      rw [show (2 / 5 : ℝ) = Real.sqrt (4 / 25) by
        rw [show (4 / 25 : ℝ) = (2 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hprod_ge
    refine ⟨div_nonneg (by linarith [hj_mem.1]) (by positivity), ?_⟩
    dsimp [tOfM]
    rw [div_le_iff₀ (by positivity)]
    linarith [hj_mem.2]
  intro m hm
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hc_m : ContinuousAt (fun x : ℝ => cuspH x (tOfM m)) m :=
    (hasDerivAt_cuspH_m m (tOfM m)).continuousAt
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hc_m (ε / 2) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.continuousWithinAt_iff.mp (htOfM_cont m hm) (ε / (2 * (C + 1))) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun x hx hdist => ?_⟩
  have h1 : |cuspH x (tOfM m) - cuspH m (tOfM m)| < ε / 2 := by
    simpa [Real.dist_eq] using hδ₁ (lt_of_lt_of_le hdist (min_le_left _ _))
  have h2 : |tOfM x - tOfM m| < ε / (2 * (C + 1)) := by
    simpa [Real.dist_eq] using hδ₂ hx (lt_of_lt_of_le hdist (min_le_right _ _))
  have hsub : cuspH x (tOfM x) - cuspH x (tOfM m) =
      -(∫ u in (tOfM m)..(tOfM x), cuspIntegrand x u) := by
    unfold cuspH
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((continuous_cuspIntegrand_u x).intervalIntegrable (μ := MeasureTheory.volume) 0 (tOfM m))
      ((continuous_cuspIntegrand_u x).intervalIntegrable (μ := MeasureTheory.volume)
        (tOfM m) (tOfM x))
    linarith
  have hnorm : |cuspH x (tOfM x) - cuspH x (tOfM m)| ≤ C * |tOfM x - tOfM m| := by
    rw [hsub, abs_neg]
    have hnt := intervalIntegral.norm_integral_le_of_norm_le_const (C := C)
      (a := tOfM m) (b := tOfM x) (f := cuspIntegrand x) fun u hu => by
        have hu' := Set.uIcc_subset_Icc (htOfM_bounds m hm) (htOfM_bounds x hx)
          (Set.uIoc_subset_uIcc hu)
        exact hC (x, u) ⟨hx, hu'⟩
    simpa [Real.norm_eq_abs] using hnt
  have h3 : C * |tOfM x - tOfM m| < ε / 2 := by
    have hlt := (lt_div_iff₀ (show (0 : ℝ) < 2 * (C + 1) by positivity)).mp h2
    nlinarith [abs_nonneg (tOfM x - tOfM m)]
  rw [Real.dist_eq]
  have htri : |cuspH x (tOfM x) - cuspH m (tOfM m)| ≤
      |cuspH x (tOfM x) - cuspH x (tOfM m)| + |cuspH x (tOfM m) - cuspH m (tOfM m)| := by
    simpa using abs_add_le (cuspH x (tOfM x) - cuspH x (tOfM m))
      (cuspH x (tOfM m) - cuspH m (tOfM m))
  linarith

private lemma hasDerivAt_sqrt_pos {y : ℝ} (hy : 0 < y) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt y)) y := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcont : Filter.Tendsto (fun h : ℝ => (Real.sqrt (y + h) + Real.sqrt y)⁻¹)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds ((Real.sqrt (y + 0) + Real.sqrt y)⁻¹)) := by
    have hden_ne : Real.sqrt (y + 0) + Real.sqrt y ≠ 0 := by
      rw [add_zero]; exact ne_of_gt (by positivity)
    exact ((((continuous_const.add continuous_id).sqrt.add continuous_const).continuousAt.inv₀
      hden_ne).tendsto).mono_left nhdsWithin_le_nhds
  rw [add_zero, show Real.sqrt y + Real.sqrt y = 2 * Real.sqrt y by ring, ← one_div] at hcont
  refine hcont.congr' ?_
  have hball : Metric.ball (0 : ℝ) y ∈ nhds (0 : ℝ) := Metric.ball_mem_nhds 0 hy
  filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with h hh hne
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hh
  have hyh : 0 < y + h := by linarith
  have hden_pos : 0 < Real.sqrt (y + h) + Real.sqrt y := by positivity
  rw [smul_eq_mul, inv_eq_one_div, inv_mul_eq_div, div_eq_div_iff hden_pos.ne' hne]
  have hdiff : (Real.sqrt (y + h) - Real.sqrt y) * (Real.sqrt (y + h) + Real.sqrt y) = h := by
    nlinarith [Real.sq_sqrt hyh.le, Real.sq_sqrt hy.le]
  linarith

/-- Continuity and strict anti-monotonicity of the fold profile
`m ↦ cuspH m (j01 / (2 * √(m * (1 - m))))` on `[1/2, 4/5]` whenever `j01 ∈ (2.40, 2.41)` is a
zero of `besselJ0`. In particular, any zero `mStar ∈ [1/2, 4/5]` is unique. -/
lemma strictAntiOn_cuspH_fold {j01 : ℝ}
    (hj_mem : j01 ∈ Set.Ioo (240 / 100 : ℝ) (241 / 100)) (hj_zero : besselJ0 j01 = 0) :
    StrictAntiOn (fun m : ℝ => cuspH m (j01 / (2 * Real.sqrt (m * (1 - m)))))
      (Set.Icc (1 / 2 : ℝ) (4 / 5)) := by
  let tOfM : ℝ → ℝ := fun m => j01 / (2 * Real.sqrt (m * (1 - m)))
  let φ : ℝ → ℝ := fun m => cuspH m (tOfM m)
  have hφ_cont : ContinuousOn φ (Set.Icc (1 / 2 : ℝ) (4 / 5)) := continuousOn_cuspH_fold hj_mem
  refine strictAntiOn_of_deriv_neg (convex_Icc (1 / 2 : ℝ) (4 / 5)) hφ_cont fun m hm => ?_
  rw [interior_Icc] at hm
  have hm0 : 0 < m := by linarith [hm.1]
  have hm1 : 0 < 1 - m := by linarith [hm.2]
  have hprod : 0 < m * (1 - m) := mul_pos hm0 hm1
  have hsq : 0 < Real.sqrt (m * (1 - m)) := Real.sqrt_pos.mpr hprod
  set t' : ℝ := j01 * (2 * m - 1) / (4 * (m * (1 - m)) * Real.sqrt (m * (1 - m)))
  have ht'_pos : 0 < t' := by
    have : 0 < j01 := by linarith [hj_mem.1]
    have : 0 < 2 * m - 1 := by linarith [hm.1]
    dsimp [t']; positivity
  have hd_t : HasDerivAt tOfM t' m := by
    have hd_prod : HasDerivAt (fun x : ℝ => x * (1 - x)) (1 - 2 * m) m :=
      ((hasDerivAt_id' m).mul ((hasDerivAt_id' m).const_sub 1)).congr_deriv (by ring)
    have hd_sqrt : HasDerivAt (fun x : ℝ => Real.sqrt (x * (1 - x)))
        ((1 / (2 * Real.sqrt (m * (1 - m)))) * (1 - 2 * m)) m :=
      (hasDerivAt_sqrt_pos hprod).comp m hd_prod
    have hd_den : HasDerivAt (fun x : ℝ => 2 * Real.sqrt (x * (1 - x)))
        (2 * ((1 / (2 * Real.sqrt (m * (1 - m)))) * (1 - 2 * m))) m :=
      hd_sqrt.const_mul 2
    refine ((hasDerivAt_const m j01).div hd_den (by positivity)).congr_deriv ?_
    have hsq2 : Real.sqrt (m * (1 - m)) ^ 2 = m * (1 - m) := Real.sq_sqrt hprod.le
    dsimp [t']
    field_simp [hprod.ne', hsq.ne']
    rw [hsq2]; ring
  -- `∂_m H_m(m, tOfM m) = 0` identically because `besselJ0 j01 = 0`:
  have hd_Hm : HasDerivAt (fun x : ℝ => cuspH x (tOfM m)) 0 m := by
    refine (hasDerivAt_cuspH_m m (tOfM m)).congr_deriv ?_
    have harg : 4 * m * (1 - m) * (tOfM m) ^ 2 = j01 ^ 2 := by
      dsimp [tOfM]
      rw [div_pow, mul_pow, Real.sq_sqrt hprod.le]
      field_simp [hprod.ne']; ring
    rw [harg]
    change Real.exp (-(1 - 2 * m) * tOfM m) * besselJ0 j01 = 0
    rw [hj_zero, mul_zero]
  -- 2D chain-rule remainder for `x ↦ cuspH x (tOfM x) - cuspH x (tOfM m)`:
  have hd_Ht : HasDerivAt (fun x : ℝ => cuspH x (tOfM x) - cuspH x (tOfM m))
      (-cuspIntegrand m (tOfM m) * t') m := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    set I₀ : ℝ := cuspIntegrand m (tOfM m)
    have hI₀_pos : 0 < I₀ := by
      dsimp [I₀]; unfold cuspIntegrand
      have harg : 4 * m * (1 - m) * (tOfM m) ^ 2 = j01 ^ 2 := by
        dsimp [tOfM]
        rw [div_pow, mul_pow, Real.sq_sqrt hprod.le]
        field_simp [hprod.ne']; ring
      rw [harg]
      have hz0 : 0 ≤ j01 ^ 2 := sq_nonneg j01
      have hz7 : j01 ^ 2 ≤ 7 := by
        have h1 : j01 ^ 2 ≤ (241 / 100 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by linarith [hj_mem.1]) hj_mem.2.le 2
        linarith [show (241 / 100 : ℝ) ^ 2 ≤ 7 by norm_num]
      have hj1 := besselJ1Sq_pos_of_le_seven hz0 hz7
      have hexp := Real.exp_pos (-(1 - 2 * m) * tOfM m)
      positivity
    have hdt_o := (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO_nhds_zero.mp hd_t))
      (show (0 : ℝ) < c / (2 * I₀) by positivity)
    have hdt_lin := (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO_nhds_zero.mp hd_t))
      (show (0 : ℝ) < 1 by norm_num)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      (continuous_cuspIntegrand_pair.continuousAt (x := (m, tOfM m)))
      (c / (2 * (t' + 1))) (by positivity)
    have hh_small : ∀ᶠ h in nhds (0 : ℝ), |h| < δ := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with h hh
      simpa [Metric.mem_ball, Real.dist_eq] using hh
    have ht_small : ∀ᶠ h in nhds (0 : ℝ), |tOfM (m + h) - tOfM m| < δ := by
      have hcont_t : ContinuousAt (fun h : ℝ => tOfM (m + h)) 0 :=
        (by simpa [add_zero] using hd_t.continuousAt : ContinuousAt tOfM (m + 0)).comp
          (continuous_const.add continuous_id).continuousAt
      have hmem := hcont_t.preimage_mem_nhds
        (by simpa [add_zero] using Metric.ball_mem_nhds (tOfM m) hδ_pos :
          Metric.ball (tOfM m) δ ∈ nhds (tOfM (m + 0)))
      filter_upwards [hmem] with h hh
      simpa [Metric.mem_ball, Real.dist_eq] using hh
    filter_upwards [hdt_o, hdt_lin, hh_small, ht_small] with h hho hhl hhs hts
    have hsub : cuspH (m + h) (tOfM (m + h)) - cuspH (m + h) (tOfM m) =
        -(∫ u in (tOfM m)..(tOfM (m + h)), cuspIntegrand (m + h) u) := by
      unfold cuspH
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((continuous_cuspIntegrand_u (m + h)).intervalIntegrable (μ := MeasureTheory.volume)
          0 (tOfM m))
        ((continuous_cuspIntegrand_u (m + h)).intervalIntegrable (μ := MeasureTheory.volume)
          (tOfM m) (tOfM (m + h)))
      linarith
    have hsplit : (cuspH (m + h) (tOfM (m + h)) - cuspH (m + h) (tOfM m) -
          (cuspH m (tOfM m) - cuspH m (tOfM m)) - h • (-I₀ * t')) =
        -(∫ u in (tOfM m)..(tOfM (m + h)), (cuspIntegrand (m + h) u - I₀)) -
        I₀ * (tOfM (m + h) - tOfM m - h * t') := by
      rw [hsub, sub_self, sub_zero, smul_eq_mul,
        intervalIntegral.integral_sub
          ((continuous_cuspIntegrand_u (m + h)).intervalIntegrable _ _)
          intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hsplit]
    have hint_bd : ‖∫ u in (tOfM m)..(tOfM (m + h)), (cuspIntegrand (m + h) u - I₀)‖ ≤
        (c / (2 * (t' + 1))) * |tOfM (m + h) - tOfM m| := by
      have hnt := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := c / (2 * (t' + 1))) (a := tOfM m) (b := tOfM (m + h))
        (f := fun u => cuspIntegrand (m + h) u - I₀) fun u hu => by
          have hu_dist : |u - tOfM m| < δ := by
            have hu' := Set.uIoc_subset_uIcc hu
            rw [Set.mem_uIcc] at hu'
            rcases hu' with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [abs_of_nonneg (by linarith)]
              exact lt_of_le_of_lt (by linarith) (lt_of_le_of_lt (le_abs_self _) hts)
            · rw [abs_of_nonpos (by linarith)]
              have : -(tOfM (m + h) - tOfM m) ≤ |tOfM (m + h) - tOfM m| := neg_le_abs _
              linarith
          have hp_dist : dist (m + h, u) (m, tOfM m) < δ := by
            rw [Prod.dist_eq, max_lt_iff]
            exact ⟨by simpa [Real.dist_eq] using hhs, by simpa [Real.dist_eq] using hu_dist⟩
          have hval := hδ hp_dist
          simpa [Real.dist_eq, Real.norm_eq_abs, I₀] using hval.le
      simpa [abs_sub_comm] using hnt
    have hdt_abs : |tOfM (m + h) - tOfM m| ≤ (t' + 1) * |h| := by
      simp only [Real.norm_eq_abs, smul_eq_mul] at hhl
      have htri : |tOfM (m + h) - tOfM m| ≤ |tOfM (m + h) - tOfM m - h * t'| + |h * t'| := by
        simpa using abs_add_le (tOfM (m + h) - tOfM m - h * t') (h * t')
      rw [abs_mul, abs_of_pos ht'_pos] at htri
      linarith
    have hterm1 : ‖∫ u in (tOfM m)..(tOfM (m + h)), (cuspIntegrand (m + h) u - I₀)‖ ≤
        (c / 2) * |h| := by
      have hm1 := mul_le_mul_of_nonneg_left hdt_abs
        (show 0 ≤ c / (2 * (t' + 1)) by positivity)
      have hsimp : c / (2 * (t' + 1)) * ((t' + 1) * |h|) = (c / 2) * |h| := by
        field_simp [(show (0 : ℝ) < t' + 1 by linarith).ne']
      linarith
    have hterm2 : ‖I₀ * (tOfM (m + h) - tOfM m - h * t')‖ ≤ (c / 2) * |h| := by
      simp only [Real.norm_eq_abs, smul_eq_mul] at hho ⊢
      rw [abs_mul, abs_of_pos hI₀_pos]
      have hm2 := mul_le_mul_of_nonneg_left hho hI₀_pos.le
      have hsimp : I₀ * (c / (2 * I₀) * |h|) = (c / 2) * |h| := by
        field_simp [hI₀_pos.ne']
      linarith
    have htri := norm_sub_le (-(∫ u in (tOfM m)..(tOfM (m + h)), (cuspIntegrand (m + h) u - I₀)))
      (I₀ * (tOfM (m + h) - tOfM m - h * t'))
    rw [norm_neg] at htri
    simp only [Real.norm_eq_abs] at htri hterm1 hterm2 ⊢
    linarith
  have hd_φ : HasDerivAt φ (-cuspIntegrand m (tOfM m) * t') m := by
    have hadd := hd_Ht.add hd_Hm
    have hfun : ((fun x : ℝ => cuspH x (tOfM x) - cuspH x (tOfM m)) +
        fun x : ℝ => cuspH x (tOfM m)) = φ :=
      funext fun x => by simp [φ]
    rw [hfun, add_zero] at hadd
    exact hadd
  rw [hd_φ.deriv]
  have hI₀_pos : 0 < cuspIntegrand m (tOfM m) := by
    unfold cuspIntegrand
    have harg : 4 * m * (1 - m) * (tOfM m) ^ 2 = j01 ^ 2 := by
      dsimp [tOfM]
      rw [div_pow, mul_pow, Real.sq_sqrt hprod.le]
      field_simp [hprod.ne']; ring
    rw [harg]
    have hz7 : j01 ^ 2 ≤ 7 := by
      have h1 : j01 ^ 2 ≤ (241 / 100 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by linarith [hj_mem.1]) hj_mem.2.le 2
      linarith [show (241 / 100 : ℝ) ^ 2 ≤ 7 by norm_num]
    have hj1 := besselJ1Sq_pos_of_le_seven (sq_nonneg j01) hz7
    have hexp := Real.exp_pos (-(1 - 2 * m) * tOfM m)
    positivity
  nlinarith

/-- **First-Principles Existence, Uniqueness & Tight Bracket of the Bessel Fold `(j01, mStar)`:**
There exists a unique first positive zero `j01 ∈ (2.40, 2.41)` of `besselJ0` (with
`0 < besselJ0 x` on `[0, 2.40]` and uniqueness on `[0, 2.41]`) and a unique fold parameter
`mStar ∈ (1/2, 4/5)` such that `t0Star := j01 / (2 * √(mStar * (1 - mStar)))` satisfies:
- `cuspH mStar t0Star = 0`,
- `2.54 < t0Star < 2.55` (certifying `γ_crit / (ln d / d) ∈ (2.54, 2.55)`), and
- `∀ t ∈ Set.Icc (0 : ℝ) t0Star, 0 < cuspIntegrand mStar t`. -/
theorem bessel_fold_exists :
    ∃ j01 ∈ Set.Ioo (240 / 100 : ℝ) (241 / 100),
      besselJ0 j01 = 0 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) (240 / 100), 0 < besselJ0 x) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) (241 / 100), besselJ0 x = 0 → x = j01) ∧
      ∃ mStar ∈ Set.Ioo (1 / 2 : ℝ) (4 / 5),
        let t0Star : ℝ := j01 / (2 * Real.sqrt (mStar * (1 - mStar)))
        cuspH mStar t0Star = 0 ∧
        (∀ m ∈ Set.Icc (1 / 2 : ℝ) (4 / 5),
          cuspH m (j01 / (2 * Real.sqrt (m * (1 - m)))) = 0 → m = mStar) ∧
        (254 / 100 : ℝ) < t0Star ∧ t0Star < (255 / 100 : ℝ) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) t0Star, 0 < cuspIntegrand mStar t := by
  obtain ⟨j01, hj_tight, hj_zero, hj_pos⟩ := besselJ0_first_zero_tight
  have hj_mem : j01 ∈ Set.Ioo (240 / 100 : ℝ) (241 / 100) :=
    ⟨by linarith [hj_tight.1], by linarith [hj_tight.2]⟩
  have hj_uniq : ∀ x ∈ Set.Icc (0 : ℝ) (241 / 100), besselJ0 x = 0 → x = j01 := fun x hx hxz =>
    besselJ0_strictAntiOn_Icc_241.injOn hx ⟨by linarith [hj_mem.1], hj_mem.2.le⟩
      (by rw [hxz, hj_zero])
  refine ⟨j01, hj_mem, hj_zero, hj_pos, hj_uniq, ?_⟩
  let tOfM : ℝ → ℝ := fun m => j01 / (2 * Real.sqrt (m * (1 - m)))
  let φ : ℝ → ℝ := fun m => cuspH m (tOfM m)
  have hφ_anti := strictAntiOn_cuspH_fold hj_mem hj_zero
  have hφ_cont : ContinuousOn φ (Set.Icc (39 / 59 : ℝ) (133 / 200)) :=
    (continuousOn_cuspH_fold hj_mem).mono fun m hm => ⟨by linarith [hm.1], by linarith [hm.2]⟩
  -- Endpoint signs on `[39/59, 133/200]`: `φ (39/59) > 0` and `φ (133/200) < 0`!
  have hφ_lo_pos : 0 < φ (39 / 59) := by
    have ht_le : tOfM (39 / 59) ≤ 94 / 37 := by
      dsimp [tOfM]
      have hsq : 0 < Real.sqrt ((39 / 59 : ℝ) * (1 - 39 / 59)) :=
        Real.sqrt_pos.mpr (by norm_num)
      rw [div_le_iff₀ (by positivity)]
      have hsq2 : (24049 / 10000 : ℝ) ^ 2 ≤
          ((94 / 37 : ℝ) * (2 * Real.sqrt ((39 / 59 : ℝ) * (1 - 39 / 59)))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hlt : j01 ≤ (94 / 37 : ℝ) * (2 * Real.sqrt ((39 / 59 : ℝ) * (1 - 39 / 59))) := by
        nlinarith [hj_tight.2, hj_mem.1]
      exact hlt
    have hsub : cuspH (39 / 59) (tOfM (39 / 59)) - cuspH (39 / 59) (94 / 37) =
        ∫ u in (tOfM (39 / 59))..(94 / 37 : ℝ), cuspIntegrand (39 / 59) u := by
      unfold cuspH
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((continuous_cuspIntegrand_u (39 / 59)).intervalIntegrable (μ := MeasureTheory.volume)
          0 (tOfM (39 / 59)))
        ((continuous_cuspIntegrand_u (39 / 59)).intervalIntegrable (μ := MeasureTheory.volume)
          (tOfM (39 / 59)) (94 / 37))
      linarith
    have hint_nn : 0 ≤ ∫ u in (tOfM (39 / 59))..(94 / 37 : ℝ), cuspIntegrand (39 / 59) u :=
      intervalIntegral.integral_nonneg ht_le fun u hu => by
        unfold cuspIntegrand
        have hu0 : 0 ≤ u := le_trans (div_nonneg (by linarith [hj_mem.1]) (by positivity)) hu.1
        have hz0 : 0 ≤ 4 * (39 / 59 : ℝ) * (1 - 39 / 59) * u ^ 2 := by positivity
        have hz7 : 4 * (39 / 59 : ℝ) * (1 - 39 / 59) * u ^ 2 ≤ 7 := by
          have hu2 : u ^ 2 ≤ (94 / 37 : ℝ) ^ 2 := pow_le_pow_left₀ hu0 hu.2 2
          nlinarith
        have hjpos := besselJ1Sq_pos_of_le_seven hz0 hz7
        have hexp := Real.exp_pos (-(1 - 2 * (39 / 59 : ℝ)) * u)
        positivity
    dsimp [φ]; linarith [cuspH_39_59_pos]
  have hφ_hi_neg : φ (133 / 200) < 0 := by
    have ht_ge : (28 / 11 : ℝ) ≤ tOfM (133 / 200) := by
      dsimp [tOfM]
      have hsq : 0 < Real.sqrt ((133 / 200 : ℝ) * (1 - 133 / 200)) :=
        Real.sqrt_pos.mpr (by norm_num)
      rw [le_div_iff₀ (by positivity)]
      have hsq2 : ((28 / 11 : ℝ) * (2 * Real.sqrt ((133 / 200 : ℝ) * (1 - 133 / 200)))) ^ 2 ≤
          (24048 / 10000 : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [hj_tight.1]
    have hsub : cuspH (133 / 200) (28 / 11) - cuspH (133 / 200) (tOfM (133 / 200)) =
        ∫ u in (28 / 11 : ℝ)..(tOfM (133 / 200)), cuspIntegrand (133 / 200) u := by
      unfold cuspH
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((continuous_cuspIntegrand_u (133 / 200)).intervalIntegrable (μ := MeasureTheory.volume)
          0 (28 / 11))
        ((continuous_cuspIntegrand_u (133 / 200)).intervalIntegrable (μ := MeasureTheory.volume)
          (28 / 11) (tOfM (133 / 200)))
      linarith
    have hint_nn : 0 ≤ ∫ u in (28 / 11 : ℝ)..(tOfM (133 / 200)), cuspIntegrand (133 / 200) u :=
      intervalIntegral.integral_nonneg ht_ge fun u hu => by
        unfold cuspIntegrand
        have hu0 : 0 ≤ u := le_trans (by norm_num) hu.1
        have hprod : 0 < (133 / 200 : ℝ) * (1 - 133 / 200) := by norm_num
        have hz0 : 0 ≤ 4 * (133 / 200 : ℝ) * (1 - 133 / 200) * u ^ 2 := by positivity
        have hz7 : 4 * (133 / 200 : ℝ) * (1 - 133 / 200) * u ^ 2 ≤ 7 := by
          have hu2 : u ^ 2 ≤ (tOfM (133 / 200)) ^ 2 := pow_le_pow_left₀ hu0 hu.2 2
          have harg : 4 * (133 / 200 : ℝ) * (1 - 133 / 200) * (tOfM (133 / 200)) ^ 2 = j01 ^ 2 := by
            dsimp [tOfM]; rw [div_pow, mul_pow, Real.sq_sqrt hprod.le]
            field_simp [hprod.ne']; ring
          have hj2 : j01 ^ 2 ≤ 7 := by
            have h1 : j01 ^ 2 ≤ (241 / 100 : ℝ) ^ 2 :=
              pow_le_pow_left₀ (by linarith [hj_mem.1]) hj_mem.2.le 2
            linarith [show (241 / 100 : ℝ) ^ 2 ≤ 7 by norm_num]
          nlinarith
        have hjpos := besselJ1Sq_pos_of_le_seven hz0 hz7
        have hexp := Real.exp_pos (-(1 - 2 * (133 / 200 : ℝ)) * u)
        positivity
    dsimp [φ]; linarith [cuspH_133_200_neg]
  -- Apply IVT on `[39/59, 133/200]`!
  obtain ⟨mStar, hmStar_tight, hmStar_zero⟩ :=
    intermediate_value_Icc' (by norm_num : (39 / 59 : ℝ) ≤ 133 / 200) hφ_cont
      ⟨le_of_lt hφ_hi_neg, le_of_lt hφ_lo_pos⟩
  have hmStar_mem : mStar ∈ Set.Ioo (1 / 2 : ℝ) (4 / 5) :=
    ⟨by linarith [hmStar_tight.1], by linarith [hmStar_tight.2]⟩
  have hmStar_uniq : ∀ m ∈ Set.Icc (1 / 2 : ℝ) (4 / 5),
      cuspH m (j01 / (2 * Real.sqrt (m * (1 - m)))) = 0 → m = mStar := fun m hm hmz =>
    hφ_anti.injOn hm ⟨hmStar_mem.1.le, hmStar_mem.2.le⟩
      (by dsimp [φ] at hmStar_zero; rw [hmz, hmStar_zero])
  have hm0 : 0 < mStar := by linarith [hmStar_mem.1]
  have hm1 : 0 < 1 - mStar := by linarith [hmStar_mem.2]
  have hsq_pos : 0 < Real.sqrt (mStar * (1 - mStar)) := Real.sqrt_pos.mpr (mul_pos hm0 hm1)
  have ht0_gt : (254 / 100 : ℝ) < j01 / (2 * Real.sqrt (mStar * (1 - mStar))) := by
    rw [lt_div_iff₀ (by positivity)]
    have hprod_le : mStar * (1 - mStar) ≤ (39 / 59 : ℝ) * (1 - 39 / 59) := by
      nlinarith [hmStar_tight.1]
    have hsq2 : ((254 / 100 : ℝ) * (2 * Real.sqrt (mStar * (1 - mStar)))) ^ 2 <
        (24048 / 10000 : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos hm0 hm1).le]
      nlinarith [hprod_le]
    nlinarith [hj_tight.1, hsq_pos]
  have ht0_lt : j01 / (2 * Real.sqrt (mStar * (1 - mStar))) < (255 / 100 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    have hprod_ge : (133 / 200 : ℝ) * (1 - 133 / 200) ≤ mStar * (1 - mStar) := by
      nlinarith [hmStar_tight.2, hmStar_mem.1]
    have hsq2 : (24049 / 10000 : ℝ) ^ 2 <
        ((255 / 100 : ℝ) * (2 * Real.sqrt (mStar * (1 - mStar)))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos hm0 hm1).le]
      nlinarith [hprod_ge]
    nlinarith [hj_tight.2, hj_mem.1, hsq_pos]
  refine ⟨mStar, hmStar_mem, hmStar_zero, hmStar_uniq, ht0_gt, ht0_lt, ?_⟩
  intro t ht
  unfold cuspIntegrand
  have hprod_le : 2 * Real.sqrt (mStar * (1 - mStar)) * t ≤ j01 := by
    have h1 := ht.2
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hz_eq : 4 * mStar * (1 - mStar) * t ^ 2 = (2 * Real.sqrt (mStar * (1 - mStar)) * t) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt (mul_pos hm0 hm1))]; ring
  have hz0 : 0 ≤ 4 * mStar * (1 - mStar) * t ^ 2 := by rw [hz_eq]; exact sq_nonneg _
  have hz7 : 4 * mStar * (1 - mStar) * t ^ 2 ≤ 7 := by
    rw [hz_eq]
    have hnn : 0 ≤ 2 * Real.sqrt (mStar * (1 - mStar)) * t := mul_nonneg (by positivity) ht.1
    have hle1 : (2 * Real.sqrt (mStar * (1 - mStar)) * t) ^ 2 ≤ j01 ^ 2 :=
      pow_le_pow_left₀ hnn hprod_le 2
    have hle2 : j01 ^ 2 ≤ (241 / 100 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith [hj_mem.1]) (le_of_lt hj_mem.2) 2
    linarith [show (241 / 100 : ℝ) ^ 2 ≤ 7 by norm_num]
  have hjpos := besselJ1Sq_pos_of_le_seven hz0 hz7
  have hexp := Real.exp_pos (-(1 - 2 * mStar) * t)
  positivity


/-! ### Part IV: Edge Degradation, Rényi DPI, Stretched Bessel-Volterra & Grid Blackwell -/

private lemma exp_sub_eq (a b : ℝ) : Real.exp (a - b) = Real.exp a / Real.exp b := by
  rw [eq_div_iff (ne_of_gt (Real.exp_pos b)), ← Real.exp_add, sub_add_cancel]

private lemma exp_lt_exp_iff {a b : ℝ} : Real.exp a < Real.exp b ↔ a < b := by
  constructor
  · intro h; simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos a) h
  · intro h
    refine lt_of_le_of_ne (Real.exp_le_exp.mpr (le_of_lt h)) fun heq => ?_
    have : a = b := by rw [← Real.log_exp a, ← Real.log_exp b, heq]
    linarith

private lemma log_le_log_of_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.log a ≤ Real.log b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (Real.log_lt_log ha hlt)

private lemma log_one_eq : Real.log (1 : ℝ) = 0 := by
  simp

private lemma one_rpow_eq (r : ℝ) : (1 : ℝ) ^ r = 1 := by
  have h := Real.log_rpow one_pos r
  rw [log_one_eq, mul_zero] at h
  rw [← Real.exp_log (Real.rpow_pos_of_pos one_pos r), h, Real.exp_zero]


lemma degrades_edgeStep {α β : Type*} [Fintype α] [Fintype β] {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {c₁ : BinChan α} {c₂ : BinChan β} (h : Degrades c₁ c₂) :
    Degrades (edgeStep hp0 hp1 hq0 hq1 c₁) (edgeStep hp0 hp1 hq0 hq1 c₂) := by
  rcases h with ⟨K, hK0, hK1, hKP, hKQ⟩
  refine ⟨K, hK0, hK1, ?_, ?_⟩
  · intro y
    change (1 - p) * c₂.P y + p * c₂.Q y =
      ∑ x : α, ((1 - p) * c₁.P x + p * c₁.Q x) * K x y
    rw [hKP y, hKQ y, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  · intro y
    change q * c₂.P y + (1 - q) * c₂.Q y =
      ∑ x : α, (q * c₁.P x + (1 - q) * c₁.Q x) * K x y
    rw [hKP y, hKQ y, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring


/-- Exact 4-line degradation `Degrades (edgeStep p 0 c) (edgeStep p q c)` for `0 ≤ q ≤ 1 - p`. -/
lemma degrades_edgeStep_zero_q {α : Type*} [Fintype α] {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hpq : p + q ≤ 1)
    (c : BinChan α) :
    Degrades (edgeStep hp0 (le_of_lt hp1) le_rfl zero_le_one c)
      (edgeStep hp0 (le_of_lt hp1) hq0 (by linarith) c) := by
  have h1mp : 0 < 1 - p := by linarith
  have hb0 : 0 ≤ q / (1 - p) := div_nonneg hq0 (le_of_lt h1mp)
  have hb1 : q / (1 - p) ≤ 1 := by rw [div_le_one h1mp]; linarith
  refine degrades_inputMix _ le_rfl hb0 (by linarith) _ (fun y => ?_) (fun y => ?_)
  · change (1 - p) * c.P y + p * c.Q y =
      (1 - 0) * ((1 - p) * c.P y + p * c.Q y) + 0 * (0 * c.P y + (1 - 0) * c.Q y)
    ring
  · change q * c.P y + (1 - q) * c.Q y =
      (q / (1 - p)) * ((1 - p) * c.P y + p * c.Q y) +
      (1 - q / (1 - p)) * (0 * c.P y + (1 - 0) * c.Q y)
    field_simp [ne_of_gt h1mp]; ring


/-! ### Part II: Rényi Power-Divergence DPI & Exact `(1 - p)^(1 + ε)` Edge Contraction -/

/-- Zero-calculus tangent inequality `a^(1 + ε) + (1 + ε) a^ε (b - a) ≤ b^(1 + ε)` for
`a > 0`, `b ≥ 0`, `ε > 0`, proved in 10 lines from `Real.log_le_sub_one_of_pos`. -/
private lemma rpow_one_add_ge_tangent {a b ε : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hε : 0 < ε) :
    a ^ (1 + ε) + (1 + ε) * a ^ ε * (b - a) ≤ b ^ (1 + ε) := by
  have h1e_pos : 0 < 1 + ε := by linarith
  have ha_pow : a ^ (1 + ε) = a * a ^ ε := by rw [Real.rpow_add ha, Real.rpow_one]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [Real.zero_rpow (ne_of_gt h1e_pos), ha_pow]
    have hae : 0 < a ^ ε := Real.rpow_pos_of_pos ha ε
    have hrew : a * a ^ ε + (1 + ε) * a ^ ε * (0 - a) = -(ε * a * a ^ ε) := by ring
    have hpos : 0 < ε * a * a ^ ε := by positivity
    linarith
  · set u : ℝ := b / a
    have hu_pos : 0 < u := div_pos hb_pos ha
    set v : ℝ := u ^ (1 + ε)
    have hv_pos : 0 < v := Real.rpow_pos_of_pos hu_pos _
    set M : ℝ := (v + ε) / (1 + ε)
    have hM_pos : 0 < M := by positivity
    have h1 := Real.log_le_sub_one_of_pos (div_pos hv_pos hM_pos)
    have h2 := Real.log_le_sub_one_of_pos (div_pos one_pos hM_pos)
    rw [Real.log_div (ne_of_gt hv_pos) (ne_of_gt hM_pos)] at h1
    rw [Real.log_div one_ne_zero (ne_of_gt hM_pos), log_one_eq, zero_sub] at h2
    have hcomb : (1 / (1 + ε)) * (Real.log v - Real.log M) +
        (ε / (1 + ε)) * (-Real.log M) ≤
        (1 / (1 + ε)) * (v / M - 1) + (ε / (1 + ε)) * (1 / M - 1) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
        (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hrhs : (1 / (1 + ε)) * (v / M - 1) + (ε / (1 + ε)) * (1 / M - 1) = 0 := by
      dsimp [M]; field_simp [ne_of_gt h1e_pos, ne_of_gt (show 0 < v + ε by linarith)]; ring
    have hlhs : (1 / (1 + ε)) * (Real.log v - Real.log M) + (ε / (1 + ε)) * (-Real.log M) =
        Real.log u - Real.log M := by
      have hlv : Real.log v = (1 + ε) * Real.log u := Real.log_rpow hu_pos (1 + ε)
      rw [hlv]; field_simp [ne_of_gt h1e_pos]; ring
    have hlog_le : Real.log u ≤ Real.log M := by linarith
    have hu_le_M : u ≤ M := by
      have hexp := Real.exp_le_exp.mpr hlog_le
      rwa [Real.exp_log hu_pos, Real.exp_log hM_pos] at hexp
    have hu_mul : (1 + ε) * u ≤ v + ε := by
      dsimp [M] at hu_le_M
      have h := (le_div_iff₀ h1e_pos).mp hu_le_M
      linarith [mul_comm u (1 + ε)]
    have hbv : b ^ (1 + ε) = a ^ (1 + ε) * v := by
      dsimp [v, u]
      have hba : b = a * (b / a) := by field_simp [ne_of_gt ha]
      conv_lhs => rw [hba]
      exact Real.mul_rpow (le_of_lt ha) (le_of_lt hu_pos)
    have hstep := mul_le_mul_of_nonneg_left hu_mul (le_of_lt (Real.rpow_pos_of_pos ha (1 + ε)))
    have hrew1 : a ^ (1 + ε) * ((1 + ε) * u) = (1 + ε) * a ^ ε * b := by
      dsimp [u]; rw [ha_pow]; field_simp [ne_of_gt ha]
    have hrew2 : a ^ (1 + ε) * (v + ε) = b ^ (1 + ε) + ε * a ^ (1 + ε) := by rw [hbv]; ring
    rw [hrew1, hrew2] at hstep
    have hrew3 : a ^ (1 + ε) + (1 + ε) * a ^ ε * (b - a) =
        (1 + ε) * a ^ ε * b - ε * a ^ (1 + ε) := by rw [ha_pow]; ring
    linarith

/-- **Data Processing Inequality for Rényi Power-Divergence `Φ_ε`:**
If `Degrades c₁ c₂` (with `c₁.Q x = 0 → c₁.P x = 0` and `c₂.P, c₂.Q > 0`), then
`renyiPowerPhi ε c₂ ≤ renyiPowerPhi ε c₁`! -/
theorem renyiPowerPhi_le_of_degrades {α β : Type*} [Fintype α] [Fintype β] {ε : ℝ}
    (hε : 0 < ε) {c₁ : BinChan α} {c₂ : BinChan β} (hdeg : Degrades c₁ c₂)
    (hac₁ : ∀ x, c₁.Q x = 0 → c₁.P x = 0)
    (hP₂ : ∀ y, 0 < c₂.P y) (hQ₂ : ∀ y, 0 < c₂.Q y) :
    renyiPowerPhi ε c₂ ≤ renyiPowerPhi ε c₁ := by
  rcases hdeg with ⟨K, hK0, hK1, hKP, hKQ⟩
  have hterm_y : ∀ y : β, c₂.Q y * (c₂.P y / c₂.Q y) ^ (1 + ε) ≤
      ∑ x : α, c₁.Q x * K x y * (c₁.P x / c₁.Q x) ^ (1 + ε) := by
    intro y
    set r_y : ℝ := c₂.P y / c₂.Q y
    have hry_pos : 0 < r_y := div_pos (hP₂ y) (hQ₂ y)
    have hpt : ∀ x : α,
        c₁.Q x * K x y * (r_y ^ (1 + ε) + (1 + ε) * r_y ^ ε * (c₁.P x / c₁.Q x - r_y)) ≤
        c₁.Q x * K x y * (c₁.P x / c₁.Q x) ^ (1 + ε) := by
      intro x
      rcases eq_or_lt_of_le (c₁.Q_nonneg x) with hQx0 | hQx_pos
      · rw [← hQx0]; simp
      · refine mul_le_mul_of_nonneg_left
          (rpow_one_add_ge_tangent hry_pos (div_nonneg (c₁.P_nonneg x) (le_of_lt hQx_pos)) hε)
          (mul_nonneg (le_of_lt hQx_pos) (hK0 x y))
    have hsum_lhs : (∑ x : α,
          c₁.Q x * K x y * (r_y ^ (1 + ε) + (1 + ε) * r_y ^ ε * (c₁.P x / c₁.Q x - r_y))) =
        c₂.Q y * r_y ^ (1 + ε) := by
      have hexp : ∀ x : α,
          c₁.Q x * K x y * (r_y ^ (1 + ε) + (1 + ε) * r_y ^ ε * (c₁.P x / c₁.Q x - r_y)) =
          r_y ^ (1 + ε) * (c₁.Q x * K x y) +
          (1 + ε) * r_y ^ ε * (c₁.P x * K x y) -
          (1 + ε) * r_y ^ ε * r_y * (c₁.Q x * K x y) := by
        intro x
        rcases eq_or_lt_of_le (c₁.Q_nonneg x) with hQx0 | hQx_pos
        · have hPx0 : c₁.P x = 0 := hac₁ x hQx0.symm
          rw [← hQx0, hPx0]; ring
        · field_simp [ne_of_gt hQx_pos]; ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← hKP y, ← hKQ y]
      have hPy : c₂.P y = r_y * c₂.Q y := by dsimp [r_y]; field_simp [ne_of_gt (hQ₂ y)]
      rw [hPy]; ring
    have hsum_le : (∑ x : α,
          c₁.Q x * K x y * (r_y ^ (1 + ε) + (1 + ε) * r_y ^ ε * (c₁.P x / c₁.Q x - r_y))) ≤
        ∑ x : α, c₁.Q x * K x y * (c₁.P x / c₁.Q x) ^ (1 + ε) :=
      Finset.sum_le_sum fun x _ => hpt x
    linarith
  have hsum_all : (∑ y : β, c₂.Q y * (c₂.P y / c₂.Q y) ^ (1 + ε)) ≤
      ∑ x : α, c₁.Q x * (c₁.P x / c₁.Q x) ^ (1 + ε) := by
    calc ∑ y : β, c₂.Q y * (c₂.P y / c₂.Q y) ^ (1 + ε)
        ≤ ∑ y : β, ∑ x : α, c₁.Q x * K x y * (c₁.P x / c₁.Q x) ^ (1 + ε) :=
            Finset.sum_le_sum fun y _ => hterm_y y
      _ = ∑ x : α, (c₁.Q x * (c₁.P x / c₁.Q x) ^ (1 + ε)) * ∑ y : β, K x y := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ x : α, c₁.Q x * (c₁.P x / c₁.Q x) ^ (1 + ε) := by simp_rw [hK1, mul_one]
  unfold renyiPowerPhi
  have hs1 : (∑ x : α, c₁.Q x * ((c₁.P x / c₁.Q x) ^ (1 + ε) - 1)) =
      (∑ x : α, c₁.Q x * (c₁.P x / c₁.Q x) ^ (1 + ε)) - 1 := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, c₁.sum_Q]
  have hs2 : (∑ y : β, c₂.Q y * ((c₂.P y / c₂.Q y) ^ (1 + ε) - 1)) =
      (∑ y : β, c₂.Q y * (c₂.P y / c₂.Q y) ^ (1 + ε)) - 1 := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, c₂.sum_Q]
  linarith

/-- Centered Rényi power kernel `φ_ε(r) = r^(1 + ε) - 1 - (1 + ε) * (r - 1)`. -/
noncomputable def phiRpow (ε r : ℝ) : ℝ :=
  r ^ (1 + ε) - 1 - (1 + ε) * (r - 1)

private lemma hasDerivAt_rpow_pos {x r : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t ^ r) (r * x ^ r / x) x := by
  have heq : (fun t : ℝ => t ^ r) =ᶠ[nhds x] fun t => Real.exp (r * Real.log t) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun t ht => by
      rw [← Real.log_rpow ht, Real.exp_log (Real.rpow_pos_of_pos ht r)]
  have hd : HasDerivAt (fun t : ℝ => Real.exp (r * Real.log t))
      (Real.exp (r * Real.log x) * (r * x⁻¹)) x :=
    (((Real.hasDerivAt_log (ne_of_gt hx)).const_mul r).exp)
  have hd' := hd.congr_of_eventuallyEq heq
  refine hd'.congr_deriv ?_
  have hexp : Real.exp (r * Real.log x) = x ^ r := by
    rw [← Real.log_rpow hx, Real.exp_log (Real.rpow_pos_of_pos hx r)]
  rw [hexp, div_eq_mul_inv]; ring

/-- Exact 6-line pointwise contraction at `q = 0`:
`φ_ε((1 - p) r + p) ≤ (1 - p)^(1 + ε) * φ_ε(r)` for ALL `0 < ε < 1`, `0 < p < 1`, `r > 0`. -/
private lemma phiRpow_linear_edge_le {ε p r : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hp0 : 0 < p) (hp1 : p < 1) (hr : 0 < r) :
    phiRpow ε ((1 - p) * r + p) ≤ (1 - p) ^ (1 + ε) * phiRpow ε r := by
  have h1mp : 0 < 1 - p := by linarith
  -- First show `u ↦ u^ε - (u + p)^ε` is monotone on `(0, ∞)` since `0 < ε < 1`.
  have hup_deriv : ∀ u : ℝ, 0 < u →
      HasDerivAt (fun t : ℝ => (t + p) ^ ε) (ε * (u + p) ^ ε / (u + p)) u := fun u hu => by
    have hup : 0 < u + p := by linarith
    have hd := (hasDerivAt_rpow_pos (r := ε) hup).comp u ((hasDerivAt_id' u).add_const p)
    exact hd.congr_deriv (by ring)
  have hinc_mono : MonotoneOn (fun u : ℝ => u ^ ε - (u + p) ^ ε) (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ ?_
      · exact fun u hu => (hasDerivAt_rpow_pos (r := ε) hu).continuousAt.continuousWithinAt
      · exact fun u hu => (hup_deriv u hu).continuousAt.continuousWithinAt
    · refine DifferentiableOn.sub ?_ ?_
      · intro u hu
        have hu_pos : 0 < u := by simpa [interior_Ioi] using hu
        exact (hasDerivAt_rpow_pos (r := ε) hu_pos).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu_pos : 0 < u := by simpa [interior_Ioi] using hu
        exact (hup_deriv u hu_pos).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu_pos : 0 < u := by simpa [interior_Ioi] using hu
      have hup_pos : 0 < u + p := by linarith
      have hd1 := hasDerivAt_rpow_pos (r := ε) hu_pos
      have hd2 := hup_deriv u hu_pos
      have hdsub : HasDerivAt (fun t : ℝ => t ^ ε - (t + p) ^ ε)
          (ε * u ^ ε / u - ε * (u + p) ^ ε / (u + p)) u := hd1.sub hd2
      rw [hdsub.deriv]
      have hrat : (u + p) ^ ε / (u + p) ≤ u ^ ε / u := by
        rw [div_le_div_iff₀ hup_pos hu_pos]
        have h1 : u ^ (1 - ε) ≤ (u + p) ^ (1 - ε) := by
          have hlog : Real.log u ≤ Real.log (u + p) :=
            le_of_lt (Real.log_lt_log hu_pos (by linarith))
          have hmul := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ 1 - ε)
          have hexp := Real.exp_le_exp.mpr hmul
          rw [← Real.log_rpow hu_pos, ← Real.log_rpow hup_pos,
            Real.exp_log (Real.rpow_pos_of_pos hu_pos _),
            Real.exp_log (Real.rpow_pos_of_pos hup_pos _)] at hexp
          exact hexp
        have hu_split : u = u ^ ε * u ^ (1 - ε) := by
          rw [← Real.rpow_add hu_pos, show ε + (1 - ε) = 1 by ring, Real.rpow_one]
        have hup_split : u + p = (u + p) ^ ε * (u + p) ^ (1 - ε) := by
          rw [← Real.rpow_add hup_pos, show ε + (1 - ε) = 1 by ring, Real.rpow_one]
        have hmul := mul_le_mul_of_nonneg_left h1
          (mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hu_pos ε))
            (le_of_lt (Real.rpow_pos_of_pos hup_pos ε)))
        calc (u + p) ^ ε * u
            = (u ^ ε * (u + p) ^ ε) * u ^ (1 - ε) := by
              rw [show (u ^ ε * (u + p) ^ ε) * u ^ (1 - ε) =
                (u + p) ^ ε * (u ^ ε * u ^ (1 - ε)) by ring, ← hu_split]
          _ ≤ (u ^ ε * (u + p) ^ ε) * (u + p) ^ (1 - ε) := hmul
          _ = u ^ ε * (u + p) := by
              rw [show (u ^ ε * (u + p) ^ ε) * (u + p) ^ (1 - ε) =
                u ^ ε * ((u + p) ^ ε * (u + p) ^ (1 - ε)) by ring, ← hup_split]
      have hsub : 0 ≤ ε * (u ^ ε / u - (u + p) ^ ε / (u + p)) :=
        mul_nonneg (le_of_lt hε0) (by linarith)
      linarith [show ε * u ^ ε / u - ε * (u + p) ^ ε / (u + p) =
        ε * (u ^ ε / u - (u + p) ^ ε / (u + p)) by ring]
  let g : ℝ → ℝ := fun x => (1 - p) ^ (1 + ε) * phiRpow ε x - phiRpow ε ((1 - p) * x + p)
  have hg1 : g 1 = 0 := by
    dsimp [g, phiRpow]
    have h1 : (1 - p) * 1 + p = 1 := by ring
    rw [h1, one_rpow_eq]; ring
  have hg_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt g ((1 + ε) * (1 - p) *
        (((1 - p) * x) ^ ε - ((1 - p) * x + p) ^ ε + (1 - (1 - p) ^ ε))) x := by
    intro x hx
    have hlin_pos : 0 < (1 - p) * x + p := by nlinarith
    have h1 : HasDerivAt (fun t : ℝ => phiRpow ε t) ((1 + ε) * (x ^ ε - 1)) x := by
      unfold phiRpow
      have hd := ((hasDerivAt_rpow_pos (r := 1 + ε) hx).sub_const 1).sub
        (((hasDerivAt_id' x).sub_const 1).const_mul (1 + ε))
      refine hd.congr_deriv ?_
      rw [Real.rpow_add hx, Real.rpow_one]
      field_simp [ne_of_gt hx]
    have h2 : HasDerivAt (fun t : ℝ => phiRpow ε ((1 - p) * t + p))
        ((1 + ε) * (((1 - p) * x + p) ^ ε - 1) * (1 - p)) x := by
      have hlin : HasDerivAt (fun t : ℝ => (1 - p) * t + p) (1 - p) x :=
        (((hasDerivAt_id' x).const_mul (1 - p)).add_const p).congr_deriv (by ring)
      have hphi : HasDerivAt (fun t : ℝ => phiRpow ε t)
          ((1 + ε) * (((1 - p) * x + p) ^ ε - 1)) ((1 - p) * x + p) := by
        unfold phiRpow
        have hd := ((hasDerivAt_rpow_pos (r := 1 + ε) hlin_pos).sub_const 1).sub
          (((hasDerivAt_id' ((1 - p) * x + p)).sub_const 1).const_mul (1 + ε))
        refine hd.congr_deriv ?_
        rw [Real.rpow_add hlin_pos, Real.rpow_one]
        field_simp [ne_of_gt hlin_pos]
      exact hphi.comp x hlin
    have h3 := (h1.const_mul ((1 - p) ^ (1 + ε))).sub h2
    refine h3.congr_deriv ?_
    rw [Real.rpow_add h1mp, Real.rpow_one, Real.mul_rpow (le_of_lt h1mp) (le_of_lt hx)]
    ring
  have hg_nn : 0 ≤ g r := by
    rcases le_total 1 r with hr1 | hr1
    · have hmono : MonotoneOn g (Set.Ici 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
          (fun x hx =>
            (hg_deriv x (by have : 1 ≤ x := hx; linarith)).continuousAt.continuousWithinAt)
          (fun x hx => by
            have hx1 : 1 < x := by simpa [interior_Ici] using hx
            exact (hg_deriv x (by linarith)).differentiableAt.differentiableWithinAt)
          (fun x hx => ?_)
        have hx1 : 1 < x := by simpa [interior_Ici] using hx
        rw [(hg_deriv x (by linarith)).deriv]
        have hle := hinc_mono (show (1 - p) ∈ Set.Ioi (0 : ℝ) from h1mp)
          (show (1 - p) * x ∈ Set.Ioi (0 : ℝ) from mul_pos h1mp (by linarith))
          (by nlinarith)
        dsimp only at hle
        have h1eq : (1 - p) + p = 1 := by ring
        rw [h1eq, one_rpow_eq] at hle
        exact mul_nonneg (by positivity) (by linarith)
      have := hmono (Set.mem_Ici.mpr le_rfl : (1 : ℝ) ∈ Set.Ici 1) hr1 hr1
      linarith [hg1]
    · have hanti : AntitoneOn g (Set.Ioc 0 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
          (fun x hx => (hg_deriv x hx.1).continuousAt.continuousWithinAt)
          (fun x hx => by
            have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Ioc] using hx
            exact (hg_deriv x hx01.1).differentiableAt.differentiableWithinAt)
          (fun x hx => ?_)
        have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Ioc] using hx
        rw [(hg_deriv x hx01.1).deriv]
        have hle := hinc_mono (show (1 - p) * x ∈ Set.Ioi (0 : ℝ) from mul_pos h1mp hx01.1)
          (show (1 - p) ∈ Set.Ioi (0 : ℝ) from h1mp) (by nlinarith [hx01.2])
        dsimp only at hle
        have h1eq : (1 - p) + p = 1 := by ring
        rw [h1eq, one_rpow_eq] at hle
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      have := hanti ⟨hr, hr1⟩ ⟨zero_lt_one, le_rfl⟩ hr1
      linarith [hg1]
  dsimp [g] at hg_nn; linarith

/-- **Exact Global Rényi Edge Contraction (`c_ε = (1 - p)^(1 + ε)`):**
For ALL `0 < ε < 1`, `0 < p < 1`, `0 ≤ q` with `p + q < 1`, and EVERY strictly positive channel `c`:
`renyiPowerPhi ε (edgeStep p q c) ≤ (1 - p)^(1 + ε) * renyiPowerPhi ε c`! -/
theorem renyiPowerPhi_edgeStep_le_one_sub_p {α : Type*} [Fintype α] {p q ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hp0 : 0 < p) (hq0 : 0 ≤ q) (hpq : p + q < 1)
    (c : BinChan α) (hP : ∀ x, 0 < c.P x) (hQ : ∀ x, 0 < c.Q x) :
    let hp1 : p ≤ 1 := by linarith
    let hq1 : q ≤ 1 := by linarith
    renyiPowerPhi ε (edgeStep (le_of_lt hp0) hp1 hq0 hq1 c) ≤
      (1 - p) ^ (1 + ε) * renyiPowerPhi ε c := by
  have hp1_lt : p < 1 := by linarith
  have hp1 : p ≤ 1 := le_of_lt hp1_lt
  have hq1 : q ≤ 1 := by linarith
  set e0 := edgeStep (le_of_lt hp0) hp1 le_rfl zero_le_one c
  set eq := edgeStep (le_of_lt hp0) hp1 hq0 hq1 c
  have he0_Q : ∀ x, 0 < e0.Q x := fun x => by
    change 0 < 0 * c.P x + (1 - 0) * c.Q x; linarith [hQ x]
  have heq_P : ∀ x, 0 < eq.P x := fun x => by
    change 0 < (1 - p) * c.P x + p * c.Q x; nlinarith [hP x, hQ x]
  have heq_Q : ∀ x, 0 < eq.Q x := fun x => by
    change 0 < q * c.P x + (1 - q) * c.Q x; nlinarith [hP x, hQ x]
  have hdpi : renyiPowerPhi ε eq ≤ renyiPowerPhi ε e0 :=
    renyiPowerPhi_le_of_degrades hε0 (degrades_edgeStep_zero_q (le_of_lt hp0) hp1_lt hq0
      (le_of_lt hpq) c) (fun x hx => absurd hx (ne_of_gt (he0_Q x))) heq_P heq_Q
  have hphi_eq : ∀ (d : BinChan α), (∀ x, 0 < d.Q x) →
      renyiPowerPhi ε d = ∑ x : α, d.Q x * phiRpow ε (d.P x / d.Q x) := by
    intro d hdQ
    have hdiff : ∑ x : α, d.Q x * (d.P x / d.Q x - 1) = 0 := by
      have hterm : ∀ x : α, d.Q x * (d.P x / d.Q x - 1) = d.P x - d.Q x := fun x => by
        field_simp [ne_of_gt (hdQ x)]
      simp_rw [hterm, Finset.sum_sub_distrib, d.sum_P, d.sum_Q, sub_self]
    unfold renyiPowerPhi phiRpow
    have hsplit : (∑ x : α, d.Q x * ((d.P x / d.Q x) ^ (1 + ε) - 1 -
          (1 + ε) * (d.P x / d.Q x - 1))) =
        (∑ x : α, d.Q x * ((d.P x / d.Q x) ^ (1 + ε) - 1)) -
          (1 + ε) * ∑ x : α, d.Q x * (d.P x / d.Q x - 1) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hsplit, hdiff, mul_zero, sub_zero]
  have he0_le : renyiPowerPhi ε e0 ≤ (1 - p) ^ (1 + ε) * renyiPowerPhi ε c := by
    rw [hphi_eq e0 he0_Q, hphi_eq c hQ, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hQx_ne : c.Q x ≠ 0 := ne_of_gt (hQ x)
    have hQeq : e0.Q x = c.Q x := by change 0 * c.P x + (1 - 0) * c.Q x = c.Q x; ring
    have hReq : e0.P x / e0.Q x = (1 - p) * (c.P x / c.Q x) + p := by
      rw [hQeq]; change ((1 - p) * c.P x + p * c.Q x) / c.Q x = _; field_simp [hQx_ne]
    rw [hReq, hQeq]
    have hpt := phiRpow_linear_edge_le hε0 hε1 hp0 hp1_lt (div_pos (hP x) (hQ x))
    have hmul := mul_le_mul_of_nonneg_left hpt (le_of_lt (hQ x))
    linarith [show (1 - p) ^ (1 + ε) * (c.Q x * phiRpow ε (c.P x / c.Q x)) =
      c.Q x * ((1 - p) ^ (1 + ε) * phiRpow ε (c.P x / c.Q x)) by ring]
  exact hdpi.trans he0_le

/-! ### Part III: Stage 1 Exponential Wave & Stage 2 Stretched Bessel-Volterra Identities -/

/-! ### Part III: Stage 1 Exponential Wave & Stage 2 Stretched Bessel-Volterra Identities -/

/-- Stage 1 nonlinear exponential wave `h_b(t) = (1 + ε₀) - b * exp(2 * t)`. -/
noncomputable def expWave (ε₀ b t : ℝ) : ℝ :=
  (1 + ε₀) - b * Real.exp (2 * t)

lemma hasDerivAt_expWave (ε₀ b t : ℝ) :
    HasDerivAt (expWave ε₀ b) (-2 * b * Real.exp (2 * t)) t := by
  unfold expWave
  have he : HasDerivAt (fun x : ℝ => Real.exp (2 * x)) (Real.exp (2 * t) * 2) t :=
    (((hasDerivAt_id' t).const_mul (2 : ℝ)).exp).congr_deriv (by ring)
  exact ((hasDerivAt_const t (1 + ε₀)).sub (he.const_mul b)).congr_deriv (by ring)

/-- **Stage 1 Exact 3-Line Nonlinear Exponential Wave Identity & Strict Negativity:**
For ALL `t ≥ 0`, `0 < ε₀ < 1 / 2`, and `0 ≤ b`:
`h_b'(t) + h_b(t) - (h_b * h_b)'(t) = -ε₀(1 + ε₀) - b(1 - 2 ε₀) e^{2t} - b^2(1 + 2t) e^{2t} < 0`! -/
theorem expWave_volterra_neg {ε₀ b t : ℝ} (hε0 : 0 < ε₀) (hε1 : ε₀ < 1 / 2)
    (hb : 0 ≤ b) (ht : 0 ≤ t) :
    let h := expWave ε₀ b
    let h' : ℝ → ℝ := fun u => -2 * b * Real.exp (2 * u)
    h' t + h t - (h 0 * h t + ∫ u in (0 : ℝ)..t, h' u * h (t - u)) =
      -(ε₀ * (1 + ε₀) + b * (1 - 2 * ε₀) * Real.exp (2 * t) +
        b ^ 2 * (1 + 2 * t) * Real.exp (2 * t)) ∧
    h' t + h t - (h 0 * h t + ∫ u in (0 : ℝ)..t, h' u * h (t - u)) ≤ -ε₀ := by
  dsimp only
  have hint_eq : (∫ u in (0 : ℝ)..t, (-2 * b * Real.exp (2 * u)) * expWave ε₀ b (t - u)) =
      -b * (1 + ε₀) * (Real.exp (2 * t) - 1) + 2 * b ^ 2 * t * Real.exp (2 * t) := by
    let F : ℝ → ℝ := fun u =>
      -b * (1 + ε₀) * Real.exp (2 * u) + 2 * b ^ 2 * Real.exp (2 * t) * u
    have hF_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt F ((-2 * b * Real.exp (2 * u)) * expWave ε₀ b (t - u)) u := by
      intro u _
      have he : HasDerivAt (fun x : ℝ => Real.exp (2 * x)) (Real.exp (2 * u) * 2) u :=
        (((hasDerivAt_id' u).const_mul (2 : ℝ)).exp).congr_deriv (by ring)
      have h1 := (he.const_mul (-b * (1 + ε₀))).add
        ((hasDerivAt_id' u).const_mul (2 * b ^ 2 * Real.exp (2 * t)))
      refine h1.congr_deriv ?_
      unfold expWave
      have hexp : Real.exp (2 * u) * Real.exp (2 * (t - u)) = Real.exp (2 * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have hring : (-2 * b * Real.exp (2 * u)) * (1 + ε₀ - b * Real.exp (2 * (t - u))) =
          -2 * b * (1 + ε₀) * Real.exp (2 * u) +
          2 * b ^ 2 * (Real.exp (2 * u) * Real.exp (2 * (t - u))) := by ring
      rw [hring, hexp]; ring
    have hcont : Continuous (fun u : ℝ => (-2 * b * Real.exp (2 * u)) * expWave ε₀ b (t - u)) := by
      unfold expWave
      exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
        continuous_id))).mul
        (continuous_const.sub (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id)))))
    have hftc :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont.intervalIntegrable 0 t)
    rw [hftc]; dsimp [F]; rw [mul_zero, Real.exp_zero]; ring
  have hid : -2 * b * Real.exp (2 * t) + expWave ε₀ b t -
      (expWave ε₀ b 0 * expWave ε₀ b t +
        ∫ u in (0 : ℝ)..t, (-2 * b * Real.exp (2 * u)) * expWave ε₀ b (t - u)) =
      -(ε₀ * (1 + ε₀) + b * (1 - 2 * ε₀) * Real.exp (2 * t) +
        b ^ 2 * (1 + 2 * t) * Real.exp (2 * t)) := by
    rw [hint_eq]; unfold expWave; rw [mul_zero, Real.exp_zero]; ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have h1 : 0 < ε₀ ^ 2 := by positivity
  have h2 : 0 ≤ b * (1 - 2 * ε₀) * Real.exp (2 * t) := by
    have : 0 ≤ 1 - 2 * ε₀ := by linarith
    positivity
  have h3 : 0 ≤ b ^ 2 * (1 + 2 * t) * Real.exp (2 * t) := by positivity
  linarith

/-- Explicit uniform strict lower bound `1 / 20 ≤ besselJ1Sq z` on `[0, 10]` (covering
`t0Star < 3.1` since `3.1^2 = 9.61 < 10`). -/
private lemma besselJ1Sq_ge_one_twentieth_of_le_ten {z : ℝ} (hz0 : 0 ≤ z) (hz10 : z ≤ 10) :
    (1 / 20 : ℝ) ≤ besselJ1Sq z := by
  have hpair : ∀ k : ℕ, 2 ≤ k → 0 ≤ besselJ1Term z (2 * k) + besselJ1Term z (2 * k + 1) := by
    intro k hk
    unfold besselJ1Term
    have heven : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, heven]; norm_num
    rw [heven, hodd]
    have hfac1 : ((2 * k + 1).factorial : ℝ) = ((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (2 * k)
    have hfac2 : ((2 * k + 2).factorial : ℝ) =
      ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (2 * k + 1)
    have hpow : (4 : ℝ) ^ (2 * k + 1) = 4 * (4 : ℝ) ^ (2 * k) := by rw [pow_succ]; ring
    have hzpow : z ^ (2 * k + 1) = z * z ^ (2 * k) := by rw [pow_succ]; ring
    have hden_pos :
        0 < ((2 * k).factorial : ℝ) * ((2 * k + 1).factorial : ℝ) * 2 * (4 : ℝ) ^ (2 * k) := by
      have : (0 : ℝ) < ((2 * k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * k)
      have : (0 : ℝ) < ((2 * k + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (2 * k + 1)
      positivity
    have hfactor :
        1 / (((2 * k).factorial : ℝ) * ((2 * k + 1).factorial : ℝ) * 2 * (4 : ℝ) ^ (2 * k)) *
          z ^ (2 * k) +
        -1 / (((2 * k + 1).factorial : ℝ) * ((2 * k + 2).factorial : ℝ) * 2 * (4 : ℝ) ^ (2 * k + 1))
        *
          z ^ (2 * k + 1) =
        (z ^ (2 * k) /
          (((2 * k).factorial : ℝ) * ((2 * k + 1).factorial : ℝ) * 2 * (4 : ℝ) ^ (2 * k))) *
          (1 - z / (4 * ((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 2 : ℕ) : ℝ))) := by
      rw [hfac2, hfac1, hpow, hzpow]
      have hne1 : ((2 * k).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2 * k)
      have hne2 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne3 : ((2 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne4 : (4 : ℝ) ^ (2 * k) ≠ 0 := by positivity
      field_simp [hne1, hne2, hne3, hne4]; ring
    rw [hfactor]
    refine mul_nonneg (div_nonneg (pow_nonneg hz0 _) (le_of_lt hden_pos)) ?_
    rw [sub_nonneg, div_le_one (by positivity)]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast; nlinarith
  have htsum_ge : (∑ j ∈ Finset.range 4, besselJ1Term z j) ≤ besselJ1Sq z := by
    unfold besselJ1Sq
    have hsplit := (summable_besselJ1Term z).sum_add_tsum_nat_add 4
    have htail_nn : 0 ≤ ∑' n : ℕ, besselJ1Term z (n + 4) := by
      have hsum_sh : Summable (fun n : ℕ => besselJ1Term z (n + 4)) :=
        (summable_nat_add_iff 4).mpr (summable_besselJ1Term z)
      have heven : Summable (fun k : ℕ => besselJ1Term z (2 * (k + 2))) :=
        (summable_besselJ1Term z).comp_injective
          (show Function.Injective (fun k : ℕ => 2 * (k + 2)) from
            fun a b hab => by dsimp only at hab; omega)
      have hodd : Summable (fun k : ℕ => besselJ1Term z (2 * (k + 2) + 1)) :=
        (summable_besselJ1Term z).comp_injective
          (show Function.Injective (fun k : ℕ => 2 * (k + 2) + 1) from
            fun a b hab => by dsimp only at hab; omega)
      have hpair_sum : (∑' n : ℕ, besselJ1Term z (n + 4)) =
          ∑' k : ℕ, (besselJ1Term z (2 * (k + 2)) + besselJ1Term z (2 * (k + 2) + 1)) := by
        rw [heven.tsum_add hodd]
        have hpart : ∀ N : ℕ, (∑ n ∈ Finset.range (2 * N), besselJ1Term z (n + 4)) =
            (∑ k ∈ Finset.range N, besselJ1Term z (2 * (k + 2))) +
            (∑ k ∈ Finset.range N, besselJ1Term z (2 * (k + 2) + 1)) := by
          intro N
          induction N with
          | zero => simp
          | succ N ih =>
              rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ,
                Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
              have h1 : 2 * N + 4 = 2 * (N + 2) := by omega
              have h2 : 2 * N + 1 + 4 = 2 * (N + 2) + 1 := by omega
              rw [h1, h2]; ring
        have ht1 := (hsum_sh.hasSum.tendsto_sum_nat).comp
          (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩ :
            Filter.Tendsto (fun N : ℕ => 2 * N) Filter.atTop Filter.atTop)
        have ht2 := (heven.hasSum.tendsto_sum_nat).add (hodd.hasSum.tendsto_sum_nat)
        exact tendsto_nhds_unique ht1 (ht2.congr fun N => (hpart N).symm)
      rw [hpair_sum]
      exact tsum_nonneg fun k => hpair (k + 2) (by omega)
    linarith
  have hpoly : (∑ j ∈ Finset.range 4, besselJ1Term z j) =
      1 / 2 - z / 16 + z ^ 2 / 384 - z ^ 3 / 18432 := by
    simp [Finset.sum_range_succ, besselJ1Term, Nat.factorial]; ring
  have hpoly_ge : (1 / 20 : ℝ) ≤ 1 / 2 - z / 16 + z ^ 2 / 384 - z ^ 3 / 18432 := by
    have hid : 1 / 2 - z / 16 + z ^ 2 / 384 - z ^ 3 / 18432 - 1496 / 18432 =
        (10 - z) * ((z - 19) ^ 2 + 411) / 18432 := by ring
    have hnn : 0 ≤ (10 - z) * ((z - 19) ^ 2 + 411) / 18432 :=
      div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by norm_num)
    linarith
  linarith

/-- **Stage 2 Exact 4-Line Stretched Bessel-Volterra Identity & Strict Negativity:**
For ANY `m ∈ (0, 1)`, ANY stretch factor `β > 1`, and ANY `t ≥ 0` with
`4 * m * (1 - m) * (β * t)^2 ≤ 10`:
`h_β'(t) + h_β(t) - (h_β * h_β)'(t) = -(β - 1) * cuspIntegrand m (β * t) < 0`! -/
theorem stretched_cuspH_volterra_neg {m β t : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hβ : 1 < β) (ht : 0 ≤ t) (hz10 : 4 * m * (1 - m) * (β * t) ^ 2 ≤ 10) :
    let h : ℝ → ℝ := fun u => cuspH m (β * u)
    let h' : ℝ → ℝ := fun u => -β * cuspIntegrand m (β * u)
    h' t + h t - (h 0 * h t + ∫ u in (0 : ℝ)..t, h' u * h (t - u)) =
      -(β - 1) * cuspIntegrand m (β * t) ∧
    h' t + h t - (h 0 * h t + ∫ u in (0 : ℝ)..t, h' u * h (t - u)) < 0 := by
  dsimp only
  have hcov : (∫ u in (0 : ℝ)..t, (-β * cuspIntegrand m (β * u)) * cuspH m (β * (t - u))) =
      ∫ v in (0 : ℝ)..(β * t), (-cuspIntegrand m v) * cuspH m (β * t - v) := by
    let g : ℝ → ℝ := fun v => (-cuspIntegrand m v) * cuspH m (β * t - v)
    have hg_cont : Continuous g :=
      (continuous_cuspIntegrand_u m).neg.mul
        ((continuous_cuspH m).comp (continuous_const.sub continuous_id))
    let F : ℝ → ℝ := fun x => ∫ v in (0 : ℝ)..x, g v
    have hF_deriv : ∀ x : ℝ, HasDerivAt F (g x) x := fun x =>
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 x)
        (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
    have hcomp_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun x => F (β * x))
          ((-β * cuspIntegrand m (β * u)) * cuspH m (β * (t - u))) u := by
      intro u _
      have hlin : HasDerivAt (fun x : ℝ => β * x) β u :=
        ((hasDerivAt_id' u).const_mul β).congr_deriv (by ring)
      refine ((hF_deriv (β * u)).comp u hlin).congr_deriv ?_
      dsimp [g]; rw [show β * t - β * u = β * (t - u) by ring]; ring
    have hcont_u : Continuous (fun u : ℝ =>
        (-β * cuspIntegrand m (β * u)) * cuspH m (β * (t - u))) :=
      (continuous_const.mul ((continuous_cuspIntegrand_u m).comp
        (continuous_const.mul continuous_id))).mul
        ((continuous_cuspH m).comp (continuous_const.mul (continuous_const.sub continuous_id)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv
      (hcont_u.intervalIntegrable 0 t)
    rw [hftc]; dsimp [F]; rw [mul_zero, intervalIntegral.integral_same, sub_zero]
  have hvol := cuspH_volterra_deriv (le_of_lt hm0) (le_of_lt hm1) (β * t)
  have h0 : cuspH m (β * 0) = m := by rw [mul_zero, cuspH_zero]
  have hid : -β * cuspIntegrand m (β * t) + cuspH m (β * t) -
      (cuspH m (β * 0) * cuspH m (β * t) +
        ∫ u in (0 : ℝ)..t, (-β * cuspIntegrand m (β * u)) * cuspH m (β * (t - u))) =
      -(β - 1) * cuspIntegrand m (β * t) := by
    rw [hcov, h0]; linarith
  refine ⟨hid, ?_⟩
  rw [hid]
  have hj1_pos : 0 < besselJ1Sq (4 * m * (1 - m) * (β * t) ^ 2) :=
    lt_of_lt_of_le (by norm_num) (besselJ1Sq_ge_one_twentieth_of_le_ten (by positivity) hz10)
  have hint_pos : 0 < cuspIntegrand m (β * t) := by
    have _ := ht
    unfold cuspIntegrand
    have h1mm : 0 < 1 - m := by linarith
    positivity
  nlinarith

/-- Explicit uniform Lipschitz bound `|besselJ1Sq b - besselJ1Sq a| ≤ 20 * |b - a|` on `[0, 10]`. -/
private lemma besselJ1Sq_lip_on_ten {a b : ℝ} (ha0 : 0 ≤ a) (ha10 : a ≤ 10)
    (hb0 : 0 ≤ b) (hb10 : b ≤ 10) :
    |besselJ1Sq b - besselJ1Sq a| ≤ 20 * |b - a| := by
  have hsub : besselJ1Sq b - besselJ1Sq a =
      ∑' k : ℕ, (besselJ1Term b k - besselJ1Term a k) := by
    unfold besselJ1Sq
    exact ((summable_besselJ1Term b).tsum_sub (summable_besselJ1Term a)).symm
  have hpow_diff : ∀ k : ℕ, |b ^ k - a ^ k| ≤ (k : ℝ) * (10 : ℝ) ^ (k - 1) * |b - a| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hstep : b ^ (k + 1) - a ^ (k + 1) = (b - a) * b ^ k + a * (b ^ k - a ^ k) := by
          rw [pow_succ, pow_succ]; ring
        rw [hstep]
        have htri := abs_add_le ((b - a) * b ^ k) (a * (b ^ k - a ^ k))
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hb0 k), abs_of_nonneg ha0] at htri
        have hbk : b ^ k ≤ 10 ^ k := pow_le_pow_left₀ hb0 hb10 k
        have h1 : |b - a| * b ^ k ≤ 10 ^ k * |b - a| := by
          have := mul_le_mul_of_nonneg_left hbk (abs_nonneg (b - a)); linarith
        cases k with
        | zero => simp
        | succ j =>
            have h2 : a * |b ^ (j + 1) - a ^ (j + 1)| ≤
                ((j + 1 : ℕ) : ℝ) * 10 ^ (j + 1) * |b - a| := by
              have hmul1 := mul_le_mul_of_nonneg_left ih ha0
              simp only [Nat.add_sub_cancel] at hmul1
              have hmul2 : a * (((j + 1 : ℕ) : ℝ) * 10 ^ j * |b - a|) ≤
                  10 * (((j + 1 : ℕ) : ℝ) * 10 ^ j * |b - a|) :=
                mul_le_mul_of_nonneg_right ha10 (by positivity)
              have hpow : 10 * (((j + 1 : ℕ) : ℝ) * 10 ^ j * |b - a|) =
                  ((j + 1 : ℕ) : ℝ) * 10 ^ (j + 1) * |b - a| := by rw [pow_succ]; ring
              linarith
            have hsum : 10 ^ (j + 1) * |b - a| + ((j + 1 : ℕ) : ℝ) * 10 ^ (j + 1) * |b - a| =
                ((j : ℝ) + 1 + 1) * 10 ^ (j + 1) * |b - a| := by push_cast; ring
            simpa [Nat.add_sub_cancel] using le_trans htri (by linarith)
  have hterm : ∀ k : ℕ, ‖besselJ1Term b k - besselJ1Term a k‖ ≤
      ((5 / 2 : ℝ) ^ k / (k.factorial : ℝ)) * |b - a| := by
    intro k
    rw [Real.norm_eq_abs]
    unfold besselJ1Term
    rw [← mul_sub, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow]
    have hden_pos : 0 < (k.factorial : ℝ) * ((k + 1).factorial : ℝ) * 2 * (4 : ℝ) ^ k := by
      have : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have : (0 : ℝ) < ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
      positivity
    rw [abs_of_pos hden_pos]
    cases k with
    | zero => simp
    | succ j =>
        have hpd := hpow_diff (j + 1)
        simp only [Nat.add_sub_cancel] at hpd
        have hfac : ((j + 2).factorial : ℝ) = ((j + 2 : ℕ) : ℝ) * ((j + 1).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ (j + 1)
        have h1 : 1 / (((j + 1).factorial : ℝ) * ((j + 2).factorial : ℝ) * 2 * (4 : ℝ) ^ (j + 1)) *
            |b ^ (j + 1) - a ^ (j + 1)| ≤
            1 / (((j + 1).factorial : ℝ) * ((j + 2).factorial : ℝ) * 2 * (4 : ℝ) ^ (j + 1)) *
              (((j + 1 : ℕ) : ℝ) * 10 ^ j * |b - a|) :=
          mul_le_mul_of_nonneg_left hpd (by positivity)
        have hle_coef : (((j + 1 : ℕ) : ℝ) * 10 ^ j) /
            (((j + 1).factorial : ℝ) * ((j + 2).factorial : ℝ) * 2 * (4 : ℝ) ^ (j + 1)) ≤
            (5 / 2 : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
          have h52 : (5 / 2 : ℝ) = 10 / 4 := by norm_num
          rw [h52, div_pow, div_le_div_iff₀ hden_pos (by positivity)]
          have h10 : (10 : ℝ) ^ (j + 1) = 10 * 10 ^ j := by rw [pow_succ]; ring
          have hj_le : ((j + 1 : ℕ) : ℝ) ≤ ((j + 2).factorial : ℝ) := by
            rw [hfac]
            have h2 : (1 : ℝ) ≤ ((j + 1).factorial : ℝ) := by
              exact_mod_cast Nat.factorial_pos (j + 1)
            have h3 : ((j + 1 : ℕ) : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
            nlinarith
          have h4ne : (4 : ℝ) ^ (j + 1) ≠ 0 := by positivity
          have hrhs : 10 * 10 ^ j / (4 : ℝ) ^ (j + 1) *
              (((j + 1).factorial : ℝ) * ((j + 1 + 1).factorial : ℝ) * 2 * (4 : ℝ) ^ (j + 1)) =
              20 * ((j + 2).factorial : ℝ) * (10 ^ j * ((j + 1).factorial : ℝ)) := by
            field_simp [h4ne]; ring
          rw [h10, hrhs]
          have hfac1 : ((j + 1 : ℕ) : ℝ) ≤ 20 * ((j + 2).factorial : ℝ) := by linarith
          have hprod_nn : 0 ≤ 10 ^ j * ((j + 1).factorial : ℝ) := by positivity
          have hmul := mul_le_mul_of_nonneg_right hfac1 hprod_nn
          linarith [show ((j + 1 : ℕ) : ℝ) * 10 ^ j * ((j + 1).factorial : ℝ) =
            ((j + 1 : ℕ) : ℝ) * (10 ^ j * ((j + 1).factorial : ℝ)) by ring]
        have hrew : 1 / (((j + 1).factorial : ℝ) * ((j + 2).factorial : ℝ) * 2 * (4 : ℝ) ^ (j +
          1)) *
            (((j + 1 : ℕ) : ℝ) * 10 ^ j * |b - a|) =
            (((j + 1 : ℕ) : ℝ) * 10 ^ j) /
              (((j + 1).factorial : ℝ) * ((j + 2).factorial : ℝ) * 2 * (4 : ℝ) ^ (j + 1)) *
              |b - a| := by ring
        have h2 := mul_le_mul_of_nonneg_right hle_coef (abs_nonneg (b - a))
        linarith
  have hsum_maj : Summable (fun k : ℕ => ((5 / 2 : ℝ) ^ k / (k.factorial : ℝ)) * |b - a|) :=
    (Real.summable_pow_div_factorial (5 / 2 : ℝ)).mul_right _
  have hnorm_le : |besselJ1Sq b - besselJ1Sq a| ≤
      ∑' k : ℕ, ((5 / 2 : ℝ) ^ k / (k.factorial : ℝ)) * |b - a| := by
    rw [hsub]
    calc |∑' k : ℕ, (besselJ1Term b k - besselJ1Term a k)|
        = ‖∑' k : ℕ, (besselJ1Term b k - besselJ1Term a k)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖besselJ1Term b k - besselJ1Term a k‖ :=
            norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ =>
              norm_nonneg _) hterm hsum_maj)
      _ ≤ ∑' k : ℕ, ((5 / 2 : ℝ) ^ k / (k.factorial : ℝ)) * |b - a| :=
            (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum_maj).tsum_le_tsum
              hterm hsum_maj
  have htsum_exp : (∑' k : ℕ, (5 / 2 : ℝ) ^ k / (k.factorial : ℝ)) = Real.exp (5 / 2 : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [tsum_mul_right, htsum_exp] at hnorm_le
  have hexp_le20 : Real.exp (5 / 2 : ℝ) ≤ 20 := by
    have h1' : Real.exp (-(1 / 4 : ℝ)) ≥ 3 / 4 := by
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    have h2' : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
      have hprod : Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (1 / 4 : ℝ)]
    have hpow10 : Real.exp (5 / 2 : ℝ) = Real.exp (1 / 4 : ℝ) ^ 10 := by
      have h10 : (5 / 2 : ℝ) = (10 : ℕ) * (1 / 4 : ℝ) := by norm_num
      rw [h10, Real.exp_nat_mul]
    rw [hpow10]
    have hle10 : Real.exp (1 / 4 : ℝ) ^ 10 ≤ (4 / 3 : ℝ) ^ 10 :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h2' 10
    have hnum : (4 / 3 : ℝ) ^ 10 ≤ 20 := by norm_num
    linarith
  nlinarith [abs_nonneg (b - a)]

/-- Uniform upper and Lipschitz bounds on `cuspIntegrand m` across ALL `m ∈ [0, 1]` and
`t ∈ [0, 31 / 10]` (independent of `m`!). -/
private lemma cuspIntegrand_uniform_bounds {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    (∀ t ∈ Set.Icc (0 : ℝ) (31 / 10),
      0 ≤ cuspIntegrand m t ∧ cuspIntegrand m t ≤ Real.exp 4) ∧
    (∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) (31 / 10) → b ∈ Set.Icc (0 : ℝ) (31 / 10) →
      |cuspIntegrand m b - cuspIntegrand m a| ≤ 80 * Real.exp 4 * |b - a|) := by
  have h1mm : 0 ≤ 1 - m := by linarith
  have hm_prod : 4 * m * (1 - m) ≤ 1 := by nlinarith [sq_nonneg (2 * m - 1)]
  have hz10 : ∀ t ∈ Set.Icc (0 : ℝ) (31 / 10), 4 * m * (1 - m) * t ^ 2 ≤ 10 := fun t ht => by
    have hsq : t ^ 2 ≤ (31 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
    nlinarith [sq_nonneg t]
  have hexp_le : ∀ t ∈ Set.Icc (0 : ℝ) (31 / 10), Real.exp (-(1 - 2 * m) * t) ≤ Real.exp 4 :=
    fun t ht => Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2])
  have hj1_bounds : ∀ t ∈ Set.Icc (0 : ℝ) (31 / 10),
      0 ≤ besselJ1Sq (4 * m * (1 - m) * t ^ 2) ∧ besselJ1Sq (4 * m * (1 - m) * t ^ 2) ≤ 1 / 2 := by
    intro t ht
    have h0 : 0 ≤ 4 * m * (1 - m) * t ^ 2 := by positivity
    have h10 := hz10 t ht
    refine ⟨le_trans (by norm_num) (besselJ1Sq_ge_one_twentieth_of_le_ten h0 h10), ?_⟩
    have h3 := besselJ1Sq_le_partial3 h0 (by linarith)
    nlinarith
  refine ⟨fun t ht => ?_, fun a b ha hb => ?_⟩
  · unfold cuspIntegrand
    have hj := hj1_bounds t ht
    have he := hexp_le t ht
    refine ⟨mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm0) h1mm)
      (le_of_lt (Real.exp_pos _))) hj.1, ?_⟩
    have h1 : 2 * m * (1 - m) ≤ 1 / 2 := by linarith
    have h2 : 2 * m * (1 - m) * Real.exp (-(1 - 2 * m) * t) ≤ (1 / 2 : ℝ) * Real.exp 4 :=
      mul_le_mul h1 he (le_of_lt (Real.exp_pos _)) (by norm_num)
    have h3 := mul_le_mul h2 hj.2 hj.1 (by positivity)
    linarith [Real.exp_pos 4]
  · unfold cuspIntegrand
    let f1 : ℝ → ℝ := fun t => Real.exp (-(1 - 2 * m) * t)
    let f2 : ℝ → ℝ := fun t => besselJ1Sq (4 * m * (1 - m) * t ^ 2)
    have hrew : 2 * m * (1 - m) * f1 b * f2 b - 2 * m * (1 - m) * f1 a * f2 a =
        2 * m * (1 - m) * ((f1 b - f1 a) * f2 b + f1 a * (f2 b - f2 a)) := by ring
    rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
    have hf1_lip : |f1 b - f1 a| ≤ Real.exp 4 * |b - a| := by
      have hderiv : ∀ s ∈ Set.uIcc a b, HasDerivAt f1 (-(1 - 2 * m) * f1 s) s := fun s _ =>
        (((hasDerivAt_id' s).const_mul (-(1 - 2 * m))).exp).congr_deriv (by ring)
      have hcont : Continuous (fun s => -(1 - 2 * m) * f1 s) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable a b)
      rw [← hftc]
      have hbd : ∀ s ∈ Set.uIoc a b, ‖-(1 - 2 * m) * f1 s‖ ≤ Real.exp 4 := by
        intro s hs
        have hsIcc : s ∈ Set.Icc (0 : ℝ) (31 / 10) :=
          Set.uIcc_subset_Icc ha hb (Set.uIoc_subset_uIcc hs)
        rw [Real.norm_eq_abs, abs_mul, abs_neg]
        have hf1s_pos : 0 < f1 s := Real.exp_pos _
        rw [abs_of_pos hf1s_pos]
        have h12 : |1 - 2 * m| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hle : f1 s ≤ Real.exp 4 := hexp_le s hsIcc
        have hmul := mul_le_mul_of_nonneg_right h12 (le_of_lt hf1s_pos)
        linarith
      simpa [Real.norm_eq_abs, abs_sub_comm] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) hbd
    have hf2_lip : |f2 b - f2 a| ≤ 140 * |b - a| := by
      have hlip := besselJ1Sq_lip_on_ten (by positivity) (hz10 a ha) (by positivity) (hz10 b hb)
      have hdiff : |4 * m * (1 - m) * b ^ 2 - 4 * m * (1 - m) * a ^ 2| ≤ 7 * |b - a| := by
        have hba0 : 0 ≤ b + a := by linarith [ha.1, hb.1]
        have hba_le : b + a ≤ 7 := by linarith [ha.2, hb.2]
        rw [show 4 * m * (1 - m) * b ^ 2 - 4 * m * (1 - m) * a ^ 2 =
            (4 * m * (1 - m) * (b + a)) * (b - a) by ring, abs_mul,
          abs_of_nonneg (by positivity)]
        have hba : 4 * m * (1 - m) * (b + a) ≤ 7 :=
          (mul_le_mul_of_nonneg_right hm_prod hba0).trans (by linarith)
        exact mul_le_mul_of_nonneg_right hba (abs_nonneg (b - a))
      dsimp [f2]; linarith
    have htri := abs_add_le ((f1 b - f1 a) * f2 b) (f1 a * (f2 b - f2 a))
    rw [abs_mul, abs_mul, abs_of_nonneg (hj1_bounds b hb).1,
      abs_of_pos (Real.exp_pos _)] at htri
    have h1 : |f1 b - f1 a| * f2 b ≤ Real.exp 4 * |b - a| * (1 / 2 : ℝ) :=
      mul_le_mul hf1_lip (hj1_bounds b hb).2 (hj1_bounds b hb).1 (by positivity)
    have h2 : f1 a * |f2 b - f2 a| ≤ Real.exp 4 * (140 * |b - a|) :=
      mul_le_mul (hexp_le a ha) hf2_lip (abs_nonneg _) (le_of_lt (Real.exp_pos _))
    dsimp only [f1, f2] at h1 h2
    have hcoef : 2 * m * (1 - m) ≤ 1 / 2 := by linarith
    have htot : |(f1 b - f1 a) * f2 b + f1 a * (f2 b - f2 a)| ≤ 160 * Real.exp 4 * |b - a| := by
      have hnn : 0 ≤ Real.exp 4 * |b - a| := by positivity
      linarith
    have hmul := mul_le_mul hcoef htot (abs_nonneg _) (by norm_num)
    linarith [show (1 / 2 : ℝ) * (160 * Real.exp 4 * |b - a|) = 80 * Real.exp 4 * |b - a| by ring]

/-- **Global Nonnegativity at the Bessel Fold (`∀ m ∈ [0, 1], 0 ≤ cuspH m t0Star`):**
Since `besselJ0Sq` is antitone on `[0, 10]` and vanishes at `j01^2`, `m ↦ cuspH m t0Star` increases
on `[0, 1 - mStar]`, decreases on `[1 - mStar, mStar]`, and increases on `[mStar, 1]`, attaining its
global minimum `0` at `m = 0` and `m = mStar`! -/
lemma cuspH_nonneg_at_fold {j01 mStar : ℝ}
    (hj_mem : j01 ∈ Set.Ioo (240 / 100 : ℝ) (241 / 100)) (hj_zero : besselJ0 j01 = 0)
    (hm_mem : mStar ∈ Set.Ioo (1 / 2 : ℝ) (4 / 5))
    (hH_zero : cuspH mStar (j01 / (2 * Real.sqrt (mStar * (1 - mStar)))) = 0) :
    let t0Star : ℝ := j01 / (2 * Real.sqrt (mStar * (1 - mStar)))
    t0Star < 31 / 10 ∧ ∀ m ∈ Set.Icc (0 : ℝ) 1, 0 ≤ cuspH m t0Star := by
  set t0Star : ℝ := j01 / (2 * Real.sqrt (mStar * (1 - mStar)))
  have hprod_lo : (16 / 100 : ℝ) < mStar * (1 - mStar) := by nlinarith [hm_mem.1, hm_mem.2]
  have hsq_pos : 0 < Real.sqrt (mStar * (1 - mStar)) := Real.sqrt_pos.mpr (by linarith)
  have hsq_ge : (4 / 10 : ℝ) < Real.sqrt (mStar * (1 - mStar)) := by
    have hsq : Real.sqrt (mStar * (1 - mStar)) ^ 2 = mStar * (1 - mStar) :=
      Real.sq_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg (mStar * (1 - mStar))]
  have ht0_pos : 0 < t0Star := div_pos (by linarith [hj_mem.1]) (by positivity)
  have ht0_lt : t0Star < 31 / 10 := by
    dsimp [t0Star]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [hj_mem.2, hsq_ge]
  refine ⟨ht0_lt, fun m hm => ?_⟩
  have hpin_sq : 4 * mStar * (1 - mStar) * t0Star ^ 2 = j01 ^ 2 := by
    have h1 : 2 * Real.sqrt (mStar * (1 - mStar)) * t0Star = j01 := by
      dsimp [t0Star]; field_simp [ne_of_gt hsq_pos]
    have hsq : Real.sqrt (mStar * (1 - mStar)) ^ 2 = mStar * (1 - mStar) :=
      Real.sq_sqrt (by linarith)
    have h2 : (2 * Real.sqrt (mStar * (1 - mStar)) * t0Star) ^ 2 = j01 ^ 2 := by rw [h1]
    nlinarith
  have hj0sq_anti : AntitoneOn besselJ0Sq (Set.Icc (0 : ℝ) 10) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 10)
      continuous_besselJ0Sq.continuousOn
      (fun z _ => (hasDerivAt_besselJ0Sq z).differentiableAt.differentiableWithinAt)
      (fun z hz => ?_)
    have hzIcc : z ∈ Set.Icc (0 : ℝ) 10 := interior_subset hz
    rw [(hasDerivAt_besselJ0Sq z).deriv]
    have hpos := besselJ1Sq_ge_one_twentieth_of_le_ten hzIcc.1 hzIcc.2
    linarith
  have hz_le10 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 4 * x * (1 - x) * t0Star ^ 2 ≤ 10 := fun x hx => by
    have h1 : 4 * x * (1 - x) ≤ 1 := by nlinarith [sq_nonneg (2 * x - 1)]
    have h2 : t0Star ^ 2 ≤ (31 / 10 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt ht0_pos) (le_of_lt ht0_lt) 2
    nlinarith [sq_nonneg t0Star]
  have hj0_zero : besselJ0Sq (j01 ^ 2) = 0 := hj_zero
  have hj01_mem : j01 ^ 2 ∈ Set.Icc (0 : ℝ) 10 :=
    ⟨sq_nonneg j01, by nlinarith [hj_mem.1, hj_mem.2]⟩
  have hH0 : cuspH 0 t0Star = 0 := by
    unfold cuspH cuspIntegrand; simp
  have hmono1 : MonotoneOn (fun x => cuspH x t0Star) (Set.Icc 0 (1 - mStar)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 - mStar))
      (fun x _ => (hasDerivAt_cuspH_m x t0Star).continuousAt.continuousWithinAt)
      (fun x _ => (hasDerivAt_cuspH_m x t0Star).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    have hxIcc : x ∈ Set.Icc 0 (1 - mStar) := interior_subset hx
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hxIcc.1, by linarith [hxIcc.2, hm_mem.1]⟩
    rw [(hasDerivAt_cuspH_m x t0Star).deriv]
    have hz_le : 4 * x * (1 - x) * t0Star ^ 2 ≤ j01 ^ 2 := by
      rw [← hpin_sq]
      have hprod : x * (1 - x) ≤ mStar * (1 - mStar) := by
        have hid : mStar * (1 - mStar) - x * (1 - x) = (mStar - x) * (1 - mStar - x) := by ring
        nlinarith [hxIcc.1, hxIcc.2, hm_mem.1, hm_mem.2]
      nlinarith [sq_nonneg t0Star]
    have hj_ge : 0 ≤ besselJ0Sq (4 * x * (1 - x) * t0Star ^ 2) := by
      rw [← hj0_zero]
      have hx0 : 0 ≤ x := hx01.1
      have h1mx : 0 ≤ 1 - x := by linarith [hx01.2]
      exact hj0sq_anti ⟨by positivity, hz_le10 x hx01⟩ hj01_mem hz_le
    exact mul_nonneg (le_of_lt (Real.exp_pos _)) hj_ge
  have hanti2 : AntitoneOn (fun x => cuspH x t0Star) (Set.Icc (1 - mStar) mStar) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (1 - mStar) mStar)
      (fun x _ => (hasDerivAt_cuspH_m x t0Star).continuousAt.continuousWithinAt)
      (fun x _ => (hasDerivAt_cuspH_m x t0Star).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    have hxIcc : x ∈ Set.Icc (1 - mStar) mStar := interior_subset hx
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hxIcc.1, hm_mem.2], by linarith [hxIcc.2, hm_mem.2]⟩
    rw [(hasDerivAt_cuspH_m x t0Star).deriv]
    have hz_ge : j01 ^ 2 ≤ 4 * x * (1 - x) * t0Star ^ 2 := by
      rw [← hpin_sq]
      have hprod : mStar * (1 - mStar) ≤ x * (1 - x) := by
        have hid : x * (1 - x) - mStar * (1 - mStar) = (mStar - x) * (x - (1 - mStar)) := by ring
        nlinarith [hxIcc.1, hxIcc.2]
      nlinarith [sq_nonneg t0Star]
    have hj_le : besselJ0Sq (4 * x * (1 - x) * t0Star ^ 2) ≤ 0 := by
      rw [← hj0_zero]
      have hx0 : 0 ≤ x := hx01.1
      have h1mx : 0 ≤ 1 - x := by linarith [hx01.2]
      exact hj0sq_anti hj01_mem ⟨by positivity, hz_le10 x hx01⟩ hz_ge
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) hj_le
  have hmono3 : MonotoneOn (fun x => cuspH x t0Star) (Set.Icc mStar 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc mStar 1)
      (fun x _ => (hasDerivAt_cuspH_m x t0Star).continuousAt.continuousWithinAt)
      (fun x _ => (hasDerivAt_cuspH_m x t0Star).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    have hxIcc : x ∈ Set.Icc mStar 1 := interior_subset hx
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hxIcc.1, hm_mem.1], hxIcc.2⟩
    rw [(hasDerivAt_cuspH_m x t0Star).deriv]
    have hz_le : 4 * x * (1 - x) * t0Star ^ 2 ≤ j01 ^ 2 := by
      rw [← hpin_sq]
      have hprod : x * (1 - x) ≤ mStar * (1 - mStar) := by
        have hid : mStar * (1 - mStar) - x * (1 - x) = (x - mStar) * (x - (1 - mStar)) := by ring
        nlinarith [hxIcc.1, hxIcc.2, hm_mem.1]
      nlinarith [sq_nonneg t0Star]
    have hj_ge : 0 ≤ besselJ0Sq (4 * x * (1 - x) * t0Star ^ 2) := by
      rw [← hj0_zero]
      have hx0 : 0 ≤ x := hx01.1
      have h1mx : 0 ≤ 1 - x := by linarith [hx01.2]
      exact hj0sq_anti ⟨by positivity, hz_le10 x hx01⟩ hj01_mem hz_le
    exact mul_nonneg (le_of_lt (Real.exp_pos _)) hj_ge
  rcases le_total m (1 - mStar) with hm1 | hm1
  · have := hmono1 ⟨le_rfl, by linarith [hm_mem.2]⟩ ⟨hm.1, hm1⟩ hm.1
    linarith [hH0]
  · rcases le_total m mStar with hm2 | hm2
    · have := hanti2 ⟨hm1, hm2⟩ ⟨by linarith [hm_mem.1], le_rfl⟩ hm2
      linarith [hH_zero]
    · have := hmono3 ⟨le_rfl, by linarith [hm_mem.2]⟩ ⟨hm2, hm.2⟩ hm2
      linarith [hH_zero]


/-! ### Part IV: Grid One-Sided Channels, Hockey-Stick Functional & Blackwell Bridge -/

private lemma sum_fin_succ_split (N : ℕ) (f : Fin (N + 1) → ℝ) :
    (∑ i : Fin (N + 1), f i) = (∑ j : Fin N, f ⟨j.val, by omega⟩) + f ⟨N, by omega⟩ := by
  let g : ℕ → ℝ := fun n => if h : n < N + 1 then f ⟨n, h⟩ else 0
  have h1 : (∑ i : Fin (N + 1), f i) = ∑ i : Fin (N + 1), g i.val :=
    Finset.sum_congr rfl fun i _ => by simp only [g, i.isLt, ↓reduceDIte]
  have h2 : (∑ j : Fin N, f ⟨j.val, by omega⟩) = ∑ j : Fin N, g j.val :=
    Finset.sum_congr rfl fun j _ => by simp only [g, show j.val < N + 1 by omega, ↓reduceDIte]
  rw [h1, h2, Fin.sum_univ_eq_sum_range g (N + 1), Fin.sum_univ_eq_sum_range g N,
    Finset.sum_range_succ]
  simp only [g, Nat.lt_succ_self, ↓reduceDIte]

private lemma sum_Ico_telesc_cusp (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    (∑ n ∈ Finset.Ico a b, (f n - f (n + 1))) = f a - f b := by
  induction b with
  | zero =>
      have ha : a = 0 := by omega
      subst ha; simp
  | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
        rw [Finset.sum_Ico_succ_top hab', ih hab']; ring

private lemma sum_range_telesc_cusp (f : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, (f n - f (n + 1))) = f 0 - f N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

/-- Non-increasing survival tail on the grid `{0, 1, ..., M}` with `v 0 = 1` and `v (M + 1) = 0`. -/
structure IsGridTail (M : ℕ) (v : ℕ → ℝ) : Prop where
  v0 : v 0 = 1
  vM1 : v (M + 1) = 0
  anti : ∀ k : ℕ, k ≤ M → 0 ≤ v (k + 1) ∧ v (k + 1) ≤ v k

lemma IsGridTail.le_of_le {M : ℕ} {v : ℕ → ℝ} (hv : IsGridTail M v) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ M + 1) : v j ≤ v i := by
  induction j with
  | zero =>
      have hi : i = 0 := by omega
      subst hi; exact le_rfl
  | succ j ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact le_trans (hv.anti j (by omega)).2 (ih (by omega) (by omega))

lemma IsGridTail.nonneg {M : ℕ} {v : ℕ → ℝ} (hv : IsGridTail M v) {k : ℕ} (hk : k ≤ M + 1) :
    0 ≤ v k := by
  rw [← hv.vM1]
  exact hv.le_of_le hk le_rfl

/-- One-sided grid channel on `Fin (M + 2)`: symbols `0..M` sit at LLR `k * h` with
`P k = v k - v (k + 1)` and `Q k = exp (-k * h) * P k`, while symbol `M + 1` is the pure-`Q`
atom `(0, TV)`. -/
noncomputable def gridUpperChan (M : ℕ) (h : ℝ) (hh : 0 < h) (v : ℕ → ℝ) (hv : IsGridTail M v) :
    BinChan (Fin (M + 2)) where
  P i := if i.val ≤ M then v i.val - v (i.val + 1) else 0
  Q i :=
    if i.val ≤ M then Real.exp (-((i.val : ℝ) * h)) * (v i.val - v (i.val + 1))
    else 1 - ∑ j : Fin (M + 1), Real.exp (-((j.val : ℝ) * h)) * (v j.val - v (j.val + 1))
  P_nonneg i := by
    split_ifs with hle
    · linarith [(hv.anti i.val hle).2]
    · exact le_rfl
  Q_nonneg i := by
    split_ifs with hle
    · exact mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith [(hv.anti i.val hle).2])
    · have hsum_le : (∑ j : Fin (M + 1),
            Real.exp (-((j.val : ℝ) * h)) * (v j.val - v (j.val + 1))) ≤
          ∑ j : Fin (M + 1), (v j.val - v (j.val + 1)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hexp : Real.exp (-((j.val : ℝ) * h)) ≤ 1 := by
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) j.val])
        have hdiff : 0 ≤ v j.val - v (j.val + 1) := by linarith [(hv.anti j.val (by omega)).2]
        nlinarith
      have htel : (∑ j : Fin (M + 1), (v j.val - v (j.val + 1))) = 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun n => v n - v (n + 1)) (M + 1),
          sum_range_telesc_cusp v (M + 1), hv.v0, hv.vM1, sub_zero]
      linarith
  sum_P := by
    rw [sum_fin_succ_split (M + 1)]
    have hlast : ¬ (M + 1 ≤ M) := by omega
    simp only [hlast, ↓reduceIte, add_zero]
    have hc : (∑ j : Fin (M + 1), if j.val ≤ M then v j.val - v (j.val + 1) else 0) =
        ∑ j : Fin (M + 1), (v j.val - v (j.val + 1)) :=
      Finset.sum_congr rfl fun j _ => by simp [show j.val ≤ M by omega]
    rw [hc, Fin.sum_univ_eq_sum_range (fun n => v n - v (n + 1)) (M + 1),
      sum_range_telesc_cusp v (M + 1), hv.v0, hv.vM1, sub_zero]
  sum_Q := by
    rw [sum_fin_succ_split (M + 1)]
    have hlast : ¬ (M + 1 ≤ M) := by omega
    simp only [hlast, ↓reduceIte]
    have hc : (∑ j : Fin (M + 1), if j.val ≤ M then
          Real.exp (-((j.val : ℝ) * h)) * (v j.val - v (j.val + 1))
        else 1 - ∑ l : Fin (M + 1), Real.exp (-((l.val : ℝ) * h)) * (v l.val - v (l.val + 1))) =
        ∑ j : Fin (M + 1), Real.exp (-((j.val : ℝ) * h)) * (v j.val - v (j.val + 1)) :=
      Finset.sum_congr rfl fun j _ => by simp [show j.val ≤ M by omega]
    rw [hc]; ring

lemma gridUpperChan_absCont {M : ℕ} {h : ℝ} (hh : 0 < h) {v : ℕ → ℝ} (hv : IsGridTail M v) :
    ∀ x : Fin (M + 2), (gridUpperChan M h hh v hv).Q x = 0 →
      (gridUpperChan M h hh v hv).P x = 0 := by
  intro x hx
  dsimp [gridUpperChan] at hx ⊢
  split_ifs with hle
  · simp only [hle, ↓reduceIte] at hx
    rcases mul_eq_zero.mp hx with he | hd
    · exact absurd he (ne_of_gt (Real.exp_pos _))
    · exact hd
  · rfl

/-- Exact Blackwell / hockey-stick functional `Λ(c, λ) = ∑ x, max 0 (c.P x - λ * c.Q x)`. -/
def hockeyStick {α : Type*} [Fintype α] (c : BinChan α) (lam : ℝ) : ℝ :=
  ∑ x : α, max 0 (c.P x - lam * c.Q x)

lemma hockeyStick_nonneg {α : Type*} [Fintype α] (c : BinChan α) (lam : ℝ) :
    0 ≤ hockeyStick c lam :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

lemma chanLorenz_le_hockeyStick {α : Type*} [Fintype α] (c : BinChan α)
    {x lam : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    chanLorenz c x ≤ lam * x + hockeyStick c lam := by
  refine csSup_le (chanLorenzSet_nonempty c hx0 hx1) ?_
  rintro s ⟨f, hf, hQ, rfl⟩
  have hsub : (∑ y : α, f y * c.P y) - lam * x =
      ∑ y : α, f y * (c.P y - lam * c.Q y) := by
    rw [← hQ, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hle : (∑ y : α, f y * (c.P y - lam * c.Q y)) ≤ hockeyStick c lam := by
    unfold hockeyStick
    refine Finset.sum_le_sum fun y _ => ?_
    have hf0 := (hf y).1
    have hf1 := (hf y).2
    rcases le_total 0 (c.P y - lam * c.Q y) with hpos | hneg
    · rw [max_eq_right hpos]; nlinarith
    · rw [max_eq_left hneg]; nlinarith
  linarith

/-- Restriction of a finite channel `c` with `Q x = 0 → P x = 0` to its positive-`Q` support,
preserving exact degradation equivalence in both directions. -/
private lemma exists_posQ_equiv {α : Type u} [Fintype α] (c : BinChan α)
    (hac : ∀ x, c.Q x = 0 → c.P x = 0) :
    ∃ (β : Type u) (_ : Fintype β) (d : BinChan β),
      (∀ y, 0 < d.Q y) ∧ Degrades c d ∧ Degrades d c := by
  classical
  let s : Finset α := Finset.univ.filter fun x => 0 < c.Q x
  have hs_ne : s.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hQ0 : ∀ x : α, c.Q x = 0 := fun x => by
      have hnot : ¬ (0 < c.Q x) := fun h => by
        have hmem : x ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩
        rw [hempty] at hmem; exact Finset.notMem_empty x hmem
      linarith [c.Q_nonneg x]
    have hsum := c.sum_Q
    simp [hQ0] at hsum
  obtain ⟨x₀, hx₀⟩ := hs_ne
  let β := {x : α // x ∈ s}
  have hsum_s_P : (∑ y : β, c.P y.val) = 1 := by
    have h1 : (∑ y : β, c.P y.val) = ∑ x ∈ s, c.P x :=
      Finset.sum_bij (fun y _ => y.val) (fun y _ => y.property)
        (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [h1, ← c.sum_P]
    dsimp only [s]; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hpos
    · rfl
    · have hQx : c.Q x = 0 := by linarith [c.Q_nonneg x]
      exact (hac x hQx).symm
  have hsum_s_Q : (∑ y : β, c.Q y.val) = 1 := by
    have h1 : (∑ y : β, c.Q y.val) = ∑ x ∈ s, c.Q x :=
      Finset.sum_bij (fun y _ => y.val) (fun y _ => y.property)
        (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [h1, ← c.sum_Q]
    dsimp only [s]; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hpos
    · rfl
    · linarith [c.Q_nonneg x]
  let d : BinChan β :=
    { P := fun y => c.P y.val
      Q := fun y => c.Q y.val
      P_nonneg := fun y => c.P_nonneg y.val
      Q_nonneg := fun y => c.Q_nonneg y.val
      sum_P := hsum_s_P
      sum_Q := hsum_s_Q }
  refine ⟨β, inferInstance, d, fun y => (Finset.mem_filter.mp y.property).2, ?_, ?_⟩
  · refine ⟨fun x y => if x ∈ s then (if x = y.val then 1 else 0)
        else (if y.val = x₀ then 1 else 0), ?_, ?_, ?_, ?_⟩
    · intro x y; dsimp only; split_ifs <;> norm_num
    · intro x
      by_cases hx : x ∈ s
      · simp only [hx, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨x, hx⟩]
        · simp
        · intro y _ hy; have : x ≠ y.val := fun h => hy (Subtype.ext h.symm); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hx, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨x₀, hx₀⟩]
        · simp
        · intro y _ hy; have : y.val ≠ x₀ := fun h => hy (Subtype.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
    · intro y
      have hterm : ∀ x : α, c.P x * (if x ∈ s then (if x = y.val then 1 else 0)
            else (if y.val = x₀ then 1 else 0)) =
          if x = y.val then c.P x else 0 := by
        intro x
        by_cases hx : x ∈ s
        · simp [hx]
        · have hQx : c.Q x = 0 := by
            have hnot : ¬ (0 < c.Q x) := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
            linarith [c.Q_nonneg x]
          have hPx : c.P x = 0 := hac x hQx
          simp [hPx]
      simp_rw [hterm]
      rw [Finset.sum_eq_single y.val]
      · simp [d]
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y
      have hterm : ∀ x : α, c.Q x * (if x ∈ s then (if x = y.val then 1 else 0)
            else (if y.val = x₀ then 1 else 0)) =
          if x = y.val then c.Q x else 0 := by
        intro x
        by_cases hx : x ∈ s
        · simp [hx]
        · have hQx : c.Q x = 0 := by
            have hnot : ¬ (0 < c.Q x) := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
            linarith [c.Q_nonneg x]
          simp [hQx]
      simp_rw [hterm]
      rw [Finset.sum_eq_single y.val]
      · simp [d]
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
  · refine ⟨fun y x => if y.val = x then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro y x; dsimp only; split_ifs <;> norm_num
    · intro y; simp
    · intro x
      by_cases hx : x ∈ s
      · rw [Finset.sum_eq_single ⟨x, hx⟩]
        · simp [d]
        · intro y _ hy; have : y.val ≠ x := fun h => hy (Subtype.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hQx : c.Q x = 0 := by
          have hnot : ¬ (0 < c.Q x) := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
          linarith [c.Q_nonneg x]
        rw [hac x hQx]
        exact (Finset.sum_eq_zero fun y _ => by
          have : y.val ≠ x := fun h => hx (h ▸ y.property)
          simp [this]).symm
    · intro x
      by_cases hx : x ∈ s
      · rw [Finset.sum_eq_single ⟨x, hx⟩]
        · simp [d]
        · intro y _ hy; have : y.val ≠ x := fun h => hy (Subtype.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hQx : c.Q x = 0 := by
          have hnot : ¬ (0 < c.Q x) := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
          linarith [c.Q_nonneg x]
        rw [hQx]
        exact (Finset.sum_eq_zero fun y _ => by
          have : y.val ≠ x := fun h => hx (h ▸ y.property)
          simp [this]).symm

private lemma lorenz_le_implies_degrades_absCont {α β : Type*} [Fintype α] [Fintype β]
    {c₁ : BinChan α} {c₂ : BinChan β}
    (hac₁ : ∀ x, c₁.Q x = 0 → c₁.P x = 0) (hac₂ : ∀ y, c₂.Q y = 0 → c₂.P y = 0)
    (hlor : ∀ x ∈ Set.Icc (0 : ℝ) 1, chanLorenz c₂ x ≤ chanLorenz c₁ x) :
    Degrades c₁ c₂ := by
  obtain ⟨α', _, d₁, hd₁Q, h1a, h1b⟩ := exists_posQ_equiv c₁ hac₁
  obtain ⟨β', _, d₂, hd₂Q, h2a, h2b⟩ := exists_posQ_equiv c₂ hac₂
  have hlor' : ∀ x ∈ Set.Icc (0 : ℝ) 1, chanLorenz d₂ x ≤ chanLorenz d₁ x := fun x hx =>
    (chanLorenz_le_of_degrades h2a hx.1 hx.2).trans
      ((hlor x hx).trans (chanLorenz_le_of_degrades h1b hx.1 hx.2))
  exact degrades_trans h1a (degrades_trans (lorenz_le_implies_degrades hd₁Q hd₂Q hlor') h2b)

/-- **Constructive Grid Hockey-Stick Blackwell Bridge:**
If `hockeyStick c₂ (exp (k * h)) ≤ hockeyStick (gridUpperChan M h v) (exp (k * h))` for every
grid node `k ∈ {0, ..., M}`, then **`Degrades (gridUpperChan M h v) c₂`**! -/
theorem degrades_gridUpperChan_of_hockeyStick {β : Type*} [Fintype β] {M : ℕ} {h : ℝ}
    (hh : 0 < h) {v : ℕ → ℝ} (hv : IsGridTail M v) {c₂ : BinChan β}
    (hac₂ : ∀ y, c₂.Q y = 0 → c₂.P y = 0)
    (hhs : ∀ k : Fin (M + 1),
      hockeyStick c₂ (Real.exp ((k.val : ℝ) * h)) ≤
        hockeyStick (gridUpperChan M h hh v hv) (Real.exp ((k.val : ℝ) * h))) :
    Degrades (gridUpperChan M h hh v hv) c₂ := by
  set c₁ := gridUpperChan M h hh v hv
  refine lorenz_le_implies_degrades_absCont (gridUpperChan_absCont hh hv) hac₂ fun x hx => ?_
  let qPref : ℕ → ℝ := fun k => ∑ j : Fin (M + 1), if k ≤ j.val then c₁.Q ⟨j.val, by omega⟩ else 0
  have hqPref_M1 : qPref (M + 1) = 0 := by
    dsimp [qPref]
    exact Finset.sum_eq_zero fun j _ => by simp [show ¬ (M + 1 ≤ j.val) by omega]
  have hqPref_0 : qPref 0 = 1 - c₁.Q ⟨M + 1, by omega⟩ := by
    have hsum := c₁.sum_Q
    rw [sum_fin_succ_split (M + 1)] at hsum
    have hq0 : qPref 0 = ∑ j : Fin (M + 1), c₁.Q ⟨j.val, by omega⟩ := by simp [qPref]
    linarith
  have hqPref_step : ∀ k : Fin (M + 1),
      qPref k.val - qPref (k.val + 1) = c₁.Q ⟨k.val, by omega⟩ := by
    intro k
    dsimp [qPref]; rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single k]
    · simp [show ¬ (k.val + 1 ≤ k.val) by omega]
    · intro j _ hjk
      have hne : j.val ≠ k.val := fun heq => hjk (Fin.ext heq)
      by_cases h1 : k.val ≤ j.val
      · have h2 : k.val + 1 ≤ j.val := by omega
        simp [h1, h2]
      · have h2 : ¬ (k.val + 1 ≤ j.val) := by omega
        simp [h1, h2]
    · intro h; exact absurd (Finset.mem_univ _) h
  by_cases hx_hi : qPref 0 ≤ x
  · -- Top segment (`x ≥ 1 - Q(M + 1)`): `chanLorenz c₁ x = 1 ≥ chanLorenz c₂ x`.
    have hc1_ge : 1 ≤ chanLorenz c₁ x := by
      set qN := c₁.Q ⟨M + 1, by omega⟩
      let f : Fin (M + 2) → ℝ := fun i =>
        if i.val ≤ M then 1 else if qN = 0 then 0 else (x - qPref 0) / qN
      refine le_chanLorenz_of_mem c₁ ⟨f, ?_, ?_, ?_⟩
      · intro i; dsimp [f]
        split_ifs with hle hq0
        · exact ⟨zero_le_one, le_rfl⟩
        · exact ⟨le_rfl, zero_le_one⟩
        · have hqpos : 0 < qN := lt_of_le_of_ne (c₁.Q_nonneg _) (Ne.symm hq0)
          exact ⟨div_nonneg (by linarith) (le_of_lt hqpos),
            (div_le_one hqpos).mpr (by linarith [hx.2, hqPref_0])⟩
      · rw [sum_fin_succ_split (M + 1)]
        have h1 : (∑ j : Fin (M + 1), f ⟨j.val, by omega⟩ * c₁.Q ⟨j.val, by omega⟩) = qPref 0 := by
          have hc : (∑ j : Fin (M + 1), f ⟨j.val, by omega⟩ * c₁.Q ⟨j.val, by omega⟩) =
              ∑ j : Fin (M + 1), c₁.Q ⟨j.val, by omega⟩ :=
            Finset.sum_congr rfl fun j _ => by simp [f, show j.val ≤ M by omega]
          rw [hc]; simp [qPref]
        rw [h1]
        have hnot : ¬ (M + 1 ≤ M) := by omega
        dsimp only [f]; simp only [hnot, ↓reduceIte]
        by_cases hq0 : qN = 0
        · simp only [hq0, ↓reduceIte, zero_mul, add_zero]
          linarith [hx.2, hqPref_0]
        · simp only [hq0, ↓reduceIte]
          rw [div_mul_cancel₀ _ hq0]; ring
      · rw [sum_fin_succ_split (M + 1)]
        have hP_last : c₁.P ⟨M + 1, by omega⟩ = 0 := by
          dsimp [c₁, gridUpperChan]; simp [show ¬ (M + 1 ≤ M) by omega]
        rw [hP_last, mul_zero, add_zero]
        have hsumP := c₁.sum_P
        rw [sum_fin_succ_split (M + 1), hP_last, add_zero] at hsumP
        rw [← hsumP]
        exact Finset.sum_congr rfl fun j _ => by simp [f, show j.val ≤ M by omega]
    exact (chanLorenz_le_one c₂ hx.1 hx.2).trans hc1_ge
  · -- Segment `k ∈ {0, ..., M}` with `qPref (k + 1) ≤ x < qPref k`.
    have hex_k : ∃ k : Fin (M + 1), qPref (k.val + 1) ≤ x ∧ x < qPref k.val := by
      have hind : ∀ n : ℕ, n ≤ M + 1 → qPref n ≤ x → x < qPref 0 →
          ∃ k : ℕ, k < n ∧ qPref (k + 1) ≤ x ∧ x < qPref k := by
        intro n
        induction n with
        | zero => intro _ h1 h2; linarith
        | succ n ih =>
            intro hn hle hlt
            by_cases hmid : x < qPref n
            · exact ⟨n, by omega, hle, hmid⟩
            · obtain ⟨k, hkn, h1, h2⟩ := ih (by omega) (by linarith) hlt
              exact ⟨k, by omega, h1, h2⟩
      obtain ⟨k, hkM, h1, h2⟩ := hind (M + 1) le_rfl (by linarith [hqPref_M1, hx.1]) (by linarith)
      exact ⟨⟨k, hkM⟩, h1, h2⟩
    obtain ⟨k, hxk_lo, hxk_hi⟩ := hex_k
    have hQk_pos : 0 < c₁.Q ⟨k.val, by omega⟩ := by linarith [hqPref_step k]
    set lam : ℝ := Real.exp ((k.val : ℝ) * h)
    let f : Fin (M + 2) → ℝ := fun i =>
      if i.val ≤ M then
        if k.val < i.val then 1
        else if i.val = k.val then (x - qPref (k.val + 1)) / c₁.Q ⟨k.val, by omega⟩
        else 0
      else 0
    have hmem : (lam * x + hockeyStick c₁ lam) ∈ chanLorenzSet c₁ x := by
      refine ⟨f, ?_, ?_, ?_⟩
      · intro i; dsimp [f]
        split_ifs
        · exact ⟨zero_le_one, le_rfl⟩
        · exact ⟨div_nonneg (by linarith) (le_of_lt hQk_pos),
            (div_le_one hQk_pos).mpr (by linarith [hqPref_step k])⟩
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨le_rfl, zero_le_one⟩
      · rw [sum_fin_succ_split (M + 1)]
        have hnot : ¬ (M + 1 ≤ M) := by omega
        simp only [f, hnot, ↓reduceIte, zero_mul, add_zero]
        have hsplit : (∑ j : Fin (M + 1),
              (if j.val ≤ M then
                if k.val < j.val then 1
                else if j.val = k.val then (x - qPref (k.val + 1)) / c₁.Q ⟨k.val, by omega⟩
                else 0 else 0) * c₁.Q ⟨j.val, by omega⟩) =
            qPref (k.val + 1) +
              (x - qPref (k.val + 1)) / c₁.Q ⟨k.val, by omega⟩ * c₁.Q ⟨k.val, by omega⟩ := by
          have hk_term : (∑ j : Fin (M + 1), if j.val = k.val then
                (x - qPref (k.val + 1)) / c₁.Q ⟨k.val, by omega⟩ * c₁.Q ⟨k.val, by omega⟩ else 0) =
              (x - qPref (k.val + 1)) / c₁.Q ⟨k.val, by omega⟩ * c₁.Q ⟨k.val, by omega⟩ := by
            rw [Finset.sum_eq_single k]
            · simp
            · intro j _ hj; have : j.val ≠ k.val := fun heq => hj (Fin.ext heq); simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [← hk_term]; dsimp [qPref]; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hjM : j.val ≤ M := by omega
          by_cases hgt : k.val < j.val
          · have h1 : k.val + 1 ≤ j.val := by omega
            have h2 : j.val ≠ k.val := by omega
            simp [hjM, hgt, h1, h2]
          · by_cases heq : j.val = k.val
            · have hkM : k.val ≤ M := by omega
              simp [heq, hkM]
            · have h1 : ¬ (k.val + 1 ≤ j.val) := by omega
              simp [hjM, hgt, heq, h1]
        rw [hsplit, div_mul_cancel₀ _ (ne_of_gt hQk_pos)]; ring
      · have hfQ : (∑ i : Fin (M + 2), f i * c₁.Q i) = x := by
          rw [sum_fin_succ_split (M + 1)]
          have hnot : ¬ (M + 1 ≤ M) := by omega
          simp only [f, hnot, ↓reduceIte, zero_mul, add_zero]
          have hsplit : (∑ j : Fin (M + 1),
                (if j.val ≤ M then
                  if k.val < j.val then 1
                  else if j.val = k.val then (x - qPref (k.val + 1)) / c₁.Q ⟨k.val, by omega⟩
                  else 0 else 0) * c₁.Q ⟨j.val, by omega⟩) =
              qPref (k.val + 1) +
                (x - qPref (k.val + 1)) / c₁.Q ⟨k.val, by omega⟩ * c₁.Q ⟨k.val, by omega⟩ := by
            have hk_term : (∑ j : Fin (M + 1), if j.val = k.val then
                  (x - qPref (k.val + 1)) / c₁.Q ⟨k.val, by omega⟩ * c₁.Q ⟨k.val,
                    by omega⟩ else 0) =
                (x - qPref (k.val + 1)) / c₁.Q ⟨k.val, by omega⟩ * c₁.Q ⟨k.val, by omega⟩ := by
              rw [Finset.sum_eq_single k]
              · simp
              · intro j _ hj; have : j.val ≠ k.val := fun heq => hj (Fin.ext heq); simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [← hk_term]; dsimp [qPref]; rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hjM : j.val ≤ M := by omega
            by_cases hgt : k.val < j.val
            · simp [hjM, hgt, show k.val + 1 ≤ j.val by omega, show j.val ≠ k.val by omega]
            · by_cases heq : j.val = k.val
              · have hkM : k.val ≤ M := by omega
                simp [heq, hkM]
              · simp [hjM, hgt, heq, show ¬ (k.val + 1 ≤ j.val) by omega]
          rw [hsplit, div_mul_cancel₀ _ (ne_of_gt hQk_pos)]; ring
        have hdiff_eq : (∑ i : Fin (M + 2), f i * c₁.P i) - lam * x = hockeyStick c₁ lam := by
          rw [← hfQ, Finset.mul_sum, ← Finset.sum_sub_distrib]
          unfold hockeyStick
          refine Finset.sum_congr rfl fun i _ => ?_
          have hrew : f i * c₁.P i - lam * (f i * c₁.Q i) = f i * (c₁.P i - lam * c₁.Q i) := by ring
          rw [hrew]
          by_cases hiM : i.val ≤ M
          · have hPQ : c₁.P i - lam * c₁.Q i =
                (1 - Real.exp (((k.val : ℝ) - (i.val : ℝ)) * h)) * (v i.val - v (i.val + 1)) := by
              dsimp [c₁, gridUpperChan, lam]; simp only [hiM, ↓reduceIte]
              have hexp : Real.exp ((k.val : ℝ) * h) * Real.exp (-((i.val : ℝ) * h)) =
                  Real.exp (((k.val : ℝ) - (i.val : ℝ)) * h) := by
                rw [← Real.exp_add]; congr 1; ring
              rw [← mul_assoc, hexp]; ring
            have hdv : 0 ≤ v i.val - v (i.val + 1) := by linarith [(hv.anti i.val hiM).2]
            by_cases hgt : k.val < i.val
            · have hf1 : f i = 1 := by simp [f, hiM, hgt]
              have hnn : 0 ≤ c₁.P i - lam * c₁.Q i := by
                rw [hPQ]
                have hexp : Real.exp (((k.val : ℝ) - (i.val : ℝ)) * h) ≤ 1 := by
                  rw [← Real.exp_zero]; apply Real.exp_le_exp.mpr
                  have hlt : (k.val : ℝ) < (i.val : ℝ) := by exact_mod_cast hgt
                  nlinarith
                exact mul_nonneg (by linarith) hdv
              rw [hf1, one_mul, max_eq_right hnn]
            · by_cases heq : i.val = k.val
              · have hz : c₁.P i - lam * c₁.Q i = 0 := by
                  rw [hPQ, heq]; simp
                rw [hz, mul_zero, max_self]
              · have hf0 : f i = 0 := by simp [f, hiM, hgt, heq]
                have hnp : c₁.P i - lam * c₁.Q i ≤ 0 := by
                  rw [hPQ]
                  have hexp : 1 ≤ Real.exp (((k.val : ℝ) - (i.val : ℝ)) * h) := by
                    rw [← Real.exp_zero]; apply Real.exp_le_exp.mpr
                    have hlt : (i.val : ℝ) ≤ (k.val : ℝ) := by
                      exact_mod_cast (show i.val ≤ k.val by omega)
                    nlinarith
                  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hdv
                rw [hf0, zero_mul, max_eq_left hnp]
          · have hf0 : f i = 0 := by simp [f, hiM]
            have hP0 : c₁.P i = 0 := by dsimp [c₁, gridUpperChan]; simp [hiM]
            have hnp : c₁.P i - lam * c₁.Q i ≤ 0 := by
              rw [hP0, zero_sub]
              have : 0 ≤ lam * c₁.Q i := mul_nonneg (le_of_lt (Real.exp_pos _)) (c₁.Q_nonneg i)
              linarith
            rw [hf0, zero_mul, max_eq_left hnp]
        linarith
    have hc1_ge := le_chanLorenz_of_mem c₁ hmem
    have hc2_le := chanLorenz_le_hockeyStick c₂ (lam := lam) hx.1 hx.2
    linarith [hhs k]

/-- Exact discrete Abel-summation formula for `hockeyStick (gridUpperChan M h v) (exp (k * h))`. -/
lemma hockeyStick_gridUpperChan_eq {M : ℕ} {h : ℝ} (hh : 0 < h) {v : ℕ → ℝ} (hv : IsGridTail M v)
    (k : ℕ) (hk : k ≤ M) :
    hockeyStick (gridUpperChan M h hh v hv) (Real.exp ((k : ℝ) * h)) =
      (1 - Real.exp (-h)) *
        ∑ j ∈ Finset.Ico k M, Real.exp (((k : ℝ) - (j : ℝ)) * h) * v (j + 1) := by
  set c := gridUpperChan M h hh v hv
  set lam := Real.exp ((k : ℝ) * h)
  unfold hockeyStick
  rw [sum_fin_succ_split (M + 1)]
  have hlast : max 0 (c.P ⟨M + 1, by omega⟩ - lam * c.Q ⟨M + 1, by omega⟩) = 0 := by
    have hP0 : c.P ⟨M + 1, by omega⟩ = 0 := by
      dsimp [c, gridUpperChan]; simp [show ¬ (M + 1 ≤ M) by omega]
    rw [hP0, zero_sub, max_eq_left]
    have : 0 ≤ lam * c.Q ⟨M + 1, by omega⟩ := mul_nonneg (le_of_lt (Real.exp_pos _)) (c.Q_nonneg _)
    linarith
  rw [hlast, add_zero]
  have hterm : ∀ j : Fin (M + 1),
      max 0 (c.P ⟨j.val, by omega⟩ - lam * c.Q ⟨j.val, by omega⟩) =
        if k + 1 ≤ j.val then
          (1 - Real.exp (((k : ℝ) - (j.val : ℝ)) * h)) * (v j.val - v (j.val + 1))
        else 0 := by
    intro j
    have hjM : j.val ≤ M := by omega
    have hPQ : c.P ⟨j.val, by omega⟩ - lam * c.Q ⟨j.val, by omega⟩ =
        (1 - Real.exp (((k : ℝ) - (j.val : ℝ)) * h)) * (v j.val - v (j.val + 1)) := by
      dsimp [c, gridUpperChan, lam]; simp only [hjM, ↓reduceIte]
      have hexp : Real.exp ((k : ℝ) * h) * Real.exp (-((j.val : ℝ) * h)) =
          Real.exp (((k : ℝ) - (j.val : ℝ)) * h) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← mul_assoc, hexp]; ring
    rw [hPQ]
    have hdv : 0 ≤ v j.val - v (j.val + 1) := by linarith [(hv.anti j.val hjM).2]
    by_cases hgt : k + 1 ≤ j.val
    · simp only [hgt, ↓reduceIte]
      refine max_eq_right (mul_nonneg ?_ hdv)
      have hexp : Real.exp (((k : ℝ) - (j.val : ℝ)) * h) ≤ 1 := by
        rw [← Real.exp_zero]; apply Real.exp_le_exp.mpr
        have hlt : (k : ℝ) < (j.val : ℝ) := by exact_mod_cast (show k < j.val by omega)
        nlinarith
      linarith
    · simp only [hgt, ↓reduceIte]
      refine max_eq_left (mul_nonpos_of_nonpos_of_nonneg ?_ hdv)
      have hexp : 1 ≤ Real.exp (((k : ℝ) - (j.val : ℝ)) * h) := by
        rw [← Real.exp_zero]; apply Real.exp_le_exp.mpr
        have hle : (j.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show j.val ≤ k by omega)
        nlinarith
      linarith
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun n => if k + 1 ≤ n then
      (1 - Real.exp (((k : ℝ) - (n : ℝ)) * h)) * (v n - v (n + 1)) else 0) (M + 1),
    ← Finset.sum_filter]
  have hfilt : (Finset.range (M + 1)).filter (fun n => k + 1 ≤ n) = Finset.Ico (k + 1) (M + 1) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hfilt]
  -- Discrete Abel summation on `Ico (k + 1) (M + 1)` vs `Ico k M`.
  let w : ℕ → ℝ := fun n => 1 - Real.exp (((k : ℝ) - (n : ℝ)) * h)
  have hshift : (∑ n ∈ Finset.Ico (k + 1) (M + 1), w n * (v n - v (n + 1))) =
      ∑ j ∈ Finset.Ico k M, w (j + 1) * (v (j + 1) - v (j + 2)) := by
    refine Finset.sum_nbij' (fun n => n - 1) (fun j => j + 1) ?_ ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
    · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
    · intro n hn; simp only [Finset.mem_Ico] at hn; omega
    · intro j _; omega
    · intro n hn; simp only [Finset.mem_Ico] at hn
      have h1 : n - 1 + 1 = n := by omega
      have h2 : n - 1 + 2 = n + 1 := by omega
      rw [h1, h2]
  rw [hshift]
  have habel : ∀ N : ℕ, k ≤ N →
      (∑ j ∈ Finset.Ico k N, w (j + 1) * (v (j + 1) - v (j + 2))) =
      (∑ j ∈ Finset.Ico k N, (w (j + 1) - w j) * v (j + 1)) - w N * v (N + 1) := by
    intro N hkN
    induction N with
    | zero =>
        have hk0 : k = 0 := by omega
        subst hk0; simp [w]
    | succ N ih =>
        rcases eq_or_lt_of_le hkN with rfl | hlt
        · simp [w]
        · have hkN' : k ≤ N := by omega
          rw [Finset.sum_Ico_succ_top hkN', Finset.sum_Ico_succ_top hkN', ih hkN']
          ring
  rw [habel M hk, hv.vM1, mul_zero, sub_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp [w]
  have hexp : Real.exp (((k : ℝ) - ((j + 1 : ℕ) : ℝ)) * h) =
      Real.exp (((k : ℝ) - (j : ℝ)) * h) * Real.exp (-h) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

/-- Exact discretization sandwich between the continuous hockey-stick integral `Λ_in^{cont}(k h)`
and `hockeyStick (gridUpperChan M h v) (exp (k * h))`, preserving the exact `(1 - e^{(k-M)h})`
endpoint factor! -/
lemma hockeyStick_gridUpperChan_cont_diff {M : ℕ} {h L_V : ℝ} (hh : 0 < h) (hLV : 0 ≤ L_V)
    {V : ℝ → ℝ} (hV_cont : Continuous V)
    (hV_anti : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ (M : ℝ) * h → V b ≤ V a)
    (hV_lip : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ (M : ℝ) * h → V a - V b ≤ L_V * (b - a))
    {v : ℕ → ℝ} (hv : IsGridTail M v)
    (hv_eq : ∀ j : ℕ, 1 ≤ j → j ≤ M → v j = V ((j : ℝ) * h))
    (k : ℕ) (hk : k ≤ M) :
    let Λc := ∫ x in ((k : ℝ) * h)..((M : ℝ) * h), Real.exp ((k : ℝ) * h - x) * V x
    let Λd := hockeyStick (gridUpperChan M h hh v hv) (Real.exp ((k : ℝ) * h))
    0 ≤ Λc - Λd ∧ Λc - Λd ≤ L_V * h * (1 - Real.exp (((k : ℝ) - (M : ℝ)) * h)) := by
  dsimp only
  rw [hockeyStick_gridUpperChan_eq hh hv k hk]
  have hint_split : ∀ N : ℕ, k ≤ N →
      (∫ x in ((k : ℝ) * h)..((N : ℝ) * h), Real.exp ((k : ℝ) * h - x) * V x) =
      ∑ j ∈ Finset.Ico k N,
        ∫ x in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), Real.exp ((k : ℝ) * h - x) * V x := by
    intro N hkN
    induction N with
    | zero =>
        have hk0 : k = 0 := by omega
        subst hk0; simp
    | succ N ih =>
        rcases eq_or_lt_of_le hkN with rfl | hlt
        · simp
        · have hkN' : k ≤ N := by omega
          rw [Finset.sum_Ico_succ_top hkN', ← ih hkN']
          have hcont : Continuous (fun x : ℝ => Real.exp ((k : ℝ) * h - x) * V x) :=
            (Real.continuous_exp.comp (continuous_const.sub continuous_id)).mul hV_cont
          exact (intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable ((k : ℝ) * h) ((N : ℝ) * h))
            (hcont.intervalIntegrable ((N : ℝ) * h) (((N + 1 : ℕ) : ℝ) * h))).symm
  have hexp_int : ∀ j : ℕ,
      (∫ x in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), Real.exp ((k : ℝ) * h - x)) =
      (1 - Real.exp (-h)) * Real.exp (((k : ℝ) - (j : ℝ)) * h) := by
    intro j
    have hderiv : ∀ x ∈ Set.uIcc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h),
        HasDerivAt (fun t : ℝ => -Real.exp ((k : ℝ) * h - t)) (Real.exp ((k : ℝ) * h - x)) x :=
      fun x _ => (((hasDerivAt_const x ((k : ℝ) * h)).sub (hasDerivAt_id' x)).exp.neg).congr_deriv
        (by simp only [Pi.sub_apply]; ring)
    have hcont : Continuous (fun x : ℝ => Real.exp ((k : ℝ) * h - x)) :=
      Real.continuous_exp.comp (continuous_const.sub continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have he1 : Real.exp ((k : ℝ) * h - (j : ℝ) * h) = Real.exp (((k : ℝ) - (j : ℝ)) * h) := by
      congr 1; ring
    have he2 : Real.exp ((k : ℝ) * h - ((j + 1 : ℕ) : ℝ) * h) =
        Real.exp (((k : ℝ) - (j : ℝ)) * h) * Real.exp (-h) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [he1, he2]; ring
  rw [hint_split M hk, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hpiece : ∀ j ∈ Finset.Ico k M,
      0 ≤ (∫ x in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), Real.exp ((k : ℝ) * h - x) * V x) -
          (1 - Real.exp (-h)) * (Real.exp (((k : ℝ) - (j : ℝ)) * h) * v (j + 1)) ∧
      (∫ x in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), Real.exp ((k : ℝ) * h - x) * V x) -
          (1 - Real.exp (-h)) * (Real.exp (((k : ℝ) - (j : ℝ)) * h) * v (j + 1)) ≤
        L_V * h * ((1 - Real.exp (-h)) * Real.exp (((k : ℝ) - (j : ℝ)) * h)) := by
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have hle_end : (j : ℝ) * h ≤ ((j + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith
    have hvj1 : v (j + 1) = V (((j + 1 : ℕ) : ℝ) * h) := hv_eq (j + 1) (by omega) (by omega)
    have hrew : (1 - Real.exp (-h)) * (Real.exp (((k : ℝ) - (j : ℝ)) * h) * v (j + 1)) =
        ∫ x in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), Real.exp ((k : ℝ) * h - x) * v (j + 1) := by
      rw [intervalIntegral.integral_mul_const, hexp_int j]; ring
    have hcont1 : Continuous (fun x : ℝ => Real.exp ((k : ℝ) * h - x) * V x) :=
      (Real.continuous_exp.comp (continuous_const.sub continuous_id)).mul hV_cont
    have hcont2 : Continuous (fun x : ℝ => Real.exp ((k : ℝ) * h - x) * v (j + 1)) :=
      (Real.continuous_exp.comp (continuous_const.sub continuous_id)).mul continuous_const
    rw [hrew, ← intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _)
      (hcont2.intervalIntegrable _ _)]
    have hsub_eq : (∫ x in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h),
          (Real.exp ((k : ℝ) * h - x) * V x - Real.exp ((k : ℝ) * h - x) * v (j + 1))) =
        ∫ x in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h),
          Real.exp ((k : ℝ) * h - x) * (V x - V (((j + 1 : ℕ) : ℝ) * h)) :=
      intervalIntegral.integral_congr fun x _ => by rw [hvj1]; ring
    rw [hsub_eq]
    have hcont3 : Continuous (fun x : ℝ =>
        Real.exp ((k : ℝ) * h - x) * (V x - V (((j + 1 : ℕ) : ℝ) * h))) :=
      (Real.continuous_exp.comp (continuous_const.sub continuous_id)).mul (hV_cont.sub
        continuous_const)
    have hM_ge : ((j + 1 : ℕ) : ℝ) * h ≤ (M : ℝ) * h := by
      have : ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show j + 1 ≤ M by omega)
      nlinarith
    constructor
    · refine intervalIntegral.integral_nonneg hle_end fun x hx => ?_
      have hx0 : 0 ≤ x := le_trans (by positivity) hx.1
      exact mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith [hV_anti x _ hx0 hx.2 hM_ge])
    · have hhi : (∫ x in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h),
            Real.exp ((k : ℝ) * h - x) * (V x - V (((j + 1 : ℕ) : ℝ) * h))) ≤
          ∫ x in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h),
            Real.exp ((k : ℝ) * h - x) * (L_V * h) := by
        refine intervalIntegral.integral_mono_on hle_end (hcont3.intervalIntegrable _ _)
          (((Real.continuous_exp.comp (continuous_const.sub continuous_id)).mul
            continuous_const).intervalIntegrable _ _)
          fun x hx => ?_
        have hx0 : 0 ≤ x := le_trans (by positivity) hx.1
        have hlip := hV_lip x _ hx0 hx.2 hM_ge
        have hdx : ((j + 1 : ℕ) : ℝ) * h - x ≤ h := by push_cast; linarith [hx.1]
        have hbd : V x - V (((j + 1 : ℕ) : ℝ) * h) ≤ L_V * h := by nlinarith
        exact mul_le_mul_of_nonneg_left hbd (le_of_lt (Real.exp_pos _))
      rw [intervalIntegral.integral_mul_const, hexp_int j] at hhi
      linarith
  constructor
  · exact Finset.sum_nonneg fun j hj => (hpiece j hj).1
  · have hsum_le : (∑ j ∈ Finset.Ico k M,
        ((∫ x in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), Real.exp ((k : ℝ) * h - x) * V x) -
          (1 - Real.exp (-h)) * (Real.exp (((k : ℝ) - (j : ℝ)) * h) * v (j + 1)))) ≤
        L_V * h * ∑ j ∈ Finset.Ico k M,
          (1 - Real.exp (-h)) * Real.exp (((k : ℝ) - (j : ℝ)) * h) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => (hpiece j hj).2
    have htel_exp : (∑ j ∈ Finset.Ico k M,
      (1 - Real.exp (-h)) * Real.exp (((k : ℝ) - (j : ℝ)) * h)) =
        1 - Real.exp (((k : ℝ) - (M : ℝ)) * h) := by
      have hterm : ∀ j ∈ Finset.Ico k M,
          (1 - Real.exp (-h)) * Real.exp (((k : ℝ) - (j : ℝ)) * h) =
          Real.exp (((k : ℝ) - (j : ℝ)) * h) - Real.exp (((k : ℝ) - ((j + 1 : ℕ) : ℝ)) * h) := by
        intro j _
        have hexp : Real.exp (((k : ℝ) - ((j + 1 : ℕ) : ℝ)) * h) =
            Real.exp (((k : ℝ) - (j : ℝ)) * h) * Real.exp (-h) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      rw [Finset.sum_congr rfl hterm,
        sum_Ico_telesc_cusp (fun n => Real.exp (((k : ℝ) - (n : ℝ)) * h)) k M hk]
      simp
    rw [htel_exp] at hsum_le; exact hsum_le

/-- Exact inverse edge-LLR map `a_k = log (((1 - q) * e^t - p) / ((1 - p) - q * e^t))`. -/
noncomputable def edgeInvLLR (p q t : ℝ) : ℝ :=
  Real.log (((1 - q) * Real.exp t - p) / ((1 - p) - q * Real.exp t))


end RootBitEstimation
