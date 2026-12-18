/-
Copyright (c) 2026 Root Bit Estimation Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Root Bit Estimation Contributors
-/
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Foundation.GravityWellTrap

/-!
# Minimal Elementary Finite Lorenz Curve & Constructive Blackwell Theorem

This self-contained module extracts the pure finite binary-channel Lorenz curve and
constructive Blackwell theorem from `GravityWellCompleteness.lean` (zero `d = 2` tree
completeness code, zero measure theory, zero LP / Hahn-Banach):
1. **Part I (`chanLorenz`)**: Elementary finite Lorenz curve (`chanLorenzSet`, `chanLorenz`),
   concavity, monotonicity, Data Processing Inequality (`chanLorenz_le_of_degrades`),
   total-variation triangle lower bound, ratio Lipschitz bounds, and subset bounds.
2. **Part II (`lorenz_le_implies_degrades`)**: 100% constructive finite Blackwell theorem
   via likelihood-ratio sorting, interval-overlap kernel, and weighted Robin-Hood induction.
-/

namespace RootBitEstimation

open scoped BigOperators

/-! ### Part I: Elementary Finite Lorenz Curve (`chanLorenz`) -/

/-- The feasible set of `P`-masses achievable by randomized tests `f : α → [0, 1]`
with exact `Q`-mass `x`. -/
def chanLorenzSet {α : Type*} [Fintype α] (c : BinChan α) (x : ℝ) : Set ℝ :=
  { s : ℝ | ∃ f : α → ℝ,
      (∀ y, 0 ≤ f y ∧ f y ≤ 1) ∧ (∑ y, f y * c.Q y = x) ∧ s = ∑ y, f y * c.P y }

/-- The elementary finite Lorenz curve (ROC / Neyman-Pearson upper envelope)
of a binary channel `c`. -/
noncomputable def chanLorenz {α : Type*} [Fintype α] (c : BinChan α) (x : ℝ) : ℝ :=
  sSup (chanLorenzSet c x)

lemma mem_chanLorenzSet_self {α : Type*} [Fintype α] (c : BinChan α) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x ∈ chanLorenzSet c x := by
  refine ⟨fun _ => x, fun _ => ⟨hx0, hx1⟩, ?_, ?_⟩
  · rw [← Finset.mul_sum, c.sum_Q, mul_one]
  · rw [← Finset.mul_sum, c.sum_P, mul_one]

lemma chanLorenzSet_nonempty {α : Type*} [Fintype α] (c : BinChan α) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : (chanLorenzSet c x).Nonempty :=
  ⟨x, mem_chanLorenzSet_self c hx0 hx1⟩

lemma chanLorenzSet_bddAbove {α : Type*} [Fintype α] (c : BinChan α) (x : ℝ) :
    BddAbove (chanLorenzSet c x) := by
  refine ⟨1, ?_⟩
  rintro s ⟨f, hf, -, rfl⟩
  calc
    ∑ y, f y * c.P y ≤ ∑ y, 1 * c.P y :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hf y).2 (c.P_nonneg y)
    _ = 1 := by simp [c.sum_P]

lemma le_chanLorenz_of_mem {α : Type*} [Fintype α] (c : BinChan α) {x s : ℝ}
    (hs : s ∈ chanLorenzSet c x) : s ≤ chanLorenz c x :=
  le_csSup (chanLorenzSet_bddAbove c x) hs

lemma self_le_chanLorenz {α : Type*} [Fintype α] (c : BinChan α) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x ≤ chanLorenz c x :=
  le_chanLorenz_of_mem c (mem_chanLorenzSet_self c hx0 hx1)

lemma chanLorenz_le_one {α : Type*} [Fintype α] (c : BinChan α) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : chanLorenz c x ≤ 1 := by
  refine csSup_le (chanLorenzSet_nonempty c hx0 hx1) ?_
  rintro s ⟨f, hf, -, rfl⟩
  calc
    ∑ y, f y * c.P y ≤ ∑ y, 1 * c.P y :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hf y).2 (c.P_nonneg y)
    _ = 1 := by simp [c.sum_P]

lemma chanLorenz_nonneg {α : Type*} [Fintype α] (c : BinChan α) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ chanLorenz c x :=
  le_trans hx0 (self_le_chanLorenz c hx0 hx1)

lemma chanLorenz_one {α : Type*} [Fintype α] (c : BinChan α) : chanLorenz c 1 = 1 :=
  le_antisymm (chanLorenz_le_one c zero_le_one le_rfl) (self_le_chanLorenz c zero_le_one le_rfl)

lemma chanLorenz_zero_of_absCont {α : Type*} [Fintype α] (c : BinChan α)
    (hac : ∀ y, c.Q y = 0 → c.P y = 0) : chanLorenz c 0 = 0 := by
  refine le_antisymm ?_ (chanLorenz_nonneg c le_rfl zero_le_one)
  refine csSup_le (chanLorenzSet_nonempty c le_rfl zero_le_one) ?_
  rintro s ⟨f, hf, hQ, rfl⟩
  have hterm : ∀ y ∈ (Finset.univ : Finset α), f y * c.Q y = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (hf y).1 (c.Q_nonneg y)).mp hQ
  have hP0 : ∀ y ∈ (Finset.univ : Finset α), f y * c.P y = 0 := by
    intro y hy
    rcases mul_eq_zero.mp (hterm y hy) with hfy | hQy
    · rw [hfy, zero_mul]
    · rw [hac y hQy, mul_zero]
  rw [Finset.sum_eq_zero hP0]

lemma chanLorenz_zero_of_Q_pos {α : Type*} [Fintype α] (c : BinChan α)
    (hQ : ∀ y, 0 < c.Q y) : chanLorenz c 0 = 0 :=
  chanLorenz_zero_of_absCont c fun y hQy => absurd hQy (ne_of_gt (hQ y))

/-- Concavity of `chanLorenz c` on `[0, 1]`. -/
theorem chanLorenz_concaveOn {α : Type*} [Fintype α] (c : BinChan α) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (chanLorenz c) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  have hcomb : ∀ s₁ ∈ chanLorenzSet c x₁, ∀ s₂ ∈ chanLorenzSet c x₂,
      a * s₁ + b * s₂ ≤ chanLorenz c (a * x₁ + b * x₂) := by
    rintro s₁ ⟨f₁, hf₁, hQ₁, rfl⟩ s₂ ⟨f₂, hf₂, hQ₂, rfl⟩
    refine le_chanLorenz_of_mem c ⟨fun y => a * f₁ y + b * f₂ y, ?_, ?_, ?_⟩
    · intro y
      constructor
      · exact add_nonneg (mul_nonneg ha (hf₁ y).1) (mul_nonneg hb (hf₂ y).1)
      · nlinarith [(hf₁ y).2, (hf₂ y).2]
    · calc
        ∑ y, (a * f₁ y + b * f₂ y) * c.Q y
          = ∑ y, (a * (f₁ y * c.Q y) + b * (f₂ y * c.Q y)) :=
              Finset.sum_congr rfl fun y _ => by ring
        _ = a * ∑ y, f₁ y * c.Q y + b * ∑ y, f₂ y * c.Q y := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = a * x₁ + b * x₂ := by rw [hQ₁, hQ₂]
    · calc
        a * ∑ y, f₁ y * c.P y + b * ∑ y, f₂ y * c.P y
          = ∑ y, a * (f₁ y * c.P y) + ∑ y, b * (f₂ y * c.P y) := by
              rw [Finset.mul_sum, Finset.mul_sum]
        _ = ∑ y, (a * f₁ y + b * f₂ y) * c.P y := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun y _ => by ring
  have hne₁ := chanLorenzSet_nonempty c hx₁.1 hx₁.2
  have hne₂ := chanLorenzSet_nonempty c hx₂.1 hx₂.2
  set M := chanLorenz c (a * x₁ + b * x₂)
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1
      simp
    · have hstep1 : ∀ s₁ ∈ chanLorenzSet c x₁, a * s₁ + b * chanLorenz c x₂ ≤ M := by
        intro s₁ hs₁
        have hle2 : chanLorenz c x₂ ≤ (M - a * s₁) / b := by
          refine csSup_le hne₂ fun s₂ hs₂ => ?_
          rw [le_div_iff₀ hb_pos]
          linarith [hcomb s₁ hs₁ s₂ hs₂]
        have := (le_div_iff₀ hb_pos).mp hle2
        linarith
      have hle1 : chanLorenz c x₁ ≤ (M - b * chanLorenz c x₂) / a := by
        refine csSup_le hne₁ fun s₁ hs₁ => ?_
        rw [le_div_iff₀ ha_pos]
        linarith [hstep1 s₁ hs₁]
      have := (le_div_iff₀ ha_pos).mp hle1
      linarith

/-- Monotonicity of `chanLorenz c` on `[0, 1]`. -/
theorem chanLorenz_monotoneOn {α : Type*} [Fintype α] (c : BinChan α) :
    MonotoneOn (chanLorenz c) (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · have hy1 : y = 1 := le_antisymm hy.2 hxy
    rw [hy1]
  · set t : ℝ := (y - x) / (1 - x)
    have h1mx : 0 < 1 - x := sub_pos.mpr hx1
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxy) (le_of_lt h1mx)
    have ht1 : t ≤ 1 := (div_le_one h1mx).mpr (by linarith [hy.2])
    have hcomb : (1 - t) * x + t * 1 = y := by
      dsimp [t]; field_simp [ne_of_gt h1mx]; ring
    have hconc := (chanLorenz_concaveOn c).2 hx ⟨zero_le_one, le_rfl⟩ (sub_nonneg.mpr ht1) ht0
      (by ring)
    simp only [smul_eq_mul] at hconc
    rw [hcomb, chanLorenz_one] at hconc
    have hle1 := chanLorenz_le_one c hx.1 hx.2
    nlinarith

/-- **Data Processing Inequality for Lorenz Curves:**
If `Degrades c₁ c₂`, then `chanLorenz c₂ x ≤ chanLorenz c₁ x` for every `x ∈ [0, 1]`. -/
theorem chanLorenz_le_of_degrades {α β : Type*} [Fintype α] [Fintype β]
    {c₁ : BinChan α} {c₂ : BinChan β} (h : Degrades c₁ c₂)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    chanLorenz c₂ x ≤ chanLorenz c₁ x := by
  rcases h with ⟨K, hK0, hK1, hKP, hKQ⟩
  refine csSup_le (chanLorenzSet_nonempty c₂ hx0 hx1) ?_
  rintro s ⟨f₂, hf₂, hQ₂, rfl⟩
  refine le_chanLorenz_of_mem c₁ ⟨fun u => ∑ v, K u v * f₂ v, ?_, ?_, ?_⟩
  · intro u
    constructor
    · exact Finset.sum_nonneg fun v _ => mul_nonneg (hK0 u v) (hf₂ v).1
    · calc
        ∑ v, K u v * f₂ v ≤ ∑ v, K u v * 1 :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hf₂ v).2 (hK0 u v)
        _ = 1 := by simp [hK1 u]
  · calc
      ∑ u, (∑ v, K u v * f₂ v) * c₁.Q u
        = ∑ u, ∑ v, f₂ v * (c₁.Q u * K u v) :=
            Finset.sum_congr rfl fun u _ => by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun v _ => by ring
      _ = ∑ v, ∑ u, f₂ v * (c₁.Q u * K u v) := Finset.sum_comm
      _ = ∑ v, f₂ v * ∑ u, c₁.Q u * K u v :=
            Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
      _ = ∑ v, f₂ v * c₂.Q v := Finset.sum_congr rfl fun v _ => by rw [hKQ v]
      _ = x := hQ₂
  · calc
      ∑ v, f₂ v * c₂.P v
        = ∑ v, f₂ v * ∑ u, c₁.P u * K u v := Finset.sum_congr rfl fun v _ => by rw [hKP v]
      _ = ∑ v, ∑ u, f₂ v * (c₁.P u * K u v) :=
            Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
      _ = ∑ u, ∑ v, f₂ v * (c₁.P u * K u v) := Finset.sum_comm
      _ = ∑ u, (∑ v, K u v * f₂ v) * c₁.P u :=
            Finset.sum_congr rfl fun u _ => by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun v _ => by ring

/-- Total variation identity: `chanTV c = ∑ y, if c.Q y ≤ c.P y then c.P y - c.Q y else 0`. -/
lemma chanTV_eq_sum_pos_part {α : Type*} [Fintype α] (c : BinChan α) :
    chanTV c = ∑ y : α, if c.Q y ≤ c.P y then c.P y - c.Q y else 0 := by
  classical
  have hsum0 : ∑ y : α, (c.P y - c.Q y) = 0 := by
    rw [Finset.sum_sub_distrib, c.sum_P, c.sum_Q, sub_self]
  have h2 : ∑ y : α, |c.P y - c.Q y| =
      2 * ∑ y : α, (if c.Q y ≤ c.P y then c.P y - c.Q y else 0) := by
    have hsplit : ∑ y : α, |c.P y - c.Q y| =
        ∑ y : α, (2 * (if c.Q y ≤ c.P y then c.P y - c.Q y else 0) - (c.P y - c.Q y)) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs with h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring
      · push Not at h
        rw [abs_of_neg (sub_neg.mpr h)]; ring
    rw [hsplit, Finset.sum_sub_distrib, hsum0, sub_zero, ← Finset.mul_sum]
  unfold chanTV
  linarith

lemma chanTV_nonneg {α : Type*} [Fintype α] (c : BinChan α) : 0 ≤ chanTV c := by
  unfold chanTV
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Upper bound: for all `x ∈ [0, 1]`, `chanLorenz c x - x ≤ chanTV c`. -/
lemma chanLorenz_sub_le_chanTV {α : Type*} [Fintype α] (c : BinChan α)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    chanLorenz c x - x ≤ chanTV c := by
  suffices h : chanLorenz c x ≤ x + chanTV c by linarith
  refine csSup_le (chanLorenzSet_nonempty c hx0 hx1) ?_
  rintro s ⟨f, hf, hQ, rfl⟩
  rw [chanTV_eq_sum_pos_part]
  have hdiff : ∑ y, f y * c.P y - x = ∑ y, f y * (c.P y - c.Q y) := by
    rw [← hQ, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hle : ∑ y, f y * (c.P y - c.Q y) ≤
      ∑ y, if c.Q y ≤ c.P y then c.P y - c.Q y else 0 := by
    refine Finset.sum_le_sum fun y _ => ?_
    split_ifs with h
    · nlinarith [(hf y).2]
    · push Not at h
      nlinarith [(hf y).1]
  linarith

/-- Attainment of `chanTV c` on the Lorenz curve:
`∃ x* ∈ [0, 1], chanLorenz c x* - x* = chanTV c`. -/
theorem exists_chanLorenz_sub_eq_chanTV {α : Type*} [Fintype α] (c : BinChan α) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, chanLorenz c x - x = chanTV c := by
  let f : α → ℝ := fun y => if c.Q y ≤ c.P y then 1 else 0
  set x : ℝ := ∑ y, f y * c.Q y
  have hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1 := fun y => by
    dsimp [f]; split_ifs <;> norm_num
  have hx0 : 0 ≤ x := Finset.sum_nonneg fun y _ => mul_nonneg (hf y).1 (c.Q_nonneg y)
  have hx1 : x ≤ 1 := by
    calc
      x ≤ ∑ y, 1 * c.Q y := Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_right (hf y).2 (c.Q_nonneg y)
      _ = 1 := by simp [c.sum_Q]
  refine ⟨x, ⟨hx0, hx1⟩, le_antisymm (chanLorenz_sub_le_chanTV c hx0 hx1) ?_⟩
  have hmem : (∑ y, f y * c.P y) ∈ chanLorenzSet c x := ⟨f, hf, rfl, rfl⟩
  have hge := le_chanLorenz_of_mem c hmem
  have htv : ∑ y, f y * c.P y - x = chanTV c := by
    rw [chanTV_eq_sum_pos_part, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp [f]; split_ifs <;> ring
  linarith

/-- **Triangle Lower Bound on the Lorenz Curve:**
For every `x ∈ [0, 1]`, `chanTV c * min x (1 - x) ≤ chanLorenz c x - x`. -/
theorem chanTV_mul_min_le_chanLorenz_sub {α : Type*} [Fintype α] (c : BinChan α)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    chanTV c * min x (1 - x) ≤ chanLorenz c x - x := by
  obtain ⟨xs, hxs, htv_eq⟩ := exists_chanLorenz_sub_eq_chanTV c
  have htv0 : 0 ≤ chanTV c := chanTV_nonneg c
  rcases le_total x xs with hle | hge
  · rcases eq_or_lt_of_le hxs.1 with hxs0 | hxs_pos
    · have hx_eq0 : x = 0 := le_antisymm (by linarith) hx0
      subst hx_eq0
      have hmin : min (0 : ℝ) (1 - 0) = 0 := by norm_num
      rw [hmin, mul_zero, sub_zero]
      exact chanLorenz_nonneg c le_rfl zero_le_one
    · set t : ℝ := x / xs
      have ht0 : 0 ≤ t := div_nonneg hx0 (le_of_lt hxs_pos)
      have ht1 : t ≤ 1 := (div_le_one hxs_pos).mpr hle
      have hcomb : (1 - t) * 0 + t * xs = x := by
        dsimp [t]; field_simp [ne_of_gt hxs_pos]; ring
      have hconc := (chanLorenz_concaveOn c).2 ⟨le_rfl, zero_le_one⟩ hxs
        (sub_nonneg.mpr ht1) ht0 (by ring)
      simp only [smul_eq_mul] at hconc
      rw [hcomb] at hconc
      have hL0 : 0 ≤ chanLorenz c 0 := chanLorenz_nonneg c le_rfl zero_le_one
      have hsub : t * chanTV c ≤ chanLorenz c x - x := by
        have h1 : t * chanLorenz c xs ≤ chanLorenz c x := by nlinarith
        have h2 : t * xs = x := by dsimp [t]; field_simp [ne_of_gt hxs_pos]
        nlinarith [htv_eq]
      have hxt : x ≤ t := by
        dsimp [t]
        rw [le_div_iff₀ hxs_pos]
        nlinarith [hxs.2]
      have hmin_le : min x (1 - x) ≤ t := le_trans (min_le_left _ _) hxt
      nlinarith
  · rcases eq_or_lt_of_le hxs.2 with hxs1 | hxs_lt1
    · have hx_eq1 : x = 1 := le_antisymm hx1 (by linarith)
      subst hx_eq1
      have hmin : min (1 : ℝ) (1 - 1) = 0 := by norm_num
      rw [hmin, mul_zero, chanLorenz_one, sub_self]
    · set t : ℝ := (x - xs) / (1 - xs)
      have h1mxs : 0 < 1 - xs := sub_pos.mpr hxs_lt1
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hge) (le_of_lt h1mxs)
      have ht1 : t ≤ 1 := (div_le_one h1mxs).mpr (by linarith)
      have hcomb : (1 - t) * xs + t * 1 = x := by
        dsimp [t]; field_simp [ne_of_gt h1mxs]; ring
      have hconc := (chanLorenz_concaveOn c).2 hxs ⟨zero_le_one, le_rfl⟩
        (sub_nonneg.mpr ht1) ht0 (by ring)
      simp only [smul_eq_mul] at hconc
      rw [hcomb, chanLorenz_one] at hconc
      have h1mt : 1 - t = (1 - x) / (1 - xs) := by
        dsimp [t]; field_simp [ne_of_gt h1mxs]; ring
      have hsub : (1 - t) * chanTV c ≤ chanLorenz c x - x := by
        nlinarith [htv_eq, hcomb]
      have h1x_le : 1 - x ≤ 1 - t := by
        rw [h1mt, le_div_iff₀ h1mxs]
        nlinarith [hxs.1, hx1]
      have hmin_le : min x (1 - x) ≤ 1 - t := le_trans (min_le_right _ _) h1x_le
      nlinarith

/-- Ratio upper bound on `chanLorenz`: if `∀ y, c.P y ≤ r_max * c.Q y`,
then `chanLorenz c x ≤ r_max * x`. -/
lemma chanLorenz_le_mul_of_ratio_le {α : Type*} [Fintype α] (c : BinChan α) {r_max : ℝ}
    (hhi : ∀ y, c.P y ≤ r_max * c.Q y) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    chanLorenz c x ≤ r_max * x := by
  refine csSup_le (chanLorenzSet_nonempty c hx0 hx1) ?_
  rintro s ⟨f, hf, hQ, rfl⟩
  calc
    ∑ y, f y * c.P y ≤ ∑ y, f y * (r_max * c.Q y) :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hhi y) (hf y).1
    _ = r_max * ∑ y, f y * c.Q y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    _ = r_max * x := by rw [hQ]

/-- Ratio lower bound on `1 - chanLorenz`: if `∀ y, r_min * c.Q y ≤ c.P y`,
then `r_min * (1 - x) ≤ 1 - chanLorenz c x`. -/
lemma mul_one_sub_le_one_sub_chanLorenz_of_le_ratio {α : Type*} [Fintype α] (c : BinChan α)
    {r_min : ℝ} (hlo : ∀ y, r_min * c.Q y ≤ c.P y) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    r_min * (1 - x) ≤ 1 - chanLorenz c x := by
  suffices h : chanLorenz c x ≤ 1 - r_min * (1 - x) by linarith
  refine csSup_le (chanLorenzSet_nonempty c hx0 hx1) ?_
  rintro s ⟨f, hf, hQ, rfl⟩
  have h1mf : ∀ y, 0 ≤ 1 - f y := fun y => sub_nonneg.mpr (hf y).2
  have hge : r_min * (1 - x) ≤ 1 - ∑ y, f y * c.P y := by
    calc
      r_min * (1 - x) = r_min * (∑ y, c.Q y - ∑ y, f y * c.Q y) := by rw [c.sum_Q, hQ]
      _ = ∑ y, (1 - f y) * (r_min * c.Q y) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
      _ ≤ ∑ y, (1 - f y) * c.P y :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hlo y) (h1mf y)
      _ = 1 - ∑ y, f y * c.P y := by
          have hsub : ∑ y, (1 - f y) * c.P y = ∑ y, c.P y - ∑ y, f y * c.P y := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun y _ => by ring
          rw [hsub, c.sum_P]
  linarith

/-- Concave Lipschitz bound: if `∀ y, c.P y ≤ r_max * c.Q y`, then `chanLorenz c` is
`r_max`-Lipschitz on `[0, 1]`. -/
lemma chanLorenz_sub_le_mul_sub {α : Type*} [Fintype α] (c : BinChan α) {r_max : ℝ}
    (hhi : ∀ y, c.P y ≤ r_max * c.Q y) {x y : ℝ}
    (hx0 : 0 ≤ x) (hy1 : y ≤ 1) (hxy : x ≤ y) :
    chanLorenz c y - chanLorenz c x ≤ r_max * (y - x) := by
  have hy0 : 0 ≤ y := le_trans hx0 hxy
  have hx1 : x ≤ 1 := le_trans hxy hy1
  rcases eq_or_lt_of_le hy0 with rfl | hy_pos
  · have hx_eq0 : x = 0 := le_antisymm hxy hx0
    subst hx_eq0
    simp
  · set t : ℝ := x / y
    have ht0 : 0 ≤ t := div_nonneg hx0 (le_of_lt hy_pos)
    have ht1 : t ≤ 1 := (div_le_one hy_pos).mpr hxy
    have hcomb : (1 - t) * 0 + t * y = x := by
      dsimp [t]; field_simp [ne_of_gt hy_pos]; ring
    have hconc := (chanLorenz_concaveOn c).2 ⟨le_rfl, zero_le_one⟩ ⟨hy0, hy1⟩
      (sub_nonneg.mpr ht1) ht0 (by ring)
    simp only [smul_eq_mul] at hconc
    rw [hcomb] at hconc
    have hL0 : 0 ≤ chanLorenz c 0 := chanLorenz_nonneg c le_rfl zero_le_one
    have hxL : x * chanLorenz c y ≤ y * chanLorenz c x := by
      have h1 : (x / y) * chanLorenz c y ≤ chanLorenz c x := by dsimp [t] at hconc; nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hy_pos)
      have h3 : y * ((x / y) * chanLorenz c y) = x * chanLorenz c y := by
        field_simp [ne_of_gt hy_pos]
      linarith
    have hLy : chanLorenz c y ≤ r_max * y := chanLorenz_le_mul_of_ratio_le c hhi hy0 hy1
    have hmul : y * (chanLorenz c y - chanLorenz c x) ≤ y * (r_max * (y - x)) := by
      nlinarith
    exact le_of_mul_le_mul_left hmul hy_pos

/-- Subset upper bound on `P`-mass via `chanLorenz`. -/
lemma sum_P_subset_le_chanLorenz {α : Type*} [Fintype α] (c : BinChan α) (A : Finset α) :
    ∑ y ∈ A, c.P y ≤ chanLorenz c (∑ y ∈ A, c.Q y) := by
  classical
  refine le_chanLorenz_of_mem c ⟨fun y => if y ∈ A then 1 else 0, ?_, ?_, ?_⟩
  · intro y; dsimp only; split_ifs <;> norm_num
  · simp [Finset.sum_ite_mem]
  · simp [Finset.sum_ite_mem]

/-- Subset lower bound on `P`-mass via `1 - chanLorenz`. -/
lemma one_sub_chanLorenz_le_sum_P_subset {α : Type*} [Fintype α] (c : BinChan α) (A : Finset α) :
    1 - chanLorenz c (1 - ∑ y ∈ A, c.Q y) ≤ ∑ y ∈ A, c.P y := by
  classical
  have hmem : (1 - ∑ y ∈ A, c.P y) ∈ chanLorenzSet c (1 - ∑ y ∈ A, c.Q y) := by
    refine ⟨fun y => if y ∈ A then 0 else 1, ?_, ?_, ?_⟩
    · intro y; dsimp only; split_ifs <;> norm_num
    · have hA : ∑ y ∈ A, c.Q y = ∑ y : α, if y ∈ A then c.Q y else 0 := by
        simp [Finset.sum_ite_mem]
      have hsplit : ∑ y : α, (if y ∈ A then (0 : ℝ) else 1) * c.Q y + ∑ y ∈ A, c.Q y =
          ∑ y : α, c.Q y := by
        rw [hA, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
      linarith [c.sum_Q]
    · have hA : ∑ y ∈ A, c.P y = ∑ y : α, if y ∈ A then c.P y else 0 := by
        simp [Finset.sum_ite_mem]
      have hsplit : ∑ y : α, (if y ∈ A then (0 : ℝ) else 1) * c.P y + ∑ y ∈ A, c.P y =
          ∑ y : α, c.P y := by
        rw [hA, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
      linarith [c.sum_P]
  linarith [le_chanLorenz_of_mem c hmem]

/-! ### Part II: Constructive Finite Blackwell Theorem (`lorenz_le_implies_degrades`) -/

/-- Reindexing a `BinChan α` along an equivalence `e : α ≃ β`. -/
def reindexChan {α β : Type*} [Fintype α] [Fintype β]
    (c : BinChan α) (e : α ≃ β) : BinChan β where
  P y := c.P (e.symm y)
  Q y := c.Q (e.symm y)
  P_nonneg y := c.P_nonneg (e.symm y)
  Q_nonneg y := c.Q_nonneg (e.symm y)
  sum_P := (Fintype.sum_equiv e.symm (fun y => c.P (e.symm y)) c.P (fun _ => rfl)).trans c.sum_P
  sum_Q := (Fintype.sum_equiv e.symm (fun y => c.Q (e.symm y)) c.Q (fun _ => rfl)).trans c.sum_Q

/-- Reindexing by an equivalence is a reversible (both-ways) channel degradation. -/
lemma degrades_reindex {α β : Type*} [Fintype α] [Fintype β]
    (c : BinChan α) (e : α ≃ β) :
    Degrades c (reindexChan c e) ∧ Degrades (reindexChan c e) c := by
  classical
  constructor
  · refine ⟨fun x y => if e x = y then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro x y; dsimp only; split_ifs <;> norm_num
    · intro x; simp
    · intro y
      have hite : ∀ x : α, c.P x * (if e x = y then (1 : ℝ) else 0) =
          if x = e.symm y then c.P x else 0 := by
        intro x
        by_cases h : e x = y
        · have hx : x = e.symm y := by rw [← h, e.symm_apply_apply]
          simp [hx]
        · have hx : x ≠ e.symm y := fun hx => h (by rw [hx, e.apply_symm_apply])
          simp [h, hx]
      simp_rw [hite]
      simp [reindexChan]
    · intro y
      have hite : ∀ x : α, c.Q x * (if e x = y then (1 : ℝ) else 0) =
          if x = e.symm y then c.Q x else 0 := by
        intro x
        by_cases h : e x = y
        · have hx : x = e.symm y := by rw [← h, e.symm_apply_apply]
          simp [hx]
        · have hx : x ≠ e.symm y := fun hx => h (by rw [hx, e.apply_symm_apply])
          simp [h, hx]
      simp_rw [hite]
      simp [reindexChan]
  · refine ⟨fun y x => if e.symm y = x then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro y x; dsimp only; split_ifs <;> norm_num
    · intro y; simp
    · intro x
      have hite : ∀ y : β, (reindexChan c e).P y * (if e.symm y = x then (1 : ℝ) else 0) =
          if y = e x then (reindexChan c e).P y else 0 := by
        intro y
        by_cases h : e.symm y = x
        · have hy : y = e x := by rw [← h, e.apply_symm_apply]
          simp [hy]
        · have hy : y ≠ e x := fun hy => h (by rw [hy, e.symm_apply_apply])
          simp [h, hy]
      simp_rw [hite]
      simp [reindexChan]
    · intro x
      have hite : ∀ y : β, (reindexChan c e).Q y * (if e.symm y = x then (1 : ℝ) else 0) =
          if y = e x then (reindexChan c e).Q y else 0 := by
        intro y
        by_cases h : e.symm y = x
        · have hy : y = e x := by rw [← h, e.apply_symm_apply]
          simp [hy]
        · have hy : y ≠ e x := fun hy => h (by rw [hy, e.symm_apply_apply])
          simp [h, hy]
      simp_rw [hite]
      simp [reindexChan]

lemma chanLorenz_reindex {α β : Type*} [Fintype α] [Fintype β]
    (c : BinChan α) (e : α ≃ β) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    chanLorenz (reindexChan c e) x = chanLorenz c x :=
  le_antisymm
    (chanLorenz_le_of_degrades (degrades_reindex c e).1 hx0 hx1)
    (chanLorenz_le_of_degrades (degrades_reindex c e).2 hx0 hx1)

lemma chanTV_reindex {α β : Type*} [Fintype α] [Fintype β]
    (c : BinChan α) (e : α ≃ β) :
    chanTV (reindexChan c e) = chanTV c :=
  le_antisymm
    (chanTV_le_of_degrades (degrades_reindex c e).1)
    (chanTV_le_of_degrades (degrades_reindex c e).2)

private lemma exists_sorted_equiv {α : Type*} [Fintype α] (c : BinChan α) :
    ∃ e : α ≃ Fin (Fintype.card α),
      Antitone (fun i : Fin (Fintype.card α) => (reindexChan c e).P i / (reindexChan c e).Q i) := by
  classical
  let e0 : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let r : Fin (Fintype.card α) → ℝ := fun i => -(c.P (e0.symm i) / c.Q (e0.symm i))
  let σ : Equiv.Perm (Fin (Fintype.card α)) := Tuple.sort r
  refine ⟨e0.trans σ.symm, ?_⟩
  intro i j hij
  have hmono : r (σ i) ≤ r (σ j) := Tuple.monotone_sort r hij
  change c.P ((e0.trans σ.symm).symm j) / c.Q ((e0.trans σ.symm).symm j) ≤
    c.P ((e0.trans σ.symm).symm i) / c.Q ((e0.trans σ.symm).symm i)
  have hsym : ∀ k : Fin (Fintype.card α), (e0.trans σ.symm).symm k = e0.symm (σ k) := fun k => rfl
  rw [hsym i, hsym j]
  dsimp [r] at hmono
  linarith

def prefSum {n : ℕ} (w : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, if (i : ℕ) < k then w i else 0

lemma prefSum_zero {n : ℕ} (w : Fin n → ℝ) : prefSum w 0 = 0 := by
  simp [prefSum]

lemma prefSum_self {n : ℕ} (w : Fin n → ℝ) : prefSum w n = ∑ i : Fin n, w i := by
  unfold prefSum
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [i.isLt]

lemma prefSum_succ {n : ℕ} (w : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    prefSum w (k + 1) = prefSum w k + w ⟨k, hk⟩ := by
  unfold prefSum
  have hsplit : ∀ i : Fin n,
      (if (i : ℕ) < k + 1 then w i else 0) =
      (if (i : ℕ) < k then w i else 0) + (if i = ⟨k, hk⟩ then w i else 0) := by
    intro i
    by_cases h1 : (i : ℕ) < k
    · have h2 : (i : ℕ) < k + 1 := Nat.lt_succ_of_lt h1
      have h3 : i ≠ ⟨k, hk⟩ := fun heq => by simp [heq] at h1
      simp [h1, h2, h3]
    · by_cases h2 : i = ⟨k, hk⟩
      · subst h2; simp
      · have h3 : ¬ (i : ℕ) < k + 1 := by
          intro hlt
          have hne : (i : ℕ) ≠ k := fun h => h2 (Fin.ext h)
          omega
        simp [h1, h2, h3]
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp

lemma prefSum_mono {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    Monotone (prefSum w) := by
  intro a b hab
  unfold prefSum
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact hw i
  · exact le_rfl

lemma prefSum_nonneg {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (k : ℕ) :
    0 ≤ prefSum w k := by
  rw [← prefSum_zero w]
  exact prefSum_mono hw (Nat.zero_le k)

private lemma sum_fin_lt_eq_sum_range {r : ℕ} (F : ℕ → ℝ) :
    ∀ {k : ℕ}, k ≤ r →
      (∑ j : Fin r, if (j : ℕ) < k then F (j : ℕ) else 0) = ∑ j ∈ Finset.range k, F j
  | 0, _ => by simp
  | k + 1, hk => by
      rw [Finset.sum_range_succ, ← sum_fin_lt_eq_sum_range F (Nat.le_of_succ_le hk)]
      have hsplit : ∀ j : Fin r,
          (if (j : ℕ) < k + 1 then F (j : ℕ) else 0) =
          (if (j : ℕ) < k then F (j : ℕ) else 0) +
          (if j = ⟨k, hk⟩ then F (j : ℕ) else 0) := by
        intro j
        by_cases h1 : (j : ℕ) < k
        · have h2 : (j : ℕ) < k + 1 := Nat.lt_succ_of_lt h1
          have h3 : j ≠ ⟨k, hk⟩ := fun heq => by simp [heq] at h1
          simp [h1, h2, h3]
        · by_cases h2 : j = ⟨k, hk⟩
          · subst h2; simp
          · have h3 : ¬ (j : ℕ) < k + 1 := by
              intro hlt
              have hne : (j : ℕ) ≠ k := fun h => h2 (Fin.ext h)
              omega
            simp [h1, h2, h3]
      simp_rw [hsplit, Finset.sum_add_distrib]
      simp

private lemma sum_fin_eq_sum_range {r : ℕ} (F : ℕ → ℝ) :
    (∑ j : Fin r, F (j : ℕ)) = ∑ j ∈ Finset.range r, F j := by
  have h := sum_fin_lt_eq_sum_range (r := r) F (k := r) le_rfl
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [j.isLt]

private lemma overlap_step {a b s t : ℝ} (hst : s ≤ t) :
    max 0 (min b s - a) + max 0 (min b t - max a s) = max 0 (min b t - a) := by
  rcases le_total s a with hsa | has
  · have h1 : min b s - a ≤ 0 := by linarith [min_le_right b s]
    rw [max_eq_left h1, zero_add, max_eq_left hsa]
  · rcases le_total s b with hsb | hbs
    · have h1 : min b s = s := min_eq_right hsb
      have h2 : max a s = s := max_eq_right has
      have h3 : s ≤ min b t := le_min hsb hst
      rw [h1, h2, max_eq_right (sub_nonneg.mpr has), max_eq_right (sub_nonneg.mpr h3),
        max_eq_right (sub_nonneg.mpr (le_trans has h3))]
      ring
    · have h1 : min b s = b := min_eq_left hbs
      have h2 : min b t = b := min_eq_left (le_trans hbs hst)
      have h3 : max a s = s := max_eq_right has
      rw [h1, h2, h3, max_eq_left (sub_nonpos.mpr hbs), add_zero]

private lemma sum_overlap_range {t : ℕ → ℝ} (ht0 : t 0 = 0) (ht_mono : ∀ j, t j ≤ t (j + 1))
    {a b : ℝ} (ha0 : 0 ≤ a) :
    ∀ k : ℕ, ∑ j ∈ Finset.range k, max 0 (min b (t (j + 1)) - max a (t j)) =
      max 0 (min b (t k) - a)
  | 0 => by
      simp [ht0, max_eq_left (show min b 0 - a ≤ 0 by linarith [min_le_right b 0])]
  | k + 1 => by
      rw [Finset.sum_range_succ, sum_overlap_range ht0 ht_mono ha0 k]
      exact overlap_step (ht_mono k)

/-- Greedy Neyman-Pearson optimality for a ratio-sorted channel `c : BinChan (Fin m)`:
the interval-prefix test `f_y i := max 0 (min (u (i + 1)) y - u i) / c.Q i`
achieves `chanLorenz c y`. -/
lemma sorted_greedy_eq_chanLorenz {m : ℕ} (c : BinChan (Fin m))
    (hQ : ∀ i, 0 < c.Q i) (hsorted : Antitone (fun i : Fin m => c.P i / c.Q i))
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∑ i : Fin m, (max 0 (min (prefSum c.Q ((i : ℕ) + 1)) y - prefSum c.Q (i : ℕ)) / c.Q i) * c.P i =
      chanLorenz c y := by
  set u : ℕ → ℝ := prefSum c.Q
  let fy : Fin m → ℝ := fun i => max 0 (min (u ((i : ℕ) + 1)) y - u (i : ℕ)) / c.Q i
  have hu0 : u 0 = 0 := prefSum_zero c.Q
  have hum : u m = 1 := (prefSum_self c.Q).trans c.sum_Q
  have hu_mono : Monotone u := prefSum_mono c.Q_nonneg
  have hu_step : ∀ i : Fin m, u ((i : ℕ) + 1) = u (i : ℕ) + c.Q i := fun i =>
    prefSum_succ c.Q i.isLt
  have hfy_bounds : ∀ i : Fin m, 0 ≤ fy i ∧ fy i ≤ 1 := by
    intro i
    dsimp [fy]
    constructor
    · exact div_nonneg (le_max_left _ _) (le_of_lt (hQ i))
    · rw [div_le_one (hQ i)]
      refine max_le (le_of_lt (hQ i)) ?_
      linarith [min_le_left (u ((i : ℕ) + 1)) y, hu_step i]
  have hfy_Q : ∑ i : Fin m, fy i * c.Q i = y := by
    have hterm : ∀ i : Fin m, fy i * c.Q i =
        max 0 (min y (u ((i : ℕ) + 1)) - max 0 (u (i : ℕ))) := by
      intro i
      dsimp [fy]
      rw [div_mul_cancel₀ _ (ne_of_gt (hQ i)), min_comm, max_eq_right (prefSum_nonneg c.Q_nonneg _)]
    simp_rw [hterm]
    rw [sum_fin_eq_sum_range (fun j => max 0 (min y (u (j + 1)) - max 0 (u j)))]
    rw [sum_overlap_range hu0 (fun j => hu_mono (Nat.le_succ j)) le_rfl m]
    rw [hum, min_eq_left hy1, sub_zero, max_eq_right hy0]
  refine le_antisymm (le_chanLorenz_of_mem c ⟨fy, hfy_bounds, hfy_Q, rfl⟩) ?_
  rcases eq_or_lt_of_le hy1 with rfl | hy_lt1
  · rw [chanLorenz_one]
    have hfy1 : ∀ i : Fin m, fy i = 1 := by
      intro i
      dsimp [fy]
      have hle1 : u ((i : ℕ) + 1) ≤ 1 := by
        rw [← hum]; exact hu_mono (Nat.succ_le_of_lt i.isLt)
      rw [min_eq_left hle1, hu_step i]
      have : u (i : ℕ) + c.Q i - u (i : ℕ) = c.Q i := by ring
      rw [this, max_eq_right (le_of_lt (hQ i)), div_self (ne_of_gt (hQ i))]
    change 1 ≤ ∑ i : Fin m, fy i * c.P i
    simp_rw [hfy1, one_mul, c.sum_P]
    exact le_rfl
  · refine csSup_le (chanLorenzSet_nonempty c hy0 hy1) ?_
    rintro s ⟨f, hf, hQ_f, rfl⟩
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0
      have hsum := c.sum_Q
      rw [Fin.sum_univ_zero] at hsum
      norm_num at hsum
    let S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => y < u ((i : ℕ) + 1))
    have hS_ne : S.Nonempty := by
      refine ⟨⟨m - 1, by omega⟩, ?_⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hm1 : m - 1 + 1 = m := by omega
      rw [hm1, hum]
      exact hy_lt1
    set i₀ : Fin m := S.min' hS_ne
    have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hS_ne
    have hi₀_gt : y < u ((i₀ : ℕ) + 1) := (Finset.mem_filter.mp hi₀_mem).2
    set lam : ℝ := c.P i₀ / c.Q i₀
    have hsum_Q_diff : ∑ i : Fin m, (fy i - f i) * c.Q i = 0 := by
      have : ∑ i : Fin m, (fy i - f i) * c.Q i = ∑ i, fy i * c.Q i - ∑ i, f i * c.Q i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hfy_Q, hQ_f, sub_self]
    have hnonneg : 0 ≤ ∑ i : Fin m, (fy i - f i) * (c.P i - lam * c.Q i) := by
      refine Finset.sum_nonneg fun i _ => ?_
      rcases lt_trichotomy i i₀ with hlt | rfl | hgt
      · have hi_notS : i ∉ S := fun hm => not_le_of_gt hlt (Finset.min'_le S i hm)
        have hule : u ((i : ℕ) + 1) ≤ y := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi_notS
          exact hi_notS
        have hfy_i : fy i = 1 := by
          dsimp [fy]
          rw [min_eq_left hule, hu_step i]
          have : u (i : ℕ) + c.Q i - u (i : ℕ) = c.Q i := by ring
          rw [this, max_eq_right (le_of_lt (hQ i)), div_self (ne_of_gt (hQ i))]
        have h1 : 0 ≤ fy i - f i := by rw [hfy_i]; linarith [(hf i).2]
        have hrat : lam ≤ c.P i / c.Q i := hsorted (le_of_lt hlt)
        have h2 : 0 ≤ c.P i - lam * c.Q i := by
          have := (le_div_iff₀ (hQ i)).mp hrat
          linarith
        exact mul_nonneg h1 h2
      · have h0 : c.P i₀ - lam * c.Q i₀ = 0 := by
          dsimp [lam]; rw [div_mul_cancel₀ _ (ne_of_gt (hQ i₀)), sub_self]
        rw [h0, mul_zero]
      · have hu_gt : y < u (i : ℕ) :=
          lt_of_lt_of_le hi₀_gt (hu_mono (Nat.succ_le_of_lt hgt))
        have hfy_i : fy i = 0 := by
          dsimp [fy]
          have hle0 : min (u ((i : ℕ) + 1)) y - u (i : ℕ) ≤ 0 := by
            linarith [min_le_right (u ((i : ℕ) + 1)) y]
          rw [max_eq_left hle0, zero_div]
        have h1 : fy i - f i ≤ 0 := by rw [hfy_i]; linarith [(hf i).1]
        have hrat : c.P i / c.Q i ≤ lam := hsorted (le_of_lt hgt)
        have h2 : c.P i - lam * c.Q i ≤ 0 := by
          have := (div_le_iff₀ (hQ i)).mp hrat
          linarith
        exact mul_nonneg_of_nonpos_of_nonpos h1 h2
    have hrew : ∑ i : Fin m, (fy i - f i) * (c.P i - lam * c.Q i) =
        ∑ i : Fin m, fy i * c.P i - ∑ i : Fin m, f i * c.P i := by
      have h1 : ∑ i : Fin m, (fy i - f i) * (c.P i - lam * c.Q i) =
          (∑ i : Fin m, fy i * c.P i - ∑ i : Fin m, f i * c.P i) -
          lam * ∑ i : Fin m, (fy i - f i) * c.Q i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h1, hsum_Q_diff, mul_zero, sub_zero]
    linarith

/-- Stage 1 of Constructive Finite Blackwell (Interval-Overlap Kernel):
For ratio-sorted channels `c₁ : BinChan (Fin m)` and `c₂ : BinChan (Fin r)` with `0 < Q` and
`chanLorenz c₂ ≤ chanLorenz c₁`, there exists `c₁' : BinChan (Fin r)` with `Degrades c₁ c₁'`,
`c₁'.Q = c₂.Q`, and prefix dominance `prefSum c₂.P k ≤ prefSum c₁'.P k` for all `k ≤ r`. -/
private lemma blackwell_stage1_interval_overlap {m r : ℕ}
    (c₁ : BinChan (Fin m)) (c₂ : BinChan (Fin r))
    (hQ₁ : ∀ i, 0 < c₁.Q i)
    (hsorted₁ : Antitone (fun i : Fin m => c₁.P i / c₁.Q i))
    (hlor : ∀ x ∈ Set.Icc (0 : ℝ) 1, chanLorenz c₂ x ≤ chanLorenz c₁ x) :
    ∃ c₁' : BinChan (Fin r),
      Degrades c₁ c₁' ∧
      (∀ j, c₁'.Q j = c₂.Q j) ∧
      (∀ k : ℕ, k ≤ r → prefSum c₂.P k ≤ prefSum c₁'.P k) := by
  set u : ℕ → ℝ := prefSum c₁.Q
  set x : ℕ → ℝ := prefSum c₂.Q
  have hu0 : u 0 = 0 := prefSum_zero c₁.Q
  have hum : u m = 1 := (prefSum_self c₁.Q).trans c₁.sum_Q
  have hu_mono : Monotone u := prefSum_mono c₁.Q_nonneg
  have hu_step : ∀ i : Fin m, u ((i : ℕ) + 1) = u (i : ℕ) + c₁.Q i := fun i =>
    prefSum_succ c₁.Q i.isLt
  have hx0 : x 0 = 0 := prefSum_zero c₂.Q
  have hxr : x r = 1 := (prefSum_self c₂.Q).trans c₂.sum_Q
  have hx_mono : Monotone x := prefSum_mono c₂.Q_nonneg
  have hx_step : ∀ j : Fin r, x ((j : ℕ) + 1) = x (j : ℕ) + c₂.Q j := fun j =>
    prefSum_succ c₂.Q j.isLt
  let ov : Fin m → Fin r → ℝ := fun i j =>
    max 0 (min (u ((i : ℕ) + 1)) (x ((j : ℕ) + 1)) - max (u (i : ℕ)) (x (j : ℕ)))
  let M : Fin m → Fin r → ℝ := fun i j => ov i j / c₁.Q i
  have hM0 : ∀ i j, 0 ≤ M i j := fun i j =>
    div_nonneg (le_max_left _ _) (le_of_lt (hQ₁ i))
  have hov_row_prefix : ∀ (i : Fin m) (k : ℕ), k ≤ r →
      (∑ j : Fin r, if (j : ℕ) < k then ov i j else 0) =
      max 0 (min (u ((i : ℕ) + 1)) (x k) - u (i : ℕ)) := by
    intro i k hk
    rw [sum_fin_lt_eq_sum_range (fun j =>
      max 0 (min (u ((i : ℕ) + 1)) (x (j + 1)) - max (u (i : ℕ)) (x j))) hk]
    exact sum_overlap_range hx0 (fun j => hx_mono (Nat.le_succ j))
      (prefSum_nonneg c₁.Q_nonneg _) k
  have hM1 : ∀ i : Fin m, ∑ j : Fin r, M i j = 1 := by
    intro i
    dsimp [M]
    rw [← Finset.sum_div]
    have hsum : ∑ j : Fin r, ov i j = c₁.Q i := by
      have h := hov_row_prefix i r le_rfl
      have hlhs : (∑ j : Fin r, if (j : ℕ) < r then ov i j else 0) = ∑ j : Fin r, ov i j :=
        Finset.sum_congr rfl fun j _ => by simp [j.isLt]
      rw [hlhs, hxr] at h
      have hle1 : u ((i : ℕ) + 1) ≤ 1 := by
        rw [← hum]; exact hu_mono (Nat.succ_le_of_lt i.isLt)
      rw [min_eq_left hle1, hu_step i] at h
      have : u (i : ℕ) + c₁.Q i - u (i : ℕ) = c₁.Q i := by ring
      rw [this, max_eq_right (le_of_lt (hQ₁ i))] at h
      exact h
    rw [hsum, div_self (ne_of_gt (hQ₁ i))]
  have hQ_push : ∀ j : Fin r, ∑ i : Fin m, c₁.Q i * M i j = c₂.Q j := by
    intro j
    have hterm : ∀ i : Fin m, c₁.Q i * M i j =
        max 0 (min (x ((j : ℕ) + 1)) (u ((i : ℕ) + 1)) - max (x (j : ℕ)) (u (i : ℕ))) := by
      intro i
      dsimp [M, ov]
      rw [mul_div_cancel₀ _ (ne_of_gt (hQ₁ i)), min_comm (u _), max_comm (u _)]
    simp_rw [hterm]
    rw [sum_fin_eq_sum_range (fun i =>
      max 0 (min (x ((j : ℕ) + 1)) (u (i + 1)) - max (x (j : ℕ)) (u i)))]
    rw [sum_overlap_range hu0 (fun i => hu_mono (Nat.le_succ i))
      (prefSum_nonneg c₂.Q_nonneg _) m]
    rw [hum]
    have hle1 : x ((j : ℕ) + 1) ≤ 1 := by
      rw [← hxr]; exact hx_mono (Nat.succ_le_of_lt j.isLt)
    rw [min_eq_left hle1, hx_step j]
    have : x (j : ℕ) + c₂.Q j - x (j : ℕ) = c₂.Q j := by ring
    rw [this, max_eq_right (c₂.Q_nonneg j)]
  let c₁' : BinChan (Fin r) :=
    { P := fun j => ∑ i : Fin m, c₁.P i * M i j
      Q := fun j => ∑ i : Fin m, c₁.Q i * M i j
      P_nonneg := fun j => Finset.sum_nonneg fun i _ => mul_nonneg (c₁.P_nonneg i) (hM0 i j)
      Q_nonneg := fun j => Finset.sum_nonneg fun i _ => mul_nonneg (c₁.Q_nonneg i) (hM0 i j)
      sum_P := by
        rw [Finset.sum_comm]
        calc
          ∑ i : Fin m, ∑ j : Fin r, c₁.P i * M i j
            = ∑ i : Fin m, c₁.P i * ∑ j : Fin r, M i j :=
                Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
          _ = ∑ i : Fin m, c₁.P i := Finset.sum_congr rfl fun i _ => by rw [hM1 i, mul_one]
          _ = 1 := c₁.sum_P
      sum_Q := by
        simp_rw [hQ_push]
        exact c₂.sum_Q }
  refine ⟨c₁', ⟨M, hM0, hM1, fun _ => rfl, fun _ => rfl⟩, hQ_push, ?_⟩
  intro k hk
  have hxk0 : 0 ≤ x k := prefSum_nonneg c₂.Q_nonneg k
  have hxk1 : x k ≤ 1 := by rw [← hxr]; exact hx_mono hk
  have hc₁'_pref : prefSum c₁'.P k = chanLorenz c₁ (x k) := by
    rw [← sorted_greedy_eq_chanLorenz c₁ hQ₁ hsorted₁ hxk0 hxk1]
    unfold prefSum
    calc
      ∑ j : Fin r, (if (j : ℕ) < k then ∑ i : Fin m, c₁.P i * M i j else 0)
        = ∑ j : Fin r, ∑ i : Fin m, if (j : ℕ) < k then c₁.P i * M i j else 0 :=
            Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      _ = ∑ i : Fin m, ∑ j : Fin r, if (j : ℕ) < k then c₁.P i * M i j else 0 := Finset.sum_comm
      _ = ∑ i : Fin m, (c₁.P i / c₁.Q i) * (∑ j : Fin r, if (j : ℕ) < k then ov i j else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp [M]; split_ifs <;> ring
      _ = ∑ i : Fin m, (max 0 (min (u ((i : ℕ) + 1)) (x k) - u (i : ℕ)) / c₁.Q i) * c₁.P i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hov_row_prefix i k hk]
            ring
  let A : Finset (Fin r) := Finset.univ.filter (fun j : Fin r => (j : ℕ) < k)
  have hA_Q : ∑ j ∈ A, c₂.Q j = x k := by
    dsimp [x, prefSum, A]
    rw [Finset.sum_filter]
  have hA_P : ∑ j ∈ A, c₂.P j = prefSum c₂.P k := by
    dsimp [prefSum, A]
    rw [Finset.sum_filter]
  have hsub : prefSum c₂.P k ≤ chanLorenz c₂ (x k) := by
    rw [← hA_P, ← hA_Q]
    exact sum_P_subset_le_chanLorenz c₂ A
  rw [hc₁'_pref]
  exact hsub.trans (hlor (x k) ⟨hxk0, hxk1⟩)

/-- Stage 2 of Constructive Finite Blackwell (Weighted Robin-Hood Induction):
If `c` and `d` share the same strictly positive `Q`, `d` is sorted by non-increasing ratio `P/Q`,
and `c.P` prefix-dominates `d.P`, then `Degrades c d` by a finite chain of `2 × 2` swap kernels. -/
private lemma blackwell_stage2_robin_hood {r : ℕ} (d : BinChan (Fin r))
    (hdQ : ∀ j, 0 < d.Q j) (hd_sorted : Antitone (fun j : Fin r => d.P j / d.Q j)) :
    ∀ (n : ℕ) (c : BinChan (Fin r)),
      (Finset.univ.filter (fun j : Fin r => c.P j ≠ d.P j)).card ≤ n →
      (∀ j, c.Q j = d.Q j) →
      (∀ k : ℕ, k ≤ r → prefSum d.P k ≤ prefSum c.P k) →
      Degrades c d := by
  intro n
  induction n with
  | zero =>
      intro c hcard hQ _
      have hall : ∀ j : Fin r, c.P j = d.P j := by
        intro j
        by_contra hne
        have hmem : j ∈ Finset.univ.filter (fun l : Fin r => c.P l ≠ d.P l) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
        have hpos : 0 < (Finset.univ.filter (fun l : Fin r => c.P l ≠ d.P l)).card :=
          Finset.card_pos.mpr ⟨j, hmem⟩
        omega
      refine ⟨fun i j => if i = j then 1 else 0, ?_, ?_, ?_, ?_⟩
      · intro i j; dsimp only; split_ifs <;> norm_num
      · intro i; simp
      · intro j; simp [hall j]
      · intro j; simp [hQ j]
  | succ n ih =>
      intro c hcard hQ hpref
      by_cases hall : ∀ j : Fin r, c.P j = d.P j
      · refine ⟨fun i j => if i = j then 1 else 0, ?_, ?_, ?_, ?_⟩
        · intro i j; dsimp only; split_ifs <;> norm_num
        · intro i; simp
        · intro j; simp [hall j]
        · intro j; simp [hQ j]
      · push Not at hall
        -- Find the first index `k` with `c.P k < d.P k`.
        let S_lt : Finset (Fin r) := Finset.univ.filter (fun l : Fin r => c.P l < d.P l)
        have hS_lt_ne : S_lt.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hge : ∀ l : Fin r, d.P l ≤ c.P l := by
            intro l
            by_contra hlt
            push Not at hlt
            have : l ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt⟩
            rw [hempty] at this
            exact Finset.notMem_empty l this
          have hsum0 : ∑ l : Fin r, (c.P l - d.P l) = 0 := by
            rw [Finset.sum_sub_distrib, c.sum_P, d.sum_P, sub_self]
          have hzero :=
            (Finset.sum_eq_zero_iff_of_nonneg fun l _ => sub_nonneg.mpr (hge l)).mp hsum0
          rcases hall with ⟨l0, hl0⟩
          have : c.P l0 - d.P l0 = 0 := hzero l0 (Finset.mem_univ l0)
          exact hl0 (sub_eq_zero.mp this)
        set k : Fin r := S_lt.min' hS_lt_ne
        have hk_lt : c.P k < d.P k := (Finset.mem_filter.mp (Finset.min'_mem S_lt hS_lt_ne)).2
        have hlt_k_ge : ∀ l : Fin r, l < k → d.P l ≤ c.P l := by
          intro l hlk
          by_contra hlt
          push Not at hlt
          have hmem : l ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt⟩
          exact not_le_of_gt hlk (Finset.min'_le S_lt l hmem)
        -- Find the largest index `j < k` with `d.P j < c.P j`.
        let S_gt : Finset (Fin r) :=
          Finset.univ.filter (fun l : Fin r => l < k ∧ d.P l < c.P l)
        have hS_gt_ne : S_gt.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hle_k : ∀ l : Fin r, (l : ℕ) < (k : ℕ) → c.P l ≤ d.P l := by
            intro l hlk
            by_contra hgt
            push Not at hgt
            have : l ∈ S_gt := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlk, hgt⟩
            rw [hempty] at this
            exact Finset.notMem_empty l this
          have hpref_k_le : prefSum c.P (k : ℕ) ≤ prefSum d.P (k : ℕ) := by
            unfold prefSum
            refine Finset.sum_le_sum fun l _ => ?_
            split_ifs with h
            · exact hle_k l h
            · exact le_rfl
          have hpref_succ := hpref ((k : ℕ) + 1) (Nat.succ_le_of_lt k.isLt)
          rw [prefSum_succ d.P k.isLt, prefSum_succ c.P k.isLt] at hpref_succ
          linarith
        set j : Fin r := S_gt.max' hS_gt_ne
        have hj_mem := Finset.mem_filter.mp (Finset.max'_mem S_gt hS_gt_ne)
        have hjk : j < k := hj_mem.2.1
        have hj_gt : d.P j < c.P j := hj_mem.2.2
        have hjk_ne : j ≠ k := ne_of_lt hjk
        have hmid_eq : ∀ l : Fin r, j < l → l < k → c.P l = d.P l := by
          intro l hjl hlk
          refine le_antisymm ?_ (hlt_k_ge l hlk)
          by_contra hgt
          push Not at hgt
          have hmem : l ∈ S_gt := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlk, hgt⟩
          exact not_le_of_gt hjl (Finset.le_max' S_gt l hmem)
        -- Ratio separation and Robin-Hood transfer parameters.
        have hcQj : 0 < c.Q j := by rw [hQ j]; exact hdQ j
        have hcQk : 0 < c.Q k := by rw [hQ k]; exact hdQ k
        have hr_k_lt : c.P k / c.Q k < d.P k / d.Q k := by
          rw [hQ k]; exact div_lt_div_of_pos_right hk_lt (hdQ k)
        have hr_d_le : d.P k / d.Q k ≤ d.P j / d.Q j := hd_sorted (le_of_lt hjk)
        have hr_j_lt : d.P j / d.Q j < c.P j / c.Q j := by
          rw [hQ j]; exact div_lt_div_of_pos_right hj_gt (hdQ j)
        set Δ : ℝ := c.P j / c.Q j - c.P k / c.Q k
        have hΔ_pos : 0 < Δ := by dsimp [Δ]; linarith
        set δ : ℝ := min (c.P j - d.P j) (d.P k - c.P k)
        have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hj_gt) (sub_pos.mpr hk_lt)
        set t : ℝ := δ / Δ
        have ht_pos : 0 < t := div_pos hδ_pos hΔ_pos
        set α : ℝ := t / c.Q j
        set β : ℝ := t / c.Q k
        have hα_pos : 0 < α := div_pos ht_pos hcQj
        have hβ_pos : 0 < β := div_pos ht_pos hcQk
        have hα_le1 : α ≤ 1 := by
          dsimp [α, t]
          rw [div_le_one hcQj, div_le_iff₀ hΔ_pos]
          have h1 : (c.P k / c.Q k) * c.Q j < d.P j := by
            have hlt : c.P k / c.Q k < d.P j / d.Q j := by linarith
            rw [← hQ j] at hlt
            exact (lt_div_iff₀ hcQj).mp hlt
          have h2 : Δ * c.Q j = c.P j - (c.P k / c.Q k) * c.Q j := by
            dsimp [Δ]; field_simp [ne_of_gt hcQj]
          linarith [min_le_left (c.P j - d.P j) (d.P k - c.P k)]
        have hβ_le1 : β ≤ 1 := by
          dsimp [β, t]
          rw [div_le_one hcQk, div_le_iff₀ hΔ_pos]
          have h1 : d.P k < (c.P j / c.Q j) * c.Q k := by
            have hlt : d.P k / d.Q k < c.P j / c.Q j := by linarith
            rw [← hQ k] at hlt
            exact (div_lt_iff₀ hcQk).mp hlt
          have h2 : Δ * c.Q k = (c.P j / c.Q j) * c.Q k - c.P k := by
            dsimp [Δ]; field_simp [ne_of_gt hcQk]
          linarith [min_le_right (c.P j - d.P j) (d.P k - c.P k)]
        -- Construct the `2 × 2` Robin-Hood swap Markov kernel `K`.
        let K : Fin r → Fin r → ℝ := fun i l =>
          if i = j then (if l = j then 1 - α else if l = k then α else 0)
          else if i = k then (if l = j then β else if l = k then 1 - β else 0)
          else (if i = l then 1 else 0)
        have hK0 : ∀ i l, 0 ≤ K i l := by
          intro i l
          dsimp [K]
          split_ifs <;> linarith
        have hK1 : ∀ i, ∑ l : Fin r, K i l = 1 := by
          intro i
          dsimp [K]
          split_ifs with hij hik
          · have hsplit : ∀ l : Fin r,
                (if l = j then 1 - α else if l = k then α else 0) =
                (if l = j then 1 - α else 0) + (if l = k then α else 0) := by
              intro l
              by_cases hlj : l = j
              · subst hlj; simp [hjk_ne]
              · simp [hlj]
            simp_rw [hsplit, Finset.sum_add_distrib]
            simp
          · have hsplit : ∀ l : Fin r,
                (if l = j then β else if l = k then 1 - β else 0) =
                (if l = j then β else 0) + (if l = k then 1 - β else 0) := by
              intro l
              by_cases hlj : l = j
              · subst hlj; simp [hjk_ne]
              · simp [hlj]
            simp_rw [hsplit, Finset.sum_add_distrib]
            simp
          · simp
        let c' : BinChan (Fin r) :=
          { P := fun l => ∑ i : Fin r, c.P i * K i l
            Q := fun l => ∑ i : Fin r, c.Q i * K i l
            P_nonneg := fun l => Finset.sum_nonneg fun i _ => mul_nonneg (c.P_nonneg i) (hK0 i l)
            Q_nonneg := fun l => Finset.sum_nonneg fun i _ => mul_nonneg (c.Q_nonneg i) (hK0 i l)
            sum_P := by
              rw [Finset.sum_comm]
              calc
                ∑ i : Fin r, ∑ l : Fin r, c.P i * K i l
                  = ∑ i : Fin r, c.P i * ∑ l : Fin r, K i l :=
                      Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
                _ = ∑ i : Fin r, c.P i := Finset.sum_congr rfl fun i _ => by rw [hK1 i, mul_one]
                _ = 1 := c.sum_P
            sum_Q := by
              rw [Finset.sum_comm]
              calc
                ∑ i : Fin r, ∑ l : Fin r, c.Q i * K i l
                  = ∑ i : Fin r, c.Q i * ∑ l : Fin r, K i l :=
                      Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
                _ = ∑ i : Fin r, c.Q i := Finset.sum_congr rfl fun i _ => by rw [hK1 i, mul_one]
                _ = 1 := c.sum_Q }
        have hdeg_step : Degrades c c' := ⟨K, hK0, hK1, fun _ => rfl, fun _ => rfl⟩
        -- Helper formula for evaluating `∑ i, w i * K i l`.
        have hpush : ∀ (w : Fin r → ℝ) (l : Fin r),
            ∑ i : Fin r, w i * K i l =
              if l = j then w j * (1 - α) + w k * β
              else if l = k then w j * α + w k * (1 - β)
              else w l := by
          intro w l
          by_cases hlj : l = j
          · subst hlj
            have hterm : ∀ i : Fin r, w i * K i j =
                (if i = j then w j * (1 - α) else 0) + (if i = k then w k * β else 0) := by
              intro i; dsimp [K]
              by_cases hij : i = j
              · subst hij; simp [hjk_ne]
              · by_cases hik : i = k
                · subst hik; simp [hjk_ne.symm]
                · simp [hij, hik]
            simp_rw [hterm, Finset.sum_add_distrib]
            simp
          · by_cases hlk : l = k
            · subst hlk
              have hterm : ∀ i : Fin r, w i * K i k =
                  (if i = j then w j * α else 0) + (if i = k then w k * (1 - β) else 0) := by
                intro i; dsimp [K]
                by_cases hij : i = j
                · subst hij; simp [hjk_ne, hjk_ne.symm]
                · by_cases hik : i = k
                  · subst hik; simp [hjk_ne.symm]
                  · simp [hij, hik]
              simp_rw [hterm, Finset.sum_add_distrib]
              simp [hlj]
            · have hterm : ∀ i : Fin r, w i * K i l = if i = l then w l else 0 := by
                intro i; dsimp [K]
                by_cases hij : i = j
                · subst hij; simp [hlj, hlk, Ne.symm hlj]
                · by_cases hik : i = k
                  · subst hik; simp [hlj, hlk, Ne.symm hlk]
                  · by_cases hil : i = l
                    · subst hil; simp [hij, hik]
                    · simp [hij, hik, hil]
              simp_rw [hterm]
              simp [hlj, hlk]
        have hc'Q : ∀ l : Fin r, c'.Q l = d.Q l := by
          intro l
          change ∑ i : Fin r, c.Q i * K i l = d.Q l
          rw [hpush c.Q l]
          split_ifs with hlj hlk
          · subst hlj
            dsimp [α, β]
            rw [← hQ j]; field_simp [ne_of_gt hcQj, ne_of_gt hcQk]; ring
          · subst hlk
            dsimp [α, β]
            rw [← hQ k]; field_simp [ne_of_gt hcQj, ne_of_gt hcQk]; ring
          · exact hQ l
        have hc'Pj : c'.P j = c.P j - δ := by
          change ∑ i : Fin r, c.P i * K i j = c.P j - δ
          rw [hpush c.P j]
          simp only [↓reduceIte]
          calc
            c.P j * (1 - α) + c.P k * β
              = c.P j - t * Δ := by
                  dsimp [α, β, Δ]
                  ring
            _ = c.P j - δ := by
                  dsimp [t]
                  rw [div_mul_cancel₀ _ (ne_of_gt hΔ_pos)]
        have hc'Pk : c'.P k = c.P k + δ := by
          change ∑ i : Fin r, c.P i * K i k = c.P k + δ
          rw [hpush c.P k]
          simp only [hjk_ne.symm, ↓reduceIte]
          calc
            c.P j * α + c.P k * (1 - β)
              = c.P k + t * Δ := by
                  dsimp [α, β, Δ]
                  ring
            _ = c.P k + δ := by
                  dsimp [t]
                  rw [div_mul_cancel₀ _ (ne_of_gt hΔ_pos)]
        have hc'P_other : ∀ l : Fin r, l ≠ j → l ≠ k → c'.P l = c.P l := by
          intro l hlj hlk
          change ∑ i : Fin r, c.P i * K i l = c.P l
          rw [hpush c.P l]
          simp only [hlj, hlk, ↓reduceIte]
        -- Prefix dominance is preserved for all `m ≤ r`.
        have hc'pref : ∀ m : ℕ, m ≤ r → prefSum d.P m ≤ prefSum c'.P m := by
          intro m hm
          rcases le_or_gt m (k : ℕ) with hmk | hkm
          · -- For `m ≤ k`, `d.P l ≤ c'.P l` holds pointwise for every `l < m`!
            unfold prefSum
            refine Finset.sum_le_sum fun l _ => ?_
            split_ifs with hlm
            · have hlk : l < k := Fin.lt_def.mpr (lt_of_lt_of_le hlm hmk)
              by_cases hlj : l = j
              · subst hlj; rw [hc'Pj]; linarith [min_le_left (c.P j - d.P j) (d.P k - c.P k)]
              · rw [hc'P_other l hlj (ne_of_lt hlk)]
                exact hlt_k_ge l hlk
            · exact le_rfl
          · -- For `k < m`, both `j` and `k` lie below `m`, so `-δ` and `+δ` cancel!
            have heq : prefSum c'.P m = prefSum c.P m := by
              have hdiff : ∀ l : Fin r,
                  (if (l : ℕ) < m then c'.P l else 0) - (if (l : ℕ) < m then c.P l else 0) =
                  (if l = j then -δ else 0) + (if l = k then δ else 0) := by
                intro l
                by_cases hlj : l = j
                · subst hlj
                  have hjm : (j : ℕ) < m := lt_trans hjk hkm
                  simp [hjm, hjk_ne, hc'Pj]
                · by_cases hlk : l = k
                  · subst hlk
                    simp [hkm, hjk_ne.symm, hc'Pk]
                  · simp [hlj, hlk, hc'P_other l hlj hlk]
              have hsum0 : prefSum c'.P m - prefSum c.P m = 0 := by
                unfold prefSum
                rw [← Finset.sum_sub_distrib]
                simp_rw [hdiff, Finset.sum_add_distrib]
                simp
              linarith
            rw [heq]
            exact hpref m hm
        -- Mismatch count strictly decreases.
        have hcard_lt :
            (Finset.univ.filter (fun l : Fin r => c'.P l ≠ d.P l)).card <
            (Finset.univ.filter (fun l : Fin r => c.P l ≠ d.P l)).card := by
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_subset_ne]
          constructor
          · intro l hl
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
            by_cases hlj : l = j
            · subst hlj; exact ne_of_gt hj_gt
            · by_cases hlk : l = k
              · subst hlk; exact ne_of_lt hk_lt
              · rwa [← hc'P_other l hlj hlk]
          · intro heq
            rcases min_choice (c.P j - d.P j) (d.P k - c.P k) with hδ1 | hδ2
            · have hj_in : j ∈ Finset.univ.filter (fun l : Fin r => c.P l ≠ d.P l) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ j, ne_of_gt hj_gt⟩
              rw [← heq] at hj_in
              have hj_ne := (Finset.mem_filter.mp hj_in).2
              exact hj_ne (by rw [hc'Pj]; dsimp [δ]; rw [hδ1]; ring)
            · have hk_in : k ∈ Finset.univ.filter (fun l : Fin r => c.P l ≠ d.P l) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ k, ne_of_lt hk_lt⟩
              rw [← heq] at hk_in
              have hk_ne := (Finset.mem_filter.mp hk_in).2
              exact hk_ne (by rw [hc'Pk]; dsimp [δ]; rw [hδ2]; ring)
        have hcard' : (Finset.univ.filter (fun l : Fin r => c'.P l ≠ d.P l)).card ≤ n := by
          omega
        exact degrades_trans hdeg_step (ih c' hcard' hc'Q hc'pref)

/-- **Constructive Finite Blackwell Theorem:**
For any finite binary channels `c₁ : BinChan α` and `c₂ : BinChan β` with strictly positive `Q`,
dominance of Lorenz curves everywhere on `[0, 1]` implies channel degradation `Degrades c₁ c₂`! -/
theorem lorenz_le_implies_degrades {α β : Type*} [Fintype α] [Fintype β]
    {c₁ : BinChan α} {c₂ : BinChan β}
    (hQ₁ : ∀ x, 0 < c₁.Q x) (hQ₂ : ∀ y, 0 < c₂.Q y)
    (hlor : ∀ x ∈ Set.Icc (0 : ℝ) 1, chanLorenz c₂ x ≤ chanLorenz c₁ x) :
    Degrades c₁ c₂ := by
  obtain ⟨e₁, hs₁⟩ := exists_sorted_equiv c₁
  obtain ⟨e₂, hs₂⟩ := exists_sorted_equiv c₂
  let d₁ := reindexChan c₁ e₁
  let d₂ := reindexChan c₂ e₂
  have hdQ₁ : ∀ i, 0 < d₁.Q i := fun i => hQ₁ (e₁.symm i)
  have hdQ₂ : ∀ j, 0 < d₂.Q j := fun j => hQ₂ (e₂.symm j)
  have hdlor : ∀ x ∈ Set.Icc (0 : ℝ) 1, chanLorenz d₂ x ≤ chanLorenz d₁ x := by
    intro x hx
    rw [chanLorenz_reindex c₂ e₂ hx.1 hx.2, chanLorenz_reindex c₁ e₁ hx.1 hx.2]
    exact hlor x hx
  obtain ⟨c₁', hdeg1, hQ_eq, hpref⟩ :=
    blackwell_stage1_interval_overlap d₁ d₂ hdQ₁ hs₁ hdlor
  have hdeg2 : Degrades c₁' d₂ :=
    blackwell_stage2_robin_hood d₂ hdQ₂ hs₂ _ c₁' le_rfl hQ_eq hpref
  exact degrades_trans (degrades_reindex c₁ e₁).1
    (degrades_trans (degrades_trans hdeg1 hdeg2) (degrades_reindex c₂ e₂).2)

end RootBitEstimation
