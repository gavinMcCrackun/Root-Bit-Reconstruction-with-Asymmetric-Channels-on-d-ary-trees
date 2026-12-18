/-
Copyright (c) 2026 Root Bit Estimation Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Root Bit Estimation Contributors
-/
import Mathlib.Tactic
import Foundation.DTreeModel
import CurvedPhaseBoundary.CurvedWingDetachmentAllD
import CurvedPhaseBoundary.BlackwellContinuityAllD
import CurvedPhaseBoundary.BesselCusp
import CurvedPhaseBoundary.CuspUpperBesselAllD.AnalyticCore

/-!
# Core `d`-ary Cusp-Upper Bessel-Volterra Machinery (`d ≥ 2`)

Provides the uniform-in-`d` (`d ≥ 2`) infrastructure powering `CuspUpperBesselAllD`:
1. **Part I (`d`-ary Edge-Channel Algebra & Rényi-`(1 + ε)` Basin Entry):**
   `edgeTreeChanD`, `degrades_exactDTreeChan_succ_of_edge`, `degrades_edgeD_chain`,
   `one_add_renyiPowerPhi_prodChanD`, and `not_estimableD_of_renyi_basin_all_d`.
2. **Part II (`d`-ary Grid Hockey-Stick Algebra & Zero-Error Continuous Convolution):**
   `hockeyStick_edgeStep_prodD_eq`, `hockeyStick_edgeStep_prodD_le_quad`,
   `contConvTailD`, `discrete_conv_tailD_le_cont`, and `hockeyStick_edgeStep_prodD_le_cont`.
3. **Part III (All-`d` Volterra Drift, Inverse-LLR Bounds & Unified 3-Region Step Margin):**
   `region3_pointwise_volterra_drift_all_d`, `edgeInvLLR_bounds_all_d`,
   `unified_volterra_step_margin_all_d`, and `degrades_volterra_step_of_close_all_d`.
-/

namespace CataloguedProofsAllD.CuspUpperBesselAllD

open scoped BigOperators
open RootBitEstimation RootBitEstimationD
open CataloguedProofsAllD.CurvedWingDetachmentAllD
open CataloguedProofsAllD.BlackwellContinuityAllD

/-! ### Elementary Helpers -/

lemma sum_Ico_telesc_allD (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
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

lemma sum_range_telesc_allD (f : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, (f n - f (n + 1))) = f 0 - f N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

lemma sum_fin_succ_split_allD (N : ℕ) (f : Fin (N + 1) → ℝ) :
    (∑ i : Fin (N + 1), f i) = (∑ j : Fin N, f ⟨j.val, by omega⟩) + f ⟨N, by omega⟩ := by
  let g : ℕ → ℝ := fun n => if h : n < N + 1 then f ⟨n, h⟩ else 0
  have h1 : (∑ i : Fin (N + 1), f i) = ∑ i : Fin (N + 1), g i.val :=
    Finset.sum_congr rfl fun i _ => by simp only [g, i.isLt, ↓reduceDIte]
  have h2 : (∑ j : Fin N, f ⟨j.val, by omega⟩) = ∑ j : Fin N, g j.val :=
    Finset.sum_congr rfl fun j _ => by simp only [g, show j.val < N + 1 by omega, ↓reduceDIte]
  rw [h1, h2, Fin.sum_univ_eq_sum_range g (N + 1), Fin.sum_univ_eq_sum_range g N,
    Finset.sum_range_succ]
  simp only [g, Nat.lt_succ_self, ↓reduceDIte]

lemma exp_neg_nat_le_inv_two_pow_allD (n : ℕ) : Real.exp (-(n : ℝ)) ≤ 1 / (2 : ℝ) ^ n := by
  have h2 : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
    induction n with
    | zero => simp
    | succ m ih =>
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hexp : Real.exp ((m + 1 : ℕ) : ℝ) = Real.exp (m : ℝ) * Real.exp 1 := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        rw [pow_succ, hexp]
        exact mul_le_mul ih h2e (by norm_num) (le_of_lt (Real.exp_pos _))
  have hprod : Real.exp (-(n : ℝ)) * Real.exp (n : ℝ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [h2, hprod, Real.exp_pos (-(n : ℝ))]

lemma log_inv_one_sub_ge_three_fifths_allD {p : ℝ} (hp_lo : 49 / 100 ≤ p) (hp_lt : p < 1) :
    (3 / 5 : ℝ) ≤ Real.log (1 / (1 - p)) := by
  have h1mp : 0 < 1 - p := by linarith
  have he1 : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))]
  have he2 : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 := by
    have hprod : Real.exp (1 / 5 : ℝ) * Real.exp (-(1 / 5 : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith only [he1, hprod, Real.exp_pos (1 / 5 : ℝ)]
  have he3 : Real.exp (3 / 5 : ℝ) ≤ (5 / 4 : ℝ) ^ 3 := by
    have hsplit : Real.exp (3 / 5 : ℝ) =
        Real.exp (1 / 5 : ℝ) * (Real.exp (1 / 5 : ℝ) * Real.exp (1 / 5 : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
    rw [hsplit]
    have hpos : 0 ≤ Real.exp (1 / 5 : ℝ) := (Real.exp_pos _).le
    have hsq : Real.exp (1 / 5 : ℝ) * Real.exp (1 / 5 : ℝ) ≤ (5 / 4 : ℝ) * (5 / 4 : ℝ) :=
      mul_le_mul he2 he2 hpos (by norm_num)
    have hcub := mul_le_mul he2 hsq (by positivity) (by norm_num)
    linarith [show (5 / 4 : ℝ) * ((5 / 4 : ℝ) * (5 / 4 : ℝ)) = (5 / 4 : ℝ) ^ 3 by ring]
  have hle : Real.exp (3 / 5 : ℝ) ≤ 1 / (1 - p) := by
    rw [le_div_iff₀ h1mp]
    nlinarith only [he3, hp_lo, h1mp]
  have hlog : Real.log (Real.exp (3 / 5 : ℝ)) ≤ Real.log (1 / (1 - p)) :=
    Real.log_le_log (Real.exp_pos _) hle
  rwa [Real.log_exp] at hlog

lemma one_add_pow_sub_linear_le_allD {x : ℝ} (hx0 : 0 ≤ x) :
    ∀ d : ℕ, 2 * (d : ℝ) * x ≤ 1 →
      (1 + x) ^ d - 1 - (d : ℝ) * x ≤ (d : ℝ) ^ 2 * x ^ 2
  | 0, _ => by simp
  | m + 1, hbd => by
      have hm_bd : 2 * (m : ℝ) * x ≤ 1 := by push_cast at hbd; nlinarith only [hbd, hx0]
      have ih := one_add_pow_sub_linear_le_allD hx0 m hm_bd
      rw [pow_succ]; push_cast
      have h1 : (1 + x) ^ m ≤ 1 + (m : ℝ) * x + (m : ℝ) ^ 2 * x ^ 2 := by linarith only [ih]
      have h2 : ((m : ℝ) ^ 2 * x ^ 2) * (1 + x) ≤ (m : ℝ) ^ 2 * x ^ 2 + (m : ℝ) * x ^ 2 := by
        have hmx : (m : ℝ) * x ≤ 1 / 2 := by linarith only [hm_bd]
        have hrew : ((m : ℝ) ^ 2 * x ^ 2) * (1 + x) =
            (m : ℝ) ^ 2 * x ^ 2 + ((m : ℝ) * x) * ((m : ℝ) * x ^ 2) := by ring
        have hnn : 0 ≤ (m : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg m) (sq_nonneg x)
        nlinarith only [hmx, hrew, hnn]
      nlinarith only [ih, h1, h2, hx0, sq_nonneg x, Nat.cast_nonneg (α := ℝ) m]

lemma bernoulli_ge_allD {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ m : ℕ, 1 - (m : ℝ) * x ≤ (1 - x) ^ m
  | 0 => by simp
  | m + 1 => by
      have ih := bernoulli_ge_allD hx0 hx1 m
      rw [pow_succ]; push_cast
      have h1 : (1 - (m : ℝ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
        mul_le_mul_of_nonneg_right ih (by linarith only [hx1])
      nlinarith only [h1, sq_nonneg x, Nat.cast_nonneg (α := ℝ) m]

/-- Elementary quadratic upper bound `(1 - x)^m ≤ 1 - m x + m (m - 1) / 2 * x^2` on `[0, 1]`. -/
lemma one_sub_pow_le_quad_allD {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ m : ℕ, (1 - x) ^ m ≤ 1 - (m : ℝ) * x + ((m : ℝ) * ((m : ℝ) - 1) / 2) * x ^ 2
  | 0 => by simp
  | m + 1 => by
      have ih := one_sub_pow_le_quad_allD hx0 hx1 m
      rw [pow_succ]; push_cast
      have h1 : (1 - x) ^ m * (1 - x) ≤
          (1 - (m : ℝ) * x + ((m : ℝ) * ((m : ℝ) - 1) / 2) * x ^ 2) * (1 - x) :=
        mul_le_mul_of_nonneg_right ih (by linarith only [hx1])
      have hcub : 0 ≤ ((m : ℝ) * ((m : ℝ) - 1) / 2) * x ^ 3 := by
        cases m with
        | zero => simp
        | succ k =>
            push_cast
            have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            have h1 : (0 : ℝ) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) / 2 := by nlinarith
            exact mul_nonneg h1 (pow_nonneg hx0 3)
      nlinarith only [h1, hcub]

/-- Elementary cubic upper bound on `1 - (1 - x)^d` for `x ∈ [0, 1]`:
`1 - (1 - x)^d ≤ d x - d (d - 1) / 2 * x^2 + d (d - 1) (d - 2) / 6 * x^3`. -/
lemma one_sub_pow_tail_le_cubic_allD {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ d : ℕ, 1 - (1 - x) ^ d ≤
      (d : ℝ) * x - ((d : ℝ) * ((d : ℝ) - 1) / 2) * x ^ 2 +
        ((d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) / 6) * x ^ 3
  | 0 => by simp
  | m + 1 => by
      have ih := one_sub_pow_tail_le_cubic_allD hx0 hx1 m
      have hq := one_sub_pow_le_quad_allD hx0 hx1 m
      rw [pow_succ]; push_cast
      have hmul : (1 - x) ^ m * (1 - x) = (1 - x) ^ m - (1 - x) ^ m * x := by ring
      have hx_le := mul_le_mul_of_nonneg_right hq hx0
      have hquart : 0 ≤ ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6) * x ^ 3 := by
        rcases m with _ | _ | k
        · simp
        · simp
        · push_cast
          have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have h1 : (0 : ℝ) ≤ ((k : ℝ) + 1 + 1) * ((k : ℝ) + 1 + 1 - 1) *
              ((k : ℝ) + 1 + 1 - 2) / 6 := by nlinarith [sq_nonneg (k : ℝ)]
          exact mul_nonneg h1 (pow_nonneg hx0 3)
      nlinarith only [ih, hmul, hx_le, hquart, sq_nonneg x]

/-- Count of strictly ordered pairs `i < j` in `Fin d`. -/
lemma sum_fin_lt_pairs_allD (d : ℕ) :
    (∑ i : Fin d, ∑ j : Fin d, if i < j then (1 : ℝ) else 0) =
      (d : ℝ) * ((d : ℝ) - 1) / 2 := by
  have hsym : (∑ i : Fin d, ∑ j : Fin d, if i < j then (1 : ℝ) else 0) +
      (∑ i : Fin d, ∑ j : Fin d, if j < i then (1 : ℝ) else 0) +
      (∑ i : Fin d, ∑ j : Fin d, if i = j then (1 : ℝ) else 0) = (d : ℝ) * (d : ℝ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hinner : ∀ i : Fin d,
        (∑ j : Fin d, if i < j then (1 : ℝ) else 0) +
        (∑ j : Fin d, if j < i then (1 : ℝ) else 0) +
        (∑ j : Fin d, if i = j then (1 : ℝ) else 0) = (d : ℝ) := fun i => by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have : ∀ j : Fin d,
          (if i < j then (1 : ℝ) else 0) + (if j < i then (1 : ℝ) else 0) +
            (if i = j then (1 : ℝ) else 0) = 1 := fun j => by
        rcases lt_trichotomy i j with h | rfl | h
        · simp [h, not_lt_of_gt h, ne_of_lt h]
        · simp
        · simp [h, not_lt_of_gt h, ne_of_gt h]
      simp_rw [this]; simp
    simp_rw [hinner]; simp
  have hcomm : (∑ i : Fin d, ∑ j : Fin d, if j < i then (1 : ℝ) else 0) =
      ∑ i : Fin d, ∑ j : Fin d, if i < j then (1 : ℝ) else 0 := by rw [Finset.sum_comm]
  have hdiag : (∑ i : Fin d, ∑ j : Fin d, if i = j then (1 : ℝ) else 0) = (d : ℝ) := by
    have : ∀ i : Fin d, (∑ j : Fin d, if i = j then (1 : ℝ) else 0) = 1 := fun i => by
      rw [Finset.sum_eq_single i] <;> simp_all [eq_comm]
    simp_rw [this]; simp
  linarith

/-! ### Part I: `d`-ary Edge-Channel Algebra & Rényi-`(1 + ε)` Basin Entry -/

/-- The post-edge `d`-ary depth-`n` channel `edgeStep p q (exactDTreeChan d p q n)`. -/
noncomputable def edgeTreeChanD (d : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) : BinChan (DTree d n) :=
  edgeStep hp0 hp1 hq0 hq1 (exactDTreeChan d hp0 hp1 hq0 hq1 n)

/-- Bridge from `edgeTreeChanD d n` to `exactDTreeChan d (n + 1)` and `edgeTreeChanD d (n + 1)`. -/
lemma degrades_exactDTreeChan_succ_of_edge {α : Type*} [Fintype α] (d : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {c : BinChan α} {n : ℕ}
    (h : Degrades c (edgeTreeChanD d hp0 hp1 hq0 hq1 n)) :
    Degrades (prodChanD d c) (exactDTreeChan d hp0 hp1 hq0 hq1 (n + 1)) ∧
    Degrades (edgeStep hp0 hp1 hq0 hq1 (prodChanD d c))
      (edgeTreeChanD d hp0 hp1 hq0 hq1 (n + 1)) := by
  have hprod := degrades_prodChanD d h
  have heq : Degrades (prodChanD d (edgeTreeChanD d hp0 hp1 hq0 hq1 n))
      (treeStepD d hp0 hp1 hq0 hq1 (exactDTreeChan d hp0 hp1 hq0 hq1 n)) := by
    classical
    refine ⟨fun x y => if x = y then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro x y; dsimp only; split_ifs <;> norm_num
    · intro x; simp
    · intro y; simp [prodChanD, edgeTreeChanD, edgeStep, treeStepD, edgeChan, childProb]
    · intro y; simp [prodChanD, edgeTreeChanD, edgeStep, treeStepD, edgeChan, childProb]
  have h1 : Degrades (prodChanD d c) (exactDTreeChan d hp0 hp1 hq0 hq1 (n + 1)) :=
    degrades_trans (degrades_trans hprod heq)
      (degrades_exactDTreeChan_succ_iff d hp0 hp1 hq0 hq1 n).2
  exact ⟨h1, degrades_edgeStep hp0 hp1 hq0 hq1 h1⟩

/-- Induction along a finite chain of `d`-ary edge-channel upgrades `C 0, ..., C R`. -/
lemma degrades_edgeD_chain {α : Type*} [Fintype α] (d : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (C : ℕ → BinChan α) (N₀ R : ℕ)
    (hbase : Degrades (C 0) (edgeTreeChanD d hp0 hp1 hq0 hq1 N₀))
    (hstep : ∀ r : ℕ, r < R →
      Degrades (C (r + 1)) (edgeStep hp0 hp1 hq0 hq1 (prodChanD d (C r)))) :
    Degrades (C R) (edgeTreeChanD d hp0 hp1 hq0 hq1 (N₀ + R)) := by
  induction R with
  | zero => simpa using hbase
  | succ R ih =>
      have hprev := ih (fun r hr => hstep r (by omega))
      have hnext := (degrades_exactDTreeChan_succ_of_edge d hp0 hp1 hq0 hq1 hprev).2
      have hcur := hstep R (by omega)
      have hres : Degrades (C (R + 1)) (edgeTreeChanD d hp0 hp1 hq0 hq1 (N₀ + R + 1)) :=
        degrades_trans hcur hnext
      exact cast (congrArg (fun n => Degrades (C (R + 1))
        (edgeTreeChanD d hp0 hp1 hq0 hq1 n)) (Nat.add_assoc N₀ R 1)) hres

/-- Strict positivity of `probDTree d p q (n + 1) r t` when `0 < p < 1` and `0 < q < 1`. -/
lemma probDTree_pos_of_pos (d : ℕ) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ (n : ℕ) (r : Bit) (t : DTree d (n + 1)), 0 < probDTree d p q (n + 1) r t := by
  intro n
  induction n with
  | zero =>
      intro r t
      cases t with
      | node ch =>
          simp only [probDTree]
          refine Finset.prod_pos fun i _ => ?_
          cases ch i with
          | leaf b => cases r <;> cases b <;> simp [childProb, probDTree] <;> linarith
  | succ n ih =>
      intro r t
      cases t with
      | node ch =>
          simp only [probDTree]
          refine Finset.prod_pos fun i _ => ?_
          have h0 := ih .zero (ch i)
          have h1 := ih .one (ch i)
          cases r <;> dsimp [childProb] <;> nlinarith

/-- Exact `d`-fold product identity `1 + Φ_ε(prodChanD d c) = (1 + Φ_ε(c))^d`. -/
lemma one_add_renyiPowerPhi_prodChanD {α : Type*} [Fintype α] (d : ℕ) {ε : ℝ}
    (_hε0 : 0 < ε) (c : BinChan α) :
    1 + renyiPowerPhi ε (prodChanD d c) = (1 + renyiPowerPhi ε c) ^ d := by
  have hrew_prod : 1 + renyiPowerPhi ε (prodChanD d c) =
      ∑ y : Fin d → α,
        (prodChanD d c).Q y * ((prodChanD d c).P y / (prodChanD d c).Q y) ^ (1 + ε) := by
    unfold renyiPowerPhi
    have hsp : (∑ y, (prodChanD d c).Q y *
          (((prodChanD d c).P y / (prodChanD d c).Q y) ^ (1 + ε) - 1)) =
        (∑ y, (prodChanD d c).Q y * ((prodChanD d c).P y / (prodChanD d c).Q y) ^ (1 + ε)) -
          ∑ y, (prodChanD d c).Q y := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [hsp, (prodChanD d c).sum_Q]; ring
  have hrew_c : 1 + renyiPowerPhi ε c = ∑ y : α, c.Q y * (c.P y / c.Q y) ^ (1 + ε) := by
    unfold renyiPowerPhi
    have hsp : (∑ y, c.Q y * ((c.P y / c.Q y) ^ (1 + ε) - 1)) =
        (∑ y, c.Q y * (c.P y / c.Q y) ^ (1 + ε)) - ∑ y, c.Q y := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [hsp, c.sum_Q]; ring
  rw [hrew_prod, hrew_c]
  have hprod_term : ∀ v : Fin d → α,
      (prodChanD d c).Q v * ((prodChanD d c).P v / (prodChanD d c).Q v) ^ (1 + ε) =
        ∏ i : Fin d, (c.Q (v i) * (c.P (v i) / c.Q (v i)) ^ (1 + ε)) := by
    intro v
    by_cases hQ0 : ∃ i : Fin d, c.Q (v i) = 0
    · obtain ⟨i₀, hi₀⟩ := hQ0
      have hQp : (prodChanD d c).Q v = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀
      rw [hQp, zero_mul]
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hi₀, zero_mul])).symm
    · push Not at hQ0
      dsimp [prodChanD]
      have hdiv : (∏ i : Fin d, c.P (v i)) / (∏ i : Fin d, c.Q (v i)) =
          ∏ i : Fin d, (c.P (v i) / c.Q (v i)) := by
        rw [Finset.prod_div_distrib]
      have hprod_rpow : ∀ (s : Finset (Fin d)) (f : Fin d → ℝ), (∀ i ∈ s, 0 ≤ f i) →
          (∏ i ∈ s, f i) ^ (1 + ε) = ∏ i ∈ s, f i ^ (1 + ε) := by
        intro s f hf
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s has ih =>
            rw [Finset.prod_cons, Finset.prod_cons, Real.mul_rpow (hf a (Finset.mem_cons_self a s))
              (Finset.prod_nonneg fun i hi => hf i (Finset.mem_cons_of_mem hi)),
              ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))]
      rw [hdiv, hprod_rpow Finset.univ _ (fun i _ => div_nonneg (c.P_nonneg _) (c.Q_nonneg _)),
        ← Finset.prod_mul_distrib]
  simp_rw [hprod_term]
  rw [← Fintype.prod_sum (fun (_ : Fin d) x => c.Q x * (c.P x / c.Q x) ^ (1 + ε)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact invariance of `renyiPowerPhi` under `exactDTreeChan (n + 1)` vs `treeStepD`. -/
lemma renyiPowerPhi_exactDTreeChan_succ (d : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ε : ℝ) (n : ℕ) :
    renyiPowerPhi ε (exactDTreeChan d hp0 hp1 hq0 hq1 (n + 1)) =
      renyiPowerPhi ε (prodChanD d (edgeTreeChanD d hp0 hp1 hq0 hq1 n)) := by
  unfold renyiPowerPhi
  refine Fintype.sum_equiv (DTree.equivSucc d n) _ _ fun t => ?_
  cases t with
  | node ch => rfl

/-- **All-`d` Rényi-`(1 + ε)` Contraction Basin Theorem (`¬ EstimableD d p q`):** -/
theorem not_estimableD_of_renyi_basin_all_d {d : ℕ} (hd : 2 ≤ d) {p q ε c_ε : ℝ} {N : ℕ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hε : 0 < ε) (hc0 : 0 < c_ε) (hdc_lt : (d : ℝ) * c_ε < 1)
    (hcon : ∀ m : ℕ,
      let hp1 : p < 1 := by linarith
      let hq1 : q < 1 := by linarith
      let ch := exactDTreeChan d (le_of_lt hp0) (le_of_lt hp1) (le_of_lt hq0) (le_of_lt hq1)
        (N + 1 + m)
      renyiPowerPhi ε (edgeStep (le_of_lt hp0) (le_of_lt hp1) (le_of_lt hq0) (le_of_lt hq1) ch) ≤
        c_ε * renyiPowerPhi ε ch)
    (hbasin :
      let hp1 : p < 1 := by linarith
      let hq1 : q < 1 := by linarith
      renyiPowerPhi ε (exactDTreeChan d (le_of_lt hp0) (le_of_lt hp1) (le_of_lt hq0) (le_of_lt hq1)
        (N + 1)) ≤ min (1 / (2 * (d : ℝ) * c_ε))
          ((1 - (d : ℝ) * c_ε) / (2 * (d : ℝ) ^ 2 * c_ε ^ 2))) :
    ¬ EstimableD d p q := by
  have hp1 : p < 1 := by linarith
  have hq1 : q < 1 := by linarith
  have hp0' : 0 ≤ p := hp0.le
  have hp1' : p ≤ 1 := hp1.le
  have hq0' : 0 ≤ q := hq0.le
  have hq1' : q ≤ 1 := hq1.le
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  set F : ℕ → ℝ := fun m => renyiPowerPhi ε (exactDTreeChan d hp0' hp1' hq0' hq1' (N + 1 + m))
  set ρ : ℝ := (1 + (d : ℝ) * c_ε) / 2
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hF_nn : ∀ m : ℕ, 0 ≤ F m := fun m => by
    dsimp [F]
    rw [show N + 1 + m = (N + m) + 1 by omega]
    exact renyiPowerPhi_nonneg hε _
      (probDTree_pos_of_pos d hp0 hp1 hq0 hq1 (N + m) .zero)
      (probDTree_pos_of_pos d hp0 hp1 hq0 hq1 (N + m) .one)
  have hF0_bd1 : 2 * (d : ℝ) * (c_ε * F 0) ≤ 1 := by
    have h1 : F 0 ≤ 1 / (2 * (d : ℝ) * c_ε) := by
      have := hbasin.trans (min_le_left _ _); simpa [F] using this
    have h2 := (le_div_iff₀ (show 0 < 2 * (d : ℝ) * c_ε by positivity)).mp h1
    linarith only [h2, show F 0 * (2 * (d : ℝ) * c_ε) = 2 * (d : ℝ) * (c_ε * F 0) by ring]
  have hF0_bd2 : (d : ℝ) ^ 2 * c_ε ^ 2 * F 0 ≤ (1 - (d : ℝ) * c_ε) / 2 := by
    have h1 : F 0 ≤ (1 - (d : ℝ) * c_ε) / (2 * (d : ℝ) ^ 2 * c_ε ^ 2) := by
      have := hbasin.trans (min_le_right _ _); simpa [F] using this
    have h2 := (le_div_iff₀ (show 0 < 2 * (d : ℝ) ^ 2 * c_ε ^ 2 by positivity)).mp h1
    linarith only [h2]
  have hbound : ∀ m : ℕ, F m ≤ ρ ^ m * F 0 ∧ F m ≤ F 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        have hstep_le : F (m + 1) ≤ (1 + c_ε * F m) ^ d - 1 := by
          have hsucc : F (m + 1) = renyiPowerPhi ε
              (prodChanD d (edgeTreeChanD d hp0' hp1' hq0' hq1' (N + 1 + m))) := by
            dsimp [F]
            rw [show N + 1 + (m + 1) = (N + 1 + m) + 1 by omega]
            exact renyiPowerPhi_exactDTreeChan_succ d hp0' hp1' hq0' hq1' ε (N + 1 + m)
          have h1 := one_add_renyiPowerPhi_prodChanD d hε
            (edgeTreeChanD d hp0' hp1' hq0' hq1' (N + 1 + m))
          have hcon_m := hcon m
          have hnn_e : 0 ≤ 1 + renyiPowerPhi ε
              (edgeTreeChanD d hp0' hp1' hq0' hq1' (N + 1 + m)) := by
            have he_nn : 0 ≤ renyiPowerPhi ε
                (edgeTreeChanD d hp0' hp1' hq0' hq1' (N + 1 + m)) := by
              rw [show N + 1 + m = (N + m) + 1 by omega]
              have hP := probDTree_pos_of_pos d hp0 hp1 hq0 hq1 (N + m) .zero
              have hQ := probDTree_pos_of_pos d hp0 hp1 hq0 hq1 (N + m) .one
              exact renyiPowerPhi_nonneg hε _
                (fun x => by dsimp [edgeTreeChanD, edgeStep, childProb, exactDTreeChan]
                             nlinarith [hP x, hQ x])
                (fun x => by dsimp [edgeTreeChanD, edgeStep, childProb, exactDTreeChan]
                             nlinarith [hP x, hQ x])
            linarith
          have hpow := pow_le_pow_left₀ hnn_e (show 1 + renyiPowerPhi ε
            (edgeTreeChanD d hp0' hp1' hq0' hq1' (N + 1 + m)) ≤ 1 + c_ε * F m by
              dsimp [F, edgeTreeChanD]; linarith only [hcon_m]) d
          linarith only [hsucc, h1, hpow]
        have h2d_m : 2 * (d : ℝ) * (c_ε * F m) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left ih.2 (show 0 ≤ 2 * (d : ℝ) * c_ε by positivity)
          linarith only [this, hF0_bd1]
        have hquad := one_add_pow_sub_linear_le_allD (mul_nonneg hc0.le (hF_nn m)) d h2d_m
        have h1 : F (m + 1) ≤ ρ * F m := by
          have hsq : (d : ℝ) ^ 2 * (c_ε * F m) ^ 2 ≤ ((1 - (d : ℝ) * c_ε) / 2) * F m := by
            have ha := mul_le_mul_of_nonneg_right ih.2 (hF_nn m)
            have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ (d : ℝ) ^ 2 * c_ε ^ 2 by positivity)
            have hc := mul_le_mul_of_nonneg_right hF0_bd2 (hF_nn m)
            linarith only [hb, hc,
              show (d : ℝ) ^ 2 * (c_ε * F m) ^ 2 = (d : ℝ) ^ 2 * c_ε ^ 2 * (F m * F m) by ring,
              show (d : ℝ) ^ 2 * c_ε ^ 2 * (F 0 * F m) =
                ((d : ℝ) ^ 2 * c_ε ^ 2 * F 0) * F m by ring]
          dsimp [ρ]
          linarith only [hstep_le, hquad, hsq]
        have h2 : F (m + 1) ≤ ρ ^ (m + 1) * F 0 := by
          calc F (m + 1) ≤ ρ * F m := h1
            _ ≤ ρ * (ρ ^ m * F 0) := mul_le_mul_of_nonneg_left ih.1 hρ0
            _ = ρ ^ (m + 1) * F 0 := by rw [pow_succ']; ring
        have h3 : F (m + 1) ≤ F 0 := by
          have hpow1 : ρ ^ (m + 1) ≤ 1 := pow_le_one₀ hρ0 hρ1.le
          nlinarith only [h2, hpow1, hF_nn 0]
        exact ⟨h2, h3⟩
  rintro ⟨δ, hδ, htv⟩
  have hlim : Filter.Tendsto (fun m : ℕ => ρ ^ m * F 0) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (F 0)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim (ε * δ ^ 2) (by positivity)
  have hM' := hM M le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hρ0 M) (hF_nn 0))] at hM'
  set chM := exactDTreeChan d hp0' hp1' hq0' hq1' (N + 1 + M)
  have htv_bound : ε * tvDistD d p q (N + 1 + M) ^ 2 ≤ F M := by
    rw [← chanTV_exactDTreeChan d hp0' hp1' hq0' hq1' (N + 1 + M)]
    dsimp [F]
    rw [show N + 1 + M = (N + M) + 1 by omega]
    exact mul_chanTV_sq_le_renyiPowerPhi hε _
      (probDTree_pos_of_pos d hp0 hp1 hq0 hq1 (N + M) .zero)
      (probDTree_pos_of_pos d hp0 hp1 hq0 hq1 (N + M) .one)
  have hge := htv (N + 1 + M)
  have hsq_ge : ε * δ ^ 2 ≤ ε * tvDistD d p q (N + 1 + M) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hge 2) hε.le
  linarith only [hsq_ge, htv_bound, (hbound M).1, hM']

/-! ### Part II: `d`-ary Grid Hockey-Stick Algebra & Zero-Error Continuous Convolution -/

/-- Exact evaluation of `hockeyStick (edgeStep p q (prodChanD d (gridUpperChan M h v)))`
at `M * h = log ((1 - p) / q)`. -/
lemma hockeyStick_edgeStep_prodD_eq {d M : ℕ} {h p q : ℝ} (hh : 0 < h)
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hMh : (M : ℝ) * h = Real.log ((1 - p) / q))
    {v : ℕ → ℝ} (hv : IsGridTail M v) :
    let hp1 : p ≤ 1 := by linarith
    let hq1 : q ≤ 1 := by linarith
    let c := gridUpperChan M h hh v hv
    let e := edgeStep (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 (prodChanD d c)
    hockeyStick e (Real.exp ((M : ℝ) * h)) = 0 ∧
    ∀ k : ℕ, k < M →
      let t : ℝ := (k : ℝ) * h
      let a : ℝ := edgeInvLLR p q t
      0 < (1 - p) - q * Real.exp t ∧ 0 ≤ a ∧
      Real.exp a = ((1 - q) * Real.exp t - p) / ((1 - p) - q * Real.exp t) ∧
      hockeyStick e (Real.exp t) = ((1 - p) - q * Real.exp t) *
        ∑ idx : Fin d → Fin (M + 1),
          (∏ l : Fin d, (v (idx l).val - v ((idx l).val + 1))) *
            max 0 (1 - Real.exp (a - ((∑ l : Fin d, (idx l).val : ℕ) : ℝ) * h)) := by
  have hp1 : p ≤ 1 := by linarith
  have hq1 : q ≤ 1 := by linarith
  set c := gridUpperChan M h hh v hv
  set e := edgeStep hp0.le hp1 hq0.le hq1 (prodChanD d c)
  have hexpM : Real.exp ((M : ℝ) * h) = (1 - p) / q := by
    rw [hMh, Real.exp_log (div_pos (by linarith) hq0)]
  have hnone_zero : ∀ (lam : ℝ), 1 ≤ lam → ∀ u : Fin d → Fin (M + 2),
      ¬ (∀ l : Fin d, (u l).val ≤ M) → max 0 (e.P u - lam * e.Q u) = 0 := by
    intro lam hlam u hnot
    have hex : ∃ l : Fin d, ¬ (u l).val ≤ M := by
      by_contra hall; push Not at hall; exact hnot hall
    obtain ⟨l₀, hl₀⟩ := hex
    have hP0 : (prodChanD d c).P u = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ l₀) (by dsimp [c, gridUpperChan]; simp [hl₀])
    have hQnn : 0 ≤ (prodChanD d c).Q u := (prodChanD d c).Q_nonneg u
    have hnp : e.P u - lam * e.Q u ≤ 0 := by
      change ((1 - p) * (prodChanD d c).P u + p * (prodChanD d c).Q u) -
        lam * (q * (prodChanD d c).P u + (1 - q) * (prodChanD d c).Q u) ≤ 0
      rw [hP0]
      have hcoef : p - lam * (1 - q) ≤ 0 := by nlinarith
      have hrew : (1 - p) * 0 + p * (prodChanD d c).Q u -
          lam * (q * 0 + (1 - q) * (prodChanD d c).Q u) =
          (p - lam * (1 - q)) * (prodChanD d c).Q u := by ring
      rw [hrew]
      exact mul_nonpos_of_nonpos_of_nonneg hcoef hQnn
    exact max_eq_left hnp
  constructor
  · unfold hockeyStick
    refine Finset.sum_eq_zero fun u _ => ?_
    have hQnn : 0 ≤ (prodChanD d c).Q u := (prodChanD d c).Q_nonneg u
    have hnp : e.P u - Real.exp ((M : ℝ) * h) * e.Q u ≤ 0 := by
      change ((1 - p) * (prodChanD d c).P u + p * (prodChanD d c).Q u) -
        Real.exp ((M : ℝ) * h) * (q * (prodChanD d c).P u + (1 - q) * (prodChanD d c).Q u) ≤ 0
      rw [hexpM]
      have hrew : ((1 - p) * (prodChanD d c).P u + p * (prodChanD d c).Q u) -
          (1 - p) / q * (q * (prodChanD d c).P u + (1 - q) * (prodChanD d c).Q u) =
          -((1 - p - q) / q * (prodChanD d c).Q u) := by field_simp [hq0.ne']; ring
      rw [hrew]
      have hpos : 0 ≤ (1 - p - q) / q * (prodChanD d c).Q u :=
        mul_nonneg (div_nonneg (by linarith) hq0.le) hQnn
      linarith
    exact max_eq_left hnp
  · intro k hkM
    set t : ℝ := (k : ℝ) * h
    have ht0 : 0 ≤ t := by dsimp [t]; positivity
    have het1 : 1 ≤ Real.exp t := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr ht0
    have het_lt : Real.exp t < (1 - p) / q := by
      rw [← hexpM]; apply Real.exp_lt_exp.mpr
      have hlt : (k : ℝ) < (M : ℝ) := by exact_mod_cast hkM
      dsimp [t]; nlinarith
    have hden_pos : 0 < (1 - p) - q * Real.exp t := by
      have hmul : q * Real.exp t < 1 - p := by
        have := (lt_div_iff₀ hq0).mp het_lt; linarith [mul_comm (Real.exp t) q]
      linarith
    have hnum_ge : (1 - p) - q * Real.exp t ≤ (1 - q) * Real.exp t - p := by nlinarith
    have hnum_pos : 0 < (1 - q) * Real.exp t - p := lt_of_lt_of_le hden_pos hnum_ge
    have hrat_ge1 : 1 ≤ ((1 - q) * Real.exp t - p) / ((1 - p) - q * Real.exp t) :=
      (one_le_div hden_pos).mpr hnum_ge
    set a : ℝ := edgeInvLLR p q t
    have ha0 : 0 ≤ a := by
      dsimp [a, edgeInvLLR]
      exact Real.log_nonneg hrat_ge1
    have hea : Real.exp a = ((1 - q) * Real.exp t - p) / ((1 - p) - q * Real.exp t) :=
      Real.exp_log (div_pos hnum_pos hden_pos)
    refine ⟨hden_pos, ha0, hea, ?_⟩
    unfold hockeyStick
    -- Restrict the sum from `Fin d → Fin (M + 2)` to `Fin d → Fin (M + 1)` via `hnone_zero`.
    let emb : (Fin d → Fin (M + 1)) → (Fin d → Fin (M + 2)) :=
      fun idx l => ⟨(idx l).val, by omega⟩
    have hfilt : (∑ u : Fin d → Fin (M + 2), max 0 (e.P u - Real.exp t * e.Q u)) =
        ∑ u ∈ Finset.univ.filter (fun u : Fin d → Fin (M + 2) => ∀ l : Fin d, (u l).val ≤ M),
          max 0 (e.P u - Real.exp t * e.Q u) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h : ∀ l : Fin d, (u l).val ≤ M
      · simp [h]
      · simp [h, hnone_zero _ het1 u h]
    rw [hfilt, Finset.mul_sum]
    refine (Finset.sum_nbij' emb
      (fun u l => if hle : (u l).val ≤ M then ⟨(u l).val, by omega⟩ else ⟨0, by omega⟩)
      ?_ ?_ ?_ ?_ ?_).symm
    · intro idx _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, emb]
      intro l; omega
    · intro _ _; exact Finset.mem_univ _
    · intro idx _; funext l; simp [emb, show (idx l).val ≤ M by omega]
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      funext l; exact Fin.ext (by simp [emb, hu l])
    · intro idx _
      have hP : (prodChanD d c).P (emb idx) =
          ∏ l : Fin d, (v (idx l).val - v ((idx l).val + 1)) := by
        dsimp [prodChanD, emb, c, gridUpperChan]
        refine Finset.prod_congr rfl fun l _ => by simp [show (idx l).val ≤ M by omega]
      have hQ : (prodChanD d c).Q (emb idx) =
          Real.exp (-((∑ l : Fin d, (idx l).val : ℕ) : ℝ) * h) *
            ∏ l : Fin d, (v (idx l).val - v ((idx l).val + 1)) := by
        dsimp [prodChanD, emb, c, gridUpperChan]
        have hle : ∀ l : Fin d, (idx l).val ≤ M := fun l => by omega
        simp only [hle, ↓reduceIte]
        rw [Finset.prod_mul_distrib, ← Real.exp_sum]
        congr 1; congr 1
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul, Nat.cast_sum]; ring
      have hprod_nn : 0 ≤ ∏ l : Fin d, (v (idx l).val - v ((idx l).val + 1)) :=
        Finset.prod_nonneg fun l _ => by linarith [(hv.anti (idx l).val (by omega)).2]
      have hPQ_eq : e.P (emb idx) - Real.exp t * e.Q (emb idx) =
          ((1 - p) - q * Real.exp t) * (∏ l : Fin d, (v (idx l).val - v ((idx l).val + 1))) *
            (1 - Real.exp (a - ((∑ l : Fin d, (idx l).val : ℕ) : ℝ) * h)) := by
        change ((1 - p) * (prodChanD d c).P (emb idx) + p * (prodChanD d c).Q (emb idx)) -
          Real.exp t * (q * (prodChanD d c).P (emb idx) + (1 - q) * (prodChanD d c).Q (emb idx)) = _
        rw [hP, hQ]
        have hexp_split : Real.exp (a - ((∑ l : Fin d, (idx l).val : ℕ) : ℝ) * h) =
            Real.exp a * Real.exp (-((∑ l : Fin d, (idx l).val : ℕ) : ℝ) * h) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp_split, hea]
        have hcancel : ((1 - p) - q * Real.exp t) *
            (((1 - q) * Real.exp t - p) / ((1 - p) - q * Real.exp t)) =
            (1 - q) * Real.exp t - p := mul_div_cancel₀ _ hden_pos.ne'
        set Pprod := ∏ l : Fin d, (v (idx l).val - v ((idx l).val + 1))
        set Eneg := Real.exp (-((∑ l : Fin d, (idx l).val : ℕ) : ℝ) * h)
        calc ((1 - p) * Pprod + p * (Eneg * Pprod)) -
              Real.exp t * (q * Pprod + (1 - q) * (Eneg * Pprod))
            = (((1 - p) - q * Real.exp t) - ((1 - q) * Real.exp t - p) * Eneg) * Pprod := by ring
          _ = (((1 - p) - q * Real.exp t) -
                (((1 - p) - q * Real.exp t) *
                  (((1 - q) * Real.exp t - p) / ((1 - p) - q * Real.exp t))) * Eneg) * Pprod := by
              rw [hcancel]
          _ = ((1 - p) - q * Real.exp t) * Pprod *
                (1 - ((1 - q) * Real.exp t - p) / ((1 - p) - q * Real.exp t) * Eneg) := by ring
      rw [hPQ_eq]
      have hfactor : ∀ (u w z : ℝ), 0 ≤ u → 0 ≤ w →
          max 0 (u * w * z) = u * (w * max 0 z) := fun u w z hu hw => by
        rcases le_total 0 z with hz | hz
        · rw [max_eq_right hz, max_eq_right (mul_nonneg (mul_nonneg hu hw) hz), mul_assoc]
        · rw [max_eq_left hz, max_eq_left (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hu hw) hz),
            mul_zero, mul_zero]
      rw [hfactor _ _ _ hden_pos.le hprod_nn]

/-- 2-variable pointwise hockey-stick inequality (`a ≥ 0`, `x, y ≥ 0`). -/
lemma pointwise_hockeyStick_add2_le {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let f : ℝ → ℝ := fun u => max 0 (1 - Real.exp (a - u))
    f (x + y) ≤ f x + f y - f x * f y +
      (if 0 < x ∧ 0 < y then 1 - Real.exp (-a) else 0) := by
  dsimp only
  have h1ea_nn : 0 ≤ 1 - Real.exp (-a) := by
    have : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · have hA : max 0 (1 - Real.exp a) = 0 := max_eq_left (by
      have : 1 ≤ Real.exp a := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr ha
      linarith)
    simp [hA]
  · rcases eq_or_lt_of_le hy with rfl | hy_pos
    · have hB : max 0 (1 - Real.exp a) = 0 := max_eq_left (by
        have : 1 ≤ Real.exp a := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr ha
        linarith)
      simp [hB]
    · simp only [hx_pos, hy_pos, and_self, ↓reduceIte]
      rcases le_total a x with hax | hxa
      · have hA_eq : max 0 (1 - Real.exp (a - x)) = 1 - Real.exp (a - x) :=
          max_eq_right (by linarith [Real.exp_le_one_iff.mpr (show a - x ≤ 0 by linarith)])
        have hxy_eq : max 0 (1 - Real.exp (a - (x + y))) = 1 - Real.exp (a - (x + y)) :=
          max_eq_right (by linarith [Real.exp_le_one_iff.mpr (show a - (x + y) ≤ 0 by linarith)])
        rw [hA_eq, hxy_eq]
        rcases le_total a y with hay | hya
        · have hB_eq : max 0 (1 - Real.exp (a - y)) = 1 - Real.exp (a - y) :=
            max_eq_right (by linarith [Real.exp_le_one_iff.mpr (show a - y ≤ 0 by linarith)])
          rw [hB_eq]
          have hprod : Real.exp (a - x) * Real.exp (a - y) =
              Real.exp a * Real.exp (a - (x + y)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          have hexp_le : Real.exp (a - (x + y)) ≤ Real.exp (-a) :=
            Real.exp_le_exp.mpr (by linarith)
          have hdiff := mul_le_mul_of_nonneg_left hexp_le (show 0 ≤ Real.exp a - 1 by
            have : 1 ≤ Real.exp a := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr ha
            linarith)
          have hprod2 : (Real.exp a - 1) * Real.exp (-a) = 1 - Real.exp (-a) := by
            have : Real.exp a * Real.exp (-a) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            linarith [show (Real.exp a - 1) * Real.exp (-a) =
              Real.exp a * Real.exp (-a) - Real.exp (-a) by ring]
          linarith
        · have hB_eq : max 0 (1 - Real.exp (a - y)) = 0 :=
            max_eq_left (by
              have : 1 ≤ Real.exp (a - y) := by
                rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
              linarith)
          rw [hB_eq]
          have hfac : Real.exp (a - x) - Real.exp (a - (x + y)) =
              Real.exp (a - x) * (1 - Real.exp (-y)) := by
            have : Real.exp (a - x) * Real.exp (-y) = Real.exp (a - (x + y)) := by
              rw [← Real.exp_add]; congr 1; ring
            linarith [show Real.exp (a - x) * (1 - Real.exp (-y)) =
              Real.exp (a - x) - Real.exp (a - x) * Real.exp (-y) by ring]
          have h1 : Real.exp (a - x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have h2 : 1 - Real.exp (-y) ≤ 1 - Real.exp (-a) := by
            linarith [Real.exp_le_exp.mpr (show -a ≤ -y by linarith)]
          have h3 : 0 ≤ 1 - Real.exp (-y) := by
            linarith [Real.exp_le_one_iff.mpr (show -y ≤ 0 by linarith)]
          have hmul := mul_le_mul h1 h2 h3 zero_le_one
          linarith
      · have hA_eq : max 0 (1 - Real.exp (a - x)) = 0 :=
          max_eq_left (by
            have : 1 ≤ Real.exp (a - x) := by
              rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
            linarith)
        rw [hA_eq]
        rcases le_total a y with hay | hya
        · have hB_eq : max 0 (1 - Real.exp (a - y)) = 1 - Real.exp (a - y) :=
            max_eq_right (by linarith [Real.exp_le_one_iff.mpr (show a - y ≤ 0 by linarith)])
          have hxy_eq : max 0 (1 - Real.exp (a - (x + y))) = 1 - Real.exp (a - (x + y)) :=
            max_eq_right (by linarith [Real.exp_le_one_iff.mpr (show a - (x + y) ≤ 0 by linarith)])
          rw [hB_eq, hxy_eq]
          have hfac : Real.exp (a - y) - Real.exp (a - (x + y)) =
              Real.exp (a - y) * (1 - Real.exp (-x)) := by
            have : Real.exp (a - y) * Real.exp (-x) = Real.exp (a - (x + y)) := by
              rw [← Real.exp_add]; congr 1; ring
            linarith [show Real.exp (a - y) * (1 - Real.exp (-x)) =
              Real.exp (a - y) - Real.exp (a - y) * Real.exp (-x) by ring]
          have h1 : Real.exp (a - y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have h2 : 1 - Real.exp (-x) ≤ 1 - Real.exp (-a) := by
            linarith [Real.exp_le_exp.mpr (show -a ≤ -x by linarith)]
          have h3 : 0 ≤ 1 - Real.exp (-x) := by
            linarith [Real.exp_le_one_iff.mpr (show -x ≤ 0 by linarith)]
          have hmul := mul_le_mul h1 h2 h3 zero_le_one
          linarith
        · have hB_eq : max 0 (1 - Real.exp (a - y)) = 0 :=
            max_eq_left (by
              have : 1 ≤ Real.exp (a - y) := by
                rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
              linarith)
          rw [hB_eq]
          refine max_le (by linarith) ?_
          have h1 : Real.exp (-a) ≤ Real.exp (a - (x + y)) :=
            Real.exp_le_exp.mpr (by linarith)
          linarith

/-- **`d`-ary Pointwise Hockey-Stick Inequality (`a ≥ 0`, `x i ≥ 0`):**
`f (∑ x_i) ≤ 1 - ∏ (1 - f x_i) + (1 - e^{-a}) * ∑_{i < j} 1_{x_i > 0 ∧ x_j > 0}`. -/
lemma pointwise_hockeyStick_addD_le {a : ℝ} (ha : 0 ≤ a) :
    ∀ (d : ℕ) (x : Fin d → ℝ), (∀ i, 0 ≤ x i) →
      let f : ℝ → ℝ := fun u => max 0 (1 - Real.exp (a - u))
      f (∑ i : Fin d, x i) ≤
        1 - (∏ i : Fin d, (1 - f (x i))) +
          (1 - Real.exp (-a)) *
            ∑ i : Fin d, ∑ j : Fin d, if i < j ∧ 0 < x i ∧ 0 < x j then (1 : ℝ) else 0
  | 0, _, _ => by
      dsimp only
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty, sub_self, mul_zero,
        add_zero, sub_zero]
      exact max_le le_rfl (by
        have : 1 ≤ Real.exp a := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr ha
        linarith)
  | m + 1, x, hx => by
      dsimp only
      let f : ℝ → ℝ := fun u => max 0 (1 - Real.exp (a - u))
      have hf_le1 : ∀ u : ℝ, f u ≤ 1 := fun u =>
        max_le zero_le_one (by linarith [Real.exp_pos (a - u)])
      have hf_nn : ∀ u : ℝ, 0 ≤ f u := fun u => le_max_left _ _
      have h1ea_nn : 0 ≤ 1 - Real.exp (-a) := by
        linarith [Real.exp_le_one_iff.mpr (show -a ≤ 0 by linarith)]
      set S : ℝ := ∑ i : Fin m, x i.castSucc
      set y : ℝ := x (Fin.last m)
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => hx i.castSucc
      have hy_nn : 0 ≤ y := hx (Fin.last m)
      have hsum_eq : ∑ i : Fin (m + 1), x i = S + y := Fin.sum_univ_castSucc x
      have hprod_eq : ∏ i : Fin (m + 1), (1 - f (x i)) =
          (∏ i : Fin m, (1 - f (x i.castSucc))) * (1 - f y) :=
        Fin.prod_univ_castSucc (fun i => 1 - f (x i))
      have h2 := pointwise_hockeyStick_add2_le ha hS_nn hy_nn
      dsimp only at h2
      have ih := pointwise_hockeyStick_addD_le ha m (fun i => x i.castSucc) (fun i => hx i.castSucc)
      dsimp only at ih
      have hstep1 : f S + f y - f S * f y ≤
          1 - (∏ i : Fin (m + 1), (1 - f (x i))) +
            (1 - Real.exp (-a)) *
              ∑ i : Fin m, ∑ j : Fin m,
                if i < j ∧ 0 < x i.castSucc ∧ 0 < x j.castSucc then (1 : ℝ) else 0 := by
        have hrew : f S + f y - f S * f y = f y + (1 - f y) * f S := by ring
        have hmul := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 - f y by linarith [hf_le1 y])
        have hdrop : (1 - f y) * ((1 - Real.exp (-a)) *
              ∑ i : Fin m, ∑ j : Fin m,
                if i < j ∧ 0 < x i.castSucc ∧ 0 < x j.castSucc then (1 : ℝ) else 0) ≤
            (1 - Real.exp (-a)) *
              ∑ i : Fin m, ∑ j : Fin m,
                if i < j ∧ 0 < x i.castSucc ∧ 0 < x j.castSucc then (1 : ℝ) else 0 := by
          have hnn : 0 ≤ (1 - Real.exp (-a)) *
              ∑ i : Fin m, ∑ j : Fin m,
                if i < j ∧ 0 < x i.castSucc ∧ 0 < x j.castSucc then (1 : ℝ) else 0 :=
            mul_nonneg h1ea_nn (Finset.sum_nonneg fun i _ =>
              Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num)
          nlinarith only [hf_nn y, hnn]
        rw [hrew, hprod_eq]
        linarith only [hmul, hdrop,
          show f y + (1 - f y) * (1 - (∏ i : Fin m, (1 - f (x i.castSucc))) +
              (1 - Real.exp (-a)) * ∑ i : Fin m, ∑ j : Fin m,
                if i < j ∧ 0 < x i.castSucc ∧ 0 < x j.castSucc then (1 : ℝ) else 0) =
            1 - (∏ i : Fin m, (1 - f (x i.castSucc))) * (1 - f y) +
              (1 - f y) * ((1 - Real.exp (-a)) * ∑ i : Fin m, ∑ j : Fin m,
                if i < j ∧ 0 < x i.castSucc ∧ 0 < x j.castSucc then (1 : ℝ) else 0) by ring]
      have hind_le : (if 0 < S ∧ 0 < y then (1 : ℝ) else 0) ≤
          ∑ i : Fin m, if 0 < x i.castSucc ∧ 0 < y then (1 : ℝ) else 0 := by
        split_ifs with hSy
        · have hex : ∃ i : Fin m, 0 < x i.castSucc := by
            by_contra hall; push Not at hall
            have hS0 : S ≤ 0 := Finset.sum_nonpos fun i _ => hall i
            linarith only [hSy.1, hS0]
          obtain ⟨i₀, hi₀⟩ := hex
          have h1 := Finset.single_le_sum
            (f := fun i : Fin m => if 0 < x i.castSucc ∧ 0 < y then (1 : ℝ) else 0)
            (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ i₀)
          simpa [hi₀, hSy.2] using h1
        · exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
      have hpairs_eq :
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            if i < j ∧ 0 < x i ∧ 0 < x j then (1 : ℝ) else 0) =
          (∑ i : Fin m, ∑ j : Fin m,
            if i < j ∧ 0 < x i.castSucc ∧ 0 < x j.castSucc then (1 : ℝ) else 0) +
          (∑ i : Fin m, if 0 < x i.castSucc ∧ 0 < y then (1 : ℝ) else 0) := by
        rw [Fin.sum_univ_castSucc]
        have hlast0 : (∑ j : Fin (m + 1),
            if Fin.last m < j ∧ 0 < x (Fin.last m) ∧ 0 < x j then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            have hnot : ¬ (Fin.last m < j) := not_lt.mpr (Fin.le_last j)
            simp [hnot]
        rw [hlast0, add_zero]
        have hinner : ∀ i : Fin m,
            (∑ j : Fin (m + 1),
              if i.castSucc < j ∧ 0 < x i.castSucc ∧ 0 < x j then (1 : ℝ) else 0) =
            (∑ j : Fin m, if i < j ∧ 0 < x i.castSucc ∧ 0 < x j.castSucc then (1 : ℝ) else 0) +
            (if 0 < x i.castSucc ∧ 0 < y then (1 : ℝ) else 0) := fun i => by
          rw [Fin.sum_univ_castSucc]
          have h1 : (∑ j : Fin m, if i.castSucc < j.castSucc ∧ 0 < x i.castSucc ∧ 0 < x j.castSucc
              then (1 : ℝ) else 0) =
            ∑ j : Fin m, if i < j ∧ 0 < x i.castSucc ∧ 0 < x j.castSucc then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun j _ => by simp only [Fin.castSucc_lt_castSucc_iff]
          rw [h1]
          have hlt : i.castSucc < Fin.last m := Fin.castSucc_lt_last i
          simp [hlt, y]
        simp_rw [hinner, Finset.sum_add_distrib]
      have hmul_ind := mul_le_mul_of_nonneg_left hind_le h1ea_nn
      have hif_eq : (if 0 < S ∧ 0 < y then 1 - Real.exp (-a) else 0) =
          (1 - Real.exp (-a)) * (if 0 < S ∧ 0 < y then (1 : ℝ) else 0) := by
        split_ifs <;> ring
      rw [hsum_eq, hpairs_eq, mul_add]
      linarith only [h2, hstep1, hmul_ind, hif_eq]

/-- **All-`d` Region 1 / Region 2 Hockey-Stick Upper Bound (`d ≥ 2`):**
`hockeyStick e (exp t) ≤ ((1 - p) - q * exp t) * (1 - (1 - A)^d + C(d, 2) * (1 - e^{-a}) v 1^2)`. -/
lemma hockeyStick_edgeStep_prodD_le_quad {d M : ℕ} {h p q : ℝ} (hh : 0 < h)
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hMh : (M : ℝ) * h = Real.log ((1 - p) / q))
    {v : ℕ → ℝ} (hv : IsGridTail M v) (k : ℕ) (hk : k < M) :
    let hp1 : p ≤ 1 := by linarith
    let hq1 : q ≤ 1 := by linarith
    let t : ℝ := (k : ℝ) * h
    let a : ℝ := edgeInvLLR p q t
    let c := gridUpperChan M h hh v hv
    let e := edgeStep (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 (prodChanD d c)
    let A : ℝ := ∑ i : Fin (M + 1), (v i.val - v (i.val + 1)) *
      max 0 (1 - Real.exp (a - (i.val : ℝ) * h))
    hockeyStick e (Real.exp t) ≤
      ((1 - p) - q * Real.exp t) *
        (1 - (1 - A) ^ d + ((d : ℝ) * ((d : ℝ) - 1) / 2) * (1 - Real.exp (-a)) * v 1 ^ 2) := by
  dsimp only
  obtain ⟨_, hstep⟩ := hockeyStick_edgeStep_prodD_eq (d := d) hh hp0 hq0 hpq hMh hv
  obtain ⟨hden_pos, ha0, _, hhs_eq⟩ := hstep k hk
  rw [hhs_eq]
  refine mul_le_mul_of_nonneg_left ?_ hden_pos.le
  set a : ℝ := edgeInvLLR p q ((k : ℝ) * h)
  let p_i : Fin (M + 1) → ℝ := fun i => v i.val - v (i.val + 1)
  let f : Fin (M + 1) → ℝ := fun i => max 0 (1 - Real.exp (a - (i.val : ℝ) * h))
  have hp_nn : ∀ i : Fin (M + 1), 0 ≤ p_i i := fun i => by
    dsimp [p_i]; linarith [(hv.anti i.val (by omega)).2]
  have hp_sum : (∑ i : Fin (M + 1), p_i i) = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun n => v n - v (n + 1)) (M + 1),
      sum_range_telesc_allD v (M + 1), hv.v0, hv.vM1, sub_zero]
  have hp_pos_sum : (∑ i : Fin (M + 1), if 0 < (i.val : ℝ) * h then p_i i else 0) = v 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun n => if 0 < (n : ℝ) * h then v n - v (n + 1) else 0) (M + 1),
      Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, lt_irrefl, ↓reduceIte, add_zero]
    have hpos : ∀ n ∈ Finset.range M,
        (if 0 < ((n + 1 : ℕ) : ℝ) * h then v (n + 1) - v (n + 1 + 1) else 0) =
        v (n + 1) - v (n + 1 + 1) := fun n _ => by
      have hgt : 0 < ((n + 1 : ℕ) : ℝ) * h := by positivity
      exact ite_eq_left_iff.mpr fun hn => absurd hgt hn
    rw [Finset.sum_congr rfl hpos, sum_range_telesc_allD (fun n => v (n + 1)) M, hv.vM1, sub_zero]
  have hpt_le : ∀ idx : Fin d → Fin (M + 1),
      max 0 (1 - Real.exp (a - ((∑ l : Fin d, (idx l).val : ℕ) : ℝ) * h)) ≤
        1 - (∏ l : Fin d, (1 - f (idx l))) +
          (1 - Real.exp (-a)) *
            ∑ i : Fin d, ∑ j : Fin d,
              if i < j ∧ 0 < ((idx i).val : ℝ) * h ∧ 0 < ((idx j).val : ℝ) * h
              then (1 : ℝ) else 0 := by
    intro idx
    have hcast : ((∑ l : Fin d, (idx l).val : ℕ) : ℝ) * h =
        ∑ l : Fin d, ((idx l).val : ℝ) * h := by
      rw [Nat.cast_sum, Finset.sum_mul]
    rw [hcast]
    exact pointwise_hockeyStick_addD_le ha0 d (fun l => ((idx l).val : ℝ) * h)
      (fun l => by positivity)
  have hsum_le : (∑ idx : Fin d → Fin (M + 1), (∏ l : Fin d, p_i (idx l)) *
        max 0 (1 - Real.exp (a - ((∑ l : Fin d, (idx l).val : ℕ) : ℝ) * h))) ≤
      ∑ idx : Fin d → Fin (M + 1), (∏ l : Fin d, p_i (idx l)) *
        (1 - (∏ l : Fin d, (1 - f (idx l))) +
          (1 - Real.exp (-a)) *
            ∑ i : Fin d, ∑ j : Fin d,
              if i < j ∧ 0 < ((idx i).val : ℝ) * h ∧ 0 < ((idx j).val : ℝ) * h
              then (1 : ℝ) else 0) :=
    Finset.sum_le_sum fun idx _ =>
      mul_le_mul_of_nonneg_left (hpt_le idx) (Finset.prod_nonneg fun l _ => hp_nn (idx l))
  -- Evaluate the exact expectation of the RHS!
  set A : ℝ := ∑ i : Fin (M + 1), p_i i * f i
  have hE1 : (∑ idx : Fin d → Fin (M + 1), ∏ l : Fin d, p_i (idx l)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin d) i => p_i i)]; simp [hp_sum]
  have hE2 : (∑ idx : Fin d → Fin (M + 1),
        (∏ l : Fin d, p_i (idx l)) * (∏ l : Fin d, (1 - f (idx l)))) = (1 - A) ^ d := by
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (_ : Fin d) i => p_i i * (1 - f i))]
    have hin : (∑ i : Fin (M + 1), p_i i * (1 - f i)) = 1 - A := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hp_sum]; rfl
    simp [hin]
  have hE3 : (∑ idx : Fin d → Fin (M + 1), (∏ l : Fin d, p_i (idx l)) *
        (∑ i : Fin d, ∑ j : Fin d,
          if i < j ∧ 0 < ((idx i).val : ℝ) * h ∧ 0 < ((idx j).val : ℝ) * h then (1 : ℝ) else 0)) =
      ((d : ℝ) * ((d : ℝ) - 1) / 2) * v 1 ^ 2 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hinner : ∀ i : Fin d,
        (∑ idx : Fin d → Fin (M + 1), ∑ j : Fin d, (∏ l : Fin d, p_i (idx l)) *
          (if i < j ∧ 0 < ((idx i).val : ℝ) * h ∧ 0 < ((idx j).val : ℝ) * h then (1 : ℝ) else 0)) =
        ∑ j : Fin d, (if i < j then (1 : ℝ) else 0) * v 1 ^ 2 := by
      intro i; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i < j
      · have hne : i ≠ j := ne_of_lt hij
        simp only [hij, true_and, ↓reduceIte, one_mul]
        have hfac : ∀ idx : Fin d → Fin (M + 1),
            (∏ l : Fin d, p_i (idx l)) *
              (if 0 < ((idx i).val : ℝ) * h ∧ 0 < ((idx j).val : ℝ) * h then (1 : ℝ) else 0) =
            ∏ l : Fin d, if l = i ∨ l = j then
              (if 0 < ((idx l).val : ℝ) * h then p_i (idx l) else 0) else p_i (idx l) := by
          intro idx
          by_cases hpos : 0 < ((idx i).val : ℝ) * h ∧ 0 < ((idx j).val : ℝ) * h
          · rw [ite_eq_left_iff.mpr fun hn => absurd hpos hn, mul_one]
            refine Finset.prod_congr rfl fun l _ => ?_
            by_cases hl : l = i ∨ l = j
            · rcases hl with rfl | rfl <;> simp [hpos.1, hpos.2]
            · simp [hl]
          · rw [ite_eq_right_iff.mpr fun hp => absurd hp hpos, mul_zero]
            by_cases hi : 0 < ((idx i).val : ℝ) * h
            · have hj : ¬ (0 < ((idx j).val : ℝ) * h) := fun hc => hpos ⟨hi, hc⟩
              exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm
            · exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
        simp_rw [hfac]
        rw [← Fintype.prod_sum (fun l x =>
          if l = i ∨ l = j then (if 0 < (x.val : ℝ) * h then p_i x else 0) else p_i x)]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩)]
        have hrest : (∏ l ∈ (Finset.univ.erase i).erase j,
            ∑ x : Fin (M + 1), if l = i ∨ l = j then
              (if 0 < (x.val : ℝ) * h then p_i x else 0) else p_i x) = 1 :=
          Finset.prod_eq_one fun l hl => by
            have hlj := (Finset.mem_erase.mp hl).1
            have hli := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
            simp [hli, hlj, hp_sum]
        simp only [true_or, or_true, ↓reduceIte, hp_pos_sum, hrest, mul_one, sq]
      · simp only [hij, false_and, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero]
    simp_rw [hinner, ← Finset.sum_mul, sum_fin_lt_pairs_allD d]
  have hrhs_eq : (∑ idx : Fin d → Fin (M + 1), (∏ l : Fin d, p_i (idx l)) *
        (1 - (∏ l : Fin d, (1 - f (idx l))) +
          (1 - Real.exp (-a)) *
            ∑ i : Fin d, ∑ j : Fin d,
              if i < j ∧ 0 < ((idx i).val : ℝ) * h ∧ 0 < ((idx j).val : ℝ) * h
              then (1 : ℝ) else 0)) =
      1 - (1 - A) ^ d + ((d : ℝ) * ((d : ℝ) - 1) / 2) * (1 - Real.exp (-a)) * v 1 ^ 2 := by
    have hsp : ∀ idx : Fin d → Fin (M + 1),
        (∏ l : Fin d, p_i (idx l)) * (1 - (∏ l : Fin d, (1 - f (idx l))) +
          (1 - Real.exp (-a)) * ∑ i : Fin d, ∑ j : Fin d,
            if i < j ∧ 0 < ((idx i).val : ℝ) * h ∧ 0 < ((idx j).val : ℝ) * h then (1 : ℝ) else 0) =
        (∏ l : Fin d, p_i (idx l)) -
        (∏ l : Fin d, p_i (idx l)) * (∏ l : Fin d, (1 - f (idx l))) +
        (1 - Real.exp (-a)) * ((∏ l : Fin d, p_i (idx l)) * ∑ i : Fin d, ∑ j : Fin d,
          if i < j ∧ 0 < ((idx i).val : ℝ) * h ∧ 0 < ((idx j).val : ℝ) * h then (1 : ℝ) else 0) :=
      fun _ => by ring
    simp_rw [hsp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hE1, hE2, hE3]
    ring
  linarith only [hsum_le, hrhs_eq]

/-- Comparison of `A(a) = ∑ i, (v i - v (i + 1)) * max 0 (1 - e^{a - i h})` with the continuous
integral `∫ x in a..(M h), e^{a - x} V x` (zero upper error, `L_V * h` lower error). -/
lemma discrete_hockeyStick_at_a_bounds_allD {M : ℕ} {h L_V a : ℝ} (hh : 0 < h) (hLV : 0 ≤ L_V)
    (ha0 : 0 ≤ a) (haM : a ≤ (M : ℝ) * h)
    {V : ℝ → ℝ} (hV_cont : Continuous V)
    (hV_anti : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ (M : ℝ) * h → V y ≤ V x)
    (hV_lip : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ (M : ℝ) * h → V x - V y ≤ L_V * (y - x))
    {v : ℕ → ℝ} (hv : IsGridTail M v)
    (hv_eq : ∀ j : ℕ, 1 ≤ j → j ≤ M → v j = V ((j : ℝ) * h)) :
    let A : ℝ := ∑ i : Fin (M + 1), (v i.val - v (i.val + 1)) *
      max 0 (1 - Real.exp (a - (i.val : ℝ) * h))
    let I : ℝ := ∫ x in a..((M : ℝ) * h), Real.exp (a - x) * V x
    A ≤ I ∧ I - L_V * h ≤ A := by
  dsimp only
  set k₀ : ℕ := Nat.floor (a / h)
  have hk₀_le : (k₀ : ℝ) * h ≤ a := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ha0 hh.le))
  have hk₀_gt : a < ((k₀ + 1 : ℕ) : ℝ) * h := by
    have := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (a / h)); push_cast; linarith
  have hk₀_leM : k₀ ≤ M := by
    have h2 : (k₀ : ℝ) ≤ (M : ℝ) := le_of_mul_le_mul_right (le_trans hk₀_le haM) hh
    exact_mod_cast h2
  let w : ℕ → ℝ := fun n => max 0 (1 - Real.exp (a - (n : ℝ) * h))
  have hw_zero : ∀ n : ℕ, n ≤ k₀ → w n = 0 := fun n hn => by
    dsimp [w]; refine max_eq_left ?_
    have h1 : (n : ℝ) * h ≤ a := by
      have : (n : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hn
      nlinarith
    have : 1 ≤ Real.exp (a - (n : ℝ) * h) := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    linarith
  have hw_pos : ∀ n : ℕ, k₀ + 1 ≤ n → w n = 1 - Real.exp (a - (n : ℝ) * h) := fun n hn => by
    dsimp [w]; refine max_eq_right ?_
    have h1 : a ≤ (n : ℝ) * h := by
      have : ((k₀ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    linarith [Real.exp_le_one_iff.mpr (show a - (n : ℝ) * h ≤ 0 by linarith)]
  have hA_abel : (∑ i : Fin (M + 1), (v i.val - v (i.val + 1)) * w i.val) =
      ∑ j ∈ Finset.Ico k₀ M, (w (j + 1) - w j) * v (j + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun n => (v n - v (n + 1)) * w n) (M + 1)]
    have h2 : (∑ n ∈ Finset.range (M + 1), (v n - v (n + 1)) * w n) =
        ∑ n ∈ Finset.Ico (k₀ + 1) (M + 1), w n * (v n - v (n + 1)) := by
      have hsub : Finset.Ico (k₀ + 1) (M + 1) =
          (Finset.range (M + 1)).filter (fun n => k₀ + 1 ≤ n) := by
        ext n; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
      rw [hsub, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hn : k₀ + 1 ≤ n
      · simp [hn, mul_comm]
      · simp [hn, hw_zero n (by omega)]
    rw [h2]
    have hshift : (∑ n ∈ Finset.Ico (k₀ + 1) (M + 1), w n * (v n - v (n + 1))) =
        ∑ j ∈ Finset.Ico k₀ M, w (j + 1) * (v (j + 1) - v (j + 2)) := by
      refine Finset.sum_nbij' (fun n => n - 1) (fun j => j + 1) ?_ ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
      · intro n hn; simp only [Finset.mem_Ico] at hn; omega
      · intro j _; omega
      · intro n hn; simp only [Finset.mem_Ico] at hn
        rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega]
    rw [hshift]
    have hind : ∀ N : ℕ, k₀ ≤ N →
        (∑ j ∈ Finset.Ico k₀ N, w (j + 1) * (v (j + 1) - v (j + 2))) =
        (∑ j ∈ Finset.Ico k₀ N, (w (j + 1) - w j) * v (j + 1)) - w N * v (N + 1) := by
      intro N hkN
      induction N with
      | zero =>
          have hk0 : k₀ = 0 := by omega
          rw [hk0]; simp [hw_zero 0 (Nat.zero_le _)]
      | succ N ih =>
          rcases eq_or_lt_of_le hkN with hkEq | hlt
          · rw [← hkEq]; simp [hw_zero k₀ le_rfl]
          · have hkN' : k₀ ≤ N := by omega
            rw [Finset.sum_Ico_succ_top hkN', Finset.sum_Ico_succ_top hkN', ih hkN']; ring
    rw [hind M hk₀_leM, hv.vM1, mul_zero, sub_zero]
  rw [show (∑ i : Fin (M + 1), (v i.val - v (i.val + 1)) *
      max 0 (1 - Real.exp (a - (i.val : ℝ) * h))) =
    ∑ j ∈ Finset.Ico k₀ M, (w (j + 1) - w j) * v (j + 1) from hA_abel]
  have hcont : Continuous (fun x : ℝ => Real.exp (a - x) * V x) :=
    (Real.continuous_exp.comp (continuous_const.sub continuous_id)).mul hV_cont
  have hce : Continuous (fun x : ℝ => Real.exp (a - x)) :=
    Real.continuous_exp.comp (continuous_const.sub continuous_id)
  rcases eq_or_lt_of_le hk₀_leM with hk_eq | hk_lt
  · have ha_eq : a = (M : ℝ) * h := by linarith [hk_eq ▸ hk₀_le]
    subst hk_eq; rw [ha_eq]
    simp only [Finset.Ico_self, Finset.sum_empty, intervalIntegral.integral_same]
    exact ⟨le_rfl, by linarith [mul_nonneg hLV hh.le]⟩
  · have hint_split : (∫ x in a..((M : ℝ) * h), Real.exp (a - x) * V x) =
        ∑ j ∈ Finset.Ico k₀ M,
          ∫ x in (max a ((j : ℝ) * h))..(((j + 1 : ℕ) : ℝ) * h), Real.exp (a - x) * V x := by
      have hind : ∀ N : ℕ, k₀ + 1 ≤ N →
          (∫ x in a..((N : ℝ) * h), Real.exp (a - x) * V x) =
          ∑ j ∈ Finset.Ico k₀ N,
            ∫ x in (max a ((j : ℝ) * h))..(((j + 1 : ℕ) : ℝ) * h), Real.exp (a - x) * V x := by
        intro N hN
        induction N with
        | zero => omega
        | succ N ih =>
            rcases eq_or_lt_of_le hN with hEq | hgt
            · have hNk : N = k₀ := by omega
              subst hNk
              rw [Nat.Ico_succ_singleton, Finset.sum_singleton, max_eq_left hk₀_le]
            · have hN' : k₀ + 1 ≤ N := by omega
              rw [Finset.sum_Ico_succ_top (by omega : k₀ ≤ N), ← ih hN']
              have hle_a : a ≤ (N : ℝ) * h := by
                have : ((k₀ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN'
                nlinarith
              rw [max_eq_right hle_a]
              exact (intervalIntegral.integral_add_adjacent_intervals
                (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
      exact hind M (by omega)
    have hw_int : ∀ j ∈ Finset.Ico k₀ M,
        (∫ x in (max a ((j : ℝ) * h))..(((j + 1 : ℕ) : ℝ) * h), Real.exp (a - x)) =
          w (j + 1) - w j := by
      intro j hj; simp only [Finset.mem_Ico] at hj
      have hderiv : ∀ x ∈ Set.uIcc (max a ((j : ℝ) * h)) (((j + 1 : ℕ) : ℝ) * h),
          HasDerivAt (fun t : ℝ => -Real.exp (a - t)) (Real.exp (a - x)) x := fun x _ =>
        (((hasDerivAt_const x a).sub (hasDerivAt_id' x)).exp.neg).congr_deriv
          (by simp only [Pi.sub_apply]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hce.intervalIntegrable _ _),
        hw_pos (j + 1) (by omega)]
      rcases eq_or_lt_of_le hj.1 with rfl | hgt
      · rw [hw_zero k₀ le_rfl, max_eq_left hk₀_le, sub_self, Real.exp_zero]; ring
      · have hle : a ≤ (j : ℝ) * h := by
          have : ((k₀ + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show k₀ + 1 ≤ j by omega)
          nlinarith
        rw [hw_pos j (by omega), max_eq_right hle]; ring
    rw [hint_split]
    have hpiece : ∀ j ∈ Finset.Ico k₀ M,
        (w (j + 1) - w j) * v (j + 1) ≤
          (∫ x in (max a ((j : ℝ) * h))..(((j + 1 : ℕ) : ℝ) * h), Real.exp (a - x) * V x) ∧
        (∫ x in (max a ((j : ℝ) * h))..(((j + 1 : ℕ) : ℝ) * h), Real.exp (a - x) * V x) -
          (w (j + 1) - w j) * v (j + 1) ≤ L_V * h * (w (j + 1) - w j) := by
      intro j hj; simp only [Finset.mem_Ico] at hj
      have hvj : v (j + 1) = V (((j + 1 : ℕ) : ℝ) * h) := hv_eq (j + 1) (by omega) (by omega)
      have hle_end : max a ((j : ℝ) * h) ≤ ((j + 1 : ℕ) : ℝ) * h := by
        refine max_le ?_ (by push_cast; nlinarith)
        have : ((k₀ + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show k₀ + 1 ≤ j + 1 by omega)
        nlinarith
      have hM_ge : ((j + 1 : ℕ) : ℝ) * h ≤ (M : ℝ) * h := by
        have : ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show j + 1 ≤ M by omega)
        nlinarith
      have hrew : (w (j + 1) - w j) * v (j + 1) =
          ∫ x in (max a ((j : ℝ) * h))..(((j + 1 : ℕ) : ℝ) * h),
            Real.exp (a - x) * V (((j + 1 : ℕ) : ℝ) * h) := by
        rw [← hw_int j (Finset.mem_Ico.mpr hj), hvj, intervalIntegral.integral_mul_const]
      have hcont2 : Continuous (fun x : ℝ => Real.exp (a - x) * V (((j + 1 : ℕ) : ℝ) * h)) :=
        hce.mul continuous_const
      rw [hrew]
      constructor
      · refine intervalIntegral.integral_mono_on hle_end (hcont2.intervalIntegrable _ _)
          (hcont.intervalIntegrable _ _) fun x hx =>
            mul_le_mul_of_nonneg_left
              (hV_anti x _ (le_trans (le_trans ha0 (le_max_left _ _)) hx.1) hx.2 hM_ge)
              (Real.exp_pos _).le
      · rw [← intervalIntegral.integral_sub (hcont.intervalIntegrable _ _)
          (hcont2.intervalIntegrable _ _)]
        have hsub_le : (∫ x in (max a ((j : ℝ) * h))..(((j + 1 : ℕ) : ℝ) * h),
              (Real.exp (a - x) * V x - Real.exp (a - x) * V (((j + 1 : ℕ) : ℝ) * h))) ≤
            ∫ x in (max a ((j : ℝ) * h))..(((j + 1 : ℕ) : ℝ) * h),
              Real.exp (a - x) * (L_V * h) := by
          refine intervalIntegral.integral_mono_on hle_end
            ((hcont.sub (hce.mul continuous_const)).intervalIntegrable _ _)
            ((hce.mul continuous_const).intervalIntegrable _ _) fun x hx => ?_
          have hlip := hV_lip x _ (le_trans (le_trans ha0 (le_max_left _ _)) hx.1) hx.2 hM_ge
          have hdx : ((j + 1 : ℕ) : ℝ) * h - x ≤ h := by
            have : (j : ℝ) * h ≤ x := le_trans (le_max_right _ _) hx.1
            push_cast; linarith
          have hbd : V x - V (((j + 1 : ℕ) : ℝ) * h) ≤ L_V * h := by nlinarith
          have hmul := mul_le_mul_of_nonneg_left hbd (Real.exp_pos (a - x)).le
          linarith [show Real.exp (a - x) * (V x - V (((j + 1 : ℕ) : ℝ) * h)) =
            Real.exp (a - x) * V x - Real.exp (a - x) * V (((j + 1 : ℕ) : ℝ) * h) by ring]
        rw [intervalIntegral.integral_mul_const, hw_int j (Finset.mem_Ico.mpr hj)] at hsub_le
        linarith
    constructor
    · exact Finset.sum_le_sum fun j hj => (hpiece j hj).1
    · have hsum_diff : (∑ j ∈ Finset.Ico k₀ M,
            ∫ x in (max a ((j : ℝ) * h))..(((j + 1 : ℕ) : ℝ) * h), Real.exp (a - x) * V x) -
          (∑ j ∈ Finset.Ico k₀ M, (w (j + 1) - w j) * v (j + 1)) ≤
          L_V * h * ∑ j ∈ Finset.Ico k₀ M, (w (j + 1) - w j) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_le_sum fun j hj => (hpiece j hj).2
      have htel_w : (∑ j ∈ Finset.Ico k₀ M, (w (j + 1) - w j)) = w M := by
        have hneg : (∑ j ∈ Finset.Ico k₀ M, (w (j + 1) - w j)) =
            -(∑ j ∈ Finset.Ico k₀ M, (w j - w (j + 1))) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [hneg, sum_Ico_telesc_allD w k₀ M hk₀_leM, hw_zero k₀ le_rfl]; ring
      have hwM_le1 : w M ≤ 1 := by
        rw [hw_pos M (by omega)]; linarith [Real.exp_pos (a - (M : ℝ) * h)]
      rw [htel_w] at hsum_diff
      have hmul : L_V * h * w M ≤ L_V * h := by nlinarith [mul_nonneg hLV hh.le]
      linarith

/-- All-`d` continuous self-convolution tail:
`contConvTailD d V V' z = (d - C(d, 2) * V 0) * V z + C(d, 2) * ∫_0^z V (z - u) * (-V' u) du`. -/
noncomputable def contConvTailD (d : ℕ) (V V' : ℝ → ℝ) (z : ℝ) : ℝ :=
  ((d : ℝ) - ((d : ℝ) * ((d : ℝ) - 1) / 2) * V 0) * V z +
    ((d : ℝ) * ((d : ℝ) - 1) / 2) * ∫ u in (0 : ℝ)..z, V (z - u) * (-V' u)

/-- Continuity of `contConvTailD d V V'` via `u = z * s` change of variable to fixed `[0, 1]`. -/
lemma continuous_contConvTailD (d : ℕ) {V V' : ℝ → ℝ}
    (hV_cont : Continuous V) (hV'_cont : Continuous V') :
    Continuous (contConvTailD d V V') := by
  have hrew : (fun z : ℝ => ∫ u in (0 : ℝ)..z, V (z - u) * (-V' u)) =
      fun z : ℝ => z * ∫ s in (0 : ℝ)..(1 : ℝ), V (z - z * s) * (-V' (z * s)) := by
    funext z
    by_cases hz : z = 0
    · subst hz; simp
    · have h1 := intervalIntegral.integral_comp_mul_left
        (fun u => V (z - u) * (-V' u)) (a := (0 : ℝ)) (b := 1) hz
      rw [mul_zero, mul_one, smul_eq_mul] at h1
      have h2 := congrArg (fun x => z * x) h1
      rw [← mul_assoc, mul_inv_cancel₀ hz, one_mul] at h2
      exact h2.symm
  have hc_fix : Continuous (fun z : ℝ => ∫ s in (0 : ℝ)..(1 : ℝ), V (z - z * s) * (-V' (z * s))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun z s => V (z - z * s) * (-V' (z * s)))
      ((hV_cont.comp (continuous_fst.sub (continuous_fst.mul continuous_snd))).mul
        (hV'_cont.neg.comp (continuous_fst.mul continuous_snd)))
      0 1
  have hc_int : Continuous (fun z : ℝ => ∫ u in (0 : ℝ)..z, V (z - u) * (-V' u)) := by
    rw [hrew]; exact continuous_id.mul hc_fix
  unfold contConvTailD
  exact (continuous_const.mul hV_cont).add (continuous_const.mul hc_int)

/-- Antitonicity of `contConvTailD d V V'` on `[0, c_max]` when `(d - 1) * V 0 ≤ 1`. -/
lemma contConvTailD_anti {d : ℕ} (hd : 2 ≤ d) {V V' : ℝ → ℝ} {c_max : ℝ}
    (hV_cont : Continuous V) (hV'_cont : Continuous V')
    (hV_deriv : ∀ u, HasDerivAt V (V' u) u)
    (hV0_dm1 : ((d : ℝ) - 1) * V 0 ≤ 1)
    (hV_anti : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ c_max → V b ≤ V a)
    (hV'_np : ∀ u ∈ Set.Icc (0 : ℝ) c_max, V' u ≤ 0)
    {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hz12 : z₁ ≤ z₂) (hz₂ : z₂ ≤ c_max) :
    contConvTailD d V V' z₂ ≤ contConvTailD d V V' z₁ := by
  unfold contConvTailD
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hC2_nn : 0 ≤ (d : ℝ) * ((d : ℝ) - 1) / 2 := by nlinarith
  have hc2 : Continuous (fun u : ℝ => V (z₂ - u) * (-V' u)) :=
    (hV_cont.comp (continuous_const.sub continuous_id)).mul hV'_cont.neg
  have hc1 : Continuous (fun u : ℝ => V (z₁ - u) * (-V' u)) :=
    (hV_cont.comp (continuous_const.sub continuous_id)).mul hV'_cont.neg
  have hsplit : (∫ u in (0 : ℝ)..z₂, V (z₂ - u) * (-V' u)) =
      (∫ u in (0 : ℝ)..z₁, V (z₂ - u) * (-V' u)) +
      (∫ u in z₁..z₂, V (z₂ - u) * (-V' u)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hc2.intervalIntegrable 0 z₁)
      (hc2.intervalIntegrable z₁ z₂)).symm
  have hpart1 : (∫ u in (0 : ℝ)..z₁, V (z₂ - u) * (-V' u)) ≤
      ∫ u in (0 : ℝ)..z₁, V (z₁ - u) * (-V' u) :=
    intervalIntegral.integral_mono_on hz₁ (hc2.intervalIntegrable 0 z₁)
      (hc1.intervalIntegrable 0 z₁)
      fun u hu => mul_le_mul_of_nonneg_right
        (hV_anti (z₁ - u) (z₂ - u) (by linarith [hu.2]) (by linarith) (by linarith [hu.1]))
        (by linarith [hV'_np u ⟨hu.1, le_trans hu.2 (le_trans hz12 hz₂)⟩])
  have hpart2 : (∫ u in z₁..z₂, V (z₂ - u) * (-V' u)) ≤ V 0 * (V z₁ - V z₂) := by
    have hftc : (∫ u in z₁..z₂, (-V' u)) = V z₁ - V z₂ := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := z₁) (b := z₂)
        (fun u _ => hV_deriv u) (hV'_cont.intervalIntegrable z₁ z₂)
      rw [intervalIntegral.integral_neg]; linarith
    have hle : (∫ u in z₁..z₂, V (z₂ - u) * (-V' u)) ≤ ∫ u in z₁..z₂, V 0 * (-V' u) :=
      intervalIntegral.integral_mono_on hz12 (hc2.intervalIntegrable z₁ z₂)
        ((continuous_const.mul hV'_cont.neg).intervalIntegrable z₁ z₂) fun u hu =>
          mul_le_mul_of_nonneg_right
            (hV_anti 0 (z₂ - u) le_rfl (by linarith [hu.2]) (by linarith [hu.1]))
            (by linarith [hV'_np u ⟨le_trans hz₁ hu.1, le_trans hu.2 hz₂⟩])
    rw [intervalIntegral.integral_const_mul, hftc] at hle; exact hle
  have hdiff_int : (∫ u in (0 : ℝ)..z₂, V (z₂ - u) * (-V' u)) -
      (∫ u in (0 : ℝ)..z₁, V (z₁ - u) * (-V' u)) ≤ V 0 * (V z₁ - V z₂) := by
    rw [hsplit]; linarith only [hpart1, hpart2]
  have hmul := mul_le_mul_of_nonneg_left hdiff_int hC2_nn
  have hV_dec : (d : ℝ) * (1 - ((d : ℝ) - 1) * V 0) * (V z₂ - V z₁) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by linarith))
      (by linarith [hV_anti z₁ z₂ hz₁ hz12 hz₂])
  linarith only [hmul, hV_dec,
    show (((d : ℝ) - ((d : ℝ) * ((d : ℝ) - 1) / 2) * V 0) * V z₂ +
        ((d : ℝ) * ((d : ℝ) - 1) / 2) * ∫ u in (0 : ℝ)..z₂, V (z₂ - u) * (-V' u)) -
      (((d : ℝ) - ((d : ℝ) * ((d : ℝ) - 1) / 2) * V 0) * V z₁ +
        ((d : ℝ) * ((d : ℝ) - 1) / 2) * ∫ u in (0 : ℝ)..z₁, V (z₁ - u) * (-V' u)) =
      (d : ℝ) * (1 - ((d : ℝ) - 1) * V 0) * (V z₂ - V z₁) +
      ((d : ℝ) * ((d : ℝ) - 1) / 2) *
        (((∫ u in (0 : ℝ)..z₂, V (z₂ - u) * (-V' u)) -
          (∫ u in (0 : ℝ)..z₁, V (z₁ - u) * (-V' u))) - V 0 * (V z₁ - V z₂)) by ring]

set_option maxHeartbeats 600000 in
-- Support-cardinality decomposition (m = 1, 2, ≥ 3) plus zero-O(h) integral comparison.
/-- **Zero-`O(h)`-Error All-`d` Discrete Convolution Tail Bound (`d ≥ 2`):**
For every `s ≥ 1`:
- if `s ≤ M`, `U_disc^(d)(s) ≤ contConvTailD d V V' (s * h) + 2 * d^3 * V 0 ^ 3`;
- if `M < s`, `U_disc^(d)(s) ≤ (d * (d - 1) / 2) * v 1 ^ 2`. -/
lemma discrete_conv_tailD_le_cont {d M : ℕ} (hd : 2 ≤ d) {h : ℝ} (hh : 0 < h)
    {V V' : ℝ → ℝ} (hV_cont : Continuous V) (hV'_cont : Continuous V')
    (hV_deriv : ∀ u, HasDerivAt V (V' u) u)
    (hV_anti : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ (M : ℝ) * h → V b ≤ V a)
    (hV'_np : ∀ u ∈ Set.Icc (0 : ℝ) ((M : ℝ) * h), V' u ≤ 0)
    {v : ℕ → ℝ} (hv : IsGridTail M v)
    (hv_eq : ∀ j : ℕ, 1 ≤ j → j ≤ M → v j = V ((j : ℝ) * h))
    (s : ℕ) (hs1 : 1 ≤ s) :
    let p_i : Fin (M + 1) → ℝ := fun i => v i.val - v (i.val + 1)
    let U_disc : ℝ := ∑ idx : Fin d → Fin (M + 1),
      (∏ l : Fin d, p_i (idx l)) * (if s ≤ ∑ l : Fin d, (idx l).val then (1 : ℝ) else 0)
    (s ≤ M → U_disc ≤ contConvTailD d V V' ((s : ℝ) * h) + 2 * (d : ℝ) ^ 3 * V 0 ^ 3) ∧
    (M < s → U_disc ≤ ((d : ℝ) * ((d : ℝ) - 1) / 2) * v 1 ^ 2) := by
  dsimp only
  let p_i : Fin (M + 1) → ℝ := fun i => v i.val - v (i.val + 1)
  let z0 : Fin (M + 1) := ⟨0, by omega⟩
  have hp_nn : ∀ i : Fin (M + 1), 0 ≤ p_i i := fun i => by
    dsimp [p_i]; linarith [(hv.anti i.val (by omega)).2]
  have hp_sum : (∑ i : Fin (M + 1), p_i i) = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun n => v n - v (n + 1)) (M + 1),
      sum_range_telesc_allD v (M + 1), hv.v0, hv.vM1, sub_zero]
  have hp0 : p_i z0 = 1 - v 1 := by dsimp [p_i, z0]; rw [hv.v0]
  have hsum_ge : ∀ m : ℕ, (∑ i : Fin (M + 1), if m ≤ i.val then p_i i else 0) =
      if m ≤ M then v m else 0 := by
    intro m
    rw [Fin.sum_univ_eq_sum_range (fun n => if m ≤ n then v n - v (n + 1) else 0) (M + 1),
      ← Finset.sum_filter]
    by_cases hmM : m ≤ M
    · simp only [hmM, ↓reduceIte]
      have hfilt : (Finset.range (M + 1)).filter (fun n => m ≤ n) = Finset.Ico m (M + 1) := by
        ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hfilt, sum_Ico_telesc_allD v m (M + 1) (by omega), hv.vM1, sub_zero]
    · simp only [hmM, ↓reduceIte]
      refine Finset.sum_eq_zero fun n hn => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hn; omega
  have hv1_nn : 0 ≤ v 1 := hv.nonneg (by omega)
  have hv1_le1 : v 1 ≤ 1 := by rw [← hv.v0]; exact hv.le_of_le (by omega) (by omega)
  have hsum_ge1 : (∑ i : Fin (M + 1), if 1 ≤ i.val then p_i i else 0) = v 1 := by
    rcases Nat.eq_zero_or_pos M with rfl | hMpos
    · have h1 := hsum_ge 1
      rw [ite_eq_right_iff.mpr (by omega)] at h1
      have hv1_0 : v 1 = 0 := hv.vM1
      rw [h1, hv1_0]
    · simpa [show 1 ≤ M by omega] using hsum_ge 1
  -- Helper expectation of `1_{1 ≤ idx i ∧ 1 ≤ idx j}` for `i ≠ j`:
  have hexp_pair1 : ∀ i j : Fin d, i ≠ j →
      (∑ idx : Fin d → Fin (M + 1), (∏ l : Fin d, p_i (idx l)) *
        (if 1 ≤ (idx i).val ∧ 1 ≤ (idx j).val then (1 : ℝ) else 0)) = v 1 ^ 2 := by
    intro i j hne
    have hfac : ∀ idx : Fin d → Fin (M + 1),
        (∏ l : Fin d, p_i (idx l)) * (if 1 ≤ (idx i).val ∧ 1 ≤ (idx j).val then (1 : ℝ) else 0) =
        ∏ l : Fin d, if l = i ∨ l = j then (if 1 ≤ (idx l).val then p_i (idx l) else 0)
          else p_i (idx l) := by
      intro idx
      by_cases hpos : 1 ≤ (idx i).val ∧ 1 ≤ (idx j).val
      · rw [ite_eq_left_iff.mpr fun hn => absurd hpos hn, mul_one]
        refine Finset.prod_congr rfl fun l _ => ?_
        by_cases hl : l = i ∨ l = j
        · rcases hl with rfl | rfl <;> simp [hpos.1, hpos.2]
        · simp [hl]
      · rw [ite_eq_right_iff.mpr fun hp => absurd hp hpos, mul_zero]
        by_cases hi : 1 ≤ (idx i).val
        · have hj : ¬ (1 ≤ (idx j).val) := fun hc => hpos ⟨hi, hc⟩
          exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm
        · exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
    simp_rw [hfac]
    rw [← Fintype.prod_sum
      (fun l x => if l = i ∨ l = j then (if 1 ≤ x.val then p_i x else 0) else p_i x)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩)]
    have hrest : (∏ l ∈ (Finset.univ.erase i).erase j,
        ∑ x : Fin (M + 1), if l = i ∨ l = j then (if 1 ≤ x.val then p_i x else 0) else p_i x) = 1 :=
      Finset.prod_eq_one fun l hl => by
        have hlj := (Finset.mem_erase.mp hl).1
        have hli := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        simp [hli, hlj, hp_sum]
    simp only [true_or, or_true, ↓reduceIte, hsum_ge1, hrest, mul_one, sq]
  constructor
  · -- **Case 1 (`1 ≤ s ≤ M`):**
    intro hsM
    have hvs_nn : 0 ≤ v s := hv.nonneg (by omega)
    have hvs_le1 : v s ≤ v 1 := hv.le_of_le hs1 (by omega)
    have hv1_le_V0 : v 1 ≤ V 0 := by
      have hM1 : 1 ≤ M := by omega
      rw [hv_eq 1 le_rfl hM1]
      have h1M : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      exact hV_anti 0 ((1 : ℝ) * h) le_rfl (by positivity) (by nlinarith)
    have hV0_nn : 0 ≤ V 0 := le_trans hv1_nn hv1_le_V0
    -- Define `Q2(s) = ∑_{x ≥ 1, y ≥ 1, x + y ≥ s} p_x p_y` and prove the ZERO-`O(h)`-error bound!
    let Q2 : ℝ := ∑ x : Fin (M + 1), ∑ y : Fin (M + 1),
      if 1 ≤ x.val ∧ 1 ≤ y.val ∧ s ≤ x.val + y.val then p_i x * p_i y else 0
    have hQ2_nn : 0 ≤ Q2 := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
      split_ifs
      · exact mul_nonneg (hp_nn x) (hp_nn y)
      · exact le_rfl
    have hQ2_bound : Q2 - 2 * v 1 * v s ≤
        -V 0 * V ((s : ℝ) * h) + ∫ u in (0 : ℝ)..((s : ℝ) * h), V ((s : ℝ) * h - u) * (-V' u) := by
      -- Exact formula `Q2 = v 1 * v s + ∑ i ∈ Ico 1 s, (v i - v (i + 1)) * v (s - i)`!
      have hQ2_eq : Q2 = v 1 * v s + ∑ i ∈ Finset.Ico 1 s, (v i - v (i + 1)) * v (s - i) := by
        have hinner : ∀ x : Fin (M + 1),
            (∑ y : Fin (M + 1),
              if 1 ≤ x.val ∧ 1 ≤ y.val ∧ s ≤ x.val + y.val then p_i x * p_i y else 0) =
            if 1 ≤ x.val then p_i x * v (max 1 (s - x.val)) else 0 := by
          intro x
          by_cases hx1 : 1 ≤ x.val
          · simp only [hx1, true_and, ↓reduceIte]
            have hmaxM : max 1 (s - x.val) ≤ M := by omega
            have hsg := hsum_ge (max 1 (s - x.val))
            simp only [hmaxM, ↓reduceIte] at hsg
            rw [← hsg, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            have hiff : (1 ≤ y.val ∧ s ≤ x.val + y.val) ↔ max 1 (s - x.val) ≤ y.val := by omega
            by_cases h : max 1 (s - x.val) ≤ y.val
            · have h12 := hiff.mpr h; simp only [h, h12.1, h12.2, and_self, ↓reduceIte]
            · have hnot : ¬ (1 ≤ y.val ∧ s ≤ x.val + y.val) := fun hc => h (hiff.mp hc)
              simp only [h, hnot, ↓reduceIte, mul_zero]
          · simp [hx1]
        dsimp [Q2]; simp_rw [hinner]
        have hsp : (∑ x : Fin (M + 1), if 1 ≤ x.val then p_i x * v (max 1 (s - x.val)) else 0) =
            (∑ x : Fin (M + 1), if s ≤ x.val then p_i x * v 1 else 0) +
            (∑ x : Fin (M + 1), if 1 ≤ x.val ∧ x.val < s then p_i x * v (s - x.val) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases h1 : 1 ≤ x.val
          · by_cases h2 : s ≤ x.val
            · have hmax : max 1 (s - x.val) = 1 := by omega
              have hnot : ¬ (x.val < s) := by omega
              simp only [h1, h2, hnot, and_false, ↓reduceIte, hmax, add_zero]
            · have hlt : x.val < s := by omega
              have hmax : max 1 (s - x.val) = s - x.val := by omega
              simp only [h1, h2, hlt, hmax, and_self, ↓reduceIte, zero_add]
          · have hnot2 : ¬ (s ≤ x.val) := by omega
            simp only [h1, hnot2, false_and, ↓reduceIte, add_zero]
        rw [hsp]
        have hp1 : (∑ x : Fin (M + 1), if s ≤ x.val then p_i x * v 1 else 0) = v 1 * v s := by
          have hsg := hsum_ge s; simp only [hsM, ↓reduceIte] at hsg
          rw [← hsg, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
        have hp2 : (∑ x : Fin (M + 1),
              if 1 ≤ x.val ∧ x.val < s then p_i x * v (s - x.val) else 0) =
            ∑ i ∈ Finset.Ico 1 s, (v i - v (i + 1)) * v (s - i) := by
          rw [Fin.sum_univ_eq_sum_range (fun i =>
            if 1 ≤ i ∧ i < s then (v i - v (i + 1)) * v (s - i) else 0) (M + 1),
            ← Finset.sum_filter]
          have hfilt : (Finset.range (M + 1)).filter (fun i => 1 ≤ i ∧ i < s) = Finset.Ico 1 s := by
            ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
          rw [hfilt]
        rw [hp1, hp2]
      rw [hQ2_eq]
      have hsh_le : (s : ℝ) * h ≤ (M : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsM) hh.le
      have hvs_eq : v s = V ((s : ℝ) * h) := hv_eq s hs1 hsM
      have hv1_eq : v 1 = V h := by simpa using hv_eq 1 le_rfl (by omega)
      have hcI : Continuous (fun u : ℝ => V ((s : ℝ) * h - u) * (-V' u)) :=
        (hV_cont.comp (continuous_const.sub continuous_id)).mul hV'_cont.neg
      have hint_split : (∫ u in (0 : ℝ)..((s : ℝ) * h), V ((s : ℝ) * h - u) * (-V' u)) =
          ∑ i ∈ Finset.range s,
            ∫ u in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), V ((s : ℝ) * h - u) * (-V' u) := by
        have hind : ∀ N : ℕ, (∫ u in (0 : ℝ)..((N : ℝ) * h), V ((s : ℝ) * h - u) * (-V' u)) =
            ∑ i ∈ Finset.range N,
              ∫ u in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), V ((s : ℝ) * h - u) * (-V' u) := by
          intro N; induction N with
          | zero => simp
          | succ N ih =>
              rw [Finset.sum_range_succ, ← ih]
              exact (intervalIntegral.integral_add_adjacent_intervals
                (hcI.intervalIntegrable _ _) (hcI.intervalIntegrable _ _)).symm
        exact hind s
      have hpiece : ∀ i ∈ Finset.range s,
          (V ((i : ℝ) * h) - V (((i + 1 : ℕ) : ℝ) * h)) * V (((s - i : ℕ) : ℝ) * h) ≤
            ∫ u in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), V ((s : ℝ) * h - u) * (-V' u) := by
        intro i hi
        have his : i < s := Finset.mem_range.mp hi
        have hftc : V ((i : ℝ) * h) - V (((i + 1 : ℕ) : ℝ) * h) =
            ∫ u in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), (-V' u) := by
          have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (a := (i : ℝ) * h) (b := ((i + 1 : ℕ) : ℝ) * h)
            (fun u _ => hV_deriv u) (hV'_cont.intervalIntegrable _ _)
          rw [intervalIntegral.integral_neg]; linarith
        rw [hftc, ← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_mono_on (by push_cast; nlinarith)
          ((hV'_cont.neg.mul continuous_const).intervalIntegrable _ _) (hcI.intervalIntegrable _ _)
          fun u hu => ?_
        have hcast_si : ((s - i : ℕ) : ℝ) * h = (s : ℝ) * h - (i : ℝ) * h := by
          rw [Nat.cast_sub (le_of_lt his)]; ring
        have hle1 : (s : ℝ) * h - u ≤ ((s - i : ℕ) : ℝ) * h := by rw [hcast_si]; linarith [hu.1]
        have hnn1 : 0 ≤ (s : ℝ) * h - u := by
          have : ((i + 1 : ℕ) : ℝ) * h ≤ (s : ℝ) * h :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast his) hh.le
          linarith [hu.2]
        have hleM : ((s - i : ℕ) : ℝ) * h ≤ (M : ℝ) * h := by
          have : ((s - i : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show s - i ≤ M by omega)
          exact mul_le_mul_of_nonneg_right this hh.le
        have hV'u : 0 ≤ -V' u := by
          have hu_leM : u ≤ (M : ℝ) * h := by
            have : ((i + 1 : ℕ) : ℝ) * h ≤ (M : ℝ) * h :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast (show i + 1 ≤ M by omega)) hh.le
            linarith [hu.2]
          linarith [hV'_np u ⟨le_trans (by positivity) hu.1, hu_leM⟩]
        have hanti := hV_anti _ _ hnn1 hle1 hleM
        have hm := mul_le_mul_of_nonneg_right hanti hV'u
        linarith only [hm,
          show (-V' u) * V (((s - i : ℕ) : ℝ) * h) = V (((s - i : ℕ) : ℝ) * h) * (-V' u) by ring]
      have hsum_all := Finset.sum_le_sum hpiece
      rw [← hint_split] at hsum_all
      -- Split `range s` into `0` and `Ico 1 s`!
      have hsplit_s : (∑ i ∈ Finset.range s,
            (V ((i : ℝ) * h) - V (((i + 1 : ℕ) : ℝ) * h)) * V (((s - i : ℕ) : ℝ) * h)) =
          (V 0 - v 1) * V ((s : ℝ) * h) + ∑ i ∈ Finset.Ico 1 s, (v i - v (i + 1)) * v (s - i) := by
        have h0mem : 0 ∈ Finset.range s := Finset.mem_range.mpr (by omega)
        rw [← Finset.add_sum_erase _ _ h0mem]
        congr 1
        · simp [hv1_eq]
        · have herase : (Finset.range s).erase 0 = Finset.Ico 1 s := by
            ext i; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
          rw [herase]
          refine Finset.sum_congr rfl fun i hi => ?_
          simp only [Finset.mem_Ico] at hi
          rw [hv_eq i hi.1 (by omega), hv_eq (i + 1) (by omega) (by omega),
            hv_eq (s - i) (by omega) (by omega)]
      rw [hsplit_s] at hsum_all
      rw [hvs_eq]
      linarith only [hsum_all]
    -- Pointwise upper bound on `1_{s ≤ ∑ (idx l).val}` by `m = 1`, `m = 2`, and `m ≥ 3`!
    let ind1 : Fin d → (Fin d → Fin (M + 1)) → ℝ := fun i idx =>
      if (∀ l : Fin d, l ≠ i → idx l = z0) ∧ s ≤ (idx i).val then 1 else 0
    let ind2 : Fin d → Fin d → (Fin d → Fin (M + 1)) → ℝ := fun i j idx =>
      if i < j ∧ (∀ l : Fin d, l ≠ i → l ≠ j → idx l = z0) ∧
        1 ≤ (idx i).val ∧ 1 ≤ (idx j).val ∧ s ≤ (idx i).val + (idx j).val then 1 else 0
    let ind3 : Fin d → Fin d → Fin d → (Fin d → Fin (M + 1)) → ℝ := fun i j k idx =>
      if i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        1 ≤ (idx i).val ∧ 1 ≤ (idx j).val ∧ 1 ≤ (idx k).val then 1 else 0
    have hpt : ∀ idx : Fin d → Fin (M + 1),
        (if s ≤ ∑ l : Fin d, (idx l).val then (1 : ℝ) else 0) ≤
          (∑ i : Fin d, ind1 i idx) + (∑ i : Fin d, ∑ j : Fin d, ind2 i j idx) +
          (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ind3 i j k idx) := by
      intro idx
      have h1nn : 0 ≤ ∑ i : Fin d, ind1 i idx :=
        Finset.sum_nonneg fun i _ => by dsimp [ind1]; split_ifs <;> norm_num
      have h2nn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ind2 i j idx :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
          dsimp [ind2]; split_ifs <;> norm_num
      have h3nn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ind3 i j k idx :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by
          dsimp [ind3]; split_ifs <;> norm_num
      by_cases hsum : s ≤ ∑ l : Fin d, (idx l).val
      · simp only [hsum, ↓reduceIte]
        let supp : Finset (Fin d) := Finset.univ.filter (fun l => idx l ≠ z0)
        rcases Nat.lt_or_ge supp.card 3 with hlt3 | hge3
        · rcases Nat.eq_zero_or_pos supp.card with h0 | hpos
          · exfalso
            have hall0 : ∀ l : Fin d, (idx l).val = 0 := fun l => by
              by_contra hne
              have hm : l ∈ supp := Finset.mem_filter.mpr
                ⟨Finset.mem_univ l, fun h => hne (by simp [h, z0])⟩
              have : 0 < supp.card := Finset.card_pos.mpr ⟨l, hm⟩
              omega
            simp [hall0] at hsum; omega
          · rcases eq_or_ne supp.card 1 with hc1 | hc1
            · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hc1
              have hall : ∀ l : Fin d, l ≠ i₀ → idx l = z0 := fun l hli => by
                by_contra hne
                have hm : l ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hne⟩
                rw [hi₀, Finset.mem_singleton] at hm; exact hli hm
              have hsum_eq : ∑ l : Fin d, (idx l).val = (idx i₀).val := by
                rw [Finset.sum_eq_single i₀]
                · intro l _ hne; simp [hall l hne, z0]
                · intro h; exact absurd (Finset.mem_univ _) h
              have h1ge : (1 : ℝ) ≤ ∑ i : Fin d, ind1 i idx := by
                have := Finset.single_le_sum (f := fun i => ind1 i idx)
                  (fun i _ => by dsimp [ind1]; split_ifs <;> norm_num) (Finset.mem_univ i₀)
                have hval : ind1 i₀ idx = 1 := by
                  dsimp [ind1]; rw [ite_eq_left_iff.mpr fun hn => absurd ⟨hall, by omega⟩ hn]
                linarith
              linarith
            · have hc2 : supp.card = 2 := by omega
              obtain ⟨a₀, b₀, hab, hsupp2⟩ := Finset.card_eq_two.mp hc2
              wlog hlt : a₀ < b₀ generalizing a₀ b₀
              · exact this b₀ a₀ hab.symm (by rw [hsupp2, Finset.pair_comm])
                  (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
              have hall : ∀ l : Fin d, l ≠ a₀ → l ≠ b₀ → idx l = z0 := fun l hla hlb => by
                by_contra hne
                have hm : l ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hne⟩
                rw [hsupp2, Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with rfl | rfl <;> contradiction
              have ha1 : 1 ≤ (idx a₀).val := by
                have hm : a₀ ∈ supp := hsupp2 ▸ by simp
                have hne := (Finset.mem_filter.mp hm).2
                by_contra h0; exact hne (Fin.ext (by dsimp [z0]; omega))
              have hb1 : 1 ≤ (idx b₀).val := by
                have hm : b₀ ∈ supp := hsupp2 ▸ by simp
                have hne := (Finset.mem_filter.mp hm).2
                by_contra h0; exact hne (Fin.ext (by dsimp [z0]; omega))
              have hsum_eq : ∑ l : Fin d, (idx l).val = (idx a₀).val + (idx b₀).val := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀),
                  ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b₀⟩)]
                have hz : (∑ l ∈ (Finset.univ.erase a₀).erase b₀, (idx l).val) = 0 :=
                  Finset.sum_eq_zero fun l hl => by
                    have hlb := (Finset.mem_erase.mp hl).1
                    have hla := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
                    simp [hall l hla hlb, z0]
                rw [hz, add_zero]
              have h2ge : (1 : ℝ) ≤ ∑ i : Fin d, ∑ j : Fin d, ind2 i j idx := by
                have hinner := Finset.single_le_sum (f := fun j => ind2 a₀ j idx)
                  (fun j _ => by dsimp [ind2]; split_ifs <;> norm_num) (Finset.mem_univ b₀)
                have houter := Finset.single_le_sum (f := fun i => ∑ j : Fin d, ind2 i j idx)
                  (fun i _ => Finset.sum_nonneg fun j _ => by dsimp [ind2]; split_ifs <;> norm_num)
                  (Finset.mem_univ a₀)
                have hval : ind2 a₀ b₀ idx = 1 := by
                  dsimp [ind2]
                  rw [ite_eq_left_iff.mpr fun hn => absurd ⟨hlt, hall, ha1, hb1, by omega⟩ hn]
                linarith
              linarith
        · -- `supp.card ≥ 3`: pick 3 distinct elements `i₀, j₀, k₀ ∈ supp`!
          obtain ⟨i₀, hi₀, j₀, hj₀, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < supp.card)
          have hcard_er : 0 < ((supp.erase i₀).erase j₀).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hj₀⟩),
              Finset.card_erase_of_mem hi₀]
            omega
          obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp hcard_er
          have hkj : k₀ ≠ j₀ := (Finset.mem_erase.mp hk₀).1
          have hki : k₀ ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk₀).2).1
          have hk_mem : k₀ ∈ supp := (Finset.mem_erase.mp (Finset.mem_erase.mp hk₀).2).2
          have hi1 : 1 ≤ (idx i₀).val := by
            have hne := (Finset.mem_filter.mp hi₀).2
            by_contra h0; exact hne (Fin.ext (by dsimp [z0]; omega))
          have hj1 : 1 ≤ (idx j₀).val := by
            have hne := (Finset.mem_filter.mp hj₀).2
            by_contra h0; exact hne (Fin.ext (by dsimp [z0]; omega))
          have hk1 : 1 ≤ (idx k₀).val := by
            have hne := (Finset.mem_filter.mp hk_mem).2
            by_contra h0; exact hne (Fin.ext (by dsimp [z0]; omega))
          have h3ge : (1 : ℝ) ≤ ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ind3 i j k idx := by
            have h1 := Finset.single_le_sum (f := fun k => ind3 i₀ j₀ k idx)
              (fun k _ => by dsimp [ind3]; split_ifs <;> norm_num) (Finset.mem_univ k₀)
            have h2 := Finset.single_le_sum (f := fun j => ∑ k : Fin d, ind3 i₀ j k idx)
              (fun j _ => Finset.sum_nonneg fun k _ => by dsimp [ind3]; split_ifs <;> norm_num)
              (Finset.mem_univ j₀)
            have h3 := Finset.single_le_sum (f := fun i => ∑ j : Fin d, ∑ k : Fin d, ind3 i j k idx)
              (fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by
                dsimp [ind3]; split_ifs <;> norm_num) (Finset.mem_univ i₀)
            have hval : ind3 i₀ j₀ k₀ idx = 1 := by
              dsimp [ind3]
              rw [ite_eq_left_iff.mpr fun hn =>
                absurd ⟨hij, hki.symm, hkj.symm, hi1, hj1, hk1⟩ hn]
            linarith
          linarith
      · simp only [hsum, ↓reduceIte]; linarith
    -- Evaluate expectations of `ind1`, `ind2`, and `ind3`!
    have hexp1 : ∀ i₀ : Fin d,
        (∑ idx : Fin d → Fin (M + 1), (∏ l : Fin d, p_i (idx l)) * ind1 i₀ idx) =
          (1 - v 1) ^ (d - 1) * v s := by
      intro i₀
      have hfac : ∀ idx : Fin d → Fin (M + 1),
          (∏ l : Fin d, p_i (idx l)) * ind1 i₀ idx =
          ∏ l : Fin d, if l = i₀ then (if s ≤ (idx l).val then p_i (idx l) else 0)
            else (if idx l = z0 then p_i (idx l) else 0) := by
        intro idx; dsimp [ind1]
        by_cases h : (∀ l : Fin d, l ≠ i₀ → idx l = z0) ∧ s ≤ (idx i₀).val
        · rw [ite_eq_left_iff.mpr fun hn => absurd h hn, mul_one]
          refine Finset.prod_congr rfl fun l _ => ?_
          by_cases hli : l = i₀
          · subst hli; simp [h.2]
          · simp [hli, h.1 l hli]
        · rw [ite_eq_right_iff.mpr fun hp => absurd hp h, mul_zero]
          by_cases hci : s ≤ (idx i₀).val
          · have hex : ∃ l : Fin d, l ≠ i₀ ∧ idx l ≠ z0 := by
              by_contra hall; push Not at hall; exact h ⟨hall, hci⟩
            obtain ⟨l₀, hl1, hl2⟩ := hex
            exact (Finset.prod_eq_zero (Finset.mem_univ l₀) (by simp [hl1, hl2])).symm
          · exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hci])).symm
      simp_rw [hfac]
      rw [← Fintype.prod_sum (fun l x =>
        if l = i₀ then (if s ≤ x.val then p_i x else 0) else (if x = z0 then p_i x else 0)),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      have hself : (∑ x : Fin (M + 1), if i₀ = i₀ then (if s ≤ x.val then p_i x else 0)
          else (if x = z0 then p_i x else 0)) = v s := by
        simp only [↓reduceIte, hsum_ge s, hsM]
      have hrest : (∏ l ∈ Finset.univ.erase i₀, ∑ x : Fin (M + 1),
          if l = i₀ then (if s ≤ x.val then p_i x else 0) else (if x = z0 then p_i x else 0)) =
          (1 - v 1) ^ (d - 1) := by
        have ht : ∀ l ∈ Finset.univ.erase i₀, (∑ x : Fin (M + 1),
            if l = i₀ then (if s ≤ x.val then p_i x else 0) else (if x = z0 then p_i x else 0)) =
            1 - v 1 := fun l hl => by
          simp only [(Finset.mem_erase.mp hl).1, ↓reduceIte, Finset.sum_ite_eq',
            Finset.mem_univ, hp0]
        rw [Finset.prod_congr rfl ht, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [hself, hrest, mul_comm]
    have hexp2 : ∀ i₀ j₀ : Fin d, i₀ < j₀ →
        (∑ idx : Fin d → Fin (M + 1), (∏ l : Fin d, p_i (idx l)) * ind2 i₀ j₀ idx) ≤ Q2 := by
      intro i₀ j₀ hij
      have hne : i₀ ≠ j₀ := ne_of_lt hij
      have hle_pt : ∀ idx : Fin d → Fin (M + 1), (∏ l : Fin d, p_i (idx l)) * ind2 i₀ j₀ idx ≤
          (∏ l : Fin d, p_i (idx l)) *
            (if 1 ≤ (idx i₀).val ∧ 1 ≤ (idx j₀).val ∧ s ≤ (idx i₀).val + (idx j₀).val
              then (1 : ℝ) else 0) := fun idx => by
        refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun l _ => hp_nn (idx l))
        dsimp [ind2]; split_ifs with h1 h2
        · exact le_rfl
        · exact absurd h1.2.2 h2
        · norm_num
        · exact le_rfl
      have hsum_le : (∑ idx : Fin d → Fin (M + 1), (∏ l : Fin d, p_i (idx l)) * ind2 i₀ j₀ idx) ≤
          ∑ idx : Fin d → Fin (M + 1), (∏ l : Fin d, p_i (idx l)) *
            (if 1 ≤ (idx i₀).val ∧ 1 ≤ (idx j₀).val ∧ s ≤ (idx i₀).val + (idx j₀).val
              then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun idx _ => hle_pt idx
      -- Marginalize out the other `d - 2` coordinates (each sums to `hp_sum = 1`)!
      let Srest : Finset (Fin d) := (Finset.univ.erase i₀).erase j₀
      have hmarg : (∑ idx : Fin d → Fin (M + 1), (∏ l : Fin d, p_i (idx l)) *
            (if 1 ≤ (idx i₀).val ∧ 1 ≤ (idx j₀).val ∧ s ≤ (idx i₀).val + (idx j₀).val
              then (1 : ℝ) else 0)) = Q2 := by
        have hsplit : ∀ idx : Fin d → Fin (M + 1),
            (∏ l : Fin d, p_i (idx l)) *
              (if 1 ≤ (idx i₀).val ∧ 1 ≤ (idx j₀).val ∧ s ≤ (idx i₀).val + (idx j₀).val
                then (1 : ℝ) else 0) =
            (if 1 ≤ (idx i₀).val ∧ 1 ≤ (idx j₀).val ∧ s ≤ (idx i₀).val + (idx j₀).val
              then p_i (idx i₀) * p_i (idx j₀) else 0) * (∏ l ∈ Srest, p_i (idx l)) := fun idx => by
          have hp : ∏ l : Fin d, p_i (idx l) =
              (p_i (idx i₀) * p_i (idx j₀)) * ∏ l ∈ Srest, p_i (idx l) := by
            dsimp [Srest]
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
              ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₀⟩)]
            ring
          rw [hp]; split_ifs <;> ring
        simp_rw [hsplit]
        have hsum_xy : (∑ idx : Fin d → Fin (M + 1),
              (if 1 ≤ (idx i₀).val ∧ 1 ≤ (idx j₀).val ∧ s ≤ (idx i₀).val + (idx j₀).val
                then p_i (idx i₀) * p_i (idx j₀) else 0) * (∏ l ∈ Srest, p_i (idx l))) =
            ∑ x : Fin (M + 1), ∑ y : Fin (M + 1),
              (if 1 ≤ x.val ∧ 1 ≤ y.val ∧ s ≤ x.val + y.val then p_i x * p_i y else 0) *
              (∑ idx : Fin d → Fin (M + 1),
                if idx i₀ = x ∧ idx j₀ = y then ∏ l ∈ Srest, p_i (idx l) else 0) := by
          simp_rw [Finset.mul_sum]
          have hcomm : (∑ x : Fin (M + 1), ∑ y : Fin (M + 1), ∑ idx : Fin d → Fin (M + 1),
                (if 1 ≤ x.val ∧ 1 ≤ y.val ∧ s ≤ x.val + y.val then p_i x * p_i y else 0) *
                (if idx i₀ = x ∧ idx j₀ = y then ∏ l ∈ Srest, p_i (idx l) else 0)) =
              ∑ idx : Fin d → Fin (M + 1), ∑ x : Fin (M + 1), ∑ y : Fin (M + 1),
                (if 1 ≤ x.val ∧ 1 ≤ y.val ∧ s ≤ x.val + y.val then p_i x * p_i y else 0) *
                (if idx i₀ = x ∧ idx j₀ = y then ∏ l ∈ Srest, p_i (idx l) else 0) := by
            have h1 : ∀ x : Fin (M + 1), (∑ y : Fin (M + 1), ∑ idx : Fin d → Fin (M + 1),
                  (if 1 ≤ x.val ∧ 1 ≤ y.val ∧ s ≤ x.val + y.val then p_i x * p_i y else 0) *
                  (if idx i₀ = x ∧ idx j₀ = y then ∏ l ∈ Srest, p_i (idx l) else 0)) =
                ∑ idx : Fin d → Fin (M + 1), ∑ y : Fin (M + 1),
                  (if 1 ≤ x.val ∧ 1 ≤ y.val ∧ s ≤ x.val + y.val then p_i x * p_i y else 0) *
                  (if idx i₀ = x ∧ idx j₀ = y then ∏ l ∈ Srest, p_i (idx l) else 0) :=
              fun _ => Finset.sum_comm
            simp_rw [h1]; exact Finset.sum_comm
          rw [hcomm]
          refine Finset.sum_congr rfl fun idx _ => ?_
          rw [Finset.sum_eq_single (idx i₀)]
          · rw [Finset.sum_eq_single (idx j₀)]
            · simp
            · intro y _ hy; simp [Ne.symm hy]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hinner_one : ∀ x y : Fin (M + 1),
            (∑ idx : Fin d → Fin (M + 1),
              if idx i₀ = x ∧ idx j₀ = y then ∏ l ∈ Srest, p_i (idx l) else 0) = 1 := by
          intro x y
          have hfac : ∀ idx : Fin d → Fin (M + 1),
              (if idx i₀ = x ∧ idx j₀ = y then ∏ l ∈ Srest, p_i (idx l) else 0) =
              ∏ l : Fin d, if l = i₀ then (if idx l = x then (1 : ℝ) else 0)
                else if l = j₀ then (if idx l = y then (1 : ℝ) else 0)
                else p_i (idx l) := by
            intro idx
            by_cases hxy : idx i₀ = x ∧ idx j₀ = y
            · rw [ite_eq_left_iff.mpr fun hn => absurd hxy hn,
                ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
                ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₀⟩)]
              simp only [hxy.1, hxy.2, hne.symm, ↓reduceIte, one_mul]
              refine Finset.prod_congr rfl fun l hl => ?_
              have h2 := (Finset.mem_erase.mp hl).1
              have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
              simp [h1, h2]
            · rw [ite_eq_right_iff.mpr fun hp => absurd hp hxy]
              by_cases hx' : idx i₀ = x
              · have hy' : idx j₀ ≠ y := fun hc => hxy ⟨hx', hc⟩
                exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hne.symm, hy'])).symm
              · exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hx'])).symm
          simp_rw [hfac]
          rw [← Fintype.prod_sum (fun l z => if l = i₀ then (if z = x then (1 : ℝ) else 0)
            else if l = j₀ then (if z = y then (1 : ℝ) else 0) else p_i z)]
          refine Finset.prod_eq_one fun l _ => ?_
          by_cases h1 : l = i₀
          · simp [h1]
          · by_cases h2 : l = j₀
            · simp [h2]
            · simp [h1, h2, hp_sum]
        rw [hsum_xy]; simp_rw [hinner_one, mul_one]; rfl
      linarith
    have hexp3 : ∀ i₀ j₀ k₀ : Fin d,
        (∑ idx : Fin d → Fin (M + 1),
          (∏ l : Fin d, p_i (idx l)) * ind3 i₀ j₀ k₀ idx) ≤ v 1 ^ 3 := by
      intro i₀ j₀ k₀
      by_cases hdist : i₀ ≠ j₀ ∧ i₀ ≠ k₀ ∧ j₀ ≠ k₀
      · have hfac : ∀ idx : Fin d → Fin (M + 1), (∏ l : Fin d, p_i (idx l)) * ind3 i₀ j₀ k₀ idx =
            ∏ l : Fin d, if l = i₀ ∨ l = j₀ ∨ l = k₀ then
              (if 1 ≤ (idx l).val then p_i (idx l) else 0) else p_i (idx l) := by
          intro idx; dsimp [ind3]
          by_cases hpos : 1 ≤ (idx i₀).val ∧ 1 ≤ (idx j₀).val ∧ 1 ≤ (idx k₀).val
          · rw [ite_eq_left_iff.mpr fun hn => absurd ⟨hdist.1, hdist.2.1, hdist.2.2, hpos⟩ hn,
              mul_one]
            refine Finset.prod_congr rfl fun l _ => ?_
            by_cases hl : l = i₀ ∨ l = j₀ ∨ l = k₀
            · rcases hl with rfl | rfl | rfl <;> simp [hpos.1, hpos.2.1, hpos.2.2]
            · simp [hl]
          · have hnot : ¬ (i₀ ≠ j₀ ∧ i₀ ≠ k₀ ∧ j₀ ≠ k₀ ∧
                1 ≤ (idx i₀).val ∧ 1 ≤ (idx j₀).val ∧ 1 ≤ (idx k₀).val) :=
              fun hc => hpos ⟨hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2⟩
            rw [ite_eq_right_iff.mpr fun hp => absurd hp hnot, mul_zero]
            by_cases h1 : 1 ≤ (idx i₀).val
            · by_cases h2 : 1 ≤ (idx j₀).val
              · have h3 : ¬ (1 ≤ (idx k₀).val) := fun hc => hpos ⟨h1, h2, hc⟩
                exact (Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [h3])).symm
              · exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [h2])).symm
            · exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [h1])).symm
        simp_rw [hfac]
        rw [← Fintype.prod_sum (fun l x =>
          if l = i₀ ∨ l = j₀ ∨ l = k₀ then (if 1 ≤ x.val then p_i x else 0) else p_i x)]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hdist.1.symm, Finset.mem_univ j₀⟩),
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr
            ⟨hdist.2.2.symm, Finset.mem_erase.mpr ⟨hdist.2.1.symm, Finset.mem_univ k₀⟩⟩)]
        have hrest : (∏ l ∈ ((Finset.univ.erase i₀).erase j₀).erase k₀, ∑ x : Fin (M + 1),
            if l = i₀ ∨ l = j₀ ∨ l = k₀ then (if 1 ≤ x.val then p_i x else 0) else p_i x) = 1 :=
          Finset.prod_eq_one fun l hl => by
            have h3 := (Finset.mem_erase.mp hl).1
            have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
            have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).2).1
            simp [h1, h2, h3, hp_sum]
        simp only [true_or, or_true, ↓reduceIte, hsum_ge1, hrest, mul_one]
        nlinarith [pow_nonneg hv1_nn 3]
      · have hz : (∑ idx : Fin d → Fin (M + 1),
              (∏ l : Fin d, p_i (idx l)) * ind3 i₀ j₀ k₀ idx) = 0 :=
          Finset.sum_eq_zero fun idx _ => by
            dsimp [ind3]
            have hnot : ¬ (i₀ ≠ j₀ ∧ i₀ ≠ k₀ ∧ j₀ ≠ k₀ ∧
                1 ≤ (idx i₀).val ∧ 1 ≤ (idx j₀).val ∧ 1 ≤ (idx k₀).val) :=
              fun hc => hdist ⟨hc.1, hc.2.1, hc.2.2.1⟩
            simp [hnot]
        rw [hz]; exact pow_nonneg hv1_nn 3
    -- Combine all three sums!
    have hU_le : (∑ idx : Fin d → Fin (M + 1), (∏ l : Fin d, p_i (idx l)) *
          (if s ≤ ∑ l : Fin d, (idx l).val then (1 : ℝ) else 0)) ≤
        (d : ℝ) * (1 - v 1) ^ (d - 1) * v s +
        ((d : ℝ) * ((d : ℝ) - 1) / 2) * Q2 + (d : ℝ) ^ 3 * v 1 ^ 3 := by
      have h1 : (∑ idx : Fin d → Fin (M + 1), (∏ l : Fin d, p_i (idx l)) *
            (if s ≤ ∑ l : Fin d, (idx l).val then (1 : ℝ) else 0)) ≤
          ∑ idx : Fin d → Fin (M + 1), (∏ l : Fin d, p_i (idx l)) *
            (∑ i : Fin d, ind1 i idx + ∑ i : Fin d, ∑ j : Fin d, ind2 i j idx +
              ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ind3 i j k idx) :=
        Finset.sum_le_sum fun idx _ =>
          mul_le_mul_of_nonneg_left (hpt idx) (Finset.prod_nonneg fun l _ => hp_nn (idx l))
      have hS1 : (∑ idx : Fin d → Fin (M + 1),
            (∏ l : Fin d, p_i (idx l)) * ∑ i : Fin d, ind1 i idx) =
          (d : ℝ) * (1 - v 1) ^ (d - 1) * v s := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        simp_rw [hexp1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hS2 : (∑ idx : Fin d → Fin (M + 1),
            (∏ l : Fin d, p_i (idx l)) * ∑ i : Fin d, ∑ j : Fin d, ind2 i j idx) ≤
          ((d : ℝ) * ((d : ℝ) - 1) / 2) * Q2 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        have hin : ∀ i : Fin d, (∑ idx : Fin d → Fin (M + 1), ∑ j : Fin d,
              (∏ l : Fin d, p_i (idx l)) * ind2 i j idx) ≤
            ∑ j : Fin d, (if i < j then (1 : ℝ) else 0) * Q2 := by
          intro i; rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hij : i < j
          · simp [hij, hexp2 i j hij]
          · simp only [hij, ↓reduceIte, zero_mul]
            have hz : (∑ idx : Fin d → Fin (M + 1),
                (∏ l : Fin d, p_i (idx l)) * ind2 i j idx) = 0 :=
              Finset.sum_eq_zero fun idx _ => by simp [ind2, hij]
            linarith
        calc _ ≤ ∑ i : Fin d, ∑ j : Fin d, (if i < j then (1 : ℝ) else 0) * Q2 :=
              Finset.sum_le_sum fun i _ => hin i
          _ = ((d : ℝ) * ((d : ℝ) - 1) / 2) * Q2 := by
              simp_rw [← Finset.sum_mul, sum_fin_lt_pairs_allD d]
      have hS3 : (∑ idx : Fin d → Fin (M + 1),
            (∏ l : Fin d, p_i (idx l)) * ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ind3 i j k idx) ≤
          (d : ℝ) ^ 3 * v 1 ^ 3 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        have hin1 : ∀ i : Fin d, (∑ idx : Fin d → Fin (M + 1), ∑ j : Fin d, ∑ k : Fin d,
              (∏ l : Fin d, p_i (idx l)) * ind3 i j k idx) ≤ (d : ℝ) ^ 2 * v 1 ^ 3 := by
          intro i; rw [Finset.sum_comm]
          have hin2 : ∀ j : Fin d, (∑ idx : Fin d → Fin (M + 1), ∑ k : Fin d,
                (∏ l : Fin d, p_i (idx l)) * ind3 i j k idx) ≤ (d : ℝ) * v 1 ^ 3 := by
            intro j; rw [Finset.sum_comm]
            calc _ ≤ ∑ _k : Fin d, v 1 ^ 3 := Finset.sum_le_sum fun k _ => hexp3 i j k
              _ = (d : ℝ) * v 1 ^ 3 := by simp
          calc _ ≤ ∑ _j : Fin d, (d : ℝ) * v 1 ^ 3 := Finset.sum_le_sum fun j _ => hin2 j
            _ = (d : ℝ) ^ 2 * v 1 ^ 3 := by simp [sq, mul_assoc]
        calc _ ≤ ∑ _i : Fin d, (d : ℝ) ^ 2 * v 1 ^ 3 := Finset.sum_le_sum fun i _ => hin1 i
          _ = (d : ℝ) ^ 3 * v 1 ^ 3 := by simp; ring
      have hsp : ∀ idx : Fin d → Fin (M + 1),
          (∏ l : Fin d, p_i (idx l)) * ((∑ i : Fin d, ind1 i idx) +
            (∑ i : Fin d, ∑ j : Fin d, ind2 i j idx) +
            (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ind3 i j k idx)) =
          (∏ l : Fin d, p_i (idx l)) * (∑ i : Fin d, ind1 i idx) +
          (∏ l : Fin d, p_i (idx l)) * (∑ i : Fin d, ∑ j : Fin d, ind2 i j idx) +
          (∏ l : Fin d, p_i (idx l)) * (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ind3 i j k idx) :=
        fun _ => by ring
      simp_rw [hsp, Finset.sum_add_distrib] at h1
      linarith only [h1, hS1, hS2, hS3]
    -- Apply `one_sub_pow_le_quad_allD` to `(1 - v 1)^(d - 1)` and cancel `-d(d - 1) v 1 v s`!
    have hq := one_sub_pow_le_quad_allD hv1_nn hv1_le1 (d - 1)
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hq
    have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h1_le : (d : ℝ) * (1 - v 1) ^ (d - 1) * v s ≤
        (d : ℝ) * v s - (d : ℝ) * ((d : ℝ) - 1) * v 1 * v s + (d : ℝ) ^ 3 * v 1 ^ 3 := by
      have hm1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hq (by linarith : (0 : ℝ) ≤ (d : ℝ))) hvs_nn
      have hcub : (d : ℝ) * (((d : ℝ) - 1) * ((d : ℝ) - 1 - 1) / 2) * v 1 ^ 2 * v s ≤
          (d : ℝ) ^ 3 * v 1 ^ 3 := by
        have hc1 : (d : ℝ) * (((d : ℝ) - 1) * ((d : ℝ) - 1 - 1) / 2) ≤ (d : ℝ) ^ 3 := by
          nlinarith [sq_nonneg (d : ℝ)]
        have hc2 : v 1 ^ 2 * v s ≤ v 1 ^ 3 := by
          calc v 1 ^ 2 * v s ≤ v 1 ^ 2 * v 1 := mul_le_mul_of_nonneg_left hvs_le1 (sq_nonneg _)
            _ = v 1 ^ 3 := by ring
        have hrew : (d : ℝ) * (((d : ℝ) - 1) * ((d : ℝ) - 1 - 1) / 2) * v 1 ^ 2 * v s =
            ((d : ℝ) * (((d : ℝ) - 1) * ((d : ℝ) - 1 - 1) / 2)) * (v 1 ^ 2 * v s) := by ring
        rw [hrew]
        exact mul_le_mul hc1 hc2 (mul_nonneg (sq_nonneg _) hvs_nn) (by positivity)
      linarith only [hm1, hcub,
        show (d : ℝ) * (1 - ((d : ℝ) - 1) * v 1 +
            ((d : ℝ) - 1) * ((d : ℝ) - 1 - 1) / 2 * v 1 ^ 2) * v s =
          (d : ℝ) * v s - (d : ℝ) * ((d : ℝ) - 1) * v 1 * v s +
            (d : ℝ) * (((d : ℝ) - 1) * ((d : ℝ) - 1 - 1) / 2) * v 1 ^ 2 * v s by ring]
    have hV0_cub : v 1 ^ 3 ≤ V 0 ^ 3 := pow_le_pow_left₀ hv1_nn hv1_le_V0 3
    have hC2_nn : 0 ≤ (d : ℝ) * ((d : ℝ) - 1) / 2 := by nlinarith
    have hmul_Q := mul_le_mul_of_nonneg_left hQ2_bound hC2_nn
    have hvs_eq : v s = V ((s : ℝ) * h) := hv_eq s hs1 hsM
    unfold contConvTailD
    rw [hvs_eq] at h1_le hU_le hmul_Q
    nlinarith only [hU_le, h1_le, hmul_Q, hV0_cub,
      show (0 : ℝ) ≤ (d : ℝ) ^ 3 by positivity,
      show (d : ℝ) * V ((s : ℝ) * h) - (d : ℝ) * ((d : ℝ) - 1) * v 1 * V ((s : ℝ) * h) +
          ((d : ℝ) * ((d : ℝ) - 1) / 2) * Q2 =
        (d : ℝ) * V ((s : ℝ) * h) +
          ((d : ℝ) * ((d : ℝ) - 1) / 2) * (Q2 - 2 * v 1 * V ((s : ℝ) * h)) by ring,
      show (d : ℝ) * V ((s : ℝ) * h) + ((d : ℝ) * ((d : ℝ) - 1) / 2) *
          (-V 0 * V ((s : ℝ) * h) +
            ∫ u in (0 : ℝ)..((s : ℝ) * h), V ((s : ℝ) * h - u) * (-V' u)) =
        ((d : ℝ) - ((d : ℝ) * ((d : ℝ) - 1) / 2) * V 0) * V ((s : ℝ) * h) +
          ((d : ℝ) * ((d : ℝ) - 1) / 2) *
            ∫ u in (0 : ℝ)..((s : ℝ) * h), V ((s : ℝ) * h - u) * (-V' u) by ring]
  · -- **Case 2 (`M < s`):** Every valid tuple has `≥ 2` nonzero coordinates!
    intro hMs
    have hpt2 : ∀ idx : Fin d → Fin (M + 1),
        (if s ≤ ∑ l : Fin d, (idx l).val then (1 : ℝ) else 0) ≤
          ∑ i : Fin d, ∑ j : Fin d,
            if i < j ∧ 1 ≤ (idx i).val ∧ 1 ≤ (idx j).val then (1 : ℝ) else 0 := by
      intro idx
      by_cases hsum : s ≤ ∑ l : Fin d, (idx l).val
      · simp only [hsum, ↓reduceIte]
        let S := Finset.univ.filter (fun l : Fin d => 1 ≤ (idx l).val)
        have hcard2 : 2 ≤ S.card := by
          by_contra hlt
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : S.card ≤ 1) with h0 | h1
          · have hall0 : ∀ l : Fin d, (idx l).val = 0 := fun l => by
              by_contra hne
              have hm : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ l, by omega⟩
              have : 0 < S.card := Finset.card_pos.mpr ⟨l, hm⟩
              omega
            simp [hall0] at hsum; omega
          · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
            have hsum_eq : ∑ l : Fin d, (idx l).val = (idx i₀).val := by
              rw [Finset.sum_eq_single i₀]
              · intro l _ hne
                by_contra hne0
                have hm : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ l, by omega⟩
                rw [hi₀, Finset.mem_singleton] at hm; exact hne hm
              · intro h; exact absurd (Finset.mem_univ _) h
            have hleM : (idx i₀).val ≤ M := by omega
            omega
        obtain ⟨a₀, ha₀, b₀, hb₀, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
        wlog hlt : a₀ < b₀ generalizing a₀ b₀
        · exact this b₀ hb₀ a₀ ha₀ hab.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
        have ha1 : 1 ≤ (idx a₀).val := (Finset.mem_filter.mp ha₀).2
        have hb1 : 1 ≤ (idx b₀).val := (Finset.mem_filter.mp hb₀).2
        have h1 := Finset.single_le_sum
          (f := fun j => if a₀ < j ∧ 1 ≤ (idx a₀).val ∧ 1 ≤ (idx j).val then (1 : ℝ) else 0)
          (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ b₀)
        have h2 := Finset.single_le_sum
          (f := fun i => ∑ j : Fin d,
            if i < j ∧ 1 ≤ (idx i).val ∧ 1 ≤ (idx j).val then (1 : ℝ) else 0)
          (fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ a₀)
        have hval : (if a₀ < b₀ ∧ 1 ≤ (idx a₀).val ∧ 1 ≤ (idx b₀).val then (1 : ℝ) else 0) = 1 := by
          simp [hlt, ha1, hb1]
        rw [hval] at h1
        linarith only [h1, h2]
      · simp only [hsum, ↓reduceIte]
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
          split_ifs <;> norm_num
    have hsum_le : (∑ idx : Fin d → Fin (M + 1), (∏ l : Fin d, p_i (idx l)) *
          (if s ≤ ∑ l : Fin d, (idx l).val then (1 : ℝ) else 0)) ≤
        ∑ idx : Fin d → Fin (M + 1), (∏ l : Fin d, p_i (idx l)) *
          ∑ i : Fin d, ∑ j : Fin d,
            if i < j ∧ 1 ≤ (idx i).val ∧ 1 ≤ (idx j).val then (1 : ℝ) else 0 :=
      Finset.sum_le_sum fun idx _ =>
        mul_le_mul_of_nonneg_left (hpt2 idx) (Finset.prod_nonneg fun l _ => hp_nn (idx l))
    simp_rw [Finset.mul_sum] at hsum_le
    rw [Finset.sum_comm] at hsum_le
    have hinner : ∀ i : Fin d,
        (∑ idx : Fin d → Fin (M + 1), ∑ j : Fin d, (∏ l : Fin d, p_i (idx l)) *
          (if i < j ∧ 1 ≤ (idx i).val ∧ 1 ≤ (idx j).val then (1 : ℝ) else 0)) =
        ∑ j : Fin d, (if i < j then (1 : ℝ) else 0) * v 1 ^ 2 := by
      intro i; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i < j
      · simp only [hij, true_and, ↓reduceIte, one_mul]
        exact hexp_pair1 i j (ne_of_lt hij)
      · simp only [hij, false_and, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero]
    simp_rw [hinner, ← Finset.sum_mul, sum_fin_lt_pairs_allD d] at hsum_le
    exact hsum_le

set_option maxHeartbeats 600000 in
-- Discrete Abel summation over s ∈ [0, d*M] splitting into bulk (s ≤ M) and tail (s > M).
/-- **All-`d` Region 3 Continuous-Convolution Hockey-Stick Upper Bound (`d ≥ 2`):**
Zero-`O(h)`-error bound bridging discrete `prodChanD d` convolution to `contConvTailD d`. -/
lemma hockeyStick_edgeStep_prodD_le_cont {d M : ℕ} (hd : 2 ≤ d) {h p q : ℝ} (hh : 0 < h)
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hMh : (M : ℝ) * h = Real.log ((1 - p) / q))
    {V V' : ℝ → ℝ} (hV_cont : Continuous V) (hV'_cont : Continuous V')
    (hV_deriv : ∀ u, HasDerivAt V (V' u) u)
    (hV0_dm1 : ((d : ℝ) - 1) * V 0 ≤ 1)
    (hV_anti : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ (M : ℝ) * h → V b ≤ V a)
    (hV'_np : ∀ u ∈ Set.Icc (0 : ℝ) ((M : ℝ) * h), V' u ≤ 0)
    {v : ℕ → ℝ} (hv : IsGridTail M v)
    (hv_eq : ∀ j : ℕ, 1 ≤ j → j ≤ M → v j = V ((j : ℝ) * h))
    (k : ℕ) (hk : k < M) :
    let hp1 : p ≤ 1 := by linarith
    let hq1 : q ≤ 1 := by linarith
    let c_max : ℝ := (M : ℝ) * h
    let t : ℝ := (k : ℝ) * h
    let a : ℝ := edgeInvLLR p q t
    let c := gridUpperChan M h hh v hv
    let e := edgeStep (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 (prodChanD d c)
    (c_max ≤ a → hockeyStick e (Real.exp t) ≤
      ((1 - p) - q * Real.exp t) * ((d : ℝ) * ((d : ℝ) - 1) / 2) * v 1 ^ 2) ∧
    (a < c_max → hockeyStick e (Real.exp t) ≤
      ((1 - p) - q * Real.exp t) *
        (∫ z in a..c_max, Real.exp (a - z) * (contConvTailD d V V' z + 2 * (d : ℝ) ^ 3 * V 0 ^ 3)) +
      Real.exp (t - c_max) * ((d : ℝ) * ((d : ℝ) - 1) / 2) * v 1 ^ 2) := by
  dsimp only
  set c_max : ℝ := (M : ℝ) * h
  set t : ℝ := (k : ℝ) * h
  set a : ℝ := edgeInvLLR p q t
  obtain ⟨_, hstep⟩ := hockeyStick_edgeStep_prodD_eq (d := d) hh hp0 hq0 hpq hMh hv
  obtain ⟨hden_pos, ha0, hea, hhs_eq⟩ := hstep k hk
  let p_i : Fin (M + 1) → ℝ := fun i => v i.val - v (i.val + 1)
  let U_disc : ℕ → ℝ := fun s => ∑ idx : Fin d → Fin (M + 1),
    (∏ l : Fin d, p_i (idx l)) * (if s ≤ ∑ l : Fin d, (idx l).val then (1 : ℝ) else 0)
  let w : ℕ → ℝ := fun s => max 0 (1 - Real.exp (a - (s : ℝ) * h))
  have hw0 : w 0 = 0 := by
    dsimp [w]; refine max_eq_left ?_
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    have : 1 ≤ Real.exp a := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr ha0
    linarith
  have hw_le1 : ∀ s : ℕ, w s ≤ 1 := fun s =>
    max_le zero_le_one (by linarith [Real.exp_pos (a - (s : ℝ) * h)])
  have hw_mono : ∀ s : ℕ, w s ≤ w (s + 1) := fun s =>
    max_le_max le_rfl (by
      have := Real.exp_le_exp.mpr (show a - ((s + 1 : ℕ) : ℝ) * h ≤ a - (s : ℝ) * h by
        push_cast; nlinarith)
      linarith)
  -- Rewrite `∑ (∏ p_i) w (∑ idx l) = ∑_{s < d*M} (w (s+1) - w s) * U_disc (s+1)`.
  have hS_abel : (∑ idx : Fin d → Fin (M + 1), (∏ l : Fin d, p_i (idx l)) *
        max 0 (1 - Real.exp (a - ((∑ l : Fin d, (idx l).val : ℕ) : ℝ) * h))) =
      ∑ s ∈ Finset.range (d * M), (w (s + 1) - w s) * U_disc (s + 1) := by
    have htele : ∀ n : ℕ, n ≤ d * M →
        w n = ∑ s ∈ Finset.range (d * M), if s + 1 ≤ n then w (s + 1) - w s else 0 := by
      intro n hn
      have hfilt : (Finset.range (d * M)).filter (fun s => s + 1 ≤ n) = Finset.range n := by
        ext s; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [← Finset.sum_filter, hfilt]
      have hneg : (∑ s ∈ Finset.range n, (w (s + 1) - w s)) =
          -(∑ s ∈ Finset.range n, (w s - w (s + 1))) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun s _ => by ring
      rw [hneg, sum_range_telesc_allD w n, hw0]; ring
    have hsum_le_dM : ∀ idx : Fin d → Fin (M + 1), ∑ l : Fin d, (idx l).val ≤ d * M := fun idx => by
      calc ∑ l : Fin d, (idx l).val ≤ ∑ _l : Fin d, M := Finset.sum_le_sum fun l _ => by omega
        _ = d * M := by simp
    have hrew : (∑ idx : Fin d → Fin (M + 1), (∏ l : Fin d, p_i (idx l)) *
          w (∑ l : Fin d, (idx l).val)) =
        ∑ idx : Fin d → Fin (M + 1), ∑ s ∈ Finset.range (d * M),
          (∏ l : Fin d, p_i (idx l)) *
            (if s + 1 ≤ ∑ l : Fin d, (idx l).val then w (s + 1) - w s else 0) := by
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [htele _ (hsum_le_dM idx), Finset.mul_sum]
    change (∑ idx : Fin d → Fin (M + 1), (∏ l : Fin d, p_i (idx l)) *
        w (∑ l : Fin d, (idx l).val)) = _
    rw [hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp [U_disc]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun idx _ => by split_ifs <;> ring
  have hM_le_dM : M ≤ d * M := Nat.le_mul_of_pos_left M (by omega)
  have hsplit_dM : (∑ s ∈ Finset.range (d * M), (w (s + 1) - w s) * U_disc (s + 1)) =
      (∑ s ∈ Finset.range M, (w (s + 1) - w s) * U_disc (s + 1)) +
      (∑ s ∈ Finset.Ico M (d * M), (w (s + 1) - w s) * U_disc (s + 1)) := by
    have h1 : Finset.range M ∪ Finset.Ico M (d * M) = Finset.range (d * M) := by
      ext s; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have h2 : Disjoint (Finset.range M) (Finset.Ico M (d * M)) := by
      rw [Finset.disjoint_left]; intro s h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [← h1, Finset.sum_union h2]
  -- Bound the tail sum `Ico M (d * M)` by `(w (d * M) - w M) * C(d, 2) * v 1 ^ 2`:
  have htail_le : (∑ s ∈ Finset.Ico M (d * M), (w (s + 1) - w s) * U_disc (s + 1)) ≤
      (1 - w M) * (((d : ℝ) * ((d : ℝ) - 1) / 2) * v 1 ^ 2) := by
    have h1 : (∑ s ∈ Finset.Ico M (d * M), (w (s + 1) - w s) * U_disc (s + 1)) ≤
        ∑ s ∈ Finset.Ico M (d * M),
          (w (s + 1) - w s) * (((d : ℝ) * ((d : ℝ) - 1) / 2) * v 1 ^ 2) := by
      refine Finset.sum_le_sum fun s hs => ?_
      simp only [Finset.mem_Ico] at hs
      have hU := (discrete_conv_tailD_le_cont hd hh hV_cont hV'_cont hV_deriv hV_anti hV'_np
        hv hv_eq (s + 1) (by omega)).2 (by omega)
      exact mul_le_mul_of_nonneg_left hU (by linarith [hw_mono s])
    rw [← Finset.sum_mul] at h1
    have htel : (∑ s ∈ Finset.Ico M (d * M), (w (s + 1) - w s)) = w (d * M) - w M := by
      have hneg : (∑ s ∈ Finset.Ico M (d * M), (w (s + 1) - w s)) =
          -(∑ s ∈ Finset.Ico M (d * M), (w s - w (s + 1))) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun s _ => by ring
      rw [hneg, sum_Ico_telesc_allD w M (d * M) hM_le_dM]; ring
    rw [htel] at h1
    have hC_nn : 0 ≤ ((d : ℝ) * ((d : ℝ) - 1) / 2) * v 1 ^ 2 := by
      have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      exact mul_nonneg (by nlinarith) (sq_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith [hw_le1 (d * M)]) hC_nn)
  constructor
  · -- **Case A (`c_max ≤ a`):** Bulk sum is identically 0 (`w (s + 1) = 0` for `s < M`)!
    intro ha_ge
    have hw_zero : ∀ s : ℕ, s ≤ M → w s = 0 := fun s hsM => by
      dsimp [w]; refine max_eq_left ?_
      have hs_le : (s : ℝ) * h ≤ a := by
        have : (s : ℝ) * h ≤ c_max := mul_le_mul_of_nonneg_right (by exact_mod_cast hsM) hh.le
        linarith
      have : 1 ≤ Real.exp (a - (s : ℝ) * h) := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
      linarith
    have hbulk0 : (∑ s ∈ Finset.range M, (w (s + 1) - w s) * U_disc (s + 1)) = 0 :=
      Finset.sum_eq_zero fun s hs => by
        have hlt := Finset.mem_range.mp hs
        rw [hw_zero (s + 1) (by omega), hw_zero s (by omega)]; ring
    rw [hhs_eq, hS_abel, hsplit_dM, hbulk0, zero_add]
    rw [hw_zero M le_rfl, sub_zero, one_mul] at htail_le
    have := mul_le_mul_of_nonneg_left htail_le hden_pos.le
    linarith [show ((1 - p) - q * Real.exp t) * (((d : ℝ) * ((d : ℝ) - 1) / 2) * v 1 ^ 2) =
      ((1 - p) - q * Real.exp t) * ((d : ℝ) * ((d : ℝ) - 1) / 2) * v 1 ^ 2 by ring]
  · -- **Case B (`a < c_max`):** Bulk integral + exact tail bound `exp (t - c_max)`!
    intro ha_lt
    set k₀ : ℕ := Nat.floor (a / h)
    have hk₀_le : (k₀ : ℝ) * h ≤ a := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ha0 hh.le))
    have hk₀_gt : a < ((k₀ + 1 : ℕ) : ℝ) * h := by
      have := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (a / h)); push_cast; linarith
    have hk₀_ltM : k₀ < M := by
      have : (k₀ : ℝ) * h < (M : ℝ) * h := lt_of_le_of_lt hk₀_le ha_lt
      exact_mod_cast (lt_of_mul_lt_mul_right this hh.le)
    have hw_z : ∀ n : ℕ, n ≤ k₀ → w n = 0 := fun n hn => by
      dsimp [w]; refine max_eq_left ?_
      have : (n : ℝ) * h ≤ a := by
        have hnk : (n : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hn
        nlinarith
      have : 1 ≤ Real.exp (a - (n : ℝ) * h) := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
      linarith
    have hw_p : ∀ n : ℕ, k₀ + 1 ≤ n → w n = 1 - Real.exp (a - (n : ℝ) * h) := fun n hn => by
      dsimp [w]; refine max_eq_right ?_
      have : a ≤ (n : ℝ) * h := by
        have hkn : ((k₀ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      linarith [Real.exp_le_one_iff.mpr (show a - (n : ℝ) * h ≤ 0 by linarith)]
    -- Tail factor `((1 - p) - q * exp t) * (1 - w M) ≤ exp (t - c_max)`!
    have htail_fac : ((1 - p) - q * Real.exp t) * (1 - w M) ≤ Real.exp (t - c_max) := by
      rw [hw_p M (by omega)]
      have h1 : 1 - (1 - Real.exp (a - (M : ℝ) * h)) = Real.exp a * Real.exp (-c_max) := by
        rw [← Real.exp_add]; dsimp [c_max]; ring_nf
      rw [h1, ← mul_assoc, hea, mul_div_cancel₀ _ hden_pos.ne']
      have hnum : (1 - q) * Real.exp t - p ≤ Real.exp t := by
        have : 0 ≤ q * Real.exp t := by positivity
        linarith
      have hmul := mul_le_mul_of_nonneg_right hnum (Real.exp_pos (-c_max)).le
      have hexp_t : Real.exp t * Real.exp (-c_max) = Real.exp (t - c_max) := by
        rw [← Real.exp_add, sub_eq_add_neg]
      linarith only [hmul, hexp_t]
    -- Bulk sum bounded by continuous integral using `contConvTailD_anti`!
    let G : ℝ → ℝ := fun z => contConvTailD d V V' z + 2 * (d : ℝ) ^ 3 * V 0 ^ 3
    have hG_cont : Continuous G :=
      (continuous_contConvTailD d hV_cont hV'_cont).add continuous_const
    have hce : Continuous (fun z : ℝ => Real.exp (a - z)) :=
      Real.continuous_exp.comp (continuous_const.sub continuous_id)
    have hbulk_le : (∑ s ∈ Finset.range M, (w (s + 1) - w s) * U_disc (s + 1)) ≤
        ∫ z in a..c_max, Real.exp (a - z) * G z := by
      have hrestrict : (∑ s ∈ Finset.range M, (w (s + 1) - w s) * U_disc (s + 1)) =
          ∑ j ∈ Finset.Ico k₀ M, (w (j + 1) - w j) * U_disc (j + 1) := by
        have hsub : Finset.Ico k₀ M = (Finset.range M).filter (fun j => k₀ ≤ j) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
        rw [hsub, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : k₀ ≤ j
        · simp [hj]
        · simp [hj, hw_z (j + 1) (by omega), hw_z j (by omega)]
      rw [hrestrict]
      have hint_split : (∫ z in a..c_max, Real.exp (a - z) * G z) =
          ∑ j ∈ Finset.Ico k₀ M,
            ∫ z in (max a ((j : ℝ) * h))..(((j + 1 : ℕ) : ℝ) * h), Real.exp (a - z) * G z := by
        have hind : ∀ N : ℕ, k₀ + 1 ≤ N →
            (∫ z in a..((N : ℝ) * h), Real.exp (a - z) * G z) =
            ∑ j ∈ Finset.Ico k₀ N,
              ∫ z in (max a ((j : ℝ) * h))..(((j + 1 : ℕ) : ℝ) * h), Real.exp (a - z) * G z := by
          intro N hN
          induction N with
          | zero => omega
          | succ N ih =>
              rcases eq_or_lt_of_le hN with hEq | hgt
              · have hNk : N = k₀ := by omega
                subst hNk
                rw [Nat.Ico_succ_singleton, Finset.sum_singleton, max_eq_left hk₀_le]
              · have hN' : k₀ + 1 ≤ N := by omega
                rw [Finset.sum_Ico_succ_top (by omega : k₀ ≤ N), ← ih hN']
                have hle_a : a ≤ (N : ℝ) * h := by
                  have : ((k₀ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN'
                  nlinarith
                rw [max_eq_right hle_a]
                exact (intervalIntegral.integral_add_adjacent_intervals
                  ((hce.mul hG_cont).intervalIntegrable _ _)
                  ((hce.mul hG_cont).intervalIntegrable _ _)).symm
        exact hind M (by omega)
      rw [hint_split]
      refine Finset.sum_le_sum fun j hj => ?_
      simp only [Finset.mem_Ico] at hj
      have hU_j := (discrete_conv_tailD_le_cont hd hh hV_cont hV'_cont hV_deriv hV_anti hV'_np
        hv hv_eq (j + 1) (by omega)).1 (by omega)
      have hw_int : (∫ z in (max a ((j : ℝ) * h))..(((j + 1 : ℕ) : ℝ) * h), Real.exp (a - z)) =
          w (j + 1) - w j := by
        have hderiv : ∀ x ∈ Set.uIcc (max a ((j : ℝ) * h)) (((j + 1 : ℕ) : ℝ) * h),
            HasDerivAt (fun u : ℝ => -Real.exp (a - u)) (Real.exp (a - x)) x := fun x _ =>
          (((hasDerivAt_const x a).sub (hasDerivAt_id' x)).exp.neg).congr_deriv
            (by simp only [Pi.sub_apply]; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hce.intervalIntegrable _ _),
          hw_p (j + 1) (by omega)]
        rcases eq_or_lt_of_le hj.1 with rfl | hgt
        · rw [hw_z k₀ le_rfl, max_eq_left hk₀_le, sub_self, Real.exp_zero]; ring
        · have hle : a ≤ (j : ℝ) * h := by
            have : ((k₀ + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show k₀ + 1 ≤ j by omega)
            nlinarith
          rw [hw_p j (by omega), max_eq_right hle]; ring
      have hstep1 : (w (j + 1) - w j) * U_disc (j + 1) ≤
          (w (j + 1) - w j) * G (((j + 1 : ℕ) : ℝ) * h) :=
        mul_le_mul_of_nonneg_left hU_j (by linarith [hw_mono j])
      have hrew : (w (j + 1) - w j) * G (((j + 1 : ℕ) : ℝ) * h) =
          ∫ z in (max a ((j : ℝ) * h))..(((j + 1 : ℕ) : ℝ) * h),
            Real.exp (a - z) * G (((j + 1 : ℕ) : ℝ) * h) := by
        rw [← hw_int, intervalIntegral.integral_mul_const]
      have hle_end : max a ((j : ℝ) * h) ≤ ((j + 1 : ℕ) : ℝ) * h := by
        refine max_le ?_ (by push_cast; nlinarith)
        have : ((k₀ + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show k₀ + 1 ≤ j + 1 by omega)
        nlinarith
      have hM_ge : ((j + 1 : ℕ) : ℝ) * h ≤ c_max :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show j + 1 ≤ M by omega)) hh.le
      have hstep2 : (∫ z in (max a ((j : ℝ) * h))..(((j + 1 : ℕ) : ℝ) * h),
            Real.exp (a - z) * G (((j + 1 : ℕ) : ℝ) * h)) ≤
          ∫ z in (max a ((j : ℝ) * h))..(((j + 1 : ℕ) : ℝ) * h), Real.exp (a - z) * G z := by
        refine intervalIntegral.integral_mono_on hle_end
          ((hce.mul continuous_const).intervalIntegrable _ _)
          ((hce.mul hG_cont).intervalIntegrable _ _) fun z hz => ?_
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hanti := contConvTailD_anti hd hV_cont hV'_cont hV_deriv hV0_dm1 hV_anti hV'_np
          (le_trans (le_trans ha0 (le_max_left _ _)) hz.1) hz.2 hM_ge
        dsimp [G]; linarith
      linarith
    rw [hhs_eq, hS_abel, hsplit_dM, mul_add]
    have hm1 := mul_le_mul_of_nonneg_left hbulk_le hden_pos.le
    have hm2 := mul_le_mul_of_nonneg_left htail_le hden_pos.le
    have hC_nn : 0 ≤ ((d : ℝ) * ((d : ℝ) - 1) / 2) * v 1 ^ 2 := by
      have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      exact mul_nonneg (by nlinarith) (sq_nonneg _)
    have hm3 := mul_le_mul_of_nonneg_right htail_fac hC_nn
    linarith only [hm1, hm2, hm3,
      show ((1 - p) - q * Real.exp t) *
          ((1 - w M) * (((d : ℝ) * ((d : ℝ) - 1) / 2) * v 1 ^ 2)) =
        (((1 - p) - q * Real.exp t) * (1 - w M)) *
          (((d : ℝ) * ((d : ℝ) - 1) / 2) * v 1 ^ 2) by ring,
      show Real.exp (t - c_max) * (((d : ℝ) * ((d : ℝ) - 1) / 2) * v 1 ^ 2) =
        Real.exp (t - c_max) * ((d : ℝ) * ((d : ℝ) - 1) / 2) * v 1 ^ 2 by ring]

end CataloguedProofsAllD.CuspUpperBesselAllD
