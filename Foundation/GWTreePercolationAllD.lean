/-
Copyright (c) 2026 Root Bit Estimation Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Root Bit Estimation Contributors
-/
import Foundation.DTreeModel

/-!
# Exact Galton–Watson Tree Percolation Dichotomy at `q = 0` (All `d ≥ 2`)

We prove the exact sharp root-bit reconstruction dichotomy along the degenerate boundary axes
`q = 0` and `p = 0` of the asymmetric binary broadcast process on the complete `d`-ary tree,
simultaneously for **every branching degree `d ≥ 2`**, importing ONLY `DTreeModel` and standard
`Mathlib` (zero `sorry`, zero `native_decide`, standard axioms only).

## Main Results
1. **Exact All-Ones Identity & PGF Recursion (`tvDistD_at_q_zero`, `tvDistD_at_q_zero_succ`):**
   At `q = 0`, the root-`1` leaf distribution is the deterministic Dirac mass on the all-`1`s
   tree `DTree.allOnes d n`, so total variation equals the exact Galton–Watson survival
   probability of `0`-descendants:
   `tvDistD d p 0 n = 1 - extProbD d p n`, obeying
   `tvDistD d p 0 (n + 1) = 1 - (1 - (1 - p) * tvDistD d p 0 n) ^ d`.
2. **Supercritical Regime (`0 ≤ p < 1 - 1 / d`):**
   Via the elementary quadratic binomial upper bound `(1 - x)^d ≤ 1 - d x + (d(d-1)/2) x^2`,
   we establish the explicit positive invariant floor
   `gwSurvivalFloor d p := min 1 (2 (d(1 - p) - 1) / (d (d - 1) (1 - p)^2)) ≤ tvDistD d p 0 n`
   for all `n` (`tvDistD_at_q_zero_ge_floor`), proving `EstimableD d p 0`
   (`estimableD_at_q_zero_of_lt`). At `d = 2`, this floor equals the exact stationary survival
   probability `(1 - 2 p) / (1 - p)^2`.
3. **Critical & Subcritical Regime (`d |1 - p - q| ≤ 1`, including `q = 0, p ≥ 1 - 1 / d`):**
   Via the exact elementary inductive inequality
   `(1 - x)^d (1 + ((d - 1)/2) x) ≥ 1 - ((d + 1)/2) x` (valid for all `d ≥ 1` and `x ∈ [0, 1]`),
   the 1-bit `d`-ary Galton–Watson coupling from `DTreeModel.tvDistD_succ_le_gw` yields the
   explicit `O(1/n)` critical extinction rate
   `tvDistD d p q n ≤ 1 / (1 + ((d - 1) / (2 d)) * n)` (`tvDistD_le_inv_linear_of_gw_le_one`),
   proving `¬ EstimableD d p q` (`not_estimableD_of_gw_le_one`, `not_estimableD_at_q_zero_of_ge`).
4. **Exact Sharp Dichotomies & Cusp Threshold (`estimableD_at_q_zero_iff`):**
   For every `d ≥ 2` and every `p ∈ [0, 1]`,
   `EstimableD d p 0 ↔ p < 1 - 1 / d`,
   and symmetrically `EstimableD d 0 q ↔ q < 1 - 1 / d`, with exact supremum threshold
   `sSup { p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ EstimableD d p 0 } = 1 - 1 / d`
   (`sSup_estimableD_at_q_zero`).
   Combined with `not_estimableD_of_gw_le_one`, we also obtain the global outer GW bound
   `sSup { p : ℝ | 0 ≤ p ∧ p ≤ 1 - q ∧ EstimableD d p q } ≤ 1 - 1 / d - q` for all `q ≤ 1 - 1 / d`.
-/

namespace RootBitEstimationD

open scoped BigOperators
open RootBitEstimation

/-! ## 1. The All-Ones Tree and Exact Root-1 Distribution at `q = 0` -/

/-- The depth-`n` complete `d`-ary tree with every leaf labeled `1`. -/
def DTree.allOnes (d : ℕ) : (n : ℕ) → DTree d n
  | 0 => .leaf .one
  | n + 1 => .node (fun _ => DTree.allOnes d n)

/-- At `q = 0`, conditioned on root `1`, every edge preserves `1` deterministically, so
`probDTree d p 0 n .one` is the exact indicator of `DTree.allOnes d n`. -/
theorem probDTree_one_at_q_zero (d : ℕ) (p : ℝ) :
    ∀ (n : ℕ) (t : DTree d n),
      probDTree d p 0 n .one t = if t = DTree.allOnes d n then 1 else 0
  | 0, .leaf b => by
      cases b <;> simp [probDTree, DTree.allOnes]
  | n + 1, .node c => by
      simp only [probDTree]
      have hfactor : ∀ i : Fin d,
          childProb p 0 (probDTree d p 0 n .zero) (probDTree d p 0 n .one) .one (c i) =
            if c i = DTree.allOnes d n then 1 else 0 := by
        intro i
        simp only [childProb, zero_mul, sub_zero, one_mul, zero_add]
        exact probDTree_one_at_q_zero d p n (c i)
      simp_rw [hfactor]
      split_ifs with hnode
      · refine Finset.prod_eq_one fun i _ => ?_
        have hi : c i = DTree.allOnes d n := by
          have hc : c = fun _ => DTree.allOnes d n := by
            simpa [DTree.allOnes] using hnode
          exact congrFun hc i
        simp [hi]
      · have hall : ¬ ∀ i : Fin d, c i = DTree.allOnes d n := by
          intro hall
          apply hnode
          change DTree.node c = DTree.node (fun _ => DTree.allOnes d n)
          congr 1
          funext i
          exact hall i
        push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-! ## 2. Exact Galton–Watson Extinction Probability and Total-Variation Identity -/

/-- The Galton–Watson probability generating function `f(s) = (p + (1 - p) s)^d` of
`Binom(d, 1 - p)`. -/
def gwPGF (d : ℕ) (p s : ℝ) : ℝ := (p + (1 - p) * s) ^ d

/-- Exact extinction probability at generation `n`: the probability under root `0` that all
`d^n` leaves at depth `n` are `1`. -/
def extProbD (d : ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  probDTree d p 0 n .zero (DTree.allOnes d n)

lemma extProbD_zero (d : ℕ) (p : ℝ) : extProbD d p 0 = 0 := by
  simp [extProbD, DTree.allOnes, probDTree]

lemma extProbD_succ (d : ℕ) (p : ℝ) (n : ℕ) :
    extProbD d p (n + 1) = gwPGF d p (extProbD d p n) := by
  unfold extProbD gwPGF
  change ∏ _i : Fin d, childProb p 0 (probDTree d p 0 n .zero) (probDTree d p 0 n .one) .zero
      (DTree.allOnes d n) = (p + (1 - p) * probDTree d p 0 n .zero (DTree.allOnes d n)) ^ d
  have hfactor : ∀ _i : Fin d,
      childProb p 0 (probDTree d p 0 n .zero) (probDTree d p 0 n .one) .zero
        (DTree.allOnes d n) = p + (1 - p) * probDTree d p 0 n .zero (DTree.allOnes d n) := by
    intro _
    simp only [childProb, probDTree_one_at_q_zero, ↓reduceIte, mul_one]
    ring
  rw [Finset.prod_congr rfl fun i _ => hfactor i]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Total variation distance is always at most `1`. -/
lemma tvDistD_le_one {d : ℕ} {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) : tvDistD d p q n ≤ 1 := by
  calc tvDistD d p q n ≤ tvDistD d p q 0 := tvDistD_antitone_le hp0 hp1 hq0 hq1 (Nat.zero_le n)
    _ = 1 := tvDistD_zero d p q

/-- Exact total-variation survival identity at `q = 0`:
`tvDistD d p 0 n = 1 - extProbD d p n` for all `d`, `p ∈ [0, 1]`, and `n`. -/
theorem tvDistD_at_q_zero {d : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    tvDistD d p 0 n = 1 - extProbD d p n := by
  unfold tvDistD extProbD
  set t₁ : DTree d n := DTree.allOnes d n
  have hP0 : ∀ t : DTree d n, 0 ≤ probDTree d p 0 n .zero t :=
    probDTree_nonneg hp0 hp1 (le_refl 0) (by norm_num) n .zero
  have hPsum : ∑ t : DTree d n, probDTree d p 0 n .zero t = 1 :=
    sum_probDTree d p 0 n .zero
  have hPt1_le : probDTree d p 0 n .zero t₁ ≤ 1 := by
    rw [← hPsum]
    exact Finset.single_le_sum (fun t _ => hP0 t) (Finset.mem_univ t₁)
  have hsplit :
      ∑ t : DTree d n, |probDTree d p 0 n .zero t - probDTree d p 0 n .one t| =
        |probDTree d p 0 n .zero t₁ - probDTree d p 0 n .one t₁| +
        ∑ t ∈ Finset.univ.erase t₁,
          |probDTree d p 0 n .zero t - probDTree d p 0 n .one t| :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t₁)).symm
  have hterm1 : |probDTree d p 0 n .zero t₁ - probDTree d p 0 n .one t₁| =
      1 - probDTree d p 0 n .zero t₁ := by
    rw [probDTree_one_at_q_zero]
    simp only [t₁, ↓reduceIte]
    rw [abs_of_nonpos (by linarith)]
    ring
  have hrest :
      ∑ t ∈ Finset.univ.erase t₁,
          |probDTree d p 0 n .zero t - probDTree d p 0 n .one t| =
        1 - probDTree d p 0 n .zero t₁ := by
    have hcongr :
        ∑ t ∈ Finset.univ.erase t₁,
            |probDTree d p 0 n .zero t - probDTree d p 0 n .one t| =
          ∑ t ∈ Finset.univ.erase t₁, probDTree d p 0 n .zero t := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have hne : t ≠ t₁ := (Finset.mem_erase.mp ht).1
      rw [probDTree_one_at_q_zero]
      have hq0 : (if t = DTree.allOnes d n then (1 : ℝ) else 0) = 0 := by
        simp [t₁] at hne
        simp [hne]
      rw [hq0, sub_zero, abs_of_nonneg (hP0 t)]
    rw [hcongr]
    have hPsplit : probDTree d p 0 n .zero t₁ +
        ∑ t ∈ Finset.univ.erase t₁, probDTree d p 0 n .zero t = 1 := by
      rw [Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t₁), hPsum]
    linarith
  rw [hsplit, hterm1, hrest]
  ring

/-- Exact survival recursion at `q = 0`:
`tvDistD d p 0 (n + 1) = 1 - (1 - (1 - p) * tvDistD d p 0 n)^d`. -/
theorem tvDistD_at_q_zero_succ {d : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    tvDistD d p 0 (n + 1) = 1 - (1 - (1 - p) * tvDistD d p 0 n) ^ d := by
  rw [tvDistD_at_q_zero hp0 hp1 (n + 1), tvDistD_at_q_zero hp0 hp1 n, extProbD_succ, gwPGF]
  congr 2
  ring

/-! ## 3. Elementary All-`d` Binomial Bounds -/

/-- Bernoulli's inequality: `1 - d x ≤ (1 - x)^d` for all `d : ℕ` and `x ≤ 1`. -/
lemma bernoulli_one_sub {d : ℕ} {x : ℝ} (hx1 : x ≤ 1) :
    1 - (d : ℝ) * x ≤ (1 - x) ^ d := by
  induction d with
  | zero => simp
  | succ k ih =>
      have h1 : (1 - x) * (1 - (k : ℝ) * x) ≤ (1 - x) * (1 - x) ^ k :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      have h2 : (1 - x) ^ (k + 1) = (1 - x) * (1 - x) ^ k := by rw [pow_succ']
      rw [h2, Nat.cast_succ]
      have hkx : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
      nlinarith

/-- Second-order binomial upper bound:
`(1 - x)^d ≤ 1 - d x + (d (d - 1) / 2) x^2` for all `d ≥ 2` and `x ∈ [0, 1]`. -/
lemma pow_one_sub_le_quad {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - x) ^ d ≤ 1 - (d : ℝ) * x + (d : ℝ) * ((d : ℝ) - 1) / 2 * x ^ 2 := by
  induction d, hd using Nat.le_induction with
  | base =>
      norm_num
      ring_nf
      exact le_rfl
  | succ k hk ih =>
      have h1 : (1 - x) * (1 - x) ^ k ≤
          (1 - x) * (1 - (k : ℝ) * x + (k : ℝ) * ((k : ℝ) - 1) / 2 * x ^ 2) :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      have h2 : (1 - x) ^ (k + 1) = (1 - x) * (1 - x) ^ k := by rw [pow_succ']
      rw [h2, Nat.cast_succ]
      have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hcube : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * x ^ 3 := by
        have : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 := by nlinarith
        exact mul_nonneg this (pow_nonneg hx0 3)
      nlinarith

/-- Exact telescoping-cancellation binomial lower bound:
`1 - ((d + 1) / 2) x ≤ (1 - x)^d * (1 + ((d - 1) / 2) x)` for all `d ≥ 1` and `x ∈ [0, 1]`. -/
lemma pow_one_sub_mul_ge {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - ((d : ℝ) + 1) / 2 * x ≤ (1 - x) ^ d * (1 + ((d : ℝ) - 1) / 2 * x) := by
  induction d, hd using Nat.le_induction with
  | base =>
      norm_num
  | succ k _ ih =>
      have hbern : 1 - ((k : ℝ) + 1) * x ≤ (1 - x) ^ (k + 1) := by
        simpa [Nat.cast_succ] using bernoulli_one_sub (d := k + 1) hx1
      have hstep1 : (1 - x) * (1 - ((k : ℝ) + 1) / 2 * x) ≤
          (1 - x) * ((1 - x) ^ k * (1 + ((k : ℝ) - 1) / 2 * x)) :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      have hstep2 : (x / 2) * (1 - ((k : ℝ) + 1) * x) ≤ (x / 2) * (1 - x) ^ (k + 1) :=
        mul_le_mul_of_nonneg_left hbern (by linarith)
      have hpow : (1 - x) ^ (k + 1) = (1 - x) * (1 - x) ^ k := by rw [pow_succ']
      rw [Nat.cast_succ]
      have hid : (1 - x) ^ (k + 1) * (1 + ((k : ℝ) + 1 - 1) / 2 * x) =
          (1 - x) * ((1 - x) ^ k * (1 + ((k : ℝ) - 1) / 2 * x)) +
          (x / 2) * (1 - x) ^ (k + 1) := by
        rw [hpow]; ring
      rw [hid]
      linarith

/-- Rational upper bound on the Galton–Watson survival map:
`1 - (1 - x)^d ≤ d x / (1 + ((d - 1) / 2) x)` for all `d ≥ 1` and `x ∈ [0, 1]`. -/
lemma one_sub_pow_one_sub_le_rat {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - (1 - x) ^ d ≤ (d : ℝ) * x / (1 + ((d : ℝ) - 1) / 2 * x) := by
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hden : 0 < 1 + ((d : ℝ) - 1) / 2 * x := by nlinarith
  rw [le_div_iff₀ hden]
  have hmul := pow_one_sub_mul_ge hd hx0 hx1
  linarith

/-! ## 4. Supercritical Regime (`0 ≤ p < 1 - 1 / d`): Explicit Survival Floor -/

/-- Explicit positive survival floor for supercritical `d`-ary Galton–Watson percolation
(`d ≥ 2`, `0 ≤ p < 1 - 1 / d`). Equals the exact stationary survival probability
`(1 - 2 p) / (1 - p)^2` at `d = 2`, and matches the exact critical linear slope as
`p ↑ 1 - 1 / d` for every `d ≥ 2`. -/
noncomputable def gwSurvivalFloor (d : ℕ) (p : ℝ) : ℝ :=
  min 1 (2 * ((d : ℝ) * (1 - p) - 1) / ((d : ℝ) * ((d : ℝ) - 1) * (1 - p) ^ 2))

lemma gwSurvivalFloor_le_one (d : ℕ) (p : ℝ) : gwSurvivalFloor d p ≤ 1 :=
  min_le_left _ _

lemma gwSurvivalFloor_pos {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : p < 1 - 1 / (d : ℝ)) :
    0 < gwSurvivalFloor d p := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have h1mp_pos : 0 < 1 - p := by
    have : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr hd_pos
    linarith
  have hmu : 1 < (d : ℝ) * (1 - p) := by
    have hlt : 1 / (d : ℝ) < 1 - p := by linarith
    have hmul := mul_lt_mul_of_pos_left hlt hd_pos
    rwa [mul_one_div_cancel (ne_of_gt hd_pos)] at hmul
  unfold gwSurvivalFloor
  refine lt_min zero_lt_one ?_
  exact div_pos (by linarith) (by positivity)

/-- At `d = 2`, `gwSurvivalFloor 2 p` simplifies to the exact stationary survival probability
`(1 - 2 p) / (1 - p)^2`. -/
lemma gwSurvivalFloor_d2 {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1 / 2) :
    gwSurvivalFloor 2 p = (1 - 2 * p) / (1 - p) ^ 2 := by
  unfold gwSurvivalFloor
  have h1mp : 0 < 1 - p := by linarith
  have heq : 2 * ((2 : ℝ) * (1 - p) - 1) / ((2 : ℝ) * ((2 : ℝ) - 1) * (1 - p) ^ 2) =
      (1 - 2 * p) / (1 - p) ^ 2 := by
    field_simp
    ring
  rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, heq]
  apply min_eq_right
  rw [div_le_one (sq_pos_of_pos h1mp)]
  nlinarith

/-- Uniform positive survival lower bound for every generation `n` in the supercritical regime
`0 ≤ p < 1 - 1 / d` (`d ≥ 2`). -/
theorem tvDistD_at_q_zero_ge_floor {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < 1 - 1 / (d : ℝ)) (n : ℕ) :
    gwSurvivalFloor d p ≤ tvDistD d p 0 n := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hp1 : p ≤ 1 := by
    have : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr hd_pos
    linarith
  have h1mp_pos : 0 < 1 - p := by
    have : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr hd_pos
    linarith
  set s₀ : ℝ := gwSurvivalFloor d p
  have hs₀_pos : 0 < s₀ := gwSurvivalFloor_pos hd hp
  have hs₀_le1 : s₀ ≤ 1 := gwSurvivalFloor_le_one d p
  have hs₀_le_frac :
      s₀ ≤ 2 * ((d : ℝ) * (1 - p) - 1) / ((d : ℝ) * ((d : ℝ) - 1) * (1 - p) ^ 2) :=
    min_le_right _ _
  have hfix : s₀ ≤ 1 - (1 - (1 - p) * s₀) ^ d := by
    have hx0 : 0 ≤ (1 - p) * s₀ := by nlinarith
    have hx1 : (1 - p) * s₀ ≤ 1 := by nlinarith
    have hquad := pow_one_sub_le_quad hd hx0 hx1
    have hden_pos : 0 < (d : ℝ) * ((d : ℝ) - 1) * (1 - p) ^ 2 := by positivity
    have hlin : (d : ℝ) * ((d : ℝ) - 1) * (1 - p) ^ 2 * s₀ ≤ 2 * ((d : ℝ) * (1 - p) - 1) := by
      have h := (le_div_iff₀ hden_pos).mp hs₀_le_frac
      linarith
    have hsub : s₀ ≤ (d : ℝ) * ((1 - p) * s₀) -
        (d : ℝ) * ((d : ℝ) - 1) / 2 * ((1 - p) * s₀) ^ 2 := by
      have hfactor : (d : ℝ) * ((1 - p) * s₀) -
          (d : ℝ) * ((d : ℝ) - 1) / 2 * ((1 - p) * s₀) ^ 2 - s₀ =
          (s₀ / 2) * (2 * ((d : ℝ) * (1 - p) - 1) -
            (d : ℝ) * ((d : ℝ) - 1) * (1 - p) ^ 2 * s₀) := by ring
      have hnn : 0 ≤ (s₀ / 2) * (2 * ((d : ℝ) * (1 - p) - 1) -
          (d : ℝ) * ((d : ℝ) - 1) * (1 - p) ^ 2 * s₀) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    linarith
  induction n with
  | zero =>
      rw [tvDistD_zero]
      exact hs₀_le1
  | succ k ih =>
      rw [tvDistD_at_q_zero_succ hp0 hp1 k]
      have hsn_le1 : tvDistD d p 0 k ≤ 1 := tvDistD_le_one hp0 hp1 (le_refl 0) (by norm_num) k
      have hbase_nn : 0 ≤ 1 - (1 - p) * tvDistD d p 0 k := by nlinarith
      have hbase_le : 1 - (1 - p) * tvDistD d p 0 k ≤ 1 - (1 - p) * s₀ := by nlinarith
      have hpow_le : (1 - (1 - p) * tvDistD d p 0 k) ^ d ≤ (1 - (1 - p) * s₀) ^ d :=
        pow_le_pow_left₀ hbase_nn hbase_le d
      linarith

/-- Supercritical estimability at `q = 0`: for every `d ≥ 2` and every `0 ≤ p < 1 - 1 / d`,
the root bit is estimable. -/
theorem estimableD_at_q_zero_of_lt {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < 1 - 1 / (d : ℝ)) : EstimableD d p 0 :=
  ⟨gwSurvivalFloor d p, gwSurvivalFloor_pos hd hp, tvDistD_at_q_zero_ge_floor hd hp0 hp⟩

/-! ## 5. Critical & Subcritical Regime (`d |1 - p - q| ≤ 1`): Explicit `O(1/n)` Decay -/

/-- Explicit `O(1/n)` Galton–Watson extinction upper bound for EVERY channel `(p, q)` with
`d |1 - p - q| ≤ 1` (`d ≥ 2`), including the critical point `p = 1 - 1 / d, q = 0` and the
entire outer GW triangle `p + q ≥ 1 - 1 / d`. -/
theorem tvDistD_le_inv_linear_of_gw_le_one {d : ℕ} (hd : 2 ≤ d) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hgw : (d : ℝ) * |1 - p - q| ≤ 1) (n : ℕ) :
    tvDistD d p q n ≤ 1 / (1 + (((d : ℝ) - 1) / (2 * (d : ℝ))) * (n : ℝ)) := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1 : 1 ≤ d := le_trans (by decide) hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  set c : ℝ := ((d : ℝ) - 1) / (2 * (d : ℝ))
  have hc_pos : 0 < c := div_pos (by linarith) (by linarith)
  induction n with
  | zero =>
      rw [tvDistD_zero]
      simp
  | succ k ih =>
      set s : ℝ := tvDistD d p q k
      have hs0 : 0 ≤ s := tvDistD_nonneg d p q k
      have hs1 : s ≤ 1 := tvDistD_le_one hp0 hp1 hq0 hq1 k
      have hth0 : 0 ≤ |1 - p - q| := abs_nonneg _
      have hth1 : |1 - p - q| ≤ 1 / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos]
        linarith
      set x : ℝ := |1 - p - q| * s
      have hx0 : 0 ≤ x := mul_nonneg hth0 hs0
      have hx_le_sd : x ≤ s / (d : ℝ) := by
        calc |1 - p - q| * s ≤ (1 / (d : ℝ)) * s := mul_le_mul_of_nonneg_right hth1 hs0
          _ = s / (d : ℝ) := by ring
      have hx1 : x ≤ 1 := by
        have hsd : s / (d : ℝ) ≤ 1 := by
          rw [div_le_one hd_pos]; linarith
        exact hx_le_sd.trans hsd
      have hstep1 : tvDistD d p q (k + 1) ≤ (d : ℝ) * x / (1 + ((d : ℝ) - 1) / 2 * x) :=
        (tvDistD_succ_le_gw hp0 hp1 hq0 hq1 k).trans (one_sub_pow_one_sub_le_rat hd1 hx0 hx1)
      have hstep2 : (d : ℝ) * x / (1 + ((d : ℝ) - 1) / 2 * x) ≤ s / (1 + c * s) := by
        have hden1 : 0 < 1 + ((d : ℝ) - 1) / 2 * x := by nlinarith
        have hden2 : 0 < 1 + c * s := by nlinarith
        rw [div_le_div_iff₀ hden1 hden2]
        have hdx_le_s : (d : ℝ) * x ≤ s := by
          have := (le_div_iff₀ hd_pos).mp hx_le_sd
          linarith
        have hcross : (d : ℝ) * x * (c * s) = s * (((d : ℝ) - 1) / 2 * x) := by
          dsimp only [c]
          field_simp [ne_of_gt hd_pos]
        linarith
      set A : ℝ := 1 + c * (k : ℝ)
      have hA_pos : 0 < A := by positivity
      have hstep3 : s / (1 + c * s) ≤ 1 / (A + c) := by
        have hden1 : 0 < 1 + c * s := by nlinarith
        have hden2 : 0 < A + c := by linarith
        rw [div_le_div_iff₀ hden1 hden2]
        have hsA : s * A ≤ 1 := (le_div_iff₀ hA_pos).mp ih
        nlinarith
      have hA_succ : A + c = 1 + c * ((k + 1 : ℕ) : ℝ) := by
        dsimp only [A]; rw [Nat.cast_succ]; ring
      rw [← hA_succ]
      exact (hstep1.trans hstep2).trans hstep3

/-- Global 1-bit `d`-ary Galton–Watson non-estimability theorem: whenever `d |1 - p - q| ≤ 1`
(`d ≥ 2`), the root bit is NOT estimable. -/
theorem not_estimableD_of_gw_le_one {d : ℕ} (hd : 2 ≤ d) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hgw : (d : ℝ) * |1 - p - q| ≤ 1) : ¬ EstimableD d p q := by
  intro ⟨ε, hε, hbound⟩
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set c : ℝ := ((d : ℝ) - 1) / (2 * (d : ℝ))
  have hc_pos : 0 < c := div_pos (by linarith) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (c * ε))
  have hle := tvDistD_le_inv_linear_of_gw_le_one hd hp0 hp1 hq0 hq1 hgw N
  have hεN := hbound N
  have hden_pos : 0 < 1 + c * (N : ℝ) := by positivity
  have h1 : ε * (1 + c * (N : ℝ)) ≤ 1 := (le_div_iff₀ hden_pos).mp (hεN.trans hle)
  have h2 : 1 < c * ε * (N : ℝ) := by
    have := (div_lt_iff₀ (mul_pos hc_pos hε)).mp hN
    linarith
  nlinarith

/-- Explicit `O(1/n)` decay at `q = 0` for all `1 - 1 / d ≤ p ≤ 1` (`d ≥ 2`). -/
theorem tvDistD_at_q_zero_le_inv_linear {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp_lo : 1 - 1 / (d : ℝ) ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    tvDistD d p 0 n ≤ 1 / (1 + (((d : ℝ) - 1) / (2 * (d : ℝ))) * (n : ℝ)) := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hp0 : 0 ≤ p := by
    have hdiv : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one hd_pos]; linarith
    linarith
  have hgw : (d : ℝ) * |1 - p - 0| ≤ 1 := by
    rw [sub_zero, abs_of_nonneg (by linarith)]
    have h1mp : 1 - p ≤ 1 / (d : ℝ) := by linarith
    calc (d : ℝ) * (1 - p) ≤ (d : ℝ) * (1 / (d : ℝ)) := mul_le_mul_of_nonneg_left h1mp hd_pos.le
      _ = 1 := mul_one_div_cancel (ne_of_gt hd_pos)
  exact tvDistD_le_inv_linear_of_gw_le_one hd hp0 hp1 (le_refl 0) (by norm_num) hgw n

/-- Critical and subcritical non-estimability at `q = 0`: for every `d ≥ 2` and every
`1 - 1 / d ≤ p ≤ 1` (including right at the critical point `p = 1 - 1 / d`), the root bit
is NOT estimable. -/
theorem not_estimableD_at_q_zero_of_ge {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp_lo : 1 - 1 / (d : ℝ) ≤ p) (hp1 : p ≤ 1) : ¬ EstimableD d p 0 := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hp0 : 0 ≤ p := by
    have hdiv : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one hd_pos]; linarith
    linarith
  have hgw : (d : ℝ) * |1 - p - 0| ≤ 1 := by
    rw [sub_zero, abs_of_nonneg (by linarith)]
    have h1mp : 1 - p ≤ 1 / (d : ℝ) := by linarith
    calc (d : ℝ) * (1 - p) ≤ (d : ℝ) * (1 / (d : ℝ)) := mul_le_mul_of_nonneg_left h1mp hd_pos.le
      _ = 1 := mul_one_div_cancel (ne_of_gt hd_pos)
  exact not_estimableD_of_gw_le_one hd hp0 hp1 (le_refl 0) (by norm_num) hgw

/-! ## 6. Exact Sharp Dichotomies and Critical Cusp Thresholds (All `d ≥ 2`) -/

/-- **Main Dichotomy at `q = 0` (All `d ≥ 2`):**
For every `d ≥ 2` and every `p ∈ [0, 1]`, the root bit is estimable at `(p, 0)` if and only if
`p < 1 - 1 / d`. -/
theorem estimableD_at_q_zero_iff {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    EstimableD d p 0 ↔ p < 1 - 1 / (d : ℝ) := by
  constructor
  · intro hest
    by_contra hge
    push Not at hge
    exact not_estimableD_at_q_zero_of_ge hd hge hp1 hest
  · exact estimableD_at_q_zero_of_lt hd hp0

/-- **Symmetric Mirror Dichotomy at `p = 0` (All `d ≥ 2`):**
For every `d ≥ 2` and every `q ∈ [0, 1]`, the root bit is estimable at `(0, q)` if and only if
`q < 1 - 1 / d`. -/
theorem estimableD_at_p_zero_iff {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    EstimableD d 0 q ↔ q < 1 - 1 / (d : ℝ) := by
  rw [estimableD_swap d q 0]
  exact estimableD_at_q_zero_iff hd hq0 hq1

/-- **Exact Cusp Endpoint Threshold at `q = 0` (All `d ≥ 2`):**
`p_crit^{(d)}(0) = 1 - 1 / d`. -/
theorem sSup_estimableD_at_q_zero {d : ℕ} (hd : 2 ≤ d) :
    sSup { p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ EstimableD d p 0 } = 1 - 1 / (d : ℝ) := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hthresh_pos : 0 < 1 - 1 / (d : ℝ) := by
    have hlt : 1 / (d : ℝ) < 1 := by rw [div_lt_one hd_pos]; linarith
    linarith
  have hthresh_le1 : 1 - 1 / (d : ℝ) ≤ 1 := by
    have : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd_pos
    linarith
  have hne : ({ p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ EstimableD d p 0 }).Nonempty :=
    ⟨0, le_refl 0, by norm_num, estimableD_at_q_zero_of_lt hd (le_refl 0) hthresh_pos⟩
  have hbdd : BddAbove { p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ EstimableD d p 0 } :=
    ⟨1 - 1 / (d : ℝ), fun p ⟨hp0, hp1, hest⟩ =>
      le_of_lt ((estimableD_at_q_zero_iff hd hp0 hp1).mp hest)⟩
  refine le_antisymm (csSup_le hne fun p ⟨hp0, hp1, hest⟩ =>
    le_of_lt ((estimableD_at_q_zero_iff hd hp0 hp1).mp hest)) ?_
  by_contra hlt
  push Not at hlt
  set m : ℝ := max 0 ((sSup { p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ EstimableD d p 0 } +
    (1 - 1 / (d : ℝ))) / 2)
  have hm0 : 0 ≤ m := le_max_left _ _
  have hm_lt : m < 1 - 1 / (d : ℝ) := max_lt hthresh_pos (by linarith)
  have hm1 : m ≤ 1 := (le_of_lt hm_lt).trans hthresh_le1
  have hm_mem : m ∈ { p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ EstimableD d p 0 } :=
    ⟨hm0, hm1, estimableD_at_q_zero_of_lt hd hm0 hm_lt⟩
  have hm_le : m ≤ sSup { p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ EstimableD d p 0 } :=
    le_csSup hbdd hm_mem
  have hm_gt : sSup { p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ EstimableD d p 0 } < m :=
    lt_of_lt_of_le (by linarith) (le_max_right _ _)
  linarith

/-- **Symmetric Mirror Cusp Endpoint Threshold at `p = 0` (All `d ≥ 2`):**
`q_crit^{(d)}(0) = 1 - 1 / d`. -/
theorem sSup_estimableD_at_p_zero {d : ℕ} (hd : 2 ≤ d) :
    sSup { q : ℝ | 0 ≤ q ∧ q ≤ 1 ∧ EstimableD d 0 q } = 1 - 1 / (d : ℝ) := by
  have hset : { q : ℝ | 0 ≤ q ∧ q ≤ 1 ∧ EstimableD d 0 q } =
      { p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ EstimableD d p 0 } := by
    ext x
    simp [estimableD_swap]
  rw [hset]
  exact sSup_estimableD_at_q_zero hd

/-- **Global Outer Galton–Watson Ceiling (All `d ≥ 2`):**
For every `q ∈ [0, 1 - 1 / d]`, the critical boundary satisfies
`p_crit^{(d)}(q) ≤ 1 - 1 / d - q`. -/
theorem sSup_estimableD_le_gw_line {d : ℕ} (hd : 2 ≤ d) {q : ℝ}
    (hq0 : 0 ≤ q) (hq : q ≤ 1 - 1 / (d : ℝ)) :
    sSup { p : ℝ | 0 ≤ p ∧ p ≤ 1 - q ∧ EstimableD d p q } ≤ 1 - 1 / (d : ℝ) - q := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hq1 : q ≤ 1 := by
    have : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd_pos
    linarith
  by_cases hne : ({ p : ℝ | 0 ≤ p ∧ p ≤ 1 - q ∧ EstimableD d p q }).Nonempty
  · refine csSup_le hne fun p ⟨hp0, hp_le, hest⟩ => ?_
    by_contra hgt
    push Not at hgt
    have hp1 : p ≤ 1 := by linarith
    have hgw : (d : ℝ) * |1 - p - q| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]
      have h1mpq : 1 - p - q ≤ 1 / (d : ℝ) := by linarith
      calc (d : ℝ) * (1 - p - q) ≤ (d : ℝ) * (1 / (d : ℝ)) :=
            mul_le_mul_of_nonneg_left h1mpq hd_pos.le
        _ = 1 := mul_one_div_cancel (ne_of_gt hd_pos)
    exact not_estimableD_of_gw_le_one hd hp0 hp1 hq0 hq1 hgw hest
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    linarith

end RootBitEstimationD
