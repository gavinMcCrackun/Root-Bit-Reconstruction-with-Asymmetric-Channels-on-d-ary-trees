/-
Copyright (c) 2026 Root Bit Estimation Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Root Bit Estimation Contributors
-/
import Mathlib.Tactic
import Foundation.DTreeModel
import CurvedPhaseBoundary.CurvedWingOnBoundaryEstimable
import CurvedPhaseBoundary.CurvedWingDetachmentAllD
import CurvedPhaseBoundary.ForwardKLCuspUpperAllD
import Foundation.TalVardy
import Foundation.GravityWellTrap

/-!
# All-`d` 2D Blackwell Monotonicity & Continuity of `pCritD` at the Tricritical Point (`d ≥ 2`)

This module establishes two foundational structural theorems for the complete `d`-ary asymmetric
broadcasting model (`DTreeModel.lean`, every branching degree `d ≥ 2`):

1. **Exact All-`d` 2D Blackwell Monotonicity (`degrades_exactDTreeChan_of_le`, `tvDistD_mono`,
   `estimableD_mono`, `not_estimableD_mono`, `pCritD_antitone`):**
   Reusing the 5-line input-mixing Markov kernel (`degrades_inputMix` from
   `RootBitEstimation.GravityWellTrap`) and lifting channel degradation across the `d`-fold
   independent product `prodChanD d` via the product Markov kernel `∏ i : Fin d, K (x i) (y i)`
   (`degrades_prodChanD`), we prove for EVERY `d : ℕ` and `0 ≤ p₁ ≤ p₂`, `0 ≤ q₁ ≤ q₂`,
   `p₂ + q₂ ≤ 1`:
   - `Degrades (exactDTreeChan d p₁ q₁ n) (exactDTreeChan d p₂ q₂ n)` for every depth `n : ℕ`;
   - `tvDistD d p₂ q₂ n ≤ tvDistD d p₁ q₁ n`;
   - `EstimableD d p₂ q₂ → EstimableD d p₁ q₁`;
   - Sharp phase-transition threshold properties for `pCritD d q`:
     `pKS_D d q ≤ pCritD d q ≤ 1 - 1 / d - q`, `estimableD_of_lt_pCritD`,
     `not_estimableD_of_gt_pCritD`, `pCritD_antitone`, and unconditional on-boundary
     estimability `estimableD_at_pCritD_of_lt_qStarD` along the entire curved wing `q ∈ (0, q*_d)`.
   - Also exports the general `d`-ary self-trapping gravity-well theorem
     `estimableD_of_self_trapping_chan` (used by our `d`-ary Bessel cusp proofs).

2. **All-`d` Global Two-Sided Local Lipschitz Continuity & Strict Monotonicity of `pCritD d`
   (`pCritD_sub_le_lipschitz_all_d`, `pCritD_sub_ge_strict_all_d`, `continuousAt_pCritD_all_d`,
   `continuousOn_pCritD_all_d`, `tendsto_pCritD_left_all_d`, `continuousAt_pCritD_qStarD_of_ks_tight`,
   `continuousAt_pCritD_qStarD_all_d_ge_4`):**
   - Via the exact 1-parameter Z-channel factorization `M(p₁, q₁) · [[1 - α, α], [0, 1]] = M(p₂, q₂)`
     composed with `degrades_inputMix` (`estimableD_of_zChannel`), we prove unconditional global
     two-sided slope bounds for EVERY `d ≥ 1` and EVERY `0 < q₁ ≤ q₂ < 1`:
       `(pCritD d q₂ / (1 - q₂)) * (q₂ - q₁) ≤ pCritD d q₁ - pCritD d q₂
          ≤ ((1 - pCritD d q₁) / q₁) * (q₂ - q₁)`.
   - This yields **both left- and right-continuity** (explicit local Lipschitz continuity
     `ContinuousOn (pCritD d) (Set.Ioo 0 1)` and `ContinuousAt (pCritD d) q₀` at EVERY
     `q₀ ∈ (0, 1)`, including the entire open curved wing `(0, q*_d)` and `q*_d`) AND strict
     antitonicity on `(0, 1 - 1 / √d)`, unconditionally for EVERY `d ≥ 2`.
   - Also retains the standalone 4-line closure proof of left-continuity (`tendsto_pCritD_left_all_d`)
     and KS-segment continuity at `qStarD d`.
-/

namespace CataloguedProofsAllD.BlackwellContinuityAllD

open scoped BigOperators Topology
open RootBitEstimation RootBitEstimationD
open CataloguedProofsAllD.CurvedWingOnBoundaryEstimable
open CataloguedProofsAllD.CurvedWingDetachmentAllD
open CataloguedProofsAllD.ForwardKLCuspUpperAllD

/-! ### Part I: `d`-Fold Product Channel, `d`-ary Tree Step, and Degradation Preservation -/

/-- `d`-fold independent product channel `c^{\otimes d}` on `Fin d → α`. -/
def prodChanD {α : Type*} [Fintype α] (d : ℕ) (c : BinChan α) : BinChan (Fin d → α) where
  P f := ∏ i : Fin d, c.P (f i)
  Q f := ∏ i : Fin d, c.Q (f i)
  P_nonneg f := Finset.prod_nonneg fun i _ => c.P_nonneg (f i)
  Q_nonneg f := Finset.prod_nonneg fun i _ => c.Q_nonneg (f i)
  sum_P := by
    rw [← Fintype.prod_sum]
    simp [c.sum_P]
  sum_Q := by
    rw [← Fintype.prod_sum]
    simp [c.sum_Q]

/-- Single noisy edge channel `M(p, q) ∘ c` acting on a binary-input channel `c`. -/
def edgeChan {α : Type*} [Fintype α] {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (c : BinChan α) : BinChan α where
  P := childProb p q c.P c.Q .zero
  Q := childProb p q c.P c.Q .one
  P_nonneg := childProb_nonneg hp0 hp1 hq0 hq1 c.P_nonneg c.Q_nonneg .zero
  Q_nonneg := childProb_nonneg hp0 hp1 hq0 hq1 c.P_nonneg c.Q_nonneg .one
  sum_P := sum_childProb p q c.sum_P c.sum_Q .zero
  sum_Q := sum_childProb p q c.sum_P c.sum_Q .one

/-- One noisy `d`-ary tree generation `c ↦ (edgeChan p q c)^{\otimes d}`. -/
def treeStepD {α : Type*} [Fintype α] (d : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (c : BinChan α) : BinChan (Fin d → α) :=
  prodChanD d (edgeChan hp0 hp1 hq0 hq1 c)

/-- Exact depth-`n` `d`-ary tree channel packaged as a `BinChan (DTree d n)`. -/
def exactDTreeChan (d : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) : BinChan (DTree d n) where
  P := probDTree d p q n .zero
  Q := probDTree d p q n .one
  P_nonneg := probDTree_nonneg hp0 hp1 hq0 hq1 n .zero
  Q_nonneg := probDTree_nonneg hp0 hp1 hq0 hq1 n .one
  sum_P := sum_probDTree d p q n .zero
  sum_Q := sum_probDTree d p q n .one

lemma chanTV_exactDTreeChan (d : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    chanTV (exactDTreeChan d hp0 hp1 hq0 hq1 n) = tvDistD d p q n := rfl

/-- **10-Line `d`-Fold Product Degradation Lemma:**
If `Degrades c₁ c₂` via Markov kernel `K`, then `Degrades (prodChanD d c₁) (prodChanD d c₂)`
via the product kernel `K^{\otimes d}(xx, yy) = ∏ i : Fin d, K (xx i) (yy i)`. -/
theorem degrades_prodChanD {α β : Type*} [Fintype α] [Fintype β] (d : ℕ)
    {c₁ : BinChan α} {c₂ : BinChan β} (h : Degrades c₁ c₂) :
    Degrades (prodChanD d c₁) (prodChanD d c₂) := by
  rcases h with ⟨K, hK0, hK1, hKP, hKQ⟩
  refine ⟨fun xx yy => ∏ i : Fin d, K (xx i) (yy i), ?_, ?_, ?_, ?_⟩
  · intro xx yy
    exact Finset.prod_nonneg fun i _ => hK0 (xx i) (yy i)
  · intro xx
    rw [← Fintype.prod_sum]
    simp [hK1]
  · intro yy
    change (∏ i : Fin d, c₂.P (yy i)) =
      ∑ xx : Fin d → α, (∏ i : Fin d, c₁.P (xx i)) * (∏ i : Fin d, K (xx i) (yy i))
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i x => c₁.P x * K x (yy i))]
    exact Finset.prod_congr rfl fun i _ => hKP (yy i)
  · intro yy
    change (∏ i : Fin d, c₂.Q (yy i)) =
      ∑ xx : Fin d → α, (∏ i : Fin d, c₁.Q (xx i)) * (∏ i : Fin d, K (xx i) (yy i))
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i x => c₁.Q x * K x (yy i))]
    exact Finset.prod_congr rfl fun i _ => hKQ (yy i)

/-- Fixed-parameter monotonicity of `edgeChan`:
`Degrades c₁ c₂ → Degrades (edgeChan c₁) (edgeChan c₂)`. -/
lemma degrades_edgeChan {α β : Type*} [Fintype α] [Fintype β] {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {c₁ : BinChan α} {c₂ : BinChan β} (h : Degrades c₁ c₂) :
    Degrades (edgeChan hp0 hp1 hq0 hq1 c₁) (edgeChan hp0 hp1 hq0 hq1 c₂) := by
  rcases h with ⟨K, hK0, hK1, hKP, hKQ⟩
  refine ⟨K, hK0, hK1, ?_, ?_⟩
  · intro y
    change (1 - p) * c₂.P y + p * c₂.Q y =
      ∑ x, ((1 - p) * c₁.P x + p * c₁.Q x) * K x y
    rw [hKP y, hKQ y, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  · intro y
    change q * c₂.P y + (1 - q) * c₂.Q y =
      ∑ x, (q * c₁.P x + (1 - q) * c₁.Q x) * K x y
    rw [hKP y, hKQ y, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring

/-- Fixed-parameter monotonicity of `treeStepD`. -/
theorem degrades_treeStepD {α β : Type*} [Fintype α] [Fintype β] (d : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {c₁ : BinChan α} {c₂ : BinChan β} (h : Degrades c₁ c₂) :
    Degrades (treeStepD d hp0 hp1 hq0 hq1 c₁) (treeStepD d hp0 hp1 hq0 hq1 c₂) :=
  degrades_prodChanD d (degrades_edgeChan hp0 hp1 hq0 hq1 h)

/-- **Joint Parameter & Channel Monotonicity of `edgeChan`:**
If `0 ≤ p₁ ≤ p₂`, `0 ≤ q₁ ≤ q₂`, `p₂ + q₂ ≤ 1`, and `Degrades c₁ c₂`, then
`Degrades (edgeChan p₁ q₁ c₁) (edgeChan p₂ q₂ c₂)` via `degrades_inputMix`. -/
lemma degrades_edgeChan_param_mono {α β : Type*} [Fintype α] [Fintype β]
    {p₁ q₁ p₂ q₂ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1)
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1)
    (hp_le : p₁ ≤ p₂) (hq_le : q₁ ≤ q₂) (hpq₂ : p₂ + q₂ ≤ 1)
    {c₁ : BinChan α} {c₂ : BinChan β} (h : Degrades c₁ c₂) :
    Degrades (edgeChan hp₁0 hp₁1 hq₁0 hq₁1 c₁) (edgeChan hp₂0 hp₂1 hq₂0 hq₂1 c₂) := by
  have h1 := degrades_edgeChan hp₁0 hp₁1 hq₁0 hq₁1 h
  suffices h2 : Degrades (edgeChan hp₁0 hp₁1 hq₁0 hq₁1 c₂)
      (edgeChan hp₂0 hp₂1 hq₂0 hq₂1 c₂) by
    exact degrades_trans h1 h2
  rcases eq_or_lt_of_le (show p₁ + q₁ ≤ 1 by linarith) with hpq₁_eq | hpq₁_lt
  · have hp_eq : p₁ = p₂ := by linarith
    have hq_eq : q₁ = q₂ := by linarith
    subst hp_eq; subst hq_eq
    exact degrades_refl _
  · set θ₁ : ℝ := 1 - p₁ - q₁
    have hθ₁ : 0 < θ₁ := by dsimp [θ₁]; linarith
    have hθ₁_ne : θ₁ ≠ 0 := ne_of_gt hθ₁
    set a : ℝ := (p₂ - p₁) / θ₁
    set b : ℝ := (q₂ - q₁) / θ₁
    have ha : 0 ≤ a := div_nonneg (by linarith) hθ₁.le
    have hb : 0 ≤ b := div_nonneg (by linarith) hθ₁.le
    have hab : a + b ≤ 1 := by
      dsimp [a, b]; rw [← add_div, div_le_one hθ₁]; dsimp [θ₁]; linarith
    refine degrades_inputMix (edgeChan hp₁0 hp₁1 hq₁0 hq₁1 c₂) ha hb hab
      (edgeChan hp₂0 hp₂1 hq₂0 hq₂1 c₂) ?_ ?_
    · intro y
      change (1 - p₂) * c₂.P y + p₂ * c₂.Q y =
        (1 - a) * ((1 - p₁) * c₂.P y + p₁ * c₂.Q y) +
        a * (q₁ * c₂.P y + (1 - q₁) * c₂.Q y)
      dsimp [a]; field_simp [hθ₁_ne]; dsimp [θ₁]; ring
    · intro y
      change q₂ * c₂.P y + (1 - q₂) * c₂.Q y =
        b * ((1 - p₁) * c₂.P y + p₁ * c₂.Q y) +
        (1 - b) * (q₁ * c₂.P y + (1 - q₁) * c₂.Q y)
      dsimp [b]; field_simp [hθ₁_ne]; dsimp [θ₁]; ring

/-- Joint parameter and channel monotonicity of `treeStepD`. -/
theorem degrades_treeStepD_param_mono {α β : Type*} [Fintype α] [Fintype β] (d : ℕ)
    {p₁ q₁ p₂ q₂ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1)
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1)
    (hp_le : p₁ ≤ p₂) (hq_le : q₁ ≤ q₂) (hpq₂ : p₂ + q₂ ≤ 1)
    {c₁ : BinChan α} {c₂ : BinChan β} (h : Degrades c₁ c₂) :
    Degrades (treeStepD d hp₁0 hp₁1 hq₁0 hq₁1 c₁) (treeStepD d hp₂0 hp₂1 hq₂0 hq₂1 c₂) :=
  degrades_prodChanD d
    (degrades_edgeChan_param_mono hp₁0 hp₁1 hq₁0 hq₁1 hp₂0 hp₂1 hq₂0 hq₂1 hp_le hq_le hpq₂ h)

/-- Any relabeling equivalence `e : α ≃ β` preserving `P` and `Q` gives mutual degradation. -/
lemma degrades_of_equiv {α β : Type*} [Fintype α] [Fintype β]
    {c₁ : BinChan α} {c₂ : BinChan β} (e : α ≃ β)
    (hP : ∀ x, c₂.P (e x) = c₁.P x) (hQ : ∀ x, c₂.Q (e x) = c₁.Q x) :
    Degrades c₁ c₂ := by
  classical
  refine ⟨fun x y => if e x = y then 1 else 0, ?_, ?_, ?_, ?_⟩
  · intro x y; dsimp only; split_ifs <;> norm_num
  · intro x; simp
  · intro y
    have hterm : ∀ x : α, c₁.P x * (if e x = y then (1 : ℝ) else 0) =
        if x = e.symm y then c₁.P x else 0 := fun x => by
      by_cases hx : x = e.symm y
      · subst hx; simp
      · have hne : e x ≠ y := fun he => hx (e.injective (by simpa using he))
        simp [hx, hne]
    change c₂.P y = ∑ x : α, c₁.P x * (if e x = y then (1 : ℝ) else 0)
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp [← hP (e.symm y)]
  · intro y
    have hterm : ∀ x : α, c₁.Q x * (if e x = y then (1 : ℝ) else 0) =
        if x = e.symm y then c₁.Q x else 0 := fun x => by
      by_cases hx : x = e.symm y
      · subst hx; simp
      · have hne : e x ≠ y := fun he => hx (e.injective (by simpa using he))
        simp [hx, hne]
    change c₂.Q y = ∑ x : α, c₁.Q x * (if e x = y then (1 : ℝ) else 0)
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp [← hQ (e.symm y)]

/-- Mutual degradation equivalence between `exactDTreeChan d (n + 1)` and
`treeStepD d (exactDTreeChan d n)`. -/
lemma degrades_exactDTreeChan_succ_iff (d : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    Degrades (exactDTreeChan d hp0 hp1 hq0 hq1 (n + 1))
      (treeStepD d hp0 hp1 hq0 hq1 (exactDTreeChan d hp0 hp1 hq0 hq1 n)) ∧
    Degrades (treeStepD d hp0 hp1 hq0 hq1 (exactDTreeChan d hp0 hp1 hq0 hq1 n))
      (exactDTreeChan d hp0 hp1 hq0 hq1 (n + 1)) := by
  constructor
  · refine degrades_of_equiv (DTree.equivSucc d n) ?_ ?_
    · intro t; cases t with | node c => rfl
    · intro t; cases t with | node c => rfl
  · refine degrades_of_equiv (DTree.equivSucc d n).symm ?_ ?_
    · intro c; rfl
    · intro c; rfl

/-- Depth-`0` noiseless `d`-ary tree channel degrades to EVERY binary channel `c`. -/
lemma degrades_exactDTreeChan_zero {α : Type*} [Fintype α] (d : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (c : BinChan α) :
    Degrades (exactDTreeChan d hp0 hp1 hq0 hq1 0) c := by
  refine ⟨fun t y => match t with | .leaf .zero => c.P y | .leaf .one => c.Q y,
    ?_, ?_, ?_, ?_⟩
  · intro t y
    cases t with
    | leaf b => cases b <;> [exact c.P_nonneg y; exact c.Q_nonneg y]
  · intro t
    cases t with
    | leaf b => cases b <;> [exact c.sum_P; exact c.sum_Q]
  · intro y
    rw [sum_dTree_zero]; simp [exactDTreeChan, probDTree]
  · intro y
    rw [sum_dTree_zero]; simp [exactDTreeChan, probDTree]

/-! ### Part II: All-`d` 2D Blackwell Monotonicity & Self-Trapping Gravity Wells -/

/-- **All-`d` Self-Trapping Gravity-Well Theorem:**
If any finite channel `c` with `0 < chanTV c` satisfies `Degrades (treeStepD d p q c) c`,
then `chanTV c ≤ tvDistD d p q n` for all `n` and hence `EstimableD d p q`. -/
theorem degrades_exactDTreeChan_of_self_trapping {α : Type*} [Fintype α] (d : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (c : BinChan α) (htrap : Degrades (treeStepD d hp0 hp1 hq0 hq1 c) c) :
    ∀ n : ℕ, Degrades (exactDTreeChan d hp0 hp1 hq0 hq1 n) c := by
  intro n
  induction n with
  | zero => exact degrades_exactDTreeChan_zero d hp0 hp1 hq0 hq1 c
  | succ n ih =>
      have hL := (degrades_exactDTreeChan_succ_iff d hp0 hp1 hq0 hq1 n).1
      have hM := degrades_treeStepD d hp0 hp1 hq0 hq1 ih
      exact degrades_trans (degrades_trans hL hM) htrap

theorem estimableD_of_self_trapping_chan {α : Type*} [Fintype α] (d : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (c : BinChan α) (htv : 0 < chanTV c)
    (htrap : Degrades (treeStepD d hp0 hp1 hq0 hq1 c) c) :
    EstimableD d p q := by
  refine ⟨chanTV c, htv, fun n => ?_⟩
  rw [← chanTV_exactDTreeChan d hp0 hp1 hq0 hq1 n]
  exact chanTV_le_of_degrades
    (degrades_exactDTreeChan_of_self_trapping d hp0 hp1 hq0 hq1 c htrap n)

/-- **MAIN THEOREM 1.1A (All-`d` 2D Blackwell Monotonicity of Depth-`n` Trees):**
For EVERY branching degree `d : ℕ`, if `0 ≤ p₁ ≤ p₂`, `0 ≤ q₁ ≤ q₂`, and `p₂ + q₂ ≤ 1`, then
`Degrades (exactDTreeChan d p₁ q₁ n) (exactDTreeChan d p₂ q₂ n)` for every depth `n : ℕ`. -/
theorem degrades_exactDTreeChan_of_le (d : ℕ) {p₁ q₁ p₂ q₂ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1)
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1)
    (hp_le : p₁ ≤ p₂) (hq_le : q₁ ≤ q₂) (hpq₂ : p₂ + q₂ ≤ 1) :
    ∀ n : ℕ, Degrades (exactDTreeChan d hp₁0 hp₁1 hq₁0 hq₁1 n)
      (exactDTreeChan d hp₂0 hp₂1 hq₂0 hq₂1 n) := by
  intro n
  induction n with
  | zero => exact degrades_exactDTreeChan_zero d hp₁0 hp₁1 hq₁0 hq₁1 _
  | succ n ih =>
      have hL := (degrades_exactDTreeChan_succ_iff d hp₁0 hp₁1 hq₁0 hq₁1 n).1
      have hM := degrades_treeStepD_param_mono d hp₁0 hp₁1 hq₁0 hq₁1
        hp₂0 hp₂1 hq₂0 hq₂1 hp_le hq_le hpq₂ ih
      have hR := (degrades_exactDTreeChan_succ_iff d hp₂0 hp₂1 hq₂0 hq₂1 n).2
      exact degrades_trans (degrades_trans hL hM) hR

/-- **MAIN THEOREM 1.1B (All-`d` 2D Monotonicity of `tvDistD`):** -/
theorem tvDistD_mono (d : ℕ) {p₁ q₁ p₂ q₂ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hq₁0 : 0 ≤ q₁)
    (hp_le : p₁ ≤ p₂) (hq_le : q₁ ≤ q₂) (hpq₂ : p₂ + q₂ ≤ 1) (n : ℕ) :
    tvDistD d p₂ q₂ n ≤ tvDistD d p₁ q₁ n := by
  have hp₂0 : 0 ≤ p₂ := le_trans hp₁0 hp_le
  have hq₂0 : 0 ≤ q₂ := le_trans hq₁0 hq_le
  have hp₂1 : p₂ ≤ 1 := by linarith
  have hq₂1 : q₂ ≤ 1 := by linarith
  have hp₁1 : p₁ ≤ 1 := le_trans hp_le hp₂1
  have hq₁1 : q₁ ≤ 1 := le_trans hq_le hq₂1
  have hdeg := degrades_exactDTreeChan_of_le d hp₁0 hp₁1 hq₁0 hq₁1
    hp₂0 hp₂1 hq₂0 hq₂1 hp_le hq_le hpq₂ n
  rw [← chanTV_exactDTreeChan d hp₁0 hp₁1 hq₁0 hq₁1 n,
      ← chanTV_exactDTreeChan d hp₂0 hp₂1 hq₂0 hq₂1 n]
  exact chanTV_le_of_degrades hdeg

/-- **MAIN THEOREM 1.1C (All-`d` 2D Downward Closure of `EstimableD`):** -/
theorem estimableD_mono {d : ℕ} {p₁ q₁ p₂ q₂ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hq₁0 : 0 ≤ q₁)
    (hp_le : p₁ ≤ p₂) (hq_le : q₁ ≤ q₂) (hpq₂ : p₂ + q₂ ≤ 1)
    (h : EstimableD d p₂ q₂) : EstimableD d p₁ q₁ := by
  rcases h with ⟨ε, hε, htv⟩
  exact ⟨ε, hε, fun n => (htv n).trans (tvDistD_mono d hp₁0 hq₁0 hp_le hq_le hpq₂ n)⟩

/-- **All-`d` 2D Upward Closure of Impossibility (`¬ EstimableD`):** -/
theorem not_estimableD_mono {d : ℕ} {p₁ q₁ p₂ q₂ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hq₁0 : 0 ≤ q₁)
    (hp_le : p₁ ≤ p₂) (hq_le : q₁ ≤ q₂) (hpq₂ : p₂ + q₂ ≤ 1)
    (h : ¬ EstimableD d p₁ q₁) : ¬ EstimableD d p₂ q₂ :=
  fun hest => h (estimableD_mono hp₁0 hq₁0 hp_le hq_le hpq₂ hest)

/-! ### Part III: Sharp Phase-Transition Properties of `pCritD d q` (All `d ≥ 2`) -/

private lemma estimableD_zero_of_lt_ks {d : ℕ} (hd : 2 ≤ d) {q : ℝ}
    (hq0 : 0 < q) (hq_lt : q < 1 - 1 / Real.sqrt (d : ℝ)) :
    EstimableD d 0 q := by
  have hpKS_pos : 0 < pKS_D d q := pKS_D_pos_of_lt hq_lt
  set p := pKS_D d q / 2
  have hp_pos : 0 < p := half_pos hpKS_pos
  have hp_lt : p < pKS_D d q := half_lt_self hpKS_pos
  have hpq : p + q < 1 := lt_trans (by linarith) (pKS_D_add_q_lt_one hd q)
  have hks : 1 < (d : ℝ) * (1 - p - q) ^ 2 := by
    have hθ0 : 0 < 1 - pKS_D d q - q := by
      rw [show 1 - pKS_D d q - q = 1 / Real.sqrt (d : ℝ) by unfold pKS_D; ring]
      exact div_pos one_pos (by linarith [sqrt_d_gt_one hd])
    have hsq : (1 - pKS_D d q - q) ^ 2 < (1 - p - q) ^ 2 := by nlinarith
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    calc (1 : ℝ) = (d : ℝ) * (1 - pKS_D d q - q) ^ 2 := (d_mul_theta_sq_on_pKS hd q).symm
      _ < (d : ℝ) * (1 - p - q) ^ 2 := mul_lt_mul_of_pos_left hsq hd_pos
  exact estimableD_mono le_rfl hq0.le hp_pos.le le_rfl hpq.le
    (estimableD_of_ks_gt_one hd hp_pos hq0 hpq hks)

/-- Universal upper bound `pCritD d q ≤ 1 - 1 / d - q` (hence `pCritD d q + q < 1`)
for every `d ≥ 2` and `0 < q < 1 - 1 / √d`, via the 1-bit `d`-ary Galton–Watson bound. -/
theorem pCritD_le_one_sub_inv_d_sub_q {d : ℕ} (hd : 2 ≤ d) {q : ℝ}
    (hq0 : 0 < q) (hq_lt : q < 1 - 1 / Real.sqrt (d : ℝ)) :
    pCritD d q ≤ 1 - 1 / (d : ℝ) - q := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h1_lt_sd := sqrt_d_gt_one hd
  have hq1 : q < 1 := by
    have hinv : 0 < 1 / Real.sqrt (d : ℝ) := div_pos one_pos (by linarith)
    linarith
  have hne : { p : ℝ | 0 ≤ p ∧ p ≤ 1 - q ∧ EstimableD d p q }.Nonempty :=
    ⟨0, le_rfl, by linarith, estimableD_zero_of_lt_ks hd hq0 hq_lt⟩
  apply csSup_le hne
  rintro p ⟨hp0, hp_le, hest⟩
  by_contra hgt
  push Not at hgt
  have hθ_nn : 0 ≤ 1 - p - q := by linarith
  have hθ_lt : 1 - p - q < 1 / (d : ℝ) := by linarith
  have hlt : (d : ℝ) * |1 - p - q| < 1 := by
    rw [abs_of_nonneg hθ_nn]
    calc (d : ℝ) * (1 - p - q) < (d : ℝ) * (1 / (d : ℝ)) := mul_lt_mul_of_pos_left hθ_lt hd_pos
      _ = 1 := by field_simp [hd_pos.ne']
  exact not_estimableD_of_d_abs_theta_lt_one hp0 (by linarith) hq0.le hq1.le hlt hest

lemma pCritD_pos {d : ℕ} (hd : 2 ≤ d) {q : ℝ}
    (hq0 : 0 < q) (hq_lt : q < 1 - 1 / Real.sqrt (d : ℝ)) :
    0 < pCritD d q :=
  lt_of_lt_of_le (pKS_D_pos_of_lt hq_lt) (pKS_D_le_pCritD hd hq0 hq_lt)

lemma pCritD_add_lt_one {d : ℕ} (hd : 2 ≤ d) {q : ℝ}
    (hq0 : 0 < q) (hq_lt : q < 1 - 1 / Real.sqrt (d : ℝ)) :
    pCritD d q + q < 1 := by
  have hle := pCritD_le_one_sub_inv_d_sub_q hd hq0 hq_lt
  have hinv : (0 : ℝ) < 1 / (d : ℝ) := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    positivity
  linarith

/-- Sharp below-threshold solvability for all `d ≥ 2`: `0 ≤ p < pCritD d q → EstimableD d p q`. -/
theorem estimableD_of_lt_pCritD {d : ℕ} (hd : 2 ≤ d) {p q : ℝ}
    (hp0 : 0 ≤ p) (hq0 : 0 < q) (hq_lt : q < 1 - 1 / Real.sqrt (d : ℝ))
    (hlt : p < pCritD d q) :
    EstimableD d p q := by
  have hq1 : q < 1 := by
    have hinv : 0 < 1 / Real.sqrt (d : ℝ) := div_pos one_pos (by linarith [sqrt_d_gt_one hd])
    linarith
  have hne : { p' : ℝ | 0 ≤ p' ∧ p' ≤ 1 - q ∧ EstimableD d p' q }.Nonempty :=
    ⟨0, le_rfl, by linarith, estimableD_zero_of_lt_ks hd hq0 hq_lt⟩
  obtain ⟨p', ⟨_, hp'_le, hest'⟩, hpp'⟩ := exists_lt_of_lt_csSup hne hlt
  exact estimableD_mono hp0 hq0.le hpp'.le le_rfl (by linarith) hest'

/-- Sharp above-threshold impossibility for all `d ≥ 2`:
`pCritD d q < p` and `p + q ≤ 1` imply `¬ EstimableD d p q`. -/
theorem not_estimableD_of_gt_pCritD {d : ℕ} (hd : 2 ≤ d) {p q : ℝ}
    (hq0 : 0 < q) (hq_lt : q < 1 - 1 / Real.sqrt (d : ℝ))
    (hgt : pCritD d q < p) (hpq : p + q ≤ 1) :
    ¬ EstimableD d p q := by
  intro hest
  have hbdd : BddAbove { p' : ℝ | 0 ≤ p' ∧ p' ≤ 1 - q ∧ EstimableD d p' q } :=
    ⟨1 - q, fun _ hp => hp.2.1⟩
  have hp0 : 0 ≤ p := le_trans (pCritD_pos hd hq0 hq_lt).le hgt.le
  have hle : p ≤ pCritD d q := le_csSup hbdd ⟨hp0, by linarith, hest⟩
  linarith

/-- **Monotonicity of `pCritD d` for ALL `d ≥ 2`:** `q₁ ≤ q₂ → pCritD d q₂ ≤ pCritD d q₁`. -/
theorem pCritD_antitone {d : ℕ} (hd : 2 ≤ d) {q₁ q₂ : ℝ}
    (hq₁0 : 0 < q₁) (hq_le : q₁ ≤ q₂) (hq₂_lt : q₂ < 1 - 1 / Real.sqrt (d : ℝ)) :
    pCritD d q₂ ≤ pCritD d q₁ := by
  have hq₂0 : 0 < q₂ := lt_of_lt_of_le hq₁0 hq_le
  have hq₂1 : q₂ < 1 := by
    have hinv : 0 < 1 / Real.sqrt (d : ℝ) := div_pos one_pos (by linarith [sqrt_d_gt_one hd])
    linarith
  have hbdd₁ : BddAbove { p : ℝ | 0 ≤ p ∧ p ≤ 1 - q₁ ∧ EstimableD d p q₁ } :=
    ⟨1 - q₁, fun _ hp => hp.2.1⟩
  have hne₂ : { p : ℝ | 0 ≤ p ∧ p ≤ 1 - q₂ ∧ EstimableD d p q₂ }.Nonempty :=
    ⟨0, le_rfl, by linarith, estimableD_zero_of_lt_ks hd hq₂0 hq₂_lt⟩
  apply csSup_le hne₂
  rintro p ⟨hp0, hp_le, hest⟩
  exact le_csSup hbdd₁ ⟨hp0, by linarith,
    estimableD_mono hp0 hq₁0.le le_rfl hq_le (by linarith) hest⟩

/-- **Unconditional On-Boundary Estimability Along the Entire Curved Wing (All `d ≥ 2`):**
For EVERY `d ≥ 2` and EVERY `q ∈ (0, qStarD d)`, `EstimableD d (pCritD d q) q` holds! -/
theorem estimableD_at_pCritD_of_lt_qStarD {d : ℕ} (hd : 2 ≤ d) {q : ℝ}
    (hq0 : 0 < q) (hq_lt : q < qStarD d) :
    EstimableD d (pCritD d q) q := by
  have hq_ks : q < 1 - 1 / Real.sqrt (d : ℝ) := by
    have hpst := pStarD_pos hd
    linarith [pStarD_add_qStarD d]
  have hpc_gt := pCritD_gt_pKS_of_lt_qStarD hd hq0 hq_lt
  have hpc_pos : 0 < pCritD d q := pCritD_pos hd hq0 hq_ks
  have hpc_sum : pCritD d q + q < 1 := pCritD_add_lt_one hd hq0 hq_ks
  have hAboveKS : (d : ℝ) * (1 - pCritD d q - q) ^ 2 < 1 := by
    have hθ_c : 0 < 1 - pCritD d q - q := by linarith
    have hθ_ks : 1 - pCritD d q - q < 1 - pKS_D d q - q := by linarith
    have hsq : (1 - pCritD d q - q) ^ 2 < (1 - pKS_D d q - q) ^ 2 := by nlinarith
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    calc (d : ℝ) * (1 - pCritD d q - q) ^ 2
          < (d : ℝ) * (1 - pKS_D d q - q) ^ 2 := mul_lt_mul_of_pos_left hsq hd_pos
      _ = 1 := d_mul_theta_sq_on_pKS hd q
  refine estimableD_curved_wing_boundary_all_d hd hpc_pos hq0 hpc_sum hAboveKS ?_
  intro ε hε
  set p := max (pCritD d q / 2) (pCritD d q - ε / 2)
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  · exact max_lt (by linarith) (by linarith)
  · exact lt_of_lt_of_le (half_pos hpc_pos) (le_max_left _ _)
  · exact estimableD_of_lt_pCritD hd (le_trans (half_pos hpc_pos).le (le_max_left _ _))
      hq0 hq_ks (max_lt (by linarith) (by linarith))

/-- **Abstract Master `pCritD = pKS_D` Characterization (All `d ≥ 2`):**
Given KS-segment tightness on `[qStarD d, pStarD d]`, for EVERY `q ∈ (0, 1 - 1 / √d)`:
`pCritD d q = pKS_D d q ↔ qStarD d ≤ q ∧ q ≤ pStarD d`. -/
theorem pCritD_eq_pKS_iff_of_ks_tight {d : ℕ} (hd : 2 ≤ d)
    (hKS_tight : ∀ {q : ℝ}, qStarD d ≤ q → q ≤ pStarD d → ¬ EstimableD d (pKS_D d q) q)
    {q : ℝ} (hq0 : 0 < q) (hq_lt : q < 1 - 1 / Real.sqrt (d : ℝ)) :
    pCritD d q = pKS_D d q ↔ qStarD d ≤ q ∧ q ≤ pStarD d := by
  constructor
  · intro heq
    constructor
    · by_contra hlt; push Not at hlt
      linarith [pCritD_gt_pKS_of_lt_qStarD hd hq0 hlt]
    · by_contra hgt; push Not at hgt
      linarith [pCritD_gt_pKS_of_gt_pStarD hd hgt hq_lt]
  · rintro ⟨hlo, hhi⟩
    refine le_antisymm ?_ (pKS_D_le_pCritD hd hq0 hq_lt)
    by_contra hgt; push Not at hgt
    have hest : EstimableD d (pKS_D d q) q :=
      estimableD_of_lt_pCritD hd (pKS_D_pos_of_lt hq_lt).le hq0 hq_lt hgt
    exact hKS_tight hlo hhi hest

/-- **Unconditional Complete `pCritD = pKS_D` Characterization for ALL `d ≥ 4`:** -/
theorem pCritD_eq_pKS_iff_all_d_ge_4 {d : ℕ} (hd : 4 ≤ d) {q : ℝ}
    (hq0 : 0 < q) (hq_lt : q < 1 - 1 / Real.sqrt (d : ℝ)) :
    pCritD d q = pKS_D d q ↔ qStarD d ≤ q ∧ q ≤ pStarD d := by
  have hd2 : 2 ≤ d := by omega
  refine pCritD_eq_pKS_iff_of_ks_tight hd2 (fun {q'} hlo hhi => ?_) hq0 hq_lt
  have hq'0 : 0 < q' := lt_of_lt_of_le (qStarD_pos hd2) hlo
  have hq'_lt : q' < 1 - 1 / Real.sqrt (d : ℝ) := by
    have := qStarD_pos hd2; linarith [pStarD_add_qStarD d]
  have hiff := estimableD_on_KS_iff_all_d_ge_4 hd hq'0 hq'_lt
  intro hest
  rcases hiff.mp hest with hlt | hgt <;> linarith

/-! ### Part IV: 4-Line Left-Continuity Everywhere & Full Continuity at `qStarD d` -/

/-- **MAIN THEOREM 1.2A (Unconditional Left-Continuity of `pCritD d` Everywhere, All `d ≥ 2`):**
For EVERY branching degree `d ≥ 2` and EVERY `q₀ ∈ (0, 1 - 1 / √d)`,
`lim_{q → q₀⁻} pCritD d q = pCritD d q₀`.
Proof: 4 lines combining `pCritD_antitone`, `estimableD_of_lt_pCritD`, and
`estimableD_of_closure_above_KS`! -/
theorem tendsto_pCritD_left_all_d {d : ℕ} (hd : 2 ≤ d) {q₀ : ℝ}
    (hq₀0 : 0 < q₀) (hq₀_lt : q₀ < 1 - 1 / Real.sqrt (d : ℝ)) :
    Filter.Tendsto (pCritD d) (nhdsWithin q₀ (Set.Iio q₀)) (nhds (pCritD d q₀)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hpc_pos : 0 < pCritD d q₀ := pCritD_pos hd hq₀0 hq₀_lt
  have hpc_sum : pCritD d q₀ + q₀ < 1 := pCritD_add_lt_one hd hq₀0 hq₀_lt
  have hpc_ge : pKS_D d q₀ ≤ pCritD d q₀ := pKS_D_le_pCritD hd hq₀0 hq₀_lt
  set η : ℝ := min (ε / 2) ((1 - pCritD d q₀ - q₀) / 2)
  have hη_pos : 0 < η := lt_min (half_pos hε) (by linarith)
  have hη_le_eps : η ≤ ε / 2 := min_le_left _ _
  have hη_le_rem : η ≤ (1 - pCritD d q₀ - q₀) / 2 := min_le_right _ _
  set pm : ℝ := pCritD d q₀ + η
  have hpm_pos : 0 < pm := by dsimp [pm]; linarith
  have hpm_sum : pm + q₀ < 1 := by dsimp [pm]; linarith
  have hpm_gt : pCritD d q₀ < pm := by dsimp [pm]; linarith
  have hAboveKS : (d : ℝ) * (1 - pm - q₀) ^ 2 < 1 := by
    have hθ_m : 0 < 1 - pm - q₀ := by linarith
    have hθ_lt : 1 - pm - q₀ < 1 - pKS_D d q₀ - q₀ := by linarith
    have hsq : (1 - pm - q₀) ^ 2 < (1 - pKS_D d q₀ - q₀) ^ 2 := by nlinarith
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    calc (d : ℝ) * (1 - pm - q₀) ^ 2
          < (d : ℝ) * (1 - pKS_D d q₀ - q₀) ^ 2 := mul_lt_mul_of_pos_left hsq hd_pos
      _ = 1 := d_mul_theta_sq_on_pKS hd q₀
  have hnot_pm : ¬ EstimableD d pm q₀ :=
    not_estimableD_of_gt_pCritD hd hq₀0 hq₀_lt hpm_gt hpm_sum.le
  -- If `pm < pCritD d q` for all `q ∈ (q₀ - δ, q₀)`, then `(pm, q₀)` is a limit of estimable
  -- channels strictly above KS, contradicting `¬ EstimableD d pm q₀`!
  have hexists : ∃ q₁ : ℝ, 0 < q₁ ∧ q₁ < q₀ ∧ pCritD d q₁ ≤ pm := by
    by_contra hnone
    push Not at hnone
    have hclos : ∀ δ > 0, ∃ p q : ℝ, |p - pm| < δ ∧ |q - q₀| < δ ∧
        0 < p ∧ 0 < q ∧ p + q < 1 ∧ EstimableD d p q := by
      intro δ hδ
      set q := max (q₀ / 2) (q₀ - δ / 2)
      have hq_pos : 0 < q := lt_of_lt_of_le (half_pos hq₀0) (le_max_left _ _)
      have hq_lt : q < q₀ := max_lt (by linarith) (by linarith)
      have hq_ks : q < 1 - 1 / Real.sqrt (d : ℝ) := lt_trans hq_lt hq₀_lt
      have hpm_lt_pc : pm < pCritD d q := hnone q hq_pos hq_lt
      refine ⟨pm, q, ?_, ?_, hpm_pos, hq_pos, by linarith,
        estimableD_of_lt_pCritD hd hpm_pos.le hq_pos hq_ks hpm_lt_pc⟩
      · rw [sub_self, abs_zero]; exact hδ
      · rw [abs_lt]; constructor
        · have : q₀ - δ / 2 ≤ q := le_max_right _ _; linarith
        · linarith
    exact hnot_pm (estimableD_of_closure_above_KS hd hpm_pos hq₀0 hpm_sum hAboveKS hclos).1
  obtain ⟨q₁, hq₁0, hq₁_lt, hpc_q₁⟩ := hexists
  refine ⟨q₀ - q₁, sub_pos.mpr hq₁_lt, fun q hq_mem hq_dist => ?_⟩
  have hq_lt_q₀ : q < q₀ := hq_mem
  rw [Real.dist_eq, abs_lt] at hq_dist
  have hq₁_lt_q : q₁ < q := by linarith
  have hq_pos : 0 < q := lt_trans hq₁0 hq₁_lt_q
  have hle_right : pCritD d q₀ ≤ pCritD d q := pCritD_antitone hd hq_pos hq_lt_q₀.le hq₀_lt
  have hle_left : pCritD d q ≤ pCritD d q₁ :=
    pCritD_antitone hd hq₁0 hq₁_lt_q.le (lt_trans hq_lt_q₀ hq₀_lt)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **MAIN THEOREM 1.2B (Abstract Two-Sided Continuity of `pCritD d` at `qStarD d`, All `d ≥ 2`):**
Whenever the straight KS segment `[qStarD d, pStarD d]` is tight, `pCritD d` is continuous at the
tricritical point `qStarD d` (and in fact at every point of `[qStarD d, pStarD d)`). -/
theorem continuousAt_pCritD_qStarD_of_ks_tight {d : ℕ} (hd : 2 ≤ d)
    (hKS_tight : ∀ {q : ℝ}, qStarD d ≤ q → q ≤ pStarD d → ¬ EstimableD d (pKS_D d q) q) :
    ContinuousAt (pCritD d) (qStarD d) := by
  have hqs_pos : 0 < qStarD d := qStarD_pos hd
  have hqs_lt_ps : qStarD d < pStarD d := qStarD_lt_pStarD hd
  have hqs_ks : qStarD d < 1 - 1 / Real.sqrt (d : ℝ) := by
    have := pStarD_pos hd; linarith [pStarD_add_qStarD d]
  have hleft := tendsto_pCritD_left_all_d hd hqs_pos hqs_ks
  have hright : Filter.Tendsto (pCritD d) (nhdsWithin (qStarD d) (Set.Ici (qStarD d)))
      (nhds (pCritD d (qStarD d))) := by
    have heq_at : pCritD d (qStarD d) = pKS_D d (qStarD d) :=
      (pCritD_eq_pKS_iff_of_ks_tight hd hKS_tight hqs_pos hqs_ks).mpr ⟨le_rfl, hqs_lt_ps.le⟩
    have hpKS_cont : Filter.Tendsto (pKS_D d) (nhdsWithin (qStarD d) (Set.Ici (qStarD d)))
        (nhds (pKS_D d (qStarD d))) := by
      unfold pKS_D
      exact (continuousAt_const.sub continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds
    rw [heq_at]
    refine hpKS_cont.congr' ?_
    have hmem : Set.Iio (pStarD d) ∈ nhds (qStarD d) := Iio_mem_nhds hqs_lt_ps
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with q hq_lt hq_ge
    have hq_lt' : q < pStarD d := hq_lt
    have hq_ge' : qStarD d ≤ q := hq_ge
    have hq_pos : 0 < q := lt_of_lt_of_le hqs_pos hq_ge'
    have hq_ks : q < 1 - 1 / Real.sqrt (d : ℝ) := by
      have := qStarD_pos hd; linarith [pStarD_add_qStarD d]
    exact ((pCritD_eq_pKS_iff_of_ks_tight hd hKS_tight hq_pos hq_ks).mpr
      ⟨hq_ge', hq_lt'.le⟩).symm
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δL, hδL, hL⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hleft) ε hε
  obtain ⟨δR, hδR, hR⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hright) ε hε
  refine ⟨min δL δR, lt_min hδL hδR, fun q hq => ?_⟩
  rcases lt_or_ge q (qStarD d) with hlt | hge
  · exact hL hlt (lt_of_lt_of_le hq (min_le_left _ _))
  · exact hR hge (lt_of_lt_of_le hq (min_le_right _ _))

/-- **MAIN THEOREM 1.2C (Unconditional Continuity of `pCritD d` at `qStarD d` for ALL `d ≥ 4`):** -/
theorem continuousAt_pCritD_qStarD_all_d_ge_4 {d : ℕ} (hd : 4 ≤ d) :
    ContinuousAt (pCritD d) (qStarD d) := by
  have hd2 : 2 ≤ d := by omega
  refine continuousAt_pCritD_qStarD_of_ks_tight hd2 (fun {q} hlo hhi => ?_)
  have hq0 : 0 < q := lt_of_lt_of_le (qStarD_pos hd2) hlo
  have hq_lt : q < 1 - 1 / Real.sqrt (d : ℝ) := by
    have := qStarD_pos hd2; linarith [pStarD_add_qStarD d]
  intro hest
  rcases (estimableD_on_KS_iff_all_d_ge_4 hd hq0 hq_lt).mp hest with hlt | hgt <;> linarith

/-! ### Part IVb: Exact Z-Channel Blackwell Degradation & Global Two-Sided Lipschitz Continuity -/

/-- **Diagonal Z-Channel Degradation of `edgeChan`:**
Whenever `1 - p₂ = (1 - p₁) * (1 - α)` and `q₂ = q₁ * (1 - α)` (`α ∈ [0, 1]`),
the right factorization `M(p₁, q₁) · [[1 - α, α], [0, 1]] = M(p₂, q₂)` composed with
`degrades_inputMix` yields `Degrades (edgeChan p₁ q₁ c₁) (edgeChan p₂ q₂ c₂)`
whenever `Degrades c₁ c₂` (allowing `p₁ < p₂` with `q₁ > q₂`!). -/
lemma degrades_edgeChan_zChannel {α_out β_out : Type*} [Fintype α_out] [Fintype β_out]
    {p₁ q₁ p₂ q₂ a : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1)
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hP_fac : 1 - p₂ = (1 - p₁) * (1 - a)) (hQ_fac : q₂ = q₁ * (1 - a))
    {c₁ : BinChan α_out} {c₂ : BinChan β_out} (h : Degrades c₁ c₂) :
    Degrades (edgeChan hp₁0 hp₁1 hq₁0 hq₁1 c₁) (edgeChan hp₂0 hp₂1 hq₂0 hq₂1 c₂) := by
  let c₂mix : BinChan β_out := edgeChan ha0 ha1 le_rfl (by norm_num) c₂
  have hmix : Degrades c₂ c₂mix :=
    degrades_inputMix c₂ ha0 le_rfl (by linarith) c₂mix
      (fun _ => rfl) (fun y => by change 0 * c₂.P y + (1 - 0) * c₂.Q y = _; ring)
  have hstep : Degrades (edgeChan hp₁0 hp₁1 hq₁0 hq₁1 c₁)
      (edgeChan hp₁0 hp₁1 hq₁0 hq₁1 c₂mix) :=
    degrades_edgeChan hp₁0 hp₁1 hq₁0 hq₁1 (degrades_trans h hmix)
  have heq : Degrades (edgeChan hp₁0 hp₁1 hq₁0 hq₁1 c₂mix)
      (edgeChan hp₂0 hp₂1 hq₂0 hq₂1 c₂) := by
    refine degrades_of_equiv (Equiv.refl β_out) ?_ ?_
    · intro y
      change (1 - p₂) * c₂.P y + p₂ * c₂.Q y =
        (1 - p₁) * ((1 - a) * c₂.P y + a * c₂.Q y) + p₁ * (0 * c₂.P y + (1 - 0) * c₂.Q y)
      have hp₂_eq : p₂ = 1 - (1 - p₁) * (1 - a) := by linarith
      rw [hP_fac, hp₂_eq]; ring
    · intro y
      change q₂ * c₂.P y + (1 - q₂) * c₂.Q y =
        q₁ * ((1 - a) * c₂.P y + a * c₂.Q y) + (1 - q₁) * (0 * c₂.P y + (1 - 0) * c₂.Q y)
      rw [hQ_fac]; ring
  exact degrades_trans hstep heq

/-- **All-`d` Diagonal Z-Channel Tree Degradation:**
Under `1 - p₂ = (1 - p₁) * (1 - α)` and `q₂ = q₁ * (1 - α)`,
`Degrades (exactDTreeChan d p₁ q₁ n) (exactDTreeChan d p₂ q₂ n)` for every depth `n : ℕ`. -/
theorem degrades_exactDTreeChan_of_zChannel (d : ℕ) {p₁ q₁ p₂ q₂ a : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1)
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hP_fac : 1 - p₂ = (1 - p₁) * (1 - a)) (hQ_fac : q₂ = q₁ * (1 - a)) :
    ∀ n : ℕ, Degrades (exactDTreeChan d hp₁0 hp₁1 hq₁0 hq₁1 n)
      (exactDTreeChan d hp₂0 hp₂1 hq₂0 hq₂1 n) := by
  intro n
  induction n with
  | zero => exact degrades_exactDTreeChan_zero d hp₁0 hp₁1 hq₁0 hq₁1 _
  | succ n ih =>
      have hL := (degrades_exactDTreeChan_succ_iff d hp₁0 hp₁1 hq₁0 hq₁1 n).1
      have hM := degrades_prodChanD d
        (degrades_edgeChan_zChannel hp₁0 hp₁1 hq₁0 hq₁1 hp₂0 hp₂1 hq₂0 hq₂1
          ha0 ha1 hP_fac hQ_fac ih)
      have hR := (degrades_exactDTreeChan_succ_iff d hp₂0 hp₂1 hq₂0 hq₂1 n).2
      exact degrades_trans (degrades_trans hL hM) hR

/-- **All-`d` Diagonal Z-Channel Transfer of `EstimableD`:** -/
theorem estimableD_of_zChannel {d : ℕ} {p₁ q₁ p₂ q₂ a : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1)
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hP_fac : 1 - p₂ = (1 - p₁) * (1 - a)) (hQ_fac : q₂ = q₁ * (1 - a))
    (h : EstimableD d p₂ q₂) : EstimableD d p₁ q₁ := by
  rcases h with ⟨ε, hε, htv⟩
  refine ⟨ε, hε, fun n => (htv n).trans ?_⟩
  rw [← chanTV_exactDTreeChan d hp₁0 hp₁1 hq₁0 hq₁1 n,
      ← chanTV_exactDTreeChan d hp₂0 hp₂1 hq₂0 hq₂1 n]
  exact chanTV_le_of_degrades
    (degrades_exactDTreeChan_of_zChannel d hp₁0 hp₁1 hq₁0 hq₁1 hp₂0 hp₂1 hq₂0 hq₂1
      ha0 ha1 hP_fac hQ_fac n)

private lemma pCritD_nonneg_all (d : ℕ) (q : ℝ) : 0 ≤ pCritD d q := by
  by_cases hne : ({ p : ℝ | 0 ≤ p ∧ p ≤ 1 - q ∧ EstimableD d p q }).Nonempty
  · obtain ⟨p, hp⟩ := hne
    have hbdd : BddAbove { p : ℝ | 0 ≤ p ∧ p ≤ 1 - q ∧ EstimableD d p q } :=
      ⟨1 - q, fun _ h => h.2.1⟩
    exact hp.1.trans (le_csSup hbdd hp)
  · unfold pCritD
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

private lemma pCritD_antitone_Ioo (d : ℕ) {q₁ q₂ : ℝ}
    (hq₁0 : 0 ≤ q₁) (hq_le : q₁ ≤ q₂) : pCritD d q₂ ≤ pCritD d q₁ := by
  by_cases hne₂ : ({ p : ℝ | 0 ≤ p ∧ p ≤ 1 - q₂ ∧ EstimableD d p q₂ }).Nonempty
  · have hbdd₁ : BddAbove { p : ℝ | 0 ≤ p ∧ p ≤ 1 - q₁ ∧ EstimableD d p q₁ } :=
      ⟨1 - q₁, fun _ h => h.2.1⟩
    apply csSup_le hne₂
    rintro p ⟨hp0, hp_le, hest⟩
    exact le_csSup hbdd₁ ⟨hp0, by linarith,
      estimableD_mono hp0 hq₁0 le_rfl hq_le (by linarith) hest⟩
  · unfold pCritD
    rw [Set.not_nonempty_iff_eq_empty.mp hne₂, Real.sSup_empty]
    exact pCritD_nonneg_all d q₁

/-- **MAIN THEOREM 1.2D (Global Upper Lipschitz Bound on `(0, 1)`, All `d ≥ 1`):**
For EVERY `d : ℕ` and EVERY `0 < q₁ ≤ q₂ < 1`:
`0 ≤ pCritD d q₁ - pCritD d q₂ ≤ ((1 - pCritD d q₁) / q₁) * (q₂ - q₁)`.
In particular, `pCritD d` is **both left- and right-continuous** (locally Lipschitz with
explicit constant `1 / min q₁ q₂`) across the ENTIRE open interval `(0, 1)`! -/
theorem pCritD_sub_le_lipschitz_all_d (d : ℕ) {q₁ q₂ : ℝ}
    (hq₁0 : 0 < q₁) (hq_le : q₁ ≤ q₂) (hq₂1 : q₂ < 1) :
    0 ≤ pCritD d q₁ - pCritD d q₂ ∧
    pCritD d q₁ - pCritD d q₂ ≤ ((1 - pCritD d q₁) / q₁) * (q₂ - q₁) := by
  have hq₂0 : 0 < q₂ := lt_of_lt_of_le hq₁0 hq_le
  have hanti : pCritD d q₂ ≤ pCritD d q₁ := pCritD_antitone_Ioo d hq₁0.le hq_le
  refine ⟨sub_nonneg.mpr hanti, ?_⟩
  suffices hmain : 1 - (1 - pCritD d q₁) * (q₂ / q₁) ≤ pCritD d q₂ by
    have heq : pCritD d q₁ - (1 - (1 - pCritD d q₁) * (q₂ / q₁)) =
        ((1 - pCritD d q₁) / q₁) * (q₂ - q₁) := by
      field_simp [hq₁0.ne']; ring
    linarith
  have hbdd₂ : BddAbove { p : ℝ | 0 ≤ p ∧ p ≤ 1 - q₂ ∧ EstimableD d p q₂ } :=
    ⟨1 - q₂, fun _ h => h.2.1⟩
  have hpc₁_nn : 0 ≤ pCritD d q₁ := pCritD_nonneg_all d q₁
  rcases eq_or_lt_of_le hpc₁_nn with hpc₁_zero | hpc₁_pos
  · have hq_ratio : 1 ≤ q₂ / q₁ := (one_le_div hq₁0).mpr hq_le
    have hpc₂_nn : 0 ≤ pCritD d q₂ := pCritD_nonneg_all d q₂
    rw [← hpc₁_zero]
    linarith
  · have hstep_mem : ∀ p₀ : ℝ, 0 ≤ p₀ → p₀ ≤ 1 - q₁ → EstimableD d p₀ q₁ →
        1 - (1 - p₀) * (q₂ / q₁) ≤ pCritD d q₂ := by
      intro p₀ hp₀0 hp₀_le hest₀
      set pm : ℝ := 1 - (1 - p₀) * (q₂ / q₁)
      rcases lt_or_ge pm 0 with hpm_neg | hpm_nn
      · exact le_trans hpm_neg.le (pCritD_nonneg_all d q₂)
      · have hpm_le_1mq₂ : pm ≤ 1 - q₂ := by
          dsimp [pm]
          have h1 : q₂ ≤ (1 - p₀) * (q₂ / q₁) := by
            have := mul_le_mul_of_nonneg_right (show q₁ ≤ 1 - p₀ by linarith)
              (div_nonneg hq₂0.le hq₁0.le)
            rwa [mul_div_cancel₀ _ hq₁0.ne'] at this
          linarith
        have ha0 : 0 ≤ 1 - q₁ / q₂ := by
          have : q₁ / q₂ ≤ 1 := (div_le_one hq₂0).mpr hq_le
          linarith
        have ha1 : 1 - q₁ / q₂ ≤ 1 := by
          have : 0 ≤ q₁ / q₂ := div_nonneg hq₁0.le hq₂0.le
          linarith
        have hP_fac : 1 - p₀ = (1 - pm) * (1 - (1 - q₁ / q₂)) := by
          dsimp [pm]; field_simp [hq₁0.ne', hq₂0.ne']; ring
        have hQ_fac : q₁ = q₂ * (1 - (1 - q₁ / q₂)) := by
          field_simp [hq₂0.ne']; ring
        have hest_pm : EstimableD d pm q₂ :=
          estimableD_of_zChannel hpm_nn (by linarith) hq₂0.le hq₂1.le
            hp₀0 (by linarith) hq₁0.le (by linarith) ha0 ha1 hP_fac hQ_fac hest₀
        exact le_csSup hbdd₂ ⟨hpm_nn, hpm_le_1mq₂, hest_pm⟩
    by_contra hlt
    push Not at hlt
    have hne₁ : ({ p : ℝ | 0 ≤ p ∧ p ≤ 1 - q₁ ∧ EstimableD d p q₁ }).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have : pCritD d q₁ = 0 := by unfold pCritD; rw [hempty, Real.sSup_empty]
      linarith
    set gap : ℝ := (1 - (1 - pCritD d q₁) * (q₂ / q₁)) - pCritD d q₂
    have hgap_pos : 0 < gap := sub_pos.mpr hlt
    have hδ_pos : 0 < gap * (q₁ / q₂) := by positivity
    obtain ⟨p₀, ⟨hp₀0, hp₀_le, hest₀⟩, hp₀_gt⟩ :=
      exists_lt_of_lt_csSup hne₁ (show pCritD d q₁ - gap * (q₁ / q₂) < pCritD d q₁ by linarith)
    have hle := hstep_mem p₀ hp₀0 hp₀_le hest₀
    have hmul : (pCritD d q₁ - p₀) * (q₂ / q₁) < gap := by
      have h1 : pCritD d q₁ - p₀ < gap * (q₁ / q₂) := by linarith
      have h2 := mul_lt_mul_of_pos_right h1 (div_pos hq₂0 hq₁0)
      have hcancel : gap * (q₁ / q₂) * (q₂ / q₁) = gap := by
        field_simp [hq₁0.ne', hq₂0.ne']
      linarith
    dsimp [gap] at hmul
    linarith

/-- **MAIN THEOREM 1.2E (Global Strict-Slope Lower Bound & Strict Monotonicity, All `d ≥ 1`):**
For EVERY `d : ℕ` and EVERY `0 < q₁ ≤ q₂ < 1`:
`(pCritD d q₂ / (1 - q₂)) * (q₂ - q₁) ≤ pCritD d q₁ - pCritD d q₂`.
In particular, `pCritD d` is **strictly decreasing** on `(0, 1 - 1 / √d)` for every `d ≥ 2`! -/
theorem pCritD_sub_ge_strict_all_d (d : ℕ) {q₁ q₂ : ℝ}
    (hq₁0 : 0 < q₁) (hq_le : q₁ ≤ q₂) (hq₂1 : q₂ < 1) :
    (pCritD d q₂ / (1 - q₂)) * (q₂ - q₁) ≤ pCritD d q₁ - pCritD d q₂ := by
  have h1mq₁ : 0 < 1 - q₁ := by linarith
  have h1mq₂ : 0 < 1 - q₂ := by linarith
  suffices hmain : pCritD d q₂ * ((1 - q₁) / (1 - q₂)) ≤ pCritD d q₁ by
    have heq : pCritD d q₂ * ((1 - q₁) / (1 - q₂)) - pCritD d q₂ =
        (pCritD d q₂ / (1 - q₂)) * (q₂ - q₁) := by
      field_simp [h1mq₂.ne']; ring
    linarith
  have hbdd₁ : BddAbove { p : ℝ | 0 ≤ p ∧ p ≤ 1 - q₁ ∧ EstimableD d p q₁ } :=
    ⟨1 - q₁, fun _ h => h.2.1⟩
  rcases eq_or_lt_of_le (pCritD_nonneg_all d q₂) with hpc₂_zero | hpc₂_pos
  · rw [← hpc₂_zero, zero_mul]; exact pCritD_nonneg_all d q₁
  · have hstep_mem : ∀ p₀ : ℝ, 0 ≤ p₀ → p₀ ≤ 1 - q₂ → EstimableD d p₀ q₂ →
        p₀ * ((1 - q₁) / (1 - q₂)) ≤ pCritD d q₁ := by
      intro p₀ hp₀0 hp₀_le hest₀
      set pp : ℝ := p₀ * ((1 - q₁) / (1 - q₂))
      have hpp_nn : 0 ≤ pp := by dsimp [pp]; positivity
      have hpp_le : pp ≤ 1 - q₁ := by
        dsimp [pp]
        have := mul_le_mul_of_nonneg_right hp₀_le (div_nonneg h1mq₁.le h1mq₂.le)
        rwa [mul_div_cancel₀ _ h1mq₂.ne'] at this
      have ha0 : 0 ≤ 1 - (1 - q₂) / (1 - q₁) := by
        have : (1 - q₂) / (1 - q₁) ≤ 1 := (div_le_one h1mq₁).mpr (by linarith)
        linarith
      have ha1 : 1 - (1 - q₂) / (1 - q₁) ≤ 1 := by
        have : 0 ≤ (1 - q₂) / (1 - q₁) := div_nonneg h1mq₂.le h1mq₁.le
        linarith
      have hP_fac : 1 - q₂ = (1 - q₁) * (1 - (1 - (1 - q₂) / (1 - q₁))) := by
        field_simp [h1mq₁.ne']; ring
      have hQ_fac : p₀ = pp * (1 - (1 - (1 - q₂) / (1 - q₁))) := by
        dsimp [pp]; field_simp [h1mq₁.ne', h1mq₂.ne']; ring
      have hest_swap : EstimableD d q₂ p₀ := (estimableD_swap d p₀ q₂).mpr hest₀
      have hest_pp_swap : EstimableD d q₁ pp :=
        estimableD_of_zChannel hq₁0.le (by linarith) hpp_nn (by linarith)
          (by linarith) hq₂1.le hp₀0 (by linarith) ha0 ha1 hP_fac hQ_fac hest_swap
      have hest_pp : EstimableD d pp q₁ := (estimableD_swap d pp q₁).mp hest_pp_swap
      exact le_csSup hbdd₁ ⟨hpp_nn, hpp_le, hest_pp⟩
    by_contra hlt
    push Not at hlt
    have hne₂ : ({ p : ℝ | 0 ≤ p ∧ p ≤ 1 - q₂ ∧ EstimableD d p q₂ }).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have : pCritD d q₂ = 0 := by unfold pCritD; rw [hempty, Real.sSup_empty]
      linarith
    set gap : ℝ := pCritD d q₂ * ((1 - q₁) / (1 - q₂)) - pCritD d q₁
    have hgap_pos : 0 < gap := sub_pos.mpr hlt
    have hδ_pos : 0 < gap * ((1 - q₂) / (1 - q₁)) := by positivity
    obtain ⟨p₀, ⟨hp₀0, hp₀_le, hest₀⟩, hp₀_gt⟩ :=
      exists_lt_of_lt_csSup hne₂
        (show pCritD d q₂ - gap * ((1 - q₂) / (1 - q₁)) < pCritD d q₂ by linarith)
    have hle := hstep_mem p₀ hp₀0 hp₀_le hest₀
    have hmul : (pCritD d q₂ - p₀) * ((1 - q₁) / (1 - q₂)) < gap := by
      have h1 : pCritD d q₂ - p₀ < gap * ((1 - q₂) / (1 - q₁)) := by linarith
      have h2 := mul_lt_mul_of_pos_right h1 (div_pos h1mq₁ h1mq₂)
      have hcancel : gap * ((1 - q₂) / (1 - q₁)) * ((1 - q₁) / (1 - q₂)) = gap := by
        field_simp [h1mq₁.ne', h1mq₂.ne']
      linarith
    dsimp [gap] at hmul
    linarith

/-- **MAIN THEOREM 1.2F (Unconditional Two-Sided Continuity Everywhere on `(0, 1)`, All `d ≥ 1`):**
For EVERY branching degree `d : ℕ` and EVERY `q₀ ∈ (0, 1)` (covering the ENTIRE open curved wing
`(0, q*_d)`, the tricritical point `q*_d`, the KS segment, and the upper mirror wing),
`pCritD d` is **two-sided continuous** (in fact locally `(2 / q₀)`-Lipschitz) at `q₀`! -/
theorem continuousAt_pCritD_all_d (d : ℕ) {q₀ : ℝ} (hq₀0 : 0 < q₀) (hq₀1 : q₀ < 1) :
    ContinuousAt (pCritD d) q₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set δ : ℝ := min (q₀ / 2) (min ((1 - q₀) / 2) (ε * q₀ / 4))
  have hδ_pos : 0 < δ := lt_min (half_pos hq₀0) (lt_min (by linarith) (by positivity))
  refine ⟨δ, hδ_pos, fun q hq => ?_⟩
  rw [Real.dist_eq, abs_lt] at hq
  have hδ1 : δ ≤ q₀ / 2 := min_le_left _ _
  have hδ2 : δ ≤ (1 - q₀) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ3 : δ ≤ ε * q₀ / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hq_ge : q₀ / 2 < q := by linarith
  have hq_pos : 0 < q := by linarith
  have hq_lt1 : q < 1 := by linarith
  rw [Real.dist_eq]
  rcases le_total q q₀ with hle | hge
  · have ⟨h0, hlip⟩ := pCritD_sub_le_lipschitz_all_d d hq_pos hle hq₀1
    have hpc_nn : 0 ≤ pCritD d q := pCritD_nonneg_all d q
    have h1 : (1 - pCritD d q) / q ≤ 2 / q₀ := by
      rw [div_le_div_iff₀ hq_pos hq₀0]; nlinarith
    have h2 : pCritD d q - pCritD d q₀ ≤ (2 / q₀) * (q₀ - q) :=
      le_trans hlip (mul_le_mul_of_nonneg_right h1 (by linarith))
    have h3 : (2 / q₀) * (q₀ - q) < ε := by
      have : (2 / q₀) * (q₀ - q) < (2 / q₀) * δ := mul_lt_mul_of_pos_left (by linarith) (by positivity)
      have h4 : (2 / q₀) * δ ≤ (2 / q₀) * (ε * q₀ / 4) :=
        mul_le_mul_of_nonneg_left hδ3 (by positivity)
      have h5 : (2 / q₀) * (ε * q₀ / 4) = ε / 2 := by field_simp [hq₀0.ne']; ring
      linarith
    rw [abs_of_nonneg h0]; linarith
  · have ⟨h0, hlip⟩ := pCritD_sub_le_lipschitz_all_d d hq₀0 hge hq_lt1
    have hpc_nn : 0 ≤ pCritD d q₀ := pCritD_nonneg_all d q₀
    have h1 : (1 - pCritD d q₀) / q₀ ≤ 2 / q₀ := by
      rw [div_le_div_iff₀ hq₀0 hq₀0]; nlinarith
    have h2 : pCritD d q₀ - pCritD d q ≤ (2 / q₀) * (q - q₀) :=
      le_trans hlip (mul_le_mul_of_nonneg_right h1 (by linarith))
    have h3 : (2 / q₀) * (q - q₀) < ε := by
      have : (2 / q₀) * (q - q₀) < (2 / q₀) * δ := mul_lt_mul_of_pos_left (by linarith) (by positivity)
      have h4 : (2 / q₀) * δ ≤ (2 / q₀) * (ε * q₀ / 4) :=
        mul_le_mul_of_nonneg_left hδ3 (by positivity)
      have h5 : (2 / q₀) * (ε * q₀ / 4) = ε / 2 := by field_simp [hq₀0.ne']; ring
      linarith
    rw [abs_sub_comm, abs_of_nonneg h0]; linarith

/-- **Global Continuity on `(0, 1)` (All `d ≥ 1`):** -/
theorem continuousOn_pCritD_all_d (d : ℕ) :
    ContinuousOn (pCritD d) (Set.Ioo 0 1) := fun _ hq =>
  (continuousAt_pCritD_all_d d hq.1 hq.2).continuousWithinAt

/-- **Strict Antitonicity on `(0, 1 - 1 / √d)` (All `d ≥ 2`):** -/
theorem pCritD_strictAnti_all_d {d : ℕ} (hd : 2 ≤ d) {q₁ q₂ : ℝ}
    (hq₁0 : 0 < q₁) (hq_lt : q₁ < q₂) (hq₂_ks : q₂ < 1 - 1 / Real.sqrt (d : ℝ)) :
    pCritD d q₂ < pCritD d q₁ := by
  have hq₂0 : 0 < q₂ := lt_trans hq₁0 hq_lt
  have hq₂1 : q₂ < 1 := by
    have : 0 < 1 / Real.sqrt (d : ℝ) := div_pos one_pos (by linarith [sqrt_d_gt_one hd])
    linarith
  have hpos := pCritD_pos hd hq₂0 hq₂_ks
  have hlb := pCritD_sub_ge_strict_all_d d hq₁0 hq_lt.le hq₂1
  have hstrict : 0 < (pCritD d q₂ / (1 - q₂)) * (q₂ - q₁) :=
    mul_pos (div_pos hpos (by linarith)) (sub_pos.mpr hq_lt)
  linarith

/-! ### Part V: Exact Equivalence `DTree 2 n ≃ BinTree n` & Unconditional `d = 2` Continuity -/

/-- Canonical structural equivalence between `DTree 2 n` and `BinTree n`. -/
def dTree2EquivBinTree : (n : ℕ) → DTree 2 n ≃ BinTree n
  | 0 =>
      { toFun | .leaf b => .leaf b
        invFun | .leaf b => .leaf b
        left_inv | .leaf _ => rfl
        right_inv | .leaf _ => rfl }
  | n + 1 =>
      let ih := dTree2EquivBinTree n
      { toFun | .node c => .node (ih (c 0)) (ih (c 1))
        invFun | .node l r => .node (fun i => if i.1 = 0 then ih.symm l else ih.symm r)
        left_inv := fun t => by
          cases t with
          | node c =>
              change DTree.node
                (fun i : Fin 2 => if i.1 = 0 then ih.symm (ih (c 0)) else ih.symm (ih (c 1))) =
                DTree.node c
              congr 1; funext i; fin_cases i <;> simp
        right_inv := fun t => by
          cases t with
          | node l r =>
              change BinTree.node (ih (ih.symm l)) (ih (ih.symm r)) = BinTree.node l r
              simp }

lemma probDTree2_eq_probTree (p q : ℝ) :
    ∀ (n : ℕ) (r : Bit) (t : DTree 2 n),
      probDTree 2 p q n r t = probTree p q n r (dTree2EquivBinTree n t)
  | 0, r, .leaf b => rfl
  | n + 1, r, .node c => by
      simp only [probDTree, dTree2EquivBinTree, Equiv.coe_fn_mk, probTree, Fin.prod_univ_two]
      have h0 := probDTree2_eq_probTree p q n .zero (c 0)
      have h1 := probDTree2_eq_probTree p q n .one (c 0)
      have h2 := probDTree2_eq_probTree p q n .zero (c 1)
      have h3 := probDTree2_eq_probTree p q n .one (c 1)
      cases r <;> simp only [childProb, h0, h1, h2, h3]

lemma tvDistD_two_eq_tvDist (p q : ℝ) (n : ℕ) : tvDistD 2 p q n = tvDist p q n := by
  unfold tvDistD tvDist
  congr 1
  refine Fintype.sum_equiv (dTree2EquivBinTree n) _ _ fun t => ?_
  rw [probDTree2_eq_probTree p q n .zero t, probDTree2_eq_probTree p q n .one t]

lemma estimableD_two_iff_estimable (p q : ℝ) : EstimableD 2 p q ↔ Estimable p q := by
  simp only [EstimableD, Estimable, tvDistD_two_eq_tvDist]

end CataloguedProofsAllD.BlackwellContinuityAllD
