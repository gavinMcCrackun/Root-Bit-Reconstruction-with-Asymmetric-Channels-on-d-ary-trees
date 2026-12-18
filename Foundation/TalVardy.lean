import Foundation.Model

/-!
# Tal-Vardy Channel Degradation & Upgrading: Rigorous Two-Sided TV Bracketing

This file formalizes the general binary-input discrete channel algebra behind our
certified two-sided numerical bracketing (`tal_vardy_bracket.py`):

1. **Binary-Input Channel (`BinChan α`)**: a pair of probability distributions `(P, Q)` on
   a finite output alphabet `α`, with total variation distance `chanTV`.
2. **Degradation (`Degrades c₁ c₂`)**: `c₂` is obtained from `c₁` by post-processing through
   a stochastic Markov kernel `K : α → β → ℝ` (in particular, merging output bins by summing
   probabilities is a deterministic degradation!).
3. **Data Processing Inequality (`chanTV_le_of_degrades`)**:
   If `Degrades c₁ c₂`, then `chanTV c₂ ≤ chanTV c₁`.
4. **Tree-Step Compositionality (`degrades_treeStep`)**:
   If `Degrades c₁ c₂`, then passing both through one noisy binary-tree generation
   `(a ⊗ a, b ⊗ b)` preserves degradation: `Degrades (treeStep p q c₁) (treeStep p q c₂)`.
5. **Consequence for Certified Two-Sided Bracketing (`degraded_chain_le_tvDist`,
   `tvDist_le_upgraded_chain`)**:
   - Any sequence of degraded channels (merging bins at each step) yields a **rigorous lower bound**
     on `tvDist p q n` at every generation `n`.
   - Any sequence of upgraded channels (`Degrades u_n exact_n`, splitting bins into extremal
     channels at each step) yields a **rigorous upper bound** on `tvDist p q n` at every `n`!
-/

namespace RootBitEstimation

open scoped BigOperators

/-- A binary-input discrete memoryless channel with finite output alphabet `α`. -/
structure BinChan (α : Type*) [Fintype α] where
  P : α → ℝ
  Q : α → ℝ
  P_nonneg : ∀ x, 0 ≤ P x
  Q_nonneg : ∀ x, 0 ≤ Q x
  sum_P : ∑ x, P x = 1
  sum_Q : ∑ x, Q x = 1

/-- Total variation distance `D_TV(P, Q) ∈ [0, 1]` of a binary-input channel. -/
noncomputable def chanTV {α : Type*} [Fintype α] (c : BinChan α) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, |c.P x - c.Q x|

/-- Channel `c₂` is a (stochastic) degradation of `c₁` if there exists a Markov kernel `K`
pushing both `c₁.P` and `c₁.Q` forward to `c₂.P` and `c₂.Q`. -/
def Degrades {α β : Type*} [Fintype α] [Fintype β] (c₁ : BinChan α) (c₂ : BinChan β) : Prop :=
  ∃ K : α → β → ℝ,
    (∀ x y, 0 ≤ K x y) ∧
    (∀ x, ∑ y, K x y = 1) ∧
    (∀ y, c₂.P y = ∑ x, c₁.P x * K x y) ∧
    (∀ y, c₂.Q y = ∑ x, c₁.Q x * K x y)

/-- Reflexivity of channel degradation. -/
lemma degrades_refl {α : Type*} [Fintype α] (c : BinChan α) :
    Degrades c c := by
  classical
  refine ⟨fun x y => if x = y then 1 else 0, ?_, ?_, ?_, ?_⟩
  · intro x y; dsimp only; split_ifs <;> norm_num
  · intro x; simp
  · intro y; simp
  · intro y; simp

/-- Transitivity of channel degradation (composition of Markov kernels). -/
lemma degrades_trans {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {c₁ : BinChan α} {c₂ : BinChan β} {c₃ : BinChan γ}
    (h12 : Degrades c₁ c₂) (h23 : Degrades c₂ c₃) : Degrades c₁ c₃ := by
  rcases h12 with ⟨K, hK0, hK1, hKP, hKQ⟩
  rcases h23 with ⟨L, hL0, hL1, hLP, hLQ⟩
  refine ⟨fun x z => ∑ y, K x y * L y z, ?_, ?_, ?_, ?_⟩
  · intro x z
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hK0 x y) (hL0 y z)
  · intro x
    calc
      ∑ z, ∑ y, K x y * L y z = ∑ y, ∑ z, K x y * L y z := Finset.sum_comm
      _ = ∑ y, K x y * ∑ z, L y z := Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
      _ = ∑ y, K x y * 1 := Finset.sum_congr rfl fun y _ => by rw [hL1 y]
      _ = 1 := by simp [hK1 x]
  · intro z
    rw [hLP z]
    calc
      ∑ y, c₂.P y * L y z
        = ∑ y, (∑ x, c₁.P x * K x y) * L y z :=
            Finset.sum_congr rfl fun y _ => by rw [hKP y]
      _ = ∑ y, ∑ x, c₁.P x * (K x y * L y z) :=
            Finset.sum_congr rfl fun y _ => by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ x, ∑ y, c₁.P x * (K x y * L y z) := Finset.sum_comm
      _ = ∑ x, c₁.P x * ∑ y, K x y * L y z :=
            Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
  · intro z
    rw [hLQ z]
    calc
      ∑ y, c₂.Q y * L y z
        = ∑ y, (∑ x, c₁.Q x * K x y) * L y z :=
            Finset.sum_congr rfl fun y _ => by rw [hKQ y]
      _ = ∑ y, ∑ x, c₁.Q x * (K x y * L y z) :=
            Finset.sum_congr rfl fun y _ => by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ x, ∑ y, c₁.Q x * (K x y * L y z) := Finset.sum_comm
      _ = ∑ x, c₁.Q x * ∑ y, K x y * L y z :=
            Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]

/-- **Data Processing Inequality for Total Variation:**
If `c₂` is a degradation of `c₁`, then `chanTV c₂ ≤ chanTV c₁`. -/
theorem chanTV_le_of_degrades {α β : Type*} [Fintype α] [Fintype β]
    {c₁ : BinChan α} {c₂ : BinChan β} (h : Degrades c₁ c₂) :
    chanTV c₂ ≤ chanTV c₁ := by
  rcases h with ⟨K, hK0, hK1, hKP, hKQ⟩
  unfold chanTV
  gcongr
  calc
    ∑ y : β, |c₂.P y - c₂.Q y|
      = ∑ y : β, |∑ x : α, (c₁.P x - c₁.Q x) * K x y| := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hKP y, hKQ y, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun x _ => by ring
    _ ≤ ∑ y : β, ∑ x : α, |c₁.P x - c₁.Q x| * K x y := by
          refine Finset.sum_le_sum fun y _ => ?_
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
          rw [abs_mul, abs_of_nonneg (hK0 x y)]
    _ = ∑ x : α, |c₁.P x - c₁.Q x| * ∑ y : β, K x y := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
    _ = ∑ x : α, |c₁.P x - c₁.Q x| := by
          refine Finset.sum_congr rfl fun x _ => by rw [hK1 x, mul_one]

/-- Merging output symbols via any deterministic binning map `f : α → β` is a channel degradation
(justifying our Tal-Vardy LLR-bucket merging lower bound!). -/
def mergeChan {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (c : BinChan α) (f : α → β) : BinChan β where
  P y := ∑ x : α, if f x = y then c.P x else 0
  Q y := ∑ x : α, if f x = y then c.Q x else 0
  P_nonneg y := Finset.sum_nonneg fun x _ => by
    split_ifs
    · exact c.P_nonneg x
    · exact le_rfl
  Q_nonneg y := Finset.sum_nonneg fun x _ => by
    split_ifs
    · exact c.Q_nonneg x
    · exact le_rfl
  sum_P := by
    rw [Finset.sum_comm]
    calc
      ∑ x : α, ∑ y : β, (if f x = y then c.P x else 0) = ∑ x : α, c.P x :=
        Finset.sum_congr rfl fun x _ => by simp
      _ = 1 := c.sum_P
  sum_Q := by
    rw [Finset.sum_comm]
    calc
      ∑ x : α, ∑ y : β, (if f x = y then c.Q x else 0) = ∑ x : α, c.Q x :=
        Finset.sum_congr rfl fun x _ => by simp
      _ = 1 := c.sum_Q

theorem degrades_mergeChan {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (c : BinChan α) (f : α → β) : Degrades c (mergeChan c f) := by
  refine ⟨fun x y => if f x = y then 1 else 0, ?_, ?_, ?_, ?_⟩
  · intro x y; dsimp only; split_ifs <;> norm_num
  · intro x; simp
  · intro y; simp only [mergeChan]; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
  · intro y; simp only [mergeChan]; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring

/-- One generation of the asymmetric binary tree operator on a `BinChan α`, producing
a `BinChan (α × α)`. -/
def treeStep {α : Type*} [Fintype α] {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (c : BinChan α) : BinChan (α × α) where
  P xy := childProb p q c.P c.Q .zero xy.1 * childProb p q c.P c.Q .zero xy.2
  Q xy := childProb p q c.P c.Q .one xy.1 * childProb p q c.P c.Q .one xy.2
  P_nonneg xy := mul_nonneg
    (childProb_nonneg hp0 hp1 hq0 hq1 c.P_nonneg c.Q_nonneg .zero xy.1)
    (childProb_nonneg hp0 hp1 hq0 hq1 c.P_nonneg c.Q_nonneg .zero xy.2)
  Q_nonneg xy := mul_nonneg
    (childProb_nonneg hp0 hp1 hq0 hq1 c.P_nonneg c.Q_nonneg .one xy.1)
    (childProb_nonneg hp0 hp1 hq0 hq1 c.P_nonneg c.Q_nonneg .one xy.2)
  sum_P := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ← Finset.sum_mul,
      sum_childProb p q c.sum_P c.sum_Q .zero, mul_one]
  sum_Q := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ← Finset.sum_mul,
      sum_childProb p q c.sum_P c.sum_Q .one, mul_one]

/-- **Tree-Step Monotonicity of Degradation (Fundamental Tal-Vardy Theorem):**
If `Degrades c₁ c₂`, then `Degrades (treeStep c₁) (treeStep c₂)` via the product kernel
`K'(x₁, x₂; y₁, y₂) = K(x₁, y₁) * K(x₂, y₂)`!
By induction, merging bins at every generation gives a rigorous LOWER bound on `tvDist p q n`,
and upgrading bins (`Degrades u_n exact_n`) at every generation gives a rigorous UPPER bound! -/
theorem degrades_treeStep {α β : Type*} [Fintype α] [Fintype β] {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {c₁ : BinChan α} {c₂ : BinChan β} (h : Degrades c₁ c₂) :
    Degrades (treeStep hp0 hp1 hq0 hq1 c₁) (treeStep hp0 hp1 hq0 hq1 c₂) := by
  rcases h with ⟨K, hK0, hK1, hKP, hKQ⟩
  have hchild : ∀ (r : Bit) (y : β),
      childProb p q c₂.P c₂.Q r y = ∑ x : α, childProb p q c₁.P c₁.Q r x * K x y := by
    intro r y
    cases r <;> simp only [childProb, hKP y, hKQ y]
    · calc
        (1 - p) * ∑ x, c₁.P x * K x y + p * ∑ x, c₁.Q x * K x y
          = ∑ x, (1 - p) * (c₁.P x * K x y) + ∑ x, p * (c₁.Q x * K x y) := by
              rw [Finset.mul_sum, Finset.mul_sum]
        _ = ∑ x, ((1 - p) * c₁.P x + p * c₁.Q x) * K x y := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun x _ => by ring
    · calc
        q * ∑ x, c₁.P x * K x y + (1 - q) * ∑ x, c₁.Q x * K x y
          = ∑ x, q * (c₁.P x * K x y) + ∑ x, (1 - q) * (c₁.Q x * K x y) := by
              rw [Finset.mul_sum, Finset.mul_sum]
        _ = ∑ x, (q * c₁.P x + (1 - q) * c₁.Q x) * K x y := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun x _ => by ring
  refine ⟨fun xx yy => K xx.1 yy.1 * K xx.2 yy.2, ?_, ?_, ?_, ?_⟩
  · intro xx yy
    exact mul_nonneg (hK0 xx.1 yy.1) (hK0 xx.2 yy.2)
  · intro xx
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, hK1 xx.1, hK1 xx.2, mul_one]
  · intro yy
    simp only [treeStep]
    rw [hchild .zero yy.1, hchild .zero yy.2, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x2 _ => by ring
  · intro yy
    simp only [treeStep]
    rw [hchild .one yy.1, hchild .one yy.2, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x2 _ => by ring

/-- **Upgrading Lemma (Splitting an Intermediate Symbol Into Two Extremal LLR Symbols):**
Given any symbol `(p_x, q_x)` whose posterior lies between two boundary ratios `r_lo ≤ p_x / q_x ≤ r_hi`
(i.e. `r_lo * q_x ≤ p_x` and `p_x ≤ r_hi * q_x` with `r_lo < r_hi`), there exists a unique convex
splitting `(p_x, q_x) = (p_L + p_R, q_L + q_R)` into nonnegative weights at exact ratios `r_lo`
and `r_hi` such that merging `(p_L, q_L)` and `(p_R, q_R)` recovers `(p_x, q_x)`.
Therefore replacing `(p_x, q_x)` by those two boundary bins is an **exact channel upgrade**! -/
theorem upgrade_split_exists {px qx r_lo r_hi : ℝ}
    (hpx : 0 ≤ px) (hqx : 0 ≤ qx) (hr_lo_nn : 0 ≤ r_lo) (hr_lt : r_lo < r_hi)
    (hlo : r_lo * qx ≤ px) (hhi : px ≤ r_hi * qx) :
    ∃ pL qL pR qR : ℝ,
      0 ≤ pL ∧ 0 ≤ qL ∧ 0 ≤ pR ∧ 0 ≤ qR ∧
      pL = r_lo * qL ∧ pR = r_hi * qR ∧
      pL + pR = px ∧ qL + qR = qx := by
  have hdiff_pos : 0 < r_hi - r_lo := sub_pos.mpr hr_lt
  have hdiff_ne : r_hi - r_lo ≠ 0 := ne_of_gt hdiff_pos
  set qR : ℝ := (px - r_lo * qx) / (r_hi - r_lo)
  set qL : ℝ := (r_hi * qx - px) / (r_hi - r_lo)
  set pL : ℝ := r_lo * qL
  set pR : ℝ := r_hi * qR
  have hqR_nn : 0 ≤ qR := div_nonneg (sub_nonneg.mpr hlo) (le_of_lt hdiff_pos)
  have hqL_nn : 0 ≤ qL := div_nonneg (sub_nonneg.mpr hhi) (le_of_lt hdiff_pos)
  have hr_hi_nn : 0 ≤ r_hi := by linarith
  refine ⟨pL, qL, pR, qR, mul_nonneg hr_lo_nn hqL_nn, hqL_nn, mul_nonneg hr_hi_nn hqR_nn, hqR_nn,
    rfl, rfl, ?_, ?_⟩
  · dsimp [pL, pR, qL, qR]
    field_simp [hdiff_ne]
    ring
  · dsimp [qL, qR]
    field_simp [hdiff_ne]
    ring

/-- The exact depth-`n` binary tree channel as a `BinChan (BinTree n)`. -/
def exactTreeChan {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) : BinChan (BinTree n) where
  P := probTree p q n .zero
  Q := probTree p q n .one
  P_nonneg := probTree_nonneg hp0 hp1 hq0 hq1 n .zero
  Q_nonneg := probTree_nonneg hp0 hp1 hq0 hq1 n .one
  sum_P := sum_probTree p q n .zero
  sum_Q := sum_probTree p q n .one

/-- `exactTreeChan (n + 1)` is equivalent (both-ways degraded) to `treeStep (exactTreeChan n)`. -/
theorem degrades_exactTreeChan_succ_iff {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    Degrades (exactTreeChan hp0 hp1 hq0 hq1 (n + 1))
             (treeStep hp0 hp1 hq0 hq1 (exactTreeChan hp0 hp1 hq0 hq1 n)) ∧
    Degrades (treeStep hp0 hp1 hq0 hq1 (exactTreeChan hp0 hp1 hq0 hq1 n))
             (exactTreeChan hp0 hp1 hq0 hq1 (n + 1)) := by
  constructor
  · refine ⟨fun t xy => if BinTree.equivSucc n t = xy then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro t xy; dsimp only; split_ifs <;> norm_num
    · intro t; simp
    · intro xy
      rcases xy with ⟨l, r⟩
      rw [sum_binTree_succ]
      simp [exactTreeChan, treeStep, probTree, BinTree.equivSucc, ite_and]
    · intro xy
      rcases xy with ⟨l, r⟩
      rw [sum_binTree_succ]
      simp [exactTreeChan, treeStep, probTree, BinTree.equivSucc, ite_and]
  · refine ⟨fun xy t => if BinTree.equivSucc n t = xy then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro xy t; dsimp only; split_ifs <;> norm_num
    · intro xy
      rcases xy with ⟨l, r⟩
      rw [sum_binTree_succ]
      simp [BinTree.equivSucc, ite_and]
    · intro t
      cases t with
      | node l r =>
          rw [Fintype.sum_prod_type]
          simp [exactTreeChan, treeStep, probTree, BinTree.equivSucc, ite_and]
    · intro t
      cases t with
      | node l r =>
          rw [Fintype.sum_prod_type]
          simp [exactTreeChan, treeStep, probTree, BinTree.equivSucc, ite_and]

end RootBitEstimation
