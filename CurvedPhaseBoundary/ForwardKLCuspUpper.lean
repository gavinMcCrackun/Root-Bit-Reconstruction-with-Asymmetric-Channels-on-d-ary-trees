import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Self-Contained Forward-KL Cusp Upper Bound for the $d = 2$ Asymmetric Binary Tree

This module is completely self-contained (zero imports from outside `Mathlib`).
It defines the $d = 2$ asymmetric binary-tree root-bit broadcast process with transition
probabilities `0 → 1` (`p`) and `1 → 0` (`q`), total variation distance `tvDist`,
`Estimable`, and the critical threshold `pCrit q`.

Using exact Forward-KL tensorization, an elementary 3-line Pinsker inequality, and
an elementary pointwise contraction bound across the three regimes `[0, 1]`, `(1, 1/q]`,
and `[1/q, ∞)`, we prove unconditionally:

- `pCrit_le_half_sub_log_bound`: for every `0 < c < Real.log 2 / 2`, there exists `q₀ > 0`
  such that for all `q ∈ (0, q₀)`,
    `pCrit q ≤ 1 / 2 - c / Real.log (1 / q)`.
- `pCrit_le_half_sub_quarter_log`: explicit corollary with `c = 1 / 4`.
-/

namespace Transcendence

open scoped BigOperators

/-! ## 1. Self-Contained $d = 2$ Asymmetric Binary-Tree Broadcast Model -/

/-- Binary spin labels `0` and `1`. -/
inductive Bit : Type
  | zero : Bit
  | one : Bit
  deriving DecidableEq, Repr

instance : Fintype Bit where
  elems := {Bit.zero, Bit.one}
  complete := by
    intro b
    cases b <;> simp

lemma sum_bit {M : Type*} [AddCommMonoid M] (f : Bit → M) :
    ∑ b : Bit, f b = f .zero + f .one := by
  change ({Bit.zero, Bit.one} : Finset Bit).sum f = f .zero + f .one
  simp

/-- Single-edge asymmetric transition probability `Pr[parent → child]`. -/
def trans (p q : ℝ) : Bit → Bit → ℝ
  | .zero, .zero => 1 - p
  | .zero, .one => p
  | .one, .zero => q
  | .one, .one => 1 - q

lemma trans_pos {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (a b : Bit) : 0 < trans p q a b := by
  cases a <;> cases b <;> simp [trans] <;> linarith

lemma sum_trans (p q : ℝ) (a : Bit) : ∑ b : Bit, trans p q a b = 1 := by
  rw [sum_bit]
  cases a <;> simp [trans]

/-- Leaf labelings of the complete binary tree of depth `n`. -/
inductive BinTree : ℕ → Type
  | leaf (b : Bit) : BinTree 0
  | node {n : ℕ} (left right : BinTree n) : BinTree (n + 1)
  deriving DecidableEq, Repr

/-- Equivalence `BinTree 0 ≃ Bit`. -/
def BinTree.equivZero : BinTree 0 ≃ Bit where
  toFun | .leaf b => b
  invFun b := .leaf b
  left_inv | .leaf _ => rfl
  right_inv _ := rfl

/-- Equivalence `BinTree (n + 1) ≃ BinTree n × BinTree n`. -/
def BinTree.equivSucc (n : ℕ) : BinTree (n + 1) ≃ BinTree n × BinTree n where
  toFun | .node l r => (l, r)
  invFun p := .node p.1 p.2
  left_inv | .node _ _ => rfl
  right_inv | (_, _) => rfl

instance instFintypeBinTree : ∀ n : ℕ, Fintype (BinTree n)
  | 0 => Fintype.ofEquiv Bit BinTree.equivZero.symm
  | n + 1 =>
      letI := instFintypeBinTree n
      Fintype.ofEquiv (BinTree n × BinTree n) (BinTree.equivSucc n).symm

lemma sum_binTree_zero {M : Type*} [AddCommMonoid M] (f : BinTree 0 → M) :
    ∑ t : BinTree 0, f t = f (.leaf .zero) + f (.leaf .one) := by
  have h := Fintype.sum_equiv BinTree.equivZero f (fun b => f (.leaf b)) (fun t => by
    cases t; rfl)
  rw [h, sum_bit]

lemma sum_binTree_succ {M : Type*} [AddCommMonoid M] {n : ℕ} (f : BinTree (n + 1) → M) :
    ∑ t : BinTree (n + 1), f t = ∑ l : BinTree n, ∑ r : BinTree n, f (.node l r) := by
  have h := Fintype.sum_equiv (BinTree.equivSucc n) f (fun p => f (.node p.1 p.2)) (fun t => by
    cases t; rfl)
  rw [h, Fintype.sum_prod_type]

/-- One-edge mixture of child distributions `P_0, P_1` conditioned on parent bit `root`. -/
def childProb (p q : ℝ) {α : Type*} (P₀ P₁ : α → ℝ) (root : Bit) (x : α) : ℝ :=
  trans p q root .zero * P₀ x + trans p q root .one * P₁ x

/-- Exact root-conditioned leaf distribution at depth `n`. -/
def probTree (p q : ℝ) : (n : ℕ) → Bit → BinTree n → ℝ
  | 0, r, .leaf b => if r = b then 1 else 0
  | n + 1, r, .node l t =>
      childProb p q (probTree p q n .zero) (probTree p q n .one) r l *
      childProb p q (probTree p q n .zero) (probTree p q n .one) r t

lemma childProb_nonneg {p q : ℝ} {α : Type*} {P₀ P₁ : α → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h0 : ∀ x, 0 ≤ P₀ x) (h1 : ∀ x, 0 ≤ P₁ x) (r : Bit) (x : α) :
    0 ≤ childProb p q P₀ P₁ r x := by
  unfold childProb
  cases r <;> simp [trans] <;> nlinarith [h0 x, h1 x]

lemma childProb_pos_of_pos_sum {p q : ℝ} {α : Type*} {P₀ P₁ : α → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (h0 : ∀ x, 0 ≤ P₀ x) (h1 : ∀ x, 0 ≤ P₁ x) (hpos : ∀ x, 0 < P₀ x + P₁ x)
    (r : Bit) (x : α) : 0 < childProb p q P₀ P₁ r x := by
  unfold childProb
  have ht0 := trans_pos hp0 hp1 hq0 hq1 r .zero
  have ht1 := trans_pos hp0 hp1 hq0 hq1 r .one
  have hx := hpos x
  have h0x := h0 x
  have h1x := h1 x
  rcases lt_or_eq_of_le h0x with h0p | h0e
  · nlinarith
  · have h1p : 0 < P₁ x := by linarith
    nlinarith

lemma probTree_nonneg {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ (n : ℕ) (r : Bit) (t : BinTree n), 0 ≤ probTree p q n r t
  | 0, r, .leaf b => by simp only [probTree]; split_ifs <;> norm_num
  | n + 1, r, .node l t =>
      mul_nonneg
        (childProb_nonneg hp0 hp1 hq0 hq1 (probTree_nonneg hp0 hp1 hq0 hq1 n .zero)
          (probTree_nonneg hp0 hp1 hq0 hq1 n .one) r l)
        (childProb_nonneg hp0 hp1 hq0 hq1 (probTree_nonneg hp0 hp1 hq0 hq1 n .zero)
          (probTree_nonneg hp0 hp1 hq0 hq1 n .one) r t)

lemma probTree_pos_succ {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ (n : ℕ) (r : Bit) (t : BinTree (n + 1)), 0 < probTree p q (n + 1) r t
  | 0, r, .node (.leaf b₁) (.leaf b₂) => by
      have hsum : ∀ x : BinTree 0, 0 < probTree p q 0 .zero x + probTree p q 0 .one x := by
        intro x; cases x with | leaf b => cases b <;> simp [probTree]
      exact mul_pos
        (childProb_pos_of_pos_sum hp0 hp1 hq0 hq1
          (probTree_nonneg hp0.le hp1.le hq0.le hq1.le 0 .zero)
          (probTree_nonneg hp0.le hp1.le hq0.le hq1.le 0 .one) hsum r (.leaf b₁))
        (childProb_pos_of_pos_sum hp0 hp1 hq0 hq1
          (probTree_nonneg hp0.le hp1.le hq0.le hq1.le 0 .zero)
          (probTree_nonneg hp0.le hp1.le hq0.le hq1.le 0 .one) hsum r (.leaf b₂))
  | n + 1, r, .node l t => by
      have hsum : ∀ x : BinTree (n + 1),
          0 < probTree p q (n + 1) .zero x + probTree p q (n + 1) .one x := fun x =>
        add_pos (probTree_pos_succ hp0 hp1 hq0 hq1 n .zero x)
          (probTree_pos_succ hp0 hp1 hq0 hq1 n .one x)
      exact mul_pos
        (childProb_pos_of_pos_sum hp0 hp1 hq0 hq1
          (probTree_nonneg hp0.le hp1.le hq0.le hq1.le (n + 1) .zero)
          (probTree_nonneg hp0.le hp1.le hq0.le hq1.le (n + 1) .one) hsum r l)
        (childProb_pos_of_pos_sum hp0 hp1 hq0 hq1
          (probTree_nonneg hp0.le hp1.le hq0.le hq1.le (n + 1) .zero)
          (probTree_nonneg hp0.le hp1.le hq0.le hq1.le (n + 1) .one) hsum r t)

lemma sum_childProb (p q : ℝ) {α : Type*} [Fintype α] {P₀ P₁ : α → ℝ}
    (h0 : ∑ x, P₀ x = 1) (h1 : ∑ x, P₁ x = 1) (r : Bit) :
    ∑ x, childProb p q P₀ P₁ r x = 1 := by
  unfold childProb
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h0, h1, mul_one, mul_one]
  simpa [sum_bit] using sum_trans p q r

lemma sum_probTree (p q : ℝ) : ∀ (n : ℕ) (r : Bit), ∑ t : BinTree n, probTree p q n r t = 1
  | 0, r => by
      rw [sum_binTree_zero]
      cases r <;> simp [probTree]
  | n + 1, r => by
      rw [sum_binTree_succ]
      simp only [probTree, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [sum_childProb p q (sum_probTree p q n .zero) (sum_probTree p q n .one) r, mul_one]

/-- Total variation distance between depth-`n` root-`0` and root-`1` leaf distributions. -/
noncomputable def tvDist (p q : ℝ) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ t : BinTree n, |probTree p q n .zero t - probTree p q n .one t|

/-- Root bit reconstruction is possible at `(p, q)` iff `tvDist p q n` stays uniformly positive. -/
def Estimable (p q : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, ε ≤ tvDist p q n

/-- The critical reconstruction boundary `p_crit(q)` on `[0, 1/2]`. -/
noncomputable def pCrit (q : ℝ) : ℝ :=
  sSup {p : ℝ | 0 ≤ p ∧ p ≤ 1 / 2 ∧ Estimable p q}

lemma pCrit_le_of_not_estimable_above {q p₀ : ℝ} (hp₀ : 0 ≤ p₀)
    (h : ∀ p, p₀ < p → p ≤ 1 / 2 → ¬ Estimable p q) :
    pCrit q ≤ p₀ := by
  unfold pCrit
  by_cases hne : ({p : ℝ | 0 ≤ p ∧ p ≤ 1 / 2 ∧ Estimable p q}).Nonempty
  · refine csSup_le hne ?_
    rintro p ⟨_, hp1, hest⟩
    by_contra hlt
    exact h p (not_le.mp hlt) hp1 hest
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hp₀

/-! ## 2. Exact Forward-KL Divergence, Pinsker's Inequality, and Tree Tensorization -/

/-- The convex KL generator `f(r) = r log r - r + 1`. -/
noncomputable def klFun (r : ℝ) : ℝ :=
  r * Real.log r - r + 1

@[simp] lemma klFun_zero : klFun 0 = 1 := by simp [klFun]
@[simp] lemma klFun_one : klFun 1 = 0 := by simp [klFun]

lemma continuous_klFun : Continuous klFun := by
  unfold klFun
  exact (Real.continuous_mul_log.sub continuous_id).add continuous_const

lemma hasDerivAt_klFun {x : ℝ} (hx : 0 < x) : HasDerivAt klFun (Real.log x) x := by
  have h1 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id' x).fun_mul (Real.hasDerivAt_log hx.ne')
  have h2 : HasDerivAt (fun t : ℝ => t * Real.log t - t + 1)
      (1 * Real.log x + x * x⁻¹ - 1 + 0) x :=
    (h1.fun_sub (hasDerivAt_id' x)).fun_add (hasDerivAt_const x 1)
  have hval : 1 * Real.log x + x * x⁻¹ - 1 + 0 = Real.log x := by
    field_simp [hx.ne']
    ring
  rw [hval] at h2
  exact h2

lemma klFun_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ klFun r := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    have hmul : r * (1 - r⁻¹) ≤ r * Real.log r :=
      mul_le_mul_of_nonneg_left (by linarith) hpos.le
    have hr1 : r * (1 - r⁻¹) = r - 1 := by field_simp
    unfold klFun
    linarith

/-- Elementary 3-line Pinsker pointwise kernel:
`3 (r - 1)^2 ≤ (2 r + 4) klFun r` for all `r ≥ 0`. -/
lemma pinsker_pointwise {r : ℝ} (hr : 0 ≤ r) :
    3 * (r - 1) ^ 2 ≤ (2 * r + 4) * klFun r := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp [klFun]; norm_num
  · let h : ℝ → ℝ := fun x => (2 * x + 4) * klFun x - 3 * (x - 1) ^ 2
    let h' : ℝ → ℝ := fun x => (4 * x + 4) * Real.log x - 8 * (x - 1)
    let h'' : ℝ → ℝ := fun x => 4 * (Real.log x + x⁻¹ - 1)
    have hh_deriv : ∀ x > 0, HasDerivAt h (h' x) x := by
      intro x hx
      have hkl := hasDerivAt_klFun hx
      have hlin : HasDerivAt (fun t : ℝ => 2 * t + 4) 2 x := by
        have := ((hasDerivAt_id' x).const_mul 2).fun_add (hasDerivAt_const x 4)
        simpa using this
      have hsq : HasDerivAt (fun t : ℝ => 3 * (t - 1) ^ 2) (6 * (x - 1)) x := by
        have hbase : HasDerivAt (fun t : ℝ => t - 1) 1 x := by
          simpa using (hasDerivAt_id' x).fun_sub (hasDerivAt_const x 1)
        have hpow := (hbase.fun_pow 2).const_mul 3
        have hval : 3 * (((2 : ℕ) : ℝ) * (x - 1) ^ (2 - 1) * 1) = 6 * (x - 1) := by
          norm_num; ring
        rwa [hval] at hpow
      have hprod := (hlin.fun_mul hkl).fun_sub hsq
      have hval : 2 * klFun x + (2 * x + 4) * Real.log x - 6 * (x - 1) = h' x := by
        simp only [h', klFun]; ring
      rwa [hval] at hprod
    have hh'_deriv : ∀ x > 0, HasDerivAt h' (h'' x) x := by
      intro x hx
      have hlin : HasDerivAt (fun t : ℝ => 4 * t + 4) 4 x := by
        have := ((hasDerivAt_id' x).const_mul 4).fun_add (hasDerivAt_const x 4)
        simpa using this
      have h1 := hlin.fun_mul (Real.hasDerivAt_log hx.ne')
      have h2 : HasDerivAt (fun t : ℝ => 8 * (t - 1)) 8 x := by
        have := ((hasDerivAt_id' x).fun_sub (hasDerivAt_const x 1)).const_mul 8
        simpa using this
      have hsub := h1.fun_sub h2
      have hval : 4 * Real.log x + (4 * x + 4) * x⁻¹ - 8 = h'' x := by
        simp only [h'']
        field_simp [hx.ne']
        ring
      rwa [hval] at hsub
    have hh''_nonneg : ∀ x > 0, 0 ≤ h'' x := by
      intro x hx
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
      rw [Real.log_inv] at hlog
      simp only [h'']
      linarith
    have hh'_1 : h' 1 = 0 := by simp [h']
    have hh_1 : h 1 = 0 := by simp [h]
    have hh'_mono : MonotoneOn h' (Set.Ioi 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      · exact fun x hx => (hh'_deriv x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hh'_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxpos : 0 < x := interior_subset hx
        rw [(hh'_deriv x hxpos).deriv]
        exact hh''_nonneg x hxpos
    have hh_nonneg : 0 ≤ h r := by
      rcases le_total 1 r with h1r | hr1
      · have hmono : MonotoneOn h (Set.Ici 1) := by
          apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
          · exact fun x hx =>
              (hh_deriv x (lt_of_lt_of_le zero_lt_one hx)).continuousAt.continuousWithinAt
          · intro x hx
            have hx1 : 1 < x := by simpa [interior_Ici] using hx
            exact (hh_deriv x (lt_trans zero_lt_one hx1)).differentiableAt.differentiableWithinAt
          · intro x hx
            have hx1 : 1 < x := by simpa [interior_Ici] using hx
            rw [(hh_deriv x (lt_trans zero_lt_one hx1)).deriv, ← hh'_1]
            exact hh'_mono (Set.mem_Ioi.mpr zero_lt_one)
              (Set.mem_Ioi.mpr (lt_trans zero_lt_one hx1)) hx1.le
        rw [← hh_1]
        exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h1r) h1r
      · have hanti : AntitoneOn h (Set.Ioc 0 1) := by
          apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
          · exact fun x hx => (hh_deriv x hx.1).continuousAt.continuousWithinAt
          · intro x hx
            have hx0 : 0 < x := (interior_subset hx).1
            exact (hh_deriv x hx0).differentiableAt.differentiableWithinAt
          · intro x hx
            have hx01 : x ∈ Set.Ioc 0 1 := interior_subset hx
            rw [(hh_deriv x hx01.1).deriv, ← hh'_1]
            exact hh'_mono (Set.mem_Ioi.mpr hx01.1) (Set.mem_Ioi.mpr zero_lt_one) hx01.2
        rw [← hh_1]
        exact hanti ⟨hpos, hr1⟩ ⟨zero_lt_one, le_rfl⟩ hr1
    change 0 ≤ (2 * r + 4) * klFun r - 3 * (r - 1) ^ 2 at hh_nonneg
    linarith

/-- Forward-KL divergence `D_KL(P || Q)` for finite positive distributions. -/
noncomputable def klDist {α : Type*} [Fintype α] (P Q : α → ℝ) : ℝ :=
  ∑ x, Q x * klFun (P x / Q x)

lemma klDist_nonneg {α : Type*} [Fintype α] {P Q : α → ℝ}
    (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 < Q x) : 0 ≤ klDist P Q :=
  Finset.sum_nonneg fun x _ =>
    mul_nonneg (hQ x).le (klFun_nonneg (div_nonneg (hP x) (hQ x).le))

/-- Exact Pinsker inequality: `2 * D_TV(P, Q)^2 ≤ D_KL(P || Q)`. -/
theorem pinsker_finite {α : Type*} [Fintype α] {P Q : α → ℝ}
    (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 < Q x)
    (hP1 : ∑ x, P x = 1) (hQ1 : ∑ x, Q x = 1) :
    2 * ((1 / 2 : ℝ) * ∑ x, |P x - Q x|) ^ 2 ≤ klDist P Q := by
  have hcs :
      (∑ x, |P x - Q x|) ^ 2 ≤
        (∑ x, (2 * P x + 4 * Q x)) * (∑ x, (P x - Q x) ^ 2 / (2 * P x + 4 * Q x)) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun x => Real.sqrt (2 * P x + 4 * Q x))
      (fun x => |P x - Q x| / Real.sqrt (2 * P x + 4 * Q x))
    have hpos : ∀ x, 0 < 2 * P x + 4 * Q x := fun x => by linarith [hP x, hQ x]
    have hL : ∑ x, Real.sqrt (2 * P x + 4 * Q x) *
        (|P x - Q x| / Real.sqrt (2 * P x + 4 * Q x)) = ∑ x, |P x - Q x| := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hs : Real.sqrt (2 * P x + 4 * Q x) ≠ 0 := (Real.sqrt_pos.mpr (hpos x)).ne'
      field_simp [hs]
    have hR1 : ∑ x, Real.sqrt (2 * P x + 4 * Q x) ^ 2 = ∑ x, (2 * P x + 4 * Q x) :=
      Finset.sum_congr rfl fun x _ => Real.sq_sqrt (hpos x).le
    have hR2 : ∑ x, (|P x - Q x| / Real.sqrt (2 * P x + 4 * Q x)) ^ 2 =
        ∑ x, (P x - Q x) ^ 2 / (2 * P x + 4 * Q x) := by
      refine Finset.sum_congr rfl fun x _ => by
        rw [div_pow, sq_abs, Real.sq_sqrt (hpos x).le]
    rwa [hL, hR1, hR2] at this
  have hsum6 : ∑ x, (2 * P x + 4 * Q x) = 6 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hP1, hQ1]; norm_num
  have hterm : ∑ x, (P x - Q x) ^ 2 / (2 * P x + 4 * Q x) ≤ (1 / 3 : ℝ) * klDist P Q := by
    rw [klDist, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hQx := hQ x
    have hden : 0 < 2 * P x + 4 * Q x := by linarith [hP x, hQx]
    have hp := pinsker_pointwise (div_nonneg (hP x) hQx.le)
    rw [div_le_iff₀ hden]
    have h1 : (P x - Q x) ^ 2 = Q x ^ 2 * (P x / Q x - 1) ^ 2 := by
      field_simp [hQx.ne']
    have h2 : 2 * P x + 4 * Q x = Q x * (2 * (P x / Q x) + 4) := by
      field_simp [hQx.ne']
    rw [h1, h2]
    nlinarith [hp, hQx]
  rw [hsum6] at hcs
  have h2 : (∑ x, |P x - Q x|) ^ 2 ≤ 2 * klDist P Q := by linarith
  nlinarith

/-- Exact tensorization of Forward-KL for independent product distributions:
`D_KL(A ⊗ A || B ⊗ B) = 2 D_KL(A || B)`. -/
lemma klDist_prod {α : Type*} [Fintype α] {A B : α → ℝ}
    (hA : ∀ x, 0 < A x) (hB : ∀ x, 0 < B x)
    (hA1 : ∑ x, A x = 1) (hB1 : ∑ x, B x = 1) :
    (∑ x : α, ∑ y : α, (B x * B y) * klFun ((A x * A y) / (B x * B y))) = 2 * klDist A B := by
  have hstep : ∀ x y : α,
      (B x * B y) * klFun ((A x * A y) / (B x * B y)) =
        (A x * Real.log (A x / B x)) * A y + A x * (A y * Real.log (A y / B y))
        - A x * A y + B x * B y := by
    intro x y
    unfold klFun
    have hBx := (hB x).ne'; have hBy := (hB y).ne'
    have hdiv : (A x * A y) / (B x * B y) = (A x / B x) * (A y / B y) := by ring
    rw [hdiv, Real.log_mul (div_pos (hA x) (hB x)).ne' (div_pos (hA y) (hB y)).ne']
    field_simp [hBx, hBy]
  simp_rw [hstep]
  have hkl_alt : klDist A B = ∑ x, A x * Real.log (A x / B x) := by
    unfold klDist klFun
    have h1 : ∀ x, B x * (A x / B x * Real.log (A x / B x) - A x / B x + 1) =
        A x * Real.log (A x / B x) - A x + B x := by
      intro x; field_simp [(hB x).ne']
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, hA1, hB1]
    ring
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ x : α, ∑ y : α, A x * Real.log (A x / B x) * A y = klDist A B := by
    simp only [← Finset.mul_sum, hA1, mul_one, hkl_alt]
  have h2 : ∑ x : α, ∑ y : α, A x * (A y * Real.log (A y / B y)) = klDist A B := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, hA1, one_mul, hkl_alt]
  have h3 : ∑ x : α, ∑ y : α, A x * A y = 1 := by
    simp only [← Finset.mul_sum, hA1, mul_one]
  have h4 : ∑ x : α, ∑ y : α, B x * B y = 1 := by
    simp only [← Finset.mul_sum, hB1, mul_one]
  rw [h1, h2, h3, h4]
  ring

/-! ## 3. The 8-Line Elementary Pointwise Forward-KL Contraction Bound -/

/-- Exact one-edge KL kernel `b(r) * klFun(a(r) / b(r))`. -/
noncomputable def edgeKL (p q r : ℝ) : ℝ :=
  (q * r + (1 - q)) * klFun (((1 - p) * r + p) / (q * r + (1 - q)))

lemma hasDerivAt_mul_klFun_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun x : ℝ => x * klFun (a / x)) (1 - a / b) b := by
  have hsimp : ∀ x > 0, x * klFun (a / x) = a * Real.log a - a * Real.log x - a + x := by
    intro x hx
    unfold klFun
    rw [Real.log_div ha.ne' hx.ne']
    field_simp [hx.ne']
  have h1 : HasDerivAt (fun x : ℝ => a * Real.log a - a * Real.log x - a + x) (1 - a / b) b := by
    have dlog := (Real.hasDerivAt_log hb.ne').const_mul a
    have d0 := ((hasDerivAt_const b (a * Real.log a)).fun_sub dlog).fun_sub (hasDerivAt_const b a)
    have d1 := d0.fun_add (hasDerivAt_id' b)
    have hval : 0 - a * b⁻¹ - 0 + 1 = 1 - a / b := by ring
    rwa [hval] at d1
  have heq : (fun x : ℝ => x * klFun (a / x)) =ᶠ[nhds b]
      (fun x : ℝ => a * Real.log a - a * Real.log x - a + x) := by
    filter_upwards [eventually_gt_nhds hb] with x hx using hsimp x hx
  exact h1.congr_of_eventuallyEq heq

/-- Monotonicity of `b ↦ b * klFun(a / b)` on `(0, a]`: decreasing in `b`. -/
lemma mul_klFun_div_le_of_le_a {a b₁ b₂ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂)
    (hba : b₂ ≤ a) :
    b₂ * klFun (a / b₂) ≤ b₁ * klFun (a / b₁) := by
  have hanti : AntitoneOn (fun b : ℝ => b * klFun (a / b)) (Set.Ioc 0 a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 a)
    · exact fun x hx => (hasDerivAt_mul_klFun_div ha hx.1).continuousAt.continuousWithinAt
    · exact fun x hx =>
        (hasDerivAt_mul_klFun_div ha (interior_subset hx).1).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hasDerivAt_mul_klFun_div ha hx'.1).deriv]
      have : 1 ≤ a / x := (one_le_div hx'.1).mpr hx'.2
      linarith
  exact hanti ⟨hb₁, hb.trans hba⟩ ⟨lt_of_lt_of_le hb₁ hb, hba⟩ hb

/-- Monotonicity of `b ↦ b * klFun(a / b)` on `[a, ∞)`: increasing in `b`. -/
lemma mul_klFun_div_le_of_a_le {a b₁ b₂ : ℝ} (ha : 0 < a) (hb : b₁ ≤ b₂)
    (hab : a ≤ b₁) :
    b₁ * klFun (a / b₁) ≤ b₂ * klFun (a / b₂) := by
  have hmono : MonotoneOn (fun b : ℝ => b * klFun (a / b)) (Set.Ici a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici a)
    · exact fun x hx =>
        (hasDerivAt_mul_klFun_div ha (lt_of_lt_of_le ha hx)).continuousAt.continuousWithinAt
    · exact fun x hx =>
        (hasDerivAt_mul_klFun_div ha
          (lt_of_lt_of_le ha (interior_subset hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : a ≤ x := interior_subset hx
      have hx0 : 0 < x := lt_of_lt_of_le ha hx'
      rw [(hasDerivAt_mul_klFun_div ha hx0).deriv]
      have : a / x ≤ 1 := (div_le_one hx0).mpr hx'
      linarith
  exact hmono (Set.mem_Ici.mpr hab) (Set.mem_Ici.mpr (hab.trans hb)) hb

/-- Universal upper bound 1: `edgeKL p q r ≤ klFun ((1 - p) r + p)` for ALL `r ≥ 0`. -/
lemma edgeKL_le_klFun_a {p q r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hpq : p + q ≤ 1) (hr : 0 ≤ r) :
    edgeKL p q r ≤ klFun ((1 - p) * r + p) := by
  unfold edgeKL
  have ha : 0 < (1 - p) * r + p := by nlinarith
  have hb : 0 < q * r + (1 - q) := by nlinarith
  rcases le_total r 1 with hr1 | h1r
  · have hba : (1 - p) * r + p ≤ q * r + (1 - q) := by nlinarith
    have hb1 : q * r + (1 - q) ≤ 1 := by nlinarith
    simpa using mul_klFun_div_le_of_a_le ha hb1 hba
  · have hb1 : 1 ≤ q * r + (1 - q) := by nlinarith
    have hba : q * r + (1 - q) ≤ (1 - p) * r + p := by nlinarith
    simpa using mul_klFun_div_le_of_le_a ha zero_lt_one hb1 hba

/-- Universal upper bound 2 (for `r ≥ 1`): `edgeKL p q r ≤ (q r) * klFun (((1-p)r + p)/(q r))`. -/
lemma edgeKL_le_qr_klFun {p q r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hpq : p + q ≤ 1) (h1r : 1 ≤ r) :
    edgeKL p q r ≤ (q * r) * klFun (((1 - p) * r + p) / (q * r)) := by
  unfold edgeKL
  have ha : 0 < (1 - p) * r + p := by nlinarith
  have hqr : 0 < q * r := mul_pos hq0 (lt_of_lt_of_le zero_lt_one h1r)
  have hb : q * r ≤ q * r + (1 - q) := by linarith
  have hba : q * r + (1 - q) ≤ (1 - p) * r + p := by nlinarith
  exact mul_klFun_div_le_of_le_a ha hqr hb hba

lemma hasDerivAt_log_affine {p x : ℝ} (hax : 0 < (1 - p) * x + p) :
    HasDerivAt (fun t : ℝ => Real.log ((1 - p) * t + p))
      (((1 - p) * x + p)⁻¹ * (1 - p)) x := by
  have ha : HasDerivAt (fun t : ℝ => (1 - p) * t + p) (1 - p) x := by
    have := ((hasDerivAt_id' x).const_mul (1 - p)).fun_add (hasDerivAt_const x p)
    simpa using this
  have hlog := ha.log hax.ne'
  have hval : (1 - p) / ((1 - p) * x + p) = ((1 - p) * x + p)⁻¹ * (1 - p) := by ring
  rwa [hval] at hlog

lemma hasDerivAt_klFun_affine {p x : ℝ} (hax : 0 < (1 - p) * x + p) :
    HasDerivAt (fun t : ℝ => klFun ((1 - p) * t + p))
      ((1 - p) * Real.log ((1 - p) * x + p)) x := by
  have ha : HasDerivAt (fun t : ℝ => (1 - p) * t + p) (1 - p) x := by
    have := ((hasDerivAt_id' x).const_mul (1 - p)).fun_add (hasDerivAt_const x p)
    simpa using this
  have hcomp := (hasDerivAt_klFun hax).comp x ha
  have hval : Real.log ((1 - p) * x + p) * (1 - p) = (1 - p) * Real.log ((1 - p) * x + p) :=
    mul_comm _ _
  rw [hval] at hcomp
  exact hcomp

/-- Regime 1 (`r ∈ [0, 1]`): `klFun ((1 - p) r + p) ≤ (1 - p)^2 * klFun r`. -/
lemma klFun_a_le_sq_on_unit {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    klFun ((1 - p) * r + p) ≤ (1 - p) ^ 2 * klFun r := by
  let g : ℝ → ℝ := fun x => (1 - p) ^ 2 * klFun x - klFun ((1 - p) * x + p)
  have hcont : ContinuousOn g (Set.Icc 0 1) := by
    have haff : Continuous (fun x : ℝ => (1 - p) * x + p) :=
      (continuous_id.const_mul (1 - p)).add continuous_const
    exact ((continuous_klFun.const_mul _).sub (continuous_klFun.comp haff)).continuousOn
  have hg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g ((1 - p) ^ 2 * Real.log x - (1 - p) * Real.log ((1 - p) * x + p)) x := by
    intro x hx
    have hax : 0 < (1 - p) * x + p := by nlinarith [hx.1]
    exact ((hasDerivAt_klFun hx.1).const_mul ((1 - p) ^ 2)).fun_sub (hasDerivAt_klFun_affine hax)
  have hanti : AntitoneOn g (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont
    · intro x hx
      have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hx
      exact (hg_deriv x hx').differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hx
      rw [(hg_deriv x hx').deriv]
      -- Prove `(1 - p) * log x ≤ log ((1 - p) * x + p)` via antitone `φ(t)`.
      have hlog : (1 - p) * Real.log x ≤ Real.log ((1 - p) * x + p) := by
        let φ : ℝ → ℝ := fun t => Real.log ((1 - p) * t + p) - (1 - p) * Real.log t
        have hφ_deriv : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
            HasDerivAt φ (((1 - p) * t + p)⁻¹ * (1 - p) - (1 - p) * t⁻¹) t := by
          intro t ht
          have hat : 0 < (1 - p) * t + p := by nlinarith [ht.1]
          exact (hasDerivAt_log_affine hat).fun_sub
            ((Real.hasDerivAt_log ht.1.ne').const_mul (1 - p))
        have hφ_anti : AntitoneOn φ (Set.Ioc 0 1) := by
          apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
          · exact fun t ht => (hφ_deriv t ht).continuousAt.continuousWithinAt
          · exact fun t ht =>
              (hφ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
          · intro t ht
            have ht' : t ∈ Set.Ioc (0 : ℝ) 1 := interior_subset ht
            have hat : 0 < (1 - p) * t + p := by nlinarith [ht'.1]
            rw [(hφ_deriv t ht').deriv]
            have hle : t ≤ (1 - p) * t + p := by nlinarith [ht'.2]
            have hinv : ((1 - p) * t + p)⁻¹ ≤ t⁻¹ := inv_anti₀ ht'.1 hle
            nlinarith [hinv, hp1]
        have h1 := hφ_anti ⟨hx'.1, hx'.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hx'.2.le
        have hφ1 : φ 1 = 0 := by simp [φ]
        rw [hφ1] at h1
        change 0 ≤ Real.log ((1 - p) * x + p) - (1 - p) * Real.log x at h1
        linarith
      nlinarith [hlog, hp1]
  have hval := hanti ⟨hr0, hr1⟩ ⟨zero_le_one, le_rfl⟩ hr1
  have hg1 : g 1 = 0 := by simp [g]
  rw [hg1] at hval
  change 0 ≤ (1 - p) ^ 2 * klFun r - klFun ((1 - p) * r + p) at hval
  linarith

/-- Helper: on `(1, ∞)`, `ξ ↦ Real.log ((1 - p) * ξ + p) / Real.log ξ` is monotone increasing. -/
lemma log_a_div_log_mono {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    MonotoneOn (fun ξ : ℝ => Real.log ((1 - p) * ξ + p) / Real.log ξ) (Set.Ioi 1) := by
  have hnum : ∀ ξ > 1,
      ((1 - p) * ξ + p) * Real.log ((1 - p) * ξ + p) ≤ (1 - p) * ξ * Real.log ξ := by
    intro ξ hξ
    let φ : ℝ → ℝ := fun t =>
      (1 - p) * t * Real.log t - ((1 - p) * t + p) * Real.log ((1 - p) * t + p)
    have hderiv : ∀ t > 1, HasDerivAt φ ((1 - p) * Real.log (t / ((1 - p) * t + p))) t := by
      intro t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      have hat : 0 < (1 - p) * t + p := by nlinarith
      have d1 : HasDerivAt (fun x : ℝ => (1 - p) * x * Real.log x)
          ((1 - p) * Real.log t + (1 - p)) t := by
        have hlin : HasDerivAt (fun x : ℝ => (1 - p) * x) (1 - p) t := by
          simpa using (hasDerivAt_id' t).const_mul (1 - p)
        have hmul := hlin.fun_mul (Real.hasDerivAt_log ht0.ne')
        have hval : (1 - p) * Real.log t + (1 - p) * t * t⁻¹ = (1 - p) * Real.log t + (1 - p) := by
          field_simp [ht0.ne']
        rwa [hval] at hmul
      have d2 : HasDerivAt (fun x : ℝ => ((1 - p) * x + p) * Real.log ((1 - p) * x + p))
          ((1 - p) * Real.log ((1 - p) * t + p) + (1 - p)) t := by
        have ha : HasDerivAt (fun x : ℝ => (1 - p) * x + p) (1 - p) t := by
          have := ((hasDerivAt_id' t).const_mul (1 - p)).fun_add (hasDerivAt_const t p)
          simpa using this
        have hl := hasDerivAt_log_affine hat
        have hmul := ha.fun_mul hl
        have hval : (1 - p) * Real.log ((1 - p) * t + p) +
            ((1 - p) * t + p) * (((1 - p) * t + p)⁻¹ * (1 - p)) =
            (1 - p) * Real.log ((1 - p) * t + p) + (1 - p) := by
          field_simp [hat.ne']
        rwa [hval] at hmul
      have hsub := d1.fun_sub d2
      have hval : (1 - p) * Real.log t + (1 - p) -
          ((1 - p) * Real.log ((1 - p) * t + p) + (1 - p)) =
          (1 - p) * Real.log (t / ((1 - p) * t + p)) := by
        rw [Real.log_div ht0.ne' hat.ne']; ring
      rwa [hval] at hsub
    have hmono : MonotoneOn φ (Set.Ici 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
      · have haff : Continuous (fun x : ℝ => (1 - p) * x + p) :=
          (continuous_id.const_mul (1 - p)).add continuous_const
        have h1 : Continuous (fun x : ℝ => (1 - p) * x * Real.log x) := by
          have : (fun x : ℝ => (1 - p) * x * Real.log x) =
              fun x : ℝ => (1 - p) * (x * Real.log x) := by ext x; ring
          rw [this]
          exact Real.continuous_mul_log.const_mul (1 - p)
        have h2 : Continuous (fun x : ℝ => ((1 - p) * x + p) * Real.log ((1 - p) * x + p)) :=
          Real.continuous_mul_log.comp haff
        exact (h1.sub h2).continuousOn
      · intro t ht
        have ht1 : 1 < t := by simpa [interior_Ici] using ht
        exact (hderiv t ht1).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht1 : 1 < t := by simpa [interior_Ici] using ht
        rw [(hderiv t ht1).deriv]
        have hat : 0 < (1 - p) * t + p := by nlinarith
        have hgt : 1 ≤ t / ((1 - p) * t + p) := (one_le_div hat).mpr (by nlinarith)
        exact mul_nonneg (by linarith) (Real.log_nonneg hgt)
    have hφ1 : φ 1 = 0 := by simp [φ]
    have hge := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hξ.le) hξ.le
    rw [hφ1] at hge
    simp only [φ] at hge
    linarith
  have hq_deriv : ∀ x > 1,
      HasDerivAt (fun ξ : ℝ => Real.log ((1 - p) * ξ + p) / Real.log ξ)
        ((((1 - p) * x + p)⁻¹ * (1 - p) * Real.log x - Real.log ((1 - p) * x + p) * x⁻¹) /
          Real.log x ^ 2) x := by
    intro x hx1
    have hx0 : 0 < x := lt_trans zero_lt_one hx1
    have hax : 0 < (1 - p) * x + p := by nlinarith
    have hlogx : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
    exact (hasDerivAt_log_affine hax).fun_div (Real.hasDerivAt_log hx0.ne') hlogx
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 1)
  · exact fun x hx => (hq_deriv x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hq_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx1 : 1 < x := interior_subset hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx1
    have hax : 0 < (1 - p) * x + p := by nlinarith
    have hlogx : 0 < Real.log x := Real.log_pos hx1
    rw [(hq_deriv x hx1).deriv]
    refine div_nonneg ?_ (sq_nonneg _)
    have hmul : 0 ≤ (1 - p) * x * Real.log x - ((1 - p) * x + p) * Real.log ((1 - p) * x + p) := by
      linarith [hnum x hx1]
    have hdiv := div_nonneg hmul (mul_pos hx0 hax).le
    have heq : ((1 - p) * x + p)⁻¹ * (1 - p) * Real.log x - Real.log ((1 - p) * x + p) * x⁻¹ =
        ((1 - p) * x * Real.log x - ((1 - p) * x + p) * Real.log ((1 - p) * x + p)) /
          (x * ((1 - p) * x + p)) := by
      field_simp [hx0.ne', hax.ne']
    rw [heq]
    exact hdiv

/-- Regime 2 (`r ∈ (1, R]`):
`klFun ((1 - p) r + p) ≤ (1 - p) * (log ((1-p) R + p) / log R) * klFun r`. -/
lemma klFun_a_le_on_Ioc {p R r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h1r : 1 < r) (hrR : r ≤ R) :
    klFun ((1 - p) * r + p) ≤ (1 - p) * (Real.log ((1 - p) * R + p) / Real.log R) * klFun r := by
  have h1R : 1 < R := lt_of_lt_of_le h1r hrR
  have hf_cont : ContinuousOn (fun t : ℝ => klFun ((1 - p) * t + p)) (Set.Icc 1 r) :=
    (continuous_klFun.comp ((continuous_id.const_mul (1 - p)).add continuous_const)).continuousOn
  have hg_cont : ContinuousOn klFun (Set.Icc 1 r) := continuous_klFun.continuousOn
  have hf_deriv : ∀ t ∈ Set.Ioo 1 r, HasDerivAt (fun x : ℝ => klFun ((1 - p) * x + p))
      ((1 - p) * Real.log ((1 - p) * t + p)) t := fun t ht =>
    hasDerivAt_klFun_affine (by nlinarith [ht.1])
  have hg_deriv : ∀ t ∈ Set.Ioo 1 r, HasDerivAt klFun (Real.log t) t := fun t ht =>
    hasDerivAt_klFun (lt_trans zero_lt_one ht.1)
  obtain ⟨ξ, hξ, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun t => klFun ((1 - p) * t + p)) (fun t => (1 - p) * Real.log ((1 - p) * t + p))
    h1r hf_cont hf_deriv klFun Real.log hg_cont hg_deriv
  have h1 : (1 - p) * 1 + p = 1 := by ring
  rw [h1, klFun_one, sub_zero, sub_zero] at heq
  have hlogξ : 0 < Real.log ξ := Real.log_pos hξ.1
  have hratio : klFun ((1 - p) * r + p) =
      (1 - p) * (Real.log ((1 - p) * ξ + p) / Real.log ξ) * klFun r := by
    have := congrArg (· / Real.log ξ) heq
    field_simp [hlogξ.ne'] at this ⊢
    linarith
  rw [hratio]
  have hmono := log_a_div_log_mono hp0 hp1 (Set.mem_Ioi.mpr hξ.1) (Set.mem_Ioi.mpr h1R)
    (hξ.2.le.trans hrR)
  have hklr : 0 ≤ klFun r := klFun_nonneg (lt_trans zero_lt_one h1r).le
  have h1p : 0 ≤ 1 - p := by linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono h1p) hklr

lemma klFun_monotoneOn_Ici_one : MonotoneOn klFun (Set.Ici 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 1) continuous_klFun.continuousOn
  · intro x hx
    have hx1 : 1 < x := by simpa [interior_Ici] using hx
    exact (hasDerivAt_klFun (lt_trans zero_lt_one hx1)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx1 : 1 < x := by simpa [interior_Ici] using hx
    rw [(hasDerivAt_klFun (lt_trans zero_lt_one hx1)).deriv]
    exact Real.log_nonneg hx1.le

/-- Helper for Regime 3: upper bound on `(q * r) * klFun (((1 - p) * r + p) / (q * r))`
for `r ≥ 1 / q`. -/
lemma qr_klFun_le_regime3 {p q r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q)
    (hpq : p + q ≤ 1) (hqr : 1 / q ≤ r) :
    (q * r) * klFun (((1 - p) * r + p) / (q * r)) ≤
      (1 - p + q) * r * (Real.log (1 / q) + Real.log (1 - p + q) - 1) + q * r := by
  have hrpos : 0 < r := lt_of_lt_of_le (div_pos one_pos hq0) hqr
  have hqr_pos : 0 < q * r := mul_pos hq0 hrpos
  have h1qr : 1 ≤ q * r := by
    have := (div_le_iff₀ hq0).mp hqr
    linarith
  set a := (1 - p) * r + p
  set B := (1 - p + q) * r
  have ha_le_B : a ≤ B := by
    have : p ≤ q * r := by linarith
    simp only [a, B]; linarith
  have hqr_le_a : q * r ≤ a := by
    have : 0 ≤ (1 - p - q) * r := mul_nonneg (by linarith) hrpos.le
    simp only [a]; linarith
  have hmono_kl : klFun (a / (q * r)) ≤ klFun (B / (q * r)) :=
    klFun_monotoneOn_Ici_one
      (Set.mem_Ici.mpr ((one_le_div hqr_pos).mpr hqr_le_a))
      (Set.mem_Ici.mpr ((one_le_div hqr_pos).mpr (hqr_le_a.trans ha_le_B)))
      (div_le_div_of_nonneg_right ha_le_B hqr_pos.le)
  have hstep := mul_le_mul_of_nonneg_left hmono_kl hqr_pos.le
  have hB_div : B / (q * r) = (1 - p + q) * (1 / q) := by
    simp only [B]; field_simp [hq0.ne', hrpos.ne']
  have hB_exp : (q * r) * klFun (B / (q * r)) =
      B * (Real.log (1 / q) + Real.log (1 - p + q) - 1) + q * r := by
    unfold klFun
    rw [hB_div, Real.log_mul (by linarith) (div_pos one_pos hq0).ne']
    simp only [B]
    field_simp [hq0.ne', hrpos.ne']
    ring
  rw [hB_exp] at hstep
  exact hstep

/-- Pure algebraic inequality for Regime 3 of the Forward-KL cusp contraction. -/
lemma regime3_coeff_bound {c L p q : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hL20 : 20 < L)
    (hq0 : 0 < q) (hp1 : p < 1) (h1p_le : 1 - p ≤ 1 / 2 + c / L)
    (hq_le_invL2 : q ≤ 1 / L ^ 2)
    (hlog_1pq : Real.log (1 - p + q) ≤ -Real.log 2 + 2 * (c / L + q))
    (h_err1 : 2 * (c + 1) / L ≤ (Real.log 2 - 2 * c) / 8)
    (h_err2 : 10 / L ≤ (Real.log 2 - 2 * c) / 8) :
    2 * (1 - p + q) * (L + Real.log (1 - p + q) - 1) + 2 * q ≤
      (1 - (Real.log 2 - 2 * c) / (4 * L)) * (L - 1) := by
  have hLpos : 0 < L := by linarith
  have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hlog2_lt1 : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  have hδ_pos : 0 < Real.log 2 - 2 * c := by
    have : 0 < 10 / L := div_pos (by norm_num) hLpos
    linarith
  have hq_invL : q ≤ 1 / L := le_trans hq_le_invL2 (by
    rw [div_le_div_iff₀ (sq_pos_of_pos hLpos) hLpos]; nlinarith)
  have hcq : c / L + q ≤ (c + 1) / L := by
    have heq : (c + 1) / L = c / L + 1 / L := by ring
    linarith
  have hqL : q * L ≤ 1 / L := by
    have hmul := mul_le_mul_of_nonneg_right hq_le_invL2 hLpos.le
    have hrhs : 1 / L ^ 2 * L = 1 / L := by field_simp [hLpos.ne']
    linarith
  have h1pq_le : 2 * (1 - p + q) ≤ 1 + 2 * c / L + 2 * q := by
    have heq : 2 * (c / L) = 2 * c / L := by ring
    linarith
  have h1pq_pos : 0 ≤ 2 * (1 - p + q) := by linarith
  have hlog_step : L + Real.log (1 - p + q) - 1 ≤ L - 1 - Real.log 2 + 2 * (c / L + q) := by
    linarith
  have hpos_rhs : 0 ≤ L - 1 - Real.log 2 + 2 * (c / L + q) := by
    have : 0 ≤ c / L := div_nonneg hc0.le hLpos.le
    linarith
  have hstep1 : 2 * (1 - p + q) * (L + Real.log (1 - p + q) - 1) ≤
      (1 + 2 * c / L + 2 * q) * (L - 1 - Real.log 2 + 2 * (c / L + q)) :=
    le_trans (mul_le_mul_of_nonneg_left hlog_step h1pq_pos)
      (mul_le_mul_of_nonneg_right h1pq_le hpos_rhs)
  have h1_c_q : 1 + 2 * c / L + 2 * q ≤ 2 := by
    have hlt1 : 2 * (c + 1) / L < 1 := by rw [div_lt_one hLpos]; linarith
    have heq1 : 2 * (c / L) = 2 * c / L := by ring
    have heq2 : 2 * ((c + 1) / L) = 2 * (c + 1) / L := by ring
    linarith
  have h2c_neg : 0 ≤ (2 * c / L + 2 * q) * (1 + Real.log 2) :=
    mul_nonneg (add_nonneg (div_nonneg (by linarith) hLpos.le) (by linarith)) (by linarith)
  have hprod_err : (1 + 2 * c / L + 2 * q) * (2 * (c / L + q)) ≤ 4 * (c + 1) / L := by
    have hnonneg : 0 ≤ 2 * (c / L + q) := by
      have : 0 ≤ c / L := div_nonneg hc0.le hLpos.le
      linarith
    have hmul := mul_le_mul h1_c_q (show 2 * (c / L + q) ≤ 2 * ((c + 1) / L) by linarith)
      hnonneg (by norm_num : (0 : ℝ) ≤ 2)
    have hrhs : 2 * (2 * ((c + 1) / L)) = 4 * (c + 1) / L := by ring
    linarith
  have hexp_id : (1 + 2 * c / L + 2 * q) * (L - 1 - Real.log 2 + 2 * (c / L + q)) + 2 * q =
      (L - 1) - (Real.log 2 - 2 * c) + 2 * q * L + 2 * q
      - (2 * c / L + 2 * q) * (1 + Real.log 2)
      + (1 + 2 * c / L + 2 * q) * (2 * (c / L + q)) := by
    field_simp [hLpos.ne']; ring
  have hρ_rhs : (1 - (Real.log 2 - 2 * c) / (4 * L)) * (L - 1) =
      (L - 1) - (Real.log 2 - 2 * c) / 4 + (Real.log 2 - 2 * c) / (4 * L) := by
    field_simp [hLpos.ne']; ring
  have hδ_pos4 : 0 < (Real.log 2 - 2 * c) / (4 * L) := div_pos hδ_pos (by linarith)
  have h4L_le : 4 / L ≤ 10 / L := div_le_div_of_nonneg_right (by norm_num) hLpos.le
  have h4c : 4 * (c + 1) / L ≤ (Real.log 2 - 2 * c) / 4 := by
    have h2eq : 4 * (c + 1) / L = 2 * (2 * (c + 1) / L) := by ring
    linarith
  have hsum_err : 2 * q * L + 2 * q + 4 * (c + 1) / L ≤ 3 / 4 * (Real.log 2 - 2 * c) := by
    have h4eq : 2 * (1 / L) + 2 * (1 / L) = 4 / L := by ring
    linarith
  linarith

/-- Main pointwise Forward-KL contraction theorem: for any `0 < c < Real.log 2 / 2`,
for all sufficiently small `q > 0` and all `p ∈ [1/2 - c / log(1/q), 1/2]`,
there exists `ρ < 1` such that `2 * edgeKL p q r ≤ ρ * klFun r` for EVERY `r ≥ 0`. -/
theorem exists_forwardKL_contraction_cusp {c : ℝ} (hc0 : 0 < c) (hc : c < Real.log 2 / 2) :
    ∃ q₀ > 0, ∀ q, 0 < q → q < q₀ → ∀ p,
      1 / 2 - c / Real.log (1 / q) ≤ p → p ≤ 1 / 2 →
      ∃ ρ < 1, 0 ≤ ρ ∧ ∀ r ≥ 0, 2 * edgeKL p q r ≤ ρ * klFun r := by
  set δ : ℝ := Real.log 2 - 2 * c
  have hδ : 0 < δ := by linarith
  have hlog2_lt1 : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  have hδ_lt1 : δ < 1 := by linarith
  have hc_lt1 : c < 1 := by linarith
  set L₀ : ℝ := max 20 (max (20 * (c + 1) / δ) (100 / δ))
  have hL₀_ge20 : 20 ≤ L₀ := le_max_left _ _
  refine ⟨Real.exp (-L₀), Real.exp_pos _, ?_⟩
  intro q hq0 hqlt p hp_lo hp_hi
  set L : ℝ := Real.log (1 / q)
  have hL_gt : L₀ < L := by
    have hqinv : Real.exp L₀ < 1 / q := by
      rw [lt_div_iff₀ hq0]
      have hmul := mul_lt_mul_of_pos_left hqlt (Real.exp_pos L₀)
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    have := Real.log_lt_log (Real.exp_pos L₀) hqinv
    rwa [Real.log_exp] at this
  have hL20 : 20 < L := lt_of_le_of_lt hL₀_ge20 hL_gt
  have hLpos : 0 < L := by linarith
  have hq_eq : q = Real.exp (-L) := by
    have : Real.exp L = 1 / q := Real.exp_log (div_pos one_pos hq0)
    rw [Real.exp_neg, this, one_div, inv_inv]
  have hq_le_invL2 : q ≤ 1 / (L ^ 2) := by
    have he : L ^ 2 ≤ Real.exp L := by
      have h1 := Real.sum_le_exp_of_nonneg hLpos.le 4
      simp [Finset.sum_range_succ, Nat.factorial] at h1
      nlinarith [hL20]
    rw [hq_eq, Real.exp_neg, one_div]
    exact inv_anti₀ (sq_pos_of_pos hLpos) he
  have hq_invL : q ≤ 1 / L := le_trans hq_le_invL2 (by
    rw [div_le_div_iff₀ (sq_pos_of_pos hLpos) hLpos]; nlinarith)
  have hq_lt_half : q < 1 / 4 := by
    have : 1 / L ^ 2 < 1 / 4 := by
      rw [div_lt_div_iff₀ (sq_pos_of_pos hLpos) (by norm_num : (0 : ℝ) < 4)]
      nlinarith
    linarith
  have hcL_lt : c / L < 1 / 20 := by rw [div_lt_iff₀ hLpos]; linarith
  have hp_pos : 0 < p := by linarith
  have hp_lt1 : p < 1 := by linarith
  have hq_lt1 : q < 1 := by linarith
  have hpq : p + q ≤ 1 := by linarith
  have h1p_le : 1 - p ≤ 1 / 2 + c / L := by linarith
  have h2_1p : 2 * (1 - p) ≤ 1 + 2 * c / L := by
    linarith [show 2 * (c / L) = 2 * c / L by ring]
  set ρ : ℝ := 1 - δ / (4 * L)
  have hρ_lt1 : ρ < 1 := by
    have : 0 < δ / (4 * L) := div_pos hδ (by linarith)
    linarith
  have hρ_nonneg : 0 ≤ ρ := by
    have : δ / (4 * L) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  refine ⟨ρ, hρ_lt1, hρ_nonneg, ?_⟩
  have hlog_1pq : Real.log (1 - p + q) ≤ -Real.log 2 + 2 * (c / L + q) := by
    have harg : 0 < 2 * (1 - p + q) := by linarith
    have hsplit : Real.log (1 - p + q) = Real.log (2 * (1 - p + q)) - Real.log 2 := by
      rw [Real.log_mul (by norm_num) (by linarith)]; ring
    have hle : Real.log (2 * (1 - p + q)) ≤ 2 * (1 - p + q) - 1 :=
      Real.log_le_sub_one_of_pos harg
    linarith [h1p_le]
  have h_err1 : 2 * (c + 1) / L ≤ δ / 8 := by
    have hL_ge : 20 * (c + 1) / δ ≤ L :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_gt.le
    have h1 : 20 * (c + 1) ≤ L * δ := (div_le_iff₀ hδ).mp hL_ge
    rw [div_le_iff₀ hLpos]
    nlinarith
  have h_err2 : 10 / L ≤ δ / 8 := by
    have hL_ge : 100 / δ ≤ L :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL_gt.le
    have h1 : 100 ≤ L * δ := (div_le_iff₀ hδ).mp hL_ge
    rw [div_le_iff₀ hLpos]
    nlinarith
  have hcq : c / L + q ≤ (c + 1) / L := by
    linarith [show (c + 1) / L = c / L + 1 / L by ring]
  intro r hr
  rcases le_total r 1 with hr1 | h1r
  · -- Regime 1: r ∈ [0, 1]
    have h1 := edgeKL_le_klFun_a hp_pos hp_lt1 hq0 hq_lt1 hpq hr
    have h2 := klFun_a_le_sq_on_unit hp_pos hp_lt1 hr hr1
    have hsq : 2 * (1 - p) ^ 2 ≤ ρ := by
      have h1p2 : 1 - p ≤ 1 / 2 + 1 / 20 := by linarith
      have hρ_gt : 3 / 4 < ρ := by
        have : δ / (4 * L) < 1 / 4 := by rw [div_lt_iff₀ (by linarith)]; linarith
        linarith
      nlinarith [h1p2, hp_lt1]
    have hkl := klFun_nonneg hr
    calc 2 * edgeKL p q r ≤ 2 * klFun ((1 - p) * r + p) := by linarith
      _ ≤ 2 * ((1 - p) ^ 2 * klFun r) := by linarith
      _ = (2 * (1 - p) ^ 2) * klFun r := by ring
      _ ≤ ρ * klFun r := mul_le_mul_of_nonneg_right hsq hkl
  · rcases le_total r (1 / q) with hrq | hqr
    · -- Regime 2: r ∈ [1, 1/q]
      rcases eq_or_lt_of_le h1r with rfl | h1r_lt
      · simp [edgeKL, klFun]
      · have h1 := edgeKL_le_klFun_a hp_pos hp_lt1 hq0 hq_lt1 hpq hr
        have h2 := klFun_a_le_on_Ioc hp_pos hp_lt1 h1r_lt hrq
        have hkl := klFun_nonneg hr
        have hlogR : Real.log ((1 - p) * (1 / q) + p) ≤ L + Real.log (1 - p + q) := by
          have harg_le : (1 - p) * (1 / q) + p ≤ (1 - p + q) * (1 / q) := by
            field_simp [hq0.ne']
            nlinarith
          have hpos1 : 0 < (1 - p) * (1 / q) + p := by positivity
          calc Real.log ((1 - p) * (1 / q) + p)
              ≤ Real.log ((1 - p + q) * (1 / q)) := Real.log_le_log hpos1 harg_le
            _ = Real.log (1 - p + q) + Real.log (1 / q) :=
                Real.log_mul (by linarith) (div_pos one_pos hq0).ne'
            _ = L + Real.log (1 - p + q) := by ring
        have hcoeff : 2 * (1 - p) * (Real.log ((1 - p) * (1 / q) + p) / L) ≤ ρ := by
          have hfrac : Real.log ((1 - p) * (1 / q) + p) / L ≤
              1 - Real.log 2 / L + 2 * (c / L + q) / L := by
            rw [div_le_iff₀ hLpos]
            have htot : Real.log ((1 - p) * (1 / q) + p) ≤
                L + (-Real.log 2 + 2 * (c / L + q)) := by linarith
            have hrhs : (1 - Real.log 2 / L + 2 * (c / L + q) / L) * L =
                L - Real.log 2 + 2 * (c / L + q) := by field_simp [hLpos.ne']
            linarith
          have h21p_pos : 0 ≤ 2 * (1 - p) := by linarith
          have hfac_nonneg : 0 ≤ 1 - Real.log 2 / L + 2 * (c / L + q) / L := by
            have : Real.log 2 / L < 1 := by rw [div_lt_one hLpos]; linarith
            have : 0 ≤ 2 * (c / L + q) / L := by positivity
            linarith
          have hprod : 2 * (1 - p) * (Real.log ((1 - p) * (1 / q) + p) / L) ≤
              (1 + 2 * c / L) * (1 - Real.log 2 / L + 2 * (c / L + q) / L) :=
            le_trans (mul_le_mul_of_nonneg_left hfrac h21p_pos)
              (mul_le_mul_of_nonneg_right h2_1p hfac_nonneg)
          have hq_term : 2 * (c / L + q) / L ≤ 2 * (c + 1) / L ^ 2 := by
            have := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcq (by norm_num : (0 : ℝ) ≤ 2)) hLpos.le
            convert this using 1; ring
          have h1c : 1 + 2 * c / L ≤ 2 := by
            have : 2 * c / L < 1 := by rw [div_lt_one hLpos]; linarith
            linarith
          have hsub : 0 ≤ 2 * c / L * Real.log 2 / L := by
            have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
            positivity
          have hprod2 : (1 + 2 * c / L) * (2 * (c / L + q) / L) ≤ 4 * (c + 1) / L ^ 2 := by
            calc (1 + 2 * c / L) * (2 * (c / L + q) / L)
                ≤ 2 * (2 * (c + 1) / L ^ 2) :=
                  mul_le_mul h1c hq_term (by positivity) (by norm_num)
              _ = 4 * (c + 1) / L ^ 2 := by ring
          have hid : (1 + 2 * c / L) * (1 - Real.log 2 / L + 2 * (c / L + q) / L) =
              1 - δ / L - (2 * c / L * Real.log 2 / L) +
              (1 + 2 * c / L) * (2 * (c / L + q) / L) := by
            simp only [δ]; ring
          have hsmall : 4 * (c + 1) / L ^ 2 ≤ δ / (4 * L) := by
            have hmul := div_le_div_of_nonneg_right h_err1 hLpos.le
            have h1' : 2 * (c + 1) / L / L = 2 * (c + 1) / L ^ 2 := by ring
            have h2' : δ / 8 / L = δ / (8 * L) := by ring
            rw [h1', h2'] at hmul
            linarith [show 4 * (c + 1) / L ^ 2 = 2 * (2 * (c + 1) / L ^ 2) by ring,
                      show 2 * (δ / (8 * L)) = δ / (4 * L) by ring]
          have hδL : δ / L = 4 * (δ / (4 * L)) := by ring
          have hδ4_pos : 0 < δ / (4 * L) := by positivity
          linarith [hprod, hid, hsub, hprod2, hsmall, hδL, hδ4_pos,
                    show ρ = 1 - δ / (4 * L) from rfl]
        calc 2 * edgeKL p q r ≤ 2 * klFun ((1 - p) * r + p) := by linarith
          _ ≤ 2 * ((1 - p) * (Real.log ((1 - p) * (1 / q) + p) / L) * klFun r) := by linarith
          _ = (2 * (1 - p) * (Real.log ((1 - p) * (1 / q) + p) / L)) * klFun r := by ring
          _ ≤ ρ * klFun r := mul_le_mul_of_nonneg_right hcoeff hkl
    · -- Regime 3: r ≥ 1/q
      have hrpos : 0 < r := lt_of_lt_of_le (div_pos one_pos hq0) hqr
      have h1 := edgeKL_le_qr_klFun hp_pos hp_lt1 hq0 hq_lt1 hpq h1r
      have hlogr : L ≤ Real.log r := Real.log_le_log (div_pos one_pos hq0) hqr
      have hkl_lo : r * (L - 1) ≤ klFun r := by
        have hmul : r * L ≤ r * Real.log r := mul_le_mul_of_nonneg_left hlogr hrpos.le
        unfold klFun
        linarith only [hmul]
      have hkl2 := qr_klFun_le_regime3 hp_pos hp_lt1 hq0 hpq hqr
      have hcoef : 2 * (1 - p + q) * (L + Real.log (1 - p + q) - 1) + 2 * q ≤ ρ * (L - 1) :=
        regime3_coeff_bound hc0 hc_lt1 hL20 hq0 hp_lt1 h1p_le hq_le_invL2 hlog_1pq h_err1 h_err2
      have hfinal : 2 * ((1 - p + q) * r * (L + Real.log (1 - p + q) - 1) + q * r) ≤
          ρ * (r * (L - 1)) := by
        have hmul := mul_le_mul_of_nonneg_right hcoef hrpos.le
        have hL_eq : (2 * (1 - p + q) * (L + Real.log (1 - p + q) - 1) + 2 * q) * r =
            2 * ((1 - p + q) * r * (L + Real.log (1 - p + q) - 1) + q * r) := by ring
        have hR_eq : ρ * (L - 1) * r = ρ * (r * (L - 1)) := by ring
        rw [hL_eq, hR_eq] at hmul
        exact hmul
      calc 2 * edgeKL p q r
          ≤ 2 * ((q * r) * klFun (((1 - p) * r + p) / (q * r))) := by linarith only [h1]
        _ ≤ 2 * ((1 - p + q) * r * (L + Real.log (1 - p + q) - 1) + q * r) := by
            linarith only [hkl2]
        _ ≤ ρ * (r * (L - 1)) := hfinal
        _ ≤ ρ * klFun r := mul_le_mul_of_nonneg_left hkl_lo hρ_nonneg

/-! ## 4. From Pointwise KL Contraction to Non-Estimability and `pCrit` Upper Bound -/

/-- If `2 * edgeKL p q r ≤ ρ * klFun r` for all `r ≥ 0` with `ρ < 1`, then `¬ Estimable p q`. -/
theorem not_estimable_of_forwardKL_contraction {p q ρ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcontract : ∀ r ≥ 0, 2 * edgeKL p q r ≤ ρ * klFun r) :
    ¬ Estimable p q := by
  have hstep : ∀ n : ℕ,
      klDist (probTree p q (n + 2) .zero) (probTree p q (n + 2) .one) ≤
        ρ * klDist (probTree p q (n + 1) .zero) (probTree p q (n + 1) .one) := by
    intro n
    set P := probTree p q (n + 1) .zero
    set Q := probTree p q (n + 1) .one
    set A := childProb p q P Q .zero
    set B := childProb p q P Q .one
    have hPpos : ∀ x, 0 < P x := probTree_pos_succ hp0 hp1 hq0 hq1 n .zero
    have hQpos : ∀ x, 0 < Q x := probTree_pos_succ hp0 hp1 hq0 hq1 n .one
    have hP1 : ∑ x, P x = 1 := sum_probTree p q (n + 1) .zero
    have hQ1 : ∑ x, Q x = 1 := sum_probTree p q (n + 1) .one
    have hApos : ∀ x, 0 < A x := fun x =>
      childProb_pos_of_pos_sum hp0 hp1 hq0 hq1 (fun y => (hPpos y).le) (fun y => (hQpos y).le)
        (fun y => add_pos (hPpos y) (hQpos y)) .zero x
    have hBpos : ∀ x, 0 < B x := fun x =>
      childProb_pos_of_pos_sum hp0 hp1 hq0 hq1 (fun y => (hPpos y).le) (fun y => (hQpos y).le)
        (fun y => add_pos (hPpos y) (hQpos y)) .one x
    have hA1 : ∑ x, A x = 1 := sum_childProb p q hP1 hQ1 .zero
    have hB1 : ∑ x, B x = 1 := sum_childProb p q hP1 hQ1 .one
    have hprod : klDist (probTree p q (n + 2) .zero) (probTree p q (n + 2) .one) =
        2 * klDist A B := by
      unfold klDist
      rw [sum_binTree_succ]
      exact klDist_prod hApos hBpos hA1 hB1
    rw [hprod, klDist, klDist, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hQx := hQpos x
    have hratio : A x = Q x * ((1 - p) * (P x / Q x) + p) := by
      simp only [A, childProb, trans]; field_simp [hQx.ne']
    have hratioB : B x = Q x * (q * (P x / Q x) + (1 - q)) := by
      simp only [B, childProb, trans]; field_simp [hQx.ne']
    have hdiv : A x / B x = ((1 - p) * (P x / Q x) + p) / (q * (P x / Q x) + (1 - q)) := by
      rw [hratio, hratioB]; field_simp [hQx.ne']
    have hterm : 2 * (B x * klFun (A x / B x)) = Q x * (2 * edgeKL p q (P x / Q x)) := by
      rw [hdiv, hratioB, edgeKL]; ring
    rw [hterm]
    have hcon := hcontract (P x / Q x) (div_nonneg (hPpos x).le hQx.le)
    nlinarith [hQx, hcon]
  set D₁ := klDist (probTree p q 1 .zero) (probTree p q 1 .one)
  have hiter : ∀ k : ℕ,
      klDist (probTree p q (k + 1) .zero) (probTree p q (k + 1) .one) ≤ ρ ^ k * D₁ := by
    intro k
    induction k with
    | zero => simp [D₁]
    | succ k ih =>
        calc klDist (probTree p q (k + 2) .zero) (probTree p q (k + 2) .one)
            ≤ ρ * klDist (probTree p q (k + 1) .zero) (probTree p q (k + 1) .one) := hstep k
          _ ≤ ρ * (ρ ^ k * D₁) := mul_le_mul_of_nonneg_left ih hρ0
          _ = ρ ^ (k + 1) * D₁ := by ring
  rintro ⟨ε, hε, htv⟩
  have hD₁_nonneg : 0 ≤ D₁ :=
    klDist_nonneg (fun x => (probTree_pos_succ hp0 hp1 hq0 hq1 0 .zero x).le)
      (probTree_pos_succ hp0 hp1 hq0 hq1 0 .one)
  have hlim : Filter.Tendsto (fun k : ℕ => ρ ^ k * D₁) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const D₁
  have hev := (Metric.tendsto_atTop.mp hlim) (2 * ε ^ 2) (by positivity)
  obtain ⟨k, hk⟩ := hev
  have hk_lt : ρ ^ k * D₁ < 2 * ε ^ 2 := by
    have := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hρ0 k) hD₁_nonneg)] at this
    exact this
  have hpinsker := pinsker_finite
    (fun x => (probTree_pos_succ hp0 hp1 hq0 hq1 k .zero x).le)
    (probTree_pos_succ hp0 hp1 hq0 hq1 k .one)
    (sum_probTree p q (k + 1) .zero)
    (sum_probTree p q (k + 1) .one)
  have htvk : ε ≤ tvDist p q (k + 1) := htv (k + 1)
  have hsq : 2 * ε ^ 2 ≤ 2 * (tvDist p q (k + 1)) ^ 2 := by nlinarith [hε]
  have hklk := hiter k
  unfold tvDist at hsq
  linarith

/-- **Theorem 1.1 (Unconditional Forward-KL Cusp Upper Bound):**
For every `0 < c < Real.log 2 / 2`, there exists `q₀ > 0` such that for all `q ∈ (0, q₀)`,
`pCrit q ≤ 1 / 2 - c / Real.log (1 / q)`. -/
theorem pCrit_le_half_sub_log_bound {c : ℝ} (hc0 : 0 < c) (hc : c < Real.log 2 / 2) :
    ∃ q₀ > 0, ∀ q, 0 < q → q < q₀ → pCrit q ≤ 1 / 2 - c / Real.log (1 / q) := by
  obtain ⟨q₀, hq₀_pos, hcon⟩ := exists_forwardKL_contraction_cusp hc0 hc
  refine ⟨min q₀ (Real.exp (-(4 * c + 2))), lt_min hq₀_pos (Real.exp_pos _), ?_⟩
  intro q hq0 hqlt
  have hq_lt1 : q < q₀ := lt_of_lt_of_le hqlt (min_le_left _ _)
  have hq_lt2 : q < Real.exp (-(4 * c + 2)) := lt_of_lt_of_le hqlt (min_le_right _ _)
  have hL_gt : 4 * c + 2 < Real.log (1 / q) := by
    have hinv : Real.exp (4 * c + 2) < 1 / q := by
      rw [lt_div_iff₀ hq0]
      have hmul := mul_lt_mul_of_pos_left hq_lt2 (Real.exp_pos (4 * c + 2))
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    have := Real.log_lt_log (Real.exp_pos _) hinv
    rwa [Real.log_exp] at this
  have hL_pos : 0 < Real.log (1 / q) := by linarith
  have hp0_nonneg : 0 ≤ 1 / 2 - c / Real.log (1 / q) := by
    have : c / Real.log (1 / q) < 1 / 4 := by rw [div_lt_iff₀ hL_pos]; linarith
    linarith
  have hq_lt_one : q < 1 := by
    have : Real.exp (-(4 * c + 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  apply pCrit_le_of_not_estimable_above hp0_nonneg
  intro p hp_gt hp_le
  have hp_pos : 0 < p := lt_of_le_of_lt hp0_nonneg hp_gt
  have hp_lt1 : p < 1 := by linarith
  obtain ⟨ρ, hρ1, hρ0, hcontr⟩ := hcon q hq0 hq_lt1 p hp_gt.le hp_le
  exact not_estimable_of_forwardKL_contraction hp_pos hp_lt1 hq0 hq_lt_one hρ0 hρ1 hcontr

/-- Explicit corollary with `c = 1 / 4 < Real.log 2 / 2`:
`pCrit q ≤ 1 / 2 - 1 / (4 * Real.log (1 / q))` for all sufficiently small `q > 0`. -/
theorem pCrit_le_half_sub_quarter_log :
    ∃ q₀ > 0, ∀ q, 0 < q → q < q₀ → pCrit q ≤ 1 / 2 - (1 / 4 : ℝ) / Real.log (1 / q) := by
  have hc : (1 / 4 : ℝ) < Real.log 2 / 2 := by
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have hneg : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
        have := Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)
        linarith
      have he : Real.exp (1 / 2 : ℝ) < 2 := by
        rw [Real.exp_neg] at hneg
        have hmul := mul_lt_mul_of_pos_right hneg (Real.exp_pos (1 / 2 : ℝ))
        rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hmul
        linarith
      have := Real.log_lt_log (Real.exp_pos _) he
      rwa [Real.log_exp] at this
    linarith
  exact pCrit_le_half_sub_log_bound (by norm_num) hc

end Transcendence
