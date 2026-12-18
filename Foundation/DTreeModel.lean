/-
Copyright (c) 2026 Root Bit Estimation Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Root Bit Estimation Contributors
-/
import Foundation.Model
import Mathlib.Tactic
import Mathlib.Data.Fintype.BigOperators

/-!
# Root Bit Estimation on the Complete `d`-ary Tree: Core Model

We formalize the exact asymmetric binary channel broadcast process on the complete `d`-ary
tree of depth `n` (`DTree d n`), reusing `Bit`, `trans`, and `childProb` from
`RootBitEstimation.Model` with transition probabilities:
- `0 → 1` with probability `p` (`0 → 0` with probability `1 - p`)
- `1 → 0` with probability `q` (`1 → 1` with probability `1 - q`)

We define the exact root-conditioned leaf distributions `probDTree d p q n r`, prove they
form valid probability distributions identical to the bottom-up Markov leaf-expansion
process `leafStepD`, define Total Variation distance `tvDistD` and `EstimableD`, and prove:
1. Data Processing Inequality for any binary estimator (`tvDistD_ge_of_estimator`)
2. Monotonicity of `tvDistD` in depth (`tvDistD_antitone`)
3. Exact 1-bit `d`-ary Galton–Watson coupling bound (`tvDistD_succ_le_gw`:
   `D_TV(n + 1) ≤ 1 - (1 - |1 - p - q| D_TV(n))^d`)
4. Exact bit-flip symmetry `p ↔ q` (`tvDistD_swap`, `estimableD_swap`)
5. Exact equivalence with standard stationary-prior reconstruction (`estimableD_iff_stationaryPostL1`,
   `estimableD_iff_stationaryJointProdTV`, `estimableD_iff_stationaryBayesL2Adv`) and uniform-prior
   0-1 Bayes classification advantage (`estimableD_iff_uniformBayesAdv`)
-/

namespace RootBitEstimationD

open scoped BigOperators
open RootBitEstimation

/-- Leaf labelings of a complete `d`-ary tree of depth `n`. -/
inductive DTree (d : ℕ) : ℕ → Type
  | leaf (b : Bit) : DTree d 0
  | node {n : ℕ} (children : Fin d → DTree d n) : DTree d (n + 1)

instance instDecidableEqDTree (d : ℕ) : ∀ n : ℕ, DecidableEq (DTree d n)
  | 0, .leaf a, .leaf b =>
      if h : a = b then isTrue (by subst h; rfl)
      else isFalse (fun heq => h (by cases heq; rfl))
  | n + 1, .node f, .node g =>
      letI := instDecidableEqDTree d n
      if h : ∀ i : Fin d, f i = g i then
        isTrue (by congr 1; funext i; exact h i)
      else
        isFalse (fun heq => h (fun i => by cases heq; rfl))

/-- Equivalence `DTree d 0 ≃ Bit`. -/
def DTree.equivZero (d : ℕ) : DTree d 0 ≃ Bit where
  toFun | .leaf b => b
  invFun b := .leaf b
  left_inv | .leaf _ => rfl
  right_inv _ := rfl

/-- Equivalence `DTree d (n + 1) ≃ (Fin d → DTree d n)`. -/
def DTree.equivSucc (d n : ℕ) : DTree d (n + 1) ≃ (Fin d → DTree d n) where
  toFun | .node c => c
  invFun c := .node c
  left_inv | .node _ => rfl
  right_inv _ := rfl

instance instFintypeDTree (d : ℕ) : ∀ n : ℕ, Fintype (DTree d n)
  | 0 => Fintype.ofEquiv Bit (DTree.equivZero d).symm
  | n + 1 =>
      letI := instFintypeDTree d n
      Fintype.ofEquiv (Fin d → DTree d n) (DTree.equivSucc d n).symm

lemma sum_dTree_zero {M : Type*} [AddCommMonoid M] {d : ℕ} (f : DTree d 0 → M) :
    ∑ t : DTree d 0, f t = f (.leaf .zero) + f (.leaf .one) := by
  have h := Fintype.sum_equiv (DTree.equivZero d) f (fun b => f (.leaf b)) (fun t => by
    cases t; rfl)
  rw [h, sum_bit]

lemma sum_dTree_succ {M : Type*} [AddCommMonoid M] {d n : ℕ} (f : DTree d (n + 1) → M) :
    ∑ t : DTree d (n + 1), f t = ∑ c : Fin d → DTree d n, f (.node c) :=
  Fintype.sum_equiv (DTree.equivSucc d n) f (fun c => f (.node c)) (fun t => by cases t; rfl)

/-- Flip every leaf in a `DTree d n`. -/
def DTree.flip {d : ℕ} : {n : ℕ} → DTree d n → DTree d n
  | 0, .leaf b => .leaf b.flip
  | _ + 1, .node c => .node (fun i => (c i).flip)

@[simp] lemma DTree.flip_flip {d : ℕ} : {n : ℕ} → (t : DTree d n) → t.flip.flip = t
  | 0, .leaf b => by simp [DTree.flip]
  | _ + 1, .node c => by
      simp only [DTree.flip]
      congr 1
      funext i
      exact DTree.flip_flip (c i)

/-- `DTree.flip` as an equivalence on `DTree d n`. -/
def DTree.flipEquiv (d n : ℕ) : DTree d n ≃ DTree d n where
  toFun := DTree.flip
  invFun := DTree.flip
  left_inv := DTree.flip_flip
  right_inv := DTree.flip_flip

/-- Exact probability `Pr[σ_n = t | root = r]` at generation `n` on the complete `d`-ary tree. -/
def probDTree (d : ℕ) (p q : ℝ) : (n : ℕ) → Bit → DTree d n → ℝ
  | 0, r, .leaf b => if r = b then 1 else 0
  | n + 1, r, .node c =>
      ∏ i : Fin d, childProb p q (probDTree d p q n .zero) (probDTree d p q n .one) r (c i)

lemma probDTree_nonneg {d : ℕ} {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ (n : ℕ) (r : Bit) (t : DTree d n), 0 ≤ probDTree d p q n r t
  | 0, r, .leaf b => by
      simp only [probDTree]
      split_ifs <;> norm_num
  | n + 1, r, .node c => by
      simp only [probDTree]
      have h0 := probDTree_nonneg (d := d) hp0 hp1 hq0 hq1 n .zero
      have h1 := probDTree_nonneg (d := d) hp0 hp1 hq0 hq1 n .one
      exact Finset.prod_nonneg fun i _ => childProb_nonneg hp0 hp1 hq0 hq1 h0 h1 r (c i)

lemma sum_probDTree (d : ℕ) (p q : ℝ) :
    ∀ (n : ℕ) (r : Bit), ∑ t : DTree d n, probDTree d p q n r t = 1
  | 0, r => by
      rw [sum_dTree_zero]
      cases r <;> simp [probDTree]
  | n + 1, r => by
      rw [sum_dTree_succ]
      simp only [probDTree]
      rw [← Fintype.prod_sum]
      have hc := sum_childProb p q (sum_probDTree d p q n .zero) (sum_probDTree d p q n .one) r
      simp [hc]

/-- Exact symmetry swapping `p ↔ q` and flipping all leaves. -/
lemma probDTree_swap (d : ℕ) (p q : ℝ) :
    ∀ (n : ℕ) (r : Bit) (t : DTree d n),
      probDTree d q p n r.flip t.flip = probDTree d p q n r t
  | 0, r, .leaf b => by
      cases r <;> cases b <;> simp [probDTree, Bit.flip, DTree.flip]
  | n + 1, r, .node c => by
      simp only [DTree.flip, probDTree]
      refine Finset.prod_congr rfl fun i _ => ?_
      have h0 := probDTree_swap d p q n .one (c i)
      have h1 := probDTree_swap d p q n .zero (c i)
      simp only [Bit.flip] at h0 h1
      cases r <;> simp only [Bit.flip, childProb, h0, h1] <;> ring

/-- Bottom-up single-generation leaf-expansion Markov kernel from level `n` to `n + 1`. -/
def leafStepD (d : ℕ) (p q : ℝ) : {n : ℕ} → DTree d n → DTree d (n + 1) → ℝ
  | 0, .leaf b, .node c =>
      ∏ i : Fin d, trans p q b ((DTree.equivZero d) (c i))
  | _ + 1, .node c, .node c' =>
      ∏ i : Fin d, leafStepD d p q (c i) (c' i)

lemma leafStepD_nonneg {d : ℕ} {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ {n : ℕ} (t : DTree d n) (t' : DTree d (n + 1)), 0 ≤ leafStepD d p q t t'
  | 0, .leaf b, .node c =>
      Finset.prod_nonneg fun i _ => trans_nonneg hp0 hp1 hq0 hq1 b ((DTree.equivZero d) (c i))
  | _ + 1, .node c, .node c' =>
      Finset.prod_nonneg fun i _ => leafStepD_nonneg hp0 hp1 hq0 hq1 (c i) (c' i)

lemma sum_leafStepD (d : ℕ) (p q : ℝ) :
    ∀ {n : ℕ} (t : DTree d n), ∑ t' : DTree d (n + 1), leafStepD d p q t t' = 1
  | 0, .leaf b => by
      rw [sum_dTree_succ]
      simp only [leafStepD]
      rw [← Fintype.prod_sum (fun (_ : Fin d) (x : DTree d 0) =>
        RootBitEstimation.trans p q b ((DTree.equivZero d) x))]
      refine Finset.prod_eq_one fun i _ => ?_
      have h := Fintype.sum_equiv (DTree.equivZero d)
        (fun x => trans p q b ((DTree.equivZero d) x)) (fun b' => trans p q b b') (fun _ => rfl)
      rw [h, sum_trans]
  | n + 1, .node c => by
      rw [sum_dTree_succ]
      simp only [leafStepD]
      rw [← Fintype.prod_sum]
      refine Finset.prod_eq_one fun i _ => sum_leafStepD d p q (c i)

/-- Equivalence of the top-down Kronecker recursion (`probDTree`) and the bottom-up
leaf-expansion Markov chain (`leafStepD`). -/
lemma probDTree_succ_eq_sum_leafStepD (d : ℕ) (p q : ℝ) :
    ∀ (n : ℕ) (r : Bit) (t' : DTree d (n + 1)),
      probDTree d p q (n + 1) r t' =
        ∑ t : DTree d n, probDTree d p q n r t * leafStepD d p q t t'
  | 0, r, .node c => by
      rw [sum_dTree_zero]
      simp only [probDTree, leafStepD]
      cases r
      · simp only [↓reduceIte, one_mul, reduceCtorEq, zero_mul, add_zero]
        refine Finset.prod_congr rfl fun i _ => ?_
        cases h : c i with
        | leaf b =>
            cases b <;> simp [childProb, probDTree, DTree.equivZero, RootBitEstimation.trans]
      · simp only [reduceCtorEq, zero_mul, ↓reduceIte, one_mul, zero_add]
        refine Finset.prod_congr rfl fun i _ => ?_
        cases h : c i with
        | leaf b =>
            cases b <;> simp [childProb, probDTree, DTree.equivZero, RootBitEstimation.trans]
  | n + 1, r, .node c' => by
      rw [sum_dTree_succ]
      have hchild : ∀ x' : DTree d (n + 1),
          childProb p q (probDTree d p q (n + 1) .zero)
            (probDTree d p q (n + 1) .one) r x' =
          ∑ x : DTree d n,
            childProb p q (probDTree d p q n .zero) (probDTree d p q n .one) r x *
              leafStepD d p q x x' := by
        intro x'
        have h0 := probDTree_succ_eq_sum_leafStepD d p q n .zero x'
        have h1 := probDTree_succ_eq_sum_leafStepD d p q n .one x'
        cases r <;> simp only [childProb, h0, h1, Finset.mul_sum, ← Finset.sum_add_distrib]
        · refine Finset.sum_congr rfl fun x _ => by ring
        · refine Finset.sum_congr rfl fun x _ => by ring
      simp only [probDTree, leafStepD]
      calc ∏ i : Fin d, childProb p q (probDTree d p q (n + 1) .zero)
              (probDTree d p q (n + 1) .one) r (c' i)
          = ∏ i : Fin d, ∑ x : DTree d n,
              childProb p q (probDTree d p q n .zero) (probDTree d p q n .one) r x *
                leafStepD d p q x (c' i) :=
            Finset.prod_congr rfl fun i _ => hchild (c' i)
        _ = ∑ c : Fin d → DTree d n, ∏ i : Fin d,
              (childProb p q (probDTree d p q n .zero) (probDTree d p q n .one) r (c i) *
                leafStepD d p q (c i) (c' i)) := Fintype.prod_sum _
        _ = ∑ c : Fin d → DTree d n,
              (∏ i : Fin d, childProb p q (probDTree d p q n .zero)
                (probDTree d p q n .one) r (c i)) *
              (∏ i : Fin d, leafStepD d p q (c i) (c' i)) :=
            Finset.sum_congr rfl fun c _ => Finset.prod_mul_distrib

/-- Total variation distance `D_TV(P_n, Q_n) ∈ [0, 1]` on the complete `d`-ary tree. -/
noncomputable def tvDistD (d : ℕ) (p q : ℝ) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ t : DTree d n, |probDTree d p q n .zero t - probDTree d p q n .one t|

/-- The root bit on the complete `d`-ary tree is estimable iff `D_TV` stays bounded
away from `0`. -/
def EstimableD (d : ℕ) (p q : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, ε ≤ tvDistD d p q n

lemma tvDistD_nonneg (d : ℕ) (p q : ℝ) (n : ℕ) : 0 ≤ tvDistD d p q n := by
  unfold tvDistD
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

lemma tvDistD_zero (d : ℕ) (p q : ℝ) : tvDistD d p q 0 = 1 := by
  unfold tvDistD
  rw [sum_dTree_zero]
  simp [probDTree]
  norm_num

lemma tvDistD_swap (d : ℕ) (p q : ℝ) (n : ℕ) : tvDistD d q p n = tvDistD d p q n := by
  unfold tvDistD
  congr 1
  exact Fintype.sum_equiv (DTree.flipEquiv d n)
    (fun t => |probDTree d q p n .zero t - probDTree d q p n .one t|)
    (fun t => |probDTree d p q n .zero t - probDTree d p q n .one t|)
    (fun t => by
      have h0 := probDTree_swap d p q n .one t.flip
      have h1 := probDTree_swap d p q n .zero t.flip
      simp only [Bit.flip, DTree.flip_flip] at h0 h1
      simp only [DTree.flipEquiv, Equiv.coe_fn_mk]
      rw [h0, h1, abs_sub_comm])

lemma estimableD_swap (d : ℕ) (p q : ℝ) : EstimableD d q p ↔ EstimableD d p q := by
  simp only [EstimableD, tvDistD_swap]

/-- Data Processing Inequality (monotonicity in depth): `D_TV(n + 1) ≤ D_TV(n)`. -/
theorem tvDistD_antitone {d : ℕ} {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) : tvDistD d p q (n + 1) ≤ tvDistD d p q n := by
  unfold tvDistD
  gcongr
  calc
    ∑ t' : DTree d (n + 1),
        |probDTree d p q (n + 1) .zero t' - probDTree d p q (n + 1) .one t'|
      = ∑ t' : DTree d (n + 1),
          |∑ t : DTree d n, (probDTree d p q n .zero t - probDTree d p q n .one t) *
            leafStepD d p q t t'| := by
          refine Finset.sum_congr rfl fun t' _ => ?_
          rw [probDTree_succ_eq_sum_leafStepD d p q n .zero t',
              probDTree_succ_eq_sum_leafStepD d p q n .one t', ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun t _ => by ring
    _ ≤ ∑ t' : DTree d (n + 1),
          ∑ t : DTree d n, |probDTree d p q n .zero t - probDTree d p q n .one t| *
            leafStepD d p q t t' := by
          refine Finset.sum_le_sum fun t' _ => ?_
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
          rw [abs_mul, abs_of_nonneg (leafStepD_nonneg hp0 hp1 hq0 hq1 t t')]
    _ = ∑ t : DTree d n,
          |probDTree d p q n .zero t - probDTree d p q n .one t| *
            ∑ t' : DTree d (n + 1), leafStepD d p q t t' := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => by rw [Finset.mul_sum]
    _ = ∑ t : DTree d n, |probDTree d p q n .zero t - probDTree d p q n .one t| := by
          refine Finset.sum_congr rfl fun t _ => by rw [sum_leafStepD d p q t, mul_one]

lemma tvDistD_antitone_le {d : ℕ} {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) {m n : ℕ} (hmn : m ≤ n) : tvDistD d p q n ≤ tvDistD d p q m := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact (tvDistD_antitone hp0 hp1 hq0 hq1 _).trans ih

/-- Any binary estimator `est : DTree d n → Bit` gives a rigorous lower bound on `tvDistD`. -/
theorem tvDistD_ge_of_estimator (d : ℕ) (p q : ℝ) (n : ℕ) (est : DTree d n → Bit) :
    (∑ t : DTree d n, if est t = .zero then probDTree d p q n .zero t else 0) -
    (∑ t : DTree d n, if est t = .zero then probDTree d p q n .one t else 0) ≤
      tvDistD d p q n := by
  have hsum_zero :
      ∑ t : DTree d n, (probDTree d p q n .zero t - probDTree d p q n .one t) = 0 := by
    rw [Finset.sum_sub_distrib, sum_probDTree, sum_probDTree, sub_self]
  have hpos :
      2 * ((∑ t : DTree d n, if est t = .zero then probDTree d p q n .zero t else 0) -
           (∑ t : DTree d n, if est t = .zero then probDTree d p q n .one t else 0)) ≤
      ∑ t : DTree d n, |probDTree d p q n .zero t - probDTree d p q n .one t| := by
    have hsplit :
        2 * ((∑ t : DTree d n, if est t = .zero then probDTree d p q n .zero t else 0) -
             (∑ t : DTree d n, if est t = .zero then probDTree d p q n .one t else 0)) =
        ∑ t : DTree d n,
          (if est t = .zero then (probDTree d p q n .zero t - probDTree d p q n .one t)
           else -(probDTree d p q n .zero t - probDTree d p q n .one t)) := by
      have h1 :
          ∑ t : DTree d n,
            (if est t = .zero then (probDTree d p q n .zero t - probDTree d p q n .one t)
             else -(probDTree d p q n .zero t - probDTree d p q n .one t)) =
          ∑ t : DTree d n,
            (2 * (if est t = .zero then (probDTree d p q n .zero t - probDTree d p q n .one t)
                  else 0) -
             (probDTree d p q n .zero t - probDTree d p q n .one t)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs <;> ring
      rw [h1, Finset.sum_sub_distrib, hsum_zero, sub_zero, ← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs
    · exact le_abs_self _
    · exact neg_le_abs _
  unfold tvDistD
  linarith

/-- `d`-fold product total variation bound:
`D_TV(a^{\otimes d}, b^{\otimes d}) ≤ 1 - (1 - D_TV(a, b))^d`,
proved via overlap supermultiplicativity `min(∏ a_i, ∏ b_i) ≥ ∏ min(a_i, b_i)`. -/
lemma tvDistD_prod_le {α : Type*} [Fintype α] (d : ℕ) {a b : α → ℝ}
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (ha1 : ∑ x, a x = 1) (hb1 : ∑ x, b x = 1) :
    (1 / 2 : ℝ) * ∑ c : Fin d → α, |∏ i : Fin d, a (c i) - ∏ i : Fin d, b (c i)| ≤
      1 - (1 - (1 / 2 : ℝ) * ∑ x, |a x - b x|) ^ d := by
  let m : α → ℝ := fun x => min (a x) (b x)
  let s : ℝ := (1 / 2 : ℝ) * ∑ x, |a x - b x|
  have hm_nonneg : ∀ x, 0 ≤ m x := fun x => le_min (ha0 x) (hb0 x)
  have habs_min : ∀ u v : ℝ, |u - v| = u + v - 2 * min u v := by
    intro u v
    rcases le_total u v with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have hsum_m : ∑ x, m x = 1 - s := by
    have h1 : ∑ x, |a x - b x| = ∑ x, (a x + b x - 2 * m x) :=
      Finset.sum_congr rfl fun x _ => habs_min (a x) (b x)
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ha1, hb1, ← Finset.mul_sum] at h1
    change ∑ x, m x = 1 - (1 / 2 : ℝ) * ∑ x, |a x - b x|
    linarith
  have hmin_prod : ∀ c : Fin d → α,
      ∏ i : Fin d, m (c i) ≤ min (∏ i : Fin d, a (c i)) (∏ i : Fin d, b (c i)) := by
    intro c
    refine le_min ?_ ?_
    · gcongr with i _
      · exact fun j _ => hm_nonneg (c j)
      · exact min_le_left _ _
    · gcongr with i _
      · exact fun j _ => hm_nonneg (c j)
      · exact min_le_right _ _
  have hsum_abs :
      ∑ c : Fin d → α, |∏ i : Fin d, a (c i) - ∏ i : Fin d, b (c i)| ≤
        2 - 2 * (1 - s) ^ d := by
    calc ∑ c : Fin d → α, |∏ i : Fin d, a (c i) - ∏ i : Fin d, b (c i)|
        = ∑ c : Fin d → α, (∏ i : Fin d, a (c i) + ∏ i : Fin d, b (c i) -
            2 * min (∏ i : Fin d, a (c i)) (∏ i : Fin d, b (c i))) :=
          Finset.sum_congr rfl fun c _ => habs_min _ _
      _ ≤ ∑ c : Fin d → α, (∏ i : Fin d, a (c i) + ∏ i : Fin d, b (c i) -
            2 * ∏ i : Fin d, m (c i)) :=
          Finset.sum_le_sum fun c _ => by linarith [hmin_prod c]
      _ = (∑ c : Fin d → α, ∏ i : Fin d, a (c i)) +
          (∑ c : Fin d → α, ∏ i : Fin d, b (c i)) -
          2 * (∑ c : Fin d → α, ∏ i : Fin d, m (c i)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∏ _ : Fin d, ∑ x : α, a x) + (∏ _ : Fin d, ∑ x : α, b x) -
          2 * (∏ _ : Fin d, ∑ x : α, m x) := by
          rw [Fintype.prod_sum, Fintype.prod_sum, Fintype.prod_sum]
      _ = 2 - 2 * (1 - s) ^ d := by
          rw [ha1, hb1, hsum_m]
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow]
          ring
  change (1 / 2 : ℝ) * ∑ c : Fin d → α, |∏ i : Fin d, a (c i) - ∏ i : Fin d, b (c i)| ≤
    1 - (1 - s) ^ d
  linarith

/-- Exact 1-bit `d`-ary Galton–Watson coupling recursion upper-bounding `tvDistD`:
`D_TV(n + 1) ≤ 1 - (1 - |1 - p - q| D_TV(n))^d`. -/
theorem tvDistD_succ_le_gw {d : ℕ} {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (n : ℕ) :
    tvDistD d p q (n + 1) ≤ 1 - (1 - |1 - p - q| * tvDistD d p q n) ^ d := by
  let a := childProb p q (probDTree d p q n .zero) (probDTree d p q n .one) .zero
  let b := childProb p q (probDTree d p q n .zero) (probDTree d p q n .one) .one
  have ha0 : ∀ x, 0 ≤ a x := childProb_nonneg hp0 hp1 hq0 hq1
    (probDTree_nonneg hp0 hp1 hq0 hq1 n .zero)
    (probDTree_nonneg hp0 hp1 hq0 hq1 n .one) .zero
  have hb0 : ∀ x, 0 ≤ b x := childProb_nonneg hp0 hp1 hq0 hq1
    (probDTree_nonneg hp0 hp1 hq0 hq1 n .zero)
    (probDTree_nonneg hp0 hp1 hq0 hq1 n .one) .one
  have ha1 : ∑ x, a x = 1 :=
    sum_childProb p q (sum_probDTree d p q n .zero) (sum_probDTree d p q n .one) .zero
  have hb1 : ∑ x, b x = 1 :=
    sum_childProb p q (sum_probDTree d p q n .zero) (sum_probDTree d p q n .one) .one
  have hs : (1 / 2 : ℝ) * ∑ x, |a x - b x| = |1 - p - q| * tvDistD d p q n := by
    have hdiff : ∀ x, |a x - b x| =
        |1 - p - q| * |probDTree d p q n .zero x - probDTree d p q n .one x| := by
      intro x; simp only [a, b, childProb_diff, abs_mul]
    simp only [hdiff, ← Finset.mul_sum, tvDistD]
    ring
  have hmain := tvDistD_prod_le d ha0 hb0 ha1 hb1
  rw [hs] at hmain
  have htv : tvDistD d p q (n + 1) =
      (1 / 2 : ℝ) * ∑ c : Fin d → DTree d n, |∏ i : Fin d, a (c i) - ∏ i : Fin d, b (c i)| := by
    unfold tvDistD
    rw [sum_dTree_succ]
    rfl
  rw [htv]
  exact hmain

/-! ## Bridge Lemmas: Stationary-Prior Reconstruction & Bayes Advantage Equivalences -/

/-- Stationary distribution `π = (q / (p + q), p / (p + q))` of the asymmetric channel `(p, q)`. -/
noncomputable def stationaryPrior (p q : ℝ) : Bit → ℝ
  | .zero => q / (p + q)
  | .one  => p / (p + q)

lemma sum_stationaryPrior {p q : ℝ} (hpq : p + q ≠ 0) :
    ∑ r : Bit, stationaryPrior p q r = 1 := by
  rw [sum_bit]
  simp only [stationaryPrior]
  field_simp [hpq]
  ring

/-- Stationarity check `π M = π` for `stationaryPrior p q`. -/
lemma stationaryPrior_is_stationary {p q : ℝ} (hpq : p + q ≠ 0) (b : Bit) :
    ∑ a : Bit, stationaryPrior p q a * RootBitEstimation.trans p q a b = stationaryPrior p q b := by
  rw [sum_bit]
  cases b <;> simp only [stationaryPrior, RootBitEstimation.trans] <;> field_simp [hpq] <;> ring

/-- Stationary-prior marginal leaf distribution `μ_n(τ) = π₀ P_n(τ) + π₁ Q_n(τ)`. -/
noncomputable def stationaryLeafLaw (d : ℕ) (p q : ℝ) (n : ℕ) (t : DTree d n) : ℝ :=
  stationaryPrior p q .zero * probDTree d p q n .zero t +
    stationaryPrior p q .one * probDTree d p q n .one t

lemma stationaryLeafLaw_nonneg {d : ℕ} {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) (t : DTree d n) :
    0 ≤ stationaryLeafLaw d p q n t := by
  unfold stationaryLeafLaw stationaryPrior
  have hP := probDTree_nonneg hp0 hp1 hq0 hq1 n .zero t
  have hQ := probDTree_nonneg hp0 hp1 hq0 hq1 n .one t
  have h0 : 0 ≤ q / (p + q) := div_nonneg hq0 (add_nonneg hp0 hq0)
  have h1 : 0 ≤ p / (p + q) := div_nonneg hp0 (add_nonneg hp0 hq0)
  nlinarith

lemma sum_stationaryLeafLaw {d : ℕ} {p q : ℝ} (hpq : p + q ≠ 0) (n : ℕ) :
    ∑ t : DTree d n, stationaryLeafLaw d p q n t = 1 := by
  unfold stationaryLeafLaw
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_probDTree, sum_probDTree, mul_one, mul_one]
  simpa [sum_bit] using sum_stationaryPrior hpq

/-- Stationary-prior posterior root probability `Pr_π(ρ = 0 | τ_n)`. -/
noncomputable def stationaryPostZero (d : ℕ) (p q : ℝ) (n : ℕ) (t : DTree d n) : ℝ :=
  stationaryPrior p q .zero * probDTree d p q n .zero t / stationaryLeafLaw d p q n t

/-- Standard stationary-prior reconstruction metric (expected posterior `L¹` shift):
`E_{μ_n}[|Pr_π(ρ = 0 | τ_n) - π₀|]`. -/
noncomputable def stationaryPostL1 (d : ℕ) (p q : ℝ) (n : ℕ) : ℝ :=
  ∑ t : DTree d n,
    stationaryLeafLaw d p q n t * |stationaryPostZero d p q n t - stationaryPrior p q .zero|

/-- Joint-vs-product total variation distance `TV(P_{ρ, τ_n}, π ⊗ μ_n)` under the stationary prior. -/
noncomputable def stationaryJointProdTV (d : ℕ) (p q : ℝ) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ r : Bit, ∑ t : DTree d n,
    |stationaryPrior p q r * probDTree d p q n r t -
      stationaryPrior p q r * stationaryLeafLaw d p q n t|

/-- Stationary-prior `L²` (MMSE) Bayes advantage: reduction in squared-error risk of the
Bayes-optimal predictor `Pr_π(ρ = 0 | τ_n)` over the constant prior guess `π₀`. -/
noncomputable def stationaryBayesL2Adv (d : ℕ) (p q : ℝ) (n : ℕ) : ℝ :=
  ∑ t : DTree d n,
    stationaryLeafLaw d p q n t * (stationaryPostZero d p q n t - stationaryPrior p q .zero) ^ 2

private lemma stationary_post_diff_mul_mu {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (n : ℕ) (t : DTree d n) :
    stationaryLeafLaw d p q n t * |stationaryPostZero d p q n t - stationaryPrior p q .zero| =
      stationaryPrior p q .zero * stationaryPrior p q .one *
        |probDTree d p q n .zero t - probDTree d p q n .one t| := by
  have hpq : p + q ≠ 0 := (add_pos hp0 hq0).ne'
  have hπ0 : 0 < stationaryPrior p q .zero := div_pos hq0 (add_pos hp0 hq0)
  have hπ1 : 0 < stationaryPrior p q .one := div_pos hp0 (add_pos hp0 hq0)
  have hsumπ : stationaryPrior p q .zero + stationaryPrior p q .one = 1 := by
    simpa [sum_bit] using sum_stationaryPrior hpq
  have hP := probDTree_nonneg hp0.le hp1 hq0.le hq1 n .zero t
  have hQ := probDTree_nonneg hp0.le hp1 hq0.le hq1 n .one t
  have hμ0 := stationaryLeafLaw_nonneg hp0.le hp1 hq0.le hq1 n t
  rcases eq_or_lt_of_le hμ0 with hμ_eq | hμ_pos
  · have hμ_zero : stationaryLeafLaw d p q n t = 0 := hμ_eq.symm
    have hPz : probDTree d p q n .zero t = 0 := by
      unfold stationaryLeafLaw at hμ_zero; nlinarith
    have hQz : probDTree d p q n .one t = 0 := by
      unfold stationaryLeafLaw at hμ_zero; nlinarith
    simp [hμ_zero, hPz, hQz]
  · have hdiff :
        stationaryPostZero d p q n t - stationaryPrior p q .zero =
          stationaryPrior p q .zero * stationaryPrior p q .one *
            (probDTree d p q n .zero t - probDTree d p q n .one t) /
            stationaryLeafLaw d p q n t := by
      unfold stationaryPostZero
      field_simp [hμ_pos.ne']
      unfold stationaryLeafLaw
      have h1 : stationaryPrior p q .one = 1 - stationaryPrior p q .zero := by linarith
      rw [h1]; ring
    rw [hdiff, abs_div, abs_of_pos hμ_pos, mul_div_cancel₀ _ hμ_pos.ne', abs_mul,
      abs_of_pos (mul_pos hπ0 hπ1)]

/-- Exact identity: `E_{μ_n}[|Pr_π(ρ = 0 | τ_n) - π₀|] = 2 π₀ π₁ · tvDistD d p q n`. -/
theorem stationaryPostL1_eq_two_pi0_pi1_tvDistD {d : ℕ} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1) (n : ℕ) :
    stationaryPostL1 d p q n =
      2 * stationaryPrior p q .zero * stationaryPrior p q .one * tvDistD d p q n := by
  unfold stationaryPostL1 tvDistD
  simp_rw [stationary_post_diff_mul_mu hp0 hp1 hq0 hq1 n, ← Finset.mul_sum]
  ring

/-- Exact identity: `TV(P_{ρ, τ_n}, π ⊗ μ_n) = 2 π₀ π₁ · tvDistD d p q n`. -/
theorem stationaryJointProdTV_eq_two_pi0_pi1_tvDistD {d : ℕ} {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (n : ℕ) :
    stationaryJointProdTV d p q n =
      2 * stationaryPrior p q .zero * stationaryPrior p q .one * tvDistD d p q n := by
  have hpq : p + q ≠ 0 := (add_pos hp0 hq0).ne'
  have hπ0 : 0 < stationaryPrior p q .zero := div_pos hq0 (add_pos hp0 hq0)
  have hπ1 : 0 < stationaryPrior p q .one := div_pos hp0 (add_pos hp0 hq0)
  have hsumπ : stationaryPrior p q .zero + stationaryPrior p q .one = 1 := by
    simpa [sum_bit] using sum_stationaryPrior hpq
  unfold stationaryJointProdTV tvDistD
  rw [sum_bit]
  have h0 : ∀ t : DTree d n,
      |stationaryPrior p q .zero * probDTree d p q n .zero t -
        stationaryPrior p q .zero * stationaryLeafLaw d p q n t| =
      stationaryPrior p q .zero * stationaryPrior p q .one *
        |probDTree d p q n .zero t - probDTree d p q n .one t| := by
    intro t
    have hrew : stationaryPrior p q .zero * probDTree d p q n .zero t -
        stationaryPrior p q .zero * stationaryLeafLaw d p q n t =
        stationaryPrior p q .zero * stationaryPrior p q .one *
          (probDTree d p q n .zero t - probDTree d p q n .one t) := by
      unfold stationaryLeafLaw
      have h1 : stationaryPrior p q .one = 1 - stationaryPrior p q .zero := by linarith
      rw [h1]; ring
    rw [hrew, abs_mul, abs_of_pos (mul_pos hπ0 hπ1)]
  have h1 : ∀ t : DTree d n,
      |stationaryPrior p q .one * probDTree d p q n .one t -
        stationaryPrior p q .one * stationaryLeafLaw d p q n t| =
      stationaryPrior p q .zero * stationaryPrior p q .one *
        |probDTree d p q n .zero t - probDTree d p q n .one t| := by
    intro t
    have hrew : stationaryPrior p q .one * probDTree d p q n .one t -
        stationaryPrior p q .one * stationaryLeafLaw d p q n t =
        -(stationaryPrior p q .zero * stationaryPrior p q .one *
          (probDTree d p q n .zero t - probDTree d p q n .one t)) := by
      unfold stationaryLeafLaw
      have h1 : stationaryPrior p q .zero = 1 - stationaryPrior p q .one := by linarith
      rw [h1]; ring
    rw [hrew, abs_neg, abs_mul, abs_of_pos (mul_pos hπ0 hπ1)]
  simp_rw [h0, h1, ← Finset.mul_sum]
  ring

/-- **Bridge Lemma 1 (Standard Stationary-Prior Reconstruction Equivalence):**
For `0 < p ≤ 1` and `0 < q ≤ 1`, `EstimableD d p q` is equivalent to non-vanishing
stationary-prior expected posterior `L¹` shift `E_{μ_n}[|Pr_π(ρ = 0 | τ_n) - π₀|]`. -/
theorem estimableD_iff_stationaryPostL1 {d : ℕ} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    EstimableD d p q ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, ε ≤ stationaryPostL1 d p q n := by
  have hc : 0 < 2 * stationaryPrior p q .zero * stationaryPrior p q .one := by
    have hπ0 : 0 < stationaryPrior p q .zero := div_pos hq0 (add_pos hp0 hq0)
    have hπ1 : 0 < stationaryPrior p q .one := div_pos hp0 (add_pos hp0 hq0)
    positivity
  constructor
  · rintro ⟨ε, hε, htv⟩
    refine ⟨2 * stationaryPrior p q .zero * stationaryPrior p q .one * ε, mul_pos hc hε,
      fun n => ?_⟩
    rw [stationaryPostL1_eq_two_pi0_pi1_tvDistD hp0 hp1 hq0 hq1 n]
    exact mul_le_mul_of_nonneg_left (htv n) hc.le
  · rintro ⟨ε, hε, hL1⟩
    refine ⟨ε / (2 * stationaryPrior p q .zero * stationaryPrior p q .one), div_pos hε hc,
      fun n => ?_⟩
    rw [div_le_iff₀ hc]
    have h := hL1 n
    rw [stationaryPostL1_eq_two_pi0_pi1_tvDistD hp0 hp1 hq0 hq1 n] at h
    linarith

/-- **Bridge Lemma 1b (Joint-vs-Product TV Equivalence):**
For `0 < p` and `0 < q`, `EstimableD d p q` is equivalent to non-vanishing joint-vs-product
total variation `TV(P_{ρ, τ_n}, π ⊗ μ_n)` under the stationary prior. -/
theorem estimableD_iff_stationaryJointProdTV {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) :
    EstimableD d p q ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, ε ≤ stationaryJointProdTV d p q n := by
  have hc : 0 < 2 * stationaryPrior p q .zero * stationaryPrior p q .one := by
    have hπ0 : 0 < stationaryPrior p q .zero := div_pos hq0 (add_pos hp0 hq0)
    have hπ1 : 0 < stationaryPrior p q .one := div_pos hp0 (add_pos hp0 hq0)
    positivity
  constructor
  · rintro ⟨ε, hε, htv⟩
    refine ⟨2 * stationaryPrior p q .zero * stationaryPrior p q .one * ε, mul_pos hc hε,
      fun n => ?_⟩
    rw [stationaryJointProdTV_eq_two_pi0_pi1_tvDistD hp0 hq0 n]
    exact mul_le_mul_of_nonneg_left (htv n) hc.le
  · rintro ⟨ε, hε, htv⟩
    refine ⟨ε / (2 * stationaryPrior p q .zero * stationaryPrior p q .one), div_pos hε hc,
      fun n => ?_⟩
    rw [div_le_iff₀ hc]
    have h := htv n
    rw [stationaryJointProdTV_eq_two_pi0_pi1_tvDistD hp0 hq0 n] at h
    linarith

/-- Two-sided comparison between stationary-prior `L²` (MMSE) Bayes advantage and `tvDistD`:
`(2 π₀ π₁ · tvDistD)^2 ≤ stationaryBayesL2Adv ≤ 2 π₀ π₁ · tvDistD`. -/
theorem stationaryBayesL2Adv_bounds {d : ℕ} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1) (n : ℕ) :
    (2 * stationaryPrior p q .zero * stationaryPrior p q .one * tvDistD d p q n) ^ 2 ≤
      stationaryBayesL2Adv d p q n ∧
    stationaryBayesL2Adv d p q n ≤
      2 * stationaryPrior p q .zero * stationaryPrior p q .one * tvDistD d p q n := by
  have hpq : p + q ≠ 0 := (add_pos hp0 hq0).ne'
  have hsumμ : ∑ t : DTree d n, stationaryLeafLaw d p q n t = 1 := sum_stationaryLeafLaw hpq n
  rw [← stationaryPostL1_eq_two_pi0_pi1_tvDistD hp0 hp1 hq0 hq1 n]
  constructor
  · -- Elementary variance identity `0 ≤ ∑ μ (|f| - m)^2 = ∑ μ f^2 - m^2`.
    set m : ℝ := stationaryPostL1 d p q n
    have hnn : 0 ≤ ∑ t : DTree d n, stationaryLeafLaw d p q n t *
        (|stationaryPostZero d p q n t - stationaryPrior p q .zero| - m) ^ 2 :=
      Finset.sum_nonneg fun t _ =>
        mul_nonneg (stationaryLeafLaw_nonneg hp0.le hp1 hq0.le hq1 n t) (sq_nonneg _)
    have hexpand :
        ∑ t : DTree d n, stationaryLeafLaw d p q n t *
          (|stationaryPostZero d p q n t - stationaryPrior p q .zero| - m) ^ 2 =
        stationaryBayesL2Adv d p q n - m ^ 2 := by
      have hpt : ∀ t : DTree d n,
          stationaryLeafLaw d p q n t *
            (|stationaryPostZero d p q n t - stationaryPrior p q .zero| - m) ^ 2 =
          stationaryLeafLaw d p q n t *
            (stationaryPostZero d p q n t - stationaryPrior p q .zero) ^ 2 -
          2 * m * (stationaryLeafLaw d p q n t *
            |stationaryPostZero d p q n t - stationaryPrior p q .zero|) +
          m ^ 2 * stationaryLeafLaw d p q n t := by
        intro t
        have hsq : |stationaryPostZero d p q n t - stationaryPrior p q .zero| ^ 2 =
            (stationaryPostZero d p q n t - stationaryPrior p q .zero) ^ 2 := sq_abs _
        linear_combination stationaryLeafLaw d p q n t * hsq
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hsumμ]
      change stationaryBayesL2Adv d p q n - 2 * m * m + m ^ 2 * 1 = stationaryBayesL2Adv d p q n - m ^ 2
      ring
    linarith
  · -- Pointwise bound `|post - π₀| ≤ 1` since `post, π₀ ∈ [0, 1]`.
    have hπ0_nn : 0 ≤ stationaryPrior p q .zero := div_nonneg hq0.le (add_pos hp0 hq0).le
    have hπ1_nn : 0 ≤ stationaryPrior p q .one := div_nonneg hp0.le (add_pos hp0 hq0).le
    have hsumπ : stationaryPrior p q .zero + stationaryPrior p q .one = 1 := by
      simpa [sum_bit] using sum_stationaryPrior hpq
    unfold stationaryBayesL2Adv stationaryPostL1
    refine Finset.sum_le_sum fun t _ => ?_
    have hμ0 := stationaryLeafLaw_nonneg hp0.le hp1 hq0.le hq1 n t
    have hpost_nn : 0 ≤ stationaryPostZero d p q n t := by
      unfold stationaryPostZero
      exact div_nonneg (mul_nonneg hπ0_nn (probDTree_nonneg hp0.le hp1 hq0.le hq1 n .zero t)) hμ0
    have hpost_le1 : stationaryPostZero d p q n t ≤ 1 := by
      rcases eq_or_lt_of_le hμ0 with hμ_eq | hμ_pos
      · unfold stationaryPostZero; rw [← hμ_eq, div_zero]; norm_num
      · unfold stationaryPostZero
        rw [div_le_one hμ_pos]
        unfold stationaryLeafLaw
        linarith [mul_nonneg hπ1_nn (probDTree_nonneg hp0.le hp1 hq0.le hq1 n .one t)]
    have habs_le1 : |stationaryPostZero d p q n t - stationaryPrior p q .zero| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq_le : (stationaryPostZero d p q n t - stationaryPrior p q .zero) ^ 2 ≤
        |stationaryPostZero d p q n t - stationaryPrior p q .zero| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (stationaryPostZero d p q n t - stationaryPrior p q .zero)]
    exact mul_le_mul_of_nonneg_left hsq_le hμ0

/-- **Bridge Lemma 2 (Stationary-Prior `L²` / MMSE Bayes Advantage Equivalence):**
For `0 < p ≤ 1` and `0 < q ≤ 1`, `EstimableD d p q` is equivalent to non-vanishing
stationary-prior `L²` Bayes advantage `Var_{μ_n}(Pr_π(ρ = 0 | τ_n))`. -/
theorem estimableD_iff_stationaryBayesL2Adv {d : ℕ} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    EstimableD d p q ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, ε ≤ stationaryBayesL2Adv d p q n := by
  have hc : 0 < 2 * stationaryPrior p q .zero * stationaryPrior p q .one := by
    have hπ0 : 0 < stationaryPrior p q .zero := div_pos hq0 (add_pos hp0 hq0)
    have hπ1 : 0 < stationaryPrior p q .one := div_pos hp0 (add_pos hp0 hq0)
    positivity
  constructor
  · rintro ⟨ε, hε, htv⟩
    refine ⟨(2 * stationaryPrior p q .zero * stationaryPrior p q .one * ε) ^ 2,
      sq_pos_of_pos (mul_pos hc hε), fun n => ?_⟩
    have hlo := (stationaryBayesL2Adv_bounds (d := d) hp0 hp1 hq0 hq1 n).1
    have hmul : 2 * stationaryPrior p q .zero * stationaryPrior p q .one * ε ≤
        2 * stationaryPrior p q .zero * stationaryPrior p q .one * tvDistD d p q n :=
      mul_le_mul_of_nonneg_left (htv n) hc.le
    exact le_trans (by nlinarith [mul_pos hc hε]) hlo
  · rintro ⟨ε, hε, hL2⟩
    refine ⟨ε / (2 * stationaryPrior p q .zero * stationaryPrior p q .one), div_pos hε hc,
      fun n => ?_⟩
    rw [div_le_iff₀ hc]
    have hhi := (stationaryBayesL2Adv_bounds (d := d) hp0 hp1 hq0 hq1 n).2
    linarith [hL2 n]

/-- Fair-coin (uniform-prior `1/2, 1/2`) root-bit guessing accuracy of an estimator `est`. -/
noncomputable def uniformGuessAcc (d : ℕ) (p q : ℝ) (n : ℕ) (est : DTree d n → Bit) : ℝ :=
  (1 / 2 : ℝ) * (∑ t : DTree d n, if est t = .zero then probDTree d p q n .zero t else 0) +
    (1 / 2 : ℝ) * (∑ t : DTree d n, if est t = .one then probDTree d p q n .one t else 0)

/-- Optimal fair-coin Bayes classification advantage over random 50/50 guessing. -/
theorem uniformGuessAcc_le_half_add_half_tvDistD (d : ℕ) (p q : ℝ) (n : ℕ)
    (est : DTree d n → Bit) :
    uniformGuessAcc d p q n est ≤ 1 / 2 + (1 / 2 : ℝ) * tvDistD d p q n := by
  have h1 : ∑ t : DTree d n, (if est t = .one then probDTree d p q n .one t else 0) =
      1 - ∑ t : DTree d n, (if est t = .zero then probDTree d p q n .one t else 0) := by
    have hsplit : ∀ t : DTree d n,
        (if est t = .zero then probDTree d p q n .one t else 0) +
          (if est t = .one then probDTree d p q n .one t else 0) =
        probDTree d p q n .one t := by
      intro t; cases est t <;> simp
    have hsum := Finset.sum_congr rfl fun t (_ : t ∈ Finset.univ) => hsplit t
    rw [Finset.sum_add_distrib, sum_probDTree] at hsum
    linarith
  have hge := tvDistD_ge_of_estimator d p q n est
  unfold uniformGuessAcc
  linarith

/-- The maximum-likelihood estimator achieves exact fair-coin Bayes accuracy `1/2 + (1/2) TV_n`. -/
theorem exists_uniformMAP_acc_eq_half_add_half_tvDistD (d : ℕ) (p q : ℝ) (n : ℕ) :
    ∃ est : DTree d n → Bit,
      uniformGuessAcc d p q n est = 1 / 2 + (1 / 2 : ℝ) * tvDistD d p q n := by
  classical
  let est : DTree d n → Bit :=
    fun t => if probDTree d p q n .one t ≤ probDTree d p q n .zero t then .zero else .one
  refine ⟨est, ?_⟩
  have hpt : ∀ t : DTree d n,
      (if est t = .zero then probDTree d p q n .zero t else 0) +
        (if est t = .one then probDTree d p q n .one t else 0) =
      (1 / 2 : ℝ) * (probDTree d p q n .zero t + probDTree d p q n .one t +
        |probDTree d p q n .zero t - probDTree d p q n .one t|) := by
    intro t
    by_cases h : probDTree d p q n .one t ≤ probDTree d p q n .zero t
    · simp only [est, h, ↓reduceIte, reduceCtorEq, add_zero]
      rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring
    · simp only [est, h, ↓reduceIte, reduceCtorEq, zero_add]
      have hlt : probDTree d p q n .zero t < probDTree d p q n .one t := not_le.mp h
      rw [abs_of_neg (sub_neg.mpr hlt)]; ring
  unfold uniformGuessAcc tvDistD
  rw [← mul_add, ← Finset.sum_add_distrib]
  simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, sum_probDTree]
  ring

/-- **Bridge Lemma 3 (Fair-Coin 0-1 Bayes Classification Advantage Equivalence):**
`EstimableD d p q` is equivalent to the existence of estimators strictly beating 50/50 guessing
by a uniform margin `ε > 0` at every depth `n`. -/
theorem estimableD_iff_uniformBayesAdv (d : ℕ) (p q : ℝ) :
    EstimableD d p q ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, ∃ est : DTree d n → Bit,
        1 / 2 + ε ≤ uniformGuessAcc d p q n est := by
  constructor
  · rintro ⟨ε, hε, htv⟩
    refine ⟨ε / 2, half_pos hε, fun n => ?_⟩
    obtain ⟨est, heq⟩ := exists_uniformMAP_acc_eq_half_add_half_tvDistD d p q n
    exact ⟨est, by linarith [htv n]⟩
  · rintro ⟨ε, hε, hacc⟩
    refine ⟨2 * ε, by linarith, fun n => ?_⟩
    obtain ⟨est, hest⟩ := hacc n
    have hle := uniformGuessAcc_le_half_add_half_tvDistD d p q n est
    linarith

end RootBitEstimationD
