import Mathlib.Tactic
import Mathlib.Data.Fintype.BigOperators

/-!
# Root Bit Estimation on the Complete Binary Tree: Core Model

We formalize the exact asymmetric binary channel broadcast process on the complete binary
tree of depth `n` (`BinTree n`), with transition probabilities:
- `0 → 1` with probability `p` (`0 → 0` with probability `1 - p`)
- `1 → 0` with probability `q` (`1 → 1` with probability `1 - q`)

We define the exact root-conditioned leaf distributions `probTree p q n r`, prove they
form valid probability distributions identical to the bottom-up Markov leaf-expansion
process `leafStep`, define Total Variation distance `tvDist` and `Estimable`, and prove:
1. Data Processing Inequality for any binary estimator (`tvDist_ge_of_estimator`)
2. Monotonicity of `tvDist` in depth (`tvDist_antitone`)
3. Exact 1-bit Galton-Watson coupling bound (`tvDist_succ_le_gw`)
4. Exact bit-flip symmetry `p ↔ q` (`tvDist_swap`, `estimable_swap`)
-/

namespace RootBitEstimation

open scoped BigOperators

/-- Binary labels `0` and `1`. -/
inductive Bit : Type
  | zero : Bit
  | one : Bit
  deriving DecidableEq, Repr

instance : Fintype Bit where
  elems := {Bit.zero, Bit.one}
  complete := by
    intro b
    cases b <;> simp

/-- Flip a bit (`0 ↔ 1`). -/
def Bit.flip : Bit → Bit
  | .zero => .one
  | .one => .zero

@[simp] lemma Bit.flip_flip (b : Bit) : b.flip.flip = b := by
  cases b <;> rfl

/-- Single-edge asymmetric binary channel transition probability `Pr[parent → child]`. -/
def trans (p q : ℝ) : Bit → Bit → ℝ
  | .zero, .zero => 1 - p
  | .zero, .one  => p
  | .one,  .zero => q
  | .one,  .one  => 1 - q

lemma trans_nonneg {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (a b : Bit) : 0 ≤ trans p q a b := by
  cases a <;> cases b <;> simp [trans] <;> linarith

lemma sum_bit {M : Type*} [AddCommMonoid M] (f : Bit → M) :
    ∑ b : Bit, f b = f .zero + f .one := by
  change ({Bit.zero, Bit.one} : Finset Bit).sum f = f .zero + f .one
  simp

lemma sum_trans (p q : ℝ) (a : Bit) : ∑ b : Bit, trans p q a b = 1 := by
  rw [sum_bit]
  cases a <;> simp [trans]

lemma trans_flip (p q : ℝ) (a b : Bit) : trans q p a.flip b.flip = trans p q a b := by
  cases a <;> cases b <;> simp [trans, Bit.flip]

/-- Leaf labelings of a complete binary tree of depth `n`. -/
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

/-- Flip every leaf in a `BinTree n`. -/
def BinTree.flip : {n : ℕ} → BinTree n → BinTree n
  | 0, .leaf b => .leaf b.flip
  | _ + 1, .node l r => .node l.flip r.flip

@[simp] lemma BinTree.flip_flip : {n : ℕ} → (t : BinTree n) → t.flip.flip = t
  | 0, .leaf b => by simp [BinTree.flip]
  | _ + 1, .node l r => by simp [BinTree.flip, BinTree.flip_flip l, BinTree.flip_flip r]

/-- `BinTree.flip` as an equivalence on `BinTree n`. -/
def BinTree.flipEquiv (n : ℕ) : BinTree n ≃ BinTree n where
  toFun := BinTree.flip
  invFun := BinTree.flip
  left_inv := BinTree.flip_flip
  right_inv := BinTree.flip_flip

/-- Child-subtree marginal given parent bit `r` (Section 3's `a_n`, `b_n`). -/
def childProb {α : Type*} (p q : ℝ) (P Q : α → ℝ) : Bit → α → ℝ
  | .zero, t => (1 - p) * P t + p * Q t
  | .one,  t => q * P t + (1 - q) * Q t

lemma childProb_nonneg {α : Type*} {p q : ℝ} {P Q : α → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hP : ∀ t, 0 ≤ P t) (hQ : ∀ t, 0 ≤ Q t) (r : Bit) (t : α) :
    0 ≤ childProb p q P Q r t := by
  cases r <;> simp only [childProb]
  · nlinarith [hP t, hQ t]
  · nlinarith [hP t, hQ t]

lemma sum_childProb {α : Type*} [Fintype α] (p q : ℝ) {P Q : α → ℝ}
    (hP : ∑ t, P t = 1) (hQ : ∑ t, Q t = 1) (r : Bit) :
    ∑ t, childProb p q P Q r t = 1 := by
  cases r <;> simp only [childProb, Finset.sum_add_distrib, ← Finset.mul_sum, hP, hQ] <;> ring

lemma childProb_diff {α : Type*} (p q : ℝ) (P Q : α → ℝ) (t : α) :
    childProb p q P Q .zero t - childProb p q P Q .one t = (1 - p - q) * (P t - Q t) := by
  simp only [childProb]; ring

/-- Exact probability `Pr[σ_n = t | root = r]` at generation `n`. -/
def probTree (p q : ℝ) : (n : ℕ) → Bit → BinTree n → ℝ
  | 0, r, .leaf b => if r = b then 1 else 0
  | n + 1, r, .node l r' =>
      childProb p q (probTree p q n .zero) (probTree p q n .one) r l *
      childProb p q (probTree p q n .zero) (probTree p q n .one) r r'

lemma probTree_nonneg {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ (n : ℕ) (r : Bit) (t : BinTree n), 0 ≤ probTree p q n r t
  | 0, r, .leaf b => by
      simp only [probTree]
      split_ifs <;> norm_num
  | n + 1, r, .node l r' => by
      simp only [probTree]
      apply mul_nonneg
      · exact childProb_nonneg hp0 hp1 hq0 hq1
          (probTree_nonneg hp0 hp1 hq0 hq1 n .zero)
          (probTree_nonneg hp0 hp1 hq0 hq1 n .one) r l
      · exact childProb_nonneg hp0 hp1 hq0 hq1
          (probTree_nonneg hp0 hp1 hq0 hq1 n .zero)
          (probTree_nonneg hp0 hp1 hq0 hq1 n .one) r r'

lemma sum_probTree (p q : ℝ) : ∀ (n : ℕ) (r : Bit), ∑ t : BinTree n, probTree p q n r t = 1
  | 0, r => by
      rw [sum_binTree_zero]
      cases r <;> simp [probTree]
  | n + 1, r => by
      rw [sum_binTree_succ]
      simp only [probTree, ← Finset.mul_sum, ← Finset.sum_mul]
      have hc := sum_childProb p q (sum_probTree p q n .zero) (sum_probTree p q n .one) r
      rw [hc, mul_one]

/-- Exact symmetry swapping `p ↔ q` and flipping all bits. -/
lemma probTree_swap (p q : ℝ) :
    ∀ (n : ℕ) (r : Bit) (t : BinTree n),
      probTree q p n r.flip t.flip = probTree p q n r t
  | 0, r, .leaf b => by
      cases r <;> cases b <;> simp [probTree, Bit.flip, BinTree.flip]
  | n + 1, r, .node l r' => by
      simp only [BinTree.flip, probTree]
      have hchild : ∀ x : BinTree n,
          childProb q p (probTree q p n .zero) (probTree q p n .one) r.flip x.flip =
          childProb p q (probTree p q n .zero) (probTree p q n .one) r x := by
        intro x
        have h0 := probTree_swap p q n .one x
        have h1 := probTree_swap p q n .zero x
        simp only [Bit.flip] at h0 h1
        cases r <;> simp only [Bit.flip, childProb, h0, h1] <;> ring
      rw [hchild l, hchild r']

/-- Bottom-up single-generation leaf-expansion Markov kernel from level `n` to `n + 1`. -/
def leafStep (p q : ℝ) : {n : ℕ} → BinTree n → BinTree (n + 1) → ℝ
  | 0, .leaf b, .node (.leaf b1) (.leaf b2) => trans p q b b1 * trans p q b b2
  | _ + 1, .node l r, .node l' r' => leafStep p q l l' * leafStep p q r r'

lemma leafStep_nonneg {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ {n : ℕ} (t : BinTree n) (t' : BinTree (n + 1)), 0 ≤ leafStep p q t t'
  | 0, .leaf b, .node (.leaf b1) (.leaf b2) =>
      mul_nonneg (trans_nonneg hp0 hp1 hq0 hq1 b b1) (trans_nonneg hp0 hp1 hq0 hq1 b b2)
  | _ + 1, .node l r, .node l' r' =>
      mul_nonneg (leafStep_nonneg hp0 hp1 hq0 hq1 l l') (leafStep_nonneg hp0 hp1 hq0 hq1 r r')

lemma sum_leafStep (p q : ℝ) :
    ∀ {n : ℕ} (t : BinTree n), ∑ t' : BinTree (n + 1), leafStep p q t t' = 1
  | 0, .leaf b => by
      rw [sum_binTree_succ]
      simp_rw [sum_binTree_zero]
      simp only [leafStep]
      have hb : trans p q b .zero + trans p q b .one = 1 := by
        simpa [sum_bit] using sum_trans p q b
      calc
        trans p q b .zero * trans p q b .zero + trans p q b .zero * trans p q b .one +
            (trans p q b .one * trans p q b .zero + trans p q b .one * trans p q b .one)
          = (trans p q b .zero + trans p q b .one) * (trans p q b .zero + trans p q b .one) := by
              ring
        _ = 1 := by rw [hb]; ring
  | n + 1, .node l r => by
      rw [sum_binTree_succ]
      simp only [leafStep, ← Finset.mul_sum, ← Finset.sum_mul,
        sum_leafStep p q l, sum_leafStep p q r]
      ring

/-- Equivalence of the top-down Kronecker recursion (`probTree`) and the bottom-up
leaf-expansion Markov chain (`leafStep`). -/
lemma probTree_succ_eq_sum_leafStep (p q : ℝ) :
    ∀ (n : ℕ) (r : Bit) (t' : BinTree (n + 1)),
      probTree p q (n + 1) r t' = ∑ t : BinTree n, probTree p q n r t * leafStep p q t t'
  | 0, r, .node (.leaf b1) (.leaf b2) => by
      rw [sum_binTree_zero]
      cases r <;> cases b1 <;> cases b2 <;> simp [probTree, childProb, leafStep, trans]
  | n + 1, r, .node l' r' => by
      rw [sum_binTree_succ]
      have hchild : ∀ x' : BinTree (n + 1),
          childProb p q (probTree p q (n + 1) .zero) (probTree p q (n + 1) .one) r x' =
          ∑ x : BinTree n,
            childProb p q (probTree p q n .zero) (probTree p q n .one) r x * leafStep p q x x' := by
        intro x'
        have h0 := probTree_succ_eq_sum_leafStep p q n .zero x'
        have h1 := probTree_succ_eq_sum_leafStep p q n .one x'
        cases r <;> simp only [childProb, h0, h1, Finset.mul_sum, ← Finset.sum_add_distrib]
        · refine Finset.sum_congr rfl fun x _ => by ring
        · refine Finset.sum_congr rfl fun x _ => by ring
      simp only [probTree, leafStep]
      rw [hchild l', hchild r']
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r0 _ => by ring

/-- Total variation distance `D_TV(P_n, Q_n) ∈ [0, 1]` between root-0 and root-1 distributions. -/
noncomputable def tvDist (p q : ℝ) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ t : BinTree n, |probTree p q n .zero t - probTree p q n .one t|

/-- The root bit is estimable iff `D_TV(P_n, Q_n)` stays uniformly bounded away from `0`. -/
def Estimable (p q : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, ε ≤ tvDist p q n

lemma tvDist_nonneg (p q : ℝ) (n : ℕ) : 0 ≤ tvDist p q n := by
  unfold tvDist
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

lemma tvDist_zero (p q : ℝ) : tvDist p q 0 = 1 := by
  unfold tvDist
  rw [sum_binTree_zero]
  simp [probTree]
  norm_num

lemma tvDist_swap (p q : ℝ) (n : ℕ) : tvDist q p n = tvDist p q n := by
  unfold tvDist
  congr 1
  have h := Fintype.sum_equiv (BinTree.flipEquiv n)
    (fun t => |probTree q p n .zero t - probTree q p n .one t|)
    (fun t => |probTree p q n .zero t - probTree p q n .one t|)
    (fun t => by
      have h0 := probTree_swap p q n .one t.flip
      have h1 := probTree_swap p q n .zero t.flip
      simp only [Bit.flip, BinTree.flip_flip] at h0 h1
      simp only [BinTree.flipEquiv, Equiv.coe_fn_mk]
      rw [h0, h1, abs_sub_comm])
  exact h

lemma estimable_swap (p q : ℝ) : Estimable q p ↔ Estimable p q := by
  simp only [Estimable, tvDist_swap]

/-- Data Processing Inequality (monotonicity in depth): `D_TV(n + 1) ≤ D_TV(n)`. -/
theorem tvDist_antitone {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) : tvDist p q (n + 1) ≤ tvDist p q n := by
  unfold tvDist
  gcongr
  calc
    ∑ t' : BinTree (n + 1), |probTree p q (n + 1) .zero t' - probTree p q (n + 1) .one t'|
      = ∑ t' : BinTree (n + 1),
          |∑ t : BinTree n, (probTree p q n .zero t - probTree p q n .one t) * leafStep p q t t'| := by
          refine Finset.sum_congr rfl fun t' _ => ?_
          rw [probTree_succ_eq_sum_leafStep p q n .zero t',
              probTree_succ_eq_sum_leafStep p q n .one t', ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun t _ => by ring
    _ ≤ ∑ t' : BinTree (n + 1),
          ∑ t : BinTree n, |probTree p q n .zero t - probTree p q n .one t| * leafStep p q t t' := by
          refine Finset.sum_le_sum fun t' _ => ?_
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
          rw [abs_mul, abs_of_nonneg (leafStep_nonneg hp0 hp1 hq0 hq1 t t')]
    _ = ∑ t : BinTree n,
          |probTree p q n .zero t - probTree p q n .one t| * ∑ t' : BinTree (n + 1), leafStep p q t t' := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => by rw [Finset.mul_sum]
    _ = ∑ t : BinTree n, |probTree p q n .zero t - probTree p q n .one t| := by
          refine Finset.sum_congr rfl fun t _ => by rw [sum_leafStep p q t, mul_one]

lemma tvDist_antitone_le {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {m n : ℕ} (hmn : m ≤ n) : tvDist p q n ≤ tvDist p q m := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact (tvDist_antitone hp0 hp1 hq0 hq1 _).trans ih

/-- Any binary estimator `est : BinTree n → Bit` gives a rigorous lower bound on `tvDist p q n`. -/
theorem tvDist_ge_of_estimator (p q : ℝ) (n : ℕ) (est : BinTree n → Bit) :
    (∑ t : BinTree n, if est t = .zero then probTree p q n .zero t else 0) -
    (∑ t : BinTree n, if est t = .zero then probTree p q n .one t else 0) ≤ tvDist p q n := by
  have hsum_zero : ∑ t : BinTree n, (probTree p q n .zero t - probTree p q n .one t) = 0 := by
    rw [Finset.sum_sub_distrib, sum_probTree, sum_probTree, sub_self]
  have hpos :
      2 * ((∑ t : BinTree n, if est t = .zero then probTree p q n .zero t else 0) -
           (∑ t : BinTree n, if est t = .zero then probTree p q n .one t else 0)) ≤
      ∑ t : BinTree n, |probTree p q n .zero t - probTree p q n .one t| := by
    have hsplit :
        2 * ((∑ t : BinTree n, if est t = .zero then probTree p q n .zero t else 0) -
             (∑ t : BinTree n, if est t = .zero then probTree p q n .one t else 0)) =
        ∑ t : BinTree n,
          (if est t = .zero then (probTree p q n .zero t - probTree p q n .one t)
           else -(probTree p q n .zero t - probTree p q n .one t)) := by
      have h1 :
          ∑ t : BinTree n,
            (if est t = .zero then (probTree p q n .zero t - probTree p q n .one t)
             else -(probTree p q n .zero t - probTree p q n .one t)) =
          ∑ t : BinTree n,
            (2 * (if est t = .zero then (probTree p q n .zero t - probTree p q n .one t) else 0) -
             (probTree p q n .zero t - probTree p q n .one t)) := by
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
  unfold tvDist
  linarith

/-- Product total variation bound: `D_TV(a ⊗ a, b ⊗ b) ≤ 2 s - s^2` where `s = D_TV(a, b)`.
This is the exact elementary proof of the 1-bit optimal coupling inequality without needing
measure-theoretic coupling machinery. -/
lemma tvDist_prod_le {α : Type*} [Fintype α] {a b : α → ℝ}
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (ha1 : ∑ x, a x = 1) (hb1 : ∑ x, b x = 1) :
    (1 / 2 : ℝ) * ∑ x : α, ∑ y : α, |a x * a y - b x * b y| ≤
      2 * ((1 / 2 : ℝ) * ∑ x, |a x - b x|) - ((1 / 2 : ℝ) * ∑ x, |a x - b x|) ^ 2 := by
  let m : α → ℝ := fun x => min (a x) (b x)
  let u : α → ℝ := fun x => a x - m x
  let v : α → ℝ := fun x => b x - m x
  let s : ℝ := (1 / 2 : ℝ) * ∑ x, |a x - b x|
  have hm_nonneg : ∀ x, 0 ≤ m x := fun x => le_min (ha0 x) (hb0 x)
  have hu_nonneg : ∀ x, 0 ≤ u x := fun x => sub_nonneg.mpr (min_le_left _ _)
  have hv_nonneg : ∀ x, 0 ≤ v x := fun x => sub_nonneg.mpr (min_le_right _ _)
  have huv_abs : ∀ x, u x + v x = |a x - b x| := by
    intro x
    simp only [u, v, m]
    rcases le_total (a x) (b x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have hdiff : ∀ x, u x - v x = a x - b x := fun x => by simp only [u, v]; ring
  have hsum_uv : ∑ x, (u x + v x) = 2 * s := by
    simp only [huv_abs, s]; ring
  have hsum_diff : ∑ x, (u x - v x) = 0 := by
    simp only [hdiff, Finset.sum_sub_distrib, ha1, hb1, sub_self]
  have hsum_u : ∑ x, u x = s := by
    have h1 := Finset.sum_add_distrib (f := u) (g := v) (s := Finset.univ)
    have h2 := Finset.sum_sub_distrib (f := u) (g := v) (s := Finset.univ)
    linarith
  have hsum_v : ∑ x, v x = s := by
    have h1 := Finset.sum_add_distrib (f := u) (g := v) (s := Finset.univ)
    have h2 := Finset.sum_sub_distrib (f := u) (g := v) (s := Finset.univ)
    linarith
  have hsum_m : ∑ x, m x = 1 - s := by
    have h1 : ∑ x, m x + ∑ x, u x = ∑ x, a x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by simp only [u]; ring
    linarith
  have hterm : ∀ x y, |a x * a y - b x * b y| ≤
      m x * (u y + v y) + (u x + v x) * m y + (u x * u y + v x * v y) := by
    intro x y
    have hid : a x * a y - b x * b y =
        m x * (u y - v y) + (u x - v x) * m y + (u x * u y - v x * v y) := by
      simp only [u, v]; ring
    rw [hid]
    have h1 := abs_add_le (m x * (u y - v y) + (u x - v x) * m y) (u x * u y - v x * v y)
    have h2 := abs_add_le (m x * (u y - v y)) ((u x - v x) * m y)
    have h3 : |m x * (u y - v y)| ≤ m x * (u y + v y) := by
      rw [abs_mul, abs_of_nonneg (hm_nonneg x), hdiff y, ← huv_abs y]
    have h4 : |(u x - v x) * m y| ≤ (u x + v x) * m y := by
      rw [abs_mul, abs_of_nonneg (hm_nonneg y), hdiff x, ← huv_abs x]
    have h5 : |u x * u y - v x * v y| ≤ u x * u y + v x * v y := by
      have huu : 0 ≤ u x * u y := mul_nonneg (hu_nonneg x) (hu_nonneg y)
      have hvv : 0 ≤ v x * v y := mul_nonneg (hv_nonneg x) (hv_nonneg y)
      rw [abs_le]
      constructor <;> linarith
    linarith
  have hsum_bound :
      ∑ x : α, ∑ y : α, |a x * a y - b x * b y| ≤
      4 * s * (1 - s) + 2 * s ^ 2 := by
    calc
      ∑ x : α, ∑ y : α, |a x * a y - b x * b y|
        ≤ ∑ x : α, ∑ y : α,
            (m x * (u y + v y) + (u x + v x) * m y + (u x * u y + v x * v y)) := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hterm x y
      _ = (∑ x, m x) * (∑ y, (u y + v y)) + (∑ x, (u x + v x)) * (∑ y, m y) +
          ((∑ x, u x) * (∑ y, u y) + (∑ x, v x) * (∑ y, v y)) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = (1 - s) * (2 * s) + (2 * s) * (1 - s) + (s * s + s * s) := by
            rw [hsum_m, hsum_uv, hsum_u, hsum_v]
      _ = 4 * s * (1 - s) + 2 * s ^ 2 := by ring
  change (1 / 2 : ℝ) * ∑ x : α, ∑ y : α, |a x * a y - b x * b y| ≤ 2 * s - s ^ 2
  linarith

/-- Exact 1-bit Galton-Watson coupling recursion upper-bounding `tvDist`:
`D_TV(n + 1) ≤ 2(|1 - p - q| D_TV(n)) - (|1 - p - q| D_TV(n))^2`. -/
theorem tvDist_succ_le_gw {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) :
    tvDist p q (n + 1) ≤
      2 * (|1 - p - q| * tvDist p q n) - (|1 - p - q| * tvDist p q n) ^ 2 := by
  let a := childProb p q (probTree p q n .zero) (probTree p q n .one) .zero
  let b := childProb p q (probTree p q n .zero) (probTree p q n .one) .one
  have ha0 : ∀ x, 0 ≤ a x := childProb_nonneg hp0 hp1 hq0 hq1
    (probTree_nonneg hp0 hp1 hq0 hq1 n .zero) (probTree_nonneg hp0 hp1 hq0 hq1 n .one) .zero
  have hb0 : ∀ x, 0 ≤ b x := childProb_nonneg hp0 hp1 hq0 hq1
    (probTree_nonneg hp0 hp1 hq0 hq1 n .zero) (probTree_nonneg hp0 hp1 hq0 hq1 n .one) .one
  have ha1 : ∑ x, a x = 1 :=
    sum_childProb p q (sum_probTree p q n .zero) (sum_probTree p q n .one) .zero
  have hb1 : ∑ x, b x = 1 :=
    sum_childProb p q (sum_probTree p q n .zero) (sum_probTree p q n .one) .one
  have hs : (1 / 2 : ℝ) * ∑ x, |a x - b x| = |1 - p - q| * tvDist p q n := by
    have hdiff : ∀ x, |a x - b x| = |1 - p - q| * |probTree p q n .zero x - probTree p q n .one x| := by
      intro x
      simp only [a, b, childProb_diff, abs_mul]
    simp only [hdiff, ← Finset.mul_sum, tvDist]
    ring
  have hmain := tvDist_prod_le ha0 hb0 ha1 hb1
  rw [hs] at hmain
  have htv : tvDist p q (n + 1) = (1 / 2 : ℝ) * ∑ x : BinTree n, ∑ y : BinTree n, |a x * a y - b x * b y| := by
    unfold tvDist
    rw [sum_binTree_succ]
    rfl
  rw [htv]
  exact hmain

end RootBitEstimation
