import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Foundation.DTreeModel
import CurvedPhaseBoundary.CurvedWingDetachmentAllD

/-!
# All-`d` Elementary `K`-State Cusp Lower Bound (`d ≥ 2`)

For EVERY branching degree `d ≥ 2`, we construct an explicit deterministic bottom-up
`K`-state monotone counter (`K ≥ 50`) on `DTree d n`:
- Leaf `0` maps to `K - 1`; leaf `1` maps to `0`;
- An internal node with child states `s₁, …, s_d ∈ {0, …, K - 1}` maps to
  `min (K - 1) ((∑ i, s_i) - 1)`.

Using ONLY:
1. A 15-line finite Abel-summation stochastic dominance lemma on `Fin K`,
2. A 2-event pairwise-disjoint lower bound (`E_single` + `E_pair`) on the uniform
   subsolution `u_lo(k) = c (K - k)` at `p_K = 1 - 1/d - 8/(d K)`,
3. A 2-case union + Markov bound on `Y_i = (2 d)^{S_i} - 1` for the geometric
   supersolution `v_hi(k) = B (2 d)^{-k}` valid for ALL `q ∈ (0, q_K]`,
4. Data Processing (`tvDistD_ge_of_estimator`),

we prove unconditionally for EVERY `d ≥ 2`:
- Discrete family (`estimableD_cusp_counter_all_d`): for every `K ≥ 50` and `0 < q ≤ q_K(d)`,
  `EstimableD d (1 - 1/d - 8/(d K)) q`.
- Continuous cusp lower bound (`pCritD_ge_cusp_sub_log_bound_all_d`):
  `∃ q₀ > 0, ∀ q ∈ (0, q₀), (1 - 1/d) - (16 * Real.log (2 * d) / d) / Real.log (1 / q) ≤ pCritD d q`.
-/

namespace CataloguedProofsAllD.ExplicitCuspLowerAllD

open scoped BigOperators
open RootBitEstimation
open RootBitEstimationD
open CataloguedProofsAllD.CurvedWingDetachmentAllD

/-! ### Part I: Finite Abel-Summation Stochastic Dominance on `Fin K` -/

/-- Exact finite Abel-summation identity on `Fin K`:
`∑ s : Fin K, w s * f s = f 0 * (∑ s, w s) + ∑ m ∈ range (K - 1), (f(m+1) - f(m)) * tail(m+1)`. -/
private lemma sum_fin_abel {K : ℕ} (hK : 1 ≤ K) (w : Fin K → ℝ) (f : Fin K → ℝ) :
    ∑ s : Fin K, w s * f s =
      f ⟨0, hK⟩ * (∑ s : Fin K, w s) +
      ∑ m : Fin (K - 1),
        (f ⟨m.1 + 1, by omega⟩ - f ⟨m.1, by omega⟩) *
          (∑ s : Fin K, if m.1 + 1 ≤ s.1 then w s else 0) := by
  -- Swap the order of summation in the double sum
  have hswap :
      ∑ m : Fin (K - 1),
        (f ⟨m.1 + 1, by omega⟩ - f ⟨m.1, by omega⟩) *
          (∑ s : Fin K, if m.1 + 1 ≤ s.1 then w s else 0) =
      ∑ s : Fin K, w s *
        (∑ m : Fin (K - 1), if m.1 + 1 ≤ s.1 then (f ⟨m.1 + 1, by omega⟩ - f ⟨m.1, by omega⟩) else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> ring
  rw [hswap, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have htele : ∀ (n : ℕ) (hn : n < K),
      f ⟨0, hK⟩ +
        ∑ m : Fin (K - 1),
          (if m.1 + 1 ≤ n then f ⟨m.1 + 1, by omega⟩ - f ⟨m.1, by omega⟩ else 0) = f ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero =>
        intro _
        have h0 : ∀ m : Fin (K - 1), ¬ (m.1 + 1 ≤ 0) := fun m => by omega
        simp [h0]
    | succ j ih =>
        intro hj
        let m₀ : Fin (K - 1) := ⟨j, by omega⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m₀)]
        have hm₀ : (if m₀.1 + 1 ≤ j + 1 then f ⟨m₀.1 + 1, by omega⟩ - f ⟨m₀.1, by omega⟩ else 0) =
            f ⟨j + 1, hj⟩ - f ⟨j, by omega⟩ := by
          simp [m₀]
        have hrest :
            ∑ m ∈ Finset.univ.erase m₀,
              (if m.1 + 1 ≤ j + 1 then f ⟨m.1 + 1, by omega⟩ - f ⟨m.1, by omega⟩ else 0) =
            ∑ m : Fin (K - 1),
              (if m.1 + 1 ≤ j then f ⟨m.1 + 1, by omega⟩ - f ⟨m.1, by omega⟩ else 0) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m₀)]
          have h0 : (if m₀.1 + 1 ≤ j then f ⟨m₀.1 + 1, by omega⟩ - f ⟨m₀.1, by omega⟩ else 0) = 0 := by
            simp [m₀]
          rw [h0, zero_add]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hne : m.1 ≠ j := fun h => (Finset.mem_erase.mp hm).1 (Fin.ext h)
          have hiff : m.1 + 1 ≤ j + 1 ↔ m.1 + 1 ≤ j := by omega
          simp only [hiff]
        rw [hm₀, hrest]
        have := ih (by omega)
        linarith
  calc w s * f s = w s * (f ⟨0, hK⟩ +
          ∑ m : Fin (K - 1),
            if m.1 + 1 ≤ s.1 then f ⟨m.1 + 1, by omega⟩ - f ⟨m.1, by omega⟩ else 0) := by
        rw [htele s.1 s.2]
    _ = f ⟨0, hK⟩ * w s + w s *
          ∑ m : Fin (K - 1),
            if m.1 + 1 ≤ s.1 then f ⟨m.1 + 1, by omega⟩ - f ⟨m.1, by omega⟩ else 0 := by ring

/-- 1D finite stochastic dominance: if `w₁, w₂` sum to `1` and `tail(w₁, k) ≤ tail(w₂, k)` for
every `1 ≤ k < K`, then `∑ w₁ f ≤ ∑ w₂ f` for every monotone `f : Fin K → ℝ`. -/
private lemma sum_le_of_tail_le {K : ℕ} (hK : 1 ≤ K) {w₁ w₂ f : Fin K → ℝ}
    (h1 : ∑ s : Fin K, w₁ s = 1) (h2 : ∑ s : Fin K, w₂ s = 1)
    (htail : ∀ k : ℕ, 1 ≤ k → k < K →
      (∑ s : Fin K, if k ≤ s.1 then w₁ s else 0) ≤
      (∑ s : Fin K, if k ≤ s.1 then w₂ s else 0))
    (hf : ∀ a b : Fin K, a.1 ≤ b.1 → f a ≤ f b) :
    ∑ s : Fin K, w₁ s * f s ≤ ∑ s : Fin K, w₂ s * f s := by
  rw [sum_fin_abel hK w₁ f, sum_fin_abel hK w₂ f, h1, h2]
  refine add_le_add le_rfl (Finset.sum_le_sum fun m _ => ?_)
  exact mul_le_mul_of_nonneg_left (htail (m.1 + 1) (by omega) (by omega))
    (sub_nonneg.mpr (hf ⟨m.1, by omega⟩ ⟨m.1 + 1, by omega⟩ (Nat.le_succ m.1)))

/-- `d`-fold finite stochastic dominance for any coordinatewise monotone function
`F : (Fin d → Fin K) → ℝ`. -/
private lemma prod_sum_le_of_tail_le {K : ℕ} (hK : 1 ≤ K) (d : ℕ) {w₁ w₂ : Fin K → ℝ}
    (hw₁ : ∀ s, 0 ≤ w₁ s) (hw₂ : ∀ s, 0 ≤ w₂ s)
    (h1 : ∑ s : Fin K, w₁ s = 1) (h2 : ∑ s : Fin K, w₂ s = 1)
    (htail : ∀ k : ℕ, 1 ≤ k → k < K →
      (∑ s : Fin K, if k ≤ s.1 then w₁ s else 0) ≤
      (∑ s : Fin K, if k ≤ s.1 then w₂ s else 0))
    (F : (Fin d → Fin K) → ℝ)
    (hF : ∀ c₁ c₂ : Fin d → Fin K, (∀ i, (c₁ i).1 ≤ (c₂ i).1) → F c₁ ≤ F c₂) :
    ∑ c : Fin d → Fin K, (∏ i : Fin d, w₁ (c i)) * F c ≤
    ∑ c : Fin d → Fin K, (∏ i : Fin d, w₂ (c i)) * F c := by
  induction d with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, le_refl]
  | succ m ih =>
      let e : (Fin (m + 1) → Fin K) ≃ (Fin m → Fin K) × Fin K :=
        { toFun := fun c => (Fin.init c, c (Fin.last m))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun c => Fin.snoc_init_self c
          right_inv := fun p => by rcases p with ⟨a, b⟩; simp [Fin.init_snoc, Fin.snoc_last] }
      have hsplit : ∀ w : Fin K → ℝ,
          ∑ c : Fin (m + 1) → Fin K, (∏ i : Fin (m + 1), w (c i)) * F c =
          ∑ a : Fin m → Fin K, (∏ i : Fin m, w (a i)) *
            (∑ b : Fin K, w b * F (Fin.snoc a b)) := fun w => by
        have he : ∑ c : Fin (m + 1) → Fin K, (∏ i : Fin (m + 1), w (c i)) * F c =
            ∑ p : (Fin m → Fin K) × Fin K, ((∏ i : Fin m, w (p.1 i)) * w p.2) * F (Fin.snoc p.1 p.2) := by
          refine Fintype.sum_equiv e _ _ fun c => ?_
          have hprod : ∏ i : Fin (m + 1), w (c i) = (∏ i : Fin m, w (Fin.init c i)) * w (c (Fin.last m)) := by
            rw [Fin.prod_univ_castSucc]; rfl
          simp only [e, Equiv.coe_fn_mk, hprod, Fin.snoc_init_self]
        rw [he, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hsplit w₁, hsplit w₂]
      -- Step 1: upgrade the last coordinate `b` from `w₁` to `w₂`
      have hstep1 :
          ∑ a : Fin m → Fin K, (∏ i : Fin m, w₁ (a i)) * (∑ b : Fin K, w₁ b * F (Fin.snoc a b)) ≤
          ∑ a : Fin m → Fin K, (∏ i : Fin m, w₁ (a i)) * (∑ b : Fin K, w₂ b * F (Fin.snoc a b)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => hw₁ (a i))
        refine sum_le_of_tail_le hK h1 h2 htail fun b₁ b₂ hle => ?_
        refine hF (Fin.snoc a b₁) (Fin.snoc a b₂) fun i => ?_
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last, hle]
        · intro j; simp [Fin.snoc_castSucc]
      -- Step 2: upgrade the first `m` coordinates via the induction hypothesis
      have hmono_a : ∀ a₁ a₂ : Fin m → Fin K, (∀ i, (a₁ i).1 ≤ (a₂ i).1) →
          (∑ b : Fin K, w₂ b * F (Fin.snoc a₁ b)) ≤ (∑ b : Fin K, w₂ b * F (Fin.snoc a₂ b)) := by
        intro a₁ a₂ ha
        refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (hw₂ b)
        refine hF (Fin.snoc a₁ b) (Fin.snoc a₂ b) fun i => ?_
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last]
        · intro j; simp [Fin.snoc_castSucc, ha j]
      exact le_trans hstep1 (ih (fun a => ∑ b : Fin K, w₂ b * F (Fin.snoc a b)) hmono_a)

/-! ### Part II: The `d`-ary `K`-State Monotone Counter and Exact Tree Tail Recursion -/

/-- Deterministic bottom-up `K`-state monotone counter on `DTree d n` (`2 ≤ K`).
Leaf `0` maps to `K - 1`; leaf `1` maps to `0`; each internal node merges its `d` children by
`min (K - 1) ((∑ i, s_i) - 1)`. -/
def counterD (d K : ℕ) (hK : 2 ≤ K) : {n : ℕ} → DTree d n → Fin K
  | 0, .leaf .zero => ⟨K - 1, by omega⟩
  | 0, .leaf .one  => ⟨0, by omega⟩
  | _ + 1, .node c =>
      ⟨min (K - 1) ((∑ i : Fin d, (counterD d K hK (c i)).1) - 1), by omega⟩

/-- Binary root-bit estimator derived from `counterD`: outputs `0` iff counter state `≥ 1`. -/
def counterEstD (d K : ℕ) (hK : 2 ≤ K) (n : ℕ) (t : DTree d n) : Bit :=
  if 1 ≤ (counterD d K hK t).1 then .zero else .one

/-- Point mass of `counterD` at state `s : Fin K` under root `r` at depth `n`. -/
def counterMass (d K : ℕ) (hK : 2 ≤ K) (p q : ℝ) (n : ℕ) (r : Bit) (s : Fin K) : ℝ :=
  ∑ t : DTree d n, if counterD d K hK t = s then probDTree d p q n r t else 0

/-- Post-edge child point mass of `counterD` at state `s : Fin K` given parent bit `r`. -/
def counterChildMass (d K : ℕ) (hK : 2 ≤ K) (p q : ℝ) (n : ℕ) (r : Bit) (s : Fin K) : ℝ :=
  childProb p q (counterMass d K hK p q n .zero) (counterMass d K hK p q n .one) r s

/-- Tail probability `Pr[counterD(t) ≥ k | root = r]` at depth `n`. -/
def counterTail (d K : ℕ) (hK : 2 ≤ K) (p q : ℝ) (n : ℕ) (r : Bit) (k : ℕ) : ℝ :=
  ∑ s : Fin K, if k ≤ s.1 then counterMass d K hK p q n r s else 0

private lemma counterMass_nonneg {d K : ℕ} (hK : 2 ≤ K) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) (r : Bit) (s : Fin K) :
    0 ≤ counterMass d K hK p q n r s := by
  unfold counterMass
  refine Finset.sum_nonneg fun t _ => ?_
  split_ifs
  · exact probDTree_nonneg hp0 hp1 hq0 hq1 n r t
  · exact le_rfl

private lemma sum_counterMass {d K : ℕ} (hK : 2 ≤ K) (p q : ℝ) (n : ℕ) (r : Bit) :
    ∑ s : Fin K, counterMass d K hK p q n r s = 1 := by
  unfold counterMass
  rw [Finset.sum_comm]
  have h1 : ∀ t : DTree d n,
      (∑ s : Fin K, if counterD d K hK t = s then probDTree d p q n r t else 0) =
      probDTree d p q n r t := fun t => by simp
  simp_rw [h1]
  exact sum_probDTree d p q n r

private lemma counterTail_eq_tree_sum {d K : ℕ} (hK : 2 ≤ K) (p q : ℝ) (n : ℕ) (r : Bit) (k : ℕ) :
    counterTail d K hK p q n r k =
      ∑ t : DTree d n, if k ≤ (counterD d K hK t).1 then probDTree d p q n r t else 0 := by
  unfold counterTail counterMass
  have h1 : ∀ s : Fin K,
      (if k ≤ s.1 then ∑ t : DTree d n, if counterD d K hK t = s then probDTree d p q n r t else 0 else 0) =
      ∑ t : DTree d n, if k ≤ s.1 ∧ counterD d K hK t = s then probDTree d p q n r t else 0 := fun s => by
    by_cases hks : k ≤ s.1
    · simp [hks]
    · simp [hks]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h2 : ∑ s : Fin K, (if k ≤ s.1 ∧ counterD d K hK t = s then probDTree d p q n r t else 0) =
      ∑ s : Fin K, (if s = counterD d K hK t then (if k ≤ (counterD d K hK t).1 then probDTree d p q n r t else 0) else 0) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases heq : s = counterD d K hK t
    · subst heq; simp
    · have hne : counterD d K hK t ≠ s := Ne.symm heq
      simp [heq, hne]
  rw [h2]; simp

/-- Exact one-generation tail recursion for `counterD` (`1 ≤ k ≤ K - 1`):
`counterTail(n+1, r, k) = ∑ s : Fin d → Fin K, (∏ i, counterChildMass(s_i)) * 1_{∑ s_i ≥ k + 1}`. -/
private lemma counterTail_succ_eq {d K : ℕ} (hK : 2 ≤ K) (p q : ℝ) (n : ℕ) (r : Bit)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k < K) :
    counterTail d K hK p q (n + 1) r k =
      ∑ s : Fin d → Fin K,
        (∏ i : Fin d, counterChildMass d K hK p q n r (s i)) *
          (if k + 1 ≤ ∑ i : Fin d, (s i).1 then 1 else 0) := by
  rw [counterTail_eq_tree_sum, sum_dTree_succ]
  -- Group `c : Fin d → DTree d n` by the tuple of child counter states `s : Fin d → Fin K`
  have hchild_mass : ∀ s : Fin K,
      counterChildMass d K hK p q n r s =
      ∑ t : DTree d n,
        if counterD d K hK t = s then
          childProb p q (probDTree d p q n .zero) (probDTree d p q n .one) r t
        else 0 := fun s => by
    unfold counterChildMass counterMass childProb
    cases r <;> simp only [Finset.mul_sum, ← Finset.sum_add_distrib] <;>
      refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
  have hprod_expand : ∀ s : Fin d → Fin K,
      ∏ i : Fin d, counterChildMass d K hK p q n r (s i) =
      ∑ c : Fin d → DTree d n,
        if (fun i => counterD d K hK (c i)) = s then probDTree d p q (n + 1) r (.node c) else 0 := fun s => by
    simp_rw [hchild_mass]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hcs : (fun i => counterD d K hK (c i)) = s
    · rw [if_pos hcs]
      have hpt : ∀ i : Fin d, counterD d K hK (c i) = s i := fun i => congrFun hcs i
      simp only [probDTree]
      refine Finset.prod_congr rfl fun i _ => by rw [if_pos (hpt i)]
    · rw [if_neg hcs]
      have hex : ∃ i : Fin d, counterD d K hK (c i) ≠ s i := by
        by_contra hall; push Not at hall; exact hcs (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)
  simp_rw [hprod_expand, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hiff : k ≤ (counterD d K hK (.node c)).1 ↔ k + 1 ≤ ∑ i : Fin d, (counterD d K hK (c i)).1 := by
    change k ≤ min (K - 1) ((∑ i : Fin d, (counterD d K hK (c i)).1) - 1) ↔ _
    omega
  have hcollapse :
      ∑ s : Fin d → Fin K,
        (if (fun i => counterD d K hK (c i)) = s then probDTree d p q (n + 1) r (.node c) else 0) *
          (if k + 1 ≤ ∑ i : Fin d, (s i).1 then (1 : ℝ) else 0) =
      if k + 1 ≤ ∑ i : Fin d, (counterD d K hK (c i)).1 then probDTree d p q (n + 1) r (.node c) else 0 := by
    have hrw : ∀ s : Fin d → Fin K,
        (if (fun i => counterD d K hK (c i)) = s then probDTree d p q (n + 1) r (.node c) else 0) *
          (if k + 1 ≤ ∑ i : Fin d, (s i).1 then (1 : ℝ) else 0) =
        if s = (fun i => counterD d K hK (c i)) then
          (if k + 1 ≤ ∑ i : Fin d, (counterD d K hK (c i)).1 then probDTree d p q (n + 1) r (.node c) else 0)
        else 0 := fun s => by
      by_cases hs : s = fun i => counterD d K hK (c i)
      · subst hs; split_ifs <;> ring
      · have hne : (fun i => counterD d K hK (c i)) ≠ s := Ne.symm hs
        simp [hs, hne]
    simp_rw [hrw]; simp
  rw [hcollapse]
  simp only [hiff]

private lemma counterChildMass_nonneg {d K : ℕ} (hK : 2 ≤ K) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) (r : Bit) (s : Fin K) :
    0 ≤ counterChildMass d K hK p q n r s :=
  childProb_nonneg hp0 hp1 hq0 hq1 (counterMass_nonneg hK hp0 hp1 hq0 hq1 n .zero)
    (counterMass_nonneg hK hp0 hp1 hq0 hq1 n .one) r s

private lemma sum_counterChildMass {d K : ℕ} (hK : 2 ≤ K) (p q : ℝ) (n : ℕ) (r : Bit) :
    ∑ s : Fin K, counterChildMass d K hK p q n r s = 1 :=
  sum_childProb p q (sum_counterMass hK p q n .zero) (sum_counterMass hK p q n .one) r

private lemma counterChildTail_eq {d K : ℕ} (hK : 2 ≤ K) (p q : ℝ) (n : ℕ) (r : Bit) (k : ℕ) :
    (∑ s : Fin K, if k ≤ s.1 then counterChildMass d K hK p q n r s else 0) =
      childProb p q (fun _ => counterTail d K hK p q n .zero k)
        (fun _ => counterTail d K hK p q n .one k) r () := by
  unfold counterTail counterChildMass childProb
  cases r <;> simp only [Finset.mul_sum, ← Finset.sum_add_distrib] <;>
    refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring

/-! ### Part III: Uniform-Distribution 2-Event Subsolution (`0`-Root Lower Bound) -/

/-- Bernoulli's inequality: `1 - m * x ≤ (1 - x)^m` for `0 ≤ x ≤ 1`. -/
private lemma one_sub_mul_le_pow' {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ m : ℕ, 1 - (m : ℝ) * x ≤ (1 - x) ^ m
  | 0 => by simp
  | m + 1 => by
      have ih := one_sub_mul_le_pow' hx0 hx1 m
      rw [pow_succ]; push_cast
      have h1 := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 - x by linarith)
      nlinarith [sq_nonneg x]

/-- Exact 2-event pairwise-disjoint lower bound on the uniform-tail distribution `w` on `Fin K`
(`w(m) = α` for `1 ≤ m < K`, `w(0) = 1 - α(K - 1)`):
`∑_{s : Fin d → Fin K} (∏ w(s_i)) * 1_{∑ s_i ≥ k+1}`
`≥ d α (K - k - 1) w(0)^{d-1} + (d(d-1)/2) α^2 ((K-1)^2 - k(k-1)/2) w(0)^{d-2}`. -/
private lemma uniform_two_event_lower {d K : ℕ} (hd : 2 ≤ d) (hK : 2 ≤ K) {α : ℝ}
    (hα0 : 0 ≤ α) (hαK : α * ((K - 1 : ℕ) : ℝ) ≤ 1) {k : ℕ} (hk1 : 1 ≤ k) (hkK : k < K) :
    let w : Fin K → ℝ := fun s => if s.1 = 0 then 1 - α * ((K - 1 : ℕ) : ℝ) else α
    (d : ℝ) * α * ((K - 1 - k : ℕ) : ℝ) * (1 - α * ((K - 1 : ℕ) : ℝ)) ^ (d - 1) +
      ((d : ℝ) * ((d : ℝ) - 1) / 2) * α ^ 2 *
        (((K - 1 : ℕ) : ℝ) ^ 2 - (k : ℝ) * ((k : ℝ) - 1) / 2) *
        (1 - α * ((K - 1 : ℕ) : ℝ)) ^ (d - 2) ≤
      ∑ c : Fin d → Fin K,
        (∏ i : Fin d, w (c i)) * (if k + 1 ≤ ∑ i : Fin d, (c i).1 then 1 else 0) := by
  intro w
  set w0 : ℝ := 1 - α * ((K - 1 : ℕ) : ℝ)
  have hw0 : 0 ≤ w0 := by dsimp [w0]; linarith
  have hw_nn : ∀ s : Fin K, 0 ≤ w s := fun s => by
    dsimp [w]; split_ifs; exact hw0; exact hα0
  -- Define the good set `G` and the two disjoint subsets `S₁` (exact singletons) and `S₂` (exact pairs)
  let G : Finset (Fin d → Fin K) :=
    Finset.univ.filter fun c => k + 1 ≤ ∑ i : Fin d, (c i).1
  let E1 : Fin d → Finset (Fin d → Fin K) := fun i =>
    Finset.univ.filter fun c => k + 1 ≤ (c i).1 ∧ ∀ r : Fin d, r ≠ i → (c r).1 = 0
  let Pidx : Finset (Fin d × Fin d) := Finset.univ.filter fun p => p.1 < p.2
  let E2 : Fin d × Fin d → Finset (Fin d → Fin K) := fun p =>
    Finset.univ.filter fun c =>
      1 ≤ (c p.1).1 ∧ 1 ≤ (c p.2).1 ∧ k + 1 ≤ (c p.1).1 + (c p.2).1 ∧
      ∀ r : Fin d, r ≠ p.1 → r ≠ p.2 → (c r).1 = 0
  let S1 : Finset (Fin d → Fin K) := Finset.univ.biUnion E1
  let S2 : Finset (Fin d → Fin K) := Pidx.biUnion E2
  -- 1. Both `S1` and `S2` are subsets of `G` and are disjoint from each other
  have hS1_sub : S1 ⊆ G := by
    intro c hc
    simp only [S1, Finset.mem_biUnion, Finset.mem_univ, true_and, E1, Finset.mem_filter] at hc
    obtain ⟨i, hi, _⟩ := hc
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
    exact le_trans hi (Finset.single_le_sum (f := fun r => (c r).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have hS2_sub : S2 ⊆ G := by
    intro c hc
    simp only [S2, Finset.mem_biUnion, Pidx, E2, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨⟨i, j⟩, hij, _, _, hsum, _⟩ := hc
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
    have hne : i ≠ j := ne_of_lt hij
    have hsub : ({i, j} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r : Fin d => (c r).1) hsub
      (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair hne] at hle
    exact le_trans hsum hle
  have hS12_disj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [S1, Finset.mem_biUnion, Finset.mem_univ, true_and, E1, Finset.mem_filter] at hc1
    simp only [S2, Finset.mem_biUnion, Pidx, E2, Finset.mem_filter, Finset.mem_univ, true_and] at hc2
    obtain ⟨i, _, hzero1⟩ := hc1
    obtain ⟨⟨a, b⟩, hab, ha1, hb1, _, _⟩ := hc2
    dsimp only at hab ha1 hb1
    by_cases hia : a = i
    · have hbi : b ≠ i := ne_of_gt (hia ▸ hab)
      have := hzero1 b hbi; omega
    · have := hzero1 a hia; omega
  -- 2. Pairwise disjointness within `S1` and `S2`
  have hE1_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin d))) E1 := by
    intro i _ j _ hij
    change Disjoint (E1 i) (E1 j)
    rw [Finset.disjoint_left]
    intro c hci hcj
    simp only [E1, Finset.mem_filter, Finset.mem_univ, true_and] at hci hcj
    have := hci.2 j (Ne.symm hij); omega
  have hE2_disj : Set.PairwiseDisjoint (↑Pidx) E2 := by
    intro p hp q hq hpq
    simp only [Finset.mem_coe, Pidx, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    change Disjoint (E2 p) (E2 q)
    rw [Finset.disjoint_left]
    intro c hcp hcq
    simp only [E2, Finset.mem_filter, Finset.mem_univ, true_and] at hcp hcq
    have hmem : ∀ r : Fin d, (1 ≤ (c r).1 ↔ r = p.1 ∨ r = p.2) := fun r => by
      constructor
      · intro hr; by_contra hnot; push Not at hnot; have := hcp.2.2.2 r hnot.1 hnot.2; omega
      · rintro (rfl | rfl); exact hcp.1; exact hcp.2.1
    have hq1 : q.1 = p.1 ∨ q.1 = p.2 := (hmem q.1).mp hcq.1
    have hq2 : q.2 = p.1 ∨ q.2 = p.2 := (hmem q.2).mp hcq.2.1
    have hp1_eq : q.1 = p.1 := by
      rcases hq1 with h1 | h1
      · exact h1
      · rcases hq2 with h2 | h2
        · exact absurd (lt_trans hq (h2.symm ▸ hp)) (by simp [h1])
        · exact absurd (h1.trans h2.symm) (ne_of_lt hq)
    have hp2_eq : q.2 = p.2 := by
      rcases hq2 with h2 | h2
      · exact absurd (hp1_eq.trans h2.symm) (ne_of_lt hq)
      · exact h2
    exact hpq (Prod.ext hp1_eq.symm hp2_eq.symm)
  -- 3. Evaluate `∑_{c ∈ E1 i} ∏ w(c r) = α * (K - 1 - k) * w0^(d - 1)`
  have hval_E1 : ∀ i : Fin d,
      ∑ c ∈ E1 i, (∏ r : Fin d, w (c r)) = α * ((K - 1 - k : ℕ) : ℝ) * w0 ^ (d - 1) := fun i => by
    have hconst : ∀ c ∈ E1 i, ∏ r : Fin d, w (c r) = α * w0 ^ (d - 1) := fun c hc => by
      simp only [E1, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hwi : w (c i) = α := by dsimp [w]; rw [if_neg (by omega)]
      have hprod : ∏ r ∈ Finset.univ.erase i, w (c r) = w0 ^ (d - 1) := by
        have h1 : ∀ r ∈ Finset.univ.erase i, w (c r) = w0 := fun r hr => by
          have hne : r ≠ i := (Finset.mem_erase.mp hr).1
          dsimp [w]; rw [if_pos (hc.2 r hne)]
        rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
      rw [hwi, hprod]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    -- Count `|(E1 i)| = K - 1 - k`
    have hcard : (E1 i).card = K - 1 - k := by
      let T : Finset (Fin K) := Finset.univ.filter fun x => k + 1 ≤ x.1
      have hbij : (E1 i).card = T.card := by
        refine Finset.card_bij (fun c _ => c i) ?_ ?_ ?_
        · intro c hc; simp only [E1, T, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; exact hc.1
        · intro c₁ hc₁ c₂ hc₂ heq
          simp only [E1, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
          funext r
          by_cases hri : r = i
          · subst hri; exact heq
          · exact Fin.ext ((hc₁.2 r hri).trans (hc₂.2 r hri).symm)
        · intro x hx
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          refine ⟨fun r => if r = i then x else ⟨0, by omega⟩, ?_, by simp⟩
          simp only [E1, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by simpa using hx, fun r hr => by simp [hr]⟩
      have hTcard : T.card = K - 1 - k := by
        have hbij2 : T.card = (Finset.Ico (k + 1) K).card := by
          refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
          · intro x hx; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact Finset.mem_Ico.mpr ⟨hx, x.2⟩
          · intro x₁ _ x₂ _ h; exact Fin.ext h
          · intro m hm; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hm
            exact ⟨⟨m, h2⟩, by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; exact h1, rfl⟩
        rw [hbij2, Nat.card_Ico]; omega
      rw [hbij, hTcard]
    rw [hcard]; ring
  -- 4. Evaluate `∑_{c ∈ E2 p} ∏ w(c r)` for `p ∈ Pidx`
  have hval_E2 : ∀ p ∈ Pidx,
      ∑ c ∈ E2 p, (∏ r : Fin d, w (c r)) =
        α ^ 2 * (((K - 1 : ℕ) : ℝ) ^ 2 - (k : ℝ) * ((k : ℝ) - 1) / 2) * w0 ^ (d - 2) := fun p hp => by
    simp only [Pidx, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hne : p.1 ≠ p.2 := ne_of_lt hp
    have hconst : ∀ c ∈ E2 p, ∏ r : Fin d, w (c r) = α ^ 2 * w0 ^ (d - 2) := fun c hc => by
      simp only [E2, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p.1)]
      have hp2_mem : p.2 ∈ Finset.univ.erase p.1 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p.2⟩
      rw [← Finset.mul_prod_erase _ _ hp2_mem]
      have hw1 : w (c p.1) = α := by dsimp [w]; rw [if_neg (by omega)]
      have hw2 : w (c p.2) = α := by dsimp [w]; rw [if_neg (by omega)]
      have hprod : ∏ r ∈ (Finset.univ.erase p.1).erase p.2, w (c r) = w0 ^ (d - 2) := by
        have h1 : ∀ r ∈ (Finset.univ.erase p.1).erase p.2, w (c r) = w0 := fun r hr => by
          have hr2 : r ≠ p.2 := (Finset.mem_erase.mp hr).1
          have hr1 : r ≠ p.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          dsimp [w]; rw [if_pos (hc.2.2.2 r hr1 hr2)]
        rw [Finset.prod_congr rfl h1, Finset.prod_const,
          Finset.card_erase_of_mem hp2_mem, Finset.card_erase_of_mem (Finset.mem_univ p.1),
          Finset.card_univ, Fintype.card_fin]
        rfl
      rw [hw1, hw2, hprod]; ring
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    -- Count `|(E2 p)| = (K - 1)^2 - k(k - 1)/2`
    let Qall : Finset (Fin K × Fin K) := Finset.univ.filter fun xy => 1 ≤ xy.1.1 ∧ 1 ≤ xy.2.1
    let Qgood : Finset (Fin K × Fin K) := Qall.filter fun xy => k + 1 ≤ xy.1.1 + xy.2.1
    let Qbad : Finset (Fin K × Fin K) := Qall.filter fun xy => ¬ (k + 1 ≤ xy.1.1 + xy.2.1)
    have hbij : (E2 p).card = Qgood.card := by
      refine Finset.card_bij (fun c _ => (c p.1, c p.2)) ?_ ?_ ?_
      · intro c hc; simp only [E2, Qgood, Qall, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact ⟨⟨hc.1, hc.2.1⟩, hc.2.2.1⟩
      · intro c₁ hc₁ c₂ hc₂ heq
        simp only [E2, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
        have h1 : c₁ p.1 = c₂ p.1 := congrArg Prod.fst heq
        have h2 : c₁ p.2 = c₂ p.2 := congrArg Prod.snd heq
        funext r
        by_cases hr1 : r = p.1
        · subst hr1; exact h1
        · by_cases hr2 : r = p.2
          · subst hr2; exact h2
          · exact Fin.ext ((hc₁.2.2.2 r hr1 hr2).trans (hc₂.2.2.2 r hr1 hr2).symm)
      · intro xy hxy
        simp only [Qgood, Qall, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
        refine ⟨fun r => if r = p.1 then xy.1 else if r = p.2 then xy.2 else ⟨0, by omega⟩, ?_, ?_⟩
        · simp only [E2, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by simp [hxy.1.1], by simp [hne.symm, hxy.1.2], by simp [hne.symm, hxy.2],
            fun r hr1 hr2 => by simp [hr1, hr2]⟩
        · simp [hne.symm]
    have hQall_card : Qall.card = (K - 1) ^ 2 := by
      have hpos : (Finset.univ.filter fun x : Fin K => 1 ≤ x.1).card = K - 1 := by
        have h1 : (Finset.univ.filter fun x : Fin K => 1 ≤ x.1).card = (Finset.Ico 1 K).card := by
          refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
          · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact Finset.mem_Ico.mpr ⟨hx, x.2⟩
          · intro _ _ _ _ h; exact Fin.ext h
          · intro m hm; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hm
            exact ⟨⟨m, h2⟩, by simp [h1], rfl⟩
        rw [h1, Nat.card_Ico]
      have hprod : Qall = (Finset.univ.filter fun x : Fin K => 1 ≤ x.1) ×ˢ
          (Finset.univ.filter fun y : Fin K => 1 ≤ y.1) := by
        ext xy; simp [Qall]
      rw [hprod, Finset.card_product, hpos, sq]
    have hQbad_card : 2 * Qbad.card = k * (k - 1) := by
      -- Sum over `x ∈ {1, …, k - 1}` of `|{y : 1 ≤ y ≤ k - x}| = k - x`
      have hbij_bad : Qbad.card = ((Finset.Ico 1 k).biUnion fun x =>
          (Finset.Ico 1 (k + 1 - x)).image fun y => (x, y)).card := by
        refine Finset.card_bij (fun xy _ => (xy.1.1, xy.2.1)) ?_ ?_ ?_
        · intro xy hxy
          simp only [Qbad, Qall, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
          simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image, Prod.mk.injEq]
          exact ⟨xy.1.1, ⟨hxy.1.1, by omega⟩, xy.2.1, ⟨hxy.1.2, by omega⟩, rfl, rfl⟩
        · intro a _ b _ h; exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
        · intro ab hab
          simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image, Prod.mk.injEq] at hab
          obtain ⟨x, ⟨hx1, hxk⟩, y, ⟨hy1, hyk⟩, rfl, rfl⟩ := hab
          refine ⟨(⟨x, by omega⟩, ⟨y, by omega⟩), ?_, rfl⟩
          simp only [Qbad, Qall, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨hx1, hy1⟩, by omega⟩
      have hdisj_bad : Set.PairwiseDisjoint (↑(Finset.Ico 1 k))
          (fun x => (Finset.Ico 1 (k + 1 - x)).image fun y => (x, y)) := by
        intro x₁ _ x₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ab h1 h2
        simp only [Finset.mem_image] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1
        obtain ⟨_, _, h3⟩ := h2
        exact hne (congrArg Prod.fst h3).symm
      rw [hbij_bad, Finset.card_biUnion hdisj_bad]
      have hcard_in : ∀ x ∈ Finset.Ico 1 k,
          ((Finset.Ico 1 (k + 1 - x)).image fun y => (x, y)).card = k - x := fun x hx => by
        rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), Nat.card_Ico]
        have := (Finset.mem_Ico.mp hx).2; omega
      rw [Finset.sum_congr rfl hcard_in]
      have hsum_tri : ∀ m : ℕ, 2 * ∑ x ∈ Finset.Ico 1 m, (m - x) = m * (m - 1) := by
        intro m
        induction m with
        | zero => simp
        | succ n ih =>
            cases n with
            | zero => simp
            | succ r =>
                have hsplit : Finset.Ico 1 (r + 2) = insert (r + 1) (Finset.Ico 1 (r + 1)) := by
                  ext z; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
                rw [hsplit, Finset.sum_insert (by simp)]
                have hshift : ∑ x ∈ Finset.Ico 1 (r + 1), (r + 2 - x) =
                    (∑ x ∈ Finset.Ico 1 (r + 1), (r + 1 - x)) + (Finset.Ico 1 (r + 1)).card := by
                  have hcard1 : (Finset.Ico 1 (r + 1)).card = ∑ _x ∈ Finset.Ico 1 (r + 1), 1 := by simp
                  rw [hcard1, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun x hx => ?_
                  have := (Finset.mem_Ico.mp hx).2; omega
                rw [hshift, Nat.card_Ico]
                have hsub1 : r + 1 + 1 - 1 = r + 1 := by omega
                have hsub2 : r + 1 - 1 = r := by omega
                rw [hsub1]
                rw [hsub2] at ih
                calc 2 * (r + 2 - (r + 1) + (∑ x ∈ Finset.Ico 1 (r + 1), (r + 1 - x) + (r + 1 - 1)))
                      = 2 * ∑ x ∈ Finset.Ico 1 (r + 1), (r + 1 - x) + 2 * (r + 1) := by omega
                  _ = (r + 1) * r + 2 * (r + 1) := by rw [ih]
                  _ = (r + 1 + 1) * (r + 1) := by ring
      exact hsum_tri k
    have hsplit_Q : Qgood.card + Qbad.card = Qall.card := by
      have hdisj : Disjoint Qgood Qbad :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext xy
      simp only [Qgood, Qbad, Finset.mem_union, Finset.mem_filter]
      tauto
    have hcard_real : ((E2 p).card : ℝ) = ((K - 1 : ℕ) : ℝ) ^ 2 - (k : ℝ) * ((k : ℝ) - 1) / 2 := by
      have h1 : (Qgood.card : ℝ) + (Qbad.card : ℝ) = ((K - 1 : ℕ) : ℝ) ^ 2 := by
        have := congrArg (fun n : ℕ => (n : ℝ)) (hsplit_Q.trans hQall_card)
        push_cast at this; exact this
      have h2 : 2 * (Qbad.card : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
        have := congrArg (fun n : ℕ => (n : ℝ)) hQbad_card
        have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub hk1
        push_cast at this; rw [hksub] at this; exact this
      rw [hbij]; linarith
    rw [hcard_real]; ring
  -- 5. Count `|Pidx| = d(d - 1)/2`
  have hPidx_card : (Pidx.card : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
    have h2card : 2 * Pidx.card = d * (d - 1) := by
      let Pgt : Finset (Fin d × Fin d) := Finset.univ.filter fun p => p.2 < p.1
      let Pdiag : Finset (Fin d × Fin d) := Finset.univ.filter fun p => p.1 = p.2
      have hswap : Pgt.card = Pidx.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp; simp only [Pgt, Pidx, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
        · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro p hp; simp only [Pidx, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact ⟨(p.2, p.1), by simp [Pgt, hp], rfl⟩
      have hdiag : Pdiag.card = d := by
        have h1 : Pdiag.card = (Finset.univ : Finset (Fin d)).card := by
          refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro a ha b hb h
            simp only [Pdiag, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            exact Prod.ext h (ha.symm.trans (h.trans hb))
          · intro i _; exact ⟨(i, i), by simp [Pdiag], rfl⟩
        rw [h1, Finset.card_univ, Fintype.card_fin]
      have hunion : Pidx ∪ Pgt ∪ Pdiag = Finset.univ := by
        ext ⟨a, b⟩
        simp only [Pidx, Pgt, Pdiag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases lt_trichotomy a b with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      have hd1 : Disjoint Pidx Pgt := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Pidx, Pgt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact lt_asymm h1 h2
      have hd2 : Disjoint (Pidx ∪ Pgt) Pdiag := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Pidx, Pgt, Pdiag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rcases h1 with h | h <;> rw [h2] at h <;> exact lt_irrefl _ h
      have htot := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hswap, hdiag,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
      have hd1' : 1 ≤ d := by omega
      have hmul : d * (d - 1) + d = d * d := by
        cases d with | zero => omega | succ m => simp [Nat.mul_succ, add_comm]
      omega
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) h2card
    have hdsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := Nat.cast_sub (by omega)
    push_cast at hcast; rw [hdsub] at hcast; linarith
  -- 6. Combine `S1` and `S2` inside `G`
  have hS1_sum : ∑ c ∈ S1, ∏ r : Fin d, w (c r) =
      (d : ℝ) * α * ((K - 1 - k : ℕ) : ℝ) * w0 ^ (d - 1) := by
    rw [Finset.sum_biUnion hE1_disj]
    simp_rw [hval_E1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hS2_sum : ∑ c ∈ S2, ∏ r : Fin d, w (c r) =
      ((d : ℝ) * ((d : ℝ) - 1) / 2) * α ^ 2 *
        (((K - 1 : ℕ) : ℝ) ^ 2 - (k : ℝ) * ((k : ℝ) - 1) / 2) * w0 ^ (d - 2) := by
    rw [Finset.sum_biUnion hE2_disj, Finset.sum_congr rfl hval_E2, Finset.sum_const, nsmul_eq_mul,
      hPidx_card]
    ring
  have hG_eq :
      ∑ c : Fin d → Fin K, (∏ i : Fin d, w (c i)) * (if k + 1 ≤ ∑ i : Fin d, (c i).1 then 1 else 0) =
      ∑ c ∈ G, ∏ i : Fin d, w (c i) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
  rw [hG_eq]
  have hsub : S1 ∪ S2 ⊆ G := Finset.union_subset hS1_sub hS2_sub
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun c : Fin d → Fin K => ∏ i : Fin d, w (c i))
    hsub (fun c _ _ => Finset.prod_nonneg fun i _ => hw_nn (c i))
  rw [Finset.sum_union hS12_disj, hS1_sum, hS2_sum] at hle
  exact hle

/-- Explicit algebraic verification that `u_lo(k) = c(K - k)` (`c = 6 d / ((d - 1) K^2)`) is a
`0`-root subsolution at `p_K = 1 - 1/d - 8/(d K)` for EVERY `d ≥ 2` and EVERY `K ≥ 50`. -/
private lemma subsolution_algebra_all_d {d K : ℕ} (hd : 2 ≤ d) (hK : 50 ≤ K)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k < K) :
    let D : ℝ := (d : ℝ)
    let Kr : ℝ := (K : ℝ)
    let pK : ℝ := 1 - 1 / D - 8 / (D * Kr)
    let c : ℝ := 6 * D / ((D - 1) * Kr ^ 2)
    let α : ℝ := (1 - pK) * c
    c * ((K - k : ℕ) : ℝ) ≤
      D * α * ((K - 1 - k : ℕ) : ℝ) * (1 - α * ((K - 1 : ℕ) : ℝ)) ^ (d - 1) +
        (D * (D - 1) / 2) * α ^ 2 *
          (((K - 1 : ℕ) : ℝ) ^ 2 - (k : ℝ) * ((k : ℝ) - 1) / 2) *
          (1 - α * ((K - 1 : ℕ) : ℝ)) ^ (d - 2) := by
  intro D Kr pK c α
  have hD2 : (2 : ℝ) ≤ D := by dsimp [D]; exact_mod_cast hd
  have hD1 : 0 < D - 1 := by linarith
  have hD0 : 0 < D := by linarith
  have hK50 : (50 : ℝ) ≤ Kr := by dsimp [Kr]; exact_mod_cast hK
  have hK0 : 0 < Kr := by linarith
  have hc0 : 0 < c := by dsimp [c]; positivity
  have h1mp : 1 - pK = (1 + 8 / Kr) / D := by
    dsimp [pK]; field_simp [hD0.ne', hK0.ne']; ring
  have hDα : D * α = (1 + 8 / Kr) * c := by
    dsimp [α]; rw [h1mp]; field_simp [hD0.ne']
  have hDm1α : (D - 1) * α = 6 * (1 + 8 / Kr) / Kr ^ 2 := by
    dsimp [α, c]; rw [h1mp]; field_simp [hD0.ne', hD1.ne', hK0.ne']
  have hα0 : 0 < α := by dsimp [α]; rw [h1mp]; positivity
  -- Bound `(d - 1) * α * (K - 1) ≤ 7 / K`
  have hKm1 : ((K - 1 : ℕ) : ℝ) = Kr - 1 := Nat.cast_sub (by omega)
  have hDm1 : ((d - 1 : ℕ) : ℝ) = D - 1 := Nat.cast_sub (by omega)
  have hDm2 : ((d - 2 : ℕ) : ℝ) = D - 2 := Nat.cast_sub hd
  have hber_arg : (D - 1) * α * (Kr - 1) ≤ 7 / Kr := by
    rw [hDm1α]
    rw [show 6 * (1 + 8 / Kr) / Kr ^ 2 * (Kr - 1) = (6 * (Kr + 8) * (Kr - 1)) / Kr ^ 3 by
      field_simp [hK0.ne']]
    rw [div_le_div_iff₀ (pow_pos hK0 3) hK0]
    nlinarith only [hK50, sq_nonneg Kr]
  have hαK_le1 : α * ((K - 1 : ℕ) : ℝ) ≤ 1 := by
    rw [hKm1]
    have h1 : α * (Kr - 1) ≤ (D - 1) * α * (Kr - 1) := by
      have hpos : 0 < α * (Kr - 1) := mul_pos hα0 (by linarith only [hK50])
      nlinarith only [hD2, hpos]
    have h2 : 7 / Kr ≤ 1 := (div_le_one hK0).mpr (by linarith only [hK50])
    linarith only [h1, hber_arg, h2]
  have hw0_pow1 : 1 - 7 / Kr ≤ (1 - α * ((K - 1 : ℕ) : ℝ)) ^ (d - 1) := by
    have h1 := one_sub_mul_le_pow' (mul_nonneg hα0.le (Nat.cast_nonneg _)) hαK_le1 (d - 1)
    rw [hDm1, hKm1] at h1
    rw [hKm1]
    have heq : (D - 1) * (α * (Kr - 1)) = (D - 1) * α * (Kr - 1) := by ring
    linarith only [h1, hber_arg, heq]
  have hw0_pow2 : 1 - 7 / Kr ≤ (1 - α * ((K - 1 : ℕ) : ℝ)) ^ (d - 2) := by
    have h1 := one_sub_mul_le_pow' (mul_nonneg hα0.le (Nat.cast_nonneg _)) hαK_le1 (d - 2)
    rw [hDm2, hKm1] at h1
    rw [hKm1]
    have hle : (D - 2) * (α * (Kr - 1)) ≤ (D - 1) * α * (Kr - 1) := by
      have hnn : 0 ≤ α * (Kr - 1) := mul_nonneg hα0.le (by linarith only [hK50])
      nlinarith only [hnn]
    linarith only [h1, hle, hber_arg]
  -- Set `m = K - k ∈ [1, K - 1]`
  set m : ℝ := ((K - k : ℕ) : ℝ)
  have hm1 : 1 ≤ m := by dsimp [m]; exact_mod_cast (show 1 ≤ K - k by omega)
  have hm_eq : m = Kr - (k : ℝ) := Nat.cast_sub (Nat.le_of_lt hkK)
  have hK1mk : ((K - 1 - k : ℕ) : ℝ) = m - 1 := by
    have hnat : K - 1 - k = (K - k) - 1 := by omega
    rw [hnat, Nat.cast_sub (by omega)]
    simp [m]
  have hk_eq : (k : ℝ) = Kr - m := by linarith only [hm_eq]
  have hpairs : (Kr ^ 2 + (m - 3) * Kr) / 2 ≤ ((K - 1 : ℕ) : ℝ) ^ 2 - (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    rw [hKm1, hk_eq]
    have hm_le : m ≤ Kr - 1 := by
      have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith only [hm_eq, hk1']
    have hdiff : (Kr - 1) ^ 2 - (Kr - m) * (Kr - m - 1) / 2 - (Kr ^ 2 + (m - 3) * Kr) / 2 =
        (m * (Kr - 1 - m) + 2) / 2 := by ring
    have hprod_nn : 0 ≤ m * (Kr - 1 - m) := mul_nonneg (by linarith only [hm1]) (by linarith only [hm_le])
    linarith only [hdiff, hprod_nn]
  -- Bound the coefficient in Term 2: `(D(D-1)/2) * α^2 ≥ (3 / Kr^2) * c`
  have hcoef2 : (3 / Kr ^ 2) * c ≤ (D * (D - 1) / 2) * α ^ 2 := by
    have hid : (D * (D - 1) / 2) * α ^ 2 = ((D * α) * ((D - 1) * α)) / 2 := by ring
    rw [hid, hDα, hDm1α]
    have h18 : 1 ≤ (1 + 8 / Kr) ^ 2 := by
      have hpos : 0 ≤ 8 / Kr := by positivity
      nlinarith only [hpos]
    have hrhs : (1 + 8 / Kr) * c * (6 * (1 + 8 / Kr) / Kr ^ 2) / 2 =
        (1 + 8 / Kr) ^ 2 * ((3 / Kr ^ 2) * c) := by ring
    rw [hrhs]
    have hnn : 0 ≤ (3 / Kr ^ 2) * c := by positivity
    nlinarith only [h18, hnn]
  -- Assemble the lower bound cleanly factoring out `c * (1 - 7 / Kr)`
  have h1m7 : 0 ≤ 1 - 7 / Kr := by
    have hle : 7 / Kr ≤ 1 := (div_le_one hK0).mpr (by linarith only [hK50])
    linarith only [hle]
  have hT1 : c * ((1 + 8 / Kr) * (m - 1)) * (1 - 7 / Kr) ≤
      D * α * ((K - 1 - k : ℕ) : ℝ) * (1 - α * ((K - 1 : ℕ) : ℝ)) ^ (d - 1) := by
    rw [hDα, hK1mk]
    have hnn : 0 ≤ (1 + 8 / Kr) * c * (m - 1) := mul_nonneg (mul_nonneg (by positivity) hc0.le) (by linarith only [hm1])
    calc c * ((1 + 8 / Kr) * (m - 1)) * (1 - 7 / Kr)
          = ((1 + 8 / Kr) * c * (m - 1)) * (1 - 7 / Kr) := by ring
      _ ≤ ((1 + 8 / Kr) * c * (m - 1)) * (1 - α * ((K - 1 : ℕ) : ℝ)) ^ (d - 1) :=
            mul_le_mul_of_nonneg_left hw0_pow1 hnn
  have hT2 : c * ((3 / 2) * (1 + (m - 3) / Kr)) * (1 - 7 / Kr) ≤
      (D * (D - 1) / 2) * α ^ 2 * (((K - 1 : ℕ) : ℝ) ^ 2 - (k : ℝ) * ((k : ℝ) - 1) / 2) *
        (1 - α * ((K - 1 : ℕ) : ℝ)) ^ (d - 2) := by
    have hp_nn : 0 ≤ (Kr ^ 2 + (m - 3) * Kr) / 2 := by nlinarith only [hK50, hm1]
    have hmid : (3 / Kr ^ 2) * c * ((Kr ^ 2 + (m - 3) * Kr) / 2) ≤
        (D * (D - 1) / 2) * α ^ 2 * (((K - 1 : ℕ) : ℝ) ^ 2 - (k : ℝ) * ((k : ℝ) - 1) / 2) :=
      mul_le_mul hcoef2 hpairs hp_nn (by positivity)
    have hrew : c * ((3 / 2) * (1 + (m - 3) / Kr)) = (3 / Kr ^ 2) * c * ((Kr ^ 2 + (m - 3) * Kr) / 2) := by
      field_simp [hK0.ne']
    rw [hrew]
    exact mul_le_mul hmid hw0_pow2 h1m7 (le_trans (by positivity) hmid)
  -- Final 1-line quadratic positivity check for `K ≥ 50`, `m ≥ 1`
  have hmain : m ≤ ((1 + 8 / Kr) * (m - 1) + (3 / 2) * (1 + (m - 3) / Kr)) * (1 - 7 / Kr) := by
    have hdiff : ((1 + 8 / Kr) * (m - 1) + (3 / 2) * (1 + (m - 3) / Kr)) * (1 - 7 / Kr) - m =
        (Kr ^ 2 - 32 * Kr + m * (5 * Kr - 133) + 175) / (2 * Kr ^ 2) := by
      field_simp [hK0.ne']; ring
    have hnum : 0 ≤ Kr ^ 2 - 32 * Kr + m * (5 * Kr - 133) + 175 := by nlinarith only [hK50, hm1]
    have hdiv : 0 ≤ (Kr ^ 2 - 32 * Kr + m * (5 * Kr - 133) + 175) / (2 * Kr ^ 2) :=
      div_nonneg hnum (by positivity)
    linarith only [hdiff, hdiv]
  have hcm := mul_le_mul_of_nonneg_left hmain hc0.le
  have hdist : c * (((1 + 8 / Kr) * (m - 1) + (3 / 2) * (1 + (m - 3) / Kr)) * (1 - 7 / Kr)) =
      c * ((1 + 8 / Kr) * (m - 1)) * (1 - 7 / Kr) +
      c * ((3 / 2) * (1 + (m - 3) / Kr)) * (1 - 7 / Kr) := by ring
  linarith only [hcm, hdist, hT1, hT2]

/-! ### Part IV: 2-Case Union + Exponential-Moment Supersolution (`1`-Root Upper Bound) -/

/-- Elementary 4-line product inequality: for any `y : Fin d → ℝ` with `∀ m, 0 ≤ y m` and
two distinct indices `i ≠ j` with `3 ≤ y i` and `3 ≤ y j`,
`1 + ∑ m, y m ≤ (7 / 16) * ∏ m, (1 + y m)`. -/
private lemma one_add_sum_le_seven_sixteenths_prod {d : ℕ} {y : Fin d → ℝ}
    (hy : ∀ m, 0 ≤ y m) {i j : Fin d} (hij : i ≠ j) (hi : 3 ≤ y i) (hj : 3 ≤ y j) :
    1 + ∑ m : Fin d, y m ≤ (7 / 16 : ℝ) * ∏ m : Fin d, (1 + y m) := by
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  set R : Finset (Fin d) := (Finset.univ.erase i).erase j
  have hsum : ∑ m : Fin d, y m = y i + y j + ∑ m ∈ R, y m := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj_mem]
    ring
  have hprod : ∏ m : Fin d, (1 + y m) = (1 + y i) * (1 + y j) * ∏ m ∈ R, (1 + y m) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ hj_mem]
    ring
  rw [hsum, hprod]
  -- Base pair inequality: `1 + y i + y j ≤ (7/16) (1 + y i)(1 + y j)` and `16 ≤ (1 + y i)(1 + y j)`
  have hbase_le : 1 + y i + y j ≤ (7 / 16 : ℝ) * ((1 + y i) * (1 + y j)) := by nlinarith
  have hbase_16 : (16 : ℝ) ≤ (1 + y i) * (1 + y j) := by nlinarith
  -- Induct over any finite set `S`
  have hind : ∀ S : Finset (Fin d),
      1 + (y i + y j + ∑ m ∈ S, y m) ≤ (7 / 16 : ℝ) * ((1 + y i) * (1 + y j) * ∏ m ∈ S, (1 + y m)) ∧
      (16 : ℝ) ≤ (1 + y i) * (1 + y j) * ∏ m ∈ S, (1 + y m) := by
    intro S
    classical
    induction S using Finset.induction with
    | empty =>
        simp only [Finset.sum_empty, Finset.prod_empty, add_zero, mul_one]
        exact ⟨by linarith, hbase_16⟩
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha]
        set P := (1 + y i) * (1 + y j) * ∏ m ∈ s, (1 + y m)
        have hya : 0 ≤ y a := hy a
        have hP_eq : (1 + y i) * (1 + y j) * ((1 + y a) * ∏ m ∈ s, (1 + y m)) = P * (1 + y a) := by
          dsimp [P]; ring
        rw [hP_eq]
        constructor
        · have h1 : 1 + (y i + y j + (y a + ∑ m ∈ s, y m)) =
              (1 + (y i + y j + ∑ m ∈ s, y m)) + y a := by ring
          rw [h1]
          nlinarith [ih.1, ih.2, hya]
        · nlinarith [ih.2, hya]
  exact (hind R).1

/-- Elementary quadratic upper bound on `(1 + μ)^d - 1 - d μ`:
whenever `0 ≤ μ` and `2 d μ ≤ 1`, `(1 + μ)^d - 1 - d μ ≤ d^2 μ^2`. -/
private lemma one_add_pow_sub_linear_le {μ : ℝ} (hμ : 0 ≤ μ) :
    ∀ d : ℕ, 2 * (d : ℝ) * μ ≤ 1 → (1 + μ) ^ d - 1 - (d : ℝ) * μ ≤ (d : ℝ) ^ 2 * μ ^ 2
  | 0, _ => by simp
  | m + 1, hm => by
      have hm' : 2 * (m : ℝ) * μ ≤ 1 := by
        have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
        nlinarith
      have ih := one_add_pow_sub_linear_le hμ m hm'
      have hpow_le : (1 + μ) ^ m ≤ 1 + 2 * (m : ℝ) * μ := by
        -- From `ih`: `(1 + μ)^m ≤ 1 + m μ + m^2 μ^2 ≤ 1 + 2 m μ` since `m μ ≤ 1/2`
        have hmμ : (m : ℝ) * μ ≤ 1 / 2 := by linarith
        have hsq : (m : ℝ) ^ 2 * μ ^ 2 ≤ (m : ℝ) * μ := by
          have : (m : ℝ) ^ 2 * μ ^ 2 = ((m : ℝ) * μ) * ((m : ℝ) * μ) := by ring
          rw [this]; nlinarith [mul_nonneg (Nat.cast_nonneg m) hμ]
        linarith
      rw [pow_succ]; push_cast
      have hmul : (1 + μ) ^ m * μ ≤ (1 + 2 * (m : ℝ) * μ) * μ :=
        mul_le_mul_of_nonneg_right hpow_le hμ
      nlinarith [sq_nonneg μ]

/-- Exact 1-root supersolution step on an abstract probability distribution `w : Fin K → ℝ`
whose tails satisfy `tail(w, m) ≤ q_K + B * (2 d)^{-m}` for all `1 ≤ m < K`, where
`B = 1 / (16 d K^2)` and `q_K = B / (4 d) * (2 d)^{-(K - 1)}`. -/
private lemma supersolution_step_all_d {d K : ℕ} (hd : 2 ≤ d) (hK : 50 ≤ K)
    {w : Fin K → ℝ} (hw : ∀ s, 0 ≤ w s) (hw1 : ∑ s : Fin K, w s = 1)
    (htail : ∀ m : ℕ, 1 ≤ m → m < K →
      (∑ s : Fin K, if m ≤ s.1 then w s else 0) ≤
        (1 / (16 * (d : ℝ) * (K : ℝ) ^ 2)) / (4 * (d : ℝ)) * (1 / (2 * (d : ℝ))) ^ (K - 1) +
        (1 / (16 * (d : ℝ) * (K : ℝ) ^ 2)) * (1 / (2 * (d : ℝ))) ^ m)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k < K) :
    ∑ c : Fin d → Fin K,
        (∏ i : Fin d, w (c i)) * (if k + 1 ≤ ∑ i : Fin d, (c i).1 then 1 else 0) ≤
      (1 / (16 * (d : ℝ) * (K : ℝ) ^ 2)) * (1 / (2 * (d : ℝ))) ^ k := by
  set D : ℝ := (d : ℝ)
  set Kr : ℝ := (K : ℝ)
  set r : ℝ := 2 * D
  set ρ : ℝ := 1 / r
  set B : ℝ := 1 / (16 * D * Kr ^ 2)
  set qK : ℝ := B / (4 * D) * ρ ^ (K - 1)
  have hD2 : (2 : ℝ) ≤ D := by dsimp [D]; exact_mod_cast hd
  have hD0 : 0 < D := by linarith
  have hK50 : (50 : ℝ) ≤ Kr := by dsimp [Kr]; exact_mod_cast hK
  have hK0 : 0 < Kr := by linarith
  have hr4 : 4 ≤ r := by dsimp [r]; linarith
  have hr0 : 0 < r := by linarith
  have hρ0 : 0 < ρ := div_pos one_pos hr0
  have hρ_le : ρ ≤ 1 := by dsimp [ρ]; rw [div_le_one hr0]; linarith
  have hB0 : 0 < B := by dsimp [B]; positivity
  have hqK0 : 0 < qK := by dsimp [qK]; positivity
  -- Split `1_{∑ c_i ≥ k+1}` into Case 1 (`∃ i, c_i ≥ k+1`) + Case 2 (`≥ 2 nonzero ∧ ∑ c_i ≥ k+1`)
  let ind1 : (Fin d → Fin K) → ℝ := fun c => ∑ i : Fin d, if k + 1 ≤ (c i).1 then 1 else 0
  let ind2 : (Fin d → Fin K) → ℝ := fun c =>
    (16 / 9 : ℝ) * ρ ^ (k + 1) * ((∏ i : Fin d, r ^ (c i).1) - 1 - ∑ i : Fin d, (r ^ (c i).1 - 1))
  have hpt : ∀ c : Fin d → Fin K,
      (if k + 1 ≤ ∑ i : Fin d, (c i).1 then (1 : ℝ) else 0) ≤ ind1 c + ind2 c := fun c => by
    -- First show `ind2 c ≥ 0` ALWAYS (since `∏(1 + y_i) ≥ 1 + ∑ y_i` for `y_i ≥ 0`)
    have hind2_nn : 0 ≤ (∏ i : Fin d, r ^ (c i).1) - 1 - ∑ i : Fin d, (r ^ (c i).1 - 1) := by
      have hgen : ∀ S : Finset (Fin d),
          1 + ∑ i ∈ S, (r ^ (c i).1 - 1) ≤ ∏ i ∈ S, r ^ (c i).1 ∧ 1 ≤ ∏ i ∈ S, r ^ (c i).1 := by
        intro S
        classical
        induction S using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.prod_insert ha]
            have hra : 1 ≤ r ^ (c a).1 := one_le_pow₀ (by linarith only [hr4])
            exact ⟨by nlinarith only [hra, ih.1, ih.2], by nlinarith only [hra, ih.2]⟩
      linarith only [(hgen Finset.univ).1]
    have hind1_nn : 0 ≤ ind1 c := Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
    by_cases hsum : k + 1 ≤ ∑ i : Fin d, (c i).1
    · rw [if_pos hsum]
      by_cases hex1 : ∃ i : Fin d, k + 1 ≤ (c i).1
      · obtain ⟨i₀, hi₀⟩ := hex1
        have h1 : (1 : ℝ) ≤ ind1 c := by
          dsimp [ind1]
          have hle := Finset.single_le_sum (f := fun i : Fin d => if k + 1 ≤ (c i).1 then (1 : ℝ) else 0)
            (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ i₀)
          rwa [if_pos hi₀] at hle
        have h2 : 0 ≤ ind2 c := mul_nonneg (by positivity) hind2_nn
        linarith only [h1, h2]
      · push Not at hex1
        -- No single coordinate reaches `k + 1`, yet their sum is `≥ k + 1`: hence `≥ 2` coords are `≥ 1`!
        have hex_two : ∃ i j : Fin d, i ≠ j ∧ 1 ≤ (c i).1 ∧ 1 ≤ (c j).1 := by
          have hex_one : ∃ i : Fin d, 1 ≤ (c i).1 := by
            by_contra h0; push Not at h0
            have hzero : ∑ i : Fin d, (c i).1 = 0 := Finset.sum_eq_zero fun i _ => by have := h0 i; omega
            omega
          obtain ⟨i, hi⟩ := hex_one
          by_contra hno; push Not at hno
          have hrest : ∀ j : Fin d, j ≠ i → (c j).1 = 0 := fun j hji => by
            have := hno i j (Ne.symm hji) hi; omega
          have hseq : ∑ r : Fin d, (c r).1 = (c i).1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            have h0 : ∑ r ∈ Finset.univ.erase i, (c r).1 = 0 :=
              Finset.sum_eq_zero fun r hr => hrest r (Finset.mem_erase.mp hr).1
            omega
          have := hex1 i; omega
        obtain ⟨i, j, hij, hi1, hj1⟩ := hex_two
        set y : Fin d → ℝ := fun m => r ^ (c m).1 - 1
        have hy_nn : ∀ m, 0 ≤ y m := fun m => sub_nonneg.mpr (one_le_pow₀ (by linarith only [hr4]))
        have hyi : 3 ≤ y i := by
          have : r ^ 1 ≤ r ^ (c i).1 := pow_le_pow_right₀ (by linarith only [hr4]) hi1
          dsimp [y]; linarith only [this, pow_one r, hr4]
        have hyj : 3 ≤ y j := by
          have : r ^ 1 ≤ r ^ (c j).1 := pow_le_pow_right₀ (by linarith only [hr4]) hj1
          dsimp [y]; linarith only [this, pow_one r, hr4]
        have hprod7 := one_add_sum_le_seven_sixteenths_prod hy_nn hij hyi hyj
        have h1py : ∀ m, 1 + y m = r ^ (c m).1 := fun m => by dsimp [y]; ring
        simp_rw [h1py] at hprod7
        have hpow_sum : ∏ m : Fin d, r ^ (c m).1 = r ^ (∑ m : Fin d, (c m).1) :=
          Finset.prod_pow_eq_pow_sum Finset.univ (fun m => (c m).1) r
        have hpow_ge : r ^ (k + 1) ≤ r ^ (∑ m : Fin d, (c m).1) :=
          pow_le_pow_right₀ (by linarith only [hr4]) hsum
        have h916 : (9 / 16 : ℝ) * r ^ (k + 1) ≤
            (∏ m : Fin d, r ^ (c m).1) - 1 - ∑ m : Fin d, (r ^ (c m).1 - 1) := by
          have h1 : (9 / 16 : ℝ) * ∏ m : Fin d, r ^ (c m).1 ≤
              (∏ m : Fin d, r ^ (c m).1) - 1 - ∑ m : Fin d, (r ^ (c m).1 - 1) := by linarith only [hprod7]
          have h2 : (9 / 16 : ℝ) * r ^ (k + 1) ≤ (9 / 16 : ℝ) * ∏ m : Fin d, r ^ (c m).1 := by
            rw [hpow_sum]; exact mul_le_mul_of_nonneg_left hpow_ge (by norm_num)
          linarith only [h1, h2]
        have h2ge1 : 1 ≤ ind2 c := by
          dsimp [ind2]
          have hmul := mul_le_mul_of_nonneg_left h916 (show 0 ≤ (16 / 9 : ℝ) * ρ ^ (k + 1) by positivity)
          have hcancel : (16 / 9 : ℝ) * ρ ^ (k + 1) * ((9 / 16 : ℝ) * r ^ (k + 1)) = 1 := by
            have hρr : ρ * r = 1 := by dsimp [ρ]; field_simp [hr0.ne']
            have hpow : ρ ^ (k + 1) * r ^ (k + 1) = (ρ * r) ^ (k + 1) := (mul_pow ρ r (k + 1)).symm
            calc (16 / 9 : ℝ) * ρ ^ (k + 1) * ((9 / 16 : ℝ) * r ^ (k + 1))
                  = ρ ^ (k + 1) * r ^ (k + 1) := by ring
              _ = (ρ * r) ^ (k + 1) := hpow
              _ = 1 := by rw [hρr, one_pow]
          linarith only [hmul, hcancel]
        linarith only [hind1_nn, h2ge1]
    · rw [if_neg hsum]
      exact add_nonneg hind1_nn (mul_nonneg (by positivity) hind2_nn)
  -- Sum the pointwise inequality against `∏ w(c i)`
  have hsum_le :
      ∑ c : Fin d → Fin K, (∏ i : Fin d, w (c i)) * (if k + 1 ≤ ∑ i : Fin d, (c i).1 then 1 else 0) ≤
      (∑ c : Fin d → Fin K, (∏ i : Fin d, w (c i)) * ind1 c) +
      (∑ c : Fin d → Fin K, (∏ i : Fin d, w (c i)) * ind2 c) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hpt c) (Finset.prod_nonneg fun i _ => hw (c i))
  -- Evaluate Term 1: `∑ c, (∏ w(c i)) * ind1 c = d * tail(w, k + 1) ≤ (3 / 4) * B * ρ^k`
  have h1_marg : ∀ (g : Fin K → ℝ),
      ∑ c : Fin d → Fin K, (∏ i : Fin d, w (c i)) * (∑ i : Fin d, g (c i)) =
      D * (∑ s : Fin K, w s * g s) := fun g => by
    have h1 : ∀ c : Fin d → Fin K,
        (∏ i : Fin d, w (c i)) * (∑ i : Fin d, g (c i)) =
        ∑ i : Fin d, (∏ j : Fin d, if j = i then w (c j) * g (c j) else w (c j)) := fun c => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have hrest : ∏ j ∈ Finset.univ.erase i, (if j = i then w (c j) * g (c j) else w (c j)) =
          ∏ j ∈ Finset.univ.erase i, w (c j) :=
        Finset.prod_congr rfl fun j hj => if_neg (Finset.mem_erase.mp hj).1
      rw [hrest]; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ i : Fin d,
        ∑ c : Fin d → Fin K, (∏ j : Fin d, if j = i then w (c j) * g (c j) else w (c j)) =
        ∑ s : Fin K, w s * g s := fun i => by
      have hfp := (Fintype.prod_sum (fun (j : Fin d) (x : Fin K) =>
        if j = i then w x * g x else w x)).symm
      rw [hfp, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have hrest : ∏ j ∈ Finset.univ.erase i, (∑ x : Fin K, if j = i then w x * g x else w x) = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [hne, hw1]
      rw [hrest, mul_one]
    simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
  have hT1 : ∑ c : Fin d → Fin K, (∏ i : Fin d, w (c i)) * ind1 c ≤ (3 / 4 : ℝ) * B * ρ ^ k := by
    have hT1_eq : ∑ c : Fin d → Fin K, (∏ i : Fin d, w (c i)) * ind1 c =
        D * (∑ s : Fin K, w s * (if k + 1 ≤ s.1 then (1 : ℝ) else 0)) :=
      h1_marg (fun s : Fin K => if k + 1 ≤ s.1 then (1 : ℝ) else 0)
    rw [hT1_eq]
    have hrew : ∑ s : Fin K, w s * (if k + 1 ≤ s.1 then (1 : ℝ) else 0) =
        ∑ s : Fin K, if k + 1 ≤ s.1 then w s else 0 :=
      Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
    rw [hrew]
    by_cases hlast : k + 1 < K
    · have ht := htail (k + 1) (by omega) hlast
      have hρ_pow : ρ ^ (K - 1) ≤ ρ ^ k := pow_le_pow_of_le_one hρ0.le hρ_le (by omega)
      have hDρ : D * ρ = 1 / 2 := by dsimp [ρ, r]; field_simp [hD0.ne']
      have hq_mul : D * qK = (1 / 4 : ℝ) * B * ρ ^ (K - 1) := by
        dsimp [qK]; field_simp [hD0.ne']
      have hb_mul : D * (B * ρ ^ (k + 1)) = (1 / 2 : ℝ) * B * ρ ^ k := by
        rw [pow_succ']
        calc D * (B * (ρ * ρ ^ k)) = (D * ρ) * B * ρ ^ k := by ring
          _ = (1 / 2 : ℝ) * B * ρ ^ k := by rw [hDρ]
      have h1 : D * (∑ s : Fin K, if k + 1 ≤ s.1 then w s else 0) ≤
          D * qK + D * (B * ρ ^ (k + 1)) := by
        have := mul_le_mul_of_nonneg_left ht hD0.le
        linarith only [this, mul_add D qK (B * ρ ^ (k + 1))]
      have h2 : (1 / 4 : ℝ) * B * ρ ^ (K - 1) ≤ (1 / 4 : ℝ) * B * ρ ^ k :=
        mul_le_mul_of_nonneg_left hρ_pow (by positivity)
      linarith only [h1, hq_mul, hb_mul, h2]
    · have h0 : ∑ s : Fin K, (if k + 1 ≤ s.1 then w s else 0) = 0 :=
        Finset.sum_eq_zero fun s _ => if_neg (by omega)
      rw [h0, mul_zero]; positivity
  -- Evaluate Term 2 via `μ := ∑ w s * (r^s - 1) ≤ B * K`
  set μ : ℝ := ∑ s : Fin K, w s * (r ^ s.1 - 1)
  have hμ_nn : 0 ≤ μ := Finset.sum_nonneg fun s _ =>
    mul_nonneg (hw s) (sub_nonneg.mpr (one_le_pow₀ (by linarith)))
  have hμ_le : μ ≤ B * Kr := by
    have habel := sum_fin_abel (by omega : 1 ≤ K) w (fun s : Fin K => r ^ s.1 - 1)
    simp only [pow_zero, sub_self, zero_mul, zero_add] at habel
    have hdiff : ∀ m : Fin (K - 1),
        (r ^ (m.1 + 1) - 1) - (r ^ m.1 - 1) ≤ r ^ (m.1 + 1) := fun m => by
      have : 0 ≤ r ^ m.1 := by positivity
      linarith
    have h1 : μ ≤ ∑ m : Fin (K - 1), r ^ (m.1 + 1) * (qK + B * ρ ^ (m.1 + 1)) := by
      dsimp [μ]; rw [habel]
      refine Finset.sum_le_sum fun m _ => ?_
      have ht := htail (m.1 + 1) (by omega) (by omega)
      have ht_nn : 0 ≤ ∑ s : Fin K, if m.1 + 1 ≤ s.1 then w s else 0 :=
        Finset.sum_nonneg fun s _ => by split_ifs; exact hw s; exact le_rfl
      exact mul_le_mul (hdiff m) ht ht_nn (by positivity)
    have hgeom : ∑ m : Fin (K - 1), r ^ (m.1 + 1) ≤ 2 * r ^ (K - 1) := by
      have hgen : ∀ n : ℕ, (r - 1) * (∑ m : Fin n, r ^ (m.1 + 1)) ≤ r ^ (n + 1) := by
        intro n
        induction n with
        | zero => simp; positivity
        | succ j ih =>
            rw [Fin.sum_univ_castSucc, mul_add]
            simp only [Fin.coe_castSucc, Fin.val_last]
            have hstep : (r - 1) * r ^ (j + 1) = r ^ (j + 2) - r ^ (j + 1) := by rw [pow_succ]; ring
            linarith
      have h2 := hgen (K - 1)
      have hrew : r ^ (K - 1 + 1) = r * r ^ (K - 1) := by rw [pow_succ']
      rw [hrew] at h2
      nlinarith [pow_nonneg hr0.le (K - 1)]
    have hterm : ∀ m : Fin (K - 1),
        r ^ (m.1 + 1) * (qK + B * ρ ^ (m.1 + 1)) = qK * r ^ (m.1 + 1) + B := fun m => by
      have hρr : r * ρ = 1 := by dsimp [ρ]; field_simp [hr0.ne']
      have hpow : r ^ (m.1 + 1) * ρ ^ (m.1 + 1) = (r * ρ) ^ (m.1 + 1) := (mul_pow r ρ (m.1 + 1)).symm
      calc r ^ (m.1 + 1) * (qK + B * ρ ^ (m.1 + 1))
            = qK * r ^ (m.1 + 1) + B * (r ^ (m.1 + 1) * ρ ^ (m.1 + 1)) := by ring
        _ = qK * r ^ (m.1 + 1) + B * (r * ρ) ^ (m.1 + 1) := by rw [hpow]
        _ = qK * r ^ (m.1 + 1) + B := by rw [hρr, one_pow, mul_one]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h1
    have hqK_r : qK * (2 * r ^ (K - 1)) ≤ B := by
      have hρr : ρ * r = 1 := by dsimp [ρ]; field_simp [hr0.ne']
      have hpow : ρ ^ (K - 1) * r ^ (K - 1) = (ρ * r) ^ (K - 1) := (mul_pow ρ r (K - 1)).symm
      have heq : qK * (2 * r ^ (K - 1)) = B / (2 * D) * (ρ * r) ^ (K - 1) := by
        dsimp [qK]
        calc B / (4 * D) * ρ ^ (K - 1) * (2 * r ^ (K - 1))
              = (B / (4 * D) * 2) * (ρ ^ (K - 1) * r ^ (K - 1)) := by ring
          _ = B / (2 * D) * (ρ * r) ^ (K - 1) := by rw [hpow]; ring
      rw [heq, hρr, one_pow, mul_one]
      have : B / (2 * D) ≤ B := div_le_self hB0.le (by linarith)
      exact this
    have hq_part : qK * ∑ m : Fin (K - 1), r ^ (m.1 + 1) ≤ B :=
      le_trans (mul_le_mul_of_nonneg_left hgeom hqK0.le) hqK_r
    have hKm1 : ((K - 1 : ℕ) : ℝ) = Kr - 1 := Nat.cast_sub (by omega)
    rw [hKm1] at h1
    linarith
  have hT2_exact :
      ∑ c : Fin d → Fin K, (∏ i : Fin d, w (c i)) * ind2 c =
      (16 / 9 : ℝ) * ρ ^ (k + 1) * ((1 + μ) ^ d - 1 - D * μ) := by
    have h1 : ∀ c : Fin d → Fin K,
        (∏ i : Fin d, w (c i)) * ind2 c =
        (16 / 9 : ℝ) * ρ ^ (k + 1) *
          ((∏ i : Fin d, w (c i) * r ^ (c i).1) - (∏ i : Fin d, w (c i)) -
            (∏ i : Fin d, w (c i)) * (∑ i : Fin d, (r ^ (c i).1 - 1))) := fun c => by
      dsimp [ind2]
      rw [Finset.prod_mul_distrib]; ring
    simp_rw [h1]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hp1 : ∑ c : Fin d → Fin K, ∏ i : Fin d, w (c i) * r ^ (c i).1 = (1 + μ) ^ d := by
      have hfp := (Fintype.prod_sum (fun (_ : Fin d) (s : Fin K) => w s * r ^ s.1)).symm
      rw [hfp, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      have : ∑ s : Fin K, w s * r ^ s.1 = (∑ s : Fin K, w s) + ∑ s : Fin K, w s * (r ^ s.1 - 1) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ => by ring
      rw [this, hw1]
    have hp2 : ∑ c : Fin d → Fin K, ∏ i : Fin d, w (c i) = 1 := by
      rw [← Fintype.prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hw1, one_pow]
    have hp3 := h1_marg (fun s : Fin K => r ^ s.1 - 1)
    rw [hp1, hp2, hp3]
  have hT2 : ∑ c : Fin d → Fin K, (∏ i : Fin d, w (c i)) * ind2 c ≤ (1 / 4 : ℝ) * B * ρ ^ k := by
    rw [hT2_exact]
    have h2dμ : 2 * D * μ ≤ 1 := by
      have h1 : D * (B * Kr) = 1 / (16 * Kr) := by dsimp [B]; field_simp [hD0.ne', hK0.ne']
      have h2 : D * μ ≤ 1 / (16 * Kr) := by nlinarith [mul_le_mul_of_nonneg_left hμ_le hD0.le]
      have h3 : 1 / (16 * Kr) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]; linarith
      linarith
    have hquad := one_add_pow_sub_linear_le hμ_nn d h2dμ
    have hD2μ2 : D ^ 2 * μ ^ 2 ≤ (1 / 16 : ℝ) * D * B := by
      have h1 : D ^ 2 * (B * Kr) ^ 2 = (1 / 16 : ℝ) * D * B := by
        dsimp [B]; field_simp [hD0.ne', hK0.ne']
      have h2 : μ ^ 2 ≤ (B * Kr) ^ 2 := by nlinarith [hμ_nn, hμ_le]
      nlinarith [sq_nonneg D]
    have hstep1 : (16 / 9 : ℝ) * ρ ^ (k + 1) * ((1 + μ) ^ d - 1 - D * μ) ≤
        (16 / 9 : ℝ) * ρ ^ (k + 1) * ((1 / 16 : ℝ) * D * B) :=
      mul_le_mul_of_nonneg_left (le_trans hquad hD2μ2) (by positivity)
    have hsimp : (16 / 9 : ℝ) * ρ ^ (k + 1) * ((1 / 16 : ℝ) * D * B) = (1 / 18 : ℝ) * B * ρ ^ k := by
      have hDρ : D * ρ = 1 / 2 := by dsimp [ρ, r]; field_simp [hD0.ne']
      rw [pow_succ']
      calc (16 / 9 : ℝ) * (ρ * ρ ^ k) * ((1 / 16 : ℝ) * D * B)
            = (1 / 9 : ℝ) * (D * ρ) * B * ρ ^ k := by ring
        _ = (1 / 18 : ℝ) * B * ρ ^ k := by rw [hDρ]; ring
    rw [hsimp] at hstep1
    have hnn : 0 ≤ B * ρ ^ k := by positivity
    linarith
  linarith

/-! ### Part V: Discrete `K`-State Estimability and Continuous All-`d` Cusp Lower Bound -/

/-- Explicit threshold `q_K(d) = 1 / (64 d^2 K^2 (2 d)^{K - 1})`. -/
noncomputable def cuspQK (d K : ℕ) : ℝ :=
  (1 / (16 * (d : ℝ) * (K : ℝ) ^ 2)) / (4 * (d : ℝ)) * (1 / (2 * (d : ℝ))) ^ (K - 1)

/-- Explicit noise level `p_K(d) = 1 - 1/d - 8/(d K)`. -/
noncomputable def cuspPK (d K : ℕ) : ℝ :=
  1 - 1 / (d : ℝ) - 8 / ((d : ℝ) * (K : ℝ))

/-- **Discrete All-`d` `K`-State Estimability Theorem:**
For EVERY `d ≥ 2`, EVERY `K ≥ 50`, and EVERY `0 < q ≤ cuspQK d K`,
`EstimableD d (cuspPK d K) q` holds! -/
theorem estimableD_cusp_counter_all_d {d K : ℕ} (hd : 2 ≤ d) (hK : 50 ≤ K)
    {q : ℝ} (hq0 : 0 < q) (hq_le : q ≤ cuspQK d K) :
    EstimableD d (cuspPK d K) q := by
  have hK2 : 2 ≤ K := by omega
  have hK1 : 1 ≤ K := by omega
  set D : ℝ := (d : ℝ)
  set Kr : ℝ := (K : ℝ)
  set p : ℝ := cuspPK d K
  set c : ℝ := 6 * D / ((D - 1) * Kr ^ 2)
  set B : ℝ := 1 / (16 * D * Kr ^ 2)
  set ρ : ℝ := 1 / (2 * D)
  have hD2 : (2 : ℝ) ≤ D := by dsimp [D]; exact_mod_cast hd
  have hD0 : 0 < D := by linarith
  have hD1 : 0 < D - 1 := by linarith
  have hK50 : (50 : ℝ) ≤ Kr := by dsimp [Kr]; exact_mod_cast hK
  have hK0 : 0 < Kr := by linarith
  have hp0 : 0 < p := by
    dsimp [p, cuspPK]
    have h1 : 1 / D ≤ 1 / 2 := by rw [div_le_div_iff₀ hD0 (by norm_num : (0 : ℝ) < 2)]; linarith
    have h2 : 8 / (D * Kr) ≤ 8 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 100)]; nlinarith
    linarith
  have hp1 : p < 1 := by
    dsimp [p, cuspPK]
    have : 0 < 1 / D := by positivity
    have : 0 < 8 / (D * Kr) := by positivity
    linarith
  have hq1 : q < 1 := by
    have hB_lt : B < 1 := by dsimp [B]; rw [div_lt_one (by positivity)]; nlinarith
    have hρ_le1 : ρ ≤ 1 := by dsimp [ρ]; rw [div_le_one (by positivity)]; linarith
    have hqK_lt : cuspQK d K < 1 := by
      dsimp [cuspQK]
      have h1 : (1 / (16 * D * Kr ^ 2)) / (4 * D) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      have h2 : (1 / (2 * D)) ^ (K - 1) ≤ 1 := pow_le_one₀ (by positivity) hρ_le1
      nlinarith [show 0 < (1 / (16 * D * Kr ^ 2)) / (4 * D) by positivity]
    linarith
  have hc0 : 0 < c := by dsimp [c]; positivity
  -- 1. Induction on depth `n`: `u_n(k) ≥ c (K - k)` AND `v_n(k) ≤ B ρ^k` for ALL `1 ≤ k < K`
  have hinv : ∀ (n : ℕ) (k : ℕ), 1 ≤ k → k < K →
      c * ((K - k : ℕ) : ℝ) ≤ counterTail d K hK2 p q n .zero k ∧
      counterTail d K hK2 p q n .one k ≤ B * ρ ^ k := by
    intro n
    induction n with
    | zero =>
        intro k hk1 hkK
        have hu0 : counterTail d K hK2 p q 0 .zero k = 1 := by
          rw [counterTail_eq_tree_sum, sum_dTree_zero]
          simp [counterD, probDTree, show k ≤ K - 1 by omega, show ¬(k ≤ 0) by omega]
        have hv0 : counterTail d K hK2 p q 0 .one k = 0 := by
          rw [counterTail_eq_tree_sum, sum_dTree_zero]
          simp [counterD, probDTree, show ¬(k ≤ 0) by omega]
        rw [hu0, hv0]
        constructor
        · have hle : ((K - k : ℕ) : ℝ) ≤ Kr := by dsimp [Kr]; exact_mod_cast (Nat.sub_le K k)
          have hD_le : D ≤ 2 * (D - 1) := by linarith
          have hc_le : c ≤ 12 / Kr ^ 2 := by
            dsimp [c]; rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hK0)]; nlinarith
          calc c * ((K - k : ℕ) : ℝ) ≤ (12 / Kr ^ 2) * Kr := mul_le_mul hc_le hle (Nat.cast_nonneg _) (by positivity)
            _ = 12 / Kr := by field_simp [hK0.ne']
            _ ≤ 1 := by rw [div_le_one hK0]; linarith
        · positivity
    | succ n ih =>
        intro k hk1 hkK
        constructor
        · -- 0-root subsolution step via finite stochastic dominance + uniform 2-event bound
          rw [counterTail_succ_eq hK2 p q n .zero hk1 hkK]
          set α : ℝ := (1 - p) * c
          have hα0 : 0 ≤ α := mul_nonneg (by linarith) hc0.le
          have hαK_le1 : α * ((K - 1 : ℕ) : ℝ) ≤ 1 := by
            have h1mp : 1 - p = (1 + 8 / Kr) / D := by
              dsimp [p, cuspPK, D, Kr]; field_simp [hD0.ne', hK0.ne']; ring
            have hKm1 : ((K - 1 : ℕ) : ℝ) ≤ Kr := by dsimp [Kr]; exact_mod_cast (Nat.sub_le K 1)
            have hD1_ge : (1 : ℝ) ≤ D - 1 := by linarith
            have hα_le : α ≤ 6 * (1 + 8 / Kr) / Kr ^ 2 := by
              dsimp [α, c]; rw [h1mp]
              have heq : (1 + 8 / Kr) / D * (6 * D / ((D - 1) * Kr ^ 2)) =
                  (6 * (1 + 8 / Kr) / Kr ^ 2) / (D - 1) := by field_simp [hD0.ne', hD1.ne', hK0.ne']
              rw [heq]; exact div_le_self (by positivity) hD1_ge
            calc α * ((K - 1 : ℕ) : ℝ) ≤ (6 * (1 + 8 / Kr) / Kr ^ 2) * Kr :=
                  mul_le_mul hα_le hKm1 (Nat.cast_nonneg _) (by positivity)
              _ = 6 * (Kr + 8) / Kr ^ 2 := by field_simp [hK0.ne']
              _ ≤ 1 := by rw [div_le_one (sq_pos_of_pos hK0)]; nlinarith
          let w_unif : Fin K → ℝ := fun s => if s.1 = 0 then 1 - α * ((K - 1 : ℕ) : ℝ) else α
          have hw_unif_nn : ∀ s : Fin K, 0 ≤ w_unif s := fun s => by
            dsimp [w_unif]; split_ifs; linarith; exact hα0
          have hw_unif_sum : ∑ s : Fin K, w_unif s = 1 := by
            have h0 : (⟨0, by omega⟩ : Fin K) ∈ Finset.univ := Finset.mem_univ _
            rw [← Finset.add_sum_erase _ _ h0]
            have hrest : ∀ s ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin K), w_unif s = α := fun s hs => by
              have hne : s ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hs).1
              have hne0 : s.1 ≠ 0 := fun h => hne (Fin.ext h)
              dsimp [w_unif]; rw [if_neg hne0]
            rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem h0,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            change (1 - α * ((K - 1 : ℕ) : ℝ)) + ((K - 1 : ℕ) : ℝ) * α = 1
            ring
          have htail_dom : ∀ m : ℕ, 1 ≤ m → m < K →
              (∑ s : Fin K, if m ≤ s.1 then w_unif s else 0) ≤
              (∑ s : Fin K, if m ≤ s.1 then counterChildMass d K hK2 p q n .zero s else 0) := fun m hm1 hmK => by
            -- LHS = `α * (K - m)`
            have hlhs : (∑ s : Fin K, if m ≤ s.1 then w_unif s else 0) = α * ((K - m : ℕ) : ℝ) := by
              rw [← Finset.sum_filter]
              have hval : ∀ s ∈ Finset.univ.filter (fun s : Fin K => m ≤ s.1), w_unif s = α := fun s hs => by
                have hms := (Finset.mem_filter.mp hs).2
                dsimp [w_unif]; rw [if_neg (by omega)]
              rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
              have hcard : (Finset.univ.filter (fun s : Fin K => m ≤ s.1)).card = K - m := by
                have hbij : (Finset.univ.filter (fun s : Fin K => m ≤ s.1)).card = (Finset.Ico m K).card := by
                  refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
                  · intro x hx; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hx).2, x.2⟩
                  · intro _ _ _ _ h; exact Fin.ext h
                  · intro j hj; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
                    exact ⟨⟨j, h2⟩, by simp [h1], rfl⟩
                rw [hbij, Nat.card_Ico]
              rw [hcard]; ring
            rw [hlhs, counterChildTail_eq]
            simp only [childProb]
            have hu_ge := (ih m hm1 hmK).1
            have hv_nn : 0 ≤ counterTail d K hK2 p q n .one m := by
              unfold counterTail
              exact Finset.sum_nonneg fun s _ => by
                split_ifs; exact counterMass_nonneg hK2 hp0.le hp1.le hq0.le hq1.le n .one s; exact le_rfl
            have h1 := mul_le_mul_of_nonneg_left hu_ge (show 0 ≤ 1 - p by linarith)
            dsimp [α]; nlinarith
          have hdom := prod_sum_le_of_tail_le hK1 d hw_unif_nn
            (counterChildMass_nonneg hK2 hp0.le hp1.le hq0.le hq1.le n .zero)
            hw_unif_sum (sum_counterChildMass hK2 p q n .zero) htail_dom
            (fun s : Fin d → Fin K => if k + 1 ≤ ∑ i : Fin d, (s i).1 then (1 : ℝ) else 0)
            (fun s₁ s₂ hle => by
              have hsum : ∑ i : Fin d, (s₁ i).1 ≤ ∑ i : Fin d, (s₂ i).1 :=
                Finset.sum_le_sum fun i _ => hle i
              split_ifs <;> first | linarith | omega)
          have h2ev := uniform_two_event_lower hd hK2 hα0 hαK_le1 hk1 hkK
          have halg := subsolution_algebra_all_d hd hK hk1 hkK
          exact le_trans halg (le_trans h2ev hdom)
        · -- 1-root supersolution step
          rw [counterTail_succ_eq hK2 p q n .one hk1 hkK]
          refine supersolution_step_all_d hd hK
            (counterChildMass_nonneg hK2 hp0.le hp1.le hq0.le hq1.le n .one)
            (sum_counterChildMass hK2 p q n .one) ?_ hk1 hkK
          intro m hm1 hmK
          rw [counterChildTail_eq]
          simp only [childProb]
          have hu_le1 : counterTail d K hK2 p q n .zero m ≤ 1 := by
            unfold counterTail
            calc ∑ s : Fin K, (if m ≤ s.1 then counterMass d K hK2 p q n .zero s else 0)
                  ≤ ∑ s : Fin K, counterMass d K hK2 p q n .zero s :=
                    Finset.sum_le_sum fun s _ => by
                      split_ifs; exact le_rfl; exact counterMass_nonneg hK2 hp0.le hp1.le hq0.le hq1.le n .zero s
              _ = 1 := sum_counterMass hK2 p q n .zero
          have hv_le := (ih m hm1 hmK).2
          have hv_nn : 0 ≤ counterTail d K hK2 p q n .one m := by
            unfold counterTail
            exact Finset.sum_nonneg fun s _ => by
              split_ifs; exact counterMass_nonneg hK2 hp0.le hp1.le hq0.le hq1.le n .one s; exact le_rfl
          have h1 : q * counterTail d K hK2 p q n .zero m ≤ cuspQK d K := by
            calc q * counterTail d K hK2 p q n .zero m ≤ q * 1 := mul_le_mul_of_nonneg_left hu_le1 hq0.le
              _ = q := mul_one q
              _ ≤ cuspQK d K := hq_le
          have h2 : (1 - q) * counterTail d K hK2 p q n .one m ≤ B * ρ ^ m := by
            calc (1 - q) * counterTail d K hK2 p q n .one m
                  ≤ 1 * counterTail d K hK2 p q n .one m := mul_le_mul_of_nonneg_right (by linarith) hv_nn
              _ = counterTail d K hK2 p q n .one m := one_mul _
              _ ≤ B * ρ ^ m := hv_le
          dsimp [cuspQK, B, ρ] at h1 h2 ⊢
          linarith
  -- 2. Apply Data Processing (`tvDistD_ge_of_estimator`) at `k = 1`!
  have hsep : 0 < c * ((K - 1 : ℕ) : ℝ) - B * ρ ^ 1 := by
    have hKm1 : (49 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (show 49 ≤ K - 1 by omega)
    have h1 : 6 / Kr ^ 2 ≤ c := by
      dsimp [c]; rw [div_le_div_iff₀ (sq_pos_of_pos hK0) (by positivity)]; nlinarith
    have h2 : B * ρ ^ 1 ≤ 1 / (64 * Kr ^ 2) := by
      dsimp [B, ρ]; rw [pow_one]
      have heq : 1 / (16 * D * Kr ^ 2) * (1 / (2 * D)) = 1 / (32 * D ^ 2 * Kr ^ 2) := by ring
      rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
      have hD2sq : 4 ≤ D ^ 2 := by nlinarith only [hD2]
      nlinarith only [hD2sq, sq_pos_of_pos hK0]
    have hc_ge : 49 * (6 / Kr ^ 2) ≤ c * ((K - 1 : ℕ) : ℝ) := by
      calc 49 * (6 / Kr ^ 2) = (6 / Kr ^ 2) * 49 := by ring
        _ ≤ c * ((K - 1 : ℕ) : ℝ) := mul_le_mul h1 hKm1 (by norm_num) hc0.le
    have hinv_pos : 0 < 1 / Kr ^ 2 := by positivity
    have hrew1 : 49 * (6 / Kr ^ 2) = 294 * (1 / Kr ^ 2) := by ring
    have hrew2 : 1 / (64 * Kr ^ 2) = (1 / 64 : ℝ) * (1 / Kr ^ 2) := by ring
    linarith only [hc_ge, h2, hinv_pos, hrew1, hrew2]
  refine ⟨c * ((K - 1 : ℕ) : ℝ) - B * ρ ^ 1, hsep, fun n => ?_⟩
  have hdp := tvDistD_ge_of_estimator d p q n (counterEstD d K hK2 n)
  have heq0 : (∑ t : DTree d n, if counterEstD d K hK2 n t = .zero then probDTree d p q n .zero t else 0) =
      counterTail d K hK2 p q n .zero 1 := by
    rw [counterTail_eq_tree_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold counterEstD; split_ifs <;> simp_all
  have heq1 : (∑ t : DTree d n, if counterEstD d K hK2 n t = .zero then probDTree d p q n .one t else 0) =
      counterTail d K hK2 p q n .one 1 := by
    rw [counterTail_eq_tree_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold counterEstD; split_ifs <;> simp_all
  rw [heq0, heq1] at hdp
  have ⟨hu1, hv1⟩ := hinv n 1 le_rfl (by omega)
  linarith

/-- **Main Theorem (Continuous All-`d` Cusp Lower Bound):**
For EVERY branching degree `d ≥ 2`, there exists `q₀ > 0` (explicitly `q₀ = cuspQK d 50`)
such that for all `q ∈ (0, q₀)`:
  `(1 - 1 / (d : ℝ)) - (16 * Real.log (2 * (d : ℝ)) / (d : ℝ)) / Real.log (1 / q) ≤ pCritD d q`. -/
theorem pCritD_ge_cusp_sub_log_bound_all_d {d : ℕ} (hd : 2 ≤ d) :
    ∃ q₀ > 0, ∀ q, 0 < q → q < q₀ →
      (1 - 1 / (d : ℝ)) - (16 * Real.log (2 * (d : ℝ)) / (d : ℝ)) / Real.log (1 / q) ≤
        pCritD d q := by
  set D : ℝ := (d : ℝ)
  have hD2 : (2 : ℝ) ≤ D := by dsimp [D]; exact_mod_cast hd
  have hD0 : 0 < D := by linarith
  have h2D4 : 4 ≤ 2 * D := by linarith
  have hlog2D_gt1 : 1 < Real.log (2 * D) := by
    have he4 : Real.exp 1 < 2 * D := by
      have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      linarith
    have := Real.log_lt_log (Real.exp_pos 1) he4
    rwa [Real.log_exp] at this
  have hqK_pos : ∀ K : ℕ, 1 ≤ K → 0 < cuspQK d K := fun K hK => by
    unfold cuspQK
    have hK0 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    positivity
  refine ⟨cuspQK d 50, hqK_pos 50 (by omega), ?_⟩
  intro q hq0 hq_lt
  -- Since `cuspQK d K → 0`, find the largest `K ≥ 50` with `q ≤ cuspQK d K`
  have hlim : Filter.Tendsto (fun K : ℕ => cuspQK d K) Filter.atTop (nhds 0) := by
    have hle : ∀ K : ℕ, 1 ≤ K → cuspQK d K ≤ (1 / (2 * D)) ^ (K - 1) := fun K hK => by
      unfold cuspQK
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have h1 : (1 / (16 * D * (K : ℝ) ^ 2)) / (4 * D) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : 1 / (16 * D * (K : ℝ) ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
        linarith
      simpa using mul_le_mul_of_nonneg_right h1 (pow_nonneg (by positivity) (K - 1))
    have hpow : Filter.Tendsto (fun K : ℕ => (1 / (2 * D)) ^ (K - 1)) Filter.atTop (nhds 0) := by
      have hbase := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / (2 * D))
        (by rw [div_lt_one (by positivity)]; linarith)
      exact hbase.comp (Filter.tendsto_sub_atTop_nat 1)
    refine squeeze_zero' ?_ ?_ hpow
    · filter_upwards [Filter.eventually_ge_atTop 1] with K hK using (hqK_pos K hK).le
    · filter_upwards [Filter.eventually_ge_atTop 1] with K hK using hle K hK
  have hex_lt : ∃ M : ℕ, 50 ≤ M ∧ cuspQK d M < q := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) q hq0
    refine ⟨max 50 N, le_max_left _ _, ?_⟩
    have h1 := hN (max 50 N) (le_max_right _ _)
    have hpos := hqK_pos (max 50 N) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at h1
    exact h1
  -- Pick the least `M ≥ 50` with `cuspQK d M < q`; since `q < cuspQK d 50`, `M ≥ 51`, set `K = M - 1 ≥ 50`
  classical
  let M : ℕ := Nat.find hex_lt
  have hM_spec : 50 ≤ M ∧ cuspQK d M < q := Nat.find_spec hex_lt
  have hM51 : 51 ≤ M := by
    by_contra hlt
    have hMeq : M = 50 := by omega
    rw [hMeq] at hM_spec; linarith
  set K : ℕ := M - 1
  have hK50 : 50 ≤ K := by omega
  have hM_eq : K + 1 = M := by omega
  have hq_le_K : q ≤ cuspQK d K := by
    by_contra hlt
    push Not at hlt
    have hmin := Nat.find_min hex_lt (show K < M by omega)
    exact hmin ⟨hK50, hlt⟩
  have hq_gt_Kp1 : cuspQK d (K + 1) < q := by rw [hM_eq]; exact hM_spec.2
  -- 1. Estimability at `(cuspPK d K, q)` gives `cuspPK d K ≤ pCritD d q`
  have hest : EstimableD d (cuspPK d K) q := estimableD_cusp_counter_all_d hd hK50 hq0 hq_le_K
  have hKr50 : (50 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK50
  have hKr0 : (0 : ℝ) < (K : ℝ) := by linarith
  have hp_nn : 0 ≤ cuspPK d K := by
    unfold cuspPK
    have h1 : 1 / D ≤ 1 / 2 := by rw [div_le_div_iff₀ hD0 (by norm_num : (0 : ℝ) < 2)]; linarith
    have h2 : 8 / (D * (K : ℝ)) ≤ 8 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 100)]; nlinarith
    linarith
  have hp_le_1mq : cuspPK d K ≤ 1 - q := by
    have hq_small : q < 1 / D := by
      have h1 : cuspQK d 50 ≤ 1 / (64 * D ^ 2 * 50 ^ 2) := by
        change (1 / (16 * D * (50 : ℝ) ^ 2)) / (4 * D) * (1 / (2 * D)) ^ (50 - 1) ≤
          1 / (64 * D ^ 2 * 50 ^ 2)
        have hpow : (1 / (2 * D)) ^ (50 - 1) ≤ 1 := pow_le_one₀ (by positivity) (by rw [div_le_one (by positivity)]; linarith)
        have heq : (1 / (16 * D * (50 : ℝ) ^ 2)) / (4 * D) = 1 / (64 * D ^ 2 * 50 ^ 2) := by ring
        rw [heq]; simpa using mul_le_mul_of_nonneg_left hpow (by positivity)
      have h2 : 1 / (64 * D ^ 2 * 50 ^ 2) < 1 / D := by
        rw [div_lt_div_iff₀ (by positivity) hD0]; nlinarith
      linarith
    unfold cuspPK
    have : 0 < 8 / (D * (K : ℝ)) := by positivity
    linarith
  have hbdd : BddAbove { p : ℝ | 0 ≤ p ∧ p ≤ 1 - q ∧ EstimableD d p q } :=
    ⟨1 - q, fun _ hx => hx.2.1⟩
  have hpK_le_crit : cuspPK d K ≤ pCritD d q := le_csSup hbdd ⟨hp_nn, hp_le_1mq, hest⟩
  -- 2. Compare `Real.log (1 / q) < 2 * K * Real.log (2 * D)`
  have hinv_lt : 1 / q < 64 * D ^ 2 * ((K + 1 : ℕ) : ℝ) ^ 2 * (2 * D) ^ K := by
    have hq_inv : 1 / q < 1 / cuspQK d (K + 1) := one_div_lt_one_div_of_lt (hqK_pos (K + 1) (by omega)) hq_gt_Kp1
    have hrew : 1 / cuspQK d (K + 1) = 64 * D ^ 2 * ((K + 1 : ℕ) : ℝ) ^ 2 * (2 * D) ^ K := by
      unfold cuspQK
      have hsub : K + 1 - 1 = K := by omega
      rw [hsub, one_div_pow]
      field_simp [hD0.ne', (show ((K + 1 : ℕ) : ℝ) ≠ 0 by positivity), (pow_pos (by positivity : 0 < 2 * D) K).ne']
      ring
    linarith
  have hlog_lt : Real.log (1 / q) < 2 * (K : ℝ) * Real.log (2 * D) := by
    have hlog1 := Real.log_lt_log (div_pos one_pos hq0) hinv_lt
    have h64 : 64 * D ^ 2 ≤ (2 * D) ^ 6 := by
      have : (2 * D) ^ 6 = 64 * D ^ 6 := by ring
      rw [this]
      have hD4 : D ^ 2 ≤ D ^ 6 := pow_le_pow_right₀ (by linarith only [hD2]) (by norm_num : 2 ≤ 6)
      linarith only [hD4]
    have hKp1_le : ((K + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * D) ^ (K - 6) := by
      -- Since `2 * D ≥ 4`, `(2 * D)^(K - 6) ≥ 4^(K - 6) ≥ (K + 1)^2` for `K ≥ 50`!
      have hpow4 : ∀ m : ℕ, 50 ≤ m → ((m + 1 : ℕ) : ℝ) ^ 2 ≤ (4 : ℝ) ^ (m - 6) := by
        intro m hm
        induction m with
        | zero => omega
        | succ j ih =>
            rcases eq_or_lt_of_le (show 50 ≤ j + 1 by omega) with h50 | hgt
            · have hj : j = 49 := by omega
              subst hj; norm_num
            · have hj50 : 50 ≤ j := by omega
              have hjh := ih hj50
              have hsub : j + 1 - 6 = (j - 6) + 1 := by omega
              rw [hsub, pow_succ' (4 : ℝ)]
              have hstep : ((j + 1 + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * ((j + 1 : ℕ) : ℝ) ^ 2 := by
                push_cast; nlinarith only [show (50 : ℝ) ≤ (j : ℝ) by exact_mod_cast hj50]
              linarith only [hstep, hjh]
      have h1 := hpow4 K hK50
      have h2 : (4 : ℝ) ^ (K - 6) ≤ (2 * D) ^ (K - 6) := pow_le_pow_left₀ (by norm_num) h2D4 _
      linarith only [h1, h2]
    have hprod_le : 64 * D ^ 2 * ((K + 1 : ℕ) : ℝ) ^ 2 * (2 * D) ^ K ≤ (2 * D) ^ (2 * K) := by
      have h1 : 64 * D ^ 2 * ((K + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * D) ^ K := by
        calc 64 * D ^ 2 * ((K + 1 : ℕ) : ℝ) ^ 2
              ≤ (2 * D) ^ 6 * (2 * D) ^ (K - 6) := mul_le_mul h64 hKp1_le (by positivity) (by positivity)
          _ = (2 * D) ^ (6 + (K - 6)) := (pow_add (2 * D) 6 (K - 6)).symm
          _ = (2 * D) ^ K := by congr 1; omega
      calc 64 * D ^ 2 * ((K + 1 : ℕ) : ℝ) ^ 2 * (2 * D) ^ K
            ≤ (2 * D) ^ K * (2 * D) ^ K := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (2 * D) ^ (K + K) := (pow_add (2 * D) K K).symm
        _ = (2 * D) ^ (2 * K) := by congr 1; omega
    have hlog2 := Real.log_le_log (by positivity) hprod_le
    rw [Real.log_pow] at hlog2
    push_cast at hlog1 hlog2
    linarith only [hlog1, hlog2]
  have hlog_pos : 0 < Real.log (1 / q) := by
    have hq_lt1 : q < 1 := by
      have h1 : cuspQK d 50 < 1 := by
        unfold cuspQK
        have hpow : (1 / (2 * D)) ^ (50 - 1) ≤ 1 := pow_le_one₀ (by positivity) (by rw [div_le_one (by positivity)]; linarith)
        have hfac : (1 / (16 * D * (50 : ℝ) ^ 2)) / (4 * D) < 1 := by
          rw [div_lt_one (by positivity)]
          have : 1 / (16 * D * (50 : ℝ) ^ 2) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
          linarith
        nlinarith [show 0 < (1 / (16 * D * (50 : ℝ) ^ 2)) / (4 * D) by positivity]
      linarith
    exact Real.log_pos ((one_lt_div hq0).mpr hq_lt1)
  have hgap : 8 / (D * (K : ℝ)) ≤ (16 * Real.log (2 * D) / D) / Real.log (1 / q) := by
    have h1 : 8 / (D * (K : ℝ)) * Real.log (1 / q) ≤ 16 * Real.log (2 * D) / D := by
      have hmul := mul_le_mul_of_nonneg_left hlog_lt.le (show 0 ≤ 8 / (D * (K : ℝ)) by positivity)
      have heq : 8 / (D * (K : ℝ)) * (2 * (K : ℝ) * Real.log (2 * D)) = 16 * Real.log (2 * D) / D := by
        field_simp [hD0.ne', hKr0.ne']; ring
      linarith
    exact (le_div_iff₀ hlog_pos).mpr h1
  unfold cuspPK at hpK_le_crit
  linarith

end CataloguedProofsAllD.ExplicitCuspLowerAllD
