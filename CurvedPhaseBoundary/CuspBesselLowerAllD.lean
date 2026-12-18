/-
Copyright (c) 2026 Root Bit Estimation Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Root Bit Estimation Contributors
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Foundation.DTreeModel
import CurvedPhaseBoundary.CurvedWingDetachmentAllD
import CurvedPhaseBoundary.BlackwellContinuityAllD
import CurvedPhaseBoundary.BesselCusp
import CurvedPhaseBoundary.CuspUpperBesselAllD.AnalyticCore

/-!
# Sharp All-`d` Bessel-`J₀` Cusp Asymptotic Lower Bound (`d ≥ 2`)

For **EVERY** integer branching degree `d ≥ 2`, we prove the sharp asymptotic cusp lower bound
matching the exact Bessel-`J₀ / J₁` Volterra fold constant
`γ_crit^(d) = (j01 * ln d) / (2 * d * √(mStar * (1 - mStar)))`:

- `estimableD_bessel_cusp_asymptotic_all_d`: for every `d ≥ 2`, `m ∈ (0, 1)`, `t₀ > 0` with
  `cuspH m t₀ ≤ 0` and `∀ t ∈ [0, t₀], 0 < cuspIntegrand m t`, and every `ε > 0`, there exists
  `q₀ > 0` such that for all `0 < q < q₀` and all
  `0 ≤ p ≤ (1 - 1 / d) - ((Real.log d / d) * t₀ + ε) / Real.log (1 / q)`, `EstimableD d p q` holds.
- `pCritD_bessel_cusp_lower_bound_all_d`: for every `d ≥ 2`, eventually as `q → 0⁺`,
  `((1 - 1 / d) - pCritD d q) * Real.log (1 / q) ≤ (Real.log d / d) * t₀ + ε`.
- `pCritD_bessel_fold_lower_bound_all_d`: unconditional instantiation at the exact fold witness
  `(j01, mStar)` from `RootBitEstimation.bessel_fold_exists`.
-/

namespace CataloguedProofsAllD.CuspBesselLowerAllD

open scoped BigOperators
open RootBitEstimation RootBitEstimationD
open CataloguedProofsAllD.CurvedWingDetachmentAllD
open CataloguedProofsAllD.BlackwellContinuityAllD

/-! ### Part I: `d`-ary `K`-State Counter, Stochastic Dominance, and 2-Event Lower Bound -/

/-- `d`-ary monotone `K`-state counter merge rule: `min (K - 1) ((∑ i, c i) - 1)`. -/
def gwMergeKD (d K : ℕ) (hK : 2 ≤ K) (c : Fin d → Fin K) : Fin K :=
  ⟨min (K - 1) ((∑ i : Fin d, (c i).val) - 1), by omega⟩

lemma gwMergeKD_ge_iff (d K : ℕ) (hK : 2 ≤ K) (c : Fin d → Fin K) (k : ℕ)
    (hk1 : 1 ≤ k) (hkK : k ≤ K - 1) :
    k ≤ (gwMergeKD d K hK c).val ↔ k + 1 ≤ ∑ i : Fin d, (c i).val := by
  simp only [gwMergeKD, le_min_iff, hkK, true_and]
  omega

/-- Deterministic `d`-ary `K`-state counter on `DTree d n`. -/
def gwStateKD (d K : ℕ) (hK : 2 ≤ K) : {n : ℕ} → DTree d n → Fin K
  | 0, .leaf .zero => ⟨K - 1, by omega⟩
  | 0, .leaf .one => ⟨0, by omega⟩
  | _ + 1, .node c => gwMergeKD d K hK (fun i => gwStateKD d K hK (c i))

/-- Survival tail `P_r(gwStateKD t ≥ k)` on `DTree d n`. -/
noncomputable def gwTailKD (d K : ℕ) (hK : 2 ≤ K) (p q : ℝ) (n : ℕ) (r : Bit) (k : ℕ) : ℝ :=
  ∑ t : DTree d n, if k ≤ (gwStateKD d K hK t).val then probDTree d p q n r t else 0

/-- PMF `P_r(gwStateKD t = i)` on `DTree d n`. -/
noncomputable def gwPmfKD (d K : ℕ) (hK : 2 ≤ K) (p q : ℝ) (n : ℕ) (r : Bit) (i : Fin K) : ℝ :=
  ∑ t : DTree d n, if gwStateKD d K hK t = i then probDTree d p q n r t else 0

/-- 1-step `d`-ary tail update operator on `Fin K → ℝ`. -/
def stepTailKD (d K : ℕ) (hK : 2 ≤ K) (F : Fin K → ℝ) (k : Fin K) : ℝ :=
  ∑ c : Fin d → Fin K,
    (∏ i : Fin d, tailToPmfK K F (c i)) *
      (if k.val ≤ (gwMergeKD d K hK c).val then 1 else 0)

private lemma sum_fin_abel' {K : ℕ} (hK : 1 ≤ K) (w f : Fin K → ℝ) :
    ∑ s : Fin K, w s * f s =
      f ⟨0, hK⟩ * (∑ s : Fin K, w s) +
      ∑ m : Fin (K - 1),
        (f ⟨m.1 + 1, by omega⟩ - f ⟨m.1, by omega⟩) *
          (∑ s : Fin K, if m.1 + 1 ≤ s.1 then w s else 0) := by
  have hswap :
      ∑ m : Fin (K - 1),
        (f ⟨m.1 + 1, by omega⟩ - f ⟨m.1, by omega⟩) *
          (∑ s : Fin K, if m.1 + 1 ≤ s.1 then w s else 0) =
      ∑ s : Fin K, w s *
        (∑ m : Fin (K - 1),
          if m.1 + 1 ≤ s.1 then f ⟨m.1 + 1, by omega⟩ - f ⟨m.1, by omega⟩ else 0) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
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
        have hm₀ : (if m₀.1 + 1 ≤ j + 1 then
            f ⟨m₀.1 + 1, by omega⟩ - f ⟨m₀.1, by omega⟩ else 0) =
            f ⟨j + 1, hj⟩ - f ⟨j, by omega⟩ := by simp [m₀]
        have hrest :
            ∑ m ∈ Finset.univ.erase m₀,
              (if m.1 + 1 ≤ j + 1 then f ⟨m.1 + 1, by omega⟩ - f ⟨m.1, by omega⟩ else 0) =
            ∑ m : Fin (K - 1),
              (if m.1 + 1 ≤ j then f ⟨m.1 + 1, by omega⟩ - f ⟨m.1, by omega⟩ else 0) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m₀)]
          have h0 : (if m₀.1 + 1 ≤ j then
              f ⟨m₀.1 + 1, by omega⟩ - f ⟨m₀.1, by omega⟩ else 0) = 0 := by simp [m₀]
          rw [h0, zero_add]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hne : m.1 ≠ j := fun h => (Finset.mem_erase.mp hm).1 (Fin.ext h)
          have hiff : m.1 + 1 ≤ j + 1 ↔ m.1 + 1 ≤ j := by omega
          simp only [hiff]
        rw [hm₀, hrest]; linarith [ih (by omega)]
  calc w s * f s = w s * (f ⟨0, hK⟩ + ∑ m : Fin (K - 1),
        if m.1 + 1 ≤ s.1 then f ⟨m.1 + 1, by omega⟩ - f ⟨m.1, by omega⟩ else 0) := by
          rw [htele s.1 s.2]
    _ = _ := by ring

private lemma prod_sum_le_of_tail_le' {K : ℕ} (hK : 1 ≤ K) (d : ℕ) {w₁ w₂ : Fin K → ℝ}
    (hw₁ : ∀ s, 0 ≤ w₁ s) (hw₂ : ∀ s, 0 ≤ w₂ s)
    (h1 : ∑ s : Fin K, w₁ s = 1) (h2 : ∑ s : Fin K, w₂ s = 1)
    (htail : ∀ k : ℕ, 1 ≤ k → k < K →
      (∑ s : Fin K, if k ≤ s.1 then w₁ s else 0) ≤
      (∑ s : Fin K, if k ≤ s.1 then w₂ s else 0))
    (F : (Fin d → Fin K) → ℝ)
    (hF : ∀ c₁ c₂ : Fin d → Fin K, (∀ i, (c₁ i).1 ≤ (c₂ i).1) → F c₁ ≤ F c₂) :
    ∑ c : Fin d → Fin K, (∏ i : Fin d, w₁ (c i)) * F c ≤
    ∑ c : Fin d → Fin K, (∏ i : Fin d, w₂ (c i)) * F c := by
  have h1d : ∀ f : Fin K → ℝ, (∀ a b : Fin K, a.1 ≤ b.1 → f a ≤ f b) →
      ∑ s : Fin K, w₁ s * f s ≤ ∑ s : Fin K, w₂ s * f s := fun f hf => by
    rw [sum_fin_abel' hK w₁ f, sum_fin_abel' hK w₂ f, h1, h2]
    refine add_le_add le_rfl (Finset.sum_le_sum fun m _ => ?_)
    exact mul_le_mul_of_nonneg_left (htail (m.1 + 1) (by omega) (by omega))
      (sub_nonneg.mpr (hf ⟨m.1, by omega⟩ ⟨m.1 + 1, by omega⟩ (Nat.le_succ m.1)))
  induction d with
  | zero => simp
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
            ∑ p : (Fin m → Fin K) × Fin K,
              ((∏ i : Fin m, w (p.1 i)) * w p.2) * F (Fin.snoc p.1 p.2) := by
          refine Fintype.sum_equiv e _ _ fun c => ?_
          have hprod : ∏ i : Fin (m + 1), w (c i) =
              (∏ i : Fin m, w (Fin.init c i)) * w (c (Fin.last m)) := by
            rw [Fin.prod_univ_castSucc]; rfl
          simp only [e, Equiv.coe_fn_mk, hprod, Fin.snoc_init_self]
        rw [he, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      rw [hsplit w₁, hsplit w₂]
      have hstep1 :
          ∑ a : Fin m → Fin K, (∏ i : Fin m, w₁ (a i)) * (∑ b : Fin K, w₁ b * F (Fin.snoc a b)) ≤
          ∑ a : Fin m → Fin K, (∏ i : Fin m, w₁ (a i)) * (∑ b : Fin K, w₂ b * F (Fin.snoc a b)) :=
        Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (h1d _ fun b₁ b₂ hle => hF _ _ fun i =>
            Fin.lastCases (by simpa [Fin.snoc_last] using hle)
              (fun j => by simp [Fin.snoc_castSucc]) i)
            (Finset.prod_nonneg fun i _ => hw₁ (a i))
      have hstep2 := ih (fun a => ∑ b : Fin K, w₂ b * F (Fin.snoc a b)) fun a₁ a₂ hle =>
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
          (hF _ _ fun i => Fin.lastCases (by simp [Fin.snoc_last])
            (fun j => by simpa [Fin.snoc_castSucc] using hle j) i) (hw₂ b)
      exact hstep1.trans hstep2

/-- Exact stochastic-dominance monotonicity of `stepTailKD`. -/
theorem stepTailKD_mono (d K : ℕ) (hK : 2 ≤ K) {F₁ F₂ : Fin K → ℝ}
    (h10 : F₁ ⟨0, by omega⟩ = 1) (h20 : F₂ ⟨0, by omega⟩ = 1)
    (hp1 : ∀ i, 0 ≤ tailToPmfK K F₁ i) (hp2 : ∀ i, 0 ≤ tailToPmfK K F₂ i)
    (hle : ∀ i : Fin K, F₁ i ≤ F₂ i) (k : Fin K) :
    stepTailKD d K hK F₁ k ≤ stepTailKD d K hK F₂ k := by
  have hsum1 : ∑ i : Fin K, tailToPmfK K F₁ i = 1 := by
    have := sum_tailToPmfK_ge K F₁ 0
    simp only [Nat.zero_le, ↓reduceIte, show 0 < K by omega, ↓reduceDIte] at this
    rw [this, h10]
  have hsum2 : ∑ i : Fin K, tailToPmfK K F₂ i = 1 := by
    have := sum_tailToPmfK_ge K F₂ 0
    simp only [Nat.zero_le, ↓reduceIte, show 0 < K by omega, ↓reduceDIte] at this
    rw [this, h20]
  refine prod_sum_le_of_tail_le' (by omega) d hp1 hp2 hsum1 hsum2 ?_ _ ?_
  · intro m _ hmK
    rw [sum_tailToPmfK_ge K F₁ m, sum_tailToPmfK_ge K F₂ m]
    simp only [hmK, ↓reduceDIte]
    exact hle ⟨m, hmK⟩
  · intro c₁ c₂ hc
    have hsum_le : ∑ i : Fin d, (c₁ i).val ≤ ∑ i : Fin d, (c₂ i).val :=
      Finset.sum_le_sum fun i _ => hc i
    have hmerge : (gwMergeKD d K hK c₁).val ≤ (gwMergeKD d K hK c₂).val := by
      dsimp [gwMergeKD]; omega
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · norm_num
    · exact le_rfl

private lemma gwTailKD_diff_eq_pmf (d K : ℕ) (hK : 2 ≤ K) (p q : ℝ) (n : ℕ) (r : Bit) (i : Fin K) :
    gwTailKD d K hK p q n r i.val -
      (if _ : i.val + 1 < K then gwTailKD d K hK p q n r (i.val + 1) else 0) =
    gwPmfKD d K hK p q n r i := by
  unfold gwTailKD gwPmfKD
  by_cases h : i.val + 1 < K
  · simp only [h, ↓reduceDIte, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h1 : i.val ≤ (gwStateKD d K hK t).val
    · by_cases h2 : i.val + 1 ≤ (gwStateKD d K hK t).val
      · have hne : gwStateKD d K hK t ≠ i := fun heq => by omega
        simp [h1, h2, hne]
      · have heq : gwStateKD d K hK t = i := Fin.ext (by omega)
        simp [heq]
    · have h2 : ¬ (i.val + 1 ≤ (gwStateKD d K hK t).val) := by omega
      have hne : gwStateKD d K hK t ≠ i := fun heq => by omega
      simp [h1, h2, hne]
  · simp only [h, ↓reduceDIte, sub_zero]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hlt := (gwStateKD d K hK t).isLt
    have hiff : i.val ≤ (gwStateKD d K hK t).val ↔ gwStateKD d K hK t = i :=
      ⟨fun hle => Fin.ext (by omega), fun heq => by rw [heq]⟩
    by_cases h1 : i.val ≤ (gwStateKD d K hK t).val
    · simp [hiff.mp h1]
    · simp [h1, show gwStateKD d K hK t ≠ i from fun heq => h1 (hiff.mpr heq)]

/-- Exact 1-step `d`-ary tail recursion `gwTailKD (n + 1) = stepTailKD (childTail)`. -/
lemma gwTailKD_succ_eq_stepTailKD (d K : ℕ) (hK : 2 ≤ K) (p q : ℝ) (n : ℕ) (r : Bit) (k : Fin K) :
    gwTailKD d K hK p q (n + 1) r k.val =
      stepTailKD d K hK
        (fun i => childProb p q (fun j => gwTailKD d K hK p q n .zero j.val)
          (fun j => gwTailKD d K hK p q n .one j.val) r i) k := by
  let w : Fin K → ℝ := fun i =>
    childProb p q (gwPmfKD d K hK p q n .zero) (gwPmfKD d K hK p q n .one) r i
  have hw_eq : ∀ i : Fin K,
      tailToPmfK K (fun j => childProb p q (fun l => gwTailKD d K hK p q n .zero l.val)
        (fun l => gwTailKD d K hK p q n .one l.val) r j) i = w i := by
    intro i
    unfold tailToPmfK
    have h0 := gwTailKD_diff_eq_pmf d K hK p q n .zero i
    have h1 := gwTailKD_diff_eq_pmf d K hK p q n .one i
    dsimp [w]
    by_cases h : i.val + 1 < K <;> cases r <;>
      simp only [h, ↓reduceDIte, childProb] at h0 h1 ⊢ <;>
      rw [← h0, ← h1] <;> ring
  have hw_sum : ∀ i : Fin K,
      w i = ∑ t : DTree d n, if gwStateKD d K hK t = i then
        childProb p q (probDTree d p q n .zero) (probDTree d p q n .one) r t else 0 := by
    intro i
    cases r <;> simp only [w, childProb, gwPmfKD, Finset.mul_sum, ← Finset.sum_add_distrib] <;>
      refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
  unfold stepTailKD
  simp_rw [hw_eq]
  have hprod_sum : ∀ c : Fin d → Fin K,
      ∏ i : Fin d, w (c i) =
        ∑ ch : Fin d → DTree d n,
          (if (fun i => gwStateKD d K hK (ch i)) = c then
            ∏ i : Fin d, childProb p q (probDTree d p q n .zero)
              (probDTree d p q n .one) r (ch i) else 0) := by
    intro c
    simp_rw [hw_sum]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun ch _ => ?_
    by_cases h : (fun i => gwStateKD d K hK (ch i)) = c
    · simp only [h, ↓reduceIte]
      exact Finset.prod_congr rfl fun i _ => by simp [← h]
    · simp only [h, ↓reduceIte]
      have hex : ∃ i : Fin d, gwStateKD d K hK (ch i) ≠ c i := by
        by_contra hall; push Not at hall; exact h (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      have hz : (if gwStateKD d K hK (ch i₀) = c i₀ then
          childProb p q (probDTree d p q n .zero) (probDTree d p q n .one) r (ch i₀)
          else 0) = 0 := by simp [hi₀]
      exact Finset.prod_eq_zero
        (f := fun i => if gwStateKD d K hK (ch i) = c i then
          childProb p q (probDTree d p q n .zero) (probDTree d p q n .one) r (ch i) else 0)
        (Finset.mem_univ i₀) hz
  simp_rw [hprod_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold gwTailKD
  rw [sum_dTree_succ]
  refine Finset.sum_congr rfl fun ch _ => ?_
  rw [Finset.sum_eq_single (fun i => gwStateKD d K hK (ch i))]
  · simp only [↓reduceIte, gwStateKD, probDTree]
    split_ifs <;> ring
  · intro c _ hc; simp [Ne.symm hc]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- General decoupled `K`-state self-trapping certificate for `EstimableD d p q`. -/
theorem estimableD_of_gwKD_certificate (d K : ℕ) (hK : 2 ≤ K) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (u_lo v_hi : Fin K → ℝ)
    (hu0 : u_lo ⟨0, by omega⟩ = 1) (hu_le1 : ∀ i, u_lo i ≤ 1)
    (hu_pmf : ∀ i, 0 ≤ tailToPmfK K (fun j => if j.val = 0 then 1 else (1 - p) * u_lo j) i)
    (hu_step : ∀ k : Fin K, 1 ≤ k.val →
      u_lo k ≤ stepTailKD d K hK (fun j => if j.val = 0 then 1 else (1 - p) * u_lo j) k)
    (hv0 : v_hi ⟨0, by omega⟩ = 1) (hv_nn : ∀ i, 0 ≤ v_hi i)
    (hv_pmf : ∀ i, 0 ≤ tailToPmfK K (fun j => if j.val = 0 then 1 else q + (1 - q) * v_hi j) i)
    (hv_step : ∀ k : Fin K, 1 ≤ k.val →
      stepTailKD d K hK (fun j => if j.val = 0 then 1 else q + (1 - q) * v_hi j) k ≤ v_hi k)
    (hgap : v_hi ⟨1, by omega⟩ < u_lo ⟨1, by omega⟩) :
    EstimableD d p q := by
  have htail0 : ∀ n r, gwTailKD d K hK p q n r 0 = 1 := fun n r => by
    unfold gwTailKD; simpa using sum_probDTree d p q n r
  have htail_nn : ∀ n r k, 0 ≤ gwTailKD d K hK p q n r k := fun n r k =>
    Finset.sum_nonneg fun t _ => by
      split_ifs
      · exact probDTree_nonneg hp0 hp1 hq0 hq1 n r t
      · exact le_rfl
  have htail_le1 : ∀ n r k, gwTailKD d K hK p q n r k ≤ 1 := fun n r k => by
    rw [← sum_probDTree d p q n r]; unfold gwTailKD
    refine Finset.sum_le_sum fun t _ => by
      split_ifs
      · exact le_rfl
      · exact probDTree_nonneg hp0 hp1 hq0 hq1 n r t
  have hinv : ∀ n : ℕ,
      (∀ k : Fin K, u_lo k ≤ gwTailKD d K hK p q n .zero k.val) ∧
      (∀ k : Fin K, gwTailKD d K hK p q n .one k.val ≤ v_hi k) := by
    intro n
    induction n with
    | zero =>
        constructor
        · intro k
          unfold gwTailKD; rw [sum_dTree_zero]
          simp only [gwStateKD, probDTree, ↓reduceIte, reduceCtorEq]
          have hle : k.val ≤ K - 1 := by omega
          simp [hle, hu_le1 k]
        · intro k
          unfold gwTailKD; rw [sum_dTree_zero]
          simp only [gwStateKD, probDTree, ↓reduceIte, reduceCtorEq]
          rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
          · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
            rw [hk_eq]; simp [hv0]
          · simp [show ¬ (k.val ≤ 0) by omega, hv_nn k]
    | succ n ih =>
        have hpmf_child : ∀ r (i : Fin K),
            0 ≤ tailToPmfK K (fun j => childProb p q
              (fun l => gwTailKD d K hK p q n .zero l.val)
              (fun l => gwTailKD d K hK p q n .one l.val) r j) i := by
          intro r i
          unfold tailToPmfK
          have h0 := gwTailKD_diff_eq_pmf d K hK p q n .zero i
          have h1 := gwTailKD_diff_eq_pmf d K hK p q n .one i
          have hp0i : 0 ≤ gwPmfKD d K hK p q n .zero i :=
            Finset.sum_nonneg fun t _ => by
              split_ifs
              · exact probDTree_nonneg hp0 hp1 hq0 hq1 n .zero t
              · exact le_rfl
          have hp1i : 0 ≤ gwPmfKD d K hK p q n .one i :=
            Finset.sum_nonneg fun t _ => by
              split_ifs
              · exact probDTree_nonneg hp0 hp1 hq0 hq1 n .one t
              · exact le_rfl
          by_cases h : i.val + 1 < K <;> cases r <;>
            simp only [h, ↓reduceDIte, childProb] at h0 h1 ⊢ <;> nlinarith
        constructor
        · intro k
          rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
          · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
            rw [hk_eq, hu0, htail0]
          · rw [gwTailKD_succ_eq_stepTailKD]
            refine (hu_step k hkpos).trans (stepTailKD_mono d K hK (by simp)
              (by simp [childProb, htail0]) hu_pmf (hpmf_child .zero) (fun j => ?_) k)
            rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
            · simp [hj0, childProb, htail0]
            · simp only [Nat.ne_of_gt hjpos, ↓reduceIte, childProb]
              have h1 := ih.1 j
              have h2 := htail_nn n .one j.val
              nlinarith
        · intro k
          rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
          · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
            rw [hk_eq, hv0, htail0]
          · rw [gwTailKD_succ_eq_stepTailKD]
            refine (stepTailKD_mono d K hK (by simp [childProb, htail0]) (by simp)
              (hpmf_child .one) hv_pmf (fun j => ?_) k).trans (hv_step k hkpos)
            rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
            · simp [hj0, childProb, htail0]
            · simp only [Nat.ne_of_gt hjpos, ↓reduceIte, childProb]
              have h1 := ih.2 j
              have h2 := htail_le1 n .zero j.val
              nlinarith
  refine ⟨u_lo ⟨1, by omega⟩ - v_hi ⟨1, by omega⟩, sub_pos.mpr hgap, fun n => ?_⟩
  let est : DTree d n → Bit := fun t => if 1 ≤ (gwStateKD d K hK t).val then .zero else .one
  have hest := tvDistD_ge_of_estimator d p q n est
  have h0 : (∑ t : DTree d n, if est t = .zero then probDTree d p q n .zero t else 0) =
      gwTailKD d K hK p q n .zero 1 := by
    unfold gwTailKD; refine Finset.sum_congr rfl fun t _ => ?_
    dsimp [est]; split_ifs <;> simp_all
  have h1 : (∑ t : DTree d n, if est t = .zero then probDTree d p q n .one t else 0) =
      gwTailKD d K hK p q n .one 1 := by
    unfold gwTailKD; refine Finset.sum_congr rfl fun t _ => ?_
    dsimp [est]; split_ifs <;> simp_all
  rw [h0, h1] at hest
  linarith [(hinv n).1 ⟨1, by omega⟩, (hinv n).2 ⟨1, by omega⟩]

private lemma bernoulli_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ m : ℕ, 1 - (m : ℝ) * x ≤ (1 - x) ^ m
  | 0 => by simp
  | m + 1 => by
      have ih := bernoulli_ge hx0 hx1 m
      rw [pow_succ]; push_cast
      have h1 : (1 - (m : ℝ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      nlinarith [sq_nonneg x]

/-- Count of strictly ordered pairs `i < j` in `Fin d` equals `d * (d - 1) / 2` in `ℝ`. -/
private lemma sum_fin_lt_pairs (d : ℕ) :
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

/-- **15-Line Exact 2-Event Lower Bound on `stepTailKD d K a k` (`d ≥ 2`):** -/
theorem stepTailKD_ge_pair_sub_cubic {d K : ℕ} (hd : 2 ≤ d) (hK : 2 ≤ K)
    {a : Fin K → ℝ} (ha0 : a ⟨0, by omega⟩ = 1)
    (ha_pmf : ∀ i : Fin K, 0 ≤ tailToPmfK K a i)
    (ha_nn : ∀ i : Fin K, 0 ≤ a i) (ha_le1 : ∀ i : Fin K, a i ≤ 1)
    (k : Fin K) (hk1 : 1 ≤ k.val) :
    let aExt : ℕ → ℝ := fun m => if hm : m < K then a ⟨m, hm⟩ else 0
    let Sk : ℝ := ∑ i ∈ Finset.Ico 1 (k.val + 1), (aExt i - aExt (i + 1)) * aExt (k.val + 1 - i)
    (d : ℝ) * aExt (k.val + 1) -
      ((d : ℝ) * ((d : ℝ) - 1) / 2) * (aExt 1 * aExt (k.val + 1) - Sk) -
      (d : ℝ) ^ 3 * aExt 1 ^ 3 ≤
      stepTailKD d K hK a k := by
  intro aExt Sk
  let p : Fin K → ℝ := tailToPmfK K a
  let z0 : Fin K := ⟨0, by omega⟩
  have hp0 : p z0 = 1 - a ⟨1, by omega⟩ := by
    dsimp [p, tailToPmfK, z0]
    have hlt : 0 + 1 < K := by omega
    simp only [hlt, ↓reduceDIte, ha0]
  have ha1_eq : aExt 1 = a ⟨1, by omega⟩ := by dsimp [aExt]; simp [show 1 < K by omega]
  have ha1_nn : 0 ≤ aExt 1 := by rw [ha1_eq]; exact ha_nn _
  have ha1_le1 : aExt 1 ≤ 1 := by rw [ha1_eq]; exact ha_le1 _
  have hsum_ge : ∀ m : ℕ, (∑ x : Fin K, if m ≤ x.val then p x else 0) = aExt m := by
    intro m; dsimp [p, aExt]; exact sum_tailToPmfK_ge K a m
  -- Exact pairwise-sum probability `Q2 = P(X_1 ≥ 1, X_2 ≥ 1, X_1 + X_2 ≥ k + 1) = a1 a_{k+1} + Sk`.
  let Q2 : ℝ := ∑ x : Fin K, ∑ y : Fin K,
    if 1 ≤ x.val ∧ 1 ≤ y.val ∧ k.val + 1 ≤ x.val + y.val then p x * p y else 0
  have hQ2_nn : 0 ≤ Q2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
      split_ifs
      · exact mul_nonneg (ha_pmf x) (ha_pmf y)
      · exact le_rfl
  have hQ2_le : Q2 ≤ aExt 1 ^ 2 := by
    have hsq : aExt 1 ^ 2 = ∑ x : Fin K, ∑ y : Fin K,
        if 1 ≤ x.val ∧ 1 ≤ y.val then p x * p y else 0 := by
      rw [sq, ← hsum_ge 1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by
        by_cases h1 : 1 ≤ x.val <;> by_cases h2 : 1 ≤ y.val <;> simp [h1, h2]
    rw [hsq]; dsimp [Q2]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    by_cases h1 : 1 ≤ x.val ∧ 1 ≤ y.val
    · by_cases h2 : k.val + 1 ≤ x.val + y.val
      · simp only [h1.1, h1.2, h2, and_self, ↓reduceIte, le_rfl]
      · simp only [h1.1, h1.2, h2, and_false, and_self, ↓reduceIte]
        exact mul_nonneg (ha_pmf x) (ha_pmf y)
    · have hnot : ¬ (1 ≤ x.val ∧ 1 ≤ y.val ∧ k.val + 1 ≤ x.val + y.val) :=
        fun h => h1 ⟨h.1, h.2.1⟩
      simp only [h1, hnot, ↓reduceIte, le_rfl]
  have hQ2_eq : Q2 = aExt 1 * aExt (k.val + 1) + Sk := by
    have hinner : ∀ x : Fin K,
        (∑ y : Fin K, if 1 ≤ x.val ∧ 1 ≤ y.val ∧ k.val + 1 ≤ x.val + y.val then p x * p y else 0) =
        if 1 ≤ x.val then p x * aExt (max 1 (k.val + 1 - x.val)) else 0 := by
      intro x
      by_cases hx1 : 1 ≤ x.val
      · simp only [hx1, true_and, ↓reduceIte]
        rw [← hsum_ge (max 1 (k.val + 1 - x.val)), Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hiff : (1 ≤ y.val ∧ k.val + 1 ≤ x.val + y.val) ↔
            max 1 (k.val + 1 - x.val) ≤ y.val := by omega
        by_cases h : max 1 (k.val + 1 - x.val) ≤ y.val
        · have h12 := hiff.mpr h
          simp only [h, h12.1, h12.2, and_self, ↓reduceIte]
        · have hnot : ¬ (1 ≤ y.val ∧ k.val + 1 ≤ x.val + y.val) := fun hc => h (hiff.mp hc)
          simp only [h, hnot, ↓reduceIte, mul_zero]
      · simp [hx1]
    dsimp [Q2]; simp_rw [hinner]
    have hsplit : (∑ x : Fin K, if 1 ≤ x.val then p x * aExt (max 1 (k.val + 1 - x.val)) else 0) =
        (∑ x : Fin K, if k.val + 1 ≤ x.val then p x * aExt 1 else 0) +
        (∑ x : Fin K, if 1 ≤ x.val ∧ x.val ≤ k.val then p x * aExt (k.val + 1 - x.val) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h1 : 1 ≤ x.val
      · by_cases h2 : k.val + 1 ≤ x.val
        · have hmax : max 1 (k.val + 1 - x.val) = 1 := by omega
          have hnot : ¬ (x.val ≤ k.val) := by omega
          simp only [h1, h2, hnot, and_false, ↓reduceIte, hmax, add_zero]
        · have hle : x.val ≤ k.val := by omega
          have hmax : max 1 (k.val + 1 - x.val) = k.val + 1 - x.val := by omega
          simp only [h1, h2, hle, hmax, and_self, ↓reduceIte, zero_add]
      · have hnot2 : ¬ (k.val + 1 ≤ x.val) := by omega
        simp only [h1, hnot2, false_and, ↓reduceIte, add_zero]
    rw [hsplit]
    have hpart1 : (∑ x : Fin K, if k.val + 1 ≤ x.val then p x * aExt 1 else 0) =
        aExt 1 * aExt (k.val + 1) := by
      rw [← hsum_ge (k.val + 1), Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    have hpart2 : (∑ x : Fin K,
          if 1 ≤ x.val ∧ x.val ≤ k.val then p x * aExt (k.val + 1 - x.val) else 0) = Sk := by
      have hp_ext : ∀ x : Fin K, p x = aExt x.val - aExt (x.val + 1) := fun x => by
        dsimp [p, tailToPmfK, aExt]; simp [x.isLt]
      simp_rw [hp_ext]
      rw [Fin.sum_univ_eq_sum_range (fun i =>
        if 1 ≤ i ∧ i ≤ k.val then (aExt i - aExt (i + 1)) * aExt (k.val + 1 - i) else 0) K,
        ← Finset.sum_filter]
      have hfilt : (Finset.range K).filter (fun i => 1 ≤ i ∧ i ≤ k.val) =
          Finset.Ico 1 (k.val + 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hfilt]
    rw [hpart1, hpart2]
  -- Pointwise disjoint lower bound on the indicator `1_{k + 1 ≤ ∑ (c i).val}`:
  -- indicator `≥ ∑_{i} 1_{supp = {i}, c i ≥ k+1} + ∑_{i < j} 1_{supp = {i, j}, c i + c j ≥ k+1}`.
  let ind1 : Fin d → (Fin d → Fin K) → ℝ := fun i c =>
    if (∀ l : Fin d, l ≠ i → c l = z0) ∧ k.val + 1 ≤ (c i).val then 1 else 0
  let ind2 : Fin d → Fin d → (Fin d → Fin K) → ℝ := fun i j c =>
    if i < j ∧ (∀ l : Fin d, l ≠ i → l ≠ j → c l = z0) ∧
      1 ≤ (c i).val ∧ 1 ≤ (c j).val ∧ k.val + 1 ≤ (c i).val + (c j).val then 1 else 0
  have hpt : ∀ c : Fin d → Fin K,
      (∑ i : Fin d, ind1 i c) + (∑ i : Fin d, ∑ j : Fin d, ind2 i j c) ≤
        if k.val ≤ (gwMergeKD d K hK c).val then 1 else 0 := by
    intro c
    simp only [gwMergeKD_ge_iff d K hK c k.val hk1 (by omega)]
    let supp : Finset (Fin d) := Finset.univ.filter (fun l => c l ≠ z0)
    have hsum1 : ∀ i : Fin d, ind1 i c = if supp = {i} ∧ k.val + 1 ≤ (c i).val then 1 else 0 := by
      intro i; dsimp [ind1, supp]
      have hiff : (∀ l : Fin d, l ≠ i → c l = z0) ∧ k.val + 1 ≤ (c i).val ↔
          Finset.univ.filter (fun l => c l ≠ z0) = {i} ∧ k.val + 1 ≤ (c i).val := by
        constructor
        · rintro ⟨hall, hci⟩
          refine ⟨?_, hci⟩
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hne; by_contra hli; exact hne (hall l hli)
          · rintro rfl; intro hz; rw [hz] at hci; dsimp [z0] at hci; omega
        · rintro ⟨heq, hci⟩
          refine ⟨fun l hli => ?_, hci⟩
          by_contra hne
          have hmem : l ∈ Finset.univ.filter (fun m => c m ≠ z0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ l, hne⟩
          rw [heq, Finset.mem_singleton] at hmem
          exact hli hmem
      exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
    have hsum2 : ∀ i j : Fin d, ind2 i j c =
        if i < j ∧ supp = {i, j} ∧ k.val + 1 ≤ (c i).val + (c j).val then 1 else 0 := by
      intro i j; dsimp [ind2, supp]
      have hiff : (i < j ∧ (∀ l : Fin d, l ≠ i → l ≠ j → c l = z0) ∧
            1 ≤ (c i).val ∧ 1 ≤ (c j).val ∧ k.val + 1 ≤ (c i).val + (c j).val) ↔
          (i < j ∧ Finset.univ.filter (fun l => c l ≠ z0) = {i, j} ∧
            k.val + 1 ≤ (c i).val + (c j).val) := by
        constructor
        · rintro ⟨hij, hall, hci, hcj, hsum⟩
          refine ⟨hij, ?_, hsum⟩
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro hne; by_contra hnot; push Not at hnot; exact hne (hall l hnot.1 hnot.2)
          · rintro (rfl | rfl)
            · intro hz; simp only [hz, z0] at hci; omega
            · intro hz; simp only [hz, z0] at hcj; omega
        · rintro ⟨hij, heq, hsum⟩
          have hi_ne : c i ≠ z0 := by
            have hmem : i ∈ ({i, j} : Finset (Fin d)) := by simp
            rw [← heq] at hmem; exact (Finset.mem_filter.mp hmem).2
          have hj_ne : c j ≠ z0 := by
            have hmem : j ∈ ({i, j} : Finset (Fin d)) := by simp
            rw [← heq] at hmem; exact (Finset.mem_filter.mp hmem).2
          refine ⟨hij, fun l hli hlj => ?_, ?_, ?_, hsum⟩
          · by_contra hne
            have hmem : l ∈ Finset.univ.filter (fun m => c m ≠ z0) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ l, hne⟩
            rw [heq, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl <;> contradiction
          · by_contra h0; exact hi_ne (Fin.ext (by dsimp [z0]; omega))
          · by_contra h0; exact hj_ne (Fin.ext (by dsimp [z0]; omega))
      exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
    simp_rw [hsum1, hsum2]
    rcases eq_or_ne supp.card 1 with hcard1 | hcard1
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard1
      have h2zero : (∑ i : Fin d, ∑ j : Fin d,
          if i < j ∧ supp = {i, j} ∧ k.val + 1 ≤ (c i).val + (c j).val then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          split_ifs with h
          · exfalso
            have hc2 : ({i, j} : Finset (Fin d)).card = 2 := Finset.card_pair (ne_of_lt h.1)
            rw [← h.2.1, hcard1] at hc2; omega
          · rfl
      rw [h2zero, add_zero]
      rw [Finset.sum_eq_single i₀]
      · by_cases hci : k.val + 1 ≤ (c i₀).val
        · have hsum_ge_i : (c i₀).val ≤ ∑ l : Fin d, (c l).val :=
            Finset.single_le_sum (f := fun l => (c l).val)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
          simp [hi₀, hci, show k.val + 1 ≤ ∑ l : Fin d, (c l).val by omega]
        · simp [hi₀, hci]; split_ifs <;> norm_num
      · intro i _ hne
        have hneq : supp ≠ {i} := by
          rw [hi₀]; intro heq
          have : i₀ ∈ ({i} : Finset (Fin d)) := heq ▸ Finset.mem_singleton_self i₀
          exact hne (Finset.mem_singleton.mp this).symm
        simp [hneq]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have h1zero : (∑ i : Fin d, if supp = {i} ∧ k.val + 1 ≤ (c i).val then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          split_ifs with h
          · exfalso; exact hcard1 (by rw [h.1]; simp)
          · rfl
      rw [h1zero, zero_add]
      rcases eq_or_ne supp.card 2 with hcard2 | hcard2
      · obtain ⟨a₀, b₀, hab, hsupp2⟩ := Finset.card_eq_two.mp hcard2
        wlog hlt : a₀ < b₀ generalizing a₀ b₀
        · have hgt : b₀ < a₀ := lt_of_le_of_ne (not_lt.mp hlt) hab.symm
          exact this b₀ a₀ hab.symm (by rw [hsupp2, Finset.pair_comm]) hgt
        have huniq : ∀ i j : Fin d, i < j → supp = {i, j} → i = a₀ ∧ j = b₀ := by
          intro i j hij heq
          rw [hsupp2] at heq
          have hi : i = a₀ ∨ i = b₀ := by
            have : i ∈ ({a₀, b₀} : Finset (Fin d)) := heq ▸ by simp
            simpa using this
          have hj : j = a₀ ∨ j = b₀ := by
            have : j ∈ ({a₀, b₀} : Finset (Fin d)) := heq ▸ by simp
            simpa using this
          rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | omega
        rw [Finset.sum_eq_single a₀]
        · rw [Finset.sum_eq_single b₀]
          · by_cases hsum : k.val + 1 ≤ (c a₀).val + (c b₀).val
            · have hsub : ({a₀, b₀} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
              have hle_sum : (c a₀).val + (c b₀).val ≤ ∑ l : Fin d, (c l).val := by
                have := Finset.sum_le_sum_of_subset (f := fun l => (c l).val) hsub
                rwa [Finset.sum_pair (ne_of_lt hlt)] at this
              simp [hlt, hsupp2, hsum, show k.val + 1 ≤ ∑ l : Fin d, (c l).val by omega]
            · simp [hlt, hsupp2, hsum]; split_ifs <;> norm_num
          · intro j _ hjb
            split_ifs with h
            · exact absurd (huniq a₀ j h.1 h.2.1).2 hjb
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hia
          refine Finset.sum_eq_zero fun j _ => ?_
          split_ifs with h
          · exact absurd (huniq i j h.1 h.2.1).1 hia
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      · have h2zero : (∑ i : Fin d, ∑ j : Fin d,
            if i < j ∧ supp = {i, j} ∧ k.val + 1 ≤ (c i).val + (c j).val then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
            split_ifs with h
            · exfalso; exact hcard2 (by rw [h.2.1, Finset.card_pair (ne_of_lt h.1)])
            · rfl
        rw [h2zero]; split_ifs <;> norm_num
  -- Evaluate the exact expectation of `ind1` and `ind2` under `∏ p (c l)`!
  have hexp1 : ∀ i₀ : Fin d,
      (∑ c : Fin d → Fin K, (∏ l : Fin d, p (c l)) * ind1 i₀ c) =
        (1 - aExt 1) ^ (d - 1) * aExt (k.val + 1) := by
    intro i₀
    have hprod_eq : ∀ c : Fin d → Fin K,
        (∏ l : Fin d, p (c l)) * ind1 i₀ c =
          ∏ l : Fin d, if l = i₀ then (if k.val + 1 ≤ (c l).val then p (c l) else 0)
            else (if c l = z0 then p (c l) else 0) := by
      intro c; dsimp [ind1]
      by_cases h : (∀ l : Fin d, l ≠ i₀ → c l = z0) ∧ k.val + 1 ≤ (c i₀).val
      · rw [ite_eq_left_iff.mpr fun hn => absurd h hn, mul_one]
        refine Finset.prod_congr rfl fun l _ => ?_
        by_cases hli : l = i₀
        · subst hli; simp [h.2]
        · simp [hli, h.1 l hli]
      · rw [ite_eq_right_iff.mpr fun hp => absurd hp h, mul_zero]
        by_cases hci : k.val + 1 ≤ (c i₀).val
        · have hex : ∃ l : Fin d, l ≠ i₀ ∧ c l ≠ z0 := by
            by_contra hall; push Not at hall; exact h ⟨hall, hci⟩
          obtain ⟨l₀, hl₀_ne, hl₀_z⟩ := hex
          exact (Finset.prod_eq_zero (Finset.mem_univ l₀) (by simp [hl₀_ne, hl₀_z])).symm
        · exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hci])).symm
    simp_rw [hprod_eq]
    rw [← Fintype.prod_sum (fun l x => if l = i₀ then (if k.val + 1 ≤ x.val then p x else 0)
      else (if x = z0 then p x else 0))]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    have hself : (∑ x : Fin K, if i₀ = i₀ then (if k.val + 1 ≤ x.val then p x else 0)
        else (if x = z0 then p x else 0)) = aExt (k.val + 1) := by
      simp only [↓reduceIte, hsum_ge]
    have hrest : (∏ l ∈ Finset.univ.erase i₀,
        ∑ x : Fin K, if l = i₀ then (if k.val + 1 ≤ x.val then p x else 0)
          else (if x = z0 then p x else 0)) = (1 - aExt 1) ^ (d - 1) := by
      have hterm : ∀ l ∈ Finset.univ.erase i₀,
          (∑ x : Fin K, if l = i₀ then (if k.val + 1 ≤ x.val then p x else 0)
            else (if x = z0 then p x else 0)) = 1 - aExt 1 := fun l hl => by
        have hne : l ≠ i₀ := (Finset.mem_erase.mp hl).1
        simp only [hne, ↓reduceIte]
        rw [Finset.sum_ite_eq']
        simp [hp0, ha1_eq]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [hself, hrest, mul_comm]
  have hexp2 : ∀ i₀ j₀ : Fin d, i₀ < j₀ →
      (∑ c : Fin d → Fin K, (∏ l : Fin d, p (c l)) * ind2 i₀ j₀ c) =
        (1 - aExt 1) ^ (d - 2) * Q2 := by
    intro i₀ j₀ hij
    have hne : i₀ ≠ j₀ := ne_of_lt hij
    -- Factor out coordinates `i₀` and `j₀` via `∑ x, ∑ y` over the two coordinates!
    have hsplit_c : ∀ c : Fin d → Fin K,
        (∏ l : Fin d, p (c l)) * ind2 i₀ j₀ c =
          (if 1 ≤ (c i₀).val ∧ 1 ≤ (c j₀).val ∧ k.val + 1 ≤ (c i₀).val + (c j₀).val then
            p (c i₀) * p (c j₀) else 0) *
          (∏ l ∈ (Finset.univ.erase i₀).erase j₀, if c l = z0 then p (c l) else 0) := by
      intro c
      have hprod_split : (∏ l : Fin d, p (c l)) =
          (p (c i₀) * p (c j₀)) * ∏ l ∈ (Finset.univ.erase i₀).erase j₀, p (c l) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₀⟩)]
        ring
      dsimp [ind2]
      by_cases hall : ∀ l : Fin d, l ≠ i₀ → l ≠ j₀ → c l = z0
      · have hprod_z : (∏ l ∈ (Finset.univ.erase i₀).erase j₀, if c l = z0 then p (c l) else 0) =
            ∏ l ∈ (Finset.univ.erase i₀).erase j₀, p (c l) :=
          Finset.prod_congr rfl fun l hl => by
            have h1 := (Finset.mem_erase.mp hl).1
            have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
            simp [hall l h2 h1]
        rw [hprod_z, hprod_split]
        by_cases hcond : 1 ≤ (c i₀).val ∧ 1 ≤ (c j₀).val ∧ k.val + 1 ≤ (c i₀).val + (c j₀).val
        · rw [ite_eq_left_iff.mpr fun hn => absurd ⟨hij, hall, hcond⟩ hn,
            ite_eq_left_iff.mpr fun hn => absurd hcond hn, mul_one]
        · have hnot : ¬ (i₀ < j₀ ∧ (∀ l : Fin d, l ≠ i₀ → l ≠ j₀ → c l = z0) ∧
              1 ≤ (c i₀).val ∧ 1 ≤ (c j₀).val ∧ k.val + 1 ≤ (c i₀).val + (c j₀).val) :=
            fun hc => hcond hc.2.2
          rw [ite_eq_right_iff.mpr fun hp => absurd hp hnot,
            ite_eq_right_iff.mpr fun hp => absurd hp hcond, mul_zero, zero_mul]
      · have hnot : ¬ (i₀ < j₀ ∧ (∀ l : Fin d, l ≠ i₀ → l ≠ j₀ → c l = z0) ∧
            1 ≤ (c i₀).val ∧ 1 ≤ (c j₀).val ∧ k.val + 1 ≤ (c i₀).val + (c j₀).val) :=
          fun hc => hall hc.2.1
        simp only [hnot, ↓reduceIte, mul_zero]
        have hex : ∃ l : Fin d, l ≠ i₀ ∧ l ≠ j₀ ∧ c l ≠ z0 := by
          by_contra hnone; push Not at hnone; exact hall hnone
        obtain ⟨l₀, hl1, hl2, hlz⟩ := hex
        have hmem : l₀ ∈ (Finset.univ.erase i₀).erase j₀ :=
          Finset.mem_erase.mpr ⟨hl2, Finset.mem_erase.mpr ⟨hl1, Finset.mem_univ l₀⟩⟩
        rw [Finset.prod_eq_zero hmem (by simp [hlz]), mul_zero]
    simp_rw [hsplit_c]
    -- Group sum over `c : Fin d → Fin K` by `(x, y) = (c i₀, c j₀)`!
    let Srest : Finset (Fin d) := (Finset.univ.erase i₀).erase j₀
    have hcard_rest : Srest.card = d - 2 := by
      dsimp [Srest]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₀⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      omega
    have hsum_eq : (∑ c : Fin d → Fin K,
          (if 1 ≤ (c i₀).val ∧ 1 ≤ (c j₀).val ∧ k.val + 1 ≤ (c i₀).val + (c j₀).val then
            p (c i₀) * p (c j₀) else 0) *
          (∏ l ∈ Srest, if c l = z0 then p (c l) else 0)) =
        ∑ x : Fin K, ∑ y : Fin K,
          (if 1 ≤ x.val ∧ 1 ≤ y.val ∧ k.val + 1 ≤ x.val + y.val then p x * p y else 0) *
          (∑ c : Fin d → Fin K,
            if c i₀ = x ∧ c j₀ = y then ∏ l ∈ Srest, if c l = z0 then p (c l) else 0 else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hcomm2 : (∑ x : Fin K, ∑ c : Fin d → Fin K, ∑ y : Fin K,
            (if 1 ≤ x.val ∧ 1 ≤ y.val ∧ k.val + 1 ≤ x.val + y.val then p x * p y else 0) *
              (if c i₀ = x ∧ c j₀ = y then ∏ l ∈ Srest, if c l = z0 then p (c l) else 0 else 0)) =
          ∑ c : Fin d → Fin K, ∑ x : Fin K, ∑ y : Fin K,
            (if 1 ≤ x.val ∧ 1 ≤ y.val ∧ k.val + 1 ≤ x.val + y.val then p x * p y else 0) *
              (if c i₀ = x ∧ c j₀ = y then ∏ l ∈ Srest, if c l = z0 then p (c l) else 0 else 0) :=
        Finset.sum_comm
      rw [← Finset.sum_comm]
      have hinner_comm : ∀ x : Fin K,
          (∑ y : Fin K, ∑ c : Fin d → Fin K,
            (if 1 ≤ x.val ∧ 1 ≤ y.val ∧ k.val + 1 ≤ x.val + y.val then p x * p y else 0) *
              (if c i₀ = x ∧ c j₀ = y then ∏ l ∈ Srest, if c l = z0 then p (c l) else 0 else 0)) =
          ∑ c : Fin d → Fin K, ∑ y : Fin K,
            (if 1 ≤ x.val ∧ 1 ≤ y.val ∧ k.val + 1 ≤ x.val + y.val then p x * p y else 0) *
              (if c i₀ = x ∧ c j₀ = y then ∏ l ∈ Srest, if c l = z0 then p (c l) else 0 else 0) :=
        fun _ => Finset.sum_comm
      simp_rw [hinner_comm]
      rw [hcomm2]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single (c i₀)]
      · rw [Finset.sum_eq_single (c j₀)]
        · simp
        · intro y _ hy; simp [Ne.symm hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx
        exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hinner_z : ∀ x y : Fin K,
        (∑ c : Fin d → Fin K,
          if c i₀ = x ∧ c j₀ = y then ∏ l ∈ Srest, if c l = z0 then p (c l) else 0 else 0) =
        (1 - aExt 1) ^ (d - 2) := by
      intro x y
      let c₀ : Fin d → Fin K := fun l => if l = i₀ then x else if l = j₀ then y else z0
      rw [Finset.sum_eq_single c₀]
      · have hci₀ : c₀ i₀ = x := by simp [c₀]
        have hcj₀ : c₀ j₀ = y := by simp [c₀, hne.symm]
        simp only [hci₀, hcj₀, and_self, ↓reduceIte]
        have hterm : ∀ l ∈ Srest, (if c₀ l = z0 then p (c₀ l) else 0) = 1 - aExt 1 := fun l hl => by
          have hl2 := (Finset.mem_erase.mp hl).1
          have hl1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          have hcl : c₀ l = z0 := by simp [c₀, hl1, hl2]
          simp [hcl, hp0, ha1_eq]
        rw [Finset.prod_congr rfl hterm, Finset.prod_const, hcard_rest]
      · intro c _ hc
        split_ifs with hxy
        · have hex : ∃ l ∈ Srest, c l ≠ z0 := by
            by_contra hall; push Not at hall
            apply hc; funext l
            by_cases hl1 : l = i₀
            · subst hl1; simp [c₀, hxy.1]
            · by_cases hl2 : l = j₀
              · subst hl2; simp [c₀, hl1, hxy.2]
              · have hmem : l ∈ Srest :=
                  Finset.mem_erase.mpr ⟨hl2, Finset.mem_erase.mpr ⟨hl1, Finset.mem_univ l⟩⟩
                simp [c₀, hl1, hl2, hall l hmem]
          obtain ⟨l₀, hl₀_mem, hl₀_ne⟩ := hex
          exact Finset.prod_eq_zero hl₀_mem (by simp [hl₀_ne])
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_eq]
    simp_rw [hinner_z, ← Finset.sum_mul]
    rw [mul_comm]
  -- Combine `hpt`, `hexp1`, `hexp2`!
  have hstep_ge :
      (d : ℝ) * (1 - aExt 1) ^ (d - 1) * aExt (k.val + 1) +
        ((d : ℝ) * ((d : ℝ) - 1) / 2) * (1 - aExt 1) ^ (d - 2) * Q2 ≤
      stepTailKD d K hK a k := by
    have hsum_le :
        (∑ c : Fin d → Fin K, (∏ l : Fin d, p (c l)) *
          ((∑ i : Fin d, ind1 i c) + (∑ i : Fin d, ∑ j : Fin d, ind2 i j c))) ≤
        stepTailKD d K hK a k := by
      unfold stepTailKD
      refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hpt c)
        (Finset.prod_nonneg fun l _ => ha_pmf (c l))
    have h1 : (∑ c : Fin d → Fin K, (∏ l : Fin d, p (c l)) * (∑ i : Fin d, ind1 i c)) =
        (d : ℝ) * (1 - aExt 1) ^ (d - 1) * aExt (k.val + 1) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      simp_rw [hexp1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have h2 : (∑ c : Fin d → Fin K,
          (∏ l : Fin d, p (c l)) * (∑ i : Fin d, ∑ j : Fin d, ind2 i j c)) =
        ((d : ℝ) * ((d : ℝ) - 1) / 2) * (1 - aExt 1) ^ (d - 2) * Q2 := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      have hinner : ∀ i : Fin d,
          (∑ c : Fin d → Fin K, ∑ j : Fin d, (∏ l : Fin d, p (c l)) * ind2 i j c) =
          ∑ j : Fin d, (if i < j then (1 : ℝ) else 0) * ((1 - aExt 1) ^ (d - 2) * Q2) := by
        intro i; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i < j
        · simp [hij, hexp2 i j hij]
        · simp only [hij, ↓reduceIte, zero_mul]
          exact Finset.sum_eq_zero fun c _ => by simp [ind2, hij]
      simp_rw [hinner, ← Finset.sum_mul, sum_fin_lt_pairs d]; ring
    have hadd : (∑ c : Fin d → Fin K, (∏ l : Fin d, p (c l)) *
          ((∑ i : Fin d, ind1 i c) + (∑ i : Fin d, ∑ j : Fin d, ind2 i j c))) =
        (∑ c : Fin d → Fin K, (∏ l : Fin d, p (c l)) * (∑ i : Fin d, ind1 i c)) +
        (∑ c : Fin d → Fin K,
          (∏ l : Fin d, p (c l)) * (∑ i : Fin d, ∑ j : Fin d, ind2 i j c)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    linarith
  -- Apply Bernoulli to `(1 - aExt 1)^(d - 1)` and `(1 - aExt 1)^(d - 2)`!
  have hb1 : 1 - ((d : ℝ) - 1) * aExt 1 ≤ (1 - aExt 1) ^ (d - 1) := by
    have := bernoulli_ge ha1_nn ha1_le1 (d - 1)
    rwa [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at this
  have hb2 : 1 - ((d : ℝ) - 2) * aExt 1 ≤ (1 - aExt 1) ^ (d - 2) := by
    have := bernoulli_ge ha1_nn ha1_le1 (d - 2)
    rwa [Nat.cast_sub hd, Nat.cast_ofNat] at this
  have hd_pos : (0 : ℝ) ≤ (d : ℝ) := by positivity
  have hd1_nn : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd2_nn : (0 : ℝ) ≤ (d : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have ha_k1_nn : 0 ≤ aExt (k.val + 1) := by
    dsimp [aExt]; split_ifs
    · exact ha_nn _
    · exact le_rfl
  have ht1 : (d : ℝ) * (1 - ((d : ℝ) - 1) * aExt 1) * aExt (k.val + 1) ≤
      (d : ℝ) * (1 - aExt 1) ^ (d - 1) * aExt (k.val + 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb1 hd_pos) ha_k1_nn
  have ht2 : ((d : ℝ) * ((d : ℝ) - 1) / 2) * (1 - ((d : ℝ) - 2) * aExt 1) * Q2 ≤
      ((d : ℝ) * ((d : ℝ) - 1) / 2) * (1 - aExt 1) ^ (d - 2) * Q2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb2 (by positivity)) hQ2_nn
  have hcub : ((d : ℝ) * ((d : ℝ) - 1) / 2) * ((d : ℝ) - 2) * aExt 1 * Q2 ≤
      (d : ℝ) ^ 3 * aExt 1 ^ 3 := by
    have hcoef : ((d : ℝ) * ((d : ℝ) - 1) / 2) * ((d : ℝ) - 2) ≤ (d : ℝ) ^ 3 := by
      nlinarith [sq_nonneg (d : ℝ)]
    have hq : aExt 1 * Q2 ≤ aExt 1 ^ 3 := by
      calc aExt 1 * Q2 ≤ aExt 1 * aExt 1 ^ 2 := mul_le_mul_of_nonneg_left hQ2_le ha1_nn
        _ = aExt 1 ^ 3 := by ring
    have hrew : ((d : ℝ) * ((d : ℝ) - 1) / 2) * ((d : ℝ) - 2) * aExt 1 * Q2 =
        (((d : ℝ) * ((d : ℝ) - 1) / 2) * ((d : ℝ) - 2)) * (aExt 1 * Q2) := by ring
    rw [hrew]
    exact mul_le_mul hcoef hq (mul_nonneg ha1_nn hQ2_nn) (by positivity)
  rw [hQ2_eq] at hstep_ge ht2 hcub
  linarith only [hstep_ge, ht1, ht2, hcub,
    show (d : ℝ) * (1 - ((d : ℝ) - 1) * aExt 1) * aExt (k.val + 1) +
        ((d : ℝ) * ((d : ℝ) - 1) / 2) * (1 - ((d : ℝ) - 2) * aExt 1) *
          (aExt 1 * aExt (k.val + 1) + Sk) =
      (d : ℝ) * aExt (k.val + 1) -
        ((d : ℝ) * ((d : ℝ) - 1) / 2) * (aExt 1 * aExt (k.val + 1) - Sk) -
        ((d : ℝ) * ((d : ℝ) - 1) / 2) * ((d : ℝ) - 2) * aExt 1 *
          (aExt 1 * aExt (k.val + 1) + Sk) by ring]

/-! ### Part II: Sharp `u_lo` Bessel Subsolution for Every `d ≥ 2` -/

private lemma integral_range_step' (f : ℝ → ℝ) (hf : Continuous f) (h : ℝ) (k : ℕ) :
    (∫ u in (0 : ℝ)..((k : ℝ) * h), f u) =
      ∑ i ∈ Finset.range k, ∫ u in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), f u := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm

private lemma cuspH_riemann_err' {m t₀ M1 M2 h : ℝ}
    (hM1_nn : 0 ≤ M1) (hM2_nn : 0 ≤ M2) (hh_pos : 0 < h)
    (hH_abs : ∀ t ∈ Set.Icc (0 : ℝ) t₀, |cuspH m t| ≤ 1)
    (hM1 : ∀ t ∈ Set.Icc (0 : ℝ) t₀, ‖-cuspIntegrand m t‖ ≤ M1)
    (hH_lip : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) t₀ → b ∈ Set.Icc (0 : ℝ) t₀ →
      |cuspH m b - cuspH m a| ≤ M1 * |b - a|)
    (hH'_lip : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) t₀ → b ∈ Set.Icc (0 : ℝ) t₀ →
      |(-cuspIntegrand m b) - (-cuspIntegrand m a)| ≤ M2 * |b - a|)
    (k : ℕ) (hth_le : ((k + 1 : ℕ) : ℝ) * h ≤ t₀) :
    |(∑ i ∈ Finset.Ico 1 (k + 1),
        (cuspH m ((i : ℝ) * h) - cuspH m (((i + 1 : ℕ) : ℝ) * h)) *
          cuspH m (((k + 1 - i : ℕ) : ℝ) * h)) -
      ∫ s in (0 : ℝ)..((k : ℝ) * h), (-(-cuspIntegrand m s)) * cuspH m ((k : ℝ) * h - s)| ≤
      t₀ * (M2 + M1 ^ 2) * h := by
  let H : ℝ → ℝ := cuspH m
  let H' : ℝ → ℝ := fun t => -cuspIntegrand m t
  have hH_cont : Continuous H := continuous_cuspH m
  have hH'_cont : Continuous H' := (continuous_cuspIntegrand_u m).neg
  set t : ℝ := (k : ℝ) * h
  have hth_eq : ((k + 1 : ℕ) : ℝ) * h = t + h := by dsimp [t]; push_cast; ring
  have ht_le : t ≤ t₀ := by linarith [hth_eq, hth_le, hh_pos]
  have hR_reindex :
      (∑ i ∈ Finset.Ico 1 (k + 1),
        (H ((i : ℝ) * h) - H (((i + 1 : ℕ) : ℝ) * h)) * H (((k + 1 - i : ℕ) : ℝ) * h)) =
      ∑ j ∈ Finset.range k,
        (H (((j + 1 : ℕ) : ℝ) * h) - H (((j + 2 : ℕ) : ℝ) * h)) *
          H (((k - j : ℕ) : ℝ) * h) := by
    refine Finset.sum_nbij' (fun i => i - 1) (fun j => j + 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
    · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
    · intro i hi; simp only [Finset.mem_Ico] at hi; omega
    · intro j _; omega
    · intro i hi
      simp only [Finset.mem_Ico] at hi
      have h1 : i - 1 + 1 = i := by omega
      have h2 : i - 1 + 2 = i + 1 := by omega
      have h3 : k - (i - 1) = k + 1 - i := by omega
      rw [h1, h2, h3]
  have hI_split : (∫ s in (0 : ℝ)..t, (-H' s) * H (t - s)) =
      ∑ j ∈ Finset.range k,
        ∫ s in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), (-H' s) * H (t - s) := by
    dsimp [t]
    exact integral_range_step' (fun s => (-H' s) * H ((k : ℝ) * h - s))
      (hH'_cont.neg.mul (hH_cont.comp (continuous_const.sub continuous_id))) h k
  change |(∑ i ∈ Finset.Ico 1 (k + 1),
      (H ((i : ℝ) * h) - H (((i + 1 : ℕ) : ℝ) * h)) * H (((k + 1 - i : ℕ) : ℝ) * h)) -
    ∫ s in (0 : ℝ)..t, (-H' s) * H (t - s)| ≤ _
  rw [hR_reindex, hI_split, ← Finset.sum_sub_distrib]
  have hterm_le : ∀ j ∈ Finset.range k,
      |(H (((j + 1 : ℕ) : ℝ) * h) - H (((j + 2 : ℕ) : ℝ) * h)) *
          H (((k - j : ℕ) : ℝ) * h) -
        ∫ s in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), (-H' s) * H (t - s)| ≤
      (M2 + M1 ^ 2) * h ^ 2 := by
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    set a_j : ℝ := (j : ℝ) * h
    set b_j : ℝ := ((j + 1 : ℕ) : ℝ) * h
    have hbj_eq : b_j = a_j + h := by dsimp [a_j, b_j]; push_cast; ring
    have hshift_eq : (((j + 2 : ℕ) : ℝ) * h) = b_j + h := by dsimp [b_j]; push_cast; ring
    have hdiff_int : H b_j - H (b_j + h) = ∫ s in a_j..b_j, (-H' (s + h)) := by
      have hftc : H (b_j + h) - H b_j = ∫ s in b_j..(b_j + h), H' s :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hasDerivAt_cuspH_t m s) (hH'_cont.intervalIntegrable b_j (b_j + h))).symm
      have hcomp :=
        intervalIntegral.integral_comp_add_right (fun s => -H' s) h (a := a_j) (b := b_j)
      rw [← hbj_eq] at hcomp
      rw [hcomp, intervalIntegral.integral_neg]; linarith
    have hrew_prod : (H b_j - H (b_j + h)) * H (((k - j : ℕ) : ℝ) * h) =
        ∫ s in a_j..b_j, (-H' (s + h)) * H (((k - j : ℕ) : ℝ) * h) := by
      rw [hdiff_int, intervalIntegral.integral_mul_const]
    have hkc_eq : ((k - j : ℕ) : ℝ) * h = t - a_j := by
      dsimp [t, a_j]
      have hcast : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := Nat.cast_sub (le_of_lt hjk)
      rw [hcast]; ring
    rw [hshift_eq, hrew_prod, hkc_eq]
    have hc1 : Continuous (fun s => (-H' (s + h)) * H (t - a_j)) :=
      (hH'_cont.comp (continuous_id.add continuous_const)).neg.mul continuous_const
    have hc2 : Continuous (fun s => (-H' s) * H (t - s)) :=
      hH'_cont.neg.mul (hH_cont.comp (continuous_const.sub continuous_id))
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable a_j b_j)
        (hc2.intervalIntegrable a_j b_j)]
    have hnorm : ‖∫ s in a_j..b_j, ((-H' (s + h)) * H (t - a_j) - (-H' s) * H (t - s))‖ ≤
        ((M2 + M1 ^ 2) * h) * |b_j - a_j| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      have hs' : s ∈ Set.Icc a_j b_j := by
        rw [← Set.uIcc_of_le (by linarith [hbj_eq] : a_j ≤ b_j)]
        exact Set.uIoc_subset_uIcc hs
      have haj_nn : 0 ≤ a_j := by dsimp [a_j]; positivity
      have hbj_le_t : b_j ≤ t := by
        dsimp [b_j, t]
        have : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
        exact mul_le_mul_of_nonneg_right this hh_pos.le
      have hs_mem : s ∈ Set.Icc (0 : ℝ) t₀ :=
        ⟨le_trans haj_nn hs'.1, le_trans hs'.2 (le_trans hbj_le_t ht_le)⟩
      have hsh_mem : s + h ∈ Set.Icc (0 : ℝ) t₀ :=
        ⟨by linarith [hs_mem.1, hh_pos], by linarith [hs'.2, hbj_le_t, hth_eq, hth_le]⟩
      have hta_mem : t - a_j ∈ Set.Icc (0 : ℝ) t₀ :=
        ⟨by linarith [hbj_eq, hbj_le_t], by linarith [ht_le]⟩
      have hts_mem : t - s ∈ Set.Icc (0 : ℝ) t₀ :=
        ⟨by linarith [hs'.2, hbj_le_t], by linarith [hs_mem.1, ht_le]⟩
      have hsplit : (-H' (s + h)) * H (t - a_j) - (-H' s) * H (t - s) =
          (-(H' (s + h) - H' s)) * H (t - a_j) + (-H' s) * (H (t - a_j) - H (t - s)) := by ring
      rw [Real.norm_eq_abs, hsplit]
      have hd1 := hH'_lip s (s + h) hs_mem hsh_mem
      rw [show (s + h) - s = h by ring, abs_of_pos hh_pos] at hd1
      have hd2 := hH_lip (t - s) (t - a_j) hts_mem hta_mem
      have hdist : |(t - a_j) - (t - s)| ≤ h := by
        rw [show (t - a_j) - (t - s) = s - a_j by ring, abs_of_nonneg (by linarith [hs'.1])]
        linarith [hs'.2, hbj_eq]
      have hd2' : |H (t - a_j) - H (t - s)| ≤ M1 * h :=
        hd2.trans (mul_le_mul_of_nonneg_left hdist hM1_nn)
      have hbH : |H (t - a_j)| ≤ 1 := hH_abs _ hta_mem
      have hbH' : |H' s| ≤ M1 := by simpa [H', Real.norm_eq_abs] using hM1 s hs_mem
      calc |(-(H' (s + h) - H' s)) * H (t - a_j) + (-H' s) * (H (t - a_j) - H (t - s))|
          ≤ |(-(H' (s + h) - H' s)) * H (t - a_j)| +
              |(-H' s) * (H (t - a_j) - H (t - s))| := abs_add_le _ _
        _ = |H' (s + h) - H' s| * |H (t - a_j)| +
              |H' s| * |H (t - a_j) - H (t - s)| := by rw [abs_mul, abs_mul, abs_neg, abs_neg]
        _ ≤ (M2 * h) * 1 + M1 * (M1 * h) := by
            have p1 := mul_le_mul hd1 hbH (abs_nonneg _) (mul_nonneg hM2_nn hh_pos.le)
            have p2 := mul_le_mul hbH' hd2' (abs_nonneg _) hM1_nn
            linarith
        _ = (M2 + M1 ^ 2) * h := by ring
    rw [Real.norm_eq_abs, show b_j - a_j = h by linarith [hbj_eq], abs_of_pos hh_pos] at hnorm
    linarith
  calc |∑ j ∈ Finset.range k,
          ((H (((j + 1 : ℕ) : ℝ) * h) - H (((j + 2 : ℕ) : ℝ) * h)) *
              H (((k - j : ℕ) : ℝ) * h) -
            ∫ s in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), (-H' s) * H (t - s))|
      ≤ ∑ j ∈ Finset.range k,
          |(H (((j + 1 : ℕ) : ℝ) * h) - H (((j + 2 : ℕ) : ℝ) * h)) *
              H (((k - j : ℕ) : ℝ) * h) -
            ∫ s in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), (-H' s) * H (t - s)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range k, (M2 + M1 ^ 2) * h ^ 2 := Finset.sum_le_sum hterm_le
    _ = ((k : ℝ) * h) * ((M2 + M1 ^ 2) * h) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ t₀ * ((M2 + M1 ^ 2) * h) := mul_le_mul_of_nonneg_right ht_le (by positivity)
    _ = t₀ * (M2 + M1 ^ 2) * h := by ring

set_option maxHeartbeats 800000 in
-- Combines exact d-ary 2-event lower bound, Riemann-sum comparison, and Volterra drift estimates.
/-- **All-`d` Quantitative Bessel `u_lo` Subsolution (`d ≥ 2`):**
At `C_d = 2 * d / (d - 1)`, `p = (1 - 1 / d) - (1 + η) * t₀ / (d * K)`,
`u_lo k = C_d * h * lam * cuspH m (k * h)`, every sufficiently large `K ≥ K₀` satisfies
`u_lo k ≤ stepTailKD d K a_lo k` for all `1 ≤ k < K` with `u_lo 1 ≥ (t₀ * m / 2) / K`. -/
theorem exists_gwKD_uLo_subsolution {d : ℕ} (hd : 2 ≤ d) {m t₀ η : ℝ}
    (hm0 : 0 < m) (hm1 : m < 1) (ht0 : 0 < t₀) (hη : 0 < η)
    (hH_zero : cuspH m t₀ = 0)
    (hInt_pos : ∀ t ∈ Set.Icc (0 : ℝ) t₀, 0 < cuspIntegrand m t) :
    ∃ (K₀ : ℕ) (hK₀ : 2 ≤ K₀), ∀ (K : ℕ) (hK : K₀ ≤ K),
      let hK2 : 2 ≤ K := le_trans hK₀ hK
      let h : ℝ := t₀ / (K : ℝ)
      let Cd : ℝ := 2 * (d : ℝ) / ((d : ℝ) - 1)
      let p : ℝ := (1 - 1 / (d : ℝ)) - (1 + η) * t₀ / ((d : ℝ) * (K : ℝ))
      let lam : ℝ := (1 + η / 2) / (1 + (1 + η) * h) ^ 2
      let u_lo : Fin K → ℝ := fun i =>
        if i.val = 0 then 1 else Cd * h * lam * cuspH m ((i.val : ℝ) * h)
      0 < p ∧ p < 1 - 1 / (d : ℝ) ∧
      u_lo ⟨0, by omega⟩ = 1 ∧
      (∀ i : Fin K, u_lo i ≤ 1) ∧
      (∀ i : Fin K,
        0 ≤ tailToPmfK K (fun j => if j.val = 0 then 1 else (1 - p) * u_lo j) i) ∧
      (∀ k : Fin K, 1 ≤ k.val →
        u_lo k ≤ stepTailKD d K hK2 (fun j => if j.val = 0 then 1 else (1 - p) * u_lo j) k) ∧
      (t₀ * m / 2) / (K : ℝ) ≤ u_lo ⟨1, by omega⟩ := by
  let H : ℝ → ℝ := cuspH m
  let H' : ℝ → ℝ := fun t => -cuspIntegrand m t
  let H'' : ℝ → ℝ := cuspVolterraDeriv 2 m
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  set Cd : ℝ := 2 * (d : ℝ) / ((d : ℝ) - 1)
  have hCd_ge2 : (2 : ℝ) ≤ Cd := by
    dsimp [Cd]; rw [le_div_iff₀ hdm1_pos]; linarith
  have hCd_le4 : Cd ≤ 4 := by
    dsimp [Cd]; rw [div_le_iff₀ hdm1_pos]; linarith
  have hCd_pos : 0 < Cd := by linarith
  have hH_cont : Continuous H := continuous_cuspH m
  have hH'_cont : Continuous H' := (continuous_cuspIntegrand_u m).neg
  have hH''_cont : Continuous H'' := continuous_cuspVolterraDeriv hm0.le hm1.le 2
  have hH_anti : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t₀ → H b ≤ H a := by
    intro a b ha hab hb
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
      (fun s _ => hasDerivAt_cuspH_t m s) (hH'_cont.intervalIntegrable a b)
    have hnp : (∫ s in a..b, H' s) ≤ 0 := by
      have hnn : 0 ≤ ∫ s in a..b, cuspIntegrand m s :=
        intervalIntegral.integral_nonneg hab fun s hs =>
          (hInt_pos s ⟨le_trans ha hs.1, le_trans hs.2 hb⟩).le
      rw [show (∫ s in a..b, H' s) = -(∫ s in a..b, cuspIntegrand m s) from
        intervalIntegral.integral_neg]
      linarith
    linarith
  have hH_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) t₀, 0 ≤ H t := fun t ht => by
    have := hH_anti t t₀ ht.1 ht.2 le_rfl; dsimp [H] at this; linarith [hH_zero]
  have hH_le_m : ∀ t ∈ Set.Icc (0 : ℝ) t₀, H t ≤ m := fun t ht => by
    have := hH_anti 0 t le_rfl ht.1 ht.2; dsimp [H] at this; linarith [cuspH_zero m]
  have hH_abs : ∀ t ∈ Set.Icc (0 : ℝ) t₀, |H t| ≤ 1 := fun t ht => by
    rw [abs_of_nonneg (hH_nonneg t ht)]; exact (hH_le_m t ht).trans hm1.le
  have hIcc_ne : (Set.Icc (0 : ℝ) t₀).Nonempty := ⟨0, le_rfl, ht0.le⟩
  obtain ⟨t_min, ht_min_mem, ht_min_isMin⟩ :=
    isCompact_Icc.exists_isMinOn hIcc_ne (continuous_cuspIntegrand_u m).continuousOn
  set c_min : ℝ := cuspIntegrand m t_min
  have hc_min_pos : 0 < c_min := hInt_pos t_min ht_min_mem
  have hc_min_le : ∀ t ∈ Set.Icc (0 : ℝ) t₀, c_min ≤ -H' t := fun t ht => by
    have h : cuspIntegrand m t_min ≤ cuspIntegrand m t := ht_min_isMin ht
    dsimp [H', c_min]; linarith
  obtain ⟨M1_raw, hM1_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) t₀) hH'_cont.continuousOn
  obtain ⟨M2_raw, hM2_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) t₀) hH''_cont.continuousOn
  set M1 : ℝ := max M1_raw 1
  set M2 : ℝ := max M2_raw 1
  have hM1_pos : 0 < M1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hM2_pos : 0 < M2 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hM1 : ∀ t ∈ Set.Icc (0 : ℝ) t₀, ‖H' t‖ ≤ M1 := fun t ht =>
    (hM1_raw t ht).trans (le_max_left _ _)
  have hM2 : ∀ t ∈ Set.Icc (0 : ℝ) t₀, ‖H'' t‖ ≤ M2 := fun t ht =>
    (hM2_raw t ht).trans (le_max_left _ _)
  have hH_lip : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) t₀ → b ∈ Set.Icc (0 : ℝ) t₀ →
      |H b - H a| ≤ M1 * |b - a| := by
    intro a b ha hb
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
      (fun s _ => hasDerivAt_cuspH_t m s) (hH'_cont.intervalIntegrable a b)
    rw [← hftc]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := b) (f := H') fun s hs => by
        have hs' := Set.uIoc_subset_uIcc hs
        exact hM1 s ⟨le_trans (le_min ha.1 hb.1) hs'.1, le_trans hs'.2 (max_le ha.2 hb.2)⟩
    rwa [Real.norm_eq_abs] at hbd
  have hH'_lip : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) t₀ → b ∈ Set.Icc (0 : ℝ) t₀ →
      |H' b - H' a| ≤ M2 * |b - a| := by
    intro a b ha hb
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
      (fun s _ => hasDerivAt_neg_cuspIntegrand_t hm0.le hm1.le s) (hH''_cont.intervalIntegrable a b)
    rw [← hftc]
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := b) (f := H'') fun s hs => by
        have hs' := Set.uIoc_subset_uIcc hs
        exact hM2 s ⟨le_trans (le_min ha.1 hb.1) hs'.1, le_trans hs'.2 (max_le ha.2 hb.2)⟩
  -- Extra cubic coefficient `(d^3 * a_1^3) / (Cd * h^2 * lam) ≤ (4 * d * (1 + η/2)^2) * h`!
  set C_err : ℝ := (1 + η) * M1 + M2 / 2 +
    (1 + η / 2) * (M1 + t₀ * (M2 + M1 ^ 2)) + 16 * (d : ℝ) * (1 + η / 2) ^ 2
  have hCerr_pos : 0 < C_err := by dsimp [C_err]; positivity
  set h_max : ℝ := min (1 / (4 * (1 + η)))
    (min (1 / (8 * (1 + η / 2)))
      (min (m / (4 * M1)) (min (1 / (8 * (1 + η))) ((η * c_min) / (4 * C_err)))))
  have hh_max_pos : 0 < h_max :=
    lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  obtain ⟨K_nat, hK_nat⟩ := exists_nat_gt (t₀ / h_max)
  set K₀ : ℕ := max 2 K_nat
  refine ⟨K₀, le_max_left 2 K_nat, fun K hK => ?_⟩
  have hK2 : 2 ≤ K := le_trans (le_max_left 2 K_nat) hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  set h : ℝ := t₀ / (K : ℝ)
  have hh_pos : 0 < h := div_pos ht0 hK_pos
  have hh_lt_max : h < h_max := by
    have hK_gt : t₀ / h_max < (K : ℝ) :=
      lt_of_lt_of_le hK_nat (by exact_mod_cast (le_trans (le_max_right 2 K_nat) hK))
    dsimp [h]; rw [div_lt_iff₀ hK_pos]
    have := (div_lt_iff₀ hh_max_pos).mp hK_gt; linarith
  have hh_eta : (1 + η) * h ≤ 1 / 4 := by
    have h1 : h ≤ 1 / (4 * (1 + η)) := hh_lt_max.le.trans (min_le_left _ _)
    have := (le_div_iff₀ (show 0 < 4 * (1 + η) by positivity)).mp h1; linarith
  have hh_lam : h * (1 + η / 2) ≤ 1 / 8 := by
    have h1 : h ≤ 1 / (8 * (1 + η / 2)) :=
      hh_lt_max.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have := (le_div_iff₀ (show 0 < 8 * (1 + η / 2) by positivity)).mp h1; linarith
  have hh_m : M1 * h ≤ m / 4 := by
    have h1 : h ≤ m / (4 * M1) :=
      hh_lt_max.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have := (le_div_iff₀ (show 0 < 4 * M1 by positivity)).mp h1; linarith
  have hh_err : C_err * h ≤ η * c_min / 4 := by
    have h1 : h ≤ η * c_min / (4 * C_err) :=
      hh_lt_max.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    have := (le_div_iff₀ (show 0 < 4 * C_err by positivity)).mp h1; linarith
  set p : ℝ := (1 - 1 / (d : ℝ)) - (1 + η) * t₀ / ((d : ℝ) * (K : ℝ))
  have h1mp_eq : 1 - p = (1 + (1 + η) * h) / (d : ℝ) := by
    dsimp [p, h]; field_simp [hd_pos.ne', hK_pos.ne']; ring
  have hp_pos : 0 < p := by
    have h1 : (1 + η) * t₀ / ((d : ℝ) * (K : ℝ)) = (1 + η) * h / (d : ℝ) := by
      dsimp [h]; ring
    have h2 : (1 + η) * h / (d : ℝ) ≤ (1 / 4 : ℝ) / (d : ℝ) :=
      div_le_div_of_nonneg_right hh_eta hd_pos.le
    have h3 : (1 / 4 : ℝ) / (d : ℝ) < 1 - 1 / (d : ℝ) := by
      rw [lt_sub_iff_add_lt, ← add_div, div_lt_one hd_pos]; linarith
    dsimp [p]; linarith
  have hp_lt : p < 1 - 1 / (d : ℝ) := by
    have : 0 < (1 + η) * t₀ / ((d : ℝ) * (K : ℝ)) := by positivity
    dsimp [p]; linarith
  set lam : ℝ := (1 + η / 2) / (1 + (1 + η) * h) ^ 2
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have hlam_le : lam ≤ 1 + η / 2 := by
    dsimp [lam]
    have h1p : 0 < (1 + η) * h := mul_pos (by linarith only [hη]) hh_pos
    have h1 : (1 : ℝ) ≤ (1 + (1 + η) * h) ^ 2 := by nlinarith only [h1p]
    rw [div_le_iff₀ (by positivity)]; nlinarith only [h1, hη]
  have hlam_ge : 1 / 2 ≤ lam := by
    dsimp [lam]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have h1p : 0 < (1 + η) * h := mul_pos (by linarith only [hη]) hh_pos
    have hsq : (1 + (1 + η) * h) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by nlinarith only [hh_eta, h1p]
    nlinarith only [hsq, hη]
  let u_lo : Fin K → ℝ := fun i =>
    if i.val = 0 then 1 else Cd * h * lam * H ((i.val : ℝ) * h)
  let a_lo : Fin K → ℝ := fun j => if j.val = 0 then 1 else (1 - p) * u_lo j
  have hu_le1 : ∀ i : Fin K, u_lo i ≤ 1 := fun i => by
    dsimp [u_lo]; split_ifs with hi0
    · exact le_rfl
    · have ht_mem : (i.val : ℝ) * h ∈ Set.Icc (0 : ℝ) t₀ := by
        refine ⟨by positivity, ?_⟩
        have : (i.val : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_of_lt i.isLt
        dsimp [h]; rw [mul_div_assoc', div_le_iff₀ hK_pos]; nlinarith
      have hH_le1 : H ((i.val : ℝ) * h) ≤ 1 := (hH_le_m _ ht_mem).trans hm1.le
      have hCdhl : Cd * h * lam ≤ 1 := by
        have h1 : h * lam ≤ 1 / 8 := (mul_le_mul_of_nonneg_left hlam_le hh_pos.le).trans hh_lam
        nlinarith [hCd_le4]
      nlinarith [hH_nonneg _ ht_mem]
  have ha_nn : ∀ i : Fin K, 0 ≤ a_lo i := fun i => by
    dsimp [a_lo, u_lo]; split_ifs with hi0
    · norm_num
    · have ht_mem : (i.val : ℝ) * h ∈ Set.Icc (0 : ℝ) t₀ := by
        refine ⟨by positivity, ?_⟩
        have : (i.val : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_of_lt i.isLt
        dsimp [h]; rw [mul_div_assoc', div_le_iff₀ hK_pos]; nlinarith
      have h1mp_nn : 0 ≤ 1 - p := by rw [h1mp_eq]; positivity
      exact mul_nonneg h1mp_nn (mul_nonneg (by positivity) (hH_nonneg _ ht_mem))
  have ha_le1 : ∀ i : Fin K, a_lo i ≤ 1 := fun i => by
    dsimp [a_lo]; split_ifs with hi0
    · exact le_rfl
    · have h1mp_le1 : 1 - p ≤ 1 := by linarith
      have hu_nn : 0 ≤ u_lo i := by
        have h1 := ha_nn i; dsimp [a_lo] at h1; simp only [hi0, ↓reduceIte] at h1
        have h1mp_pos : 0 < 1 - p := by rw [h1mp_eq]; positivity
        exact nonneg_of_mul_nonneg_right h1 h1mp_pos
      nlinarith [hu_le1 i]
  have ha_pmf : ∀ i : Fin K, 0 ≤ tailToPmfK K a_lo i := fun i => by
    unfold tailToPmfK
    by_cases hi1 : i.val + 1 < K
    · simp only [hi1, ↓reduceDIte]
      rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
      · have h0 : a_lo i = 1 := by dsimp [a_lo]; simp [hi0]
        rw [h0]; linarith [ha_le1 ⟨i.val + 1, hi1⟩]
      · dsimp [a_lo, u_lo]
        simp only [Nat.ne_of_gt hipos, ↓reduceIte]
        have h1mp_nn : 0 ≤ 1 - p := by rw [h1mp_eq]; positivity
        have hle_t : ((i.val + 1 : ℕ) : ℝ) * h ≤ t₀ := by
          have : ((i.val + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_of_lt hi1
          dsimp [h]; rw [mul_div_assoc', div_le_iff₀ hK_pos]; nlinarith only [this, ht0]
        have hanti := hH_anti ((i.val : ℝ) * h) (((i.val + 1 : ℕ) : ℝ) * h)
          (by positivity) (by push_cast; nlinarith only [hh_pos]) hle_t
        have hcoef : 0 ≤ (1 - p) * (Cd * h * lam) := by positivity
        nlinarith only [hanti, hcoef]
    · simp only [hi1, ↓reduceDIte, sub_zero]; exact ha_nn i
  refine ⟨hp_pos, hp_lt, by simp, hu_le1, ha_pmf, ?_, ?_⟩
  · -- Core step: `u_lo k ≤ stepTailKD d K hK2 a_lo k` for all `1 ≤ k < K`.
    intro k hk1
    have h2ev := stepTailKD_ge_pair_sub_cubic hd hK2 (by simp [a_lo]) ha_pmf ha_nn ha_le1 k hk1
    dsimp only at h2ev
    set aExt : ℕ → ℝ := fun j => if hj : j < K then a_lo ⟨j, hj⟩ else 0
    set Sk : ℝ := ∑ i ∈ Finset.Ico 1 (k.val + 1), (aExt i - aExt (i + 1)) * aExt (k.val + 1 - i)
    -- Express `aExt j = (1 - p) * Cd * h * lam * H (j * h)` for `1 ≤ j ≤ K` (`H (K h) = 0`)!
    have haExt_eq : ∀ j : ℕ, 1 ≤ j → j ≤ K →
        aExt j = (1 - p) * Cd * h * lam * H ((j : ℝ) * h) := by
      intro j hj1 hjK
      dsimp [aExt]
      by_cases hjlt : j < K
      · simp only [hjlt, ↓reduceDIte, a_lo, u_lo, Nat.ne_of_gt hj1, ↓reduceIte]; ring
      · have hjEq : j = K := by omega
        have hKh : (j : ℝ) * h = t₀ := by rw [hjEq]; dsimp [h]; exact mul_div_cancel₀ t₀ hK_pos.ne'
        rw [dite_eq_right_iff.mpr fun hc => absurd hc hjlt, hKh]; dsimp [H]; rw [hH_zero, mul_zero]
    set t : ℝ := (k.val : ℝ) * h
    have ht_le_t₀ : t + h ≤ t₀ := by
      have h1 : ((k.val + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast k.isLt
      have h2 : t + h = ((k.val + 1 : ℕ) : ℝ) * h := by dsimp [t]; push_cast; ring
      rw [h2]; dsimp [h]; rw [mul_div_assoc', div_le_iff₀ hK_pos]; nlinarith only [h1, ht0]
    have ht_mem : t ∈ Set.Icc (0 : ℝ) t₀ :=
      ⟨by dsimp [t]; positivity, by linarith only [ht_le_t₀, hh_pos]⟩
    have hth_mem : t + h ∈ Set.Icc (0 : ℝ) t₀ := ⟨by dsimp [t]; positivity, ht_le_t₀⟩
    have hh_mem : h ∈ Set.Icc (0 : ℝ) t₀ := by
      refine ⟨hh_pos.le, ?_⟩
      have h1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
      dsimp [h]; rw [div_le_iff₀ hK_pos]; nlinarith only [h1, ht0]
    have hcoeff_quad : ((d : ℝ) * ((d : ℝ) - 1) / 2) * ((1 - p) * Cd * h * lam) ^ 2 =
        Cd * h ^ 2 * lam * (1 + η / 2) := by
      have h1mp_d : (d : ℝ) * (1 - p) = 1 + (1 + η) * h := by
        rw [h1mp_eq]; exact mul_div_cancel₀ _ hd_pos.ne'
      have hdm1_Cd : ((d : ℝ) - 1) * Cd = 2 * (d : ℝ) := by
        dsimp [Cd]; exact mul_div_cancel₀ _ hdm1_pos.ne'
      have hlam_sq : (1 + (1 + η) * h) ^ 2 * lam = 1 + η / 2 := by
        dsimp [lam]; exact mul_div_cancel₀ _ (by positivity)
      calc ((d : ℝ) * ((d : ℝ) - 1) / 2) * ((1 - p) * Cd * h * lam) ^ 2
          = (((d : ℝ) * (1 - p)) ^ 2 * lam) * ((((d : ℝ) - 1) * Cd) / (2 * (d : ℝ))) *
              (Cd * h ^ 2 * lam) := by field_simp [hd_pos.ne']
        _ = (1 + η / 2) * ((2 * (d : ℝ)) / (2 * (d : ℝ))) * (Cd * h ^ 2 * lam) := by
              rw [h1mp_d, hlam_sq, hdm1_Cd]
        _ = Cd * h ^ 2 * lam * (1 + η / 2) := by
              rw [div_self (by positivity : (2 : ℝ) * (d : ℝ) ≠ 0)]; ring
    -- Evaluate `d * aExt (k + 1) - u_lo k`:
    have hlin_eq : (d : ℝ) * aExt (k.val + 1) - u_lo k =
        Cd * h * lam * ((1 + (1 + η) * h) * H (t + h) - H t) := by
      have hak1 := haExt_eq (k.val + 1) (by omega) (by omega)
      have hth_eq : ((k.val + 1 : ℕ) : ℝ) * h = t + h := by dsimp [t]; push_cast; ring
      rw [hak1, hth_eq]
      have huk : u_lo k = Cd * h * lam * H t := by
        dsimp [u_lo, t]; simp [Nat.ne_of_gt hk1]
      rw [huk]
      have h1mp_d : (d : ℝ) * (1 - p) = 1 + (1 + η) * h := by
        rw [h1mp_eq]; exact mul_div_cancel₀ _ hd_pos.ne'
      calc (d : ℝ) * ((1 - p) * Cd * h * lam * H (t + h)) - Cd * h * lam * H t
          = Cd * h * lam * (((d : ℝ) * (1 - p)) * H (t + h) - H t) := by ring
        _ = Cd * h * lam * ((1 + (1 + η) * h) * H (t + h) - H t) := by rw [h1mp_d]
    -- Taylor bound on `H (t + h) - H t - h * H' t`:
    have htaylor : |(H (t + h) - H t) - h * H' t| ≤ (M2 / 2) * h ^ 2 := by
      have hftc : H (t + h) - H t = ∫ s in t..(t + h), H' s :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t) (b := t + h)
          (fun s _ => hasDerivAt_cuspH_t m s) (hH'_cont.intervalIntegrable _ _)).symm
      have hconst : h * H' t = ∫ _s in t..(t + h), H' t := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hftc, hconst, ← intervalIntegral.integral_sub (hH'_cont.intervalIntegrable _ _)
        intervalIntegrable_const]
      have hmono : |∫ s in t..(t + h), (H' s - H' t)| ≤ ∫ s in t..(t + h), M2 * (s - t) := by
        calc |∫ s in t..(t + h), (H' s - H' t)|
            ≤ ∫ s in t..(t + h), |H' s - H' t| :=
              intervalIntegral.abs_integral_le_integral_abs (by linarith only [hh_pos])
          _ ≤ ∫ s in t..(t + h), M2 * (s - t) :=
              intervalIntegral.integral_mono_on (by linarith only [hh_pos])
                ((hH'_cont.sub continuous_const).abs.intervalIntegrable _ _)
                ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)
                fun s hs => by
                  have hs_mem : s ∈ Set.Icc (0 : ℝ) t₀ :=
                    ⟨le_trans ht_mem.1 hs.1, le_trans hs.2 ht_le_t₀⟩
                  have h1 := hH'_lip t s ht_mem hs_mem
                  rwa [abs_of_nonneg (sub_nonneg.mpr hs.1)] at h1
      have heval : (∫ s in t..(t + h), M2 * (s - t)) = (M2 / 2) * h ^ 2 := by
        have hd : ∀ s ∈ Set.uIcc t (t + h),
            HasDerivAt (fun x => (M2 / 2) * (x - t) ^ 2) (M2 * (s - t)) s := fun s _ => by
          have h1 := (((hasDerivAt_id' s).sub_const t).pow 2).const_mul (M2 / 2)
          exact h1.congr_deriv (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)]
        ring
      linarith only [hmono, heval]
    have hH_step_lip : |H (t + h) - H t| ≤ M1 * h := by
      have h1 := hH_lip t (t + h) ht_mem hth_mem
      rwa [show t + h - t = h by ring, abs_of_pos hh_pos] at h1
    have hH1_lip : |H h - m| ≤ M1 * h := by
      have h1 := hH_lip 0 h ⟨le_rfl, ht0.le⟩ hh_mem
      dsimp [H] at h1 ⊢
      rwa [sub_zero, abs_of_pos hh_pos, cuspH_zero m] at h1
    -- Express the quadratic term `C(d, 2) * (aExt 1 * aExt (k+1) - Sk)` in terms of `H`:
    have hSk_eq : Sk = ((1 - p) * Cd * h * lam) ^ 2 *
        ∑ i ∈ Finset.Ico 1 (k.val + 1),
          (H ((i : ℝ) * h) - H (((i + 1 : ℕ) : ℝ) * h)) * H (((k.val + 1 - i : ℕ) : ℝ) * h) := by
      dsimp [Sk]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_Ico] at hi
      rw [haExt_eq i hi.1 (by omega), haExt_eq (i + 1) (by omega) (by omega),
        haExt_eq (k.val + 1 - i) (by omega) (by omega)]
      ring
    have ha1_ak1_eq : aExt 1 * aExt (k.val + 1) =
        ((1 - p) * Cd * h * lam) ^ 2 * (H h * H (t + h)) := by
      rw [haExt_eq 1 le_rfl (by omega), haExt_eq (k.val + 1) (by omega) (by omega)]
      simp only [Nat.cast_one, one_mul, show ((k.val + 1 : ℕ) : ℝ) * h = t + h by
        dsimp [t]; push_cast; ring]
      ring
    have hquad_eq : ((d : ℝ) * ((d : ℝ) - 1) / 2) * (aExt 1 * aExt (k.val + 1) - Sk) =
        Cd * h ^ 2 * lam * (1 + η / 2) *
          (H h * H (t + h) -
            ∑ i ∈ Finset.Ico 1 (k.val + 1),
              (H ((i : ℝ) * h) - H (((i + 1 : ℕ) : ℝ) * h)) *
                H (((k.val + 1 - i : ℕ) : ℝ) * h)) := by
      rw [ha1_ak1_eq, hSk_eq, ← mul_sub, ← mul_assoc, hcoeff_quad]
    -- Bound `d^3 * aExt 1 ^ 3 ≤ Cd * h^2 * lam * (16 * d * (1 + η/2)^2 * h)`!
    have hcub_le : (d : ℝ) ^ 3 * aExt 1 ^ 3 ≤
        Cd * h ^ 2 * lam * (16 * (d : ℝ) * (1 + η / 2) ^ 2 * h) := by
      rw [haExt_eq 1 le_rfl (by omega), Nat.cast_one, one_mul]
      have h1mp_d : (d : ℝ) * (1 - p) = 1 + (1 + η) * h := by
        rw [h1mp_eq]; exact mul_div_cancel₀ _ hd_pos.ne'
      have hH_le1 : H h ≤ 1 := (hH_le_m h hh_mem).trans hm1.le
      have hH_nn : 0 ≤ H h := hH_nonneg h hh_mem
      have hH3 : H h ^ 3 ≤ 1 := pow_le_one₀ hH_nn hH_le1
      have hrew : (d : ℝ) ^ 3 * ((1 - p) * Cd * h * lam * H h) ^ 3 =
          Cd * h ^ 2 * lam * (((d : ℝ) * (1 - p)) ^ 3 * Cd ^ 2 * lam ^ 2 * h * H h ^ 3) := by ring
      rw [hrew, h1mp_d]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hlam_p : (1 + (1 + η) * h) ^ 2 * lam = 1 + η / 2 := by
        dsimp [lam]; exact mul_div_cancel₀ _ (by positivity)
      have hbd1 : (1 + (1 + η) * h) ^ 3 * lam ^ 2 ≤ 2 * (1 + η / 2) ^ 2 := by
        have hsq : ((1 + (1 + η) * h) ^ 2 * lam) ^ 2 = (1 + η / 2) ^ 2 := by rw [hlam_p]
        have h1p : 1 ≤ 1 + (1 + η) * h := by
          have : 0 < (1 + η) * h := mul_pos (by linarith only [hη]) hh_pos
          linarith only [this]
        have hpow3 : 0 ≤ (1 + (1 + η) * h) ^ 3 * lam ^ 2 := by positivity
        have hle1 : (1 + (1 + η) * h) ^ 3 * lam ^ 2 ≤ (1 + (1 + η) * h) ^ 4 * lam ^ 2 := by
          have h4 : (1 + (1 + η) * h) ^ 4 * lam ^ 2 =
              ((1 + (1 + η) * h) ^ 3 * lam ^ 2) * (1 + (1 + η) * h) := by ring
          nlinarith only [h1p, hpow3, h4]
        have hEq4 : (1 + (1 + η) * h) ^ 4 * lam ^ 2 = ((1 + (1 + η) * h) ^ 2 * lam) ^ 2 := by ring
        nlinarith only [hle1, hEq4, hsq, sq_nonneg (1 + η / 2)]
      have hCd2 : Cd ^ 2 ≤ 16 := by nlinarith only [hCd_le4, hCd_pos]
      have hprod : ((1 + (1 + η) * h) ^ 3 * lam ^ 2) * Cd ^ 2 ≤
          16 * (d : ℝ) * (1 + η / 2) ^ 2 := by
        have hm1 := mul_le_mul hbd1 hCd2 (by positivity) (by positivity)
        have h32 : 32 * (1 + η / 2) ^ 2 ≤ 16 * (d : ℝ) * (1 + η / 2) ^ 2 := by
          nlinarith only [hd_ge2, sq_nonneg (1 + η / 2)]
        linarith only [hm1, h32,
          show (2 * (1 + η / 2) ^ 2) * 16 = 32 * (1 + η / 2) ^ 2 by ring]
      have hprod_h : ((1 + (1 + η) * h) ^ 3 * lam ^ 2) * Cd ^ 2 * h ≤
          16 * (d : ℝ) * (1 + η / 2) ^ 2 * h :=
        mul_le_mul_of_nonneg_right hprod hh_pos.le
      calc (1 + (1 + η) * h) ^ 3 * Cd ^ 2 * lam ^ 2 * h * H h ^ 3
          ≤ (1 + (1 + η) * h) ^ 3 * Cd ^ 2 * lam ^ 2 * h * 1 :=
            mul_le_mul_of_nonneg_left hH3 (by positivity)
        _ = ((1 + (1 + η) * h) ^ 3 * lam ^ 2) * Cd ^ 2 * h := by ring
        _ ≤ 16 * (d : ℝ) * (1 + η / 2) ^ 2 * h := hprod_h
    -- Riemann-sum error and exact Volterra cancellation!
    have hriem := cuspH_riemann_err' hM1_pos.le hM2_pos.le hh_pos hH_abs hM1 hH_lip hH'_lip
      k.val (by dsimp [t] at ht_le_t₀; push_cast; linarith only [ht_le_t₀])
    have hvol := cuspH_volterra_deriv hm0.le hm1.le t
    have hint_neg : (∫ s in (0 : ℝ)..t, (-(-cuspIntegrand m s)) * H (t - s)) =
        -(∫ s in (0 : ℝ)..t, (-cuspIntegrand m s) * H (t - s)) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun s _ => by ring
    have hvol_clean : (∫ s in (0 : ℝ)..t, (-(-cuspIntegrand m s)) * H (t - s)) =
        m * H t - H' t - H t := by
      rw [hint_neg]; dsimp [H, H'] at *; linarith
    have hH1_prod : H h * H (t + h) - m * H t ≤ M1 * h := by
      have h1 : H h * H (t + h) ≤ H h * H t :=
        mul_le_mul_of_nonneg_left (hH_anti t (t + h) ht_mem.1 (by linarith only [hh_pos]) ht_le_t₀)
          (hH_nonneg h hh_mem)
      have h2 : H h ≤ m := hH_le_m h hh_mem
      have h3 : 0 ≤ H t := hH_nonneg t ht_mem
      have h4 : 0 ≤ M1 * h := mul_nonneg hM1_pos.le hh_pos.le
      nlinarith only [h1, h2, h3, h4]
    have hlin_lb : (1 + (1 + η) * h) * H (t + h) - H t ≥
        h * (H' t + (1 + η) * H t - ((1 + η) * M1 + M2 / 2) * h) := by
      have h1 := (abs_le.mp htaylor).1
      have h2 := (abs_le.mp hH_step_lip).1
      have h3 : (1 + η) * h * (H (t + h) - H t) ≥ -(1 + η) * M1 * h ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (1 + η) * h by positivity)
        linarith only [hm, show (1 + η) * h * -(M1 * h) = -(1 + η) * M1 * h ^ 2 by ring]
      linarith only [h1, h3,
        show (1 + (1 + η) * h) * H (t + h) - H t =
          (H (t + h) - H t) + (1 + η) * h * (H (t + h) - H t) + (1 + η) * h * H t by ring,
        show h * (H' t + (1 + η) * H t - ((1 + η) * M1 + M2 / 2) * h) =
          h * H' t + (1 + η) * h * H t - (1 + η) * M1 * h ^ 2 - (M2 / 2) * h ^ 2 by ring]
    have hquad_ub : H h * H (t + h) -
        (∑ i ∈ Finset.Ico 1 (k.val + 1),
          (H ((i : ℝ) * h) - H (((i + 1 : ℕ) : ℝ) * h)) * H (((k.val + 1 - i : ℕ) : ℝ) * h)) ≤
        H' t + H t + (M1 + t₀ * (M2 + M1 ^ 2)) * h := by
      have h1 := (abs_le.mp hriem).1
      rw [show (k.val : ℝ) * h = t from rfl, hvol_clean] at h1
      linarith only [h1, hH1_prod]
    have hslack : (H' t + (1 + η) * H t) - (1 + η / 2) * (H' t + H t) ≥ (η / 2) * c_min := by
      have h1 := hc_min_le t ht_mem
      have h2 := hH_nonneg t ht_mem
      nlinarith only [h1, h2, hη]
    -- Assemble all pieces!
    have hcomb : 0 ≤ ((d : ℝ) * aExt (k.val + 1) - u_lo k) -
        ((d : ℝ) * ((d : ℝ) - 1) / 2) * (aExt 1 * aExt (k.val + 1) - Sk) -
        (d : ℝ) ^ 3 * aExt 1 ^ 3 := by
      rw [hlin_eq, hquad_eq]
      have hpos_fac : 0 < Cd * h ^ 2 * lam := by positivity
      have hinner_ge : (η / 2) * c_min - C_err * h ≤
          (((1 + (1 + η) * h) * H (t + h) - H t) / h) -
            (1 + η / 2) * (H h * H (t + h) -
              ∑ i ∈ Finset.Ico 1 (k.val + 1),
                (H ((i : ℝ) * h) - H (((i + 1 : ℕ) : ℝ) * h)) * H (((k.val + 1 - i : ℕ) : ℝ) * h)) -
            16 * (d : ℝ) * (1 + η / 2) ^ 2 * h := by
        have hlin_div : H' t + (1 + η) * H t - ((1 + η) * M1 + M2 / 2) * h ≤
            ((1 + (1 + η) * h) * H (t + h) - H t) / h := by
          rw [le_div_iff₀ hh_pos]; linarith only [hlin_lb]
        have hq_mul : (1 + η / 2) * (H h * H (t + h) -
              ∑ i ∈ Finset.Ico 1 (k.val + 1),
                (H ((i : ℝ) * h) - H (((i + 1 : ℕ) : ℝ) * h)) * H (((k.val + 1 - i : ℕ) : ℝ) * h)) ≤
            (1 + η / 2) * (H' t + H t + (M1 + t₀ * (M2 + M1 ^ 2)) * h) :=
          mul_le_mul_of_nonneg_left hquad_ub (by positivity)
        dsimp [C_err]; linarith only [hlin_div, hq_mul, hslack]
      have hnn_inner : 0 ≤ (η / 2) * c_min - C_err * h := by
        nlinarith only [hh_err, hη, hc_min_pos]
      have hmul := mul_le_mul_of_nonneg_left (le_trans hnn_inner hinner_ge) hpos_fac.le
      rw [mul_zero] at hmul
      have hsimp : Cd * h ^ 2 * lam * (((1 + (1 + η) * h) * H (t + h) - H t) / h) =
          Cd * h * lam * ((1 + (1 + η) * h) * H (t + h) - H t) := by
        field_simp [hh_pos.ne']
      linarith only [hmul, hsimp, hcub_le,
        show Cd * h ^ 2 * lam * ((((1 + (1 + η) * h) * H (t + h) - H t) / h) -
            (1 + η / 2) * (H h * H (t + h) -
              ∑ i ∈ Finset.Ico 1 (k.val + 1),
                (H ((i : ℝ) * h) - H (((i + 1 : ℕ) : ℝ) * h)) *
                  H (((k.val + 1 - i : ℕ) : ℝ) * h)) -
            16 * (d : ℝ) * (1 + η / 2) ^ 2 * h) =
          Cd * h ^ 2 * lam * (((1 + (1 + η) * h) * H (t + h) - H t) / h) -
            Cd * h ^ 2 * lam * (1 + η / 2) * (H h * H (t + h) -
              ∑ i ∈ Finset.Ico 1 (k.val + 1),
                (H ((i : ℝ) * h) - H (((i + 1 : ℕ) : ℝ) * h)) *
                  H (((k.val + 1 - i : ℕ) : ℝ) * h)) -
            Cd * h ^ 2 * lam * (16 * (d : ℝ) * (1 + η / 2) ^ 2 * h) by ring]
    linarith only [h2ev, hcomb]
  · -- Gap floor: `(t₀ * m / 2) / K ≤ u_lo 1`.
    dsimp [u_lo]; simp only [Nat.cast_one, one_mul]
    have hH1 : m - M1 * h ≤ H h := by
      have h1 := (abs_le.mp (hH_lip 0 h ⟨le_rfl, ht0.le⟩ (by
        refine ⟨hh_pos.le, ?_⟩
        have h1K : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
        dsimp [h]; rw [div_le_iff₀ hK_pos]; nlinarith only [h1K, ht0]))).1
      dsimp [H] at h1 ⊢
      rw [sub_zero, abs_of_pos hh_pos, cuspH_zero m] at h1; linarith only [h1]
    have hH1_ge : m / 2 ≤ H h := by linarith only [hH1, hh_m, hm0]
    have hCdlam : 1 ≤ Cd * lam := by nlinarith only [hCd_ge2, hlam_ge]
    calc (t₀ * m / 2) / (K : ℝ) = 1 * h * (m / 2) := by dsimp [h]; ring
      _ ≤ (Cd * lam) * h * H h := by
          have := mul_le_mul hCdlam hH1_ge (by positivity) (by positivity)
          have := mul_le_mul_of_nonneg_right this hh_pos.le
          linarith
      _ = Cd * h * lam * H h := by ring

/-! ### Part III: Sharp All-`d` 1-Root Geometric Supersolution at `ρ = (1 - σ) / d` -/

private lemma prod_one_add_ge_quarter {d : ℕ} (y : Fin d → ℝ) (hy : ∀ i, 0 ≤ y i)
    (i₀ j₀ : Fin d) (hne : i₀ ≠ j₀) (hi : 1 ≤ y i₀) (hj : 1 ≤ y j₀) :
    1 + (∑ i : Fin d, y i) ≤ (3 / 4 : ℝ) * ∏ i : Fin d, (1 + y i) := by
  let S : Finset (Fin d) := (Finset.univ.erase i₀).erase j₀
  have hprod_ge : ∀ T : Finset (Fin d), 1 + ∑ i ∈ T, y i ≤ ∏ i ∈ T, (1 + y i) := by
    intro T
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha]
        have hs : 0 ≤ ∑ i ∈ s, y i := Finset.sum_nonneg fun i _ => hy i
        nlinarith [hy a]
  have hsplit_sum : ∑ i : Fin d, y i = y i₀ + y j₀ + ∑ i ∈ S, y i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₀⟩)]
    ring
  have hsplit_prod : ∏ i : Fin d, (1 + y i) =
      (1 + y i₀) * (1 + y j₀) * ∏ i ∈ S, (1 + y i) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₀⟩)]
    ring
  have hS_nn : 0 ≤ ∑ i ∈ S, y i := Finset.sum_nonneg fun i _ => hy i
  have hP_ge := hprod_ge S
  have h2 : 1 + y i₀ + y j₀ ≤ (3 / 4 : ℝ) * ((1 + y i₀) * (1 + y j₀)) := by nlinarith
  have h12 : (4 : ℝ) ≤ (1 + y i₀) * (1 + y j₀) := by nlinarith
  rw [hsplit_sum, hsplit_prod]
  nlinarith

private lemma one_add_pow_sub_linear_le {x : ℝ} (hx0 : 0 ≤ x) :
    ∀ d : ℕ, 2 * (d : ℝ) * x ≤ 1 →
      (1 + x) ^ d - 1 - (d : ℝ) * x ≤ (d : ℝ) ^ 2 * x ^ 2
  | 0, _ => by simp
  | m + 1, hbd => by
      have hm_bd : 2 * (m : ℝ) * x ≤ 1 := by push_cast at hbd; nlinarith
      have ih := one_add_pow_sub_linear_le hx0 m hm_bd
      rw [pow_succ]; push_cast
      have h1 : (1 + x) ^ m ≤ 1 + (m : ℝ) * x + (m : ℝ) ^ 2 * x ^ 2 := by linarith
      have h2 : ((m : ℝ) ^ 2 * x ^ 2) * (1 + x) ≤ (m : ℝ) ^ 2 * x ^ 2 + (m : ℝ) * x ^ 2 := by
        have hmx : (m : ℝ) * x ≤ 1 / 2 := by linarith
        have hrew : ((m : ℝ) ^ 2 * x ^ 2) * (1 + x) =
            (m : ℝ) ^ 2 * x ^ 2 + ((m : ℝ) * x) * ((m : ℝ) * x ^ 2) := by ring
        have hnn : 0 ≤ (m : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg m) (sq_nonneg x)
        nlinarith only [hmx, hrew, hnn]
      nlinarith only [ih, h1, h2, hx0, sq_nonneg x, Nat.cast_nonneg (α := ℝ) m]

set_option maxHeartbeats 400000 in
-- Exponential-Markov two-case bound and Abel summation on Fin K.
/-- **Sharp All-`d` 1-Root Geometric Supersolution (`d ≥ 2`, `ρ = (1 - σ) / d`):**
For every `d ≥ 2`, `K ≥ 2`, `σ ∈ (0, 1)`, setting `B = σ / (16 * d * K^2)` and
`q ≤ (σ * B / (2 * d)) * ((1 - σ) / d)^(K - 1)`, the geometric tail
`v_hi k = B * ((1 - σ) / d)^k` traps `stepTailKD d K (q + (1 - q) * v_hi) k ≤ v_hi k`! -/
theorem gwKD_vHi_supersolution {d K : ℕ} (hd : 2 ≤ d) (hK : 2 ≤ K) {σ q : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hq0 : 0 ≤ q)
    (hq_le : q ≤ (σ ^ 2 / (32 * (d : ℝ) ^ 2 * (K : ℝ) ^ 2)) *
      ((1 - σ) / (d : ℝ)) ^ (K - 1)) :
    let ρ : ℝ := (1 - σ) / (d : ℝ)
    let B : ℝ := σ / (16 * (d : ℝ) * (K : ℝ) ^ 2)
    let v_hi : Fin K → ℝ := fun k => if k.val = 0 then 1 else B * ρ ^ k.val
    let b_hi : Fin K → ℝ := fun j => if j.val = 0 then 1 else q + (1 - q) * v_hi j
    v_hi ⟨0, by omega⟩ = 1 ∧
    (∀ i : Fin K, 0 ≤ v_hi i) ∧
    (∀ i : Fin K, 0 ≤ tailToPmfK K b_hi i) ∧
    (∀ k : Fin K, 1 ≤ k.val → stepTailKD d K hK b_hi k ≤ v_hi k) ∧
    v_hi ⟨1, by omega⟩ = B * ρ := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  set ρ : ℝ := (1 - σ) / (d : ℝ)
  set r : ℝ := (d : ℝ) / (1 - σ)
  set B : ℝ := σ / (16 * (d : ℝ) * (K : ℝ) ^ 2)
  have hρ_pos : 0 < ρ := div_pos (by linarith) hd_pos
  have hρ_lt_half : ρ < 1 / 2 := by dsimp [ρ]; rw [div_lt_iff₀ hd_pos]; linarith
  have hρ_le1 : ρ ≤ 1 := by linarith
  have hr_gt2 : 2 < r := by dsimp [r]; rw [lt_div_iff₀ (by linarith)]; linarith
  have hr_pos : 0 < r := by linarith
  have hρr : ρ * r = 1 := by dsimp [ρ, r]; field_simp [hd_pos.ne', (show 1 - σ ≠ 0 by linarith)]
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hB_lt : B ≤ 1 / 128 := by
    dsimp [B]; rw [div_le_iff₀ (by positivity)]; nlinarith
  have hq_rew : q ≤ (σ * B / (2 * (d : ℝ))) * ρ ^ (K - 1) := by
    convert hq_le using 1; dsimp [B, ρ]; ring
  have hq_le1 : q ≤ 1 := by
    have h1 : ρ ^ (K - 1) ≤ 1 := pow_le_one₀ hρ_pos.le hρ_le1
    have h2 : σ * B / (2 * (d : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith only [hσ0, hσ1, hB_pos, hB_lt, hd_ge2]
    have h3 : (σ * B / (2 * (d : ℝ))) * ρ ^ (K - 1) ≤ σ * B / (2 * (d : ℝ)) * 1 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith only [hq_rew, h2, h3]
  let v_hi : Fin K → ℝ := fun k => if k.val = 0 then 1 else B * ρ ^ k.val
  let b_hi : Fin K → ℝ := fun j => if j.val = 0 then 1 else q + (1 - q) * v_hi j
  have hv_nn : ∀ i : Fin K, 0 ≤ v_hi i := fun i => by
    dsimp [v_hi]; split_ifs
    · norm_num
    · positivity
  have hb_le1 : ∀ i : Fin K, b_hi i ≤ 1 := fun i => by
    dsimp [b_hi, v_hi]; split_ifs
    · exact le_rfl
    · have h1 : B * ρ ^ i.val ≤ 1 := by
        have := pow_le_one₀ hρ_pos.le hρ_le1 (n := i.val); nlinarith
      nlinarith
  have hb_pmf : ∀ i : Fin K, 0 ≤ tailToPmfK K b_hi i := fun i => by
    unfold tailToPmfK
    by_cases hi1 : i.val + 1 < K
    · simp only [hi1, ↓reduceDIte]
      rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
      · have h0 : b_hi i = 1 := by dsimp [b_hi]; simp [hi0]
        rw [h0]; linarith [hb_le1 ⟨i.val + 1, hi1⟩]
      · dsimp [b_hi, v_hi]
        simp only [Nat.ne_of_gt hipos, ↓reduceIte]
        have hpow : ρ ^ (i.val + 1) ≤ ρ ^ i.val := by
          rw [pow_succ]; nlinarith only [hρ_le1, pow_nonneg hρ_pos.le i.val]
        have hmul := mul_le_mul_of_nonneg_left hpow hB_pos.le
        have h1mq : 0 ≤ 1 - q := by linarith only [hq_le1]
        nlinarith only [hmul, h1mq]
    · simp only [hi1, ↓reduceDIte, sub_zero]
      dsimp [b_hi]; split_ifs
      · norm_num
      · nlinarith only [hv_nn i, hq0, hq_le1]
  refine ⟨by change (if (0 : ℕ) = 0 then (1 : ℝ) else _) = 1; simp,
    hv_nn, hb_pmf, ?_,
    by change (if (1 : ℕ) = 0 then (1 : ℝ) else B * ρ ^ 1) = B * ρ; simp⟩
  intro k hk1
  let w : Fin K → ℝ := tailToPmfK K b_hi
  have hw_sum : ∑ s : Fin K, w s = 1 := by
    have := sum_tailToPmfK_ge K b_hi 0
    simp only [Nat.zero_le, ↓reduceIte, show 0 < K by omega, ↓reduceDIte] at this
    rw [this]; simp [b_hi]
  have hw_tail : ∀ m : ℕ, 1 ≤ m →
      (∑ s : Fin K, if m ≤ s.val then w s else 0) ≤
        if m < K then q + B * ρ ^ m else 0 := by
    intro m hm1
    rw [sum_tailToPmfK_ge K b_hi m]
    split_ifs with hmK
    · dsimp [b_hi, v_hi]; simp only [Nat.ne_of_gt hm1, ↓reduceIte]
      have hnn : 0 ≤ q * (B * ρ ^ m) :=
        mul_nonneg hq0 (mul_nonneg hB_pos.le (pow_nonneg hρ_pos.le m))
      linarith only [hnn]
    · exact le_rfl
  -- Two-case pointwise bound on indicator `1_{k + 1 ≤ ∑ (c i).val}`:
  -- Case 1: `∃ i, k + 1 ≤ (c i).val` (union bound `∑ i, 1_{k + 1 ≤ c i}`),
  -- Case 2: `≥ 2` nonzero coordinates with `∑ c i ≥ k + 1` (exponential Markov on `∏ r^{c i}`).
  let Y : Fin K → ℝ := fun s => r ^ s.val - 1
  have hY_nn : ∀ s : Fin K, 0 ≤ Y s := fun s => by
    dsimp [Y]; have : 1 ≤ r ^ s.val := one_le_pow₀ (by linarith); linarith
  have hpt : ∀ c : Fin d → Fin K,
      (if k.val ≤ (gwMergeKD d K hK c).val then (1 : ℝ) else 0) ≤
        (∑ i : Fin d, if k.val + 1 ≤ (c i).val then (1 : ℝ) else 0) +
        4 * ρ ^ (k.val + 1) * ((∏ i : Fin d, (1 + Y (c i))) - 1 - ∑ i : Fin d, Y (c i)) := by
    intro c
    simp only [gwMergeKD_ge_iff d K hK c k.val hk1 (by omega)]
    have hprod_ge1 : 1 + ∑ i : Fin d, Y (c i) ≤ ∏ i : Fin d, (1 + Y (c i)) := by
      have hgen : ∀ T : Finset (Fin d), 1 + ∑ i ∈ T, Y (c i) ≤ ∏ i ∈ T, (1 + Y (c i)) := by
        intro T; classical
        induction T using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.prod_insert ha]
            have hs : 0 ≤ ∑ i ∈ s, Y (c i) := Finset.sum_nonneg fun i _ => hY_nn (c i)
            nlinarith [hY_nn (c a)]
      exact hgen Finset.univ
    have h2nd_nn : 0 ≤ 4 * ρ ^ (k.val + 1) *
        ((∏ i : Fin d, (1 + Y (c i))) - 1 - ∑ i : Fin d, Y (c i)) :=
      mul_nonneg (by positivity) (by linarith)
    have h1st_nn : 0 ≤ ∑ i : Fin d, if k.val + 1 ≤ (c i).val then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
    by_cases hsum : k.val + 1 ≤ ∑ i : Fin d, (c i).val
    · simp only [hsum, ↓reduceIte]
      by_cases hex1 : ∃ i : Fin d, k.val + 1 ≤ (c i).val
      · obtain ⟨i₀, hi₀⟩ := hex1
        have hle1 : (1 : ℝ) ≤ ∑ i : Fin d, if k.val + 1 ≤ (c i).val then (1 : ℝ) else 0 := by
          have := Finset.single_le_sum
            (f := fun i : Fin d => if k.val + 1 ≤ (c i).val then (1 : ℝ) else 0)
            (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ i₀)
          simpa [hi₀] using this
        linarith
      · push Not at hex1
        -- Must have at least 2 nonzero coordinates!
        have hex2 : ∃ i₀ j₀ : Fin d, i₀ ≠ j₀ ∧ 1 ≤ (c i₀).val ∧ 1 ≤ (c j₀).val := by
          let S := Finset.univ.filter (fun i : Fin d => 1 ≤ (c i).val)
          have hcard : 2 ≤ S.card := by
            by_contra hlt
            have hle1 : S.card ≤ 1 := by omega
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
            · have hS0 : ∀ i : Fin d, (c i).val = 0 := fun i => by
                by_contra hne
                have hm : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
                have : 0 < S.card := Finset.card_pos.mpr ⟨i, hm⟩
                omega
              simp [hS0] at hsum
            · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
              have hsum_eq : ∑ i : Fin d, (c i).val = (c i₀).val := by
                rw [Finset.sum_eq_single i₀]
                · intro i _ hne
                  by_contra hne0
                  have hm : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
                  rw [hi₀, Finset.mem_singleton] at hm; exact hne hm
                · intro h; exact absurd (Finset.mem_univ _) h
              have := hex1 i₀; omega
          obtain ⟨i₀, hi₀, j₀, hj₀, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
          exact ⟨i₀, j₀, hne, (Finset.mem_filter.mp hi₀).2, (Finset.mem_filter.mp hj₀).2⟩
        obtain ⟨i₀, j₀, hne, hi₀, hj₀⟩ := hex2
        have hYi₀ : 1 ≤ Y (c i₀) := by
          dsimp [Y]
          have : r ≤ r ^ (c i₀).val := le_self_pow₀ (by linarith) (by omega)
          linarith
        have hYj₀ : 1 ≤ Y (c j₀) := by
          dsimp [Y]
          have : r ≤ r ^ (c j₀).val := le_self_pow₀ (by linarith) (by omega)
          linarith
        have hq := prod_one_add_ge_quarter (fun i => Y (c i)) (fun i => hY_nn (c i))
          i₀ j₀ hne hYi₀ hYj₀
        have hprod_eq : (∏ i : Fin d, (1 + Y (c i))) = r ^ (∑ i : Fin d, (c i).val) := by
          have : ∀ i : Fin d, 1 + Y (c i) = r ^ (c i).val := fun i => by dsimp [Y]; ring
          simp_rw [this, ← Finset.prod_pow_eq_pow_sum]
        have hr_ge : r ^ (k.val + 1) ≤ r ^ (∑ i : Fin d, (c i).val) :=
          pow_le_pow_right₀ (by linarith) hsum
        have hmul_inv : ρ ^ (k.val + 1) * r ^ (k.val + 1) = 1 := by
          rw [← mul_pow, hρr, one_pow]
        have h2nd_ge1 : (1 : ℝ) ≤ 4 * ρ ^ (k.val + 1) *
            ((∏ i : Fin d, (1 + Y (c i))) - 1 - ∑ i : Fin d, Y (c i)) := by
          have hsub : (1 / 4 : ℝ) * r ^ (k.val + 1) ≤
              (∏ i : Fin d, (1 + Y (c i))) - 1 - ∑ i : Fin d, Y (c i) := by
            rw [hprod_eq] at hq ⊢; linarith
          have := mul_le_mul_of_nonneg_left hsub (show 0 ≤ 4 * ρ ^ (k.val + 1) by positivity)
          linarith [show 4 * ρ ^ (k.val + 1) * ((1 / 4 : ℝ) * r ^ (k.val + 1)) =
            ρ ^ (k.val + 1) * r ^ (k.val + 1) by ring]
        linarith
    · simp only [hsum, ↓reduceIte]; linarith
  -- Take expectations of both terms!
  set μ : ℝ := ∑ s : Fin K, w s * Y s
  have hμ_nn : 0 ≤ μ := Finset.sum_nonneg fun s _ => mul_nonneg (hb_pmf s) (hY_nn s)
  have hT1 : (∑ c : Fin d → Fin K, (∏ i : Fin d, w (c i)) *
        (∑ i : Fin d, if k.val + 1 ≤ (c i).val then (1 : ℝ) else 0)) ≤
      (1 - σ / 2) * B * ρ ^ k.val := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hterm : ∀ i₀ : Fin d,
        (∑ c : Fin d → Fin K, (∏ i : Fin d, w (c i)) *
          (if k.val + 1 ≤ (c i₀).val then (1 : ℝ) else 0)) =
        ∑ s : Fin K, if k.val + 1 ≤ s.val then w s else 0 := by
      intro i₀
      have hprod : ∀ c : Fin d → Fin K,
          (∏ i : Fin d, w (c i)) * (if k.val + 1 ≤ (c i₀).val then (1 : ℝ) else 0) =
            ∏ i : Fin d,
              if i = i₀ then (if k.val + 1 ≤ (c i).val then w (c i) else 0) else w (c i) := by
        intro c
        by_cases h : k.val + 1 ≤ (c i₀).val
        · simp only [h, ↓reduceIte, mul_one]
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases hi : i = i₀
          · subst hi; simp [h]
          · simp [hi]
        · simp only [h, ↓reduceIte, mul_zero]
          exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [h])).symm
      simp_rw [hprod]
      rw [← Fintype.prod_sum (fun i s =>
        if i = i₀ then (if k.val + 1 ≤ s.val then w s else 0) else w s)]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      have hrest : (∏ i ∈ Finset.univ.erase i₀,
          ∑ s : Fin K, if i = i₀ then (if k.val + 1 ≤ s.val then w s else 0) else w s) = 1 :=
        Finset.prod_eq_one fun i hi => by
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          simp [hne, hw_sum]
      simp only [↓reduceIte, hrest, mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have htail_k1 := hw_tail (k.val + 1) (by omega)
    by_cases hk1K : k.val + 1 < K
    · simp only [hk1K, ↓reduceIte] at htail_k1
      have hρ_le_k : ρ ^ (K - 1) ≤ ρ ^ k.val :=
        pow_le_pow_of_le_one hρ_pos.le hρ_le1 (by omega)
      have hdq : (d : ℝ) * q ≤ (σ / 2) * B * ρ ^ k.val := by
        have h1 := mul_le_mul_of_nonneg_left hq_rew hd_pos.le
        have h2 : (d : ℝ) * (σ * B / (2 * (d : ℝ))) = (σ / 2) * B := by
          field_simp [hd_pos.ne']
        have h3 : (d : ℝ) * ((σ * B / (2 * (d : ℝ))) * ρ ^ (K - 1)) =
            ((σ / 2) * B) * ρ ^ (K - 1) := by rw [← mul_assoc, h2]
        have h4 := mul_le_mul_of_nonneg_left hρ_le_k (show 0 ≤ (σ / 2) * B by positivity)
        linarith only [h1, h3, h4]
      have hdρ : (d : ℝ) * ρ = 1 - σ := mul_div_cancel₀ _ hd_pos.ne'
      have hmul := mul_le_mul_of_nonneg_left htail_k1 hd_pos.le
      rw [pow_succ'] at hmul
      calc (d : ℝ) * (∑ s : Fin K, if k.val + 1 ≤ s.val then w s else 0)
          ≤ (d : ℝ) * q + ((d : ℝ) * ρ) * B * ρ ^ k.val := by linarith only [hmul]
        _ ≤ (σ / 2) * B * ρ ^ k.val + (1 - σ) * B * ρ ^ k.val := by rw [hdρ]; linarith only [hdq]
        _ = (1 - σ / 2) * B * ρ ^ k.val := by ring
    · simp only [hk1K, ↓reduceIte] at htail_k1
      have h0 : (d : ℝ) * (∑ s : Fin K, if k.val + 1 ≤ s.val then w s else 0) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hd_pos.le htail_k1
      have hnn : 0 ≤ (1 - σ / 2) * B * ρ ^ k.val :=
        mul_nonneg (mul_nonneg (by linarith only [hσ1]) hB_pos.le) (pow_nonneg hρ_pos.le k.val)
      linarith only [h0, hnn]
  -- Bound `μ = ∑ w s * (r^s - 1) ≤ B * K` using Abel summation (`sum_fin_abel'`)!
  have hμ_le : μ ≤ B * (K : ℝ) := by
    rw [show μ = ∑ s : Fin K, w s * Y s from rfl, sum_fin_abel' (by omega) w Y]
    have hY0 : Y ⟨0, by omega⟩ = 0 := by simp [Y]
    rw [hY0, zero_mul, zero_add]
    have hterm : ∀ m : Fin (K - 1),
        (Y ⟨m.1 + 1, by omega⟩ - Y ⟨m.1, by omega⟩) *
          (∑ s : Fin K, if m.1 + 1 ≤ s.val then w s else 0) ≤
        r ^ (m.1 + 1) * q + B := by
      intro m
      have hdiff : Y ⟨m.1 + 1, by omega⟩ - Y ⟨m.1, by omega⟩ = r ^ m.1 * (r - 1) := by
        dsimp [Y]; rw [pow_succ]; ring
      have hdiff_nn : 0 ≤ Y ⟨m.1 + 1, by omega⟩ - Y ⟨m.1, by omega⟩ := by
        rw [hdiff]; exact mul_nonneg (pow_nonneg hr_pos.le m.1) (by linarith only [hr_gt2])
      have hdiff_le : Y ⟨m.1 + 1, by omega⟩ - Y ⟨m.1, by omega⟩ ≤ r ^ (m.1 + 1) := by
        rw [hdiff, pow_succ]; nlinarith only [pow_nonneg hr_pos.le m.1]
      have ht := hw_tail (m.1 + 1) (by omega)
      simp only [show m.1 + 1 < K by omega, ↓reduceIte] at ht
      have ht_nn : 0 ≤ q + B * ρ ^ (m.1 + 1) := by positivity
      have h1 : (Y ⟨m.1 + 1, by omega⟩ - Y ⟨m.1, by omega⟩) *
            (∑ s : Fin K, if m.1 + 1 ≤ s.val then w s else 0) ≤
          r ^ (m.1 + 1) * (q + B * ρ ^ (m.1 + 1)) :=
        (mul_le_mul_of_nonneg_left ht hdiff_nn).trans (mul_le_mul_of_nonneg_right hdiff_le ht_nn)
      have hinv : r ^ (m.1 + 1) * ρ ^ (m.1 + 1) = 1 := by
        rw [← mul_pow, mul_comm, hρr, one_pow]
      have hrew : r ^ (m.1 + 1) * (q + B * ρ ^ (m.1 + 1)) = r ^ (m.1 + 1) * q + B := by
        calc _ = r ^ (m.1 + 1) * q + B * (r ^ (m.1 + 1) * ρ ^ (m.1 + 1)) := by ring
          _ = r ^ (m.1 + 1) * q + B := by rw [hinv, mul_one]
      linarith only [h1, hrew]
    have hsum_le : (∑ m : Fin (K - 1), (Y ⟨m.1 + 1, by omega⟩ - Y ⟨m.1, by omega⟩) *
          (∑ s : Fin K, if m.1 + 1 ≤ s.val then w s else 0)) ≤
        q * (∑ m : Fin (K - 1), r ^ (m.1 + 1)) + ((K - 1 : ℕ) : ℝ) * B := by
      calc _ ≤ ∑ m : Fin (K - 1), (r ^ (m.1 + 1) * q + B) := Finset.sum_le_sum fun m _ => hterm m
        _ = q * (∑ m : Fin (K - 1), r ^ (m.1 + 1)) + ((K - 1 : ℕ) : ℝ) * B := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            congr 1; exact Finset.sum_congr rfl fun m _ => by ring
    have hgeom : (∑ m : Fin (K - 1), r ^ (m.1 + 1)) ≤ 2 * r ^ (K - 1) := by
      have h1 : (r - 1) * (∑ m : Fin (K - 1), r ^ (m.1 + 1)) = r ^ K - r := by
        rw [Fin.sum_univ_eq_sum_range (fun j => r ^ (j + 1)) (K - 1), Finset.mul_sum]
        have htel : ∀ N : ℕ, (∑ j ∈ Finset.range N, (r - 1) * r ^ (j + 1)) = r ^ (N + 1) - r := by
          intro N; induction N with
          | zero => simp
          | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
        rw [htel (K - 1), show K - 1 + 1 = K by omega]
      have h4 : r ^ K = r * r ^ (K - 1) := by
        rw [← pow_succ', show K - 1 + 1 = K by omega]
      have hrp : 0 < r ^ (K - 1) := pow_pos hr_pos (K - 1)
      nlinarith only [h1, h4, hr_gt2, hrp]
    have hq_term : q * (∑ m : Fin (K - 1), r ^ (m.1 + 1)) ≤ B := by
      have h1 : q * (∑ m : Fin (K - 1), r ^ (m.1 + 1)) ≤ q * (2 * r ^ (K - 1)) :=
        mul_le_mul_of_nonneg_left hgeom hq0
      have h2 : q * (2 * r ^ (K - 1)) ≤ (σ * B / (2 * (d : ℝ))) * ρ ^ (K - 1) * (2 * r ^ (K - 1)) :=
        mul_le_mul_of_nonneg_right hq_rew (by positivity)
      have hinv : ρ ^ (K - 1) * r ^ (K - 1) = 1 := by rw [← mul_pow, hρr, one_pow]
      have h3 : (σ * B / (2 * (d : ℝ))) * ρ ^ (K - 1) * (2 * r ^ (K - 1)) = (σ / (d : ℝ)) * B := by
        calc _ = (σ * B / (2 * (d : ℝ))) * 2 * (ρ ^ (K - 1) * r ^ (K - 1)) := by ring
          _ = (σ * B / (2 * (d : ℝ))) * 2 * 1 := by rw [hinv]
          _ = (σ / (d : ℝ)) * B := by field_simp [hd_pos.ne']
      have h4 : (σ / (d : ℝ)) * B ≤ B := by
        have hsd : σ / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr (by linarith only [hσ1, hd_ge2])
        nlinarith only [hsd, hB_pos]
      linarith only [h1, h2, h3, h4]
    have hKm1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
    rw [hKm1] at hsum_le
    linarith only [hsum_le, hq_term]
  have h2dμ : 2 * (d : ℝ) * μ ≤ 1 := by
    have h1 : 2 * (d : ℝ) * (B * (K : ℝ)) = σ / (8 * (K : ℝ)) := by
      dsimp [B]; field_simp [hd_pos.ne', hK_pos.ne']; ring
    have h2 : σ / (8 * (K : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    nlinarith
  -- Evaluate expectation of Case 2:
  have hT2_eq : (∑ c : Fin d → Fin K, (∏ i : Fin d, w (c i)) *
        ((∏ i : Fin d, (1 + Y (c i))) - 1 - ∑ i : Fin d, Y (c i))) =
      (1 + μ) ^ d - 1 - (d : ℝ) * μ := by
    have h1 : (∑ c : Fin d → Fin K, (∏ i : Fin d, w (c i)) * (∏ i : Fin d, (1 + Y (c i)))) =
        (1 + μ) ^ d := by
      simp_rw [← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun (_ : Fin d) s => w s * (1 + Y s))]
      have hin : (∑ s : Fin K, w s * (1 + Y s)) = 1 + μ := by
        simp_rw [mul_add, mul_one, Finset.sum_add_distrib, hw_sum]; rfl
      simp [hin]
    have h2 : (∑ c : Fin d → Fin K, (∏ i : Fin d, w (c i))) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin d) s => w s)]; simp [hw_sum]
    have h3 : (∑ c : Fin d → Fin K, (∏ i : Fin d, w (c i)) * (∑ i : Fin d, Y (c i))) =
        (d : ℝ) * μ := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      have hterm : ∀ i₀ : Fin d,
          (∑ c : Fin d → Fin K, (∏ i : Fin d, w (c i)) * Y (c i₀)) = μ := by
        intro i₀
        have hp : ∀ c : Fin d → Fin K,
            (∏ i : Fin d, w (c i)) * Y (c i₀) =
              ∏ i : Fin d, if i = i₀ then w (c i) * Y (c i) else w (c i) := fun c => by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
          simp only [↓reduceIte]
          have hrest : (∏ i ∈ Finset.univ.erase i₀,
              if i = i₀ then w (c i) * Y (c i) else w (c i)) =
              ∏ i ∈ Finset.univ.erase i₀, w (c i) :=
            Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
          rw [hrest]; ring
        simp_rw [hp]
        rw [← Fintype.prod_sum (fun i s => if i = i₀ then w s * Y s else w s)]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
        have hrest : (∏ i ∈ Finset.univ.erase i₀,
            ∑ s : Fin K, if i = i₀ then w s * Y s else w s) = 1 :=
          Finset.prod_eq_one fun i hi => by simp [(Finset.mem_erase.mp hi).1, hw_sum]
        simp only [↓reduceIte, hrest, mul_one]; rfl
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsplit : ∀ c : Fin d → Fin K,
        (∏ i : Fin d, w (c i)) * ((∏ i : Fin d, (1 + Y (c i))) - 1 - ∑ i : Fin d, Y (c i)) =
          (∏ i : Fin d, w (c i)) * (∏ i : Fin d, (1 + Y (c i))) -
          (∏ i : Fin d, w (c i)) -
          (∏ i : Fin d, w (c i)) * (∑ i : Fin d, Y (c i)) := fun _ => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, h1, h2, h3]
  have hT2_le : 4 * ρ ^ (k.val + 1) * ((1 + μ) ^ d - 1 - (d : ℝ) * μ) ≤
      (σ / 4) * B * ρ ^ k.val := by
    have hpow := one_add_pow_sub_linear_le hμ_nn d h2dμ
    have hμ2 : (d : ℝ) ^ 2 * μ ^ 2 ≤ (σ / 16) * (d : ℝ) * B := by
      have h1 : μ ^ 2 ≤ B ^ 2 * (K : ℝ) ^ 2 := by nlinarith only [hμ_nn, hμ_le, hB_pos, hK_pos]
      have h2 : (d : ℝ) ^ 2 * (B ^ 2 * (K : ℝ) ^ 2) = (σ / 16) * (d : ℝ) * B := by
        dsimp [B]; field_simp [hd_pos.ne', hK_pos.ne']
      nlinarith only [h1, h2, sq_nonneg (d : ℝ)]
    have hdρ : (d : ℝ) * ρ = 1 - σ := mul_div_cancel₀ _ hd_pos.ne'
    have h1 : 4 * ρ ^ (k.val + 1) * ((1 + μ) ^ d - 1 - (d : ℝ) * μ) ≤
        4 * ρ ^ (k.val + 1) * ((σ / 16) * (d : ℝ) * B) :=
      mul_le_mul_of_nonneg_left (hpow.trans hμ2) (by positivity)
    rw [pow_succ'] at h1
    have h2 : 4 * (ρ * ρ ^ k.val) * ((σ / 16) * (d : ℝ) * B) =
        (σ * (1 - σ) / 4) * B * ρ ^ k.val := by
      calc _ = (σ / 4) * ((d : ℝ) * ρ) * B * ρ ^ k.val := by ring
        _ = (σ * (1 - σ) / 4) * B * ρ ^ k.val := by rw [hdρ]; ring
    have h3 : (σ * (1 - σ) / 4) * B * ρ ^ k.val ≤ (σ / 4) * B * ρ ^ k.val := by
      have hσ_le : σ * (1 - σ) / 4 ≤ σ / 4 := by nlinarith only [hσ0, hσ1]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hσ_le hB_pos.le) (pow_nonneg hρ_pos.le k.val)
    rw [pow_succ']
    linarith only [h1, h2, h3]
  -- Combine Case 1 + Case 2!
  have hstep_le : stepTailKD d K hK b_hi k ≤
      (∑ c : Fin d → Fin K, (∏ i : Fin d, w (c i)) *
        (∑ i : Fin d, if k.val + 1 ≤ (c i).val then (1 : ℝ) else 0)) +
      4 * ρ ^ (k.val + 1) * ((1 + μ) ^ d - 1 - (d : ℝ) * μ) := by
    unfold stepTailKD
    rw [← hT2_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    have hprod_nn : 0 ≤ ∏ i : Fin d, w (c i) := Finset.prod_nonneg fun i _ => hb_pmf (c i)
    have hmul := mul_le_mul_of_nonneg_left (hpt c) hprod_nn
    linarith only [hmul,
      show (∏ i : Fin d, w (c i)) * ((∑ i : Fin d, if k.val + 1 ≤ (c i).val then (1 : ℝ)
        else 0) + 4 * ρ ^ (k.val + 1) * ((∏ i : Fin d, (1 + Y (c i))) - 1 - ∑ i : Fin d, Y (c i))) =
      (∏ i : Fin d, w (c i)) * (∑ i : Fin d, if k.val + 1 ≤ (c i).val then (1 : ℝ) else 0) +
      4 * ρ ^ (k.val + 1) * ((∏ i : Fin d, w (c i)) *
        ((∏ i : Fin d, (1 + Y (c i))) - 1 - ∑ i : Fin d, Y (c i))) by ring]
  dsimp [v_hi]; simp only [Nat.ne_of_gt hk1, ↓reduceIte]
  have hslack : 0 ≤ (σ / 4) * B * ρ ^ k.val := by positivity
  have hsum_id : (1 - σ / 2) * B * ρ ^ k.val + (σ / 4) * B * ρ ^ k.val +
      (σ / 4) * B * ρ ^ k.val = B * ρ ^ k.val := by ring
  linarith only [hstep_le, hT1, hT2_le, hslack, hsum_id]

/-! ### Part IV: Flagship All-`d` Bessel-`J₀` Cusp Asymptotic Lower Bounds (`d ≥ 2`) -/

set_option maxHeartbeats 400000 in
-- Assembles K-state subsolution, geometric supersolution, and log-scale discretization bounds.
/-- **All-`d` Quantitative Bessel Cusp Asymptotic Solvability (`d ≥ 2`):** -/
theorem estimableD_bessel_cusp_asymptotic_all_d {d : ℕ} (hd : 2 ≤ d) {m t₀ ε : ℝ}
    (hm0 : 0 < m) (hm1 : m < 1) (ht0 : 0 < t₀) (hε : 0 < ε)
    (hH_le0 : cuspH m t₀ ≤ 0)
    (hInt_pos : ∀ t ∈ Set.Icc (0 : ℝ) t₀, 0 < cuspIntegrand m t) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q : ℝ, 0 < q → q < q₀ →
      ∀ p : ℝ, 0 ≤ p →
        p ≤ (1 - 1 / (d : ℝ)) - ((Real.log (d : ℝ) / (d : ℝ)) * t₀ + ε) / Real.log (1 / q) →
        EstimableD d p q := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  -- Find the exact zero `t₁ ∈ (0, t₀]` of `cuspH m` via IVT.
  have hH0 : 0 < cuspH m 0 := by rw [cuspH_zero]; exact hm0
  obtain ⟨t₁, ht₁_mem, hH_zero⟩ := intermediate_value_Icc' ht0.le
    (continuous_cuspH m).continuousOn ⟨hH_le0, hH0.le⟩
  have ht₁_pos : 0 < t₁ := by
    rcases eq_or_lt_of_le ht₁_mem.1 with h0 | hpos
    · exfalso; rw [← h0, cuspH_zero] at hH_zero; linarith
    · exact hpos
  have hInt_pos₁ : ∀ t ∈ Set.Icc (0 : ℝ) t₁, 0 < cuspIntegrand m t :=
    fun t ht => hInt_pos t ⟨ht.1, le_trans ht.2 ht₁_mem.2⟩
  -- Pick `η, σ ∈ (0, 1/4)` so `(1 + η) * (t₁ / d) * log (d / (1 - σ)) < (log d / d) * t₀ + ε/2`.
  set target : ℝ := (Real.log (d : ℝ) / (d : ℝ)) * t₀ + ε
  have hbase_le : (Real.log (d : ℝ) / (d : ℝ)) * t₁ ≤ (Real.log (d : ℝ) / (d : ℝ)) * t₀ :=
    mul_le_mul_of_nonneg_left ht₁_mem.2 (by positivity)
  set η : ℝ := min (1 / 4) (ε / (4 * (Real.log (d : ℝ) / (d : ℝ)) * t₁ + 4))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le : η ≤ 1 / 4 := min_le_left _ _
  have hη_eps : η * ((Real.log (d : ℝ) / (d : ℝ)) * t₁) ≤ ε / 4 := by
    have h1 : η ≤ ε / (4 * (Real.log (d : ℝ) / (d : ℝ)) * t₁ + 4) := min_le_right _ _
    have hden : 0 < 4 * (Real.log (d : ℝ) / (d : ℝ)) * t₁ + 4 := by positivity
    have h2 := (le_div_iff₀ hden).mp h1
    nlinarith [show (Real.log (d : ℝ) / (d : ℝ)) * t₁ ≥ 0 by positivity]
  set σ : ℝ := min (1 / 4) (ε * (d : ℝ) / (8 * (1 + η) * t₁ + 8))
  have hσ_pos : 0 < σ := lt_min (by norm_num) (by positivity)
  have hσ_lt1 : σ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hσ_le_half : σ ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have hlog_sig : Real.log (1 / (1 - σ)) ≤ 2 * σ := by
    have h1 : Real.log (1 / (1 - σ)) ≤ 1 / (1 - σ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos one_pos (by linarith))
    have h2 : 1 / (1 - σ) - 1 = σ / (1 - σ) := by
      field_simp [(show 1 - σ ≠ 0 by linarith)]; ring
    have h3 : σ / (1 - σ) ≤ 2 * σ := by rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hσ_eps : (1 + η) * (t₁ / (d : ℝ)) * Real.log (1 / (1 - σ)) ≤ ε / 4 := by
    have h1 : σ ≤ ε * (d : ℝ) / (8 * (1 + η) * t₁ + 8) := min_le_right _ _
    have h2 := (le_div_iff₀ (show 0 < 8 * (1 + η) * t₁ + 8 by positivity)).mp h1
    have h3 : (1 + η) * (t₁ / (d : ℝ)) * (2 * σ) ≤ ε / 4 := by
      rw [show (1 + η) * (t₁ / (d : ℝ)) * (2 * σ) = (2 * (1 + η) * t₁ * σ) / (d : ℝ) by ring,
        div_le_iff₀ hd_pos]
      nlinarith only [h2, hσ_pos, hε, hd_pos]
    exact (mul_le_mul_of_nonneg_left hlog_sig (by positivity)).trans h3
  set L_r : ℝ := Real.log ((d : ℝ) / (1 - σ))
  have hLr_eq : L_r = Real.log (d : ℝ) + Real.log (1 / (1 - σ)) := by
    dsimp [L_r]
    rw [show (d : ℝ) / (1 - σ) = (d : ℝ) * (1 / (1 - σ)) by ring,
      Real.log_mul hd_pos.ne' (div_pos one_pos (by linarith)).ne']
  have hLr_pos : 0 < L_r := by
    rw [hLr_eq]
    have : 0 ≤ Real.log (1 / (1 - σ)) :=
      Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
    linarith
  have hprod_lt : (1 + η) * (t₁ / (d : ℝ)) * L_r ≤ target - ε / 2 := by
    have h1 : (1 + η) * (t₁ / (d : ℝ)) * Real.log (d : ℝ) =
        (Real.log (d : ℝ) / (d : ℝ)) * t₁ + η * ((Real.log (d : ℝ) / (d : ℝ)) * t₁) := by ring
    rw [hLr_eq, mul_add, h1]; dsimp [target]
    linarith only [hbase_le, hη_eps, hσ_eps]
  obtain ⟨K₀, hK₀, hu_sub⟩ :=
    exists_gwKD_uLo_subsolution hd hm0 hm1 ht₁_pos hη_pos hH_zero hInt_pos₁
  -- Choose `K_min ≥ K₀` large enough that `v_hi 1 < u_lo 1` AND the `O(log K)` slack is `< ε / 2`.
  set A_q : ℝ := σ ^ 2 / (32 * (d : ℝ) ^ 2)
  have hAq_pos : 0 < A_q := by dsimp [A_q]; positivity
  set C_gap : ℝ := σ / (16 * (d : ℝ) ^ 2)
  have hgap_nat : ∃ K_g : ℕ, ∀ K : ℕ, K_g ≤ K →
      (σ / (16 * (d : ℝ) * (K : ℝ) ^ 2)) * ((1 - σ) / (d : ℝ)) < (t₁ * m / 2) / (K : ℝ) := by
    obtain ⟨Kg, hKg⟩ := exists_nat_gt (σ / (8 * (d : ℝ) * t₁ * m) + 1)
    refine ⟨max 2 Kg, fun K hK => ?_⟩
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    have hKg_le : (Kg : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right 2 Kg) hK)
    have hKgt : σ / (8 * (d : ℝ) * t₁ * m) < (K : ℝ) := by linarith only [hKg, hKg_le]
    have h1 : σ / (16 * (d : ℝ) * (K : ℝ) ^ 2) * ((1 - σ) / (d : ℝ)) ≤
        σ / (16 * (d : ℝ) * (K : ℝ) ^ 2) := by
      have : (1 - σ) / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr (by linarith)
      nlinarith [show 0 < σ / (16 * (d : ℝ) * (K : ℝ) ^ 2) by positivity]
    have h2 : σ / (16 * (d : ℝ) * (K : ℝ) ^ 2) < (t₁ * m / 2) / (K : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hKpos]
      have h3 := (div_lt_iff₀ (show 0 < 8 * (d : ℝ) * t₁ * m by positivity)).mp hKgt
      nlinarith only [h3, hKpos, hd_pos, ht₁_pos, hm0]
    linarith only [h1, h2]
  obtain ⟨K_g, hK_g⟩ := hgap_nat
  -- Ensure `2 * log (K + 1) + |log A_q| + L_r ≤ δ_rel * K * L_r` for `K ≥ K_L`:
  set δ_rel : ℝ := ε / (2 * ((1 + η) * (t₁ / (d : ℝ)) * L_r + 1))
  have hδ_rel_pos : 0 < δ_rel := by dsimp [δ_rel]; positivity
  have hK_log_ex : ∃ K_L : ℕ, ∀ K : ℕ, K_L ≤ K →
      2 * Real.log ((K : ℝ) + 1) + |Real.log A_q| + L_r ≤ δ_rel * (K : ℝ) * L_r := by
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt
      ((8 / (δ_rel * L_r) + 1) ^ 2 + 2 * (|Real.log A_q| + L_r + 1) / (δ_rel * L_r) + 1)
    refine ⟨max 4 N₁, fun K hK => ?_⟩
    have hK4 : (4 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left 4 N₁) hK)
    have hN1_le : (N₁ : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right 4 N₁) hK)
    have hK_gt : (8 / (δ_rel * L_r) + 1) ^ 2 +
        2 * (|Real.log A_q| + L_r + 1) / (δ_rel * L_r) < (K : ℝ) := by
      linarith only [hN₁, hN1_le]
    have hlogK : Real.log ((K : ℝ) + 1) ≤ 2 * Real.sqrt (K : ℝ) := by
      have h3 : Real.log ((K : ℝ) + 1) = 2 * Real.log (Real.sqrt ((K : ℝ) + 1)) := by
        have hsq : Real.sqrt ((K : ℝ) + 1) ^ 2 = (K : ℝ) + 1 := Real.sq_sqrt (by linarith)
        conv_lhs => rw [← hsq]
        rw [Real.log_pow]; push_cast; ring
      have h4 : Real.log (Real.sqrt ((K : ℝ) + 1)) ≤ Real.sqrt ((K : ℝ) + 1) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))
      have h6 : Real.sqrt ((K : ℝ) + 1) ≤ Real.sqrt (K : ℝ) + 1 := by
        have : (K : ℝ) + 1 ≤ (Real.sqrt (K : ℝ) + 1) ^ 2 := by
          rw [add_sq, Real.sq_sqrt (by linarith)]; nlinarith [Real.sqrt_nonneg (K : ℝ)]
        have := Real.sqrt_le_sqrt this
        rwa [Real.sqrt_sq (by positivity)] at this
      linarith
    have hK_sq : (8 / (δ_rel * L_r)) ^ 2 < (K : ℝ) := by
      have h1 : 0 ≤ 2 * (|Real.log A_q| + L_r + 1) / (δ_rel * L_r) := by positivity
      have h2 : (8 / (δ_rel * L_r)) ^ 2 ≤ (8 / (δ_rel * L_r) + 1) ^ 2 := by
        nlinarith [show 0 < 8 / (δ_rel * L_r) by positivity]
      linarith
    have hrt : 8 / (δ_rel * L_r) ≤ Real.sqrt (K : ℝ) := by
      have := Real.sqrt_le_sqrt hK_sq.le
      rwa [Real.sqrt_sq (by positivity)] at this
    have h4rt : 4 * Real.sqrt (K : ℝ) ≤ (δ_rel * L_r) * (K : ℝ) / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hrt (Real.sqrt_nonneg (K : ℝ))
      rw [Real.mul_self_sqrt (by linarith)] at hmul
      have hdiv := (div_le_iff₀ (show 0 < δ_rel * L_r by positivity)).mp
        (show 8 / (δ_rel * L_r) ≤ (K : ℝ) / Real.sqrt (K : ℝ) by
          rw [le_div_iff₀ (Real.sqrt_pos.mpr (by linarith))]; exact hmul)
      have h2 : 8 * Real.sqrt (K : ℝ) ≤ (K : ℝ) * (δ_rel * L_r) := by
        have := mul_le_mul_of_nonneg_right hmul (show 0 ≤ δ_rel * L_r by positivity)
        have hcan : 8 / (δ_rel * L_r) * Real.sqrt (K : ℝ) * (δ_rel * L_r) =
            8 * Real.sqrt (K : ℝ) := by field_simp [(show δ_rel * L_r ≠ 0 by positivity)]
        linarith
      linarith
    have hconst : |Real.log A_q| + L_r ≤ (δ_rel * L_r) * (K : ℝ) / 2 := by
      have h1 : 2 * (|Real.log A_q| + L_r + 1) / (δ_rel * L_r) < (K : ℝ) := by
        nlinarith [sq_nonneg (8 / (δ_rel * L_r) + 1)]
      have h2 := (div_lt_iff₀ (show 0 < δ_rel * L_r by positivity)).mp h1
      linarith
    linarith
  obtain ⟨K_L, hK_L⟩ := hK_log_ex
  set K_min : ℕ := max (max K₀ K_g) K_L
  have hK_min_ge2 : 2 ≤ K_min := le_trans hK₀ (le_trans (le_max_left _ _) (le_max_left _ _))
  let qSeq : ℕ → ℝ := fun K =>
    (σ ^ 2 / (32 * (d : ℝ) ^ 2 * (K : ℝ) ^ 2)) * ((1 - σ) / (d : ℝ)) ^ (K - 1)
  have hqSeq_pos : ∀ K : ℕ, 1 ≤ K → 0 < qSeq K := fun K hK1 => by
    dsimp [qSeq]
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    have hρ : 0 < (1 - σ) / (d : ℝ) := div_pos (by linarith) hd_pos
    positivity
  set q₀ : ℝ := min (1 / (2 * (d : ℝ))) (qSeq K_min)
  have hq₀_pos : 0 < q₀ := lt_min (by positivity) (hqSeq_pos K_min (by omega))
  refine ⟨q₀, hq₀_pos, fun q hq0 hq_lt p hp0 hp_le => ?_⟩
  have hq_lt_d : q < 1 / (2 * (d : ℝ)) := lt_of_lt_of_le hq_lt (min_le_left _ _)
  have hq_lt_seq : q < qSeq K_min := lt_of_lt_of_le hq_lt (min_le_right _ _)
  have hq_lt1 : q < 1 := by
    have : 1 / (2 * (d : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hlogq_pos : 0 < Real.log (1 / q) :=
    Real.log_pos ((one_lt_div hq0).mpr hq_lt1)
  -- Find the first index `m` where `qSeq (K_min + m) < q`.
  have hex_lt : ∃ m : ℕ, qSeq (K_min + m) < q := by
    have hρ_lt : (1 - σ) / (d : ℝ) < 1 / 2 := by rw [div_lt_iff₀ hd_pos]; linarith
    have hρ_nn : 0 ≤ (1 - σ) / (d : ℝ) := by positivity
    obtain ⟨m, hm⟩ :=
      exists_pow_lt_of_lt_one (div_pos hq0 hAq_pos) (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨m + 1, ?_⟩
    have hKm : (1 : ℝ) ≤ ((K_min + (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ K_min + (m + 1) by omega)
    have hsq : 1 ≤ ((K_min + (m + 1) : ℕ) : ℝ) ^ 2 := by nlinarith
    have hpow : ((1 - σ) / (d : ℝ)) ^ (K_min + (m + 1) - 1) ≤ (1 / 2 : ℝ) ^ m := by
      calc ((1 - σ) / (d : ℝ)) ^ (K_min + (m + 1) - 1)
          ≤ (1 / 2 : ℝ) ^ (K_min + (m + 1) - 1) := pow_le_pow_left₀ hρ_nn hρ_lt.le _
        _ ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hq_eq : qSeq (K_min + (m + 1)) =
        (A_q / ((K_min + (m + 1) : ℕ) : ℝ) ^ 2) * ((1 - σ) / (d : ℝ)) ^ (K_min + (m + 1) - 1) := by
      dsimp [qSeq, A_q]; ring
    rw [hq_eq]
    have hdiv_le : A_q / ((K_min + (m + 1) : ℕ) : ℝ) ^ 2 ≤ A_q :=
      div_le_self hAq_pos.le hsq
    have hlt_q : A_q * (1 / 2 : ℝ) ^ m < q := by
      have := (lt_div_iff₀ hAq_pos).mp hm; linarith
    calc (A_q / ((K_min + (m + 1) : ℕ) : ℝ) ^ 2) * ((1 - σ) / (d : ℝ)) ^ (K_min + (m + 1) - 1)
        ≤ A_q * (1 / 2 : ℝ) ^ m := mul_le_mul hdiv_le hpow (by positivity) hAq_pos.le
      _ < q := hlt_q
  classical
  let m_find : ℕ := Nat.find hex_lt
  have hm_spec : qSeq (K_min + m_find) < q := Nat.find_spec hex_lt
  have hm_pos : 1 ≤ m_find := by
    by_contra h0
    have hm0' : m_find = 0 := by omega
    rw [hm0', add_zero] at hm_spec; linarith
  set K : ℕ := K_min + m_find - 1
  have hK_ge_min : K_min ≤ K := by omega
  have hK_ge0 : K₀ ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK_ge_min
  have hK_ge_g : K_g ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK_ge_min
  have hK_ge_L : K_L ≤ K := le_trans (le_max_right _ _) hK_ge_min
  have hK_ge2 : 2 ≤ K := le_trans hK_min_ge2 hK_ge_min
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hq_le_K : q ≤ qSeq K := by
    have hmin := Nat.find_min hex_lt (show m_find - 1 < m_find by omega)
    rw [show K_min + (m_find - 1) = K by omega] at hmin
    exact le_of_not_gt hmin
  have hq_gt_K1 : qSeq (K + 1) < q := by
    rwa [show K + 1 = K_min + m_find by omega]
  -- Upper bound `log (1 / q) ≤ (1 + δ_rel) * K * L_r` from `qSeq (K + 1) < q`!
  have hlog_ub : Real.log (1 / q) ≤ (1 + δ_rel) * (K : ℝ) * L_r := by
    have hqK1_pos : 0 < qSeq (K + 1) := hqSeq_pos (K + 1) (by omega)
    have hinv_lt : 1 / q < 1 / qSeq (K + 1) := one_div_lt_one_div_of_lt hqK1_pos hq_gt_K1
    have hlog_lt : Real.log (1 / q) < Real.log (1 / qSeq (K + 1)) :=
      Real.log_lt_log (div_pos one_pos hq0) hinv_lt
    have hinv_eq : 1 / qSeq (K + 1) =
        (1 / A_q) * ((K : ℝ) + 1) ^ 2 * ((d : ℝ) / (1 - σ)) ^ K := by
      have hq_rew : qSeq (K + 1) =
          (A_q / ((K : ℝ) + 1) ^ 2) * ((1 - σ) / (d : ℝ)) ^ K := by
        dsimp [qSeq, A_q]; rw [Nat.cast_add, Nat.cast_one]
        field_simp [hd_pos.ne', (show (K : ℝ) + 1 ≠ 0 by positivity)]
      have hdiv_inv : ((1 - σ) / (d : ℝ)) ^ K * ((d : ℝ) / (1 - σ)) ^ K = 1 := by
        rw [← mul_pow]
        have : ((1 - σ) / (d : ℝ)) * ((d : ℝ) / (1 - σ)) = 1 := by
          field_simp [hd_pos.ne', (show 1 - σ ≠ 0 by linarith)]
        rw [this, one_pow]
      rw [div_eq_iff hqK1_pos.ne', hq_rew]
      have hAq_ne : A_q ≠ 0 := hAq_pos.ne'
      have hK1_ne : ((K : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      calc (1 : ℝ) = (1 / A_q * A_q) * (((K : ℝ) + 1) ^ 2 / ((K : ℝ) + 1) ^ 2) * 1 := by
            rw [one_div_mul_cancel hAq_ne, div_self hK1_ne]; ring
        _ = (1 / A_q * A_q) * (((K : ℝ) + 1) ^ 2 / ((K : ℝ) + 1) ^ 2) *
              (((1 - σ) / (d : ℝ)) ^ K * ((d : ℝ) / (1 - σ)) ^ K) := by rw [hdiv_inv]
        _ = (1 / A_q) * ((K : ℝ) + 1) ^ 2 * ((d : ℝ) / (1 - σ)) ^ K *
              (A_q / ((K : ℝ) + 1) ^ 2 * ((1 - σ) / (d : ℝ)) ^ K) := by ring
    have hlog_rhs : Real.log (1 / qSeq (K + 1)) =
        -Real.log A_q + 2 * Real.log ((K : ℝ) + 1) + (K : ℝ) * L_r := by
      rw [hinv_eq, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_div one_ne_zero hAq_pos.ne', Real.log_one, zero_sub,
        Real.log_pow, Real.log_pow]
      push_cast; rfl
    have hlogK := hK_L K hK_ge_L
    have habs : -Real.log A_q ≤ |Real.log A_q| := neg_le_abs _
    rw [hlog_rhs] at hlog_lt
    linarith only [hlog_lt, hlogK, habs, hLr_pos]
  -- Show `p ≤ p_K := (1 - 1 / d) - (1 + η) * t₁ / (d * K)`!
  set p_K : ℝ := (1 - 1 / (d : ℝ)) - (1 + η) * t₁ / ((d : ℝ) * (K : ℝ))
  have hp_le_pK : p ≤ p_K := by
    have hstep : (1 + η) * t₁ / ((d : ℝ) * (K : ℝ)) * Real.log (1 / q) ≤ target := by
      have h1 : (1 + η) * t₁ / ((d : ℝ) * (K : ℝ)) * Real.log (1 / q) ≤
          (1 + η) * t₁ / ((d : ℝ) * (K : ℝ)) * ((1 + δ_rel) * (K : ℝ) * L_r) :=
        mul_le_mul_of_nonneg_left hlog_ub (by positivity)
      have h2 : (1 + η) * t₁ / ((d : ℝ) * (K : ℝ)) * ((1 + δ_rel) * (K : ℝ) * L_r) =
          (1 + η) * (t₁ / (d : ℝ)) * L_r + δ_rel * ((1 + η) * (t₁ / (d : ℝ)) * L_r) := by
        field_simp [hd_pos.ne', hK_pos.ne']
      have h3 : δ_rel * ((1 + η) * (t₁ / (d : ℝ)) * L_r) ≤ ε / 2 := by
        dsimp [δ_rel]
        have hden : 0 < 2 * ((1 + η) * (t₁ / (d : ℝ)) * L_r + 1) := by positivity
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]
        linarith only [hε]
      linarith only [h1, h2, h3, hprod_lt]
    have hdiv : (1 + η) * t₁ / ((d : ℝ) * (K : ℝ)) ≤ target / Real.log (1 / q) :=
      (le_div_iff₀ hlogq_pos).mpr hstep
    dsimp [p_K, target] at hdiv ⊢
    linarith only [hp_le, hdiv]
  -- Assemble the `u_lo` + `v_hi` `K`-state gravity-well certificate at `(p_K, q)`!
  obtain ⟨hpK0, hpK_lt, hu0, hu_le1, hu_pmf, hu_step, hu1_ge⟩ := hu_sub K hK_ge0
  obtain ⟨hv0, hv_nn, hv_pmf, hv_step, hv1_eq⟩ :=
    gwKD_vHi_supersolution hd hK_ge2 hσ_pos hσ_lt1 hq0.le hq_le_K
  have hgap : (if (⟨1, by omega⟩ : Fin K).val = 0 then 1 else
      (σ / (16 * (d : ℝ) * (K : ℝ) ^ 2)) * ((1 - σ) / (d : ℝ)) ^ (⟨1, by omega⟩ : Fin K).val) <
      (if (⟨1, by omega⟩ : Fin K).val = 0 then 1 else
        (2 * (d : ℝ) / ((d : ℝ) - 1)) * (t₁ / (K : ℝ)) *
          ((1 + η / 2) / (1 + (1 + η) * (t₁ / (K : ℝ))) ^ 2) *
          cuspH m (((⟨1, by omega⟩ : Fin K).val : ℝ) * (t₁ / (K : ℝ)))) := by
    have hlt := hK_g K hK_ge_g
    have hv1' : (if (⟨1, by omega⟩ : Fin K).val = 0 then 1 else
        (σ / (16 * (d : ℝ) * (K : ℝ) ^ 2)) * ((1 - σ) / (d : ℝ)) ^ (⟨1, by omega⟩ : Fin K).val) =
        (σ / (16 * (d : ℝ) * (K : ℝ) ^ 2)) * ((1 - σ) / (d : ℝ)) := hv1_eq
    rw [hv1']
    exact lt_of_lt_of_le hlt hu1_ge
  have hpK_add_q : p_K + q ≤ 1 := by
    have h1 : 1 / (2 * (d : ℝ)) ≤ 1 / (d : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hd_pos]; linarith
    linarith
  have hest_K : EstimableD d p_K q :=
    estimableD_of_gwKD_certificate d K hK_ge2 hpK0.le (by linarith) hq0.le hq_lt1.le
      _ _ hu0 hu_le1 hu_pmf hu_step hv0 hv_nn hv_pmf hv_step hgap
  exact estimableD_mono hp0 hq0.le hp_le_pK le_rfl hpK_add_q hest_K

/-- **All-`d` Asymptotic `pCritD d q` Lower Bound (General `cuspH` Profile, `d ≥ 2`):** -/
theorem pCritD_bessel_cusp_lower_bound_all_d {d : ℕ} (hd : 2 ≤ d) {m t₀ ε : ℝ}
    (hm0 : 0 < m) (hm1 : m < 1) (ht0 : 0 < t₀) (hε : 0 < ε)
    (hH_le0 : cuspH m t₀ ≤ 0)
    (hInt_pos : ∀ t ∈ Set.Icc (0 : ℝ) t₀, 0 < cuspIntegrand m t) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q : ℝ, 0 < q → q < q₀ →
      (1 - 1 / (d : ℝ)) - ((Real.log (d : ℝ) / (d : ℝ)) * t₀ + ε) / Real.log (1 / q) ≤
        pCritD d q ∧
      ((1 - 1 / (d : ℝ)) - pCritD d q) * Real.log (1 / q) ≤
        (Real.log (d : ℝ) / (d : ℝ)) * t₀ + ε := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  obtain ⟨q₁, hq₁_pos, hest⟩ :=
    estimableD_bessel_cusp_asymptotic_all_d hd hm0 hm1 ht0 hε hH_le0 hInt_pos
  set C : ℝ := (Real.log (d : ℝ) / (d : ℝ)) * t₀ + ε
  have hC_pos : 0 < C := by dsimp [C]; positivity
  set q₀ : ℝ := min q₁ (min (1 / (2 * (d : ℝ))) (Real.exp (-(2 * C + 1))))
  have hq₀_pos : 0 < q₀ := lt_min hq₁_pos (lt_min (by positivity) (Real.exp_pos _))
  refine ⟨q₀, hq₀_pos, fun q hq0 hq_lt => ?_⟩
  have hq_lt1 : q < q₁ := lt_of_lt_of_le hq_lt (min_le_left _ _)
  have hq_lt_d : q < 1 / (2 * (d : ℝ)) :=
    lt_of_lt_of_le hq_lt (le_trans (min_le_right _ _) (min_le_left _ _))
  have hq_lt_exp : q < Real.exp (-(2 * C + 1)) :=
    lt_of_lt_of_le hq_lt (le_trans (min_le_right _ _) (min_le_right _ _))
  have hL_gt : 2 * C + 1 < Real.log (1 / q) := by
    have h1 : Real.exp (2 * C + 1) < 1 / q := by
      rw [lt_div_iff₀ hq0]
      have hmul := mul_lt_mul_of_pos_right hq_lt_exp (Real.exp_pos (2 * C + 1))
      have hexp : Real.exp (-(2 * C + 1)) * Real.exp (2 * C + 1) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linarith
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos (2 * C + 1)) h1
  have hL_pos : 0 < Real.log (1 / q) := by linarith
  set p_test : ℝ := (1 - 1 / (d : ℝ)) - C / Real.log (1 / q)
  have hp_nn : 0 ≤ p_test := by
    have hdiv : C / Real.log (1 / q) ≤ 1 / 2 := by rw [div_le_iff₀ hL_pos]; linarith
    have hinv : 1 / (d : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hd_pos (by norm_num)]; linarith
    dsimp [p_test]; linarith
  have hp_le_1mq : p_test ≤ 1 - q := by
    have hdiv_nn : 0 ≤ C / Real.log (1 / q) := by positivity
    have hinv : 1 / (2 * (d : ℝ)) ≤ 1 / (d : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hd_pos]; linarith
    dsimp [p_test]; linarith
  have hmem : p_test ∈ {p : ℝ | 0 ≤ p ∧ p ≤ 1 - q ∧ EstimableD d p q} :=
    ⟨hp_nn, hp_le_1mq, hest q hq0 hq_lt1 p_test hp_nn le_rfl⟩
  have hbdd : BddAbove {p : ℝ | 0 ≤ p ∧ p ≤ 1 - q ∧ EstimableD d p q} :=
    ⟨1 - q, fun _ hp => hp.2.1⟩
  have hle_pCrit : p_test ≤ pCritD d q := le_csSup hbdd hmem
  refine ⟨hle_pCrit, ?_⟩
  have hsub : (1 - 1 / (d : ℝ)) - pCritD d q ≤ C / Real.log (1 / q) := by
    dsimp [p_test] at hle_pCrit; linarith
  exact (le_div_iff₀ hL_pos).mp hsub

/-- **UNCONDITIONAL ALL-`d` BESSEL FOLD `pCritD d q` ASYMPTOTIC LOWER BOUND (`d ≥ 2`):**
Proves rigorously for EVERY `d ≥ 2` that
`limsup_{q → 0⁺} ((1 - 1/d) - pCritD d q) * ln(1/q) ≤ γ_crit^(d)`,
where `γ_crit^(d) = (j01 * ln d) / (2 * d * √(mStar * (1 - mStar)))`. -/
theorem pCritD_bessel_fold_lower_bound_all_d {d : ℕ} (hd : 2 ≤ d) :
    ∃ j01 ∈ Set.Ioo (240 / 100 : ℝ) (241 / 100),
      besselJ0 j01 = 0 ∧
      ∃ mStar ∈ Set.Ioo (1 / 2 : ℝ) (4 / 5),
        cuspH mStar (j01 / (2 * Real.sqrt (mStar * (1 - mStar)))) = 0 ∧
        let γ_crit : ℝ :=
          (j01 * Real.log (d : ℝ)) / (2 * (d : ℝ) * Real.sqrt (mStar * (1 - mStar)))
        ∀ ε : ℝ, 0 < ε →
          ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q : ℝ, 0 < q → q < q₀ →
            (1 - 1 / (d : ℝ)) - (γ_crit + ε) / Real.log (1 / q) ≤ pCritD d q ∧
            ((1 - 1 / (d : ℝ)) - pCritD d q) * Real.log (1 / q) ≤ γ_crit + ε := by
  obtain ⟨j01, hj_mem, hj_zero, _, _, mStar, hm_mem, hH_zero, _, _, _, hInt_pos⟩ :=
    bessel_fold_exists
  refine ⟨j01, hj_mem, hj_zero, mStar, hm_mem, hH_zero, ?_⟩
  dsimp only
  intro ε hε
  set t0Star : ℝ := j01 / (2 * Real.sqrt (mStar * (1 - mStar)))
  have hm0 : 0 < mStar := by linarith [hm_mem.1]
  have hm1 : mStar < 1 := by linarith [hm_mem.2]
  have hsq_pos : 0 < Real.sqrt (mStar * (1 - mStar)) := Real.sqrt_pos.mpr (by nlinarith)
  have ht0_pos : 0 < t0Star := div_pos (by linarith [hj_mem.1]) (by positivity)
  have hγ_eq : (Real.log (d : ℝ) / (d : ℝ)) * t0Star =
      (j01 * Real.log (d : ℝ)) / (2 * (d : ℝ) * Real.sqrt (mStar * (1 - mStar))) := by
    dsimp [t0Star]; ring
  rw [← hγ_eq]
  exact pCritD_bessel_cusp_lower_bound_all_d hd hm0 hm1 ht0_pos hε (le_of_eq hH_zero) hInt_pos

end CataloguedProofsAllD.CuspBesselLowerAllD

