/-
Copyright (c) 2026 Root-Bit Estimation Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Root-Bit Estimation Project
-/
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import CurvedPhaseBoundary.ForwardKLCuspUpper

/-!
# Unconditional Non-Algebraicity and Non-D-Finiteness of `pCrit`

This module is completely self-contained (importing only `Mathlib` and
`Transcendence.ForwardKLCuspUpper`).

We prove unconditionally, by completely elementary methods (zero Puiseux series,
zero Hukuhara–Turrittin sectorial theory, zero complex analysis):
1. `not_algebraic_of_log_sandwich`: any function `y` sandwiched between `c₁ / log(1/q)`
   and `c₂ / log(1/q)` as `q → 0⁺` satisfies no nontrivial bivariate polynomial equation
   over `ℝ` on any `(0, δ)`.
2. `not_dFinite_of_log_sandwich`: any function `f` such that `1/2 - f(q)` is sandwiched
   between `c₁ / log(1/q)` and `c₂ / log(1/q)` as `q → 0⁺` satisfies no nontrivial linear
   ODE of ANY order `r` with polynomial coefficients (regular OR irregular singular points)
   on any `(0, δ)`. The proof uses the change of variables `q = exp (-x)` together with
   integration by parts against an explicit stretched `m`-fold moving-average polynomial bump.
3. `pCrit_not_algebraic_and_not_dFinite_of_cusp_lower`: combining the unconditional
   Forward-KL cusp upper bound `pCrit_le_half_sub_quarter_log` with any `O(1/log(1/q))`
   lower bound on `pCrit`, `pCrit` is neither algebraic nor D-finite on any `(0, δ)`.
-/

namespace Transcendence

open scoped BigOperators
open Polynomial MeasureTheory

/-! ## 1. Algebraic and D-Finite Predicates on `(0, δ)` -/

/-- `f` is algebraic on `(0, δ)` if it satisfies a nontrivial bivariate polynomial equation
`P(q, f(q)) = 0` over `ℝ` for all `q ∈ (0, δ)`. -/
def IsAlgebraicOn (f : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∃ P : Polynomial (Polynomial ℝ), P ≠ 0 ∧
    ∀ q, 0 < q → q < δ → Polynomial.eval₂ (Polynomial.evalRingHom q) (f q) P = 0

/-- `f` is D-finite (holonomic) on `(0, δ)` if it is `C^r` on `(0, δ)` and satisfies a
nontrivial linear homogeneous ODE of order `r` with polynomial coefficients. -/
def IsDFiniteOn (f : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∃ (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ),
    (∃ i, P i ≠ 0) ∧
    ContDiffOn ℝ r f (Set.Ioo 0 δ) ∧
    ∀ q ∈ Set.Ioo 0 δ, ∑ j : Fin (r + 1), (P j).eval q * iteratedDeriv j f q = 0

/-- Auxiliary inhomogeneous linear ODE predicate for `y(q) = 1/2 - f(q)`. -/
def SatisfiesInhomLinearODE (y : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∃ (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ) (R : Polynomial ℝ),
    (∃ i, P i ≠ 0) ∧
    ContDiffOn ℝ r y (Set.Ioo 0 δ) ∧
    ∀ q ∈ Set.Ioo 0 δ, ∑ j : Fin (r + 1), (P j).eval q * iteratedDeriv j y q = R.eval q

lemma isAlgebraicOn_half_sub {f : ℝ → ℝ} {δ : ℝ} (h : IsAlgebraicOn f δ) :
    IsAlgebraicOn (fun q => 1 / 2 - f q) δ := by
  obtain ⟨P, hP0, hP⟩ := h
  let G : Polynomial (Polynomial ℝ) := Polynomial.C (Polynomial.C (1 / 2 : ℝ)) - Polynomial.X
  refine ⟨P.comp G, ?_, ?_⟩
  · intro hcomp
    have hGG : G.comp G = Polynomial.X := by
      simp [G, Polynomial.sub_comp, Polynomial.C_comp, Polynomial.X_comp]
    have hback : (P.comp G).comp G = P := by
      rw [Polynomial.comp_assoc, hGG, Polynomial.comp_X]
    rw [hcomp, Polynomial.zero_comp] at hback
    exact hP0 hback.symm
  · intro q hq0 hqδ
    rw [Polynomial.eval₂_comp]
    have hG : Polynomial.eval₂ (Polynomial.evalRingHom q) (1 / 2 - f q) G = f q := by
      simp [G, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_X]
    rw [hG]
    exact hP q hq0 hqδ

lemma iteratedDeriv_const_sub {f : ℝ → ℝ} {c q : ℝ} {δ : ℝ} (hq : q ∈ Set.Ioo 0 δ)
    (k : ℕ) :
    iteratedDeriv k (fun t => c - f t) q =
      if k = 0 then c - f q else -iteratedDeriv k f q := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have heq : iteratedDeriv k (fun t => c - f t) =ᶠ[nhds q]
          (if k = 0 then fun t => c - f t else fun t => -iteratedDeriv k f t) := by
        filter_upwards [isOpen_Ioo.mem_nhds hq] with t ht
        split_ifs with hk
        · subst hk; simp
        · simpa [hk] using ih ht
      rw [heq.deriv_eq]
      split_ifs with hk
      · subst hk
        change deriv (fun t => c - f t) q = -deriv f q
        rw [show (fun t => c - f t) = fun t => c + (-f t) by ext t; ring]
        rw [deriv_const_add]
        exact deriv.fun_neg
      · exact deriv.fun_neg

lemma satisfiesInhomLinearODE_half_sub {f : ℝ → ℝ} {δ : ℝ} (h : IsDFiniteOn f δ) :
    SatisfiesInhomLinearODE (fun q => 1 / 2 - f q) δ := by
  obtain ⟨r, P, hP0, hcd, hode⟩ := h
  refine ⟨r, P, Polynomial.C (1 / 2 : ℝ) * P 0, hP0, contDiffOn_const.sub hcd, ?_⟩
  intro q hq
  have hsum : ∑ j : Fin (r + 1), (P j).eval q * iteratedDeriv j (fun t => 1 / 2 - f t) q =
      (P 0).eval q * (1 / 2 - f q) +
      ∑ j ∈ Finset.univ.erase (0 : Fin (r + 1)),
        (P j).eval q * (-iteratedDeriv j f q) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (r + 1)))]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : (j : ℕ) ≠ 0 := fun hz => (Finset.mem_erase.mp hj).1 (Fin.ext hz)
    rw [iteratedDeriv_const_sub hq j]
    simp [hne]
  have hode_split : (P 0).eval q * f q +
      ∑ j ∈ Finset.univ.erase (0 : Fin (r + 1)),
        (P j).eval q * iteratedDeriv j f q = 0 := by
    have h0 := hode q hq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (r + 1)))] at h0
    simpa only [Fin.val_zero, iteratedDeriv_zero] using h0
  have hneg : ∑ j ∈ Finset.univ.erase (0 : Fin (r + 1)),
      (P j).eval q * (-iteratedDeriv j f q) =
      - ∑ j ∈ Finset.univ.erase (0 : Fin (r + 1)),
        (P j).eval q * iteratedDeriv j f q := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum, hneg]
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  linarith

/-! ## 2. Small Calculus & Integration Helpers -/

lemma continuousOn_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
      have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [h1]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma intervalIntegrable_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert c s hc ih =>
      have h1 : (fun x => ∑ i ∈ insert c s, f i x) = fun x => f c x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert hc
      rw [h1]
      exact (hf c (Finset.mem_insert_self c s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma integral_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert c s hc ih =>
      have h1 : (fun x => ∑ i ∈ insert c s, f i x) = fun x => f c x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert hc
      rw [h1, Finset.sum_insert hc]
      have hs := intervalIntegrable_sum_finset s fun i hi => hf i (Finset.mem_insert_of_mem hi)
      rw [intervalIntegral.integral_add (hf c (Finset.mem_insert_self c s)) hs,
          ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma integral_eq_zero_of_uIoc {f : ℝ → ℝ} {a b : ℝ}
    (h : ∀ x ∈ Set.uIoc a b, f x = 0) : ∫ x in a..b, f x = 0 := by
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall h)]
  simp

lemma contDiffOn_iteratedDeriv_open {u : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {n : ℕ}
    (hu : ContDiffOn ℝ n u U) :
    ∀ k ≤ n, ContDiffOn ℝ ((n - k : ℕ) : WithTop ℕ∞) (iteratedDeriv k u) U := by
  intro k
  induction k with
  | zero => intro _; simpa using hu
  | succ k ih =>
      intro hk
      have hprev : ContDiffOn ℝ ((n - k : ℕ) : WithTop ℕ∞) (iteratedDeriv k u) U :=
        ih (Nat.le_of_succ_le hk)
      have hsucc : ((n - k : ℕ) : WithTop ℕ∞) = ((n - (k + 1) : ℕ) : WithTop ℕ∞) + 1 := by
        have hnat : n - k = (n - (k + 1)) + 1 := by omega
        rw [hnat, Nat.cast_add, Nat.cast_one]
      rw [hsucc] at hprev
      have hrew : iteratedDeriv (k + 1) u = deriv (iteratedDeriv k u) := by
        ext x; rw [iteratedDeriv_succ]
      rw [hrew]
      exact hprev.deriv_of_isOpen hU (by norm_num)

lemma continuousOn_iteratedDeriv_open {u : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {n k : ℕ}
    (hu : ContDiffOn ℝ n u U) (hk : k ≤ n) :
    ContinuousOn (iteratedDeriv k u) U :=
  (contDiffOn_iteratedDeriv_open hU hu k hk).continuousOn

lemma differentiableAt_iteratedDeriv_open {u : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {n k : ℕ}
    (hu : ContDiffOn ℝ n u U) (hk : k < n) {x : ℝ} (hx : x ∈ U) :
    DifferentiableAt ℝ (iteratedDeriv k u) x := by
  have hcd := contDiffOn_iteratedDeriv_open hU hu k hk.le
  have hne0 : ((n - k : ℕ) : WithTop ℕ∞) ≠ 0 := by
    have : n - k ≠ 0 := by omega
    exact_mod_cast this
  exact (hcd.differentiableOn hne0).differentiableAt (hU.mem_nhds hx)

/-! ## 3. Elementary Exponential-Decay and Non-Algebraicity Lemmas -/

/-- Explicit elementary decay bound: `x^k * exp (-c * x) ≤ (k + 1)! / (c^(k + 1) * x)`
for all `k : ℕ`, `c > 0`, `x > 0`. -/
lemma pow_mul_exp_neg_le (k : ℕ) {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    x ^ k * Real.exp (-c * x) ≤ (Nat.factorial (k + 1) : ℝ) / (c ^ (k + 1) * x) := by
  have hcx : 0 ≤ c * x := (mul_pos hc hx).le
  have hsum := Real.sum_le_exp_of_nonneg hcx (k + 2)
  have hterm : (c * x) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) ≤
      ∑ i ∈ Finset.range (k + 2), (c * x) ^ i / (Nat.factorial i : ℝ) :=
    Finset.single_le_sum (f := fun i => (c * x) ^ i / (Nat.factorial i : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self (k + 1)))
  have hle : (c * x) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) ≤ Real.exp (c * x) :=
    le_trans hterm hsum
  have hfac_pos : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ) := by positivity
  have hcx_pos : 0 < c ^ (k + 1) * x := mul_pos (pow_pos hc _) hx
  rw [show -c * x = -(c * x) by ring, Real.exp_neg, le_div_iff₀ hcx_pos]
  have hmul : x ^ k * (Real.exp (c * x))⁻¹ * (c ^ (k + 1) * x) =
      (c * x) ^ (k + 1) / Real.exp (c * x) := by
    rw [mul_pow, pow_succ, div_eq_mul_inv]
    ring
  rw [hmul, div_le_iff₀ (Real.exp_pos _)]
  have := (div_le_iff₀ hfac_pos).mp hle
  linarith

/-- **Elementary Non-Algebraicity Theorem:** Any function `y` sandwiched between
`c₁ / log(1/q)` and `c₂ / log(1/q)` as `q → 0⁺` is NOT algebraic on `(0, δ)`. -/
theorem not_algebraic_of_log_sandwich {y : ℝ → ℝ} {δ c₁ c₂ q₀ : ℝ}
    (hδ : 0 < δ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hq₀ : 0 < q₀)
    (hsand : ∀ q, 0 < q → q < q₀ → c₁ / Real.log (1 / q) ≤ y q ∧ y q ≤ c₂ / Real.log (1 / q)) :
    ¬ IsAlgebraicOn y δ := by
  rintro ⟨P, hP0, hP⟩
  let S : Finset (ℕ × ℕ) :=
    P.support.biUnion fun k => (P.coeff k).support.image fun j => (k, j)
  have hS_ne : S.Nonempty := by
    obtain ⟨k, hk⟩ := Polynomial.support_nonempty.mpr hP0
    have hck : P.coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk
    obtain ⟨j, hj⟩ := Polynomial.support_nonempty.mpr hck
    exact ⟨(k, j), Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩⟩
  let Jset : Finset ℕ := S.image Prod.snd
  have hJ_ne : Jset.Nonempty := hS_ne.image _
  let j₀ : ℕ := Jset.min' hJ_ne
  have hj₀_le : ∀ p ∈ S, j₀ ≤ p.2 := fun p hp =>
    Finset.min'_le Jset p.2 (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  let S₀ : Finset (ℕ × ℕ) := S.filter (fun p => p.2 = j₀)
  have hS₀_ne : S₀.Nonempty := by
    have hj₀_mem : j₀ ∈ Jset := Finset.min'_mem Jset hJ_ne
    obtain ⟨p, hpS, hp2⟩ := Finset.mem_image.mp hj₀_mem
    exact ⟨p, Finset.mem_filter.mpr ⟨hpS, hp2⟩⟩
  let Kset : Finset ℕ := S₀.image Prod.fst
  have hK_ne : Kset.Nonempty := hS₀_ne.image _
  let k₀ : ℕ := Kset.min' hK_ne
  have hk₀_mem : (k₀, j₀) ∈ S := by
    have hmem : k₀ ∈ Kset := Finset.min'_mem Kset hK_ne
    obtain ⟨p, hpS₀, hp1⟩ := Finset.mem_image.mp hmem
    obtain ⟨hpS, hp2⟩ := Finset.mem_filter.mp hpS₀
    have : p = (k₀, j₀) := Prod.ext hp1 hp2
    rwa [← this]
  have hk₀_le : ∀ p ∈ S, p.2 = j₀ → k₀ ≤ p.1 := fun p hpS hp2 =>
    Finset.min'_le Kset p.1 (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, hp2⟩, rfl⟩)
  let a : ℕ × ℕ → ℝ := fun p => (P.coeff p.1).coeff p.2
  have ha₀_ne : a (k₀, j₀) ≠ 0 := by
    obtain ⟨k, _, hjmem⟩ := Finset.mem_biUnion.mp hk₀_mem
    obtain ⟨j, hj, hpair⟩ := Finset.mem_image.mp hjmem
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    exact Polynomial.mem_support_iff.mp hj
  have ha₀_pos : 0 < |a (k₀, j₀)| := abs_pos.mpr ha₀_ne
  have heval_sum : ∀ q : ℝ,
      Polynomial.eval₂ (Polynomial.evalRingHom q) (y q) P =
        ∑ p ∈ S, a p * q ^ p.2 * (y q) ^ p.1 := by
    intro q
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    have h1 : ∀ k ∈ P.support,
        (Polynomial.evalRingHom q) (P.coeff k) * (y q) ^ k =
          ∑ j ∈ (P.coeff k).support, (P.coeff k).coeff j * q ^ j * (y q) ^ k := by
      intro k _
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
    rw [Finset.sum_congr rfl h1]
    have hdisj : (P.support : Set ℕ).PairwiseDisjoint
        (fun k => (P.coeff k).support.image fun j => (k, j)) := by
      intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp2
      exact hne (Prod.mk.inj h2).1.symm
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_image (fun j₁ _ j₂ _ h => (Prod.mk.inj h).2)]
  let Cterm : ℕ × ℕ → ℝ := fun p =>
    |a p| * (if p.2 = j₀ then c₂ ^ (p.1 - k₀)
             else c₂ ^ p.1 / c₁ ^ k₀ * (Nat.factorial (k₀ + 1) : ℝ))
  let Ctot : ℝ := ∑ p ∈ S.erase (k₀, j₀), Cterm p
  let x : ℝ := max (max 1 (Real.log (1 / δ) + 1))
    (max (Real.log (1 / q₀) + 1) (2 * Ctot / |a (k₀, j₀)| + 1))
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) (le_max_left _ _)
  have hxpos : 0 < x := by linarith
  have hxδ : Real.log (1 / δ) < x := by
    have : Real.log (1 / δ) + 1 ≤ x := le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  have hxq₀ : Real.log (1 / q₀) < x := by
    have : Real.log (1 / q₀) + 1 ≤ x := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  have hxC : 2 * Ctot / |a (k₀, j₀)| < x := by
    have : 2 * Ctot / |a (k₀, j₀)| + 1 ≤ x := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  let q : ℝ := Real.exp (-x)
  have hqpos : 0 < q := Real.exp_pos _
  have hqδ : q < δ := by
    have h1 : 1 / δ < Real.exp x := by
      have := Real.exp_lt_exp.mpr hxδ; rwa [Real.exp_log (div_pos one_pos hδ)] at this
    have h2 := (div_lt_iff₀ hδ).mp h1
    rw [show q = (Real.exp x)⁻¹ from Real.exp_neg x]
    have := mul_lt_mul_of_pos_left h2 (inv_pos.mpr (Real.exp_pos x))
    rwa [inv_mul_cancel_left₀ (Real.exp_pos x).ne', mul_one] at this
  have hqq₀ : q < q₀ := by
    have h1 : 1 / q₀ < Real.exp x := by
      have := Real.exp_lt_exp.mpr hxq₀; rwa [Real.exp_log (div_pos one_pos hq₀)] at this
    have h2 := (div_lt_iff₀ hq₀).mp h1
    rw [show q = (Real.exp x)⁻¹ from Real.exp_neg x]
    have := mul_lt_mul_of_pos_left h2 (inv_pos.mpr (Real.exp_pos x))
    rwa [inv_mul_cancel_left₀ (Real.exp_pos x).ne', mul_one] at this
  have hlogq : Real.log (1 / q) = x := by
    have : 1 / q = Real.exp x := by simp [q, Real.exp_neg]
    rw [this, Real.log_exp]
  obtain ⟨hy_lo, hy_hi⟩ := hsand q hqpos hqq₀
  rw [hlogq] at hy_lo hy_hi
  have hy_pos : 0 < y q := lt_of_lt_of_le (div_pos hc₁ hxpos) hy_lo
  have hzero : ∑ p ∈ S, a p * q ^ p.2 * (y q) ^ p.1 = 0 := by
    rw [← heval_sum q]; exact hP q hqpos hqδ
  have hdiv : ∑ p ∈ S, a p * (q ^ p.2 / q ^ j₀) * ((y q) ^ p.1 / (y q) ^ k₀) = 0 := by
    have h1 : (∑ p ∈ S, a p * q ^ p.2 * (y q) ^ p.1) / (q ^ j₀ * (y q) ^ k₀) = 0 := by
      rw [hzero, zero_div]
    rw [Finset.sum_div] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [← Finset.add_sum_erase _ _ hk₀_mem] at hdiv
  have hlead : a (k₀, j₀) * (q ^ j₀ / q ^ j₀) * ((y q) ^ k₀ / (y q) ^ k₀) = a (k₀, j₀) := by
    rw [div_self (pow_pos hqpos _).ne', div_self (pow_pos hy_pos _).ne', mul_one, mul_one]
  rw [hlead] at hdiv
  have hbound : |a (k₀, j₀)| ≤ Ctot / x := by
    have heq : a (k₀, j₀) =
        - ∑ p ∈ S.erase (k₀, j₀), a p * (q ^ p.2 / q ^ j₀) * ((y q) ^ p.1 / (y q) ^ k₀) := by
      linarith
    rw [heq, abs_neg]
    calc |∑ p ∈ S.erase (k₀, j₀), a p * (q ^ p.2 / q ^ j₀) * ((y q) ^ p.1 / (y q) ^ k₀)|
        ≤ ∑ p ∈ S.erase (k₀, j₀), |a p * (q ^ p.2 / q ^ j₀) * ((y q) ^ p.1 / (y q) ^ k₀)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ S.erase (k₀, j₀), Cterm p / x := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hp_ne, hpS⟩ := Finset.mem_erase.mp hp
          have hj_le : j₀ ≤ p.2 := hj₀_le p hpS
          rw [abs_mul, abs_mul, abs_of_pos (div_pos (pow_pos hqpos _) (pow_pos hqpos _)),
              abs_of_pos (div_pos (pow_pos hy_pos _) (pow_pos hy_pos _))]
          have hqpow : q ^ p.2 / q ^ j₀ = q ^ (p.2 - j₀) := by
            rw [div_eq_mul_inv, ← pow_sub₀ q hqpos.ne' hj_le]
          rw [hqpow, mul_assoc]
          simp only [Cterm]
          rw [mul_div_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          by_cases hj_eq : p.2 = j₀
          · simp only [hj_eq, ↓reduceIte, Nat.sub_self, pow_zero, one_mul]
            have hk_le : k₀ ≤ p.1 := hk₀_le p hpS hj_eq
            have hk_lt : k₀ < p.1 := by
              rcases eq_or_lt_of_le hk_le with he | hl
              · exfalso; exact hp_ne (Prod.ext he.symm hj_eq)
              · exact hl
            have hsub_pos : 1 ≤ p.1 - k₀ := Nat.sub_pos_of_lt hk_lt
            have hypow : (y q) ^ p.1 / (y q) ^ k₀ = (y q) ^ (p.1 - k₀) := by
              rw [div_eq_mul_inv, ← pow_sub₀ (y q) hy_pos.ne' hk_le]
            rw [hypow]
            have hle1 : (y q) ^ (p.1 - k₀) ≤ (c₂ / x) ^ (p.1 - k₀) :=
              pow_le_pow_left₀ hy_pos.le hy_hi _
            rw [div_pow] at hle1
            have hxpow : x ≤ x ^ (p.1 - k₀) := by
              calc x = x ^ 1 := (pow_one x).symm
                _ ≤ x ^ (p.1 - k₀) := pow_le_pow_right₀ hx1 hsub_pos
            exact le_trans hle1 (div_le_div_of_nonneg_left (pow_nonneg hc₂.le _) hxpos hxpow)
          · simp only [hj_eq, ↓reduceIte]
            have hj_gt : j₀ < p.2 := lt_of_le_of_ne hj_le (Ne.symm hj_eq)
            have hq_le1 : q ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            have hqpow_le : q ^ (p.2 - j₀) ≤ q := by
              have h1 : 1 ≤ p.2 - j₀ := Nat.sub_pos_of_lt hj_gt
              calc q ^ (p.2 - j₀) ≤ q ^ 1 := pow_le_pow_of_le_one hqpos.le hq_le1 h1
                _ = q := pow_one q
            have hy_le_c2 : y q ≤ c₂ := le_trans hy_hi (div_le_self hc₂.le hx1)
            have hy1_le : (y q) ^ p.1 ≤ c₂ ^ p.1 := pow_le_pow_left₀ hy_pos.le hy_le_c2 _
            have hy_inv : (y q)⁻¹ ≤ x / c₁ := by
              rw [inv_le_comm₀ hy_pos (div_pos hxpos hc₁)]
              have : (x / c₁)⁻¹ = c₁ / x := by field_simp
              rwa [this]
            have hy2_le : ((y q) ^ k₀)⁻¹ ≤ (x / c₁) ^ k₀ := by
              rw [← inv_pow]
              exact pow_le_pow_left₀ (inv_pos.mpr hy_pos).le hy_inv _
            have hfrac_le : (y q) ^ p.1 / (y q) ^ k₀ ≤ c₂ ^ p.1 / c₁ ^ k₀ * x ^ k₀ := by
              rw [div_eq_mul_inv]
              have hmul := mul_le_mul hy1_le hy2_le (inv_pos.mpr (pow_pos hy_pos _)).le
                (pow_nonneg hc₂.le _)
              rw [div_pow] at hmul
              have hrhs : c₂ ^ p.1 * (x ^ k₀ / c₁ ^ k₀) = c₂ ^ p.1 / c₁ ^ k₀ * x ^ k₀ := by ring
              linarith
            have hexp_le : x ^ k₀ * q ≤ (Nat.factorial (k₀ + 1) : ℝ) / x := by
              have := pow_mul_exp_neg_le k₀ zero_lt_one hxpos
              simpa [q] using this
            calc q ^ (p.2 - j₀) * ((y q) ^ p.1 / (y q) ^ k₀)
                ≤ q * (c₂ ^ p.1 / c₁ ^ k₀ * x ^ k₀) :=
                  mul_le_mul hqpow_le hfrac_le (div_nonneg (pow_nonneg hy_pos.le _)
                    (pow_nonneg hy_pos.le _)) hqpos.le
              _ = c₂ ^ p.1 / c₁ ^ k₀ * (x ^ k₀ * q) := by ring
              _ ≤ c₂ ^ p.1 / c₁ ^ k₀ * ((Nat.factorial (k₀ + 1) : ℝ) / x) :=
                  mul_le_mul_of_nonneg_left hexp_le (by positivity)
              _ = c₂ ^ p.1 / c₁ ^ k₀ * (Nat.factorial (k₀ + 1) : ℝ) / x := by ring
      _ = Ctot / x := by rw [← Finset.sum_div]
  have hcontra : Ctot / x < |a (k₀, j₀)| / 2 := by
    have hmul := (div_lt_iff₀ ha₀_pos).mp hxC
    rw [div_lt_iff₀ hxpos]
    linarith
  linarith

/-! ## 4. Polynomial Bump, Moving-Average Operator, and Integration by Parts -/

/-- Gluing lemma for a `C^1` function zeroed outside `[0, 1]` that vanishes with its
derivative at both endpoints `0` and `1`. -/
lemma hasDerivAt_piecewise_Icc {f f' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hf'0 : f' 0 = 0) (hf'1 : f' 1 = 0) :
    ∀ t : ℝ, HasDerivAt (fun x => if 0 ≤ x ∧ x ≤ 1 then f x else 0)
      (if 0 ≤ t ∧ t ≤ 1 then f' t else 0) t := by
  intro t
  by_cases hlt0 : t < 0
  · have hnt : ¬ (0 ≤ t ∧ t ≤ 1) := fun h => by linarith [h.1]
    simp only [hnt, ↓reduceIte]
    have hev : (fun x => if 0 ≤ x ∧ x ≤ 1 then f x else 0) =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds hlt0] with x hx
      simp [show ¬ (0 ≤ x ∧ x ≤ 1) by intro h; linarith [h.1]]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases hgt1 : 1 < t
    · have hnt : ¬ (0 ≤ t ∧ t ≤ 1) := fun h => by linarith [h.2]
      simp only [hnt, ↓reduceIte]
      have hev : (fun x => if 0 ≤ x ∧ x ≤ 1 then f x else 0) =ᶠ[nhds t] fun _ => (0 : ℝ) := by
        filter_upwards [eventually_gt_nhds hgt1] with x hx
        simp [show ¬ (0 ≤ x ∧ x ≤ 1) by intro h; linarith [h.2]]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · have ht0 : 0 ≤ t := not_lt.mp hlt0
      have ht1 : t ≤ 1 := not_lt.mp hgt1
      simp only [ht0, ht1, and_self, ↓reduceIte]
      rcases eq_or_lt_of_le ht0 with rfl | ht0_lt
      · rw [hf'0]
        have hL : HasDerivWithinAt (fun x => if 0 ≤ x ∧ x ≤ 1 then f x else 0)
            0 (Set.Iic 0) 0 := by
          have heq : Set.EqOn (fun x => if 0 ≤ x ∧ x ≤ 1 then f x else 0) (fun _ => (0 : ℝ))
              (Set.Iic 0) := by
            intro x hx
            rcases eq_or_lt_of_le (Set.mem_Iic.mp hx) with rfl | hneg
            · simp [hf0]
            · simp [show ¬ (0 ≤ x ∧ x ≤ 1) by intro h; linarith [h.1]]
          exact (hasDerivWithinAt_const 0 (Set.Iic 0) (0 : ℝ)).congr heq (by simp [hf0])
        have hR : HasDerivWithinAt (fun x => if 0 ≤ x ∧ x ≤ 1 then f x else 0)
            0 (Set.Ici 0) 0 := by
          have hev : (fun x => if 0 ≤ x ∧ x ≤ 1 then f x else 0) =ᶠ[nhdsWithin 0 (Set.Ici 0)]
              f := by
            filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one),
              self_mem_nhdsWithin] with x hx1 hx0
            simp [Set.mem_Ici.mp hx0, hx1.le]
          have h0 := (hf 0).hasDerivWithinAt (s := Set.Ici 0)
          rw [hf'0] at h0
          exact h0.congr_of_eventuallyEq hev (by simp [hf0])
        have hunion := hL.union hR
        rw [Set.Iic_union_Ici] at hunion
        exact hasDerivWithinAt_univ.mp hunion
      · rcases eq_or_lt_of_le ht1 with rfl | ht1_lt
        · rw [hf'1]
          have hL : HasDerivWithinAt (fun x => if 0 ≤ x ∧ x ≤ 1 then f x else 0)
              0 (Set.Iic 1) 1 := by
            have hev : (fun x => if 0 ≤ x ∧ x ≤ 1 then f x else 0) =ᶠ[nhdsWithin 1 (Set.Iic 1)]
                f := by
              filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds zero_lt_one),
                self_mem_nhdsWithin] with x hx0 hx1
              simp [hx0.le, Set.mem_Iic.mp hx1]
            have h1 := (hf 1).hasDerivWithinAt (s := Set.Iic 1)
            rw [hf'1] at h1
            exact h1.congr_of_eventuallyEq hev (by simp [hf1])
          have hR : HasDerivWithinAt (fun x => if 0 ≤ x ∧ x ≤ 1 then f x else 0)
              0 (Set.Ici 1) 1 := by
            have heq : Set.EqOn (fun x => if 0 ≤ x ∧ x ≤ 1 then f x else 0) (fun _ => (0 : ℝ))
                (Set.Ici 1) := by
              intro x hx
              rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hpos
              · simp [hf1]
              · simp [show ¬ (0 ≤ x ∧ x ≤ 1) by intro h; linarith [h.2]]
            exact (hasDerivWithinAt_const 1 (Set.Ici 1) (0 : ℝ)).congr heq (by simp [hf1])
          have hunion := hL.union hR
          rw [Set.Iic_union_Ici] at hunion
          exact hasDerivWithinAt_univ.mp hunion
        · have hev : (fun x => if 0 ≤ x ∧ x ≤ 1 then f x else 0) =ᶠ[nhds t] f := by
            filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0_lt, ht1_lt⟩] with x hx
            simp [hx.1.le, hx.2.le]
          exact (hf t).congr_of_eventuallyEq hev

/-- Polynomial piecewise bump `piecewisePoly P t = P.eval t` on `[0, 1]`, `0` elsewhere. -/
noncomputable def piecewisePoly (P : Polynomial ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t ≤ 1 then P.eval t else 0

/-- Base polynomial `(X * (1 - X))^n`. -/
noncomputable def bumpPoly (n : ℕ) : Polynomial ℝ :=
  (Polynomial.X * (1 - Polynomial.X)) ^ n

lemma bumpPoly_dvd_derivative {k : ℕ} {P : Polynomial ℝ} (h : bumpPoly (k + 1) ∣ P) :
    bumpPoly k ∣ Polynomial.derivative P := by
  obtain ⟨Q, rfl⟩ := h
  rw [Polynomial.derivative_mul]
  have hd : Polynomial.derivative (bumpPoly (k + 1)) =
      (k + 1 : ℝ) • (bumpPoly k * Polynomial.derivative (Polynomial.X * (1 - Polynomial.X))) := by
    simp only [bumpPoly, Polynomial.derivative_pow]
    push_cast
    simp [Algebra.smul_def, mul_assoc]
  have h1 : bumpPoly k ∣ Polynomial.derivative (bumpPoly (k + 1)) * Q := by
    rw [hd]
    refine ⟨(k + 1 : ℝ) • (Polynomial.derivative (Polynomial.X * (1 - Polynomial.X)) * Q), ?_⟩
    simp [Algebra.smul_def]; ring
  have h2 : bumpPoly k ∣ bumpPoly (k + 1) * Polynomial.derivative Q := by
    refine ⟨(Polynomial.X * (1 - Polynomial.X)) * Polynomial.derivative Q, ?_⟩
    simp only [bumpPoly, pow_succ]
    ring
  exact dvd_add h1 h2

lemma eval_zero_one_of_bumpPoly_dvd {k : ℕ} {P : Polynomial ℝ} (h : bumpPoly (k + 1) ∣ P) :
    P.eval 0 = 0 ∧ P.eval 1 = 0 := by
  obtain ⟨Q, rfl⟩ := h
  simp [bumpPoly, zero_pow (Nat.succ_ne_zero k)]

lemma continuous_piecewisePoly_of_dvd {P : Polynomial ℝ} (h : bumpPoly 1 ∣ P) :
    Continuous (piecewisePoly P) := by
  have ⟨h0, h1⟩ := eval_zero_one_of_bumpPoly_dvd h
  rw [continuous_iff_continuousAt]
  intro t
  by_cases hlt0 : t < 0
  · have hev : piecewisePoly P =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds hlt0] with x hx
      simp [piecewisePoly, show ¬ (0 ≤ x ∧ x ≤ 1) by intro h; linarith [h.1]]
    exact continuousAt_const.congr hev.symm
  · by_cases hgt1 : 1 < t
    · have hev : piecewisePoly P =ᶠ[nhds t] fun _ => (0 : ℝ) := by
        filter_upwards [eventually_gt_nhds hgt1] with x hx
        simp [piecewisePoly, show ¬ (0 ≤ x ∧ x ≤ 1) by intro h; linarith [h.2]]
      exact continuousAt_const.congr hev.symm
    · have ht0 : 0 ≤ t := not_lt.mp hlt0
      have ht1 : t ≤ 1 := not_lt.mp hgt1
      rcases eq_or_lt_of_le ht0 with rfl | ht0_lt
      · have hL : ContinuousWithinAt (piecewisePoly P) (Set.Iic 0) 0 := by
          have heq : piecewisePoly P =ᶠ[nhdsWithin 0 (Set.Iic 0)] fun _ => (0 : ℝ) := by
            filter_upwards [self_mem_nhdsWithin] with x hx
            rcases eq_or_lt_of_le (Set.mem_Iic.mp hx) with rfl | hneg
            · simp [piecewisePoly, h0]
            · simp [piecewisePoly, show ¬ (0 ≤ x ∧ x ≤ 1) by intro h; linarith [h.1]]
          exact continuousWithinAt_const.congr_of_eventuallyEq heq (by simp [piecewisePoly, h0])
        have hR : ContinuousWithinAt (piecewisePoly P) (Set.Ici 0) 0 := by
          have heq : piecewisePoly P =ᶠ[nhdsWithin 0 (Set.Ici 0)] fun x => P.eval x := by
            filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one),
              self_mem_nhdsWithin] with x hx1 hx0
            simp [piecewisePoly, Set.mem_Ici.mp hx0, hx1.le]
          exact P.continuous.continuousWithinAt.congr_of_eventuallyEq heq (by simp [piecewisePoly])
        have hunion := hL.union hR
        rw [Set.Iic_union_Ici] at hunion
        exact hunion.continuousAt Filter.univ_mem
      · rcases eq_or_lt_of_le ht1 with rfl | ht1_lt
        · have hL : ContinuousWithinAt (piecewisePoly P) (Set.Iic 1) 1 := by
            have heq : piecewisePoly P =ᶠ[nhdsWithin 1 (Set.Iic 1)] fun x => P.eval x := by
              filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds zero_lt_one),
                self_mem_nhdsWithin] with x hx0 hx1
              simp [piecewisePoly, hx0.le, Set.mem_Iic.mp hx1]
            exact P.continuous.continuousWithinAt.congr_of_eventuallyEq heq
              (by simp [piecewisePoly])
          have hR : ContinuousWithinAt (piecewisePoly P) (Set.Ici 1) 1 := by
            have heq : piecewisePoly P =ᶠ[nhdsWithin 1 (Set.Ici 1)] fun _ => (0 : ℝ) := by
              filter_upwards [self_mem_nhdsWithin] with x hx
              rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hpos
              · simp [piecewisePoly, h1]
              · simp [piecewisePoly, show ¬ (0 ≤ x ∧ x ≤ 1) by intro h; linarith [h.2]]
            exact continuousWithinAt_const.congr_of_eventuallyEq heq (by simp [piecewisePoly, h1])
          have hunion := hL.union hR
          rw [Set.Iic_union_Ici] at hunion
          exact hunion.continuousAt Filter.univ_mem
        · have hev : piecewisePoly P =ᶠ[nhds t] fun x => P.eval x := by
            filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0_lt, ht1_lt⟩] with x hx
            simp [piecewisePoly, hx.1.le, hx.2.le]
          exact P.continuous.continuousAt.congr hev.symm

lemma contDiff_piecewisePoly_of_dvd :
    ∀ (k : ℕ) (P : Polynomial ℝ), bumpPoly (k + 1) ∣ P → ContDiff ℝ k (piecewisePoly P)
  | 0, P, h => contDiff_zero.mpr (continuous_piecewisePoly_of_dvd h)
  | k + 1, P, h => by
      have hd_dvd : bumpPoly (k + 1) ∣ Polynomial.derivative P := bumpPoly_dvd_derivative h
      have ⟨h0, h1⟩ := eval_zero_one_of_bumpPoly_dvd h
      have ⟨hd0, hd1⟩ := eval_zero_one_of_bumpPoly_dvd hd_dvd
      have hderiv : ∀ t,
          HasDerivAt (piecewisePoly P) (piecewisePoly (Polynomial.derivative P) t) t :=
        hasDerivAt_piecewise_Icc (fun t => Polynomial.hasDerivAt P t) h0 h1 hd0 hd1
      have hderiv_eq : deriv (piecewisePoly P) = piecewisePoly (Polynomial.derivative P) :=
        funext fun t => (hderiv t).deriv
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun t => (hderiv t).differentiableAt, ?_, ?_⟩
      · simp
      · rw [hderiv_eq]
        exact contDiff_piecewisePoly_of_dvd k (Polynomial.derivative P) hd_dvd

/-- Explicit `C^r` polynomial bump supported on `[0, 1]`. -/
noncomputable def bump (r : ℕ) (t : ℝ) : ℝ :=
  piecewisePoly (bumpPoly (r + 1)) t

lemma contDiff_bump (r : ℕ) : ContDiff ℝ r (bump r) :=
  contDiff_piecewisePoly_of_dvd r (bumpPoly (r + 1)) dvd_rfl

lemma bump_nonneg (r : ℕ) (t : ℝ) : 0 ≤ bump r t := by
  unfold bump piecewisePoly bumpPoly
  split_ifs with h
  · simp only [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_one]
    exact pow_nonneg (mul_nonneg h.1 (by linarith [h.2])) _
  · exact le_rfl

lemma bump_eq_zero_of_not_mem (r : ℕ) {t : ℝ} (ht : ¬ (0 ≤ t ∧ t ≤ 1)) : bump r t = 0 := by
  unfold bump piecewisePoly
  simp [ht]

lemma integral_bump_pos (r : ℕ) : 0 < ∫ t in (0 : ℝ)..1, bump r t := by
  have hcont : Continuous (bump r) := (contDiff_bump r).continuous
  have hi1 : IntervalIntegrable (bump r) volume 0 (1 / 4) := hcont.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (bump r) volume (1 / 4) (3 / 4) := hcont.intervalIntegrable _ _
  have hi3 : IntervalIntegrable (bump r) volume (3 / 4) 1 := hcont.intervalIntegrable _ _
  have hsplit : ∫ t in (0 : ℝ)..1, bump r t =
      (∫ t in (0 : ℝ)..(1 / 4), bump r t) +
      (∫ t in (1 / 4 : ℝ)..(3 / 4), bump r t) +
      (∫ t in (3 / 4 : ℝ)..1, bump r t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
  rw [hsplit]
  have hnn1 : 0 ≤ ∫ t in (0 : ℝ)..(1 / 4), bump r t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => bump_nonneg r t
  have hnn3 : 0 ≤ ∫ t in (3 / 4 : ℝ)..1, bump r t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => bump_nonneg r t
  have hmid : (1 / 2 : ℝ) * ((1 / 16 : ℝ) ^ (r + 1)) ≤ ∫ t in (1 / 4 : ℝ)..(3 / 4), bump r t := by
    have hconst : ∫ _ in (1 / 4 : ℝ)..(3 / 4), ((1 / 16 : ℝ) ^ (r + 1)) =
        (1 / 2 : ℝ) * ((1 / 16 : ℝ) ^ (r + 1)) := by
      simp; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by norm_num)
      intervalIntegrable_const hi2 fun t ht => ?_
    unfold bump piecewisePoly bumpPoly
    have hmem : 0 ≤ t ∧ t ≤ 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [hmem, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_one]
    exact pow_le_pow_left₀ (by norm_num) (by nlinarith [ht.1, ht.2]) _
  have hpos : 0 < (1 / 2 : ℝ) * ((1 / 16 : ℝ) ^ (r + 1)) := by positivity
  linarith

/-- One-step moving-average antiderivative operator `(I_M g)(t) = ∫_{t - M}^t g(s) ds`. -/
noncomputable def movAvg (M : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (t - M)..t, g s

lemma hasDerivAt_movAvg {M : ℝ} {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (movAvg M g) (g t - g (t - M)) t := by
  have hsplit : movAvg M g =
      fun x => (∫ s in (0 : ℝ)..x, g s) - (∫ s in (0 : ℝ)..(x - M), g s) := by
    ext x
    unfold movAvg
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) 0 (x - M))
      (hg.intervalIntegrable (μ := volume) (x - M) x)
    linarith
  rw [hsplit]
  have hd1 : HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, g s) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable (μ := volume) 0 t)
      (hg.stronglyMeasurableAtFilter volume (nhds t)) hg.continuousAt
  have hd2_base : HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, g s) (g (t - M)) (t - M) :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable (μ := volume) 0 (t - M))
      (hg.stronglyMeasurableAtFilter volume (nhds (t - M))) hg.continuousAt
  have hsub_d : HasDerivAt (fun x : ℝ => x - M) 1 t := by
    simpa using (hasDerivAt_id' t).fun_sub (hasDerivAt_const t M)
  have hd2 : HasDerivAt (fun x => ∫ s in (0 : ℝ)..(x - M), g s) (g (t - M)) t := by
    have hcomp := hd2_base.comp t hsub_d
    rw [mul_one] at hcomp
    exact hcomp
  exact hd1.fun_sub hd2

lemma contDiff_movAvg {M : ℝ} {k : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ k g) :
    ContDiff ℝ (k + 1 : ℕ) (movAvg M g) := by
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
  have hd : ∀ t, HasDerivAt (movAvg M g) (g t - g (t - M)) t :=
    hasDerivAt_movAvg hg.continuous
  refine ⟨fun t => (hd t).differentiableAt, ?_, ?_⟩
  · simp
  · have heq : deriv (movAvg M g) = fun t => g t - g (t - M) := funext fun t => (hd t).deriv
    rw [heq]
    exact hg.sub (hg.comp (contDiff_id.sub contDiff_const))

lemma movAvg_eq_zero_of_outside {M a b : ℝ} {g : ℝ → ℝ}
    (hM : 0 ≤ M) (hsupp : ∀ s, ¬ (a ≤ s ∧ s ≤ b) → g s = 0)
    {t : ℝ} (ht : ¬ (a ≤ t ∧ t ≤ b + M)) : movAvg M g t = 0 := by
  unfold movAvg
  refine integral_eq_zero_of_uIoc fun s hs => ?_
  have hle : t - M ≤ t := by linarith
  rw [Set.uIoc_of_le hle] at hs
  apply hsupp
  intro hmem
  apply ht
  exact ⟨le_trans hmem.1 hs.2, by linarith [hmem.2, hs.1]⟩

/-- `m`-fold iterated moving-average antiderivative `I_M^{\circ m} g`. -/
noncomputable def movAvgIter (M : ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, g => g
  | m + 1, g => movAvg M (movAvgIter M m g)

lemma contDiff_movAvgIter (M : ℝ) :
    ∀ (m k : ℕ) {g : ℝ → ℝ}, ContDiff ℝ k g → ContDiff ℝ ((k + m : ℕ)) (movAvgIter M m g)
  | 0, _, _, hg => hg
  | m + 1, k, g, hg => by
      have h := contDiff_movAvg (M := M) (contDiff_movAvgIter M m k hg)
      have heq : k + (m + 1) = (k + m) + 1 := by omega
      rwa [heq]

lemma movAvgIter_eq_zero_of_outside (M : ℝ) (hM : 0 ≤ M) :
    ∀ (m : ℕ) {a b : ℝ} {g : ℝ → ℝ},
      (∀ s, ¬ (a ≤ s ∧ s ≤ b) → g s = 0) →
      ∀ {t : ℝ}, ¬ (a ≤ t ∧ t ≤ b + (m : ℝ) * M) → movAvgIter M m g t = 0
  | 0, _, _, _, hsupp, t, ht => hsupp t (by simpa using ht)
  | m + 1, a, b, g, hsupp, t, ht => by
      apply movAvg_eq_zero_of_outside hM
        (fun s hs => movAvgIter_eq_zero_of_outside M hM m hsupp hs)
      intro hmem
      apply ht
      push_cast
      exact ⟨hmem.1, by linarith [hmem.2]⟩

lemma iteratedDeriv_comp_sub_const (c : ℝ) :
    ∀ (n : ℕ) (g : ℝ → ℝ) (t : ℝ),
      iteratedDeriv n (fun x => g (x - c)) t = iteratedDeriv n g (t - c)
  | 0, g, t => rfl
  | n + 1, g, t => by
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hfun : iteratedDeriv n (fun x => g (x - c)) = fun x => iteratedDeriv n g (x - c) :=
        funext fun x => iteratedDeriv_comp_sub_const c n g x
      rw [hfun]
      exact deriv_comp_sub_const (iteratedDeriv n g) c t

lemma iteratedDeriv_sub_of_contDiff {n : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (t : ℝ) :
    iteratedDeriv n (fun x => f x - g x) t = iteratedDeriv n f t - iteratedDeriv n g t := by
  induction n generalizing f g t with
  | zero => simp
  | succ n ih =>
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ]
      have hfun : iteratedDeriv n (fun x => f x - g x) =
          fun x => iteratedDeriv n f x - iteratedDeriv n g x :=
        funext fun x => ih (hf.of_le (by exact_mod_cast Nat.le_succ n))
          (hg.of_le (by exact_mod_cast Nat.le_succ n)) x
      rw [hfun]
      have hdf : DifferentiableAt ℝ (iteratedDeriv n f) t :=
        (hf.differentiable_iteratedDeriv n (by exact_mod_cast Nat.lt_succ_self n)).differentiableAt
      have hdg : DifferentiableAt ℝ (iteratedDeriv n g) t :=
        (hg.differentiable_iteratedDeriv n (by exact_mod_cast Nat.lt_succ_self n)).differentiableAt
      exact deriv_sub hdf hdg

/-- Exact `m`-th derivative of the `m`-fold moving average:
`((I_M)^m g)^(m)(t) = ∑_{j=0}^m (-1)^j C(m, j) g(t - j M)`. -/
lemma iteratedDeriv_movAvgIter (M : ℝ) :
    ∀ (m : ℕ) {g : ℝ → ℝ}, ContDiff ℝ m g → ∀ t : ℝ,
      iteratedDeriv m (movAvgIter M m g) t =
        ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) * g (t - (j : ℝ) * M)
  | 0, g, _, t => by simp [movAvgIter]
  | m + 1, g, hg, t => by
      have hg_m : ContDiff ℝ m g := hg.of_le (by exact_mod_cast Nat.le_succ m)
      have hprev : ContDiff ℝ ((m + m : ℕ)) (movAvgIter M m g) := contDiff_movAvgIter M m m hg_m
      have hd1 : deriv (movAvgIter M (m + 1) g) =
          fun x => movAvgIter M m g x - movAvgIter M m g (x - M) :=
        funext fun x => (hasDerivAt_movAvg hprev.continuous x).deriv
      rw [iteratedDeriv_succ', hd1]
      have hcd_m : ContDiff ℝ m (movAvgIter M m g) :=
        hprev.of_le (by exact_mod_cast Nat.le_add_right m m)
      have hcd_shift : ContDiff ℝ m (fun x => movAvgIter M m g (x - M)) :=
        hcd_m.comp (contDiff_id.sub contDiff_const)
      rw [iteratedDeriv_sub_of_contDiff hcd_m hcd_shift t,
          iteratedDeriv_comp_sub_const M m (movAvgIter M m g) t,
          iteratedDeriv_movAvgIter M m hg_m t,
          iteratedDeriv_movAvgIter M m hg_m (t - M)]
      have htail : ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (k + 1) * (Nat.choose (m + 1) (k + 1) : ℝ) * g (t - ((k + 1 : ℕ) : ℝ) * M) =
          (∑ k ∈ Finset.range m,
            (-1 : ℝ) ^ (k + 1) * (Nat.choose m (k + 1) : ℝ) * g (t - ((k + 1 : ℕ) : ℝ) * M)) -
          (∑ k ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * g (t - M - (k : ℝ) * M)) := by
        rw [Finset.sum_range_succ (fun k =>
          (-1 : ℝ) ^ (k + 1) * (Nat.choose (m + 1) (k + 1) : ℝ) * g (t - ((k + 1 : ℕ) : ℝ) * M)),
          Finset.sum_range_succ (fun k =>
          (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * g (t - M - (k : ℝ) * M))]
        have hsum_eq : ∑ k ∈ Finset.range m,
            (-1 : ℝ) ^ (k + 1) * (Nat.choose (m + 1) (k + 1) : ℝ) * g (t - ((k + 1 : ℕ) : ℝ) * M) =
            (∑ k ∈ Finset.range m,
              (-1 : ℝ) ^ (k + 1) * (Nat.choose m (k + 1) : ℝ) * g (t - ((k + 1 : ℕ) : ℝ) * M)) -
            (∑ k ∈ Finset.range m,
              (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * g (t - M - (k : ℝ) * M)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          have harg : t - ((k + 1 : ℕ) : ℝ) * M = t - M - (k : ℝ) * M := by push_cast; ring
          rw [harg, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
          ring
        rw [hsum_eq]
        have hlast_arg : t - ((m + 1 : ℕ) : ℝ) * M = t - M - (m : ℝ) * M := by push_cast; ring
        rw [hlast_arg, Nat.choose_self, Nat.choose_self, pow_succ]
        ring
      symm
      rw [Finset.sum_range_succ' (fun j =>
        (-1 : ℝ) ^ j * (Nat.choose (m + 1) j : ℝ) * g (t - (j : ℝ) * M)), htail,
        Finset.sum_range_succ' (fun j =>
        (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) * g (t - (j : ℝ) * M))]
      simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, one_mul, Nat.cast_zero,
        zero_mul, sub_zero]
      ring

lemma iteratedDeriv_comp_div (c : ℝ) (hc : c ≠ 0) :
    ∀ (n : ℕ) (g : ℝ → ℝ) (x : ℝ),
      iteratedDeriv n (fun t => g (t / c)) x = c⁻¹ ^ n * iteratedDeriv n g (x / c)
  | 0, g, x => by simp
  | n + 1, g, x => by
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hfun : iteratedDeriv n (fun t => g (t / c)) =
          fun t => c⁻¹ ^ n * iteratedDeriv n g (t / c) :=
        funext fun t => iteratedDeriv_comp_div c hc n g t
      rw [hfun, deriv_const_mul_field]
      have hdiv : deriv (fun t => iteratedDeriv n g (t / c)) x =
          c⁻¹ * deriv (iteratedDeriv n g) (x / c) := by
        have hcomp := deriv_comp_mul_left c⁻¹ (iteratedDeriv n g) x
        have heq : (fun t => iteratedDeriv n g (t / c)) =
            fun t => iteratedDeriv n g (c⁻¹ * t) := by
          ext t; rw [div_eq_inv_mul]
        rw [heq, hcomp, ← div_eq_inv_mul, smul_eq_mul]
      rw [hdiv, pow_succ]
      ring

/-- One-step integration by parts when `v` vanishes at both endpoints. -/
lemma integral_deriv_mul_eq_neg {a b : ℝ} {u v : ℝ → ℝ}
    (hu : ∀ x ∈ Set.uIcc a b, HasDerivAt u (deriv u x) x)
    (hv : ∀ x ∈ Set.uIcc a b, HasDerivAt v (deriv v x) x)
    (hcu : ContinuousOn (deriv u) (Set.uIcc a b))
    (hcv : ContinuousOn (deriv v) (Set.uIcc a b))
    (hu_cont : ContinuousOn u (Set.uIcc a b))
    (hv_cont : ContinuousOn v (Set.uIcc a b))
    (hva : v a = 0) (hvb : v b = 0) :
    ∫ x in a..b, deriv u x * v x = - ∫ x in a..b, u x * deriv v x := by
  have hprod : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t => u t * v t) (deriv u x * v x + u x * deriv v x) x :=
    fun x hx => (hu x hx).fun_mul (hv x hx)
  have hint1 : IntervalIntegrable (fun x => deriv u x * v x) volume a b :=
    (hcu.mul hv_cont).intervalIntegrable
  have hint2 : IntervalIntegrable (fun x => u x * deriv v x) volume a b :=
    (hu_cont.mul hcv).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2, hva, hvb, mul_zero, mul_zero, sub_zero] at hftc
  linarith

/-- `k`-fold integration by parts when `v` vanishes in a neighborhood of both endpoints. -/
lemma integral_iteratedDeriv_mul_eq {a b : ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hsub : Set.uIcc a b ⊆ U) :
    ∀ (k : ℕ) {u v : ℝ → ℝ},
      ContDiffOn ℝ k u U →
      ContDiff ℝ k v →
      v =ᶠ[nhds a] 0 → v =ᶠ[nhds b] 0 →
      ∫ x in a..b, iteratedDeriv k u x * v x =
        (-1 : ℝ) ^ k * ∫ x in a..b, u x * iteratedDeriv k v x
  | 0, _, _, _, _, _, _ => by simp
  | k + 1, u, v, hu, hv, hva, hvb => by
      have hderiv_a : deriv v =ᶠ[nhds a] 0 := by
        filter_upwards [hva.eventuallyEq_nhds] with x hx
        rw [hx.deriv_eq]; simp
      have hderiv_b : deriv v =ᶠ[nhds b] 0 := by
        filter_upwards [hvb.eventuallyEq_nhds] with x hx
        rw [hx.deriv_eq]; simp
      have hva0 : v a = 0 := hva.eq_of_nhds
      have hvb0 : v b = 0 := hvb.eq_of_nhds
      have hu_k : ContDiffOn ℝ k u U := hu.of_le (by exact_mod_cast Nat.le_succ k)
      have hv_1 : ContDiff ℝ 1 v := hv.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
      have hstep : ∫ x in a..b, iteratedDeriv (k + 1) u x * v x =
          - ∫ x in a..b, iteratedDeriv k u x * deriv v x := by
        have hrew : (fun x => iteratedDeriv (k + 1) u x * v x) =
            fun x => deriv (iteratedDeriv k u) x * v x := by
          ext x; rw [iteratedDeriv_succ]
        rw [hrew]
        refine integral_deriv_mul_eq_neg ?_ ?_ ?_ ?_ ?_ ?_ hva0 hvb0
        · intro x hx
          exact (differentiableAt_iteratedDeriv_open hU hu
            (Nat.lt_succ_self k) (hsub hx)).hasDerivAt
        · intro x _
          exact (hv_1.differentiable one_ne_zero x).hasDerivAt
        · have hrew2 : deriv (iteratedDeriv k u) = iteratedDeriv (k + 1) u := by
            ext x; rw [iteratedDeriv_succ]
          rw [hrew2]
          exact (continuousOn_iteratedDeriv_open hU hu le_rfl).mono hsub
        · exact (hv_1.continuous_deriv le_rfl).continuousOn
        · exact (continuousOn_iteratedDeriv_open hU hu_k le_rfl).mono hsub
        · exact hv.continuous.continuousOn
      rw [hstep]
      have hv_succ : ContDiff ℝ ((k : WithTop ℕ∞) + 1) v := by
        simpa [Nat.cast_add, Nat.cast_one] using hv
      have hv_deriv : ContDiff ℝ k (deriv v) := (contDiff_succ_iff_deriv.mp hv_succ).2.2
      have hih := integral_iteratedDeriv_mul_eq hU hsub k hu_k hv_deriv hderiv_a hderiv_b
      rw [hih]
      have hrew_v : (fun x => u x * iteratedDeriv k (deriv v) x) =
          fun x => u x * iteratedDeriv (k + 1) v x := by
        ext x; rw [iteratedDeriv_succ']
      rw [hrew_v, pow_succ]
      ring

/-- Exponential-product derivative bound: if `|g^(ℓ)(x)| ≤ B` for all `ℓ ≤ k`, then
`|(e^{c t} g(t))^(k)(x)| ≤ (|c| + 1)^k * B * e^{c x}`. -/
lemma iteratedDeriv_exp_mul_bound (c : ℝ) :
    ∀ (k : ℕ) {g : ℝ → ℝ} {B : ℝ},
      0 ≤ B → ContDiff ℝ k g →
      (∀ ℓ ≤ k, ∀ x, |iteratedDeriv ℓ g x| ≤ B) →
      ∀ x, |iteratedDeriv k (fun t => Real.exp (c * t) * g t) x| ≤
        (|c| + 1) ^ k * B * Real.exp (c * x)
  | 0, _, _, _, _, hB, x => by
      simp only [iteratedDeriv_zero, pow_zero, one_mul]
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hB 0 le_rfl x) (Real.exp_pos _).le
  | k + 1, g, B, hB0, hg, hB, x => by
      have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
      have hderiv : deriv (fun t => Real.exp (c * t) * g t) =
          fun t => Real.exp (c * t) * (c * g t + deriv g t) := by
        ext t
        have hexp : HasDerivAt (fun s => Real.exp (c * s)) (Real.exp (c * t) * c) t := by
          have hmul : HasDerivAt (fun s => c * s) c t := by
            simpa using (hasDerivAt_id' t).const_mul c
          exact hmul.exp
        have hdg : HasDerivAt g (deriv g t) t := (hg1.differentiable one_ne_zero t).hasDerivAt
        have hp := hexp.fun_mul hdg
        rw [hp.deriv]; ring
      rw [iteratedDeriv_succ', hderiv]
      let g₁ : ℝ → ℝ := fun t => c * g t + deriv g t
      have hg_k : ContDiff ℝ k g := hg.of_le (by exact_mod_cast Nat.le_succ k)
      have hg_succ : ContDiff ℝ ((k : WithTop ℕ∞) + 1) g := by
        simpa [Nat.cast_add, Nat.cast_one] using hg
      have hdg_k : ContDiff ℝ k (deriv g) := (contDiff_succ_iff_deriv.mp hg_succ).2.2
      have hg₁_cd : ContDiff ℝ k g₁ := (contDiff_const.mul hg_k).add hdg_k
      have hg₁_bound : ∀ ℓ ≤ k, ∀ t, |iteratedDeriv ℓ g₁ t| ≤ (|c| + 1) * B := by
        intro ℓ hℓ t
        have hcd_g : ContDiff ℝ ℓ g := hg.of_le (by exact_mod_cast hℓ.trans (Nat.le_succ k))
        have hcd_dg : ContDiff ℝ ℓ (deriv g) := hdg_k.of_le (by exact_mod_cast hℓ)
        have hadd : iteratedDeriv ℓ g₁ t =
            c * iteratedDeriv ℓ g t + iteratedDeriv (ℓ + 1) g t := by
          have h1 : iteratedDeriv ℓ (fun s => c * g s + deriv g s) t =
              iteratedDeriv ℓ (fun s => c * g s) t + iteratedDeriv ℓ (deriv g) t := by
            have hcg : ContDiff ℝ ℓ (fun s => c * g s) := contDiff_const.mul hcd_g
            have := iteratedDeriv_sub_of_contDiff hcg hcd_dg.neg t
            have hneg : iteratedDeriv ℓ (fun s => -deriv g s) t = -iteratedDeriv ℓ (deriv g) t := by
              rw [show (fun s => -deriv g s) = fun s => (-1 : ℝ) * deriv g s by ext s; ring]
              rw [iteratedDeriv_const_mul_field]; ring
            have hsub : (fun s => c * g s - -deriv g s) = fun s => c * g s + deriv g s := by
              ext s; ring
            rw [hsub, hneg, sub_neg_eq_add] at this
            exact this
          rw [h1, iteratedDeriv_const_mul_field, ← iteratedDeriv_succ']
        rw [hadd]
        have hle1 : |c * iteratedDeriv ℓ g t| ≤ |c| * B := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hB ℓ (hℓ.trans (Nat.le_succ k)) t) (abs_nonneg c)
        have hle2 : |iteratedDeriv (ℓ + 1) g t| ≤ B := hB (ℓ + 1) (Nat.succ_le_succ hℓ) t
        calc |c * iteratedDeriv ℓ g t + iteratedDeriv (ℓ + 1) g t|
            ≤ |c * iteratedDeriv ℓ g t| + |iteratedDeriv (ℓ + 1) g t| := abs_add_le _ _
          _ ≤ |c| * B + B := add_le_add hle1 hle2
          _ = (|c| + 1) * B := by ring
      have hih := iteratedDeriv_exp_mul_bound c k (mul_nonneg (by positivity) hB0)
        hg₁_cd hg₁_bound x
      have hrhs : (|c| + 1) ^ k * ((|c| + 1) * B) * Real.exp (c * x) =
          (|c| + 1) ^ (k + 1) * B * Real.exp (c * x) := by
        rw [pow_succ]; ring
      linarith

/-- Uniform derivative bound on all derivatives up to order `k` of a compactly supported
`C^k` function. -/
lemma exists_uniform_iteratedDeriv_bound {k : ℕ} {a b : ℝ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ k g) (hsupp : ∀ t, ¬ (a ≤ t ∧ t ≤ b) → g t = 0) :
    ∃ B ≥ 0, ∀ ℓ ≤ k, ∀ t : ℝ, |iteratedDeriv ℓ g t| ≤ B := by
  have h1 : ∀ ℓ ≤ k, ∃ B ≥ 0, ∀ t : ℝ, |iteratedDeriv ℓ g t| ≤ B := by
    intro ℓ hℓ
    have hcont : Continuous (fun t => |iteratedDeriv ℓ g t|) :=
      (hg.continuous_iteratedDeriv ℓ (by exact_mod_cast hℓ)).abs
    obtain ⟨M, hM⟩ := isCompact_Icc (a := a - 1) (b := b + 1) |>.exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
    by_cases ht : a - 1 ≤ t ∧ t ≤ b + 1
    · have hlt := hM t ht
      rw [Real.norm_eq_abs, abs_abs] at hlt
      exact le_trans hlt (le_max_left _ _)
    · have hev : g =ᶠ[nhds t] 0 := by
        rcases not_and_or.mp ht with hlt | hgt
        · filter_upwards [eventually_lt_nhds (not_le.mp hlt)] with s hs
          exact hsupp s (fun h => by linarith [h.1])
        · filter_upwards [eventually_gt_nhds (not_le.mp hgt)] with s hs
          exact hsupp s (fun h => by linarith [h.2])
      have hz : iteratedDeriv ℓ g t = 0 := by
        rw [hev.iteratedDeriv_eq ℓ]; simp
      rw [hz, abs_zero]
      exact le_max_right _ _
  choose B hB0 hB using h1
  let Bfn : ℕ → ℝ := fun i => if h : i ≤ k then B i h else 0
  have hBfn0 : ∀ i, 0 ≤ Bfn i := fun i => by
    simp only [Bfn]
    split_ifs with h
    · exact hB0 i h
    · exact le_rfl
  refine ⟨∑ i ∈ Finset.range (k + 1), Bfn i, Finset.sum_nonneg fun i _ => hBfn0 i, ?_⟩
  intro ℓ hℓ t
  have hle : Bfn ℓ ≤ ∑ i ∈ Finset.range (k + 1), Bfn i :=
    Finset.single_le_sum (fun i _ => hBfn0 i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hℓ))
  have hBfn_eq : Bfn ℓ = B ℓ hℓ := by simp [Bfn, hℓ]
  rw [hBfn_eq] at hle
  exact le_trans (hB ℓ hℓ t) hle

/-! ## 5. Euler Operator Change of Variables (`q = exp (-x)`) and Non-D-Finiteness -/

/-- Exact Stirling-type change-of-variables coefficients for `q^j y^{(j)}(q) = ∑ c(j,i) u^{(i)}(x)`
where `u(x) = y(exp (-x))`. -/
def eulerCoeff : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | j + 1, 0 => -(j : ℝ) * eulerCoeff j 0
  | j + 1, i + 1 => -eulerCoeff j i - (j : ℝ) * eulerCoeff j (i + 1)

lemma eulerCoeff_eq_zero_of_lt : ∀ {j i : ℕ}, j < i → eulerCoeff j i = 0
  | 0, _ + 1, _ => rfl
  | j + 1, i + 1, h => by
      have h1 : j < i := Nat.lt_of_succ_lt_succ h
      have h2 : j < i + 1 := Nat.lt_trans h1 (Nat.lt_succ_self i)
      simp [eulerCoeff, eulerCoeff_eq_zero_of_lt h1, eulerCoeff_eq_zero_of_lt h2]

lemma eulerCoeff_diag : ∀ j : ℕ, eulerCoeff j j = (-1 : ℝ) ^ j
  | 0 => rfl
  | j + 1 => by
      simp [eulerCoeff, eulerCoeff_diag j, eulerCoeff_eq_zero_of_lt (Nat.lt_succ_self j), pow_succ]

lemma exp_pow_mul_iteratedDeriv_eq {y : ℝ → ℝ} {δ : ℝ} {r : ℕ}
    (hy : ContDiffOn ℝ r y (Set.Ioo 0 δ)) :
    ∀ j ≤ r, ∀ x : ℝ, Real.exp (-x) < δ →
      Real.exp (-x) ^ j * iteratedDeriv j y (Real.exp (-x)) =
        ∑ i ∈ Finset.range (j + 1),
          eulerCoeff j i * iteratedDeriv i (fun t => y (Real.exp (-t))) x := by
  intro j
  induction j with
  | zero => intro _ x _; simp [eulerCoeff]
  | succ j ih =>
      intro hj x hxδ
      have hj_le : j ≤ r := Nat.le_of_succ_le hj
      let u : ℝ → ℝ := fun t => y (Real.exp (-t))
      let U : Set ℝ := {t : ℝ | Real.exp (-t) < δ}
      have hU_open : IsOpen U :=
        isOpen_lt (Real.continuous_exp.comp continuous_neg) continuous_const
      have hu_on : ContDiffOn ℝ r u U :=
        hy.comp (Real.contDiff_exp.comp contDiff_neg).contDiffOn fun t ht => ⟨Real.exp_pos _, ht⟩
      have hev : (fun t => Real.exp (-t) ^ j * iteratedDeriv j y (Real.exp (-t))) =ᶠ[nhds x]
          (fun t => ∑ i ∈ Finset.range (j + 1), eulerCoeff j i * iteratedDeriv i u t) := by
        filter_upwards [hU_open.mem_nhds hxδ] with t ht
        exact ih hj_le t ht
      have hmem : Real.exp (-x) ∈ Set.Ioo 0 δ := ⟨Real.exp_pos _, hxδ⟩
      have hd_exp : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-x)) x := by
        have := (hasDerivAt_id' x).neg.exp
        simpa using this
      have hd_pow : HasDerivAt (fun t => Real.exp (-t) ^ j)
          (-(j : ℝ) * Real.exp (-x) ^ j) x := by
        have h := hd_exp.fun_pow j
        have hval : (j : ℝ) * Real.exp (-x) ^ (j - 1) * (-Real.exp (-x)) =
            -(j : ℝ) * Real.exp (-x) ^ j := by
          cases j with
          | zero => simp
          | succ m => rw [Nat.add_sub_cancel, pow_succ]; ring
        rwa [hval] at h
      have hd_y : HasDerivAt (fun t => iteratedDeriv j y (Real.exp (-t)))
          (iteratedDeriv (j + 1) y (Real.exp (-x)) * (-Real.exp (-x))) x := by
        have hdy : HasDerivAt (iteratedDeriv j y) (iteratedDeriv (j + 1) y (Real.exp (-x)))
            (Real.exp (-x)) := by
          rw [iteratedDeriv_succ]
          exact (differentiableAt_iteratedDeriv_open isOpen_Ioo hy hj hmem).hasDerivAt
        exact hdy.comp x hd_exp
      have hd_lhs : HasDerivAt (fun t => Real.exp (-t) ^ j * iteratedDeriv j y (Real.exp (-t)))
          (-(j : ℝ) * (Real.exp (-x) ^ j * iteratedDeriv j y (Real.exp (-x))) -
            Real.exp (-x) ^ (j + 1) * iteratedDeriv (j + 1) y (Real.exp (-x))) x := by
        have h := hd_pow.fun_mul hd_y
        have hval : -(j : ℝ) * Real.exp (-x) ^ j * iteratedDeriv j y (Real.exp (-x)) +
            Real.exp (-x) ^ j * (iteratedDeriv (j + 1) y (Real.exp (-x)) * (-Real.exp (-x))) =
            -(j : ℝ) * (Real.exp (-x) ^ j * iteratedDeriv j y (Real.exp (-x))) -
            Real.exp (-x) ^ (j + 1) * iteratedDeriv (j + 1) y (Real.exp (-x)) := by
          rw [pow_succ]; ring
        rwa [hval] at h
      have hd_rhs : HasDerivAt
          (fun t => ∑ i ∈ Finset.range (j + 1), eulerCoeff j i * iteratedDeriv i u t)
          (∑ i ∈ Finset.range (j + 1), eulerCoeff j i * iteratedDeriv (i + 1) u x) x := by
        have hterm : ∀ i ∈ Finset.range (j + 1),
            HasDerivAt (fun t => eulerCoeff j i * iteratedDeriv i u t)
              (eulerCoeff j i * iteratedDeriv (i + 1) u x) x := by
          intro i hi
          have hi_lt : i < r := lt_of_lt_of_le (Finset.mem_range.mp hi) hj
          have hdu : HasDerivAt (iteratedDeriv i u) (iteratedDeriv (i + 1) u x) x := by
            rw [iteratedDeriv_succ]
            exact (differentiableAt_iteratedDeriv_open hU_open hu_on hi_lt hxδ).hasDerivAt
          exact hdu.const_mul (eulerCoeff j i)
        simpa using HasDerivAt.fun_sum hterm
      have huniq := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
      have hprev : Real.exp (-x) ^ j * iteratedDeriv j y (Real.exp (-x)) =
          ∑ i ∈ Finset.range (j + 1), eulerCoeff j i * iteratedDeriv i u x := ih hj_le x hxδ
      change Real.exp (-x) ^ (j + 1) * iteratedDeriv (j + 1) y (Real.exp (-x)) =
        ∑ i ∈ Finset.range (j + 2), eulerCoeff (j + 1) i * iteratedDeriv i u x
      rw [Finset.sum_range_succ']
      have htail : ∑ k ∈ Finset.range (j + 1),
          eulerCoeff (j + 1) (k + 1) * iteratedDeriv (k + 1) u x =
          - (∑ k ∈ Finset.range (j + 1), eulerCoeff j k * iteratedDeriv (k + 1) u x) -
          (j : ℝ) * (∑ k ∈ Finset.range (j + 1),
            eulerCoeff j (k + 1) * iteratedDeriv (k + 1) u x) := by
        rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by simp [eulerCoeff]; ring
      have hshift : ∑ k ∈ Finset.range (j + 1), eulerCoeff j (k + 1) * iteratedDeriv (k + 1) u x =
          (∑ i ∈ Finset.range (j + 1), eulerCoeff j i * iteratedDeriv i u x) -
          eulerCoeff j 0 * iteratedDeriv 0 u x := by
        have h1 := Finset.sum_range_succ'
          (fun i => eulerCoeff j i * iteratedDeriv i u x) j
        have h2 := Finset.sum_range_succ
          (fun k => eulerCoeff j (k + 1) * iteratedDeriv (k + 1) u x) j
        rw [h2, eulerCoeff_eq_zero_of_lt (Nat.lt_succ_self j), zero_mul, add_zero, h1]
        ring
      rw [hprev] at huniq
      rw [htail, hshift]
      simp only [eulerCoeff]
      have hdist : (j : ℝ) * ((∑ i ∈ Finset.range (j + 1), eulerCoeff j i * iteratedDeriv i u x) -
          eulerCoeff j 0 * iteratedDeriv 0 u x) =
          (j : ℝ) * (∑ i ∈ Finset.range (j + 1), eulerCoeff j i * iteratedDeriv i u x) -
          (j : ℝ) * (eulerCoeff j 0 * iteratedDeriv 0 u x) := mul_sub _ _ _
      have hassoc : -(j : ℝ) * eulerCoeff j 0 * iteratedDeriv 0 u x =
          -((j : ℝ) * (eulerCoeff j 0 * iteratedDeriv 0 u x)) := by ring
      rw [hdist, hassoc]
      linarith

set_option maxHeartbeats 400000 in
-- Large self-contained moving-average integration-by-parts contradiction across both cases.
/-- Core moving-average contradiction for an exponential-polynomial ODE on `(X₀, ∞)`
satisfied by `u(x)` with `c₁ / x ≤ u(x) ≤ c₂ / x`. -/
lemma not_exp_poly_ode_of_inv_sandwich {u : ℝ → ℝ} {r : ℕ}
    {a : Fin (r + 1) → ℝ} {B : Fin (r + 1) → Polynomial ℝ} {r₀ : ℝ} {S : Polynomial ℝ}
    {X₀ c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hX₀ : 1 ≤ X₀)
    (hnt : r₀ ≠ 0 ∨ ∃ i, a i ≠ 0)
    (hu_cd : ContDiffOn ℝ r u (Set.Ioi X₀))
    (hu_sand : ∀ x > X₀, c₁ / x ≤ u x ∧ u x ≤ c₂ / x)
    (hode : ∀ x > X₀,
      (∑ i : Fin (r + 1), a i * iteratedDeriv i u x) +
      (∑ i : Fin (r + 1), Real.exp (-x) * (B i).eval (Real.exp (-x)) * iteratedDeriv i u x) =
      r₀ + Real.exp (-x) * S.eval (Real.exp (-x))) : False := by
  have hexp_ibp_bound : ∀ (ψ : ℝ → ℝ) (L_hi : ℝ) (_hL_hi : 2 ≤ L_hi)
      (hψ_cd : ContDiff ℝ r ψ)
      (hψ_supp : ∀ t, ¬ (1 ≤ t ∧ t ≤ L_hi) → ψ t = 0),
      ∃ C_exp ≥ 0, ∀ X ≥ max 1 (2 * X₀ + 1),
        |∫ x in (X / 2)..((L_hi + 1) * X),
          ((∑ i : Fin (r + 1), Real.exp (-x) * (B i).eval (Real.exp (-x)) * iteratedDeriv i u x) -
            Real.exp (-x) * S.eval (Real.exp (-x))) * ψ (x / X)| ≤
          C_exp * X * Real.exp (-X / 2) := by
    intro ψ L_hi hL_hi hψ_cd hψ_supp
    obtain ⟨Mψ, hMψ0, hMψ⟩ := exists_uniform_iteratedDeriv_bound hψ_cd hψ_supp
    have hmon : ∀ (i : Fin (r + 1)) (k : ℕ),
        ∃ C ≥ 0, ∀ X ≥ max 1 (2 * X₀ + 1),
          |∫ x in (X / 2)..((L_hi + 1) * X),
            Real.exp (-((k + 1 : ℕ) : ℝ) * x) * iteratedDeriv i u x * ψ (x / X)| ≤
            C * Real.exp (-X / 2) := by
      intro i k
      let C : ℝ := 2 * c₂ * (L_hi + 1) * (|(-((k + 1 : ℕ) : ℝ))| + 1) ^ (i : ℕ) * Mψ
      refine ⟨C, by positivity, fun X hX => ?_⟩
      have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hX
      have hXpos : 0 < X := by linarith
      have hlo_gt : X₀ < X / 2 := by
        have : 2 * X₀ + 1 ≤ X := le_trans (le_max_right _ _) hX
        linarith
      have hlo_le_hi : X / 2 ≤ (L_hi + 1) * X := by nlinarith
      have hsub : Set.uIcc (X / 2) ((L_hi + 1) * X) ⊆ Set.Ioi X₀ := by
        rw [Set.uIcc_of_le hlo_le_hi]
        intro x hx; exact lt_of_lt_of_le hlo_gt hx.1
      let v : ℝ → ℝ := fun x => Real.exp (-((k + 1 : ℕ) : ℝ) * x) * ψ (x / X)
      have hrew : (fun x => Real.exp (-((k + 1 : ℕ) : ℝ) * x) * iteratedDeriv i u x * ψ (x / X)) =
          fun x => iteratedDeriv i u x * v x := by ext x; simp only [v]; ring
      rw [hrew]
      have hψ_i : ContDiff ℝ i ψ := hψ_cd.of_le (by exact_mod_cast Nat.le_of_lt_succ i.isLt)
      have hv_cd : ContDiff ℝ i v :=
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul
          (hψ_i.comp (contDiff_id.div_const X))
      have hv_a : v =ᶠ[nhds (X / 2)] 0 := by
        filter_upwards [eventually_lt_nhds (show X / 2 < X by linarith)] with x hx
        simp [v, hψ_supp (x / X) (fun h => by linarith [(div_lt_one hXpos).mpr hx, h.1])]
      have hv_b : v =ᶠ[nhds ((L_hi + 1) * X)] 0 := by
        filter_upwards [eventually_gt_nhds (show L_hi * X < (L_hi + 1) * X by nlinarith)] with x hx
        simp [v, hψ_supp (x / X) (fun h => by linarith [(lt_div_iff₀ hXpos).mpr hx, h.2])]
      have hu_i : ContDiffOn ℝ i u (Set.Ioi X₀) :=
        hu_cd.of_le (by exact_mod_cast Nat.le_of_lt_succ i.isLt)
      rw [integral_iteratedDeriv_mul_eq isOpen_Ioi hsub i hu_i hv_cd hv_a hv_b, abs_mul, abs_pow,
          abs_neg, abs_one, one_pow, one_mul]
      have hψX_bound : ∀ ℓ ≤ (i : ℕ), ∀ x : ℝ, |iteratedDeriv ℓ (fun t => ψ (t / X)) x| ≤ Mψ := by
        intro ℓ hℓ x
        rw [iteratedDeriv_comp_div X hXpos.ne' ℓ ψ x, abs_mul, abs_pow, abs_inv,
            abs_of_pos hXpos]
        have hinv : (X⁻¹) ^ ℓ ≤ 1 :=
          pow_le_one₀ (inv_nonneg.mpr hXpos.le) (inv_le_one_of_one_le₀ hX1)
        calc (X⁻¹) ^ ℓ * |iteratedDeriv ℓ ψ (x / X)|
            ≤ 1 * |iteratedDeriv ℓ ψ (x / X)| :=
              mul_le_mul_of_nonneg_right hinv (abs_nonneg _)
          _ = |iteratedDeriv ℓ ψ (x / X)| := one_mul _
          _ ≤ Mψ := hMψ ℓ (hℓ.trans (Nat.le_of_lt_succ i.isLt)) (x / X)
      have hv_bound : ∀ x ∈ Set.Icc (X / 2) ((L_hi + 1) * X),
          |u x * iteratedDeriv i v x| ≤
            (2 * c₂ / X) * ((|(-((k + 1 : ℕ) : ℝ))| + 1) ^ (i : ℕ) * Mψ * Real.exp (-X / 2)) := by
        intro x hx
        have hxgt : X₀ < x := lt_of_lt_of_le hlo_gt hx.1
        have hxpos : 0 < x := by linarith
        obtain ⟨hulo, huhi⟩ := hu_sand x hxgt
        have hu_abs : |u x| ≤ 2 * c₂ / X := by
          rw [abs_of_pos (lt_of_lt_of_le (div_pos hc₁ hxpos) hulo)]
          calc u x ≤ c₂ / x := huhi
            _ ≤ c₂ / (X / 2) := div_le_div_of_nonneg_left hc₂.le (by linarith) hx.1
            _ = 2 * c₂ / X := by ring
        have hvd := iteratedDeriv_exp_mul_bound (-((k + 1 : ℕ) : ℝ)) i hMψ0
          (hψ_i.comp (contDiff_id.div_const X)) hψX_bound x
        have hexp_le : Real.exp (-((k + 1 : ℕ) : ℝ) * x) ≤ Real.exp (-X / 2) := by
          apply Real.exp_le_exp.mpr
          have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          nlinarith [hx.1]
        rw [abs_mul]
        refine mul_le_mul hu_abs (le_trans hvd (mul_le_mul_of_nonneg_left hexp_le (by positivity)))
          (abs_nonneg _) (by positivity)
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := X / 2)
        (b := (L_hi + 1) * X) (f := fun x => u x * iteratedDeriv i v x)
        (C := (2 * c₂ / X) * ((|(-((k + 1 : ℕ) : ℝ))| + 1) ^ (i : ℕ) * Mψ * Real.exp (-X / 2)))
        (fun x hx => by
          rw [Set.uIoc_of_le hlo_le_hi] at hx
          simpa [Real.norm_eq_abs] using hv_bound x ⟨hx.1.le, hx.2⟩)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlo_le_hi)] at hnorm
      have hlen : (L_hi + 1) * X - X / 2 ≤ (L_hi + 1) * X := by linarith
      calc |∫ x in (X / 2)..((L_hi + 1) * X), u x * iteratedDeriv i v x|
          ≤ (2 * c₂ / X) * ((|(-((k + 1 : ℕ) : ℝ))| + 1) ^ (i : ℕ) * Mψ * Real.exp (-X / 2)) *
              ((L_hi + 1) * X - X / 2) := hnorm
        _ ≤ (2 * c₂ / X) * ((|(-((k + 1 : ℕ) : ℝ))| + 1) ^ (i : ℕ) * Mψ * Real.exp (-X / 2)) *
              ((L_hi + 1) * X) :=
            mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = C * Real.exp (-X / 2) := by
            simp only [C]; field_simp [hXpos.ne']
    choose Cmon hCmon0 hCmon using hmon
    let C_B : ℝ := ∑ i : Fin (r + 1), ∑ k ∈ (B i).support, |(B i).coeff k| * Cmon i k
    let C_S : ℝ := (∑ k ∈ S.support, |S.coeff k|) * Mψ * (L_hi + 1)
    have hCB0 : 0 ≤ C_B := Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (hCmon0 i k)
    have hCS0 : 0 ≤ C_S := by
      have : 0 ≤ ∑ k ∈ S.support, |S.coeff k| := Finset.sum_nonneg fun k _ => abs_nonneg _
      positivity
    refine ⟨C_B + C_S, by linarith, fun X hX => ?_⟩
    have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hX
    have hXpos : 0 < X := by linarith
    have hlo_gt : X₀ < X / 2 := by
      have : 2 * X₀ + 1 ≤ X := le_trans (le_max_right _ _) hX
      linarith
    have hlo_le_hi : X / 2 ≤ (L_hi + 1) * X := by nlinarith
    have hsub : Set.uIcc (X / 2) ((L_hi + 1) * X) ⊆ Set.Ioi X₀ := by
      rw [Set.uIcc_of_le hlo_le_hi]
      intro x hx; exact lt_of_lt_of_le hlo_gt hx.1
    have hu_cont : ∀ i : Fin (r + 1),
        ContinuousOn (iteratedDeriv i u) (Set.uIcc (X / 2) ((L_hi + 1) * X)) := fun i =>
      (continuousOn_iteratedDeriv_open isOpen_Ioi hu_cd (Nat.le_of_lt_succ i.isLt)).mono hsub
    have hψX_cont : Continuous (fun x => ψ (x / X)) :=
      hψ_cd.continuous.comp (continuous_id.div_const X)
    have hint_B : IntervalIntegrable (fun x =>
        (∑ i : Fin (r + 1), Real.exp (-x) * (B i).eval (Real.exp (-x)) * iteratedDeriv i u x) *
          ψ (x / X)) volume (X / 2) ((L_hi + 1) * X) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (continuousOn_sum_finset Finset.univ fun i _ => ?_).mul hψX_cont.continuousOn
      have hexp_c : Continuous (fun x => Real.exp (-x) * (B i).eval (Real.exp (-x))) :=
        (Real.continuous_exp.comp continuous_neg).mul
          ((B i).continuous.comp (Real.continuous_exp.comp continuous_neg))
      exact hexp_c.continuousOn.mul (hu_cont i)
    have hint_S : IntervalIntegrable (fun x =>
        Real.exp (-x) * S.eval (Real.exp (-x)) * ψ (x / X)) volume (X / 2) ((L_hi + 1) * X) :=
      (((Real.continuous_exp.comp continuous_neg).mul
        (S.continuous.comp (Real.continuous_exp.comp continuous_neg))).mul
        hψX_cont).intervalIntegrable _ _
    have hsub_rew : (fun x =>
        ((∑ i : Fin (r + 1), Real.exp (-x) * (B i).eval (Real.exp (-x)) * iteratedDeriv i u x) -
          Real.exp (-x) * S.eval (Real.exp (-x))) * ψ (x / X)) =
        fun x =>
        ((∑ i : Fin (r + 1), Real.exp (-x) * (B i).eval (Real.exp (-x)) * iteratedDeriv i u x) *
          ψ (x / X)) - (Real.exp (-x) * S.eval (Real.exp (-x)) * ψ (x / X)) := by
      ext x; ring
    rw [hsub_rew, intervalIntegral.integral_sub hint_B hint_S]
    have hB_bound : |∫ x in (X / 2)..((L_hi + 1) * X),
        (∑ i : Fin (r + 1), Real.exp (-x) * (B i).eval (Real.exp (-x)) * iteratedDeriv i u x) *
          ψ (x / X)| ≤ C_B * Real.exp (-X / 2) := by
      have hexp_poly : ∀ (i : Fin (r + 1)) (x : ℝ),
          Real.exp (-x) * (B i).eval (Real.exp (-x)) * iteratedDeriv i u x * ψ (x / X) =
          ∑ k ∈ (B i).support, (B i).coeff k *
            (Real.exp (-((k + 1 : ℕ) : ℝ) * x) * iteratedDeriv i u x * ψ (x / X)) := by
        intro i x
        rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum, Finset.sum_mul,
            Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hp : Real.exp (-x) * Real.exp (-x) ^ k = Real.exp (-((k + 1 : ℕ) : ℝ) * x) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; push_cast; ring
        calc Real.exp (-x) * ((B i).coeff k * Real.exp (-x) ^ k) * iteratedDeriv i u x * ψ (x / X)
            = (B i).coeff k * ((Real.exp (-x) * Real.exp (-x) ^ k) *
                iteratedDeriv i u x * ψ (x / X)) := by ring
          _ = (B i).coeff k * (Real.exp (-((k + 1 : ℕ) : ℝ) * x) *
                iteratedDeriv i u x * ψ (x / X)) := by rw [hp]
      have hsum_fn : (fun x =>
          (∑ i : Fin (r + 1), Real.exp (-x) * (B i).eval (Real.exp (-x)) * iteratedDeriv i u x) *
            ψ (x / X)) =
          fun x => ∑ i : Fin (r + 1), ∑ k ∈ (B i).support, (B i).coeff k *
            (Real.exp (-((k + 1 : ℕ) : ℝ) * x) * iteratedDeriv i u x * ψ (x / X)) := by
        ext x
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => hexp_poly i x
      rw [hsum_fn]
      have hint_term : ∀ (i : Fin (r + 1)) (k : ℕ),
          IntervalIntegrable (fun x => (B i).coeff k *
            (Real.exp (-((k + 1 : ℕ) : ℝ) * x) * iteratedDeriv i u x * ψ (x / X)))
            volume (X / 2) ((L_hi + 1) * X) := fun i k =>
        ContinuousOn.intervalIntegrable <|
          continuousOn_const.mul ((((Real.continuous_exp.comp
            (continuous_const.mul continuous_id)).continuousOn).mul (hu_cont i)).mul
              hψX_cont.continuousOn)
      rw [integral_sum_finset Finset.univ fun i _ =>
        intervalIntegrable_sum_finset (B i).support fun k _ => hint_term i k]
      calc |∑ i : Fin (r + 1), ∫ x in (X / 2)..((L_hi + 1) * X),
            ∑ k ∈ (B i).support, (B i).coeff k *
              (Real.exp (-((k + 1 : ℕ) : ℝ) * x) * iteratedDeriv i u x * ψ (x / X))|
          ≤ ∑ i : Fin (r + 1), |∫ x in (X / 2)..((L_hi + 1) * X),
            ∑ k ∈ (B i).support, (B i).coeff k *
              (Real.exp (-((k + 1 : ℕ) : ℝ) * x) * iteratedDeriv i u x * ψ (x / X))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin (r + 1), ∑ k ∈ (B i).support,
              |(B i).coeff k| * Cmon i k * Real.exp (-X / 2) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [integral_sum_finset (B i).support fun k _ => hint_term i k]
            calc |∑ k ∈ (B i).support, ∫ x in (X / 2)..((L_hi + 1) * X), (B i).coeff k *
                  (Real.exp (-((k + 1 : ℕ) : ℝ) * x) * iteratedDeriv i u x * ψ (x / X))|
                ≤ ∑ k ∈ (B i).support, |∫ x in (X / 2)..((L_hi + 1) * X), (B i).coeff k *
                  (Real.exp (-((k + 1 : ℕ) : ℝ) * x) * iteratedDeriv i u x * ψ (x / X))| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ k ∈ (B i).support, |(B i).coeff k| * Cmon i k * Real.exp (-X / 2) := by
                  refine Finset.sum_le_sum fun k _ => ?_
                  rw [intervalIntegral.integral_const_mul, abs_mul, mul_assoc]
                  exact mul_le_mul_of_nonneg_left (hCmon i k X hX) (abs_nonneg _)
        _ = C_B * Real.exp (-X / 2) := by simp only [C_B, Finset.sum_mul]
    have hS_bound : |∫ x in (X / 2)..((L_hi + 1) * X),
        Real.exp (-x) * S.eval (Real.exp (-x)) * ψ (x / X)| ≤
        C_S * X * Real.exp (-X / 2) := by
      have hpt : ∀ x ∈ Set.uIoc (X / 2) ((L_hi + 1) * X),
          ‖Real.exp (-x) * S.eval (Real.exp (-x)) * ψ (x / X)‖ ≤
            (∑ k ∈ S.support, |S.coeff k|) * Mψ * Real.exp (-X / 2) := by
        intro x hx
        rw [Set.uIoc_of_le hlo_le_hi] at hx
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hS_eval : |S.eval (Real.exp (-x))| ≤ ∑ k ∈ S.support, |S.coeff k| := by
          rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
          calc |∑ k ∈ S.support, S.coeff k * Real.exp (-x) ^ k|
              ≤ ∑ k ∈ S.support, |S.coeff k * Real.exp (-x) ^ k| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k ∈ S.support, |S.coeff k| := by
                refine Finset.sum_le_sum fun k _ => ?_
                rw [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
                have he1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
                have hpow1 : Real.exp (-x) ^ k ≤ 1 := pow_le_one₀ (Real.exp_pos _).le he1
                nlinarith [abs_nonneg (S.coeff k)]
        have hψ_le : |ψ (x / X)| ≤ Mψ := hMψ 0 (Nat.zero_le r) (x / X)
        have hexp_le : Real.exp (-x) ≤ Real.exp (-X / 2) :=
          Real.exp_le_exp.mpr (by linarith [hx.1])
        calc Real.exp (-x) * |S.eval (Real.exp (-x))| * |ψ (x / X)|
            ≤ Real.exp (-X / 2) * (∑ k ∈ S.support, |S.coeff k|) * Mψ := by
              refine mul_le_mul (mul_le_mul hexp_le hS_eval (abs_nonneg _) (Real.exp_pos _).le)
                hψ_le (abs_nonneg _) ?_
              exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun k _ => abs_nonneg _)
          _ = (∑ k ∈ S.support, |S.coeff k|) * Mψ * Real.exp (-X / 2) := by ring
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlo_le_hi)] at hnorm
      have hlen : (L_hi + 1) * X - X / 2 ≤ (L_hi + 1) * X := by linarith
      have hnn : 0 ≤ (∑ k ∈ S.support, |S.coeff k|) * Mψ * Real.exp (-X / 2) := by
        have : 0 ≤ ∑ k ∈ S.support, |S.coeff k| := Finset.sum_nonneg fun k _ => abs_nonneg _
        positivity
      calc |∫ x in (X / 2)..((L_hi + 1) * X), Real.exp (-x) * S.eval (Real.exp (-x)) * ψ (x / X)|
          ≤ (∑ k ∈ S.support, |S.coeff k|) * Mψ * Real.exp (-X / 2) *
              ((L_hi + 1) * X - X / 2) := hnorm
        _ ≤ (∑ k ∈ S.support, |S.coeff k|) * Mψ * Real.exp (-X / 2) * ((L_hi + 1) * X) :=
            mul_le_mul_of_nonneg_left hlen hnn
        _ = C_S * X * Real.exp (-X / 2) := by simp only [C_S]; ring
    have hCB_le : C_B * Real.exp (-X / 2) ≤ C_B * X * Real.exp (-X / 2) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCB0 hX1) (Real.exp_pos _).le
    calc |(∫ x in (X / 2)..((L_hi + 1) * X),
            (∑ i : Fin (r + 1), Real.exp (-x) * (B i).eval (Real.exp (-x)) * iteratedDeriv i u x) *
              ψ (x / X)) -
          (∫ x in (X / 2)..((L_hi + 1) * X),
            Real.exp (-x) * S.eval (Real.exp (-x)) * ψ (x / X))|
        ≤ |∫ x in (X / 2)..((L_hi + 1) * X),
            (∑ i : Fin (r + 1), Real.exp (-x) * (B i).eval (Real.exp (-x)) * iteratedDeriv i u x) *
              ψ (x / X)| +
          |∫ x in (X / 2)..((L_hi + 1) * X),
            Real.exp (-x) * S.eval (Real.exp (-x)) * ψ (x / X)| := abs_sub _ _
      _ ≤ C_B * X * Real.exp (-X / 2) + C_S * X * Real.exp (-X / 2) :=
          add_le_add (le_trans hB_bound hCB_le) hS_bound
      _ = (C_B + C_S) * X * Real.exp (-X / 2) := by ring
  have hu_ibp_const : ∀ (ψ : ℝ → ℝ) (L_hi : ℝ) (_hL_hi : 2 ≤ L_hi)
      (hψ_cd : ContDiff ℝ r ψ)
      (hψ_supp : ∀ t, ¬ (1 ≤ t ∧ t ≤ L_hi) → ψ t = 0)
      (i : Fin (r + 1)),
      ∃ C_i ≥ 0, ∀ X ≥ max 1 (2 * X₀ + 1),
        |∫ x in (X / 2)..((L_hi + 1) * X), a i * iteratedDeriv i u x * ψ (x / X)| ≤
          C_i * X⁻¹ ^ (i : ℕ) := by
    intro ψ L_hi hL_hi hψ_cd hψ_supp i
    obtain ⟨Mψ, hMψ0, hMψ⟩ := exists_uniform_iteratedDeriv_bound hψ_cd hψ_supp
    refine ⟨|a i| * (2 * c₂ * (L_hi + 1) * Mψ), by positivity, fun X hX => ?_⟩
    have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hX
    have hXpos : 0 < X := by linarith
    have hlo_gt : X₀ < X / 2 := by
      have : 2 * X₀ + 1 ≤ X := le_trans (le_max_right _ _) hX
      linarith
    have hlo_le_hi : X / 2 ≤ (L_hi + 1) * X := by nlinarith
    have hsub : Set.uIcc (X / 2) ((L_hi + 1) * X) ⊆ Set.Ioi X₀ := by
      rw [Set.uIcc_of_le hlo_le_hi]
      intro x hx; exact lt_of_lt_of_le hlo_gt hx.1
    have hrew : (fun x => a i * iteratedDeriv i u x * ψ (x / X)) =
        fun x => a i * (iteratedDeriv i u x * ψ (x / X)) := by ext x; ring
    rw [hrew, intervalIntegral.integral_const_mul, abs_mul]
    have hψ_i : ContDiff ℝ i ψ := hψ_cd.of_le (by exact_mod_cast Nat.le_of_lt_succ i.isLt)
    have hv_cd : ContDiff ℝ i (fun x => ψ (x / X)) := hψ_i.comp (contDiff_id.div_const X)
    have hv_a : (fun x => ψ (x / X)) =ᶠ[nhds (X / 2)] 0 := by
      filter_upwards [eventually_lt_nhds (show X / 2 < X by linarith)] with x hx
      exact hψ_supp (x / X) (fun h => by linarith [(div_lt_one hXpos).mpr hx, h.1])
    have hv_b : (fun x => ψ (x / X)) =ᶠ[nhds ((L_hi + 1) * X)] 0 := by
      filter_upwards [eventually_gt_nhds (show L_hi * X < (L_hi + 1) * X by nlinarith)] with x hx
      exact hψ_supp (x / X) (fun h => by linarith [(lt_div_iff₀ hXpos).mpr hx, h.2])
    have hu_i : ContDiffOn ℝ i u (Set.Ioi X₀) :=
      hu_cd.of_le (by exact_mod_cast Nat.le_of_lt_succ i.isLt)
    rw [integral_iteratedDeriv_mul_eq isOpen_Ioi hsub i hu_i hv_cd hv_a hv_b, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hpt : ∀ x ∈ Set.uIoc (X / 2) ((L_hi + 1) * X),
        ‖u x * iteratedDeriv i (fun t => ψ (t / X)) x‖ ≤
          (2 * c₂ / X) * (X⁻¹ ^ (i : ℕ) * Mψ) := by
      intro x hx
      rw [Set.uIoc_of_le hlo_le_hi] at hx
      have hxgt : X₀ < x := lt_of_lt_of_le hlo_gt hx.1.le
      obtain ⟨hulo, huhi⟩ := hu_sand x hxgt
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (lt_of_lt_of_le (div_pos hc₁ (by linarith)) hulo),
          iteratedDeriv_comp_div X hXpos.ne' i ψ x, abs_mul, abs_pow, abs_inv, abs_of_pos hXpos]
      have hu_le : u x ≤ 2 * c₂ / X := by
        calc u x ≤ c₂ / x := huhi
          _ ≤ c₂ / (X / 2) := div_le_div_of_nonneg_left hc₂.le (by linarith) hx.1.le
          _ = 2 * c₂ / X := by ring
      have hψ_le : |iteratedDeriv i ψ (x / X)| ≤ Mψ :=
        hMψ i (Nat.le_of_lt_succ i.isLt) (x / X)
      exact mul_le_mul hu_le (mul_le_mul_of_nonneg_left hψ_le (by positivity))
        (by positivity) (by positivity)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlo_le_hi)] at hnorm
    have hlen : (L_hi + 1) * X - X / 2 ≤ (L_hi + 1) * X := by linarith
    calc |∫ x in (X / 2)..((L_hi + 1) * X), u x * iteratedDeriv i (fun t => ψ (t / X)) x|
        ≤ (2 * c₂ / X) * (X⁻¹ ^ (i : ℕ) * Mψ) * ((L_hi + 1) * X - X / 2) := hnorm
      _ ≤ (2 * c₂ / X) * (X⁻¹ ^ (i : ℕ) * Mψ) * ((L_hi + 1) * X) :=
          mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = 2 * c₂ * (L_hi + 1) * Mψ * X⁻¹ ^ (i : ℕ) := by
          field_simp [hXpos.ne']
  by_cases hr₀ : r₀ ≠ 0
  · -- Case 1: r₀ ≠ 0
    let ψ : ℝ → ℝ := fun t => bump r (t - 1)
    have hψ_cd : ContDiff ℝ r ψ := (contDiff_bump r).comp (contDiff_id.sub contDiff_const)
    have hψ_supp : ∀ t, ¬ (1 ≤ t ∧ t ≤ 2) → ψ t = 0 := fun t ht =>
      bump_eq_zero_of_not_mem r (fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩)
    obtain ⟨C_exp, hCexp0, hCexp⟩ := hexp_ibp_bound ψ 2 le_rfl hψ_cd hψ_supp
    choose C_i hCi0 hCi using fun i => hu_ibp_const ψ 2 le_rfl hψ_cd hψ_supp i
    let C_lin : ℝ := ∑ i : Fin (r + 1), C_i i
    let I_b : ℝ := ∫ t in (0 : ℝ)..1, bump r t
    have hIb_pos : 0 < I_b := integral_bump_pos r
    have hlead_pos : 0 < |r₀| * I_b := mul_pos (abs_pos.mpr hr₀) hIb_pos
    let X : ℝ := max (max 1 (2 * X₀ + 1)) ((C_lin + C_exp * 8 + 1) / (|r₀| * I_b) + 1)
    have hX : X ≥ max 1 (2 * X₀ + 1) := le_max_left _ _
    have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hX
    have hXpos : 0 < X := by linarith
    have hlo_gt : X₀ < X / 2 := by
      have : 2 * X₀ + 1 ≤ X := le_trans (le_max_right _ _) hX
      linarith
    have hlo_le_hi : X / 2 ≤ (2 + 1) * X := by linarith
    have hsub : Set.uIcc (X / 2) ((2 + 1) * X) ⊆ Set.Ioi X₀ := by
      rw [Set.uIcc_of_le hlo_le_hi]
      intro x hx; exact lt_of_lt_of_le hlo_gt hx.1
    have hψX_cont : Continuous (fun x => ψ (x / X)) :=
      hψ_cd.continuous.comp (continuous_id.div_const X)
    have hu_cont : ∀ i : Fin (r + 1),
        ContinuousOn (iteratedDeriv i u) (Set.uIcc (X / 2) ((2 + 1) * X)) := fun i =>
      (continuousOn_iteratedDeriv_open isOpen_Ioi hu_cd (Nat.le_of_lt_succ i.isLt)).mono hsub
    have hint_lin : ∀ i : Fin (r + 1),
        IntervalIntegrable (fun x => a i * iteratedDeriv i u x * ψ (x / X))
          volume (X / 2) ((2 + 1) * X) := fun i =>
      ContinuousOn.intervalIntegrable <|
        ((continuousOn_const.mul (hu_cont i)).mul hψX_cont.continuousOn)
    have hint_err : IntervalIntegrable (fun x =>
        ((∑ i : Fin (r + 1), Real.exp (-x) * (B i).eval (Real.exp (-x)) * iteratedDeriv i u x) -
          Real.exp (-x) * S.eval (Real.exp (-x))) * ψ (x / X))
        volume (X / 2) ((2 + 1) * X) := by
      refine ContinuousOn.intervalIntegrable ?_
      have h1 : ContinuousOn (fun x =>
          ∑ i : Fin (r + 1), Real.exp (-x) * (B i).eval (Real.exp (-x)) * iteratedDeriv i u x)
          (Set.uIcc (X / 2) ((2 + 1) * X)) :=
        continuousOn_sum_finset Finset.univ fun i _ =>
          ((Real.continuous_exp.comp continuous_neg).mul
            ((B i).continuous.comp (Real.continuous_exp.comp continuous_neg))).continuousOn.mul
            (hu_cont i)
      have h2 : ContinuousOn (fun x => Real.exp (-x) * S.eval (Real.exp (-x)))
          (Set.uIcc (X / 2) ((2 + 1) * X)) :=
        ((Real.continuous_exp.comp continuous_neg).mul
          (S.continuous.comp (Real.continuous_exp.comp continuous_neg))).continuousOn
      exact (h1.sub h2).mul hψX_cont.continuousOn
    have hode_int : ∫ x in (X / 2)..((2 + 1) * X), r₀ * ψ (x / X) =
        (∑ i : Fin (r + 1), ∫ x in (X / 2)..((2 + 1) * X), a i * iteratedDeriv i u x * ψ (x / X)) +
        ∫ x in (X / 2)..((2 + 1) * X),
          ((∑ i : Fin (r + 1), Real.exp (-x) * (B i).eval (Real.exp (-x)) * iteratedDeriv i u x) -
            Real.exp (-x) * S.eval (Real.exp (-x))) * ψ (x / X) := by
      rw [← integral_sum_finset Finset.univ fun i _ => hint_lin i,
          ← intervalIntegral.integral_add
            (intervalIntegrable_sum_finset _ fun i _ => hint_lin i) hint_err]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hlo_le_hi] at hx
      have hxeq := hode x (lt_of_lt_of_le hlo_gt hx.1)
      have hsum_mul : ∑ i : Fin (r + 1), a i * iteratedDeriv i u x * ψ (x / X) =
          (∑ i : Fin (r + 1), a i * iteratedDeriv i u x) * ψ (x / X) := by
        rw [Finset.sum_mul]
      rw [hsum_mul]
      linarith [congrArg (· * ψ (x / X)) hxeq]
    have hlhs : ∫ x in (X / 2)..((2 + 1) * X), r₀ * ψ (x / X) = r₀ * X * I_b := by
      rw [intervalIntegral.integral_const_mul]
      have hsub_int : ∫ x in (X / 2)..((2 + 1) * X), ψ (x / X) =
          X * ∫ t in ((X / 2) / X)..(((2 + 1) * X) / X), ψ t := by
        have := intervalIntegral.integral_comp_div (f := ψ)
          (a := X / 2) (b := (2 + 1) * X) hXpos.ne'
        simpa [smul_eq_mul] using this
      rw [hsub_int]
      have ha_eq : (X / 2) / X = 1 / 2 := by field_simp [hXpos.ne']
      have hb_eq : ((2 + 1) * X) / X = 3 := by field_simp [hXpos.ne']; ring
      rw [ha_eq, hb_eq]
      have h1 : ∫ t in (1 / 2 : ℝ)..3, ψ t =
          (∫ t in (1 / 2 : ℝ)..1, ψ t) + (∫ t in (1 : ℝ)..2, ψ t) + (∫ t in (2 : ℝ)..3, ψ t) := by
        have hi1 := hψ_cd.continuous.intervalIntegrable (μ := volume) (1 / 2) 1
        have hi2 := hψ_cd.continuous.intervalIntegrable (μ := volume) 1 2
        have hi3 := hψ_cd.continuous.intervalIntegrable (μ := volume) 2 3
        rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
            intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
      have hz1 : ∫ t in (1 / 2 : ℝ)..1, ψ t = 0 :=
        integral_eq_zero_of_uIoc fun t ht => by
          rw [Set.uIoc_of_le (by norm_num)] at ht
          rcases eq_or_lt_of_le ht.2 with rfl | hlt
          · simp [ψ, bump, piecewisePoly, bumpPoly]
          · exact hψ_supp t (fun h => by linarith [h.1])
      have hz3 : ∫ t in (2 : ℝ)..3, ψ t = 0 :=
        integral_eq_zero_of_uIoc fun t ht => by
          rw [Set.uIoc_of_le (by norm_num)] at ht
          exact hψ_supp t (fun h => by linarith [h.2, ht.1])
      have hmid : ∫ t in (1 : ℝ)..2, ψ t = I_b := by
        have htr := intervalIntegral.integral_comp_sub_right (bump r) (1 : ℝ) (a := 1) (b := 2)
        have h0 : (1 : ℝ) - 1 = 0 := by norm_num
        have h1' : (2 : ℝ) - 1 = 1 := by norm_num
        rw [h0, h1'] at htr
        exact htr
      rw [h1, hz1, hz3, hmid, zero_add, add_zero]
      ring
    have hexp_8 : X * Real.exp (-X / 2) ≤ 8 := by
      have h := pow_mul_exp_neg_le 1 (c := 1 / 2) (x := X) (by norm_num) hXpos
      have hl : X ^ 1 * Real.exp (-(1 / 2 : ℝ) * X) = X * Real.exp (-X / 2) := by
        rw [pow_one]; congr 2; ring
      have hr : (Nat.factorial 2 : ℝ) / ((1 / 2 : ℝ) ^ 2 * X) = 8 / X := by
        norm_num [Nat.factorial]; ring
      rw [hl, hr] at h
      exact le_trans h (div_le_self (by norm_num) hX1)
    have hrhs_le : |r₀ * X * I_b| ≤ C_lin + C_exp * 8 := by
      rw [← hlhs, hode_int]
      have hlin_le : |∑ i : Fin (r + 1), ∫ x in (X / 2)..((2 + 1) * X),
          a i * iteratedDeriv i u x * ψ (x / X)| ≤ C_lin := by
        calc |∑ i : Fin (r + 1), ∫ x in (X / 2)..((2 + 1) * X),
              a i * iteratedDeriv i u x * ψ (x / X)|
            ≤ ∑ i : Fin (r + 1), |∫ x in (X / 2)..((2 + 1) * X),
              a i * iteratedDeriv i u x * ψ (x / X)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin (r + 1), C_i i := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hinv : (X⁻¹) ^ (i : ℕ) ≤ 1 :=
                pow_le_one₀ (inv_nonneg.mpr hXpos.le) (inv_le_one_of_one_le₀ hX1)
              exact le_trans (hCi i X hX) (mul_le_of_le_one_right (hCi0 i) hinv)
      have htri := abs_add_le
        (∑ i : Fin (r + 1), ∫ x in (X / 2)..((2 + 1) * X), a i * iteratedDeriv i u x * ψ (x / X))
        (∫ x in (X / 2)..((2 + 1) * X),
          ((∑ i : Fin (r + 1), Real.exp (-x) * (B i).eval (Real.exp (-x)) *
            iteratedDeriv i u x) - Real.exp (-x) * S.eval (Real.exp (-x))) * ψ (x / X))
      have hce := hCexp X hX
      have hmul8 := mul_le_mul_of_nonneg_left hexp_8 hCexp0
      linarith [show C_exp * X * Real.exp (-X / 2) = C_exp * (X * Real.exp (-X / 2)) by ring]
    have hlhs_abs : |r₀ * X * I_b| = |r₀| * I_b * X := by
      rw [abs_mul, abs_mul, abs_of_pos hXpos, abs_of_pos hIb_pos]; ring
    rw [hlhs_abs] at hrhs_le
    have hX_big : (C_lin + C_exp * 8 + 1) / (|r₀| * I_b) < X := by
      have : (C_lin + C_exp * 8 + 1) / (|r₀| * I_b) + 1 ≤ X := le_max_right _ _
      linarith
    have hcontra := (div_lt_iff₀ hlead_pos).mp hX_big
    linarith
  · -- Case 2: r₀ = 0, so ∃ i, a i ≠ 0. Pick minimal index m!
    have hr₀_eq : r₀ = 0 := not_ne_iff.mp hr₀
    have ha_ne : ∃ i : Fin (r + 1), a i ≠ 0 := hnt.resolve_left (not_not.mpr hr₀_eq)
    let nz : Finset (Fin (r + 1)) := Finset.univ.filter (fun i => a i ≠ 0)
    have hnz_ne : nz.Nonempty := by
      obtain ⟨i, hi⟩ := ha_ne
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let m : Fin (r + 1) := nz.min' hnz_ne
    have ham_ne : a m ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem nz hnz_ne)).2
    have ha_zero_lt : ∀ i : Fin (r + 1), i < m → a i = 0 := by
      intro i hi
      by_contra hne
      have hle : m ≤ i := Finset.min'_le nz i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      exact not_lt_of_ge hle hi
    let M : ℝ := max 2 (4 * (2 : ℝ) ^ (m : ℕ) * c₂ / c₁)
    have hM2 : 2 ≤ M := le_max_left _ _
    have hMpos : 0 < M := by linarith
    have hM_bound : (2 : ℝ) ^ (m : ℕ) * c₂ / M ≤ c₁ / 4 := by
      have hge : 4 * (2 : ℝ) ^ (m : ℕ) * c₂ / c₁ ≤ M := le_max_right _ _
      have h1 := (div_le_iff₀ hc₁).mp hge
      rw [div_le_iff₀ hMpos]
      linarith
    let b₁ : ℝ → ℝ := fun t => bump r (t - 1)
    have hb₁_cd : ContDiff ℝ r b₁ := (contDiff_bump r).comp (contDiff_id.sub contDiff_const)
    have hb₁_supp : ∀ t, ¬ (1 ≤ t ∧ t ≤ 2) → b₁ t = 0 := fun t ht =>
      bump_eq_zero_of_not_mem r (fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩)
    let ψ₀ : ℝ → ℝ := movAvgIter M m b₁
    have hψ₀_cd : ContDiff ℝ r ψ₀ :=
      (contDiff_movAvgIter M m r hb₁_cd).of_le (by exact_mod_cast Nat.le_add_right r m)
    let L_hi : ℝ := 2 + (m : ℝ) * M
    have hL_hi : 2 ≤ L_hi := by
      have : 0 ≤ (m : ℝ) * M := mul_nonneg (Nat.cast_nonneg _) hMpos.le
      linarith
    have hψ₀_supp : ∀ t, ¬ (1 ≤ t ∧ t ≤ L_hi) → ψ₀ t = 0 := fun t ht =>
      movAvgIter_eq_zero_of_outside M hMpos.le m hb₁_supp ht
    let I_b : ℝ := ∫ t in (0 : ℝ)..1, bump r t
    have hIb_pos : 0 < I_b := integral_bump_pos r
    have hlead_lo : ∀ X ≥ max 1 (2 * X₀ + 1),
        (c₁ / 4) * I_b ≤ ∫ x in (X / 2)..((L_hi + 1) * X), u x * iteratedDeriv m ψ₀ (x / X) := by
      intro X hX
      have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hX
      have hXpos : 0 < X := by linarith
      have hlo_gt : X₀ < X / 2 := by
        have : 2 * X₀ + 1 ≤ X := le_trans (le_max_right _ _) hX
        linarith
      have hlo_le_hi : X / 2 ≤ (L_hi + 1) * X := by nlinarith
      have hsub : Set.uIcc (X / 2) ((L_hi + 1) * X) ⊆ Set.Ioi X₀ := by
        rw [Set.uIcc_of_le hlo_le_hi]
        intro x hx; exact lt_of_lt_of_le hlo_gt hx.1
      have hderiv_m : ∀ x, iteratedDeriv m ψ₀ (x / X) =
          ∑ j ∈ Finset.range ((m : ℕ) + 1),
            (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) * b₁ (x / X - (j : ℝ) * M) := fun x =>
        iteratedDeriv_movAvgIter M m
          (hb₁_cd.of_le (by exact_mod_cast Nat.le_of_lt_succ m.isLt)) (x / X)
      have hu_c : ContinuousOn u (Set.uIcc (X / 2) ((L_hi + 1) * X)) :=
        hu_cd.continuousOn.mono hsub
      have hterm_int : ∀ j : ℕ, IntervalIntegrable
          (fun x => (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) * (u x * b₁ (x / X - (j : ℝ) * M)))
          volume (X / 2) ((L_hi + 1) * X) := fun j =>
        ContinuousOn.intervalIntegrable <|
          continuousOn_const.mul (hu_c.mul ((hb₁_cd.continuous.comp
            ((continuous_id.div_const X).sub continuous_const)).continuousOn))
      have hrew : (fun x => u x * iteratedDeriv m ψ₀ (x / X)) =
          fun x => ∑ j ∈ Finset.range ((m : ℕ) + 1),
            (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) * (u x * b₁ (x / X - (j : ℝ) * M)) := by
        ext x
        rw [hderiv_m x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hrew, integral_sum_finset _ fun j _ => hterm_int j, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, one_mul, Nat.cast_zero,
        zero_mul, sub_zero]
      have huX_c : ContinuousOn (fun t => u (X * t)) (Set.Icc (1 / 2) (L_hi + 1)) :=
        hu_cd.continuousOn.comp (continuous_const.mul continuous_id).continuousOn fun t ht => by
          change X₀ < X * t; nlinarith [ht.1]
      have hj0_lo : (c₁ / 2) * I_b ≤
          ∫ x in (X / 2)..((L_hi + 1) * X), u x * b₁ (x / X) := by
        have hcomp : ∫ x in (X / 2)..((L_hi + 1) * X), u x * b₁ (x / X) =
            ∫ x in (X / 2)..((L_hi + 1) * X), (fun t => u (X * t) * b₁ t) (x / X) := by
          refine intervalIntegral.integral_congr fun x _ => ?_
          dsimp only
          rw [mul_div_cancel₀ x hXpos.ne']
        rw [hcomp]
        have hchg := intervalIntegral.integral_comp_div
          (f := fun t => u (X * t) * b₁ t) (a := X / 2) (b := (L_hi + 1) * X) hXpos.ne'
        simp only [smul_eq_mul] at hchg
        rw [hchg]
        have ha_eq : (X / 2) / X = 1 / 2 := by field_simp [hXpos.ne']
        have hb_eq : ((L_hi + 1) * X) / X = L_hi + 1 := by field_simp [hXpos.ne']
        rw [ha_eq, hb_eq]
        have hfn_c : ContinuousOn (fun t => u (X * t) * b₁ t) (Set.Icc (1 / 2) (L_hi + 1)) :=
          huX_c.mul hb₁_cd.continuous.continuousOn
        have hsplit : ∫ t in (1 / 2 : ℝ)..(L_hi + 1), u (X * t) * b₁ t =
            (∫ t in (1 / 2 : ℝ)..1, u (X * t) * b₁ t) +
            (∫ t in (1 : ℝ)..2, u (X * t) * b₁ t) +
            (∫ t in (2 : ℝ)..(L_hi + 1), u (X * t) * b₁ t) := by
          have hi1 : IntervalIntegrable (fun t => u (X * t) * b₁ t) volume (1 / 2) 1 :=
            (hfn_c.mono (by
              rw [Set.uIcc_of_le (by norm_num)]
              intro t ht; exact ⟨ht.1, by linarith [ht.2]⟩)).intervalIntegrable
          have hi2 : IntervalIntegrable (fun t => u (X * t) * b₁ t) volume 1 2 :=
            (hfn_c.mono (by
              rw [Set.uIcc_of_le (by norm_num)]
              intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)).intervalIntegrable
          have hi3 : IntervalIntegrable (fun t => u (X * t) * b₁ t) volume 2 (L_hi + 1) :=
            (hfn_c.mono (by
              rw [Set.uIcc_of_le (by linarith)]
              intro t ht; exact ⟨by linarith [ht.1], ht.2⟩)).intervalIntegrable
          rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
              intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
        have hz1 : ∫ t in (1 / 2 : ℝ)..1, u (X * t) * b₁ t = 0 :=
          integral_eq_zero_of_uIoc fun t ht => by
            rw [Set.uIoc_of_le (by norm_num)] at ht
            rcases eq_or_lt_of_le ht.2 with rfl | hlt
            · simp [b₁, bump, piecewisePoly, bumpPoly]
            · simp [hb₁_supp t (fun h => by linarith [h.1])]
        have hz3 : ∫ t in (2 : ℝ)..(L_hi + 1), u (X * t) * b₁ t = 0 :=
          integral_eq_zero_of_uIoc fun t ht => by
            rw [Set.uIoc_of_le (by linarith)] at ht
            simp [hb₁_supp t (fun h => by linarith [h.2, ht.1])]
        rw [hsplit, hz1, hz3, zero_add, add_zero]
        have hXint : X * ∫ t in (1 : ℝ)..2, u (X * t) * b₁ t =
            ∫ t in (1 : ℝ)..2, X * (u (X * t) * b₁ t) :=
          (intervalIntegral.integral_const_mul X (fun t => u (X * t) * b₁ t)).symm
        rw [hXint]
        have hhi2 : IntervalIntegrable (fun t => X * (u (X * t) * b₁ t)) volume 1 2 := by
          have hsub12 : ContinuousOn (fun t => u (X * t) * b₁ t) (Set.uIcc 1 2) :=
            hfn_c.mono (by
              rw [Set.uIcc_of_le (by norm_num)]
              intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          exact hsub12.intervalIntegrable.const_mul X
        have hlo_int : ∫ t in (1 : ℝ)..2, (c₁ / 2) * b₁ t ≤
            ∫ t in (1 : ℝ)..2, X * (u (X * t) * b₁ t) := by
          refine intervalIntegral.integral_mono_on (by norm_num)
            (hb₁_cd.continuous.intervalIntegrable (μ := volume) 1 2 |>.const_mul _) hhi2
            fun t ht => ?_
          have hXt : X₀ < X * t := by nlinarith only [hlo_gt, hXpos, ht.1]
          have hulo := (hu_sand (X * t) hXt).1
          have hXu : c₁ / 2 ≤ X * u (X * t) := by
            have h2 := mul_le_mul_of_nonneg_left hulo hXpos.le
            have hlhs : X * (c₁ / (X * t)) = c₁ / t := by field_simp [hXpos.ne']
            rw [hlhs] at h2
            exact le_trans (div_le_div_of_nonneg_left hc₁.le (by linarith [ht.1]) ht.2) h2
          have hmul_b := mul_le_mul_of_nonneg_right hXu (bump_nonneg r (t - 1))
          have heq_mul : X * (u (X * t) * b₁ t) = X * u (X * t) * b₁ t := by ring
          rw [heq_mul]
          exact hmul_b
        have hIb_eq : ∫ t in (1 : ℝ)..2, (c₁ / 2) * b₁ t = (c₁ / 2) * I_b := by
          rw [intervalIntegral.integral_const_mul]
          refine congrArg ((c₁ / 2) * ·) ?_
          have htr := intervalIntegral.integral_comp_sub_right (bump r) (1 : ℝ) (a := 1) (b := 2)
          have h0 : (1 : ℝ) - 1 = 0 := by norm_num
          have h1' : (2 : ℝ) - 1 = 1 := by norm_num
          rw [h0, h1'] at htr
          exact htr
        rw [← hIb_eq]
        exact hlo_int
      have htail_hi : |∑ k ∈ Finset.range m,
          ∫ x in (X / 2)..((L_hi + 1) * X),
            (-1 : ℝ) ^ (k + 1) * (Nat.choose m (k + 1) : ℝ) *
              (u x * b₁ (x / X - ((k + 1 : ℕ) : ℝ) * M))| ≤ (c₁ / 4) * I_b := by
        have hterm_le : ∀ k ∈ Finset.range m,
            |∫ x in (X / 2)..((L_hi + 1) * X),
              u x * b₁ (x / X - ((k + 1 : ℕ) : ℝ) * M)| ≤ (c₂ / M) * I_b := by
          intro k hk
          have hk_lt : k < (m : ℕ) := Finset.mem_range.mp hk
          set j : ℕ := k + 1
          have hj_le : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk_lt
          have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_pos k
          have hcomp : ∫ x in (X / 2)..((L_hi + 1) * X), u x * b₁ (x / X - (j : ℝ) * M) =
              ∫ x in (X / 2)..((L_hi + 1) * X),
                (fun t => u (X * t) * b₁ (t - (j : ℝ) * M)) (x / X) := by
            refine intervalIntegral.integral_congr fun x _ => ?_
            dsimp only
            rw [mul_div_cancel₀ x hXpos.ne']
          rw [hcomp]
          have hchg := intervalIntegral.integral_comp_div
            (f := fun t => u (X * t) * b₁ (t - (j : ℝ) * M))
            (a := X / 2) (b := (L_hi + 1) * X) hXpos.ne'
          simp only [smul_eq_mul] at hchg
          rw [hchg]
          have ha_eq : (X / 2) / X = 1 / 2 := by field_simp [hXpos.ne']
          have hb_eq : ((L_hi + 1) * X) / X = L_hi + 1 := by field_simp [hXpos.ne']
          rw [ha_eq, hb_eq]
          let lo_j : ℝ := 1 + (j : ℝ) * M
          let hi_j : ℝ := 2 + (j : ℝ) * M
          have hfn_c : ContinuousOn (fun t => u (X * t) * b₁ (t - (j : ℝ) * M))
              (Set.Icc (1 / 2) (L_hi + 1)) :=
            huX_c.mul (hb₁_cd.continuous.comp (continuous_id.sub continuous_const)).continuousOn
          have hlo_ge : (1 / 2 : ℝ) ≤ lo_j := by nlinarith
          have hlo_le : lo_j ≤ hi_j := by linarith
          have hhi_le : hi_j ≤ L_hi + 1 := by simp only [hi_j, L_hi]; nlinarith
          have hsplit : ∫ t in (1 / 2 : ℝ)..(L_hi + 1), u (X * t) * b₁ (t - (j : ℝ) * M) =
              (∫ t in (1 / 2 : ℝ)..lo_j, u (X * t) * b₁ (t - (j : ℝ) * M)) +
              (∫ t in lo_j..hi_j, u (X * t) * b₁ (t - (j : ℝ) * M)) +
              (∫ t in hi_j..(L_hi + 1), u (X * t) * b₁ (t - (j : ℝ) * M)) := by
            have hi1 : IntervalIntegrable (fun t => u (X * t) * b₁ (t - (j : ℝ) * M))
                volume (1 / 2) lo_j :=
              (hfn_c.mono (by
                rw [Set.uIcc_of_le hlo_ge]
                intro t ht; exact ⟨ht.1, le_trans ht.2 (hlo_le.trans hhi_le)⟩)).intervalIntegrable
            have hi2 : IntervalIntegrable (fun t => u (X * t) * b₁ (t - (j : ℝ) * M))
                volume lo_j hi_j :=
              (hfn_c.mono (by
                rw [Set.uIcc_of_le hlo_le]
                intro t ht; exact ⟨le_trans hlo_ge ht.1, le_trans ht.2 hhi_le⟩)).intervalIntegrable
            have hi3 : IntervalIntegrable (fun t => u (X * t) * b₁ (t - (j : ℝ) * M))
                volume hi_j (L_hi + 1) :=
              (hfn_c.mono (by
                rw [Set.uIcc_of_le hhi_le]
                intro t ht; exact ⟨le_trans (hlo_ge.trans hlo_le) ht.1, ht.2⟩)).intervalIntegrable
            rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
                intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
          have hz1 : ∫ t in (1 / 2 : ℝ)..lo_j, u (X * t) * b₁ (t - (j : ℝ) * M) = 0 :=
            integral_eq_zero_of_uIoc fun t ht => by
              rw [Set.uIoc_of_le hlo_ge] at ht
              rcases eq_or_lt_of_le ht.2 with rfl | hlt
              · simp [lo_j, b₁, bump, piecewisePoly, bumpPoly]
              · simp [hb₁_supp (t - (j : ℝ) * M) (fun h => by linarith [h.1])]
          have hz3 : ∫ t in hi_j..(L_hi + 1), u (X * t) * b₁ (t - (j : ℝ) * M) = 0 :=
            integral_eq_zero_of_uIoc fun t ht => by
              rw [Set.uIoc_of_le hhi_le] at ht
              simp [hb₁_supp (t - (j : ℝ) * M) (fun h => by linarith [h.2, ht.1])]
          rw [hsplit, hz1, hz3, zero_add, add_zero]
          have hXint : X * ∫ t in lo_j..hi_j, u (X * t) * b₁ (t - (j : ℝ) * M) =
              ∫ t in lo_j..hi_j, X * (u (X * t) * b₁ (t - (j : ℝ) * M)) :=
            (intervalIntegral.integral_const_mul X (fun t => u (X * t) * b₁ (t - (j : ℝ) * M))).symm
          rw [hXint]
          have hhi2 : IntervalIntegrable (fun t => X * (u (X * t) * b₁ (t - (j : ℝ) * M)))
              volume lo_j hi_j :=
            ((hfn_c.mono (by
              rw [Set.uIcc_of_le hlo_le]
              intro t ht
              exact ⟨le_trans hlo_ge ht.1, le_trans ht.2 hhi_le⟩)).intervalIntegrable).const_mul X
          have hnn_int : 0 ≤ ∫ t in lo_j..hi_j, X * (u (X * t) * b₁ (t - (j : ℝ) * M)) := by
            refine intervalIntegral.integral_nonneg hlo_le fun t ht => ?_
            have hXt : X₀ < X * t := by nlinarith only [hlo_gt, hXpos, hlo_ge, ht.1]
            have hupos : 0 ≤ u (X * t) :=
              le_trans (div_nonneg hc₁.le (by linarith only [hX₀, hXt])) (hu_sand (X * t) hXt).1
            exact mul_nonneg hXpos.le (mul_nonneg hupos (bump_nonneg r _))
          rw [abs_of_nonneg hnn_int]
          have hup_int : ∫ t in lo_j..hi_j, X * (u (X * t) * b₁ (t - (j : ℝ) * M)) ≤
              ∫ t in lo_j..hi_j, (c₂ / M) * b₁ (t - (j : ℝ) * M) := by
            refine intervalIntegral.integral_mono_on hlo_le hhi2
              ((hb₁_cd.continuous.comp (continuous_id.sub continuous_const)).intervalIntegrable
                (μ := volume) _ _ |>.const_mul _)
              fun t ht => ?_
            have hXt : X₀ < X * t := by nlinarith only [hlo_gt, hXpos, hlo_ge, ht.1]
            have huhi := (hu_sand (X * t) hXt).2
            have ht_ge_M : M ≤ t := by
              have hlo_def : lo_j = 1 + (j : ℝ) * M := rfl
              nlinarith only [hj1, hMpos, ht.1, hlo_def]
            have hXu : X * u (X * t) ≤ c₂ / M := by
              have h1 := mul_le_mul_of_nonneg_left huhi hXpos.le
              have hrhs : X * (c₂ / (X * t)) = c₂ / t := by field_simp [hXpos.ne']
              rw [hrhs] at h1
              exact le_trans h1 (div_le_div_of_nonneg_left hc₂.le hMpos ht_ge_M)
            have hmul_b := mul_le_mul_of_nonneg_right hXu (bump_nonneg r (t - (j : ℝ) * M - 1))
            have heq_mul : X * (u (X * t) * b₁ (t - (j : ℝ) * M)) =
                X * u (X * t) * b₁ (t - (j : ℝ) * M) := by ring
            rw [heq_mul]
            exact hmul_b
          have hIb_eq : ∫ t in lo_j..hi_j, (c₂ / M) * b₁ (t - (j : ℝ) * M) = (c₂ / M) * I_b := by
            rw [intervalIntegral.integral_const_mul]
            refine congrArg ((c₂ / M) * ·) ?_
            have h1 :=
              intervalIntegral.integral_comp_sub_right b₁ ((j : ℝ) * M) (a := lo_j) (b := hi_j)
            have h2 : lo_j - (j : ℝ) * M = 1 := by simp only [lo_j]; ring
            have h3 : hi_j - (j : ℝ) * M = 2 := by simp only [hi_j]; ring
            rw [h2, h3] at h1
            rw [h1]
            have htr := intervalIntegral.integral_comp_sub_right (bump r) (1 : ℝ) (a := 1) (b := 2)
            have h0 : (1 : ℝ) - 1 = 0 := by norm_num
            have h1' : (2 : ℝ) - 1 = 1 := by norm_num
            rw [h0, h1'] at htr
            exact htr
          rw [← hIb_eq]
          exact hup_int
        calc |∑ k ∈ Finset.range m, ∫ x in (X / 2)..((L_hi + 1) * X),
              (-1 : ℝ) ^ (k + 1) * (Nat.choose m (k + 1) : ℝ) *
                (u x * b₁ (x / X - ((k + 1 : ℕ) : ℝ) * M))|
            ≤ ∑ k ∈ Finset.range m, |∫ x in (X / 2)..((L_hi + 1) * X),
              (-1 : ℝ) ^ (k + 1) * (Nat.choose m (k + 1) : ℝ) *
                (u x * b₁ (x / X - ((k + 1 : ℕ) : ℝ) * M))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range m, (Nat.choose m (k + 1) : ℝ) * ((c₂ / M) * I_b) := by
              refine Finset.sum_le_sum fun k hk => ?_
              rw [intervalIntegral.integral_const_mul, abs_mul, abs_mul, abs_pow, abs_neg,
                  abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              exact mul_le_mul_of_nonneg_left (hterm_le k hk) (Nat.cast_nonneg _)
          _ = (∑ k ∈ Finset.range m, (Nat.choose m (k + 1) : ℝ)) * ((c₂ / M) * I_b) := by
              rw [← Finset.sum_mul]
          _ ≤ (2 : ℝ) ^ (m : ℕ) * ((c₂ / M) * I_b) := by
              have hsum_le : ∑ k ∈ Finset.range m, (Nat.choose m (k + 1) : ℝ) ≤
                  (2 : ℝ) ^ (m : ℕ) := by
                have htot : ∑ j ∈ Finset.range ((m : ℕ) + 1), (Nat.choose m j : ℝ) =
                    (2 : ℝ) ^ (m : ℕ) := by exact_mod_cast Nat.sum_range_choose m
                rw [Finset.sum_range_succ'] at htot
                have h0 : (0 : ℝ) ≤ (Nat.choose m 0 : ℝ) := Nat.cast_nonneg _
                linarith
              exact mul_le_mul_of_nonneg_right hsum_le (by positivity)
          _ = ((2 : ℝ) ^ (m : ℕ) * c₂ / M) * I_b := by ring
          _ ≤ (c₁ / 4) * I_b := mul_le_mul_of_nonneg_right hM_bound hIb_pos.le
      have hneg_le := (abs_le.mp htail_hi).1
      linarith
    obtain ⟨C_exp, hCexp0, hCexp⟩ := hexp_ibp_bound ψ₀ L_hi hL_hi hψ₀_cd hψ₀_supp
    choose C_i hCi0 hCi using fun i => hu_ibp_const ψ₀ L_hi hL_hi hψ₀_cd hψ₀_supp i
    let C_hi : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin (r + 1) => m < i), C_i i
    let K_exp : ℝ := (Nat.factorial ((m : ℕ) + 2) : ℝ) / ((1 / 2 : ℝ) ^ ((m : ℕ) + 2))
    let target : ℝ := |a m| * ((c₁ / 4) * I_b)
    have htarget_pos : 0 < target := mul_pos (abs_pos.mpr ham_ne) (by positivity)
    let X : ℝ := max (max 1 (2 * X₀ + 1)) ((C_hi + C_exp * K_exp + 1) / target + 1)
    have hX : X ≥ max 1 (2 * X₀ + 1) := le_max_left _ _
    have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hX
    have hXpos : 0 < X := by linarith
    have hlo_gt : X₀ < X / 2 := by
      have : 2 * X₀ + 1 ≤ X := le_trans (le_max_right _ _) hX
      linarith
    have hlo_le_hi : X / 2 ≤ (L_hi + 1) * X := by nlinarith
    have hsub : Set.uIcc (X / 2) ((L_hi + 1) * X) ⊆ Set.Ioi X₀ := by
      rw [Set.uIcc_of_le hlo_le_hi]
      intro x hx; exact lt_of_lt_of_le hlo_gt hx.1
    have hψX_cont : Continuous (fun x => ψ₀ (x / X)) :=
      hψ₀_cd.continuous.comp (continuous_id.div_const X)
    have hu_cont : ∀ i : Fin (r + 1),
        ContinuousOn (iteratedDeriv i u) (Set.uIcc (X / 2) ((L_hi + 1) * X)) := fun i =>
      (continuousOn_iteratedDeriv_open isOpen_Ioi hu_cd (Nat.le_of_lt_succ i.isLt)).mono hsub
    have hint_lin : ∀ i : Fin (r + 1),
        IntervalIntegrable (fun x => a i * iteratedDeriv i u x * ψ₀ (x / X))
          volume (X / 2) ((L_hi + 1) * X) := fun i =>
      ContinuousOn.intervalIntegrable <|
        ((continuousOn_const.mul (hu_cont i)).mul hψX_cont.continuousOn)
    have hint_err : IntervalIntegrable (fun x =>
        ((∑ i : Fin (r + 1), Real.exp (-x) * (B i).eval (Real.exp (-x)) * iteratedDeriv i u x) -
          Real.exp (-x) * S.eval (Real.exp (-x))) * ψ₀ (x / X))
        volume (X / 2) ((L_hi + 1) * X) := by
      refine ContinuousOn.intervalIntegrable ?_
      have h1 : ContinuousOn (fun x =>
          ∑ i : Fin (r + 1), Real.exp (-x) * (B i).eval (Real.exp (-x)) * iteratedDeriv i u x)
          (Set.uIcc (X / 2) ((L_hi + 1) * X)) :=
        continuousOn_sum_finset Finset.univ fun i _ =>
          ((Real.continuous_exp.comp continuous_neg).mul
            ((B i).continuous.comp (Real.continuous_exp.comp continuous_neg))).continuousOn.mul
            (hu_cont i)
      have h2 : ContinuousOn (fun x => Real.exp (-x) * S.eval (Real.exp (-x)))
          (Set.uIcc (X / 2) ((L_hi + 1) * X)) :=
        ((Real.continuous_exp.comp continuous_neg).mul
          (S.continuous.comp (Real.continuous_exp.comp continuous_neg))).continuousOn
      exact (h1.sub h2).mul hψX_cont.continuousOn
    have hode_int : (∑ i : Fin (r + 1), ∫ x in (X / 2)..((L_hi + 1) * X),
          a i * iteratedDeriv i u x * ψ₀ (x / X)) +
        (∫ x in (X / 2)..((L_hi + 1) * X),
          ((∑ i : Fin (r + 1), Real.exp (-x) * (B i).eval (Real.exp (-x)) * iteratedDeriv i u x) -
            Real.exp (-x) * S.eval (Real.exp (-x))) * ψ₀ (x / X)) = 0 := by
      rw [← integral_sum_finset Finset.univ fun i _ => hint_lin i,
          ← intervalIntegral.integral_add
            (intervalIntegrable_sum_finset _ fun i _ => hint_lin i) hint_err]
      refine integral_eq_zero_of_uIoc fun x hx => ?_
      rw [Set.uIoc_of_le hlo_le_hi] at hx
      have hxeq := hode x (lt_of_lt_of_le hlo_gt hx.1.le)
      rw [hr₀_eq, zero_add] at hxeq
      have hsum_mul : ∑ i : Fin (r + 1), a i * iteratedDeriv i u x * ψ₀ (x / X) =
          (∑ i : Fin (r + 1), a i * iteratedDeriv i u x) * ψ₀ (x / X) := by
        rw [Finset.sum_mul]
      rw [hsum_mul]
      linarith [congrArg (· * ψ₀ (x / X)) hxeq]
    have hsplit_sum : ∑ i : Fin (r + 1), ∫ x in (X / 2)..((L_hi + 1) * X),
          a i * iteratedDeriv i u x * ψ₀ (x / X) =
        (∫ x in (X / 2)..((L_hi + 1) * X), a m * iteratedDeriv m u x * ψ₀ (x / X)) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (r + 1) => m < i),
          ∫ x in (X / 2)..((L_hi + 1) * X), a i * iteratedDeriv i u x * ψ₀ (x / X) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
      congr 1
      symm
      refine Finset.sum_subset (fun i hi => Finset.mem_erase.mpr
        ⟨(Finset.mem_filter.mp hi).2.ne', Finset.mem_univ i⟩) ?_
      intro i hi hnot
      have hne : i ≠ m := (Finset.mem_erase.mp hi).1
      have hlt : i < m := lt_of_le_of_ne (not_lt.mp fun hgt =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩)) hne
      simp [ha_zero_lt i hlt]
    have hm_abs : target ≤ X ^ (m : ℕ) *
        |∫ x in (X / 2)..((L_hi + 1) * X), a m * iteratedDeriv m u x * ψ₀ (x / X)| := by
      have hrew : (fun x => a m * iteratedDeriv m u x * ψ₀ (x / X)) =
          fun x => a m * (iteratedDeriv m u x * ψ₀ (x / X)) := by ext x; ring
      rw [hrew, intervalIntegral.integral_const_mul, abs_mul]
      have hψ_m : ContDiff ℝ m ψ₀ := hψ₀_cd.of_le (by exact_mod_cast Nat.le_of_lt_succ m.isLt)
      have hv_cd : ContDiff ℝ m (fun x => ψ₀ (x / X)) := hψ_m.comp (contDiff_id.div_const X)
      have hv_a : (fun x => ψ₀ (x / X)) =ᶠ[nhds (X / 2)] 0 := by
        filter_upwards [eventually_lt_nhds (show X / 2 < X by linarith)] with x hx
        exact hψ₀_supp (x / X) (fun h => by linarith [(div_lt_one hXpos).mpr hx, h.1])
      have hv_b : (fun x => ψ₀ (x / X)) =ᶠ[nhds ((L_hi + 1) * X)] 0 := by
        filter_upwards [eventually_gt_nhds (show L_hi * X < (L_hi + 1) * X by nlinarith)] with x hx
        exact hψ₀_supp (x / X) (fun h => by linarith [(lt_div_iff₀ hXpos).mpr hx, h.2])
      have hu_m : ContDiffOn ℝ m u (Set.Ioi X₀) :=
        hu_cd.of_le (by exact_mod_cast Nat.le_of_lt_succ m.isLt)
      rw [integral_iteratedDeriv_mul_eq isOpen_Ioi hsub m hu_m hv_cd hv_a hv_b, abs_mul, abs_pow,
          abs_neg, abs_one, one_pow, one_mul]
      have hdiv_rew : (fun x => u x * iteratedDeriv m (fun t => ψ₀ (t / X)) x) =
          fun x => X⁻¹ ^ (m : ℕ) * (u x * iteratedDeriv m ψ₀ (x / X)) := by
        ext x; rw [iteratedDeriv_comp_div X hXpos.ne' m ψ₀ x]; ring
      rw [hdiv_rew, intervalIntegral.integral_const_mul, abs_mul, abs_pow, abs_inv,
          abs_of_pos hXpos]
      have hcancel : X ^ (m : ℕ) * (|a m| * (X⁻¹ ^ (m : ℕ) *
          |∫ x in (X / 2)..((L_hi + 1) * X), u x * iteratedDeriv m ψ₀ (x / X)|)) =
          |a m| * |∫ x in (X / 2)..((L_hi + 1) * X), u x * iteratedDeriv m ψ₀ (x / X)| := by
        rw [inv_pow]; field_simp [hXpos.ne']
      rw [hcancel]
      exact mul_le_mul_of_nonneg_left (le_trans (hlead_lo X hX) (le_abs_self _)) (abs_nonneg _)
    have hhi_bound : X ^ (m : ℕ) * |∑ i ∈ Finset.univ.filter (fun i : Fin (r + 1) => m < i),
        ∫ x in (X / 2)..((L_hi + 1) * X), a i * iteratedDeriv i u x * ψ₀ (x / X)| ≤
        C_hi / X := by
      calc X ^ (m : ℕ) * |∑ i ∈ Finset.univ.filter (fun i : Fin (r + 1) => m < i),
            ∫ x in (X / 2)..((L_hi + 1) * X), a i * iteratedDeriv i u x * ψ₀ (x / X)|
          ≤ X ^ (m : ℕ) * ∑ i ∈ Finset.univ.filter (fun i : Fin (r + 1) => m < i),
            |∫ x in (X / 2)..((L_hi + 1) * X), a i * iteratedDeriv i u x * ψ₀ (x / X)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ = ∑ i ∈ Finset.univ.filter (fun i : Fin (r + 1) => m < i),
            X ^ (m : ℕ) * |∫ x in (X / 2)..((L_hi + 1) * X),
              a i * iteratedDeriv i u x * ψ₀ (x / X)| := Finset.mul_sum _ _ _
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (r + 1) => m < i), C_i i / X := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hmi : (m : ℕ) + 1 ≤ (i : ℕ) := Nat.succ_le_of_lt (Finset.mem_filter.mp hi).2
            have hpow : X ^ (m : ℕ) * X⁻¹ ^ (i : ℕ) ≤ X⁻¹ := by
              have hinv_le : X⁻¹ ^ (i : ℕ) ≤ X⁻¹ ^ ((m : ℕ) + 1) :=
                pow_le_pow_of_le_one (inv_nonneg.mpr hXpos.le) (inv_le_one_of_one_le₀ hX1) hmi
              calc X ^ (m : ℕ) * X⁻¹ ^ (i : ℕ)
                  ≤ X ^ (m : ℕ) * X⁻¹ ^ ((m : ℕ) + 1) :=
                    mul_le_mul_of_nonneg_left hinv_le (by positivity)
                _ = X⁻¹ := by rw [pow_succ, inv_pow]; field_simp [hXpos.ne']
            calc X ^ (m : ℕ) * |∫ x in (X / 2)..((L_hi + 1) * X),
                  a i * iteratedDeriv i u x * ψ₀ (x / X)|
                ≤ X ^ (m : ℕ) * (C_i i * X⁻¹ ^ (i : ℕ)) :=
                  mul_le_mul_of_nonneg_left (hCi i X hX) (by positivity)
              _ = C_i i * (X ^ (m : ℕ) * X⁻¹ ^ (i : ℕ)) := by ring
              _ ≤ C_i i * X⁻¹ := mul_le_mul_of_nonneg_left hpow (hCi0 i)
              _ = C_i i / X := (div_eq_mul_inv _ _).symm
        _ = C_hi / X := by rw [← Finset.sum_div]
    have hexp_bound : X ^ (m : ℕ) * |∫ x in (X / 2)..((L_hi + 1) * X),
        ((∑ i : Fin (r + 1), Real.exp (-x) * (B i).eval (Real.exp (-x)) * iteratedDeriv i u x) -
          Real.exp (-x) * S.eval (Real.exp (-x))) * ψ₀ (x / X)| ≤
        C_exp * K_exp / X := by
      have hdecay := pow_mul_exp_neg_le ((m : ℕ) + 1) (c := 1 / 2) (x := X) (by norm_num) hXpos
      have hl : X ^ ((m : ℕ) + 1) * Real.exp (-(1 / 2 : ℝ) * X) =
          X ^ (m : ℕ) * (X * Real.exp (-X / 2)) := by
        rw [pow_succ, show -(1 / 2 : ℝ) * X = -X / 2 by ring]; ring
      have hr : (Nat.factorial ((m : ℕ) + 1 + 1) : ℝ) / ((1 / 2 : ℝ) ^ ((m : ℕ) + 1 + 1) * X) =
          K_exp / X := by
        simp only [K_exp]; ring
      rw [hl, hr] at hdecay
      calc X ^ (m : ℕ) * |∫ x in (X / 2)..((L_hi + 1) * X),
            ((∑ i : Fin (r + 1), Real.exp (-x) * (B i).eval (Real.exp (-x)) * iteratedDeriv i u x) -
              Real.exp (-x) * S.eval (Real.exp (-x))) * ψ₀ (x / X)|
          ≤ X ^ (m : ℕ) * (C_exp * X * Real.exp (-X / 2)) :=
            mul_le_mul_of_nonneg_left (hCexp X hX) (by positivity)
        _ = C_exp * (X ^ (m : ℕ) * (X * Real.exp (-X / 2))) := by ring
        _ ≤ C_exp * (K_exp / X) := mul_le_mul_of_nonneg_left hdecay hCexp0
        _ = C_exp * K_exp / X := by ring
    have htri : X ^ (m : ℕ) *
        |∫ x in (X / 2)..((L_hi + 1) * X), a m * iteratedDeriv m u x * ψ₀ (x / X)| ≤
        (C_hi + C_exp * K_exp) / X := by
      rw [hsplit_sum] at hode_int
      set I_m := ∫ x in (X / 2)..((L_hi + 1) * X), a m * iteratedDeriv m u x * ψ₀ (x / X)
      set I_hi := ∑ i ∈ Finset.univ.filter (fun i : Fin (r + 1) => m < i),
        ∫ x in (X / 2)..((L_hi + 1) * X), a i * iteratedDeriv i u x * ψ₀ (x / X)
      set I_exp := ∫ x in (X / 2)..((L_hi + 1) * X),
        ((∑ i : Fin (r + 1), Real.exp (-x) * (B i).eval (Real.exp (-x)) *
          iteratedDeriv i u x) - Real.exp (-x) * S.eval (Real.exp (-x))) * ψ₀ (x / X)
      have hm_eq : I_m = -(I_hi + I_exp) := by linarith only [hode_int]
      rw [hm_eq, abs_neg]
      have hmul_tri : X ^ (m : ℕ) * |I_hi + I_exp| ≤
          X ^ (m : ℕ) * (|I_hi| + |I_exp|) :=
        mul_le_mul_of_nonneg_left (abs_add_le I_hi I_exp) (pow_nonneg hXpos.le (m : ℕ))
      have hdist : X ^ (m : ℕ) * (|I_hi| + |I_exp|) =
          X ^ (m : ℕ) * |I_hi| + X ^ (m : ℕ) * |I_exp| := mul_add _ _ _
      have hfrac : C_hi / X + C_exp * K_exp / X = (C_hi + C_exp * K_exp) / X := by ring
      linarith only [hmul_tri, hdist, hhi_bound, hexp_bound, hfrac]
    have hX_big : (C_hi + C_exp * K_exp + 1) / target < X := by
      have hmax : (C_hi + C_exp * K_exp + 1) / target + 1 ≤ X := le_max_right _ _
      linarith only [hmax]
    have hcontra := (div_lt_iff₀ htarget_pos).mp hX_big
    have hmul_le := (le_div_iff₀ hXpos).mp (le_trans hm_abs htri)
    linarith only [hcontra, hmul_le]

lemma poly_X_mul_divX_add (Q : Polynomial ℝ) :
    Polynomial.X * Q.divX + Polynomial.C (Q.coeff 0) = Q := by
  ext n
  cases n with
  | zero =>
      rw [Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_zero, zero_add]
  | succ k =>
      rw [Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_divX,
          Polynomial.coeff_C_succ, add_zero]

/-- Factor out `X^k` from any polynomial whose coefficients below `k` vanish. -/
lemma poly_factor_X_pow :
    ∀ (k : ℕ) (Q : Polynomial ℝ), (∀ j < k, Q.coeff j = 0) →
      ∃ R : Polynomial ℝ, Q = Polynomial.X ^ k * R
  | 0, Q, _ => ⟨Q, by simp⟩
  | k + 1, Q, hQ => by
      have h0 : Q.coeff 0 = 0 := hQ 0 (Nat.succ_pos k)
      have hdivX : Q = Polynomial.X * Q.divX := by
        have h := poly_X_mul_divX_add Q
        rw [h0, map_zero, add_zero] at h
        exact h.symm
      obtain ⟨R, hR⟩ := poly_factor_X_pow k Q.divX fun j hj => by
        rw [Polynomial.coeff_divX]
        exact hQ (j + 1) (Nat.succ_lt_succ hj)
      refine ⟨R, ?_⟩
      rw [hdivX, hR, pow_succ', mul_assoc]

lemma poly_split_at_min (kmin : ℕ) (Q : Polynomial ℝ) (hQ : ∀ k ∈ Q.support, kmin ≤ k) :
    ∃ B : Polynomial ℝ,
      Q = Polynomial.X ^ kmin * (Polynomial.C (Q.coeff kmin) + Polynomial.X * B) := by
  obtain ⟨R, hR⟩ := poly_factor_X_pow kmin Q fun j hj => by
    by_contra hne
    exact not_lt_of_ge (hQ j (Polynomial.mem_support_iff.mpr hne)) hj
  have hR0 : R.coeff 0 = Q.coeff kmin := by
    rw [hR, Polynomial.coeff_X_pow_mul']
    simp
  refine ⟨R.divX, ?_⟩
  have hsplit := poly_X_mul_divX_add R
  rw [← hR0, hR]
  have hR_eq : R = Polynomial.C (R.coeff 0) + Polynomial.X * R.divX := by
    rw [add_comm, hsplit]
  conv_lhs => rw [hR_eq]

lemma eval_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

/-- Any function `y` sandwiched between `c₁ / log(1/q)` and `c₂ / log(1/q)` as `q → 0⁺`
satisfies NO nontrivial inhomogeneous linear ODE with polynomial coefficients on `(0, δ)`. -/
theorem not_satisfiesInhomLinearODE_of_log_sandwich {y : ℝ → ℝ} {δ c₁ c₂ q₀ : ℝ}
    (hδ : 0 < δ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hq₀ : 0 < q₀)
    (hsand : ∀ q, 0 < q → q < q₀ → c₁ / Real.log (1 / q) ≤ y q ∧ y q ≤ c₂ / Real.log (1 / q)) :
    ¬ SatisfiesInhomLinearODE y δ := by
  rintro ⟨r, P, R, hP0, hy_cd, hode⟩
  let u : ℝ → ℝ := fun x => y (Real.exp (-x))
  let A : Fin (r + 1) → Polynomial ℝ := fun i =>
    ∑ j : Fin (r + 1),
      Polynomial.C (eulerCoeff j i) * (Polynomial.X ^ (r - (j : ℕ)) * P j)
  let Rtilde : Polynomial ℝ := Polynomial.X ^ r * R
  have hA_ne : ∃ i : Fin (r + 1), A i ≠ 0 := by
    let nzP : Finset (Fin (r + 1)) := Finset.univ.filter (fun j => P j ≠ 0)
    have hnzP : nzP.Nonempty := by
      obtain ⟨j, hj⟩ := hP0
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let jmax : Fin (r + 1) := nzP.max' hnzP
    have hjmax_ne : P jmax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem nzP hnzP)).2
    refine ⟨jmax, ?_⟩
    have hAjmax : A jmax =
        Polynomial.C ((-1 : ℝ) ^ (jmax : ℕ)) * (Polynomial.X ^ (r - (jmax : ℕ)) * P jmax) := by
      unfold A
      rw [Finset.sum_eq_single jmax]
      · rw [eulerCoeff_diag]
      · intro j _ hjne
        rcases lt_or_gt_of_ne hjne with hlt | hgt
        · rw [eulerCoeff_eq_zero_of_lt hlt, map_zero, zero_mul]
        · have hPz : P j = 0 := by
            by_contra hne
            have hle := Finset.le_max' nzP j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
            exact not_lt_of_ge hle hgt
          rw [hPz, mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ jmax) h
    rw [hAjmax]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (pow_ne_zero _ (by norm_num)))
      (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hjmax_ne)
  let exps : Finset ℕ :=
    (Finset.univ.biUnion fun i : Fin (r + 1) => (A i).support) ∪ Rtilde.support
  have hexps_ne : exps.Nonempty := by
    obtain ⟨i, hi⟩ := hA_ne
    obtain ⟨k, hk⟩ := Polynomial.support_nonempty.mpr hi
    exact ⟨k, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hk⟩)⟩
  let kmin : ℕ := exps.min' hexps_ne
  have hA_split : ∀ i : Fin (r + 1), ∃ Bi : Polynomial ℝ,
      A i = Polynomial.X ^ kmin * (Polynomial.C ((A i).coeff kmin) + Polynomial.X * Bi) :=
    fun i => poly_split_at_min kmin (A i) fun k hk =>
      Finset.min'_le exps k
        (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hk⟩))
  choose B hA_eq using hA_split
  obtain ⟨S, hR_eq⟩ := poly_split_at_min kmin Rtilde fun k hk =>
    Finset.min'_le exps k (Finset.mem_union_right _ hk)
  let a : Fin (r + 1) → ℝ := fun i => (A i).coeff kmin
  let r₀ : ℝ := Rtilde.coeff kmin
  have hnt : r₀ ≠ 0 ∨ ∃ i, a i ≠ 0 := by
    have hkmin_mem : kmin ∈ exps := Finset.min'_mem exps hexps_ne
    rcases Finset.mem_union.mp hkmin_mem with hA_mem | hR_mem
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hA_mem
      exact Or.inr ⟨i, Polynomial.mem_support_iff.mp hi⟩
    · exact Or.inl (Polynomial.mem_support_iff.mp hR_mem)
  let X₀ : ℝ := max 1 (max (Real.log (1 / δ) + 1) (Real.log (1 / q₀) + 1))
  have hX₀1 : 1 ≤ X₀ := le_max_left _ _
  have hexp_lt : ∀ x > X₀, Real.exp (-x) < δ ∧ Real.exp (-x) < q₀ := by
    intro x hx
    have hxδ : Real.log (1 / δ) < x := by
      have : Real.log (1 / δ) + 1 ≤ X₀ := le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
    have hxq : Real.log (1 / q₀) < x := by
      have : Real.log (1 / q₀) + 1 ≤ X₀ := le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
    constructor
    · have h1 : 1 / δ < Real.exp x := by
        have := Real.exp_lt_exp.mpr hxδ; rwa [Real.exp_log (div_pos one_pos hδ)] at this
      have h2 := (div_lt_iff₀ hδ).mp h1
      rw [Real.exp_neg]
      have := mul_lt_mul_of_pos_left h2 (inv_pos.mpr (Real.exp_pos x))
      rwa [inv_mul_cancel_left₀ (Real.exp_pos x).ne', mul_one] at this
    · have h1 : 1 / q₀ < Real.exp x := by
        have := Real.exp_lt_exp.mpr hxq; rwa [Real.exp_log (div_pos one_pos hq₀)] at this
      have h2 := (div_lt_iff₀ hq₀).mp h1
      rw [Real.exp_neg]
      have := mul_lt_mul_of_pos_left h2 (inv_pos.mpr (Real.exp_pos x))
      rwa [inv_mul_cancel_left₀ (Real.exp_pos x).ne', mul_one] at this
  have hu_cd : ContDiffOn ℝ r u (Set.Ioi X₀) :=
    hy_cd.comp (Real.contDiff_exp.comp contDiff_neg).contDiffOn fun x hx =>
      ⟨Real.exp_pos _, (hexp_lt x hx).1⟩
  refine not_exp_poly_ode_of_inv_sandwich (a := a) (B := B) (r₀ := r₀) (S := S)
    hc₁ hc₂ hX₀1 hnt hu_cd ?_ ?_
  · intro x hx
    have hlog : Real.log (1 / Real.exp (-x)) = x := by
      rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    have hs := hsand (Real.exp (-x)) (Real.exp_pos _) (hexp_lt x hx).2
    rwa [hlog] at hs
  · intro x hx
    have hqδ := (hexp_lt x hx).1
    have hq_ode := hode (Real.exp (-x)) ⟨Real.exp_pos _, hqδ⟩
    have hmul := congrArg (fun z => Real.exp (-x) ^ r * z) hq_ode
    simp only [Finset.mul_sum] at hmul
    have hLHS : ∑ j : Fin (r + 1),
        Real.exp (-x) ^ r * ((P j).eval (Real.exp (-x)) * iteratedDeriv j y (Real.exp (-x))) =
        ∑ i : Fin (r + 1), (A i).eval (Real.exp (-x)) * iteratedDeriv i u x := by
      have hstep1 : ∀ j : Fin (r + 1),
          Real.exp (-x) ^ r * ((P j).eval (Real.exp (-x)) * iteratedDeriv j y (Real.exp (-x))) =
          (Real.exp (-x) ^ (r - (j : ℕ)) * (P j).eval (Real.exp (-x))) *
            (∑ i : Fin (r + 1), eulerCoeff j i * iteratedDeriv i u x) := by
        intro j
        have hpow : Real.exp (-x) ^ r =
            Real.exp (-x) ^ (r - (j : ℕ)) * Real.exp (-x) ^ (j : ℕ) := by
          rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)]
        have heul := exp_pow_mul_iteratedDeriv_eq hy_cd j (Nat.le_of_lt_succ j.isLt) x hqδ
        have hsum_fin : ∑ i : Fin (r + 1), eulerCoeff j i * iteratedDeriv i u x =
            ∑ i ∈ Finset.range ((j : ℕ) + 1), eulerCoeff j i * iteratedDeriv i u x := by
          rw [Fin.sum_univ_eq_sum_range (fun i => eulerCoeff j i * iteratedDeriv i u x)]
          symm
          refine Finset.sum_subset
            (Finset.range_mono (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt))) ?_
          intro i _ hi_not
          have hgt : (j : ℕ) < i := not_lt.mp fun h => hi_not (Finset.mem_range.mpr h)
          rw [eulerCoeff_eq_zero_of_lt hgt, zero_mul]
        rw [hsum_fin, ← heul, hpow]
        ring
      simp_rw [hstep1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [A]
      rw [eval_sum_poly, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      ring
    have hRHS : Real.exp (-x) ^ r * R.eval (Real.exp (-x)) = Rtilde.eval (Real.exp (-x)) := by
      simp [Rtilde]
    rw [hLHS, hRHS] at hmul
    have hfactor_L : ∑ i : Fin (r + 1), (A i).eval (Real.exp (-x)) * iteratedDeriv i u x =
        Real.exp (-x) ^ kmin *
          ((∑ i : Fin (r + 1), a i * iteratedDeriv i u x) +
           (∑ i : Fin (r + 1),
             Real.exp (-x) * (B i).eval (Real.exp (-x)) * iteratedDeriv i u x)) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hA_eq i]
      simp only [a, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_add, Polynomial.eval_C]
      ring
    have hfactor_R : Rtilde.eval (Real.exp (-x)) =
        Real.exp (-x) ^ kmin * (r₀ + Real.exp (-x) * S.eval (Real.exp (-x))) := by
      rw [hR_eq]
      simp only [r₀, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_add, Polynomial.eval_C]
    rw [hfactor_L, hfactor_R] at hmul
    exact mul_left_cancel₀ (pow_pos (Real.exp_pos _) kmin).ne' hmul

/-- **Elementary Non-D-Finiteness Theorem:** Any function `f` whose gap `1/2 - f(q)` is
sandwiched between `c₁ / log(1/q)` and `c₂ / log(1/q)` as `q → 0⁺` is NOT D-finite
(satisfies no nontrivial linear ODE of ANY order with polynomial coefficients) on `(0, δ)`. -/
theorem not_dFinite_of_log_sandwich {f : ℝ → ℝ} {δ c₁ c₂ q₀ : ℝ}
    (hδ : 0 < δ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hq₀ : 0 < q₀)
    (hsand : ∀ q, 0 < q → q < q₀ →
      c₁ / Real.log (1 / q) ≤ 1 / 2 - f q ∧ 1 / 2 - f q ≤ c₂ / Real.log (1 / q)) :
    ¬ IsDFiniteOn f δ := fun hf =>
  not_satisfiesInhomLinearODE_of_log_sandwich hδ hc₁ hc₂ hq₀ hsand
    (satisfiesInhomLinearODE_half_sub hf)

/-! ## 6. Unconditional Corollary for the True Reconstruction Boundary `pCrit` -/

/-- **Theorem 1.3 (Non-Algebraicity and Non-D-Finiteness of `pCrit`):**
Given ANY `O(1 / log(1/q))` cusp lower bound on `pCrit` as `q → 0⁺` (such as the Bessel
gravity-well lower bound `pCrit q ≥ 1/2 - C / log(1/q)`), combining it with our unconditional
Forward-KL upper bound `pCrit_le_half_sub_quarter_log` proves that `pCrit` is **neither
algebraic nor D-finite** on `(0, δ)` for every `δ > 0`. -/
theorem pCrit_not_algebraic_and_not_dFinite_of_cusp_lower
    (hlower : ∃ C > 0, ∃ q₁ > 0, ∀ q, 0 < q → q < q₁ →
      1 / 2 - C / Real.log (1 / q) ≤ pCrit q)
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ IsAlgebraicOn pCrit δ ∧ ¬ IsDFiniteOn pCrit δ := by
  obtain ⟨q₀, hq₀, hupper⟩ := pCrit_le_half_sub_quarter_log
  obtain ⟨C, hC, q₁, hq₁, hlo⟩ := hlower
  have hsand : ∀ q, 0 < q → q < min q₀ q₁ →
      (1 / 4 : ℝ) / Real.log (1 / q) ≤ 1 / 2 - pCrit q ∧
      1 / 2 - pCrit q ≤ C / Real.log (1 / q) := by
    intro q hqpos hqlt
    have h1 := hupper q hqpos (lt_of_lt_of_le hqlt (min_le_left _ _))
    have h2 := hlo q hqpos (lt_of_lt_of_le hqlt (min_le_right _ _))
    exact ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_⟩
  · intro halg
    exact not_algebraic_of_log_sandwich hδ (by norm_num) hC (lt_min hq₀ hq₁) hsand
      (isAlgebraicOn_half_sub halg)
  · exact not_dFinite_of_log_sandwich hδ (by norm_num) hC (lt_min hq₀ hq₁) hsand

end Transcendence
