import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import CurvedPhaseBoundary.CurvedWingDetachmentAllD
import CurvedPhaseBoundary.CuspUpperBesselAllD
import CurvedPhaseBoundary.NonAlgebraicAndNonDFinite

/-!
# Unconditional All-`d` Non-Algebraicity and Non-D-Finiteness of `pCritD d` (`d ≥ 2`)

Combining:
1. Our exact all-`d` two-sided Bessel-`J₀` cusp limit
   (`CuspUpperBesselAllD.pCritD_cusp_exact_limit_all_d`):
     `lim_{q → 0⁺} ((1 - 1/d) - pCritD d q) * log (1 / q) = γ_crit^{(d)} > 0`,
   which immediately yields the two-sided asymptotic sandwich
     `(γ_crit^{(d)} / 2) / log (1 / q) ≤ (1 - 1/d) - pCritD d q` and
     `(1 - 1/d) - pCritD d q ≤ (3 γ_crit^{(d)} / 2) / log (1 / q)`
   for all sufficiently small `q > 0`,
2. The elementary log-sandwich transcendence engine in `Transcendence.NonAlgebraicAndNonDFinite`
   (`not_algebraic_of_log_sandwich` and `not_satisfiesInhomLinearODE_of_log_sandwich`),

we prove unconditionally for **EVERY** branching degree `d ≥ 2` and **EVERY** `δ > 0`:
- `rootBit_pCritD_not_algebraic_and_not_dFinite_all_d`:
  `¬ IsAlgebraicOn (pCritD d) δ ∧ ¬ IsDFiniteOn (pCritD d) δ`.
-/

namespace CataloguedProofsAllD.RootBitTranscendenceAllD

open scoped BigOperators
open Polynomial
open CataloguedProofsAllD.CurvedWingDetachmentAllD
open CataloguedProofsAllD.CuspUpperBesselAllD
open Transcendence (IsAlgebraicOn IsDFiniteOn SatisfiesInhomLinearODE
  iteratedDeriv_const_sub not_algebraic_of_log_sandwich
  not_satisfiesInhomLinearODE_of_log_sandwich)

/-- Constant-shift invariance of `IsAlgebraicOn`: if `f` is algebraic on `(0, δ)`,
then `q ↦ L - f q` is algebraic on `(0, δ)` for every real constant `L`. -/
lemma isAlgebraicOn_const_sub {f : ℝ → ℝ} {L δ : ℝ} (h : IsAlgebraicOn f δ) :
    IsAlgebraicOn (fun q => L - f q) δ := by
  obtain ⟨P, hP0, hP⟩ := h
  let G : Polynomial (Polynomial ℝ) := Polynomial.C (Polynomial.C L) - Polynomial.X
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
    have hG : Polynomial.eval₂ (Polynomial.evalRingHom q) (L - f q) G = f q := by
      simp [G, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_X]
    rw [hG]
    exact hP q hq0 hqδ

/-- Constant-shift reduction of `IsDFiniteOn` to `SatisfiesInhomLinearODE`:
if `f` is D-finite on `(0, δ)`, then `q ↦ L - f q` satisfies a nontrivial inhomogeneous
linear ODE with polynomial coefficients on `(0, δ)` for every real constant `L`. -/
lemma satisfiesInhomLinearODE_const_sub {f : ℝ → ℝ} {L δ : ℝ} (h : IsDFiniteOn f δ) :
    SatisfiesInhomLinearODE (fun q => L - f q) δ := by
  obtain ⟨r, P, hP0, hcd, hode⟩ := h
  refine ⟨r, P, Polynomial.C L * P 0, hP0, contDiffOn_const.sub hcd, ?_⟩
  intro q hq
  have hsum : ∑ j : Fin (r + 1), (P j).eval q * iteratedDeriv j (fun t => L - f t) q =
      (P 0).eval q * (L - f q) +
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

/-- **Flagship Unconditional All-`d` Transcendence Theorem:**
For EVERY integer branching degree `d ≥ 2` and EVERY `δ > 0`, the exact `d`-ary
asymmetric tree root-bit reconstruction boundary `pCritD d : ℝ → ℝ` is:
1. **NOT algebraic** on `(0, δ)` (satisfies no nontrivial bivariate polynomial equation
   `P(q, pCritD d q) = 0` over `ℝ`), AND
2. **NOT D-finite / holonomic** on `(0, δ)` (satisfies no nontrivial linear homogeneous
   ODE of ANY order with polynomial coefficients). -/
theorem rootBit_pCritD_not_algebraic_and_not_dFinite_all_d {d : ℕ} (hd : 2 ≤ d)
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ IsAlgebraicOn (pCritD d) δ ∧ ¬ IsDFiniteOn (pCritD d) δ := by
  obtain ⟨j01, hj_mem, _, _, _, mStar, hm_mem, _, _, _, _, htend⟩ :=
    pCritD_cusp_exact_limit_all_d hd
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hD_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hlogD_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  have hj_pos : 0 < j01 := by linarith [hj_mem.1]
  have hsq_pos : 0 < Real.sqrt (mStar * (1 - mStar)) :=
    Real.sqrt_pos.mpr (mul_pos (by linarith [hm_mem.1]) (by linarith [hm_mem.2]))
  set γ : ℝ := (j01 * Real.log (d : ℝ)) / (2 * (d : ℝ) * Real.sqrt (mStar * (1 - mStar)))
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hev := Metric.tendsto_nhds.mp htend (γ / 2) (by linarith)
  obtain ⟨q₀, hq₀, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  set q₁ : ℝ := min q₀ (1 / 2)
  have hq₁ : 0 < q₁ := lt_min hq₀ (by norm_num)
  set c₁ : ℝ := γ / 2
  set c₂ : ℝ := (3 / 2 : ℝ) * γ
  have hc₁ : 0 < c₁ := by dsimp [c₁]; linarith
  have hc₂ : 0 < c₂ := by dsimp [c₂]; linarith
  have hsand : ∀ q, 0 < q → q < q₁ →
      c₁ / Real.log (1 / q) ≤ (1 - 1 / (d : ℝ)) - pCritD d q ∧
      (1 - 1 / (d : ℝ)) - pCritD d q ≤ c₂ / Real.log (1 / q) := by
    intro q hqpos hqlt
    have hq_lt0 : q < q₀ := lt_of_lt_of_le hqlt (min_le_left _ _)
    have hq_half : q < 1 / 2 := lt_of_lt_of_le hqlt (min_le_right _ _)
    have hdist : dist q 0 < q₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hqpos]
      exact hq_lt0
    have hlim := hball hdist hqpos
    rw [Real.dist_eq, abs_lt] at hlim
    have hL_pos : 0 < Real.log (1 / q) :=
      Real.log_pos ((one_lt_div hqpos).mpr (by linarith))
    refine ⟨(div_le_iff₀ hL_pos).mpr ?_, (le_div_iff₀ hL_pos).mpr ?_⟩
    · dsimp [c₁] at hlim ⊢; linarith [hlim.1]
    · dsimp [c₁, c₂] at hlim ⊢; linarith [hlim.2]
  refine ⟨?_, ?_⟩
  · intro halg
    exact not_algebraic_of_log_sandwich hδ hc₁ hc₂ hq₁ hsand
      (isAlgebraicOn_const_sub halg)
  · intro hdf
    exact not_satisfiesInhomLinearODE_of_log_sandwich hδ hc₁ hc₂ hq₁ hsand
      (satisfiesInhomLinearODE_const_sub hdf)

end CataloguedProofsAllD.RootBitTranscendenceAllD
