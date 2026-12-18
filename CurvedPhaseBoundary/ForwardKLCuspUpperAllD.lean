import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Foundation.DTreeModel
import CurvedPhaseBoundary.CurvedWingDetachmentAllD
import CurvedPhaseBoundary.ForwardKLCuspUpper

/-!
# All-`d` Unconditional Forward-KL Cusp Upper Bound (`d ≥ 2`)

For EVERY branching degree `d ≥ 2` and EVERY `0 < c < Real.log d / d`, we prove
unconditionally that there exists `q₀ > 0` such that for all `q ∈ (0, q₀)`:
  `pCritD d q ≤ (1 - 1 / (d : ℝ)) - c / Real.log (1 / q)`.

In particular, setting `c = Real.log d / (2 * d)` gives the explicit uniform cusp upper bound
  `pCritD d q ≤ (1 - 1 / (d : ℝ)) - (Real.log d / (2 * d)) / Real.log (1 / q)`.

The proof combines:
1. Exact `d`-fold Forward-KL tensorization `klDist_d_prod` on `DTree d n`,
2. The pointwise three-regime Forward-KL contraction `d * edgeKL p q r ≤ ρ * klFun r`
   for `p ∈ [(1 - 1/d) - c / log(1/q), 1 - 1/d]` (reusing the verified elementary
   1-variable bounds from `Transcendence.ForwardKLCuspUpper`),
3. The 1-bit `d`-ary Galton–Watson coupling bound `tvDistD_succ_le_gw` from `DTreeModel`
   to eliminate the remaining region `p ∈ [1 - 1/d, 1 - q]` where `d (1 - p - q) < 1`.
-/

namespace CataloguedProofsAllD.ForwardKLCuspUpperAllD

open scoped BigOperators
open RootBitEstimation
open RootBitEstimationD
open CataloguedProofsAllD.CurvedWingDetachmentAllD
open Transcendence (klFun klFun_zero klFun_one klFun_nonneg klDist klDist_nonneg
  pinsker_finite edgeKL edgeKL_le_klFun_a edgeKL_le_qr_klFun
  klFun_a_le_sq_on_unit klFun_a_le_on_Ioc qr_klFun_le_regime3)

/-! ### Part I: Elementary Above-Cusp Non-Estimability (`p ≥ 1 - 1/d`, All `d ≥ 2`) -/

/-- Bernoulli's inequality: `1 - d * x ≤ (1 - x)^d` for all `0 ≤ x ≤ 1` and `d : ℕ`. -/
private lemma one_sub_mul_le_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ d : ℕ, 1 - (d : ℝ) * x ≤ (1 - x) ^ d
  | 0 => by simp
  | d + 1 => by
      have ih := one_sub_mul_le_pow hx0 hx1 d
      rw [pow_succ]
      push_cast
      have h1 : (1 - (d : ℝ) * x) * (1 - x) ≤ (1 - x) ^ d * (1 - x) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have h2 : 0 ≤ (d : ℝ) * x ^ 2 := by positivity
      nlinarith

/-- Trivial upper bound `0 ≤ tvDistD d p q n ≤ 1`. -/
private lemma tvDistD_bounds {d : ℕ} {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    0 ≤ tvDistD d p q n ∧ tvDistD d p q n ≤ 1 := by
  unfold tvDistD
  constructor
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  · have hsum : ∑ t : DTree d n, |probDTree d p q n .zero t - probDTree d p q n .one t| ≤ 2 := by
      calc ∑ t : DTree d n, |probDTree d p q n .zero t - probDTree d p q n .one t|
            ≤ ∑ t : DTree d n, (probDTree d p q n .zero t + probDTree d p q n .one t) := by
              refine Finset.sum_le_sum fun t _ => ?_
              have h0 := probDTree_nonneg (d := d) hp0 hp1 hq0 hq1 n .zero t
              have h1 := probDTree_nonneg (d := d) hp0 hp1 hq0 hq1 n .one t
              rw [abs_le]; constructor <;> linarith
        _ = (∑ t : DTree d n, probDTree d p q n .zero t) +
              (∑ t : DTree d n, probDTree d p q n .one t) := Finset.sum_add_distrib
        _ = 2 := by rw [sum_probDTree, sum_probDTree]; norm_num
    linarith

/-- Whenever `d * |1 - p - q| < 1`, the 1-bit `d`-ary Galton–Watson bound drives
`tvDistD d p q n → 0`, hence `¬ EstimableD d p q`. -/
theorem not_estimableD_of_d_abs_theta_lt_one {d : ℕ} {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hlt : (d : ℝ) * |1 - p - q| < 1) :
    ¬ EstimableD d p q := by
  set α : ℝ := (d : ℝ) * |1 - p - q|
  have hα0 : 0 ≤ α := by positivity
  have hstep : ∀ n : ℕ, tvDistD d p q (n + 1) ≤ α * tvDistD d p q n := fun n => by
    have hgw := tvDistD_succ_le_gw (d := d) hp0 hp1 hq0 hq1 n
    have ⟨htv0, htv1⟩ := tvDistD_bounds (d := d) hp0 hp1 hq0 hq1 n
    have hθ_le1 : |1 - p - q| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hx0 : 0 ≤ |1 - p - q| * tvDistD d p q n := mul_nonneg (abs_nonneg _) htv0
    have hx1 : |1 - p - q| * tvDistD d p q n ≤ 1 := by
      calc |1 - p - q| * tvDistD d p q n ≤ 1 * 1 := mul_le_mul hθ_le1 htv1 htv0 zero_le_one
        _ = 1 := one_mul 1
    have hbern := one_sub_mul_le_pow hx0 hx1 d
    dsimp [α]
    linarith
  have hiter : ∀ n : ℕ, tvDistD d p q n ≤ α ^ n := fun n => by
    induction n with
    | zero =>
        simpa using (tvDistD_bounds (d := d) hp0 hp1 hq0 hq1 0).2
    | succ k ih =>
        calc tvDistD d p q (k + 1) ≤ α * tvDistD d p q k := hstep k
          _ ≤ α * α ^ k := mul_le_mul_of_nonneg_left ih hα0
          _ = α ^ (k + 1) := by rw [pow_succ']
  rintro ⟨ε, hε, htv⟩
  have hlim : Filter.Tendsto (fun n : ℕ => α ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hlt
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  have hltN : α ^ N < ε := by
    have := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hα0 N)] at this
    exact this
  linarith [htv N, hiter N]

/-- In particular, for ALL `d ≥ 2`, `0 < q < 1`, and `1 - 1/d ≤ p ≤ 1 - q`, `¬ EstimableD d p q`. -/
theorem not_estimableD_of_p_ge_cusp_all_d {d : ℕ} (hd : 2 ≤ d) {p q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp_lo : 1 - 1 / (d : ℝ) ≤ p) (hp_hi : p ≤ 1 - q) :
    ¬ EstimableD d p q := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hinv_le1 : 1 / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr hd1
  have hp0 : 0 ≤ p := by linarith
  have hp1 : p ≤ 1 := by linarith
  have hθ_nn : 0 ≤ 1 - p - q := by linarith
  have hθ_lt : 1 - p - q < 1 / (d : ℝ) := by linarith
  have hlt : (d : ℝ) * |1 - p - q| < 1 := by
    rw [abs_of_nonneg hθ_nn]
    calc (d : ℝ) * (1 - p - q) < (d : ℝ) * (1 / (d : ℝ)) := mul_lt_mul_of_pos_left hθ_lt hd_pos
      _ = 1 := by field_simp [hd_pos.ne']
  exact not_estimableD_of_d_abs_theta_lt_one hp0 hp1 hq0.le hq1.le hlt

/-! ### Part II: Exact `d`-Fold Forward-KL Tensorization and Strict Positivity -/

/-- Exact 2-factor product tensorization of Forward-KL on arbitrary finite types:
`D_KL(A₁ ⊗ A₂ || B₁ ⊗ B₂) = D_KL(A₁ || B₁) + D_KL(A₂ || B₂)`. -/
private lemma klDist_prod_two {α β : Type*} [Fintype α] [Fintype β]
    {A₁ B₁ : α → ℝ} {A₂ B₂ : β → ℝ}
    (hA₁ : ∀ x, 0 < A₁ x) (hB₁ : ∀ x, 0 < B₁ x)
    (hA₂ : ∀ y, 0 < A₂ y) (hB₂ : ∀ y, 0 < B₂ y)
    (hA₁1 : ∑ x, A₁ x = 1) (hB₁1 : ∑ x, B₁ x = 1)
    (hA₂1 : ∑ y, A₂ y = 1) (hB₂1 : ∑ y, B₂ y = 1) :
    (∑ x : α, ∑ y : β, (B₁ x * B₂ y) * klFun ((A₁ x * A₂ y) / (B₁ x * B₂ y))) =
      klDist A₁ B₁ + klDist A₂ B₂ := by
  have hstep : ∀ x y,
      (B₁ x * B₂ y) * klFun ((A₁ x * A₂ y) / (B₁ x * B₂ y)) =
        (A₁ x * Real.log (A₁ x / B₁ x)) * A₂ y + A₁ x * (A₂ y * Real.log (A₂ y / B₂ y))
        - A₁ x * A₂ y + B₁ x * B₂ y := by
    intro x y
    unfold klFun
    have hdiv : (A₁ x * A₂ y) / (B₁ x * B₂ y) = (A₁ x / B₁ x) * (A₂ y / B₂ y) := by ring
    rw [hdiv, Real.log_mul (div_pos (hA₁ x) (hB₁ x)).ne' (div_pos (hA₂ y) (hB₂ y)).ne']
    field_simp [(hB₁ x).ne', (hB₂ y).ne']
  simp_rw [hstep]
  have hkl1 : klDist A₁ B₁ = ∑ x, A₁ x * Real.log (A₁ x / B₁ x) := by
    unfold klDist klFun
    have h : ∀ x, B₁ x * (A₁ x / B₁ x * Real.log (A₁ x / B₁ x) - A₁ x / B₁ x + 1) =
        A₁ x * Real.log (A₁ x / B₁ x) - A₁ x + B₁ x := fun x => by field_simp [(hB₁ x).ne']
    simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, hA₁1, hB₁1]; ring
  have hkl2 : klDist A₂ B₂ = ∑ y, A₂ y * Real.log (A₂ y / B₂ y) := by
    unfold klDist klFun
    have h : ∀ y, B₂ y * (A₂ y / B₂ y * Real.log (A₂ y / B₂ y) - A₂ y / B₂ y + 1) =
        A₂ y * Real.log (A₂ y / B₂ y) - A₂ y + B₂ y := fun y => by field_simp [(hB₂ y).ne']
    simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, hA₂1, hB₂1]; ring
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ x : α, ∑ y : β, A₁ x * Real.log (A₁ x / B₁ x) * A₂ y = klDist A₁ B₁ := by
    simp only [← Finset.mul_sum, hA₂1, mul_one, hkl1]
  have h2 : ∑ x : α, ∑ y : β, A₁ x * (A₂ y * Real.log (A₂ y / B₂ y)) = klDist A₂ B₂ := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, hA₁1, one_mul, hkl2]
  have h3 : ∑ x : α, ∑ y : β, A₁ x * A₂ y = 1 := by
    simp only [← Finset.mul_sum, hA₂1, mul_one, hA₁1]
  have h4 : ∑ x : α, ∑ y : β, B₁ x * B₂ y = 1 := by
    simp only [← Finset.mul_sum, hB₂1, mul_one, hB₁1]
  rw [h1, h2, h3, h4]; ring

/-- Exact `d`-fold Forward-KL tensorization on `(Fin d → α)`:
`D_KL(A^{⊗ d} || B^{⊗ d}) = d * D_KL(A || B)`. -/
lemma klDist_d_prod {α : Type*} [Fintype α] (d : ℕ) {A B : α → ℝ}
    (hA : ∀ x, 0 < A x) (hB : ∀ x, 0 < B x)
    (hA1 : ∑ x, A x = 1) (hB1 : ∑ x, B x = 1) :
    klDist (fun c : Fin d → α => ∏ i : Fin d, A (c i))
           (fun c : Fin d → α => ∏ i : Fin d, B (c i)) = (d : ℝ) * klDist A B := by
  induction d with
  | zero =>
      unfold klDist
      have huniq : ∀ c : Fin 0 → α, c = Fin.elim0 := fun c => by funext i; exact Fin.elim0 i
      simp [klFun_one]
  | succ k ih =>
      let e : (Fin (k + 1) → α) ≃ (Fin k → α) × α :=
        { toFun := fun f => (Fin.init f, f (Fin.last k))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun f => Fin.snoc_init_self f
          right_inv := fun p => by rcases p with ⟨a, b⟩; simp [Fin.init_snoc, Fin.snoc_last] }
      have hA_prod : ∀ c : Fin k → α, 0 < ∏ i : Fin k, A (c i) := fun c =>
        Finset.prod_pos fun i _ => hA (c i)
      have hB_prod : ∀ c : Fin k → α, 0 < ∏ i : Fin k, B (c i) := fun c =>
        Finset.prod_pos fun i _ => hB (c i)
      have hA_sum : ∑ c : Fin k → α, ∏ i : Fin k, A (c i) = 1 := by
        rw [← Fintype.prod_sum]
        simp [hA1]
      have hB_sum : ∑ c : Fin k → α, ∏ i : Fin k, B (c i) = 1 := by
        rw [← Fintype.prod_sum]
        simp [hB1]
      have heq :
          klDist (fun c : Fin (k + 1) → α => ∏ i : Fin (k + 1), A (c i))
                 (fun c : Fin (k + 1) → α => ∏ i : Fin (k + 1), B (c i)) =
          ∑ p : (Fin k → α) × α,
              ((∏ i : Fin k, B (p.1 i)) * B p.2) *
                klFun (((∏ i : Fin k, A (p.1 i)) * A p.2) / ((∏ i : Fin k, B (p.1 i)) * B p.2)) := by
        unfold klDist
        refine Fintype.sum_equiv e _ _ fun c => ?_
        have h1 : ∏ i : Fin (k + 1), A (c i) = (∏ i : Fin k, A (Fin.init c i)) * A (c (Fin.last k)) := by
          rw [Fin.prod_univ_castSucc]; rfl
        have h2 : ∏ i : Fin (k + 1), B (c i) = (∏ i : Fin k, B (Fin.init c i)) * B (c (Fin.last k)) := by
          rw [Fin.prod_univ_castSucc]; rfl
        simp only [e, Equiv.coe_fn_mk, h1, h2]
      rw [heq, Fintype.sum_prod_type]
      rw [klDist_prod_two hA_prod hB_prod hA hB hA_sum hB_sum hA1 hB1, ih]
      push_cast; ring

/-- Strict positivity of `probDTree d p q (n + 1) r t` whenever `p, q ∈ (0, 1)`. -/
private lemma probDTree_pos_succ {d : ℕ} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ (n : ℕ) (r : Bit) (t : DTree d (n + 1)), 0 < probDTree d p q (n + 1) r t
  | 0, r, .node c => by
      simp only [probDTree]
      refine Finset.prod_pos fun i _ => ?_
      cases hci : c i with
      | leaf b =>
          cases r <;> cases b <;> simp [childProb, probDTree] <;> linarith
  | n + 1, r, .node c => by
      simp only [probDTree]
      refine Finset.prod_pos fun i _ => ?_
      have h0 := probDTree_pos_succ hp0 hp1 hq0 hq1 n .zero (c i)
      have h1 := probDTree_pos_succ hp0 hp1 hq0 hq1 n .one (c i)
      cases r <;> simp only [childProb] <;> nlinarith

/-! ### Part III: All-`d` Pointwise Forward-KL Contraction in the Cusp Regime -/

/-- Pure algebraic inequality for Regime 2 of the all-`d` Forward-KL cusp contraction. -/
private lemma regime2_coeff_bound_all_d {D c L p q : ℝ}
    (hD_pos : 0 < D) (hlogD_pos : 0 < Real.log D) (hL_pos : 0 < L)
    (hc0 : 0 < c) (hq0 : 0 < q) (hp_lt1 : p < 1)
    (hlogD_lt : Real.log D < L) (hDcL_lt : D * c / L < 1 / 10)
    (hD1p_le : D * (1 - p) ≤ 1 + D * c / L)
    (hcq : c / L + q ≤ (c + 1) / L)
    (hlogR : Real.log ((1 - p) * (1 / q) + p) ≤ L + (-Real.log D + D * (c / L + q)))
    (hsmall2 : 2 * D * (c + 2) / L ≤ (Real.log D - D * c) / 10) :
    D * (1 - p) * (Real.log ((1 - p) * (1 / q) + p) / L) ≤
      1 - (Real.log D - D * c) / (4 * L) := by
  set δ : ℝ := Real.log D - D * c
  have hδ : 0 < δ := by
    have : 0 < 2 * D * (c + 2) / L := by positivity
    linarith only [hsmall2, this]
  have hfrac : Real.log ((1 - p) * (1 / q) + p) / L ≤
      1 - Real.log D / L + D * (c / L + q) / L := by
    rw [div_le_iff₀ hL_pos]
    have hrhs : (1 - Real.log D / L + D * (c / L + q) / L) * L =
        L - Real.log D + D * (c / L + q) := by field_simp [hL_pos.ne']
    linarith only [hlogR, hrhs]
  have hD1p_nn : 0 ≤ D * (1 - p) := mul_nonneg hD_pos.le (by linarith only [hp_lt1])
  have hfac_nn : 0 ≤ 1 - Real.log D / L + D * (c / L + q) / L := by
    have h1 : Real.log D / L < 1 := (div_lt_one hL_pos).mpr hlogD_lt
    have h2 : 0 ≤ D * (c / L + q) / L := by positivity
    linarith only [h1, h2]
  have hprod : D * (1 - p) * (Real.log ((1 - p) * (1 / q) + p) / L) ≤
      (1 + D * c / L) * (1 - Real.log D / L + D * (c / L + q) / L) :=
    le_trans (mul_le_mul_of_nonneg_left hfrac hD1p_nn)
      (mul_le_mul_of_nonneg_right hD1p_le hfac_nn)
  have hq_term : D * (c / L + q) / L ≤ D * (c + 1) / L ^ 2 := by
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcq hD_pos.le) hL_pos.le
    have h2 : D * ((c + 1) / L) / L = D * (c + 1) / L ^ 2 := by ring
    linarith only [h1, h2]
  have h1c : 1 + D * c / L ≤ 2 := by linarith only [hDcL_lt]
  have hsub : 0 ≤ D * c / L * Real.log D / L := by positivity
  have hprod2 : (1 + D * c / L) * (D * (c / L + q) / L) ≤ 2 * D * (c + 2) / L ^ 2 := by
    have hle1 : (1 + D * c / L) * (D * (c / L + q) / L) ≤ 2 * (D * (c + 1) / L ^ 2) :=
      mul_le_mul h1c hq_term (by positivity) (by norm_num)
    have hle2 : 2 * (D * (c + 1) / L ^ 2) ≤ 2 * D * (c + 2) / L ^ 2 := by
      have h1 : 2 * (D * (c + 1) / L ^ 2) = 2 * D * (c + 1) / L ^ 2 := by ring
      have h2 : 2 * D * (c + 1) ≤ 2 * D * (c + 2) := by nlinarith only [hD_pos]
      rw [h1]; exact div_le_div_of_nonneg_right h2 (sq_nonneg L)
    linarith only [hle1, hle2]
  have hid : (1 + D * c / L) * (1 - Real.log D / L + D * (c / L + q) / L) =
      1 - δ / L - (D * c / L * Real.log D / L) +
      (1 + D * c / L) * (D * (c / L + q) / L) := by
    dsimp [δ]; ring
  have hsmall_L2 : 2 * D * (c + 2) / L ^ 2 ≤ δ / (4 * L) := by
    have hmul := div_le_div_of_nonneg_right hsmall2 hL_pos.le
    have h1' : 2 * D * (c + 2) / L / L = 2 * D * (c + 2) / L ^ 2 := by ring
    have h2' : δ / 10 / L = δ / (10 * L) := by ring
    have h3' : δ / (10 * L) ≤ δ / (4 * L) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hδ, hL_pos]
    linarith only [hmul, h1', h2', h3']
  have hδL : δ / L = 4 * (δ / (4 * L)) := by ring
  have hδ4_pos : 0 < δ / (4 * L) := by positivity
  linarith only [hprod, hid, hsub, hprod2, hsmall_L2, hδL, hδ4_pos]

/-- Pure algebraic inequality for Regime 3 of the all-`d` Forward-KL cusp contraction. -/
private lemma regime3_coeff_bound_all_d {d : ℕ} (hd : 2 ≤ d) {c L p q : ℝ}
    (hc0 : 0 < c) (hL_gt : 20 + 4 * Real.log (d : ℝ) < L)
    (hq0 : 0 < q) (hp1 : p < 1)
    (h1p_le : 1 - p ≤ 1 / (d : ℝ) + c / L)
    (hq_le_invL2 : q ≤ 1 / L ^ 2)
    (hlog_1pq : Real.log (1 - p + q) ≤ -Real.log (d : ℝ) + (d : ℝ) * (c / L + q))
    (h_small1 : (d : ℝ) * (c + 2) / L ≤ 1 / 10)
    (h_small2 : 2 * (d : ℝ) * (c + 2) / L ≤ (Real.log (d : ℝ) - (d : ℝ) * c) / 10) :
    (d : ℝ) * (1 - p + q) * (L + Real.log (1 - p + q) - 1) + (d : ℝ) * q ≤
      (1 - (Real.log (d : ℝ) - (d : ℝ) * c) / (4 * L)) * (L - 1) := by
  set D : ℝ := (d : ℝ)
  set δ : ℝ := Real.log D - D * c
  have hD_ge2 : (2 : ℝ) ≤ D := by dsimp [D]; exact_mod_cast hd
  have hD_pos : 0 < D := by linarith
  have hlogD_pos : 0 < Real.log D := Real.log_pos (by linarith)
  have hL_pos : 0 < L := by linarith
  have hL20 : 20 < L := by linarith
  have hδ_pos : 0 < δ := by
    have : 0 < 2 * D * (c + 2) / L := by positivity
    linarith
  have hq_invL : q ≤ 1 / L := le_trans hq_le_invL2 (by
    rw [div_le_div_iff₀ (sq_pos_of_pos hL_pos) hL_pos]; nlinarith)
  have hqL : q * L ≤ 1 / L := by
    have hmul := mul_le_mul_of_nonneg_right hq_le_invL2 hL_pos.le
    have hrhs : 1 / L ^ 2 * L = 1 / L := by field_simp [hL_pos.ne']
    linarith
  have hcq : c / L + q ≤ (c + 1) / L := by
    have heq : (c + 1) / L = c / L + 1 / L := by ring
    linarith
  have hD1pq_le : D * (1 - p + q) ≤ 1 + D * c / L + D * q := by
    have h1 := mul_le_mul_of_nonneg_left (show 1 - p + q ≤ 1 / D + c / L + q by linarith) hD_pos.le
    have h2 : D * (1 / D + c / L + q) = 1 + D * c / L + D * q := by field_simp [hD_pos.ne']
    linarith
  have hD1pq_nn : 0 ≤ D * (1 - p + q) := by nlinarith
  have hlog_step : L + Real.log (1 - p + q) - 1 ≤ L - 1 - Real.log D + D * (c / L + q) := by
    linarith
  have hpos_rhs : 0 ≤ L - 1 - Real.log D + D * (c / L + q) := by
    have : 0 ≤ D * (c / L + q) := by positivity
    linarith
  have hstep1 : D * (1 - p + q) * (L + Real.log (1 - p + q) - 1) ≤
      (1 + D * c / L + D * q) * (L - 1 - Real.log D + D * (c / L + q)) :=
    le_trans (mul_le_mul_of_nonneg_left hlog_step hD1pq_nn)
      (mul_le_mul_of_nonneg_right hD1pq_le hpos_rhs)
  have hfac_le2 : 1 + D * c / L + D * q ≤ 2 := by
    have h1 : D * c / L + D * q = D * (c / L + q) := by ring
    have h2 : D * (c / L + q) ≤ D * ((c + 1) / L) := mul_le_mul_of_nonneg_left hcq hD_pos.le
    have h3 : D * ((c + 1) / L) ≤ D * (c + 2) / L := by
      have : D * ((c + 1) / L) = D * (c + 1) / L := by ring
      rw [this]; exact div_le_div_of_nonneg_right (by nlinarith) hL_pos.le
    linarith
  have hprod_err : (1 + D * c / L + D * q) * (D * (c / L + q)) ≤ 2 * D * (c + 1) / L := by
    have h2 : D * (c / L + q) ≤ D * (c + 1) / L := by
      have := mul_le_mul_of_nonneg_left hcq hD_pos.le
      linarith [show D * ((c + 1) / L) = D * (c + 1) / L by ring]
    have hmul := mul_le_mul hfac_le2 h2 (by positivity) (by norm_num : (0 : ℝ) ≤ 2)
    linarith [show 2 * (D * (c + 1) / L) = 2 * D * (c + 1) / L by ring]
  have hneg_drop : 0 ≤ (D * c / L + D * q) * (1 + Real.log D) := by positivity
  have hexp_id : (1 + D * c / L + D * q) * (L - 1 - Real.log D + D * (c / L + q)) + D * q =
      (L - 1) - δ + D * q * L + D * q - (D * c / L + D * q) * (1 + Real.log D) +
      (1 + D * c / L + D * q) * (D * (c / L + q)) := by
    dsimp [δ]; field_simp [hL_pos.ne']; ring
  have hρ_rhs : (1 - δ / (4 * L)) * (L - 1) = (L - 1) - δ / 4 + δ / (4 * L) := by
    field_simp [hL_pos.ne']; ring
  have hδ4L_pos : 0 < δ / (4 * L) := div_pos hδ_pos (by linarith)
  have hDqL : D * q * L ≤ D / L := by
    have := mul_le_mul_of_nonneg_left hqL hD_pos.le
    linarith [show D * (q * L) = D * q * L by ring, show D * (1 / L) = D / L by ring]
  have hDq : D * q ≤ D / L := by
    have := mul_le_mul_of_nonneg_left hq_invL hD_pos.le
    linarith [show D * (1 / L) = D / L by ring]
  have htot_err : D * q * L + D * q + 2 * D * (c + 1) / L ≤ 2 * D * (c + 2) / L := by
    have heq : D / L + D / L + 2 * D * (c + 1) / L = 2 * D * (c + 2) / L := by ring
    linarith
  linarith

/-- Main all-`d` pointwise Forward-KL contraction theorem: for EVERY `d ≥ 2` and
EVERY `0 < c < Real.log d / d`, for all sufficiently small `q > 0` and all
`p ∈ [(1 - 1/d) - c / log(1/q), 1 - 1/d]`, there exists `ρ ∈ [0, 1)` such that
`d * edgeKL p q r ≤ ρ * klFun r` for EVERY `r ≥ 0`. -/
theorem exists_forwardKL_contraction_cusp_all_d {d : ℕ} (hd : 2 ≤ d)
    {c : ℝ} (hc0 : 0 < c) (hc : c < Real.log (d : ℝ) / (d : ℝ)) :
    ∃ q₀ > 0, ∀ q, 0 < q → q < q₀ → ∀ p,
      (1 - 1 / (d : ℝ)) - c / Real.log (1 / q) ≤ p → p ≤ 1 - 1 / (d : ℝ) →
      ∃ ρ < 1, 0 ≤ ρ ∧ ∀ r ≥ 0, (d : ℝ) * edgeKL p q r ≤ ρ * klFun r := by
  set D : ℝ := (d : ℝ)
  have hD_ge2 : (2 : ℝ) ≤ D := by dsimp [D]; exact_mod_cast hd
  have hD_pos : 0 < D := by linarith
  have hlogD_pos : 0 < Real.log D := Real.log_pos (by linarith)
  set δ : ℝ := Real.log D - D * c
  have hδ : 0 < δ := by
    have := (lt_div_iff₀ hD_pos).mp hc
    dsimp [δ]; linarith
  set L₀ : ℝ := max (20 + 4 * Real.log D) (max (10 * D * (c + 2)) (20 * D * (c + 2) / δ))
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
  have hL_ge1 : 20 + 4 * Real.log D < L := lt_of_le_of_lt (le_max_left _ _) hL_gt
  have hL_ge2 : 10 * D * (c + 2) < L :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hL_gt
  have hL_ge3 : 20 * D * (c + 2) / δ < L :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hL_gt
  have hL_pos : 0 < L := by linarith
  have hL20 : 20 < L := by linarith
  have hq_eq : q = Real.exp (-L) := by
    have : Real.exp L = 1 / q := Real.exp_log (div_pos one_pos hq0)
    rw [Real.exp_neg, this, one_div, inv_inv]
  have hq_le_invL2 : q ≤ 1 / L ^ 2 := by
    have he : L ^ 2 ≤ Real.exp L := by
      have h1 := Real.sum_le_exp_of_nonneg hL_pos.le 4
      simp [Finset.sum_range_succ, Nat.factorial] at h1
      nlinarith [hL20]
    rw [hq_eq, Real.exp_neg, one_div]
    exact inv_anti₀ (sq_pos_of_pos hL_pos) he
  have hq_invL : q ≤ 1 / L := le_trans hq_le_invL2 (by
    rw [div_le_div_iff₀ (sq_pos_of_pos hL_pos) hL_pos]; nlinarith)
  have hsmall1 : D * (c + 2) / L ≤ 1 / 10 := by
    rw [div_le_iff₀ hL_pos]; linarith
  have hsmall2 : 2 * D * (c + 2) / L ≤ δ / 10 := by
    have h1 : 20 * D * (c + 2) < L * δ := (div_lt_iff₀ hδ).mp hL_ge3
    rw [div_le_iff₀ hL_pos]; linarith
  have hDcL_lt : D * c / L < 1 / 10 := by
    rw [div_lt_iff₀ hL_pos]; nlinarith
  have hcL_lt : c / L < 1 / (2 * D) := by
    have h1 : c / L < 1 / (10 * D) := by
      rw [div_lt_div_iff₀ hL_pos (by positivity)]; nlinarith
    have h2 : 1 / (10 * D) < 1 / (2 * D) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have hinvD_le_half : 1 / D ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hD_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hinv2D_le : 1 / (2 * D) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]; linarith
  have hp_pos : 0 < p := by linarith
  have hp_lt1 : p < 1 := by
    have : 0 < 1 / D := div_pos one_pos hD_pos
    linarith
  have hq_lt_invD : q < 1 / D := by
    have h1 : 1 / L < 1 / D := by
      rw [div_lt_div_iff₀ hL_pos hD_pos]; nlinarith
    linarith
  have hq_lt1 : q < 1 := by linarith
  have hpq : p + q ≤ 1 := by linarith
  have h1p_le : 1 - p ≤ 1 / D + c / L := by linarith
  have hD1p_le : D * (1 - p) ≤ 1 + D * c / L := by
    have h1 := mul_le_mul_of_nonneg_left h1p_le hD_pos.le
    have h2 : D * (1 / D + c / L) = 1 + D * c / L := by field_simp [hD_pos.ne']
    linarith
  set ρ : ℝ := 1 - δ / (4 * L)
  have hδ_lt_logD : δ < Real.log D := by dsimp [δ]; nlinarith
  have hδ4L_lt : δ / (4 * L) < 1 / 4 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  have hρ_lt1 : ρ < 1 := by
    have : 0 < δ / (4 * L) := div_pos hδ (by positivity)
    linarith
  have hρ_gt : 3 / 4 < ρ := by linarith
  have hρ_nonneg : 0 ≤ ρ := by linarith
  have hlog_1pq : Real.log (1 - p + q) ≤ -Real.log D + D * (c / L + q) := by
    have harg : 0 < D * (1 - p + q) := by nlinarith only [hD_pos, hp_lt1, hq0]
    have hsplit : Real.log (1 - p + q) = Real.log (D * (1 - p + q)) - Real.log D := by
      rw [Real.log_mul hD_pos.ne' (by linarith only [hp_lt1, hq0])]; ring
    have hle : Real.log (D * (1 - p + q)) ≤ D * (1 - p + q) - 1 :=
      Real.log_le_sub_one_of_pos harg
    have hmul : D * (1 - p + q) = D * (1 - p) + D * q := by ring
    have hmul' : D * (c / L + q) = D * c / L + D * q := by ring
    linarith only [hsplit, hle, hmul, hD1p_le, hmul']
  have hcq : c / L + q ≤ (c + 1) / L := by
    linarith only [hq_invL, show (c + 1) / L = c / L + 1 / L by ring]
  refine ⟨ρ, hρ_lt1, hρ_nonneg, ?_⟩
  intro r hr
  rcases le_total r 1 with hr1 | h1r
  · -- Regime 1: r ∈ [0, 1]
    have h1 := edgeKL_le_klFun_a hp_pos hp_lt1 hq0 hq_lt1 hpq hr
    have h2 := klFun_a_le_sq_on_unit hp_pos hp_lt1 hr hr1
    have hsq : D * (1 - p) ^ 2 ≤ ρ := by
      have hD1p_lt : D * (1 - p) ≤ 11 / 10 := by linarith only [hD1p_le, hDcL_lt]
      have h1p_nn : 0 ≤ 1 - p := by linarith only [hp_lt1]
      have h1p_le2 : 1 - p ≤ 11 / 20 := by nlinarith only [hD1p_lt, hD_ge2, h1p_nn]
      have hprod : D * (1 - p) ^ 2 = (D * (1 - p)) * (1 - p) := by ring
      have hle : (D * (1 - p)) * (1 - p) ≤ (11 / 10) * (11 / 20) :=
        mul_le_mul hD1p_lt h1p_le2 h1p_nn (by norm_num)
      linarith only [hprod, hle, hρ_gt]
    have hkl := klFun_nonneg hr
    calc D * edgeKL p q r ≤ D * klFun ((1 - p) * r + p) := mul_le_mul_of_nonneg_left h1 hD_pos.le
      _ ≤ D * ((1 - p) ^ 2 * klFun r) := mul_le_mul_of_nonneg_left h2 hD_pos.le
      _ = (D * (1 - p) ^ 2) * klFun r := by ring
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
            field_simp [hq0.ne']; nlinarith
          have hpos1 : 0 < (1 - p) * (1 / q) + p := by positivity
          calc Real.log ((1 - p) * (1 / q) + p)
                ≤ Real.log ((1 - p + q) * (1 / q)) := Real.log_le_log hpos1 harg_le
            _ = Real.log (1 - p + q) + Real.log (1 / q) :=
                  Real.log_mul (by linarith) (div_pos one_pos hq0).ne'
            _ = L + Real.log (1 - p + q) := by ring
        have hlogR' : Real.log ((1 - p) * (1 / q) + p) ≤ L + (-Real.log D + D * (c / L + q)) := by
          linarith only [hlogR, hlog_1pq]
        have hcoeff : D * (1 - p) * (Real.log ((1 - p) * (1 / q) + p) / L) ≤ ρ :=
          regime2_coeff_bound_all_d hD_pos hlogD_pos hL_pos hc0 hq0 hp_lt1
            (by linarith only [hL_ge1, hlogD_pos]) hDcL_lt hD1p_le hcq hlogR' hsmall2
        calc D * edgeKL p q r ≤ D * klFun ((1 - p) * r + p) := mul_le_mul_of_nonneg_left h1 hD_pos.le
          _ ≤ D * ((1 - p) * (Real.log ((1 - p) * (1 / q) + p) / L) * klFun r) :=
                mul_le_mul_of_nonneg_left h2 hD_pos.le
          _ = (D * (1 - p) * (Real.log ((1 - p) * (1 / q) + p) / L)) * klFun r := by ring
          _ ≤ ρ * klFun r := mul_le_mul_of_nonneg_right hcoeff hkl
    · -- Regime 3: r ≥ 1/q
      have hrpos : 0 < r := lt_of_lt_of_le (div_pos one_pos hq0) hqr
      have h1 := edgeKL_le_qr_klFun hp_pos hp_lt1 hq0 hq_lt1 hpq h1r
      have hlogr : L ≤ Real.log r := Real.log_le_log (div_pos one_pos hq0) hqr
      have hkl_lo : r * (L - 1) ≤ klFun r := by
        have hmul : r * L ≤ r * Real.log r := mul_le_mul_of_nonneg_left hlogr hrpos.le
        unfold klFun; linarith only [hmul]
      have hkl2 := qr_klFun_le_regime3 hp_pos hp_lt1 hq0 hpq hqr
      have hcoef : D * (1 - p + q) * (L + Real.log (1 - p + q) - 1) + D * q ≤ ρ * (L - 1) :=
        regime3_coeff_bound_all_d hd hc0 hL_ge1 hq0 hp_lt1 h1p_le hq_le_invL2 hlog_1pq hsmall1 hsmall2
      have hfinal : D * ((1 - p + q) * r * (L + Real.log (1 - p + q) - 1) + q * r) ≤
          ρ * (r * (L - 1)) := by
        have hmul := mul_le_mul_of_nonneg_right hcoef hrpos.le
        have hL_eq : (D * (1 - p + q) * (L + Real.log (1 - p + q) - 1) + D * q) * r =
            D * ((1 - p + q) * r * (L + Real.log (1 - p + q) - 1) + q * r) := by ring
        have hR_eq : ρ * (L - 1) * r = ρ * (r * (L - 1)) := by ring
        rw [hL_eq, hR_eq] at hmul; exact hmul
      calc D * edgeKL p q r
            ≤ D * ((q * r) * klFun (((1 - p) * r + p) / (q * r))) :=
              mul_le_mul_of_nonneg_left h1 hD_pos.le
        _ ≤ D * ((1 - p + q) * r * (L + Real.log (1 - p + q) - 1) + q * r) :=
              mul_le_mul_of_nonneg_left hkl2 hD_pos.le
        _ ≤ ρ * (r * (L - 1)) := hfinal
        _ ≤ ρ * klFun r := mul_le_mul_of_nonneg_left hkl_lo hρ_nonneg

/-! ### Part IV: From Pointwise Contraction to All-`d` `pCritD` Cusp Upper Bound -/

/-- If `d * edgeKL p q r ≤ ρ * klFun r` for all `r ≥ 0` with `ρ ∈ [0, 1)`, then `¬ EstimableD d p q`. -/
theorem not_estimableD_of_forwardKL_contraction {d : ℕ} {p q ρ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcontract : ∀ r ≥ 0, (d : ℝ) * edgeKL p q r ≤ ρ * klFun r) :
    ¬ EstimableD d p q := by
  have hstep : ∀ n : ℕ,
      klDist (probDTree d p q (n + 2) .zero) (probDTree d p q (n + 2) .one) ≤
        ρ * klDist (probDTree d p q (n + 1) .zero) (probDTree d p q (n + 1) .one) := by
    intro n
    set P := probDTree d p q (n + 1) .zero
    set Q := probDTree d p q (n + 1) .one
    set A := childProb p q P Q .zero
    set B := childProb p q P Q .one
    have hPpos : ∀ x, 0 < P x := probDTree_pos_succ hp0 hp1 hq0 hq1 n .zero
    have hQpos : ∀ x, 0 < Q x := probDTree_pos_succ hp0 hp1 hq0 hq1 n .one
    have hP1 : ∑ x, P x = 1 := sum_probDTree d p q (n + 1) .zero
    have hQ1 : ∑ x, Q x = 1 := sum_probDTree d p q (n + 1) .one
    have hApos : ∀ x, 0 < A x := fun x => by
      dsimp [A, childProb]; nlinarith [hPpos x, hQpos x]
    have hBpos : ∀ x, 0 < B x := fun x => by
      dsimp [B, childProb]; nlinarith [hPpos x, hQpos x]
    have hA1 : ∑ x, A x = 1 := sum_childProb p q hP1 hQ1 .zero
    have hB1 : ∑ x, B x = 1 := sum_childProb p q hP1 hQ1 .one
    have hprod : klDist (probDTree d p q (n + 2) .zero) (probDTree d p q (n + 2) .one) =
        (d : ℝ) * klDist A B := by
      unfold klDist
      rw [sum_dTree_succ]
      exact klDist_d_prod d hApos hBpos hA1 hB1
    rw [hprod, klDist, klDist, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hQx := hQpos x
    have hratioA : A x = Q x * ((1 - p) * (P x / Q x) + p) := by
      dsimp [A, childProb]; field_simp [hQx.ne']
    have hratioB : B x = Q x * (q * (P x / Q x) + (1 - q)) := by
      dsimp [B, childProb]; field_simp [hQx.ne']
    have hdiv : A x / B x = ((1 - p) * (P x / Q x) + p) / (q * (P x / Q x) + (1 - q)) := by
      rw [hratioA, hratioB]; field_simp [hQx.ne']
    have hterm : (d : ℝ) * (B x * klFun (A x / B x)) = Q x * ((d : ℝ) * edgeKL p q (P x / Q x)) := by
      rw [hdiv, hratioB, edgeKL]; ring
    rw [hterm]
    have hcon := hcontract (P x / Q x) (div_nonneg (hPpos x).le hQx.le)
    nlinarith [hQx, hcon]
  set D₁ := klDist (probDTree d p q 1 .zero) (probDTree d p q 1 .one)
  have hiter : ∀ k : ℕ,
      klDist (probDTree d p q (k + 1) .zero) (probDTree d p q (k + 1) .one) ≤ ρ ^ k * D₁ := by
    intro k
    induction k with
    | zero => simp [D₁]
    | succ k ih =>
        calc klDist (probDTree d p q (k + 2) .zero) (probDTree d p q (k + 2) .one)
              ≤ ρ * klDist (probDTree d p q (k + 1) .zero) (probDTree d p q (k + 1) .one) := hstep k
          _ ≤ ρ * (ρ ^ k * D₁) := mul_le_mul_of_nonneg_left ih hρ0
          _ = ρ ^ (k + 1) * D₁ := by ring
  rintro ⟨ε, hε, htv⟩
  have hD₁_nn : 0 ≤ D₁ :=
    klDist_nonneg (fun x => (probDTree_pos_succ hp0 hp1 hq0 hq1 0 .zero x).le)
      (probDTree_pos_succ hp0 hp1 hq0 hq1 0 .one)
  have hlim : Filter.Tendsto (fun k : ℕ => ρ ^ k * D₁) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const D₁
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hlim) (2 * ε ^ 2) (by positivity)
  have hk_lt : ρ ^ k * D₁ < 2 * ε ^ 2 := by
    have := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hρ0 k) hD₁_nn)] at this
    exact this
  have hpinsker := pinsker_finite
    (fun x => (probDTree_pos_succ hp0 hp1 hq0 hq1 k .zero x).le)
    (probDTree_pos_succ hp0 hp1 hq0 hq1 k .one)
    (sum_probDTree d p q (k + 1) .zero)
    (sum_probDTree d p q (k + 1) .one)
  have htvk : ε ≤ tvDistD d p q (k + 1) := htv (k + 1)
  have hsq : 2 * ε ^ 2 ≤ 2 * (tvDistD d p q (k + 1)) ^ 2 := by nlinarith [hε]
  have hklk := hiter k
  unfold tvDistD at hsq
  linarith

/-- Helper: if `¬ EstimableD d p q` for all `p ∈ (p₀, 1 - q]`, then `pCritD d q ≤ p₀`. -/
private lemma pCritD_le_of_not_estimable_above {d : ℕ} {q p₀ : ℝ} (hp₀ : 0 ≤ p₀)
    (h : ∀ p, p₀ < p → p ≤ 1 - q → ¬ EstimableD d p q) :
    pCritD d q ≤ p₀ := by
  unfold pCritD
  by_cases hne : ({ p : ℝ | 0 ≤ p ∧ p ≤ 1 - q ∧ EstimableD d p q }).Nonempty
  · refine csSup_le hne ?_
    rintro p ⟨_, hp1, hest⟩
    by_contra hlt
    exact h p (not_le.mp hlt) hp1 hest
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hp₀

/-- **Main Theorem (All-`d` Unconditional Forward-KL Cusp Upper Bound):**
For EVERY branching degree `d ≥ 2` and EVERY `0 < c < Real.log d / d`, there exists `q₀ > 0`
such that for all `q ∈ (0, q₀)`:
  `pCritD d q ≤ (1 - 1 / (d : ℝ)) - c / Real.log (1 / q)`. -/
theorem pCritD_le_cusp_sub_log_bound {d : ℕ} (hd : 2 ≤ d)
    {c : ℝ} (hc0 : 0 < c) (hc : c < Real.log (d : ℝ) / (d : ℝ)) :
    ∃ q₀ > 0, ∀ q, 0 < q → q < q₀ →
      pCritD d q ≤ (1 - 1 / (d : ℝ)) - c / Real.log (1 / q) := by
  obtain ⟨q₀, hq₀_pos, hcon⟩ := exists_forwardKL_contraction_cusp_all_d hd hc0 hc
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
  have hD_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hinvD_le : 1 / (d : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]; linarith
  have hp0_nn : 0 ≤ (1 - 1 / (d : ℝ)) - c / Real.log (1 / q) := by
    have : c / Real.log (1 / q) < 1 / 4 := by rw [div_lt_iff₀ hL_pos]; linarith
    linarith
  have hq_lt_one : q < 1 := by
    have : Real.exp (-(4 * c + 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  apply pCritD_le_of_not_estimable_above hp0_nn
  intro p hp_gt hp_le
  rcases le_or_gt p (1 - 1 / (d : ℝ)) with hp_cusp | hp_above
  · have hp_pos : 0 < p := lt_of_le_of_lt hp0_nn hp_gt
    have hp_lt1 : p < 1 := by
      have : 0 < 1 / (d : ℝ) := by positivity
      linarith
    obtain ⟨ρ, hρ1, hρ0, hcontr⟩ := hcon q hq0 hq_lt1 p hp_gt.le hp_cusp
    exact not_estimableD_of_forwardKL_contraction hp_pos hp_lt1 hq0 hq_lt_one hρ0 hρ1 hcontr
  · exact not_estimableD_of_p_ge_cusp_all_d hd hq0 hq_lt_one hp_above.le hp_le

/-- Explicit all-`d` corollary with `c = Real.log d / (2 * d)`:
for EVERY `d ≥ 2`, there exists `q₀ > 0` such that for all `q ∈ (0, q₀)`,
`pCritD d q ≤ (1 - 1 / (d : ℝ)) - (Real.log (d : ℝ) / (2 * (d : ℝ))) / Real.log (1 / q)`. -/
theorem pCritD_le_cusp_sub_half_log_d {d : ℕ} (hd : 2 ≤ d) :
    ∃ q₀ > 0, ∀ q, 0 < q → q < q₀ →
      pCritD d q ≤ (1 - 1 / (d : ℝ)) -
        (Real.log (d : ℝ) / (2 * (d : ℝ))) / Real.log (1 / q) := by
  have hD_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hlogD_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  have hc0 : 0 < Real.log (d : ℝ) / (2 * (d : ℝ)) := by positivity
  have hc : Real.log (d : ℝ) / (2 * (d : ℝ)) < Real.log (d : ℝ) / (d : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hD_pos]; nlinarith
  exact pCritD_le_cusp_sub_log_bound hd hc0 hc

end CataloguedProofsAllD.ForwardKLCuspUpperAllD
