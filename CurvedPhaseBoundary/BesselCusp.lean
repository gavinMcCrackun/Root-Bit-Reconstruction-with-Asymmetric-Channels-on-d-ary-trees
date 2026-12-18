import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact Bessel `J₀ / J₁` Universal Cusp Law (`q → 0⁺`)

This file formalizes our first-principles analytical solution of the `q → 0⁺` cusp scaling
limit of Gavin's gravity-well recursion (`δ = 1/2 - p → 0`, `Λ = ln(1/q) → ∞`, `γ = δ Λ` fixed):

1. **Singularity-Free Entire Bessel Series (`besselJ0Sq`, `besselJ1Sq`, `besselJ0`, `besselJ1`):**
   - `besselJ0 x = besselJ0Sq (x^2)` and `besselJ1 x = x * besselJ1Sq (x^2)`,
     avoiding any `1/u` or `√(m(1-m))` singularities!
   - Exact Bessel differential identities proved by term-by-term differentiation:
     `besselJ0Sq'(z) = -(1/2) * besselJ1Sq z`, `(z * besselJ1Sq z)' = (1/2) * besselJ0Sq z`,
     `J₀'(x) = -J₁(x)`, and `(x * J₁(x))' = x * J₀(x)`.
2. **Rigorous Existence & Bracket of the First Positive Zero `j_{0,1}` (`besselJ0_first_zero_exists`):**
   Pure alternating-series partial-sum bounds + `norm_num` + IVT prove:
   `∃ j01 ∈ Set.Ioo (2.40 : ℝ) 2.41, besselJ0 j01 = 0 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 2.40, 0 < besselJ0 x`.
3. **Closed-Form Scaled Gravity-Well Solution `cuspH m t` & Exact Partial Derivative:**
   `cuspH m t = m - ∫ u in 0..t, 2 * m * (1 - m) * exp(-(1 - 2m) u) * besselJ1Sq(4 m (1 - m) u^2)`
   satisfies:
   - `hasDerivAt_cuspH_t`: `∂H_m/∂t = -2 m (1 - m) exp(-(1 - 2m) t) besselJ1Sq(4 m (1 - m) t^2)`
   - **`hasDerivAt_cuspH_m`**: `∂H_m/∂m = exp(-(1 - 2m) t) besselJ0Sq(4 m (1 - m) t^2)`
     (proved directly via the 5-line PDE `∂/∂m (-cuspIntegrand) = ∂K/∂u` + Leibniz rule + FTC!)
4. **Exact Saddle-Node Fold Pinning & Universal Cusp Constant Formula:**
   - **`cusp_fold_besselJ0_zero`**: At any saddle-node fold `t₀'(m*) = 0` of `cuspH m (t₀ m) = 0`
     with `m* ∈ (0, 1)`, **`besselJ0 (2 * √(m*(1 - m*)) * t₀ m*) = 0`**!
   - **`cusp_gamma_exact`**: When `2 * √(m*(1 - m*)) * t₀ = j01` and `γ = (ln 2 / 2) * t₀`,
     **`γ = (j01 * ln 2) / (4 * √(m*(1 - m*)))`**!
5. **Exact Volterra Convolution Equation (`cuspVolterra`, `cuspVolterra_eq_volterra_integral`,
   `cuspH_eq_cuspVolterra`, `cuspH_volterra`):**
   Proves that `cuspH m t` equals the Catalan–Narayana power series `cuspVolterra m t` and
   identically solves the causal gravity-well Volterra equation:
   `(∫ u in 0..t, cuspH m (t - u) * cuspH m u) - (cuspH m t - m) = ∫ u in 0..t, cuspH m u`!
-/

namespace RootBitEstimation

open scoped BigOperators Topology

/-! ### Part I: Entire Power-Series Bessel Functions `J₀` and `J₁` -/

noncomputable def besselJ0Term (z : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k / ((k.factorial : ℝ) ^ 2 * (4 : ℝ) ^ k) * z ^ k

noncomputable def besselJ1Term (z : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ) * 2 * (4 : ℝ) ^ k) * z ^ k

/-- Entire function `J₀(√z) = ∑_{k=0}^∞ (-1)^k / ((k!)^2 4^k) * z^k`. -/
noncomputable def besselJ0Sq (z : ℝ) : ℝ := ∑' k : ℕ, besselJ0Term z k

/-- Entire function `J₁(√z) / √z = ∑_{k=0}^∞ (-1)^k / (k! (k+1)! 2 * 4^k) * z^k`. -/
noncomputable def besselJ1Sq (z : ℝ) : ℝ := ∑' k : ℕ, besselJ1Term z k

/-- Bessel function of the first kind of order `0`: `J₀(x) = besselJ0Sq (x^2)`. -/
noncomputable def besselJ0 (x : ℝ) : ℝ := besselJ0Sq (x ^ 2)

/-- Bessel function of the first kind of order `1`: `J₁(x) = x * besselJ1Sq (x^2)`. -/
noncomputable def besselJ1 (x : ℝ) : ℝ := x * besselJ1Sq (x ^ 2)

lemma besselJ0Sq_zero : besselJ0Sq 0 = 1 := by
  unfold besselJ0Sq
  rw [tsum_eq_single 0]
  · simp [besselJ0Term]
  · intro k hk; simp [besselJ0Term, zero_pow hk]

lemma besselJ0_zero : besselJ0 0 = 1 := by
  simp [besselJ0, besselJ0Sq_zero]

lemma besselJ1_zero : besselJ1 0 = 0 := by
  simp [besselJ1]

lemma norm_besselJ0Term_le (z : ℝ) (k : ℕ) :
    ‖besselJ0Term z k‖ ≤ |z| ^ k / (k.factorial : ℝ) := by
  unfold besselJ0Term
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < (k.factorial : ℝ) ^ 2 * (4 : ℝ) ^ k)]
  have hfac_ge1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h4_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hden : (k.factorial : ℝ) ≤ (k.factorial : ℝ) ^ 2 * (4 : ℝ) ^ k := by
    have h1 : (k.factorial : ℝ) ≤ (k.factorial : ℝ) ^ 2 := by nlinarith
    have h2 : (k.factorial : ℝ) ^ 2 ≤ (k.factorial : ℝ) ^ 2 * (4 : ℝ) ^ k := by nlinarith
    linarith
  have hdiv : (1 : ℝ) / ((k.factorial : ℝ) ^ 2 * (4 : ℝ) ^ k) ≤ 1 / (k.factorial : ℝ) :=
    one_div_le_one_div_of_le (by positivity) hden
  have hmul := mul_le_mul_of_nonneg_right hdiv (pow_nonneg (abs_nonneg z) k)
  simpa [div_eq_mul_inv, mul_comm] using hmul

lemma norm_besselJ1Term_le (z : ℝ) (k : ℕ) :
    ‖besselJ1Term z k‖ ≤ |z| ^ k / (k.factorial : ℝ) := by
  unfold besselJ1Term
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < (k.factorial : ℝ) * ((k + 1).factorial : ℝ) * 2 * (4 : ℝ) ^ k)]
  have hfac1 : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
  have h4_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hden : (k.factorial : ℝ) ≤ (k.factorial : ℝ) * ((k + 1).factorial : ℝ) * 2 * (4 : ℝ) ^ k := by
    have hpos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hprod : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) * 2 * (4 : ℝ) ^ k := by nlinarith
    nlinarith
  have hdiv : (1 : ℝ) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ) * 2 * (4 : ℝ) ^ k) ≤
      1 / (k.factorial : ℝ) :=
    one_div_le_one_div_of_le (by positivity) hden
  have hmul := mul_le_mul_of_nonneg_right hdiv (pow_nonneg (abs_nonneg z) k)
  simpa [div_eq_mul_inv, mul_comm] using hmul

lemma summable_besselJ0Term (z : ℝ) : Summable (besselJ0Term z) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial |z|) (norm_besselJ0Term_le z)

lemma summable_besselJ1Term (z : ℝ) : Summable (besselJ1Term z) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial |z|) (norm_besselJ1Term_le z)

lemma hasDerivAt_pow_id : ∀ (n : ℕ) (x : ℝ),
    HasDerivAt (fun t : ℝ => t ^ n) ((n : ℝ) * x ^ (n - 1)) x
  | 0, x => by simpa using hasDerivAt_const x (1 : ℝ)
  | 1, x => by simpa using hasDerivAt_id' x
  | n + 2, x => by
      have h := (hasDerivAt_pow_id (n + 1) x).mul (hasDerivAt_id' x)
      have heq : (fun t : ℝ => t ^ (n + 2)) = fun t => t ^ (n + 1) * t :=
        funext fun t => pow_succ t (n + 1)
      rw [heq]
      refine h.congr_deriv ?_
      rw [show n + 2 - 1 = n + 1 by omega, Nat.add_sub_cancel]
      push_cast
      rw [pow_succ]
      ring

/-- Exact derivative `besselJ0Sq'(z) = -(1 / 2) * besselJ1Sq z`. -/
theorem hasDerivAt_besselJ0Sq (z : ℝ) :
    HasDerivAt besselJ0Sq (-(1 / 2 : ℝ) * besselJ1Sq z) z := by
  set R : ℝ := |z| + 1
  have hR_pos : 0 < R := by dsimp [R]; linarith [abs_nonneg z]
  let g : ℕ → ℝ → ℝ := fun k x => besselJ0Term x k
  let g' : ℕ → ℝ → ℝ := fun k x =>
    match k with
    | 0 => 0
    | j + 1 => -(1 / 2 : ℝ) * besselJ1Term x j
  let u : ℕ → ℝ := fun k =>
    match k with
    | 0 => 0
    | j + 1 => R ^ j / (j.factorial : ℝ)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact Real.summable_pow_div_factorial R
  have hderiv : ∀ k : ℕ, ∀ y ∈ Set.Ioo (-R) R, HasDerivAt (g k) (g' k y) y := by
    intro k y _
    cases k with
    | zero =>
        have : g 0 = fun _ => 1 := funext fun x => by simp [g, besselJ0Term]
        rw [this]; exact hasDerivAt_const y 1
    | succ j =>
        dsimp [g, g', besselJ0Term, besselJ1Term]
        have hd := ((hasDerivAt_pow_id (j + 1) y).const_mul
          ((-1 : ℝ) ^ (j + 1) / (((j + 1).factorial : ℝ) ^ 2 * (4 : ℝ) ^ (j + 1))))
        refine hd.congr_deriv ?_
        have hfac : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ j
        have hne1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hne2 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
        have hne3 : (4 : ℝ) ^ j ≠ 0 := by positivity
        rw [Nat.add_sub_cancel, pow_succ (-1 : ℝ), pow_succ (4 : ℝ), hfac]
        field_simp [hne1, hne2, hne3]
        ring
  have hbound : ∀ k : ℕ, ∀ y ∈ Set.Ioo (-R) R, ‖g' k y‖ ≤ u k := by
    intro k y hy
    cases k with
    | zero => simp [g', u]
    | succ j =>
        dsimp [g', u]
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hyR : |y| ≤ R := abs_le.mpr ⟨le_of_lt hy.1, le_of_lt hy.2⟩
        have h1 : |besselJ1Term y j| ≤ |y| ^ j / (j.factorial : ℝ) := by
          simpa [Real.norm_eq_abs] using norm_besselJ1Term_le y j
        have h2 : |y| ^ j / (j.factorial : ℝ) ≤ R ^ j / (j.factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg y) hyR j) (by positivity)
        linarith [abs_nonneg (besselJ1Term y j)]
  have htsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo (-R) R).isPreconnected
    hderiv hbound (show (0 : ℝ) ∈ Set.Ioo (-R) R from ⟨by linarith, hR_pos⟩)
    (summable_besselJ0Term 0) (show z ∈ Set.Ioo (-R) R from by
      have hz := abs_lt.mp (show |z| < R by dsimp [R]; linarith)
      exact hz)
  refine htsum.congr_deriv ?_
  have hsum_g' : Summable (fun k => g' k z) := by
    rw [← summable_nat_add_iff 1]
    exact (summable_besselJ1Term z).mul_left _
  rw [hsum_g'.tsum_eq_zero_add]
  dsimp [g']
  rw [zero_add, tsum_mul_left]
  rfl

/-- Exact derivative `(z * besselJ1Sq z)' = (1 / 2) * besselJ0Sq z`. -/
theorem hasDerivAt_mul_besselJ1Sq (z : ℝ) :
    HasDerivAt (fun x => x * besselJ1Sq x) ((1 / 2 : ℝ) * besselJ0Sq z) z := by
  set R : ℝ := |z| + 1
  have hR_pos : 0 < R := by dsimp [R]; linarith [abs_nonneg z]
  let g : ℕ → ℝ → ℝ := fun k x => x * besselJ1Term x k
  let g' : ℕ → ℝ → ℝ := fun k x => (1 / 2 : ℝ) * besselJ0Term x k
  let u : ℕ → ℝ := fun k => R ^ k / (k.factorial : ℝ)
  have hu : Summable u := Real.summable_pow_div_factorial R
  have hderiv : ∀ k : ℕ, ∀ y ∈ Set.Ioo (-R) R, HasDerivAt (g k) (g' k y) y := by
    intro k y _
    dsimp [g, g', besselJ1Term, besselJ0Term]
    have hfun : (fun x : ℝ => x * ((-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ) *
        2 * (4 : ℝ) ^ k) * x ^ k)) =
        fun x : ℝ => ((-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ) *
        2 * (4 : ℝ) ^ k)) * x ^ (k + 1) := by
      funext x; rw [pow_succ]; ring
    rw [hfun]
    have hd := (hasDerivAt_pow_id (k + 1) y).const_mul
      ((-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ) * 2 * (4 : ℝ) ^ k))
    refine hd.congr_deriv ?_
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    have hne1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hne3 : (4 : ℝ) ^ k ≠ 0 := by positivity
    rw [Nat.add_sub_cancel, hfac]
    field_simp [hne1, hne2, hne3]
  have hbound : ∀ k : ℕ, ∀ y ∈ Set.Ioo (-R) R, ‖g' k y‖ ≤ u k := by
    intro k y hy
    dsimp [g', u]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hyR : |y| ≤ R := abs_le.mpr ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    have h1 : |besselJ0Term y k| ≤ |y| ^ k / (k.factorial : ℝ) := by
      simpa [Real.norm_eq_abs] using norm_besselJ0Term_le y k
    have h2 : |y| ^ k / (k.factorial : ℝ) ≤ R ^ k / (k.factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg y) hyR k) (by positivity)
    linarith [abs_nonneg (besselJ0Term y k)]
  have htsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo (-R) R).isPreconnected
    hderiv hbound (show (0 : ℝ) ∈ Set.Ioo (-R) R from ⟨by linarith, hR_pos⟩)
    (by simp [g]) (show z ∈ Set.Ioo (-R) R from abs_lt.mp (by dsimp [R]; linarith))
  have heq : (fun x : ℝ => ∑' k : ℕ, g k x) = fun x => x * besselJ1Sq x := by
    funext x; dsimp [g, besselJ1Sq]; rw [tsum_mul_left]
  rw [heq] at htsum
  refine htsum.congr_deriv ?_
  dsimp [g', besselJ0Sq]
  rw [tsum_mul_left]

lemma continuous_besselJ0Sq : Continuous besselJ0Sq :=
  continuous_iff_continuousAt.mpr fun z => (hasDerivAt_besselJ0Sq z).continuousAt

/-- Differentiability of `besselJ1Sq` via term-by-term differentiation on `(-R, R)`. -/
lemma differentiableAt_besselJ1Sq (z : ℝ) : DifferentiableAt ℝ besselJ1Sq z := by
  set R : ℝ := |z| + 1
  have hR_pos : 0 < R := by dsimp [R]; linarith [abs_nonneg z]
  let g : ℕ → ℝ → ℝ := fun k x => besselJ1Term x k
  let g' : ℕ → ℝ → ℝ := fun k x =>
    match k with
    | 0 => 0
    | j + 1 =>
        (-1 : ℝ) ^ (j + 1) * ((j + 1 : ℕ) : ℝ) /
          (((j + 1).factorial : ℝ) * ((j + 2).factorial : ℝ) * 2 * (4 : ℝ) ^ (j + 1)) * x ^ j
  let u : ℕ → ℝ := fun k =>
    match k with
    | 0 => 0
    | j + 1 => R ^ j / (j.factorial : ℝ)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact Real.summable_pow_div_factorial R
  have hderiv : ∀ k : ℕ, ∀ y ∈ Set.Ioo (-R) R, HasDerivAt (g k) (g' k y) y := by
    intro k y _
    cases k with
    | zero =>
        have : g 0 = fun _ => 1 / 2 := funext fun x => by simp [g, besselJ1Term]
        rw [this]; exact hasDerivAt_const y (1 / 2)
    | succ j =>
        dsimp [g, g', besselJ1Term]
        exact ((hasDerivAt_pow_id (j + 1) y).const_mul _).congr_deriv (by
          rw [Nat.add_sub_cancel]; ring)
  have hbound : ∀ k : ℕ, ∀ y ∈ Set.Ioo (-R) R, ‖g' k y‖ ≤ u k := by
    intro k y hy
    cases k with
    | zero => simp [g', u]
    | succ j =>
        dsimp [g', u]
        rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
          one_mul, abs_pow,
          abs_of_pos (by positivity : (0 : ℝ) < ((j + 1 : ℕ) : ℝ)),
          abs_of_pos (by positivity : (0 : ℝ) <
            ((j + 1).factorial : ℝ) * ((j + 2).factorial : ℝ) * 2 * (4 : ℝ) ^ (j + 1))]
        have hfac : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ j
        have hfac2 : (1 : ℝ) ≤ ((j + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (j + 2)
        have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
        have hjp : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        have hjf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
        have hsimp : ((j + 1 : ℕ) : ℝ) /
            (((j + 1).factorial : ℝ) * ((j + 2).factorial : ℝ) * 2 * (4 : ℝ) ^ (j + 1)) =
            1 / ((j.factorial : ℝ) * (((j + 2).factorial : ℝ) * 2 * (4 : ℝ) ^ (j + 1))) := by
          rw [hfac]; field_simp [ne_of_gt hjp, ne_of_gt hjf]
        rw [hsimp]
        have hden : (j.factorial : ℝ) ≤
            (j.factorial : ℝ) * (((j + 2).factorial : ℝ) * 2 * (4 : ℝ) ^ (j + 1)) := by
          have : (1 : ℝ) ≤ ((j + 2).factorial : ℝ) * 2 * (4 : ℝ) ^ (j + 1) := by nlinarith
          nlinarith
        have hdiv := one_div_le_one_div_of_le hjf hden
        have hyR : |y| ≤ R := abs_le.mpr ⟨le_of_lt hy.1, le_of_lt hy.2⟩
        have hpow : |y| ^ j ≤ R ^ j := pow_le_pow_left₀ (abs_nonneg y) hyR j
        have hmul := mul_le_mul hdiv hpow (pow_nonneg (abs_nonneg y) j) (by positivity)
        simpa [div_eq_mul_inv, mul_comm] using hmul
  have htsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo (-R) R).isPreconnected
    hderiv hbound (show (0 : ℝ) ∈ Set.Ioo (-R) R from ⟨by linarith, hR_pos⟩)
    (summable_besselJ1Term 0) (show z ∈ Set.Ioo (-R) R from abs_lt.mp (by dsimp [R]; linarith))
  exact htsum.differentiableAt

lemma continuous_besselJ1Sq : Continuous besselJ1Sq :=
  continuous_iff_continuousAt.mpr fun z => (differentiableAt_besselJ1Sq z).continuousAt

/-- **Bessel Differential Identity 1:** `J₀'(x) = -J₁(x)` for all `x : ℝ`. -/
theorem hasDerivAt_besselJ0 (x : ℝ) : HasDerivAt besselJ0 (-besselJ1 x) x := by
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa [pow_one] using hasDerivAt_pow_id 2 x
  have hcomp : HasDerivAt (besselJ0Sq ∘ fun t : ℝ => t ^ 2)
      ((-(1 / 2 : ℝ) * besselJ1Sq (x ^ 2)) * (2 * x)) x :=
    (hasDerivAt_besselJ0Sq (x ^ 2)).comp x hsq
  exact hcomp.congr_deriv (by unfold besselJ1; ring)

/-- **Bessel Differential Identity 2:** `(x * J₁(x))' = x * J₀(x)` for all `x : ℝ`. -/
theorem hasDerivAt_mul_besselJ1 (x : ℝ) :
    HasDerivAt (fun t : ℝ => t * besselJ1 t) (x * besselJ0 x) x := by
  have heq : (fun t : ℝ => t * besselJ1 t) = (fun z => z * besselJ1Sq z) ∘ (fun t => t ^ 2) := by
    funext t; dsimp [besselJ1]; ring
  rw [heq]
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa [pow_one] using hasDerivAt_pow_id 2 x
  have hcomp := (hasDerivAt_mul_besselJ1Sq (x ^ 2)).comp x hsq
  exact hcomp.congr_deriv (by unfold besselJ0; ring)

/-! ### Part II: Rigorous Existence & Bracket of the First Positive Zero `j_{0,1} ∈ (2.40, 2.41)` -/

/-- Exact alternating-pair remainder bound for `besselJ0Sq z` when `0 ≤ z ≤ 12`:
each pair `besselJ0Term z (2*m) + besselJ0Term z (2*m + 1) ≥ 0` for `m ≥ 1` (`4*(2m+1)^2 ≥ 36 ≥ 12`)
and `besselJ0Term z (2*m + 1) + besselJ0Term z (2*m + 2) ≤ 0` for `m ≥ 1` (`4*(2m+2)^2 ≥ 64 ≥ 12`)! -/
lemma besselJ0Term_even_odd_nonneg {z : ℝ} (hz0 : 0 ≤ z) (hz12 : z ≤ 12) (m : ℕ) (hm : 1 ≤ m) :
    0 ≤ besselJ0Term z (2 * m) + besselJ0Term z (2 * m + 1) := by
  unfold besselJ0Term
  have heven : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
  have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, heven]; norm_num
  rw [heven, hodd]
  have hfac : ((2 * m + 1).factorial : ℝ) = ((2 * m + 1 : ℕ) : ℝ) * ((2 * m).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ (2 * m)
  have h4 : (4 : ℝ) ^ (2 * m + 1) = (4 : ℝ) ^ (2 * m) * 4 := pow_succ 4 (2 * m)
  have hpos1 : (0 : ℝ) < ((2 * m).factorial : ℝ) ^ 2 * (4 : ℝ) ^ (2 * m) := by positivity
  have hpos2 : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) ^ 2 * 4 := by positivity
  have hge : z ≤ ((2 * m + 1 : ℕ) : ℝ) ^ 2 * 4 := by
    have hm' : (3 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ 2 * m + 1 by omega)
    nlinarith
  have hfac_eq :
      1 / (((2 * m).factorial : ℝ) ^ 2 * (4 : ℝ) ^ (2 * m)) * z ^ (2 * m) +
      (-1) / (((2 * m + 1).factorial : ℝ) ^ 2 * (4 : ℝ) ^ (2 * m + 1)) * z ^ (2 * m + 1) =
      (z ^ (2 * m) / (((2 * m).factorial : ℝ) ^ 2 * (4 : ℝ) ^ (2 * m))) *
        (1 - z / (((2 * m + 1 : ℕ) : ℝ) ^ 2 * 4)) := by
    rw [hfac, h4, pow_succ z]
    have hne1 : ((2 * m).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2 * m)
    have hne2 : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne3 : (4 : ℝ) ^ (2 * m) ≠ 0 := by positivity
    field_simp [hne1, hne2, hne3]
    ring
  rw [hfac_eq]
  have h1 : 0 ≤ 1 - z / (((2 * m + 1 : ℕ) : ℝ) ^ 2 * 4) := by
    rw [sub_nonneg, div_le_one hpos2]; exact hge
  positivity

lemma besselJ0Term_odd_even_nonpos {z : ℝ} (hz0 : 0 ≤ z) (hz12 : z ≤ 12) (m : ℕ) (hm : 1 ≤ m) :
    besselJ0Term z (2 * m + 1) + besselJ0Term z (2 * m + 2) ≤ 0 := by
  unfold besselJ0Term
  have heven : (-1 : ℝ) ^ (2 * m + 2) = 1 := by
    rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]; norm_num
  have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
    rw [pow_succ, show (-1 : ℝ) ^ (2 * m) = 1 by rw [pow_mul]; norm_num]; norm_num
  rw [heven, hodd]
  have hfac : ((2 * m + 2).factorial : ℝ) = ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ (2 * m + 1)
  have h4 : (4 : ℝ) ^ (2 * m + 2) = (4 : ℝ) ^ (2 * m + 1) * 4 := pow_succ 4 (2 * m + 1)
  have hpos2 : (0 : ℝ) < ((2 * m + 2 : ℕ) : ℝ) ^ 2 * 4 := by positivity
  have hge : z ≤ ((2 * m + 2 : ℕ) : ℝ) ^ 2 * 4 := by
    have hm' : (4 : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ 2 * m + 2 by omega)
    nlinarith
  have hfac_eq :
      (-1) / (((2 * m + 1).factorial : ℝ) ^ 2 * (4 : ℝ) ^ (2 * m + 1)) * z ^ (2 * m + 1) +
      1 / (((2 * m + 2).factorial : ℝ) ^ 2 * (4 : ℝ) ^ (2 * m + 2)) * z ^ (2 * m + 2) =
      -(z ^ (2 * m + 1) / (((2 * m + 1).factorial : ℝ) ^ 2 * (4 : ℝ) ^ (2 * m + 1))) *
        (1 - z / (((2 * m + 2 : ℕ) : ℝ) ^ 2 * 4)) := by
    rw [hfac, h4, pow_succ z]
    have hne1 : ((2 * m + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2 * m + 1)
    have hne2 : ((2 * m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne3 : (4 : ℝ) ^ (2 * m + 1) ≠ 0 := by positivity
    field_simp [hne1, hne2, hne3]
    ring
  rw [hfac_eq]
  have h1 : 0 ≤ 1 - z / (((2 * m + 2 : ℕ) : ℝ) ^ 2 * 4) := by
    rw [sub_nonneg, div_le_one hpos2]; exact hge
  have h2 : 0 ≤ z ^ (2 * m + 1) / (((2 * m + 1).factorial : ℝ) ^ 2 * (4 : ℝ) ^ (2 * m + 1)) := by
    positivity
  nlinarith

/-- Helper: pairing consecutive terms of any summable series `∑' k, f k = ∑' m, (f (2m) + f (2m+1))`. -/
lemma tsum_eq_tsum_pairs {f : ℕ → ℝ} (hf : Summable f) :
    (∑' k : ℕ, f k) = ∑' m : ℕ, (f (2 * m) + f (2 * m + 1)) := by
  have hpart : ∀ N : ℕ, (∑ m ∈ Finset.range N, (f (2 * m) + f (2 * m + 1))) =
      ∑ k ∈ Finset.range (2 * N), f k := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, ih, show 2 * (N + 1) = 2 * N + 2 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
        ring
  have hsum_even : Summable (fun m : ℕ => f (2 * m)) :=
    hf.comp_injective fun a b h => by omega
  have hsum_odd : Summable (fun m : ℕ => f (2 * m + 1)) :=
    hf.comp_injective fun a b h => by omega
  have hsum_pair : Summable (fun m : ℕ => f (2 * m) + f (2 * m + 1)) := hsum_even.add hsum_odd
  have hlim1 : Filter.Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, (f (2 * m) + f (2 * m + 1)))
      Filter.atTop (nhds (∑' m : ℕ, (f (2 * m) + f (2 * m + 1)))) :=
    hsum_pair.hasSum.tendsto_sum_nat
  have hlim2 : Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (2 * N), f k)
      Filter.atTop (nhds (∑' k : ℕ, f k)) :=
    hf.hasSum.tendsto_sum_nat.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
  simp_rw [hpart] at hlim1
  exact tendsto_nhds_unique hlim2 hlim1

/-- Upper bound by the `5`-term partial sum (`k = 0..4`) for `0 ≤ z ≤ 12`. -/
lemma besselJ0Sq_le_partial5 {z : ℝ} (hz0 : 0 ≤ z) (hz12 : z ≤ 12) :
    besselJ0Sq z ≤ ∑ k ∈ Finset.range 5, besselJ0Term z k := by
  have hsum := summable_besselJ0Term z
  rw [besselJ0Sq, ← hsum.sum_add_tsum_nat_add 5]
  suffices htail : (∑' k : ℕ, besselJ0Term z (k + 5)) ≤ 0 by linarith
  have hsum5 : Summable (fun k : ℕ => besselJ0Term z (k + 5)) := (summable_nat_add_iff 5).mpr hsum
  rw [tsum_eq_tsum_pairs hsum5]
  have hsum_pair : Summable (fun m : ℕ =>
      besselJ0Term z (2 * m + 5) + besselJ0Term z (2 * m + 1 + 5)) :=
    (hsum5.comp_injective fun a b h => by omega).add (hsum5.comp_injective fun a b h => by omega)
  have hle : ∑' m : ℕ, (besselJ0Term z (2 * m + 5) + besselJ0Term z (2 * m + 1 + 5)) ≤
      ∑' _ : ℕ, (0 : ℝ) := by
    refine hsum_pair.tsum_le_tsum (fun m => ?_) summable_zero
    have h := besselJ0Term_odd_even_nonpos hz0 hz12 (m + 2) (by omega)
    simpa [show 2 * (m + 2) + 1 = 2 * m + 5 by omega,
           show 2 * (m + 2) + 2 = 2 * m + 1 + 5 by omega] using h
  simpa using hle

/-- Lower bound by the `6`-term partial sum (`k = 0..5`) for `0 ≤ z ≤ 12`. -/
lemma besselJ0Sq_ge_partial6 {z : ℝ} (hz0 : 0 ≤ z) (hz12 : z ≤ 12) :
    (∑ k ∈ Finset.range 6, besselJ0Term z k) ≤ besselJ0Sq z := by
  have hsum := summable_besselJ0Term z
  rw [besselJ0Sq, ← hsum.sum_add_tsum_nat_add 6]
  suffices htail : 0 ≤ ∑' k : ℕ, besselJ0Term z (k + 6) by linarith
  have hsum6 : Summable (fun k : ℕ => besselJ0Term z (k + 6)) := (summable_nat_add_iff 6).mpr hsum
  rw [tsum_eq_tsum_pairs hsum6]
  refine tsum_nonneg fun m => ?_
  have h := besselJ0Term_even_odd_nonneg hz0 hz12 (m + 3) (by omega)
  simpa [show 2 * (m + 3) = 2 * m + 6 by omega,
         show 2 * (m + 3) + 1 = 2 * m + 1 + 6 by omega] using h

/-- Strict positivity `besselJ0 x > 0` for all `x ∈ [0, 2.40]`. -/
theorem besselJ0_pos_on_Icc_240 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 24 / 10) :
    0 < besselJ0 x := by
  have hz0 : 0 ≤ x ^ 2 := sq_nonneg x
  have hz_le : x ^ 2 ≤ (24 / 10 : ℝ) ^ 2 := by nlinarith
  have hz12 : x ^ 2 ≤ 12 := by linarith
  have hge := besselJ0Sq_ge_partial6 hz0 hz12
  let p6 : ℝ → ℝ := fun z =>
    1 - z / 4 + z ^ 2 / 64 - z ^ 3 / 2304 + z ^ 4 / 147456 - z ^ 5 / 14745600
  have hp6_eq : ∀ z : ℝ, (∑ k ∈ Finset.range 6, besselJ0Term z k) = p6 z := by
    intro z
    simp [Finset.sum_range_succ, besselJ0Term, p6, Nat.factorial]
    ring
  have hp6_ge : p6 ((24 / 10 : ℝ) ^ 2) ≤ p6 (x ^ 2) := by
    set z : ℝ := x ^ 2
    set a : ℝ := (24 / 10 : ℝ) ^ 2
    have hdiff : p6 z - p6 a = (a - z) *
        ((1 / 4 - (z + a) / 64) +
          (z ^ 2 * (64 - z - a) + 64 * z * a + a ^ 2 * (64 - z - a)) / 147456 +
          (z ^ 4 + z ^ 3 * a + z ^ 2 * a ^ 2 + z * a ^ 3 + a ^ 4) / 14745600) := by
      dsimp [p6]; ring
    have ha0 : 0 ≤ a := by dsimp [a]; norm_num
    have ha6 : a ≤ 6 := by dsimp [a]; norm_num
    have h1 : 0 ≤ 1 / 4 - (z + a) / 64 := by linarith
    have h2 : 0 ≤ (z ^ 2 * (64 - z - a) + 64 * z * a + a ^ 2 * (64 - z - a)) / 147456 := by
      have h64 : 0 ≤ 64 - z - a := by linarith
      have ht1 : 0 ≤ z ^ 2 * (64 - z - a) := mul_nonneg (sq_nonneg z) h64
      have ht2 : 0 ≤ 64 * z * a := by positivity
      have ht3 : 0 ≤ a ^ 2 * (64 - z - a) := mul_nonneg (sq_nonneg a) h64
      exact div_nonneg (by linarith) (by norm_num)
    have h3 : 0 ≤ (z ^ 4 + z ^ 3 * a + z ^ 2 * a ^ 2 + z * a ^ 3 + a ^ 4) / 14745600 := by
      positivity
    have hprod : 0 ≤ p6 z - p6 a := by
      rw [hdiff]
      exact mul_nonneg (by linarith) (by linarith)
    linarith
  have hp6_pos : 0 < p6 ((24 / 10 : ℝ) ^ 2) := by
    dsimp [p6]; norm_num
  unfold besselJ0
  rw [hp6_eq] at hge
  linarith

/-- Strict negativity `besselJ0 (2.41) < 0` from the `5`-term alternating upper bound. -/
theorem besselJ0_241_neg : besselJ0 (241 / 100 : ℝ) < 0 := by
  unfold besselJ0
  have hle := besselJ0Sq_le_partial5 (z := (241 / 100 : ℝ) ^ 2) (by norm_num) (by norm_num)
  have hval : (∑ k ∈ Finset.range 5, besselJ0Term ((241 / 100 : ℝ) ^ 2) k) < 0 := by
    simp [Finset.sum_range_succ, besselJ0Term, Nat.factorial]
    norm_num
  linarith

/-- **EXACT FIRST ZERO EXISTENCE & BRACKET (`j_{0,1} ∈ (2.40, 2.41)`):**
`besselJ0` is strictly positive on `[0, 2.40]` and vanishes at a zero `j_{0,1} ∈ (2.40, 2.41)`! -/
theorem besselJ0_first_zero_exists :
    ∃ j01 ∈ Set.Ioo (240 / 100 : ℝ) (241 / 100),
      besselJ0 j01 = 0 ∧ ∀ x ∈ Set.Icc (0 : ℝ) (240 / 100), 0 < besselJ0 x := by
  have hcont : ContinuousOn besselJ0 (Set.Icc (240 / 100 : ℝ) (241 / 100)) :=
    (continuous_besselJ0Sq.comp (continuous_pow 2)).continuousOn
  have hpos : 0 < besselJ0 (240 / 100 : ℝ) := by
    simpa [show (240 / 100 : ℝ) = 24 / 10 by norm_num] using
      besselJ0_pos_on_Icc_240 (x := 24 / 10) (by norm_num) le_rfl
  have hneg : besselJ0 (241 / 100 : ℝ) < 0 := besselJ0_241_neg
  have hmem : (0 : ℝ) ∈ Set.Icc (besselJ0 (241 / 100 : ℝ)) (besselJ0 (240 / 100 : ℝ)) :=
    ⟨le_of_lt hneg, le_of_lt hpos⟩
  obtain ⟨j01, hj_mem, hj_zero⟩ := intermediate_value_Icc' (by norm_num) hcont hmem
  have hne1 : j01 ≠ 240 / 100 := fun heq => by rw [heq] at hj_zero; linarith
  have hne2 : j01 ≠ 241 / 100 := fun heq => by rw [heq] at hj_zero; linarith
  refine ⟨j01, ⟨lt_of_le_of_ne hj_mem.1 (Ne.symm hne1), lt_of_le_of_ne hj_mem.2 hne2⟩,
    hj_zero, fun x hx => besselJ0_pos_on_Icc_240 hx.1 (by linarith [hx.2])⟩

/-- Upper bound by the `7`-term partial sum (`k = 0..6`) for `0 ≤ z ≤ 12`. -/
lemma besselJ0Sq_le_partial7 {z : ℝ} (hz0 : 0 ≤ z) (hz12 : z ≤ 12) :
    besselJ0Sq z ≤ ∑ k ∈ Finset.range 7, besselJ0Term z k := by
  have hsum := summable_besselJ0Term z
  rw [besselJ0Sq, ← hsum.sum_add_tsum_nat_add 7]
  suffices htail : (∑' k : ℕ, besselJ0Term z (k + 7)) ≤ 0 by linarith
  have hsum7 : Summable (fun k : ℕ => besselJ0Term z (k + 7)) := (summable_nat_add_iff 7).mpr hsum
  rw [tsum_eq_tsum_pairs hsum7]
  have hsum_pair : Summable (fun m : ℕ =>
      besselJ0Term z (2 * m + 7) + besselJ0Term z (2 * m + 1 + 7)) :=
    (hsum7.comp_injective fun a b h => by omega).add (hsum7.comp_injective fun a b h => by omega)
  have hle : ∑' m : ℕ, (besselJ0Term z (2 * m + 7) + besselJ0Term z (2 * m + 1 + 7)) ≤
      ∑' _ : ℕ, (0 : ℝ) := by
    refine hsum_pair.tsum_le_tsum (fun m => ?_) summable_zero
    have h := besselJ0Term_odd_even_nonpos hz0 hz12 (m + 3) (by omega)
    simpa [show 2 * (m + 3) + 1 = 2 * m + 7 by omega,
           show 2 * (m + 3) + 2 = 2 * m + 1 + 7 by omega] using h
  simpa using hle

/-- Lower bound by the `8`-term partial sum (`k = 0..7`) for `0 ≤ z ≤ 12`. -/
lemma besselJ0Sq_ge_partial8 {z : ℝ} (hz0 : 0 ≤ z) (hz12 : z ≤ 12) :
    (∑ k ∈ Finset.range 8, besselJ0Term z k) ≤ besselJ0Sq z := by
  have hsum := summable_besselJ0Term z
  rw [besselJ0Sq, ← hsum.sum_add_tsum_nat_add 8]
  suffices htail : 0 ≤ ∑' k : ℕ, besselJ0Term z (k + 8) by linarith
  have hsum8 : Summable (fun k : ℕ => besselJ0Term z (k + 8)) := (summable_nat_add_iff 8).mpr hsum
  rw [tsum_eq_tsum_pairs hsum8]
  refine tsum_nonneg fun m => ?_
  have h := besselJ0Term_even_odd_nonneg hz0 hz12 (m + 4) (by omega)
  simpa [show 2 * (m + 4) = 2 * m + 8 by omega,
         show 2 * (m + 4) + 1 = 2 * m + 1 + 8 by omega] using h

/-- Strict positivity `besselJ0 (2.4048) > 0` from the `8`-term alternating lower bound. -/
theorem besselJ0_24048_pos : 0 < besselJ0 (24048 / 10000 : ℝ) := by
  unfold besselJ0
  have hge := besselJ0Sq_ge_partial8 (z := (24048 / 10000 : ℝ) ^ 2) (by norm_num) (by norm_num)
  have hval : (0 : ℝ) < ∑ k ∈ Finset.range 8, besselJ0Term ((24048 / 10000 : ℝ) ^ 2) k := by
    simp [Finset.sum_range_succ, besselJ0Term, Nat.factorial]
    norm_num
  linarith

/-- Strict negativity `besselJ0 (2.4049) < 0` from the `7`-term alternating upper bound. -/
theorem besselJ0_24049_neg : besselJ0 (24049 / 10000 : ℝ) < 0 := by
  unfold besselJ0
  have hle := besselJ0Sq_le_partial7 (z := (24049 / 10000 : ℝ) ^ 2) (by norm_num) (by norm_num)
  have hval : (∑ k ∈ Finset.range 7, besselJ0Term ((24049 / 10000 : ℝ) ^ 2) k) < 0 := by
    simp [Finset.sum_range_succ, besselJ0Term, Nat.factorial]
    norm_num
  linarith

/-- **Tight First Zero Bracket (`j_{0,1} ∈ (2.4048, 2.4049)`):**
`besselJ0` is strictly positive on `[0, 2.40]` and vanishes at `j_{0,1} ∈ (2.4048, 2.4049)`. -/
theorem besselJ0_first_zero_tight :
    ∃ j01 ∈ Set.Ioo (24048 / 10000 : ℝ) (24049 / 10000),
      besselJ0 j01 = 0 ∧ ∀ x ∈ Set.Icc (0 : ℝ) (240 / 100), 0 < besselJ0 x := by
  have hcont : ContinuousOn besselJ0 (Set.Icc (24048 / 10000 : ℝ) (24049 / 10000)) :=
    (continuous_besselJ0Sq.comp (continuous_pow 2)).continuousOn
  have hmem : (0 : ℝ) ∈
      Set.Icc (besselJ0 (24049 / 10000 : ℝ)) (besselJ0 (24048 / 10000 : ℝ)) :=
    ⟨le_of_lt besselJ0_24049_neg, le_of_lt besselJ0_24048_pos⟩
  obtain ⟨j01, hj_mem, hj_zero⟩ := intermediate_value_Icc' (by norm_num) hcont hmem
  have hne1 : j01 ≠ 24048 / 10000 := fun heq => by
    rw [heq] at hj_zero; linarith [besselJ0_24048_pos]
  have hne2 : j01 ≠ 24049 / 10000 := fun heq => by
    rw [heq] at hj_zero; linarith [besselJ0_24049_neg]
  refine ⟨j01, ⟨lt_of_le_of_ne hj_mem.1 (Ne.symm hne1), lt_of_le_of_ne hj_mem.2 hne2⟩,
    hj_zero, fun x hx => besselJ0_pos_on_Icc_240 hx.1 (by linarith [hx.2])⟩

/-! ### Part III: Closed-Form Gravity-Well Solution `cuspH m t` & Exact Fold Theorem -/

/-- Singularity-free gravity-well kernel:
`cuspIntegrand m u = 2 m (1 - m) exp(-(1 - 2 m) u) besselJ1Sq(4 m (1 - m) u^2)`
(equals `(ω / (2 u)) exp(-(1 - 2 m) u) J₁(ω u)` for `ω = 2 √(m(1 - m))`, with ZERO singularity at `u = 0`!). -/
noncomputable def cuspIntegrand (m u : ℝ) : ℝ :=
  2 * m * (1 - m) * Real.exp (-(1 - 2 * m) * u) * besselJ1Sq (4 * m * (1 - m) * u ^ 2)

/-- Exact closed-form scaled gravity-well tail profile:
`H_m(t) = m - ∫_0^t cuspIntegrand m u du`. -/
noncomputable def cuspH (m t : ℝ) : ℝ :=
  m - ∫ u in (0 : ℝ)..t, cuspIntegrand m u

/-- Exact `m`-derivative kernel `K(m, u) = exp(-(1 - 2 m) u) besselJ0Sq(4 m (1 - m) u^2)`. -/
noncomputable def cuspK (m u : ℝ) : ℝ :=
  Real.exp (-(1 - 2 * m) * u) * besselJ0Sq (4 * m * (1 - m) * u ^ 2)

lemma cuspK_zero (m : ℝ) : cuspK m 0 = 1 := by
  simp [cuspK, besselJ0Sq_zero]

lemma cuspH_zero (m : ℝ) : cuspH m 0 = m := by
  simp [cuspH]

lemma continuous_cuspIntegrand_u (m : ℝ) : Continuous (fun u : ℝ => cuspIntegrand m u) := by
  unfold cuspIntegrand
  exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
    (continuous_besselJ1Sq.comp (continuous_const.mul (continuous_pow 2)))

/-- Exact `t`-derivative: `∂H_m/∂t = -cuspIntegrand m t`. -/
theorem hasDerivAt_cuspH_t (m t : ℝ) :
    HasDerivAt (fun x : ℝ => cuspH m x) (-cuspIntegrand m t) t := by
  unfold cuspH
  have hint := intervalIntegral.integral_hasDerivAt_right
    ((continuous_cuspIntegrand_u m).intervalIntegrable 0 t)
    ((continuous_cuspIntegrand_u m).stronglyMeasurableAtFilter _ _)
    (continuous_cuspIntegrand_u m).continuousAt
  exact ((hasDerivAt_const t m).sub hint).congr_deriv (by ring)

/-- **5-Line Exact Cross-Derivative PDE (`∂/∂m (-cuspIntegrand m u) = ∂/∂u (cuspK m u)`):**
Holds globally for ALL `m : ℝ` and ALL `u : ℝ`, with zero square roots and zero `1/u` division! -/
lemma hasDerivAt_cuspK_u (m u : ℝ) :
    HasDerivAt (fun x : ℝ => cuspK m x)
      (Real.exp (-(1 - 2 * m) * u) *
        (-(1 - 2 * m) * besselJ0Sq (4 * m * (1 - m) * u ^ 2) -
          4 * m * (1 - m) * u * besselJ1Sq (4 * m * (1 - m) * u ^ 2))) u := by
  unfold cuspK
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-(1 - 2 * m) * x))
      (Real.exp (-(1 - 2 * m) * u) * (-(1 - 2 * m))) u :=
    (((hasDerivAt_id' u).const_mul (-(1 - 2 * m))).exp).congr_deriv (by ring)
  have harg : HasDerivAt (fun x : ℝ => 4 * m * (1 - m) * x ^ 2)
      (8 * m * (1 - m) * u) u :=
    ((hasDerivAt_pow_id 2 u).const_mul (4 * m * (1 - m))).congr_deriv (by ring)
  have hj0 : HasDerivAt (fun x : ℝ => besselJ0Sq (4 * m * (1 - m) * x ^ 2))
      ((-(1 / 2 : ℝ) * besselJ1Sq (4 * m * (1 - m) * u ^ 2)) * (8 * m * (1 - m) * u)) u :=
    (hasDerivAt_besselJ0Sq _).comp u harg
  exact (hexp.mul hj0).congr_deriv (by ring)

lemma hasDerivAt_neg_cuspIntegrand_m (m u : ℝ) :
    HasDerivAt (fun x : ℝ => -cuspIntegrand x u)
      (Real.exp (-(1 - 2 * m) * u) *
        (-(1 - 2 * m) * besselJ0Sq (4 * m * (1 - m) * u ^ 2) -
          4 * m * (1 - m) * u * besselJ1Sq (4 * m * (1 - m) * u ^ 2))) m := by
  by_cases hu : u = 0
  · subst hu
    have hfun : (fun x : ℝ => -cuspIntegrand x 0) = fun x => -(x * (1 - x)) := by
      funext x
      have hj10 : besselJ1Sq 0 = 1 / 2 := by
        unfold besselJ1Sq
        rw [tsum_eq_single 0]
        · simp [besselJ1Term]
        · intro k hk; simp [besselJ1Term, zero_pow hk]
      simp [cuspIntegrand, hj10]; ring
    rw [hfun]
    have hd : HasDerivAt (fun x : ℝ => -(x * (1 - x))) (-(1 - 2 * m)) m :=
      (((hasDerivAt_id' m).mul ((hasDerivAt_id' m).const_sub 1)).neg).congr_deriv (by ring)
    exact hd.congr_deriv (by simp [besselJ0Sq_zero])
  · have hu2 : 2 * u ^ 2 ≠ 0 := by positivity
    have hfun : (fun x : ℝ => -cuspIntegrand x u) =
        fun x => -(1 / (2 * u ^ 2)) * Real.exp (-(1 - 2 * x) * u) *
          ((4 * x * (1 - x) * u ^ 2) * besselJ1Sq (4 * x * (1 - x) * u ^ 2)) := by
      funext x; unfold cuspIntegrand; field_simp [hu2]; ring
    rw [hfun]
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-(1 - 2 * x) * u))
        (Real.exp (-(1 - 2 * m) * u) * (2 * u)) m := by
      have hlin : HasDerivAt (fun x : ℝ => -(1 - 2 * x) * u) (2 * u) m :=
        (((((hasDerivAt_id' m).const_mul 2).const_sub 1).neg).mul_const u).congr_deriv (by ring)
      exact hlin.exp.congr_deriv (by ring)
    have hz : HasDerivAt (fun x : ℝ => 4 * x * (1 - x) * u ^ 2)
        (4 * (1 - 2 * m) * u ^ 2) m :=
      ((((hasDerivAt_id' m).const_mul 4).mul ((hasDerivAt_id' m).const_sub 1)).mul_const
        (u ^ 2)).congr_deriv (by ring)
    have hmulJ1 : HasDerivAt (fun x : ℝ => (4 * x * (1 - x) * u ^ 2) * besselJ1Sq (4 * x * (1 - x) * u ^ 2))
        (((1 / 2 : ℝ) * besselJ0Sq (4 * m * (1 - m) * u ^ 2)) * (4 * (1 - 2 * m) * u ^ 2)) m :=
      (hasDerivAt_mul_besselJ1Sq _).comp m hz
    exact ((hexp.const_mul (-(1 / (2 * u ^ 2)))).mul hmulJ1).congr_deriv (by
      field_simp [hu2]; ring)

/-- **EXACT PARAMETER DERIVATIVE OF `cuspH` (`∂H_m/∂m = exp(-(1 - 2 m) t) J₀(ω t)`):**
Proved directly from our 5-line PDE + Leibniz integral rule + Fundamental Theorem of Calculus! -/
theorem hasDerivAt_cuspH_m (m t : ℝ) :
    HasDerivAt (fun x : ℝ => cuspH x t)
      (Real.exp (-(1 - 2 * m) * t) * besselJ0Sq (4 * m * (1 - m) * t ^ 2)) m := by
  let F : ℝ → ℝ → ℝ := fun x u => -cuspIntegrand x u
  let F' : ℝ → ℝ → ℝ := fun x u =>
    Real.exp (-(1 - 2 * x) * u) *
      (-(1 - 2 * x) * besselJ0Sq (4 * x * (1 - x) * u ^ 2) -
        4 * x * (1 - x) * u * besselJ1Sq (4 * x * (1 - x) * u ^ 2))
  -- Continuity of `F'` jointly on `ℝ × ℝ` gives uniform bound on compact `[m-1, m+1] × uIcc 0 t`!
  have hF'_cont : Continuous (fun p : ℝ × ℝ => F' p.1 p.2) := by
    dsimp [F']
    have h1 : Continuous (fun p : ℝ × ℝ => Real.exp (-(1 - 2 * p.1) * p.2)) :=
      Real.continuous_exp.comp (((continuous_const.sub (continuous_const.mul continuous_fst)).neg).mul
        continuous_snd)
    have hz : Continuous (fun p : ℝ × ℝ => 4 * p.1 * (1 - p.1) * p.2 ^ 2) :=
      (((continuous_const.mul continuous_fst).mul (continuous_const.sub continuous_fst)).mul
        (continuous_snd.pow 2))
    have h2 : Continuous (fun p : ℝ × ℝ => -(1 - 2 * p.1) * besselJ0Sq (4 * p.1 * (1 - p.1) * p.2 ^ 2)) :=
      ((continuous_const.sub (continuous_const.mul continuous_fst)).neg).mul
        (continuous_besselJ0Sq.comp hz)
    have h3 : Continuous (fun p : ℝ × ℝ => 4 * p.1 * (1 - p.1) * p.2 * besselJ1Sq (4 * p.1 * (1 - p.1) * p.2 ^ 2)) :=
      ((((continuous_const.mul continuous_fst).mul (continuous_const.sub continuous_fst)).mul
        continuous_snd).mul (continuous_besselJ1Sq.comp hz))
    exact h1.mul (h2.sub h3)
  have hcomp : IsCompact (Set.Icc (m - 1) (m + 1) ×ˢ Set.uIcc 0 t) :=
    isCompact_Icc.prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hs : Metric.ball m 1 ∈ nhds m := Metric.ball_mem_nhds m one_pos
  have hleib := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := MeasureTheory.volume)
    (a := 0) (b := t) (F := F) (F' := F') (bound := fun _ => M) (x₀ := m) (s := Metric.ball m 1)
    hs
    (Filter.Eventually.of_forall fun x =>
      ((continuous_cuspIntegrand_u x).neg).aestronglyMeasurable)
    ((continuous_cuspIntegrand_u m).neg.intervalIntegrable 0 t)
    ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u hu x hx => by
      have hxIcc : x ∈ Set.Icc (m - 1) (m + 1) := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
        exact ⟨by linarith, by linarith⟩
      have huIcc : u ∈ Set.uIcc 0 t := Set.uIoc_subset_uIcc hu
      exact hM (x, u) ⟨hxIcc, huIcc⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun u _ x _ => hasDerivAt_neg_cuspIntegrand_m x u)
  -- Evaluate `∫ u in 0..t, F' m u` by FTC using `hasDerivAt_cuspK_u`!
  have hftc : (∫ u in (0 : ℝ)..t, F' m u) = cuspK m t - cuspK m 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_cuspK_u m u)
      ((hF'_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 t)
  have hrew : (fun x : ℝ => cuspH x t) = fun x => x + ∫ u in (0 : ℝ)..t, F x u := by
    funext x; unfold cuspH; dsimp [F]; rw [intervalIntegral.integral_neg]; ring
  rw [hrew]
  have hd := (hasDerivAt_id' m).add hleib.2
  rw [hftc, cuspK_zero] at hd
  exact hd.congr_deriv (by unfold cuspK; ring)

/-- **EXACT SADDLE-NODE FOLD PINNING THEOREM (`ω* t₀(m*) = j_{0,1}`):**
If `t₀(m)` traces the zero locus `cuspH m (t₀ m) = 0` in a neighborhood of a fold point
`m* ∈ (0, 1)` where `t₀` attains a critical minimum (`HasDerivAt t₀ 0 m*`), then
**`besselJ0 (2 * √(m* * (1 - m*)) * t₀ m*) = 0`**! -/
theorem cusp_fold_besselJ0_zero {t₀ : ℝ → ℝ} {m : ℝ}
    (hm0 : 0 < m) (hm1 : m < 1)
    (hzero : (fun x => cuspH x (t₀ x)) =ᶠ[nhds m] fun _ => (0 : ℝ))
    (hfold : HasDerivAt t₀ 0 m) :
    besselJ0 (2 * Real.sqrt (m * (1 - m)) * t₀ m) = 0 := by
  -- Differentiate `x ↦ cuspH x (t₀ x)` at `x = m` via the 2D chain rule!
  have hH_m := hasDerivAt_cuspH_m m (t₀ m)
  -- Even cleaner: write `cuspH x (t₀ x) - cuspH x (t₀ m) + cuspH x (t₀ m)`?
  -- Or use `HasFDerivAt` / 1-line `HasDerivAt` of `(x, y) ↦ cuspH x y`!
  -- Wait: since `HasDerivAt t₀ 0 m`, `(t₀ x - t₀ m) / (x - m) → 0` AND
  -- `(cuspH x (t₀ x) - cuspH x (t₀ m)) / (x - m) → 0` because `|cuspIntegrand x u| ≤ C` locally!
  have hcont_int : Continuous (fun p : ℝ × ℝ => cuspIntegrand p.1 p.2) := by
    unfold cuspIntegrand
    have h1 : Continuous (fun p : ℝ × ℝ => 2 * p.1 * (1 - p.1) * Real.exp (-(1 - 2 * p.1) * p.2)) :=
      ((continuous_const.mul continuous_fst).mul (continuous_const.sub continuous_fst)).mul
        (Real.continuous_exp.comp (((continuous_const.sub (continuous_const.mul continuous_fst)).neg).mul
          continuous_snd))
    have h2 : Continuous (fun p : ℝ × ℝ => besselJ1Sq (4 * p.1 * (1 - p.1) * p.2 ^ 2)) :=
      continuous_besselJ1Sq.comp
        (((continuous_const.mul continuous_fst).mul (continuous_const.sub continuous_fst)).mul
          (continuous_snd.pow 2))
    exact h1.mul h2
  have hcomp : IsCompact (Set.Icc (m - 1) (m + 1) ×ˢ Set.Icc (t₀ m - 1) (t₀ m + 1)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont_int.continuousOn
  have hC_nn : 0 ≤ C := le_trans (norm_nonneg _) (hC (m, t₀ m)
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
  -- Prove `HasDerivAt (fun x => cuspH x (t₀ x) - cuspH x (t₀ m)) 0 m`!
  have hdiff_deriv : HasDerivAt (fun x => cuspH x (t₀ x) - cuspH x (t₀ m)) 0 m := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have ht0_o : (fun h : ℝ => t₀ (m + h) - t₀ m) =o[nhds 0] (fun h : ℝ => h) := by
      have := hasDerivAt_iff_isLittleO_nhds_zero.mp hfold
      simpa using this
    have hbound_ev : ∀ᶠ h in nhds (0 : ℝ),
        ‖cuspH (m + h) (t₀ (m + h)) - cuspH (m + h) (t₀ m)‖ ≤ C * ‖t₀ (m + h) - t₀ m‖ := by
      have h1 : ∀ᶠ h in nhds (0 : ℝ), |h| < 1 := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with h hh
        simpa [Metric.mem_ball, Real.dist_eq] using hh
      have h2 : ∀ᶠ h in nhds (0 : ℝ), |t₀ (m + h) - t₀ m| < 1 := by
        have hcont_t : ContinuousAt (fun h : ℝ => t₀ (m + h)) 0 := by
          have hadd : ContinuousAt (fun h : ℝ => m + h) 0 :=
            (continuous_const.add continuous_id).continuousAt
          have ht0_m0 : ContinuousAt t₀ (m + 0) := by simpa [add_zero] using hfold.continuousAt
          exact ht0_m0.comp hadd
        have hmem : ∀ᶠ h in nhds (0 : ℝ), t₀ (m + h) ∈ Metric.ball (t₀ m) 1 := by
          have hball : Metric.ball (t₀ m) 1 ∈ nhds (t₀ (m + 0)) := by
            simpa [add_zero] using Metric.ball_mem_nhds (t₀ m) one_pos
          exact hcont_t.preimage_mem_nhds hball
        filter_upwards [hmem] with h hh
        simpa [Metric.mem_ball, Real.dist_eq] using hh
      filter_upwards [h1, h2] with h hh1 hh2
      have hsub : cuspH (m + h) (t₀ (m + h)) - cuspH (m + h) (t₀ m) =
          -(∫ u in (t₀ m)..(t₀ (m + h)), cuspIntegrand (m + h) u) := by
        unfold cuspH
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          ((continuous_cuspIntegrand_u (m + h)).intervalIntegrable
            (μ := MeasureTheory.volume) 0 (t₀ m))
          ((continuous_cuspIntegrand_u (m + h)).intervalIntegrable
            (μ := MeasureTheory.volume) (t₀ m) (t₀ (m + h)))
        linarith
      rw [hsub, norm_neg]
      have hnorm : ‖∫ u in (t₀ m)..(t₀ (m + h)), cuspIntegrand (m + h) u‖ ≤
          C * |t₀ (m + h) - t₀ m| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu => by
          have hxIcc : m + h ∈ Set.Icc (m - 1) (m + 1) := by
            rw [abs_lt] at hh1; exact ⟨by linarith, by linarith⟩
          have huIcc : u ∈ Set.Icc (t₀ m - 1) (t₀ m + 1) := by
            rw [abs_lt] at hh2
            have hu' := Set.uIoc_subset_uIcc hu
            exact ⟨le_trans (le_min (by linarith) (by linarith)) hu'.1,
              le_trans hu'.2 (max_le (by linarith) (by linarith))⟩
          exact hC (m + h, u) ⟨hxIcc, huIcc⟩)
      simpa [Real.norm_eq_abs, abs_sub_comm] using hnorm
    have hO : (fun h : ℝ => cuspH (m + h) (t₀ (m + h)) - cuspH (m + h) (t₀ m)) =O[nhds 0]
        (fun h : ℝ => t₀ (m + h) - t₀ m) :=
      Asymptotics.IsBigO.of_bound C hbound_ev
    simpa using hO.trans_isLittleO ht0_o
  have hcomp_deriv : HasDerivAt (fun x => cuspH x (t₀ x))
      (Real.exp (-(1 - 2 * m) * t₀ m) * besselJ0Sq (4 * m * (1 - m) * t₀ m ^ 2)) m := by
    have hsum := hdiff_deriv.add hH_m
    have hfun : (fun x => cuspH x (t₀ x)) =ᶠ[nhds m]
        ((fun x => cuspH x (t₀ x) - cuspH x (t₀ m)) + fun x => cuspH x (t₀ m)) :=
      Filter.Eventually.of_forall fun x => by dsimp only [Pi.add_apply]; ring
    exact (hsum.congr_of_eventuallyEq hfun).congr_deriv (zero_add _)
  have hzero_deriv : HasDerivAt (fun x => cuspH x (t₀ x)) 0 m :=
    (hasDerivAt_const m (0 : ℝ)).congr_of_eventuallyEq hzero
  have heq := hcomp_deriv.unique hzero_deriv
  have hexp_ne : Real.exp (-(1 - 2 * m) * t₀ m) ≠ 0 := ne_of_gt (Real.exp_pos _)
  have hj0_zero : besselJ0Sq (4 * m * (1 - m) * t₀ m ^ 2) = 0 :=
    (mul_eq_zero.mp heq).resolve_left hexp_ne
  unfold besselJ0
  have hsq : (2 * Real.sqrt (m * (1 - m)) * t₀ m) ^ 2 = 4 * m * (1 - m) * t₀ m ^ 2 := by
    have hmm : 0 ≤ m * (1 - m) := by nlinarith
    rw [mul_pow, mul_pow, Real.sq_sqrt hmm]; ring
  rw [hsq, hj0_zero]

/-- **EXACT UNIVERSAL CUSP CONSTANT FORMULA:**
If `2 * √(m*(1 - m*)) * t₀ = j01` and `γ = (ln 2 / 2) * t₀`, then
`γ = (j01 * ln 2) / (4 * √(m*(1 - m*)))`! -/
theorem cusp_gamma_exact {m t₀ j01 γ : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hpin : 2 * Real.sqrt (m * (1 - m)) * t₀ = j01)
    (hγ : γ = (Real.log 2 / 2) * t₀) :
    γ = (j01 * Real.log 2) / (4 * Real.sqrt (m * (1 - m))) := by
  have hsq_pos : 0 < Real.sqrt (m * (1 - m)) := Real.sqrt_pos.mpr (by nlinarith)
  have hsq_ne : Real.sqrt (m * (1 - m)) ≠ 0 := ne_of_gt hsq_pos
  rw [hγ, ← hpin]
  field_simp [hsq_ne]
  ring

/-! ### Part IV: Exact Nonlinear Volterra Integral Equation (`cuspH_volterra`)

We prove directly from first principles that our closed-form Bessel solution `cuspH m t`
satisfies the exact nonlinear gravity-well Volterra integral equation
```
  cuspH m t - m = (∫ u in (0 : ℝ)..t, cuspH m (t - u) * cuspH m u) - ∫ u in (0 : ℝ)..t, cuspH m u
```
for every `m ∈ [0, 1]` and every `t : ℝ`!

Proof architecture (100% elementary, zero complex analysis, zero `sorry`):
1. Define the Catalan–Narayana exponential series `cuspCoeff m n` via
   `a_0 = m`, `a_{n+1} = -a_n + ∑_{j=0}^n a_j a_{n-j}`.
2. Using pure finite Cauchy convolution algebra on `ℕ`, prove `r * r = q` for
   `r_0 = 1, r_1 = 1 - 2m, r_{k+2} = -2 a_{k+1}` and deduce the exact 3-term recurrence
   `(n + 3) a_{n+2} + (2n + 3)(1 - 2m) a_{n+1} + n a_n = 0`.
3. Deduce `|a_n| ≤ 3^n` (for `m ∈ [0, 1]`), define the entire series `cuspVolterra m t`,
   and prove `v(t) = exp((1 - 2m) t) * (-cuspVolterra'(m, t))` satisfies the Bessel-1 ODE
   `t w'' + 3 w' + 4 m (1 - m) t w = 0`.
4. Prove `2 m (1 - m) * besselJ1Sq(4 m (1 - m) t^2)` satisfies the identical ODE with
   identical initial data at `t = 0`, and close `cuspH m t = cuspVolterra m t` via our
   10-line energy Lyapunov functional `E(t) = (w'(t))^2 + ω^2 (w(t))^2` (`E'(t) = -6 (w'(t))^2 / t`).
5. Prove the elementary Beta integral `∫_0^t ((t - u)^j / j!) (u^k / k!) du = t^{j+k+1}/(j+k+1)!`
   and pass to the uniform partial-sum limit to establish `cuspVolterra_eq_volterra_integral`
   and hence `cuspH_volterra`! -/

/-- Discrete Cauchy convolution on `ℕ → ℝ`. -/
def cauchy (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), f j * g (n - j)

/-- Formal degree-weighting operator `(Df)_n = n * f_n`. -/
def cauchyDeriv (f : ℕ → ℝ) (n : ℕ) : ℝ := (n : ℝ) * f n

lemma cauchy_comm (f g : ℕ → ℝ) (n : ℕ) : cauchy f g n = cauchy g f n := by
  unfold cauchy
  refine Finset.sum_nbij' (fun j => n - j) (fun j => n - j) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
  · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
  · intro j hj; simp only [Finset.mem_range] at hj; omega
  · intro j hj; simp only [Finset.mem_range] at hj; omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    rw [show n - (n - j) = j by omega, mul_comm]

lemma cauchy_assoc (f g h : ℕ → ℝ) (n : ℕ) :
    cauchy (cauchy f g) h n = cauchy f (cauchy g h) n := by
  unfold cauchy
  have hlhs :
      (∑ k ∈ Finset.range (n + 1), (∑ j ∈ Finset.range (k + 1), f j * g (k - j)) * h (n - k)) =
      ∑ p ∈ (Finset.range (n + 1)).sigma (fun k => Finset.range (k + 1)),
        f p.2 * g (p.1 - p.2) * h (n - p.1) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
  have hrhs :
      (∑ j ∈ Finset.range (n + 1), f j * ∑ l ∈ Finset.range (n - j + 1), g l * h (n - j - l)) =
      ∑ p ∈ (Finset.range (n + 1)).sigma (fun j => Finset.range (n - j + 1)),
        f p.1 * (g p.2 * h (n - p.1 - p.2)) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  rw [hlhs, hrhs]
  refine Finset.sum_nbij' (fun p => ⟨p.2, p.1 - p.2⟩) (fun q => ⟨q.1 + q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    exact Sigma.ext (by dsimp; omega) (by dsimp; exact heq_of_eq rfl)
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    exact Sigma.ext rfl (by dsimp; exact heq_of_eq (by omega))
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hsub : n - p.2 - (p.1 - p.2) = n - p.1 := by omega
    dsimp
    rw [hsub, mul_assoc]

lemma cauchyDeriv_cauchy (f g : ℕ → ℝ) (n : ℕ) :
    cauchyDeriv (cauchy f g) n = cauchy (cauchyDeriv f) g n + cauchy f (cauchyDeriv g) n := by
  unfold cauchyDeriv cauchy
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hcast : (n : ℝ) = (j : ℝ) + ((n - j : ℕ) : ℝ) := by
    exact_mod_cast (Nat.add_sub_of_le hle).symm
  rw [hcast]; ring

lemma cauchy_mul_const_left (c : ℝ) (f g : ℕ → ℝ) (n : ℕ) :
    cauchy (fun k => c * f k) g n = c * cauchy f g n := by
  unfold cauchy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma cauchy_sq_deriv_identity {r q : ℕ → ℝ} (hrq : ∀ n, cauchy r r n = q n) (n : ℕ) :
    cauchy (cauchyDeriv q) r n = 2 * cauchy (cauchyDeriv r) q n := by
  have hDq : cauchyDeriv q = fun k => 2 * cauchy (cauchyDeriv r) r k := by
    funext k
    have h1 : cauchyDeriv q k = cauchyDeriv (cauchy r r) k := by
      unfold cauchyDeriv; rw [hrq k]
    rw [h1, cauchyDeriv_cauchy, cauchy_comm r (cauchyDeriv r) k]
    ring
  rw [hDq, cauchy_mul_const_left, cauchy_assoc]
  have hrq_fun : cauchy r r = q := funext hrq
  rw [hrq_fun]

/-- Catalan–Narayana exponential-series coefficients of the continuous gravity-well solution. -/
def cuspCoeff (m : ℝ) : ℕ → ℝ
  | 0 => m
  | n + 1 =>
      -cuspCoeff m n +
        (Finset.range (n + 1)).attach.sum (fun j =>
          have _ : j.1 < n + 1 := Finset.mem_range.mp j.2
          have _ : n - j.1 < n + 1 := by omega
          cuspCoeff m j.1 * cuspCoeff m (n - j.1))

lemma cuspCoeff_zero (m : ℝ) : cuspCoeff m 0 = m := by
  rw [cuspCoeff]

lemma cuspCoeff_succ (m : ℝ) (n : ℕ) :
    cuspCoeff m (n + 1) =
      -cuspCoeff m n + ∑ j ∈ Finset.range (n + 1), cuspCoeff m j * cuspCoeff m (n - j) := by
  rw [cuspCoeff]
  congr 1
  exact Finset.sum_attach (Finset.range (n + 1)) (fun j => cuspCoeff m j * cuspCoeff m (n - j))

private def cuspR (m : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1 - 2 * m
  | k + 2 => -2 * cuspCoeff m (k + 1)

private def cuspQ (m : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2 * (1 - 2 * m)
  | 2 => 1
  | _ + 3 => 0

private def cuspE : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | _ + 2 => 0

private def cuspC (m : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => cuspCoeff m k

private lemma cuspR_eq_sub (m : ℝ) (k : ℕ) : cuspR m k = cuspE k - 2 * cuspC m k := by
  match k with
  | 0 => simp [cuspR, cuspE, cuspC]
  | 1 => simp [cuspR, cuspE, cuspC, cuspCoeff_zero]
  | k + 2 => simp [cuspR, cuspE, cuspC]

private lemma cauchy_cuspE_left (f : ℕ → ℝ) (k : ℕ) :
    cauchy cuspE f (k + 1) = f (k + 1) + f k := by
  unfold cauchy
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hzero : ∀ j ∈ Finset.range k, cuspE (j + 1 + 1) * f (k + 1 - (j + 1 + 1)) = 0 := by
    intro j _; simp [cuspE]
  rw [Finset.sum_eq_zero hzero]
  simp [cuspE]; ring

private lemma cauchy_cuspC_sq (m : ℝ) (k : ℕ) :
    cauchy (cuspC m) (cuspC m) (k + 2) =
      ∑ j ∈ Finset.range (k + 1), cuspCoeff m j * cuspCoeff m (k - j) := by
  unfold cauchy
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  simp only [cuspC, Nat.sub_self, zero_mul, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : k + 2 - (j + 1) = (k - j) + 1 := by omega
  rw [hsub]

private lemma cauchy_cuspR_sq (m : ℝ) (n : ℕ) :
    cauchy (cuspR m) (cuspR m) n = cuspQ m n := by
  have hexp : cauchy (cuspR m) (cuspR m) n =
      cauchy cuspE cuspE n - 4 * cauchy cuspE (cuspC m) n +
        4 * cauchy (cuspC m) (cuspC m) n := by
    have hsub : cauchy (cuspR m) (cuspR m) n =
        cauchy cuspE cuspE n - 2 * cauchy cuspE (cuspC m) n -
          2 * cauchy (cuspC m) cuspE n + 4 * cauchy (cuspC m) (cuspC m) n := by
      unfold cauchy
      simp only [cuspR_eq_sub, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsub, cauchy_comm (cuspC m) cuspE n]; ring
  rw [hexp]
  match n with
  | 0 => simp [cauchy, cuspE, cuspC, cuspQ]
  | 1 =>
      simp [cauchy, Finset.sum_range_succ, cuspE, cuspC, cuspQ, cuspCoeff_zero]
      ring
  | k + 2 =>
      rw [cauchy_cuspE_left (cuspC m) (k + 1), cauchy_cuspC_sq m k]
      have hrec : cuspC m (k + 2) + cuspC m (k + 1) =
          ∑ j ∈ Finset.range (k + 1), cuspCoeff m j * cuspCoeff m (k - j) := by
        simp only [cuspC, cuspCoeff_succ]; ring
      rw [hrec]
      have hEE : cauchy cuspE cuspE (k + 2) = cuspQ m (k + 2) := by
        rw [cauchy_cuspE_left cuspE (k + 1)]
        cases k with
        | zero => simp [cuspE, cuspQ]
        | succ k' => simp [cuspE, cuspQ]
      linarith

/-- **EXACT 3-TERM RECURRENCE FOR `cuspCoeff m n`:**
`(n + 3) a_{n+2} + (2 n + 3)(1 - 2 m) a_{n+1} + n a_n = 0` for EVERY `m : ℝ` and `n : ℕ`! -/
theorem cuspCoeff_recurrence (m : ℝ) (n : ℕ) :
    ((n + 3 : ℕ) : ℝ) * cuspCoeff m (n + 2) +
      ((2 * n + 3 : ℕ) : ℝ) * (1 - 2 * m) * cuspCoeff m (n + 1) +
      (n : ℝ) * cuspCoeff m n = 0 := by
  have hid := cauchy_sq_deriv_identity (cauchy_cuspR_sq m) (n + 3)
  have hlhs : cauchy (cauchyDeriv (cuspQ m)) (cuspR m) (n + 3) =
      2 * (1 - 2 * m) * cuspR m (n + 2) + 2 * cuspR m (n + 1) := by
    unfold cauchy
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
    have hzero : ∀ j ∈ Finset.range (n + 1),
        cauchyDeriv (cuspQ m) (j + 1 + 1 + 1) * cuspR m (n + 3 - (j + 1 + 1 + 1)) = 0 := by
      intro j _; simp [cauchyDeriv, cuspQ]
    rw [Finset.sum_eq_zero hzero]
    simp only [cauchyDeriv, cuspQ, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul,
      Nat.cast_ofNat, zero_add, add_zero]
    have h1 : n + 3 - 1 = n + 2 := by omega
    have h2 : n + 3 - 2 = n + 1 := by omega
    rw [h1, h2]; ring
  have hrhs : cauchy (cauchyDeriv (cuspR m)) (cuspQ m) (n + 3) =
      ((n + 3 : ℕ) : ℝ) * cuspR m (n + 3) +
        ((n + 2 : ℕ) : ℝ) * cuspR m (n + 2) * (2 * (1 - 2 * m)) +
        ((n + 1 : ℕ) : ℝ) * cuspR m (n + 1) := by
    rw [cauchy_comm]
    unfold cauchy
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
    have hzero : ∀ j ∈ Finset.range (n + 1),
        cuspQ m (j + 1 + 1 + 1) * cauchyDeriv (cuspR m) (n + 3 - (j + 1 + 1 + 1)) = 0 := by
      intro j _; simp [cuspQ]
    rw [Finset.sum_eq_zero hzero]
    simp only [cauchyDeriv, cuspQ, Nat.sub_zero, one_mul, zero_add]
    have h1 : n + 3 - 1 = n + 2 := by omega
    have h2 : n + 3 - 2 = n + 1 := by omega
    rw [h1, h2]; ring
  rw [hlhs, hrhs] at hid
  have hr_rec : ((n + 3 : ℕ) : ℝ) * cuspR m (n + 3) +
      ((2 * n + 3 : ℕ) : ℝ) * (1 - 2 * m) * cuspR m (n + 2) +
      (n : ℝ) * cuspR m (n + 1) = 0 := by
    push_cast at hid ⊢; linarith
  cases n with
  | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.zero_add, mul_zero] at hr_rec ⊢
      simp only [cuspR] at hr_rec
      push_cast at hr_rec ⊢; linarith
  | succ k =>
      simp only [cuspR] at hr_rec
      push_cast at hr_rec ⊢; linarith

/-- Elementary exponential bound `|cuspCoeff m n| ≤ 3 ^ n` for all `m ∈ [0, 1]` and `n : ℕ`. -/
lemma abs_cuspCoeff_le {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    ∀ n : ℕ, |cuspCoeff m n| ≤ (3 : ℝ) ^ n := by
  have hstep : ∀ n : ℕ, |cuspCoeff m n| ≤ (3 : ℝ) ^ n ∧ |cuspCoeff m (n + 1)| ≤ (3 : ℝ) ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
        refine ⟨by simp [cuspCoeff_zero, abs_of_nonneg hm0, hm1], ?_⟩
        simp only [cuspCoeff_succ, cuspCoeff_zero, Nat.zero_add, Finset.sum_range_one,
          Nat.sub_zero, pow_one]
        have h1 : -m + m * m = -(m * (1 - m)) := by ring
        rw [h1, abs_neg, abs_of_nonneg (mul_nonneg hm0 (by linarith))]
        nlinarith
    | succ k ih =>
        refine ⟨ih.2, ?_⟩
        have hrec := cuspCoeff_recurrence m k
        have hpos : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) := by positivity
        have heq : ((k + 3 : ℕ) : ℝ) * cuspCoeff m (k + 2) =
            -(((2 * k + 3 : ℕ) : ℝ) * (1 - 2 * m) * cuspCoeff m (k + 1) +
              (k : ℝ) * cuspCoeff m k) := by linarith
        have habs : ((k + 3 : ℕ) : ℝ) * |cuspCoeff m (k + 2)| ≤
            ((2 * k + 3 : ℕ) : ℝ) * |1 - 2 * m| * |cuspCoeff m (k + 1)| +
              (k : ℝ) * |cuspCoeff m k| := by
          have h1 : ((k + 3 : ℕ) : ℝ) * |cuspCoeff m (k + 2)| =
              |((k + 3 : ℕ) : ℝ) * cuspCoeff m (k + 2)| := by
            rw [abs_mul, abs_of_pos hpos]
          rw [h1, heq, abs_neg]
          calc |((2 * k + 3 : ℕ) : ℝ) * (1 - 2 * m) * cuspCoeff m (k + 1) +
                  (k : ℝ) * cuspCoeff m k|
              ≤ |((2 * k + 3 : ℕ) : ℝ) * (1 - 2 * m) * cuspCoeff m (k + 1)| +
                  |(k : ℝ) * cuspCoeff m k| := abs_add_le _ _
            _ = ((2 * k + 3 : ℕ) : ℝ) * |1 - 2 * m| * |cuspCoeff m (k + 1)| +
                  (k : ℝ) * |cuspCoeff m k| := by
                rw [abs_mul, abs_mul, abs_mul,
                  abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * k + 3 : ℕ) : ℝ)),
                  abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ))]
        have hd_le : |1 - 2 * m| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hterm1 : ((2 * k + 3 : ℕ) : ℝ) * |1 - 2 * m| * |cuspCoeff m (k + 1)| ≤
            ((2 * k + 3 : ℕ) : ℝ) * (3 : ℝ) ^ (k + 1) := by
          have hmul : |1 - 2 * m| * |cuspCoeff m (k + 1)| ≤ 1 * (3 : ℝ) ^ (k + 1) :=
            mul_le_mul hd_le ih.2 (abs_nonneg _) zero_le_one
          have hnn : (0 : ℝ) ≤ ((2 * k + 3 : ℕ) : ℝ) := by positivity
          nlinarith
        have hterm2 : (k : ℝ) * |cuspCoeff m k| ≤ (k : ℝ) * (3 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left ih.1 (by positivity)
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
        have hbound : ((2 * k + 3 : ℕ) : ℝ) * (3 : ℝ) ^ (k + 1) + (k : ℝ) * (3 : ℝ) ^ k ≤
            ((k + 3 : ℕ) : ℝ) * (3 : ℝ) ^ (k + 2) := by
          push_cast
          have hp1 : (3 : ℝ) ^ (k + 1) = 3 * (3 : ℝ) ^ k := by rw [pow_succ]; ring
          have hp2 : (3 : ℝ) ^ (k + 2) = 9 * (3 : ℝ) ^ k := by rw [pow_succ, pow_succ]; ring
          rw [hp1, hp2]
          nlinarith
        nlinarith
  exact fun n => (hstep n).1

/-- Shifted exponential power series `cuspVolterraDeriv k m t = ∑' n, a_{n+k} t^n / n!`. -/
noncomputable def cuspVolterraDeriv (k : ℕ) (m t : ℝ) : ℝ :=
  ∑' n : ℕ, cuspCoeff m (n + k) * t ^ n / (n.factorial : ℝ)

/-- Entire power-series solution `cuspVolterra m t = ∑' n, cuspCoeff m n * t^n / n!`. -/
noncomputable def cuspVolterra (m t : ℝ) : ℝ := cuspVolterraDeriv 0 m t

lemma summable_cuspVolterraTerm {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (k : ℕ) (t : ℝ) :
    Summable (fun n : ℕ => cuspCoeff m (n + k) * t ^ n / (n.factorial : ℝ)) := by
  refine Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial (3 * |t|)).mul_left ((3 : ℝ) ^ k)) fun n => ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
    abs_of_pos (by exact_mod_cast Nat.factorial_pos n : (0 : ℝ) < (n.factorial : ℝ))]
  have ha := abs_cuspCoeff_le hm0 hm1 (n + k)
  have h1 : |cuspCoeff m (n + k)| * |t| ^ n ≤ (3 : ℝ) ^ (n + k) * |t| ^ n :=
    mul_le_mul_of_nonneg_right ha (pow_nonneg (abs_nonneg t) n)
  have h2 : (3 : ℝ) ^ (n + k) * |t| ^ n = (3 : ℝ) ^ k * (3 * |t|) ^ n := by
    rw [pow_add, mul_pow]; ring
  rw [h2] at h1
  calc |cuspCoeff m (n + k)| * |t| ^ n / (n.factorial : ℝ)
      ≤ (3 : ℝ) ^ k * (3 * |t|) ^ n / (n.factorial : ℝ) :=
        div_le_div_of_nonneg_right h1 (by positivity)
    _ = (3 : ℝ) ^ k * ((3 * |t|) ^ n / (n.factorial : ℝ)) := by ring

lemma cuspVolterraDeriv_zero (k : ℕ) (m : ℝ) : cuspVolterraDeriv k m 0 = cuspCoeff m k := by
  unfold cuspVolterraDeriv
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

lemma hasDerivAt_cuspVolterraDeriv {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (k : ℕ) (t : ℝ) :
    HasDerivAt (cuspVolterraDeriv k m) (cuspVolterraDeriv (k + 1) m t) t := by
  set R : ℝ := |t| + 1
  have hR_pos : 0 < R := by dsimp [R]; linarith [abs_nonneg t]
  let g : ℕ → ℝ → ℝ := fun n x => cuspCoeff m (n + k) * x ^ n / (n.factorial : ℝ)
  let g' : ℕ → ℝ → ℝ := fun n x =>
    match n with
    | 0 => 0
    | j + 1 => cuspCoeff m (j + 1 + k) * x ^ j / (j.factorial : ℝ)
  let u : ℕ → ℝ := fun n =>
    match n with
    | 0 => 0
    | j + 1 => (3 : ℝ) ^ (k + 1) * ((3 * R) ^ j / (j.factorial : ℝ))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (Real.summable_pow_div_factorial (3 * R)).mul_left _
  have hderiv : ∀ n : ℕ, ∀ y ∈ Set.Ioo (-R) R, HasDerivAt (g n) (g' n y) y := by
    intro n y _
    cases n with
    | zero =>
        have : g 0 = fun _ => cuspCoeff m k := funext fun x => by simp [g]
        rw [this]; exact hasDerivAt_const y _
    | succ j =>
        dsimp [g, g']
        have hd := ((hasDerivAt_pow_id (j + 1) y).const_mul (cuspCoeff m (j + 1 + k))).div_const
          (((j + 1).factorial : ℝ))
        refine hd.congr_deriv ?_
        have hfac : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ j
        have hne1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hne2 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
        rw [Nat.add_sub_cancel, hfac]
        field_simp [hne1, hne2]
  have hbound : ∀ n : ℕ, ∀ y ∈ Set.Ioo (-R) R, ‖g' n y‖ ≤ u n := by
    intro n y hy
    cases n with
    | zero => simp [g', u]
    | succ j =>
        dsimp [g', u]
        rw [abs_div, abs_mul, abs_pow,
          abs_of_pos (by exact_mod_cast Nat.factorial_pos j : (0 : ℝ) < (j.factorial : ℝ))]
        have hyR : |y| ≤ R := abs_le.mpr ⟨le_of_lt hy.1, le_of_lt hy.2⟩
        have ha := abs_cuspCoeff_le hm0 hm1 (j + 1 + k)
        have hpow : |y| ^ j ≤ R ^ j := pow_le_pow_left₀ (abs_nonneg y) hyR j
        have hmul : |cuspCoeff m (j + 1 + k)| * |y| ^ j ≤ (3 : ℝ) ^ (j + 1 + k) * R ^ j :=
          mul_le_mul ha hpow (pow_nonneg (abs_nonneg y) j) (by positivity)
        have hrew : (3 : ℝ) ^ (j + 1 + k) * R ^ j = (3 : ℝ) ^ (k + 1) * (3 * R) ^ j := by
          have : j + 1 + k = (k + 1) + j := by omega
          rw [this, pow_add, mul_pow]; ring
        rw [hrew] at hmul
        calc |cuspCoeff m (j + 1 + k)| * |y| ^ j / (j.factorial : ℝ)
            ≤ (3 : ℝ) ^ (k + 1) * (3 * R) ^ j / (j.factorial : ℝ) :=
              div_le_div_of_nonneg_right hmul (by positivity)
          _ = (3 : ℝ) ^ (k + 1) * ((3 * R) ^ j / (j.factorial : ℝ)) := by ring
  have htsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo (-R) R).isPreconnected
    hderiv hbound (show (0 : ℝ) ∈ Set.Ioo (-R) R from ⟨by linarith, hR_pos⟩)
    (summable_cuspVolterraTerm hm0 hm1 k 0)
    (show t ∈ Set.Ioo (-R) R from abs_lt.mp (by dsimp [R]; linarith))
  refine htsum.congr_deriv ?_
  have hsum_g' : Summable (fun n => g' n t) := by
    rw [← summable_nat_add_iff 1]
    have heq : (fun j : ℕ => g' (j + 1) t) =
        fun j => cuspCoeff m (j + (k + 1)) * t ^ j / (j.factorial : ℝ) := by
      funext j; dsimp [g']; rw [show j + 1 + k = j + (k + 1) by omega]
    rw [heq]; exact summable_cuspVolterraTerm hm0 hm1 (k + 1) t
  rw [hsum_g'.tsum_eq_zero_add]
  dsimp [g', cuspVolterraDeriv]
  rw [zero_add]
  refine tsum_congr fun j => ?_
  rw [show j + 1 + k = j + (k + 1) by omega]

private lemma mul_tsum_cuspCoeff {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (k : ℕ) (t : ℝ) :
    t * cuspVolterraDeriv (k + 1) m t =
      ∑' n : ℕ, (n : ℝ) * cuspCoeff m (n + k) * t ^ n / (n.factorial : ℝ) := by
  have hsum : Summable (fun n : ℕ => (n : ℝ) * cuspCoeff m (n + k) * t ^ n / (n.factorial : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    have heq : (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * cuspCoeff m (j + 1 + k) * t ^ (j + 1) /
        ((j + 1).factorial : ℝ)) =
        fun j => t * (cuspCoeff m (j + (k + 1)) * t ^ j / (j.factorial : ℝ)) := by
      funext j
      have hfac : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ j
      have hne1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
      rw [show j + 1 + k = j + (k + 1) by omega, pow_succ, hfac]
      field_simp [hne1, hne2]
    rw [heq]
    exact (summable_cuspVolterraTerm hm0 hm1 (k + 1) t).mul_left t
  rw [hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_div, zero_add]
  unfold cuspVolterraDeriv
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  have hfac : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ j
  have hne1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne2 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  rw [show j + 1 + k = j + (k + 1) by omega, pow_succ, hfac]
  field_simp [hne1, hne2]

/-- Exact 2nd-order ODE satisfied by `cuspVolterraDeriv 1 m`. -/
lemma cuspVolterraDeriv1_ode {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (t : ℝ) :
    t * cuspVolterraDeriv 3 m t + (3 + 2 * (1 - 2 * m) * t) * cuspVolterraDeriv 2 m t +
      (3 * (1 - 2 * m) + t) * cuspVolterraDeriv 1 m t = 0 := by
  have h1 := mul_tsum_cuspCoeff hm0 hm1 2 t
  have h2 := mul_tsum_cuspCoeff hm0 hm1 1 t
  have h3 := mul_tsum_cuspCoeff hm0 hm1 0 t
  have hs0 : Summable (fun n : ℕ => (n : ℝ) * cuspCoeff m (n + 2) * t ^ n / (n.factorial : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    have heq : (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * cuspCoeff m (j + 1 + 2) * t ^ (j + 1) /
        ((j + 1).factorial : ℝ)) =
        fun j => t * (cuspCoeff m (j + 3) * t ^ j / (j.factorial : ℝ)) := by
      funext j
      have hfac : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ j
      have hne1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
      rw [show j + 1 + 2 = j + 3 by omega, pow_succ, hfac]
      field_simp [hne1, hne2]
    rw [heq]; exact (summable_cuspVolterraTerm hm0 hm1 3 t).mul_left t
  have hs1 : Summable (fun n : ℕ => 3 * (cuspCoeff m (n + 2) * t ^ n / (n.factorial : ℝ))) :=
    (summable_cuspVolterraTerm hm0 hm1 2 t).mul_left 3
  have hs2 : Summable (fun n : ℕ => 2 * (1 - 2 * m) *
      ((n : ℝ) * cuspCoeff m (n + 1) * t ^ n / (n.factorial : ℝ))) := by
    rw [← summable_nat_add_iff 1]
    have heq : (fun j : ℕ => 2 * (1 - 2 * m) *
        (((j + 1 : ℕ) : ℝ) * cuspCoeff m (j + 1 + 1) * t ^ (j + 1) / ((j + 1).factorial : ℝ))) =
        fun j => (2 * (1 - 2 * m) * t) * (cuspCoeff m (j + 2) * t ^ j / (j.factorial : ℝ)) := by
      funext j
      have hfac : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ j
      have hne1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
      rw [show j + 1 + 1 = j + 2 by omega, pow_succ, hfac]
      field_simp [hne1, hne2]
    rw [heq]; exact (summable_cuspVolterraTerm hm0 hm1 2 t).mul_left _
  have hs3 : Summable (fun n : ℕ => 3 * (1 - 2 * m) *
      (cuspCoeff m (n + 1) * t ^ n / (n.factorial : ℝ))) :=
    (summable_cuspVolterraTerm hm0 hm1 1 t).mul_left _
  have hs4 : Summable (fun n : ℕ => (n : ℝ) * cuspCoeff m (n + 0) * t ^ n / (n.factorial : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    have heq : (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * cuspCoeff m (j + 1 + 0) * t ^ (j + 1) /
        ((j + 1).factorial : ℝ)) =
        fun j => t * (cuspCoeff m (j + 1) * t ^ j / (j.factorial : ℝ)) := by
      funext j
      have hfac : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ j
      have hne1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
      rw [show j + 1 + 0 = j + 1 by omega, pow_succ, hfac]
      field_simp [hne1, hne2]
    rw [heq]; exact (summable_cuspVolterraTerm hm0 hm1 1 t).mul_left t
  have hsplit : t * cuspVolterraDeriv 3 m t + (3 + 2 * (1 - 2 * m) * t) * cuspVolterraDeriv 2 m t +
      (3 * (1 - 2 * m) + t) * cuspVolterraDeriv 1 m t =
      t * cuspVolterraDeriv 3 m t + 3 * cuspVolterraDeriv 2 m t +
        2 * (1 - 2 * m) * (t * cuspVolterraDeriv 2 m t) +
        3 * (1 - 2 * m) * cuspVolterraDeriv 1 m t + t * cuspVolterraDeriv 1 m t := by ring
  rw [hsplit, h1, h2, h3]
  have hmul1 : 3 * cuspVolterraDeriv 2 m t =
      ∑' n : ℕ, 3 * (cuspCoeff m (n + 2) * t ^ n / (n.factorial : ℝ)) := by
    unfold cuspVolterraDeriv; rw [← tsum_mul_left]
  have hmul2 : 2 * (1 - 2 * m) *
      (∑' n : ℕ, (n : ℝ) * cuspCoeff m (n + 1) * t ^ n / (n.factorial : ℝ)) =
      ∑' n : ℕ, 2 * (1 - 2 * m) * ((n : ℝ) * cuspCoeff m (n + 1) * t ^ n / (n.factorial : ℝ)) := by
    rw [← tsum_mul_left]
  have hmul3 : 3 * (1 - 2 * m) * cuspVolterraDeriv 1 m t =
      ∑' n : ℕ, 3 * (1 - 2 * m) * (cuspCoeff m (n + 1) * t ^ n / (n.factorial : ℝ)) := by
    unfold cuspVolterraDeriv; rw [← tsum_mul_left]
  rw [hmul1, hmul2, hmul3, ← hs0.tsum_add hs1, ← (hs0.add hs1).tsum_add hs2,
    ← ((hs0.add hs1).add hs2).tsum_add hs3, ← (((hs0.add hs1).add hs2).add hs3).tsum_add hs4]
  have hzero : ∀ n : ℕ,
      (n : ℝ) * cuspCoeff m (n + 2) * t ^ n / (n.factorial : ℝ) +
        3 * (cuspCoeff m (n + 2) * t ^ n / (n.factorial : ℝ)) +
        2 * (1 - 2 * m) * ((n : ℝ) * cuspCoeff m (n + 1) * t ^ n / (n.factorial : ℝ)) +
        3 * (1 - 2 * m) * (cuspCoeff m (n + 1) * t ^ n / (n.factorial : ℝ)) +
        (n : ℝ) * cuspCoeff m (n + 0) * t ^ n / (n.factorial : ℝ) = 0 := by
    intro n
    have hrec := cuspCoeff_recurrence m n
    push_cast at hrec
    have hfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have : (n : ℝ) * cuspCoeff m (n + 2) * t ^ n / (n.factorial : ℝ) +
        3 * (cuspCoeff m (n + 2) * t ^ n / (n.factorial : ℝ)) +
        2 * (1 - 2 * m) * ((n : ℝ) * cuspCoeff m (n + 1) * t ^ n / (n.factorial : ℝ)) +
        3 * (1 - 2 * m) * (cuspCoeff m (n + 1) * t ^ n / (n.factorial : ℝ)) +
        (n : ℝ) * cuspCoeff m (n + 0) * t ^ n / (n.factorial : ℝ) =
        (((n : ℝ) + 3) * cuspCoeff m (n + 2) +
          (2 * (n : ℝ) + 3) * (1 - 2 * m) * cuspCoeff m (n + 1) +
          (n : ℝ) * cuspCoeff m n) * (t ^ n / (n.factorial : ℝ)) := by
      simp only [Nat.add_zero]; ring
    rw [this, hrec, zero_mul]
  simp only [hzero, tsum_zero]

/-- **10-Line Energy Uniqueness Lemma for `t w'' + 3 w' + ω_sq * t * w = 0`:**
With `E(t) = (w'(t))^2 + ω_sq * (w(t))^2 ≥ 0`, we have `E'(t) = -(6 / t) * (w'(t))^2`, so
`E(0) = 0` forces `E(t) ≤ 0` and hence `w(t) = 0` for EVERY `t : ℝ`! -/
lemma ode_uniqueness_energy {ω_sq : ℝ} (hω : 0 ≤ ω_sq)
    {w w' w'' : ℝ → ℝ}
    (hw : ∀ t : ℝ, HasDerivAt w (w' t) t)
    (hw'_cont : Continuous w')
    (hw' : ∀ t : ℝ, t ≠ 0 → HasDerivAt w' (w'' t) t)
    (hode : ∀ t : ℝ, t ≠ 0 → t * w'' t + 3 * w' t + ω_sq * t * w t = 0)
    (h0 : w 0 = 0) (h0' : w' 0 = 0) :
    ∀ t : ℝ, w t = 0 := by
  let E : ℝ → ℝ := fun t => (w' t) ^ 2 + ω_sq * (w t) ^ 2
  have hE0 : E 0 = 0 := by simp [E, h0, h0']
  have hE_cont : Continuous E :=
    (hw'_cont.pow 2).add (continuous_const.mul ((continuous_iff_continuousAt.mpr fun t =>
      (hw t).continuousAt).pow 2))
  have hE_deriv : ∀ t : ℝ, t ≠ 0 → HasDerivAt E (-(6 / t) * (w' t) ^ 2) t := by
    intro t ht
    have hd1 : HasDerivAt (fun x => (w' x) ^ 2) (2 * w' t * w'' t) t := by
      have hmul : HasDerivAt (fun x => w' x * w' x) (2 * w' t * w'' t) t :=
        ((hw' t ht).mul (hw' t ht)).congr_deriv (by ring)
      have heq : (fun x => w' x * w' x) = fun x => (w' x) ^ 2 := funext fun x => (sq (w' x)).symm
      rwa [heq] at hmul
    have hd2 : HasDerivAt (fun x => ω_sq * (w x) ^ 2) (2 * ω_sq * w t * w' t) t := by
      have hmul : HasDerivAt (fun x => ω_sq * (w x * w x)) (2 * ω_sq * w t * w' t) t :=
        (((hw t).mul (hw t)).const_mul ω_sq).congr_deriv (by ring)
      have heq : (fun x => ω_sq * (w x * w x)) = fun x => ω_sq * (w x) ^ 2 :=
        funext fun x => by ring
      rwa [heq] at hmul
    refine (hd1.add hd2).congr_deriv ?_
    have ho := hode t ht
    have hmul : t * (2 * w' t * w'' t + 2 * ω_sq * w t * w' t) = t * (-(6 / t) * (w' t) ^ 2) := by
      have h1 : t * (-(6 / t) * (w' t) ^ 2) = -6 * (w' t) ^ 2 := by field_simp [ht]
      rw [h1]
      linear_combination 2 * w' t * ho
    exact mul_left_cancel₀ ht hmul
  have hw'_zero : ∀ t : ℝ, w' t = 0 := by
    intro t
    have hE_le : E t ≤ 0 := by
      have htend_div : Filter.Tendsto (fun n : ℕ => t / ((n + 2 : ℕ) : ℝ))
          Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [div_eq_mul_inv, Nat.cast_add, Nat.cast_ofNat] using h1.const_mul t
      have hE_lim : Filter.Tendsto (fun n : ℕ => E (t / ((n + 2 : ℕ) : ℝ)))
          Filter.atTop (nhds 0) := by
        have hcomp := hE_cont.continuousAt.tendsto.comp htend_div
        rw [hE0] at hcomp
        exact hcomp
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · have hle_seq : ∀ n : ℕ, E t ≤ E (t / ((n + 2 : ℕ) : ℝ)) := by
          intro n
          set ε : ℝ := t / ((n + 2 : ℕ) : ℝ)
          have hn2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
          have hε_neg : ε < 0 := div_neg_of_neg_of_pos hlt (by linarith)
          have ht_le_ε : t ≤ ε := by
            dsimp [ε]
            rw [le_div_iff₀ (by linarith)]
            nlinarith
          have hderiv_on : ∀ x ∈ Set.uIcc t ε, HasDerivAt E (-(6 / x) * (w' x) ^ 2) x := by
            intro x hx
            rw [Set.uIcc_of_le ht_le_ε] at hx
            exact hE_deriv x (ne_of_lt (lt_of_le_of_lt hx.2 hε_neg))
          have hcont_on : ContinuousOn (fun x : ℝ => -(6 / x) * (w' x) ^ 2) (Set.uIcc t ε) := by
            have h1 : ContinuousOn (fun x : ℝ => -(6 / x)) (Set.uIcc t ε) :=
              (continuousOn_const.div continuousOn_id fun x hx => by
                rw [Set.uIcc_of_le ht_le_ε] at hx
                exact ne_of_lt (lt_of_le_of_lt hx.2 hε_neg)).neg
            exact h1.mul (hw'_cont.pow 2).continuousOn
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_on
            hcont_on.intervalIntegrable
          have hnn : 0 ≤ ∫ x in t..ε, -(6 / x) * (w' x) ^ 2 :=
            intervalIntegral.integral_nonneg ht_le_ε fun x hx => by
              have hx_neg : x < 0 := lt_of_le_of_lt hx.2 hε_neg
              have hdiv_neg : 6 / x < 0 := div_neg_of_pos_of_neg (by norm_num) hx_neg
              exact mul_nonneg (by linarith) (sq_nonneg _)
          linarith
        exact le_of_tendsto_of_tendsto tendsto_const_nhds hE_lim (Filter.Eventually.of_forall hle_seq)
      · simp [hE0]
      · have hle_seq : ∀ n : ℕ, E t ≤ E (t / ((n + 2 : ℕ) : ℝ)) := by
          intro n
          set ε : ℝ := t / ((n + 2 : ℕ) : ℝ)
          have hn2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
          have hε_pos : 0 < ε := div_pos hgt (by linarith)
          have hε_le_t : ε ≤ t := by
            dsimp [ε]
            rw [div_le_iff₀ (by linarith)]
            nlinarith
          have hderiv_on : ∀ x ∈ Set.uIcc ε t, HasDerivAt E (-(6 / x) * (w' x) ^ 2) x := by
            intro x hx
            rw [Set.uIcc_of_le hε_le_t] at hx
            exact hE_deriv x (ne_of_gt (lt_of_lt_of_le hε_pos hx.1))
          have hcont_on : ContinuousOn (fun x : ℝ => -(6 / x) * (w' x) ^ 2) (Set.uIcc ε t) := by
            have h1 : ContinuousOn (fun x : ℝ => -(6 / x)) (Set.uIcc ε t) :=
              (continuousOn_const.div continuousOn_id fun x hx => by
                rw [Set.uIcc_of_le hε_le_t] at hx
                exact ne_of_gt (lt_of_lt_of_le hε_pos hx.1)).neg
            exact h1.mul (hw'_cont.pow 2).continuousOn
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_on
            hcont_on.intervalIntegrable
          have hnp : (∫ x in ε..t, -(6 / x) * (w' x) ^ 2) ≤ 0 := by
            have hnn : 0 ≤ ∫ x in ε..t, (6 / x) * (w' x) ^ 2 :=
              intervalIntegral.integral_nonneg hε_le_t fun x hx => by
                have hx_pos : 0 < x := lt_of_lt_of_le hε_pos hx.1
                exact mul_nonneg (div_nonneg (by norm_num) (le_of_lt hx_pos)) (sq_nonneg _)
            have hneg : (∫ x in ε..t, -(6 / x) * (w' x) ^ 2) =
                -(∫ x in ε..t, (6 / x) * (w' x) ^ 2) := by
              rw [← intervalIntegral.integral_neg]
              exact intervalIntegral.integral_congr fun x _ => by ring
            linarith
          linarith
        exact le_of_tendsto_of_tendsto tendsto_const_nhds hE_lim (Filter.Eventually.of_forall hle_seq)
    have hsq : (w' t) ^ 2 ≤ 0 := by
      have : 0 ≤ ω_sq * (w t) ^ 2 := mul_nonneg hω (sq_nonneg _)
      dsimp [E] at hE_le; linarith
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  intro t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun x _ => hw x) (hw'_cont.intervalIntegrable 0 t)
  have hint0 : (∫ x in (0 : ℝ)..t, w' x) = 0 := by
    simp [hw'_zero]
  linarith [h0]

private lemma besselJ1Sq_zero_val : besselJ1Sq 0 = 1 / 2 := by
  unfold besselJ1Sq
  rw [tsum_eq_single 0]
  · simp [besselJ1Term]
  · intro k hk; simp [besselJ1Term, zero_pow hk]

private noncomputable def besselH (ω_sq u : ℝ) : ℝ :=
  besselJ1Sq (ω_sq * u ^ 2)

private noncomputable def besselH' (ω_sq u : ℝ) : ℝ :=
  if u = 0 then 0 else (besselJ0Sq (ω_sq * u ^ 2) - 2 * besselJ1Sq (ω_sq * u ^ 2)) / u

private lemma hasDerivAt_besselH (ω_sq u : ℝ) :
    HasDerivAt (besselH ω_sq) (besselH' ω_sq u) u := by
  have harg : HasDerivAt (fun x : ℝ => ω_sq * x ^ 2) (2 * ω_sq * u) u :=
    ((hasDerivAt_pow_id 2 u).const_mul ω_sq).congr_deriv (by ring)
  have hd_raw : HasDerivAt (besselH ω_sq)
      (deriv besselJ1Sq (ω_sq * u ^ 2) * (2 * ω_sq * u)) u :=
    (differentiableAt_besselJ1Sq (ω_sq * u ^ 2)).hasDerivAt.comp u harg
  by_cases hu : u = 0
  · subst hu
    exact hd_raw.congr_deriv (by simp [besselH'])
  · have hP1 : HasDerivAt (fun x : ℝ => x ^ 2 * besselH ω_sq x)
        (2 * u * besselH ω_sq u +
          u ^ 2 * (deriv besselJ1Sq (ω_sq * u ^ 2) * (2 * ω_sq * u))) u :=
      ((hasDerivAt_pow_id 2 u).mul hd_raw).congr_deriv (by ring)
    have hP2 : HasDerivAt (fun x : ℝ => x ^ 2 * besselH ω_sq x)
        (u * besselJ0Sq (ω_sq * u ^ 2)) u := by
      by_cases hω0 : ω_sq = 0
      · subst hω0
        have hfun : (fun x : ℝ => x ^ 2 * besselH 0 x) = fun x => (1 / 2 : ℝ) * x ^ 2 := by
          funext x; simp [besselH, besselJ1Sq_zero_val]; ring
        rw [hfun]
        exact ((hasDerivAt_pow_id 2 u).const_mul (1 / 2 : ℝ)).congr_deriv (by
          simp [besselJ0Sq_zero])
      · have hmul_j1 : HasDerivAt (fun x : ℝ => (ω_sq * x ^ 2) * besselJ1Sq (ω_sq * x ^ 2))
            (((1 / 2 : ℝ) * besselJ0Sq (ω_sq * u ^ 2)) * (2 * ω_sq * u)) u :=
          (hasDerivAt_mul_besselJ1Sq _).comp u harg
        have hfun : (fun x : ℝ => x ^ 2 * besselH ω_sq x) =
            fun x => (1 / ω_sq) * ((ω_sq * x ^ 2) * besselJ1Sq (ω_sq * x ^ 2)) := by
          funext x; unfold besselH; field_simp [hω0]
        rw [hfun]
        exact (hmul_j1.const_mul (1 / ω_sq)).congr_deriv (by field_simp [hω0])
    have heq := hP1.unique hP2
    refine hd_raw.congr_deriv ?_
    simp only [besselH', if_neg hu]
    unfold besselH at heq
    have heq' : 2 * besselJ1Sq (ω_sq * u ^ 2) +
        u * (deriv besselJ1Sq (ω_sq * u ^ 2) * (2 * ω_sq * u)) =
        besselJ0Sq (ω_sq * u ^ 2) :=
      mul_left_cancel₀ hu (by linarith)
    field_simp [hu]
    linarith

private lemma continuous_besselH' (ω_sq : ℝ) : Continuous (besselH' ω_sq) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u = 0
  · subst hu
    let g : ℝ → ℝ := fun x => besselJ0Sq (ω_sq * x ^ 2) - 2 * besselH ω_sq x
    have hg0 : g 0 = 0 := by simp [g, besselH, besselJ0Sq_zero, besselJ1Sq_zero_val]
    have hg_deriv : HasDerivAt g 0 0 := by
      have harg : HasDerivAt (fun x : ℝ => ω_sq * x ^ 2) 0 0 :=
        ((hasDerivAt_pow_id 2 0).const_mul ω_sq).congr_deriv (by ring)
      have h1 : HasDerivAt (fun x : ℝ => besselJ0Sq (ω_sq * x ^ 2))
          ((-(1 / 2 : ℝ) * besselJ1Sq (ω_sq * 0 ^ 2)) * 0) 0 :=
        (hasDerivAt_besselJ0Sq _).comp 0 harg
      have h2 := (hasDerivAt_besselH ω_sq 0).const_mul 2
      exact (h1.sub h2).congr_deriv (by simp [besselH'])
    have hslope : Filter.Tendsto (fun x : ℝ => (g x - g 0) / x) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have ht := hasDerivAt_iff_tendsto_slope_zero.mp hg_deriv
      simpa [zero_add, smul_eq_mul, inv_mul_eq_div] using ht
    have hslope' : Filter.Tendsto (besselH' ω_sq) (nhdsWithin 0 {0}ᶜ) (nhds (besselH' ω_sq 0)) := by
      have heq : Set.EqOn (fun x => (g x - g 0) / x) (besselH' ω_sq) {0}ᶜ := by
        intro x hx
        have hx' : x ≠ 0 := hx
        dsimp only
        rw [hg0, sub_zero]
        simp [g, besselH, besselH', hx']
      simpa [besselH'] using hslope.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin heq)
    exact continuousAt_iff_continuous_left'_right'.mpr
      ⟨hslope'.mono_left (nhdsWithin_mono 0 fun x hx => ne_of_lt hx),
       hslope'.mono_left (nhdsWithin_mono 0 fun x hx => ne_of_gt hx)⟩
  · have hev : besselH' ω_sq =ᶠ[nhds u]
        fun x => (besselJ0Sq (ω_sq * x ^ 2) - 2 * besselH ω_sq x) / x := by
      filter_upwards [isOpen_ne.mem_nhds hu] with x hx
      simp [besselH', besselH, hx]
    have hc : ContinuousAt (fun x : ℝ => (besselJ0Sq (ω_sq * x ^ 2) - 2 * besselH ω_sq x) / x) u := by
      have h1 : Continuous (fun x : ℝ => besselJ0Sq (ω_sq * x ^ 2)) :=
        continuous_besselJ0Sq.comp (continuous_const.mul (continuous_pow 2))
      have h2 : Continuous (besselH ω_sq) :=
        continuous_besselJ1Sq.comp (continuous_const.mul (continuous_pow 2))
      exact ((h1.sub (continuous_const.mul h2)).continuousAt).div continuousAt_id hu
    exact hc.congr hev.symm

private lemma hasDerivAt_besselH' (ω_sq u : ℝ) (hu : u ≠ 0) :
    HasDerivAt (besselH' ω_sq) (-(ω_sq * besselH ω_sq u + 3 * besselH' ω_sq u / u)) u := by
  have hev : besselH' ω_sq =ᶠ[nhds u]
      fun x => (besselJ0Sq (ω_sq * x ^ 2) - 2 * besselH ω_sq x) / x := by
    filter_upwards [isOpen_ne.mem_nhds hu] with x hx
    simp [besselH', besselH, hx]
  have harg : HasDerivAt (fun x : ℝ => ω_sq * x ^ 2) (2 * ω_sq * u) u :=
    ((hasDerivAt_pow_id 2 u).const_mul ω_sq).congr_deriv (by ring)
  have hj0 : HasDerivAt (fun x : ℝ => besselJ0Sq (ω_sq * x ^ 2))
      ((-(1 / 2 : ℝ) * besselJ1Sq (ω_sq * u ^ 2)) * (2 * ω_sq * u)) u :=
    (hasDerivAt_besselJ0Sq _).comp u harg
  have hnum : HasDerivAt (fun x : ℝ => besselJ0Sq (ω_sq * x ^ 2) - 2 * besselH ω_sq x)
      ((-(1 / 2 : ℝ) * besselJ1Sq (ω_sq * u ^ 2)) * (2 * ω_sq * u) - 2 * besselH' ω_sq u) u :=
    hj0.sub ((hasDerivAt_besselH ω_sq u).const_mul 2)
  have hq := (HasDerivAt.div hnum (hasDerivAt_id' u) hu).congr_of_eventuallyEq hev
  refine hq.congr_deriv ?_
  have hhu : besselJ0Sq (ω_sq * u ^ 2) - 2 * besselH ω_sq u = u * besselH' ω_sq u := by
    simp only [besselH', besselH, if_neg hu]; field_simp [hu]
  rw [hhu]
  unfold besselH
  field_simp [hu]; ring

/-- **EXACT IDENTITY `cuspH m t = cuspVolterra m t`:**
Our closed-form Bessel integral `cuspH m t` coincides identically with the Catalan–Narayana
entire power series `cuspVolterra m t` for ALL `m ∈ [0, 1]` and ALL `t : ℝ`! -/
theorem cuspH_eq_cuspVolterra {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (t : ℝ) :
    cuspH m t = cuspVolterra m t := by
  set δ : ℝ := 1 - 2 * m
  set ω_sq : ℝ := 4 * m * (1 - m)
  have hω : 0 ≤ ω_sq := by dsimp [ω_sq]; nlinarith
  have hpyth : δ ^ 2 + ω_sq = 1 := by dsimp [δ, ω_sq]; ring
  -- Define `v(u) = exp(δ u) * (-cuspVolterraDeriv 1 m u)` and its 1st & 2nd derivatives.
  let v : ℝ → ℝ := fun u => Real.exp (δ * u) * (-cuspVolterraDeriv 1 m u)
  let v' : ℝ → ℝ := fun u =>
    Real.exp (δ * u) * (-(δ * cuspVolterraDeriv 1 m u + cuspVolterraDeriv 2 m u))
  let v'' : ℝ → ℝ := fun u =>
    Real.exp (δ * u) * (-(δ ^ 2 * cuspVolterraDeriv 1 m u +
      2 * δ * cuspVolterraDeriv 2 m u + cuspVolterraDeriv 3 m u))
  have hv_deriv : ∀ u : ℝ, HasDerivAt v (v' u) u := by
    intro u
    have he : HasDerivAt (fun x : ℝ => Real.exp (δ * x)) (Real.exp (δ * u) * δ) u :=
      (((hasDerivAt_id' u).const_mul δ).exp).congr_deriv (by ring)
    exact (he.mul (hasDerivAt_cuspVolterraDeriv hm0 hm1 1 u).neg).congr_deriv (by dsimp [v']; ring)
  have hv'_deriv : ∀ u : ℝ, HasDerivAt v' (v'' u) u := by
    intro u
    have he : HasDerivAt (fun x : ℝ => Real.exp (δ * x)) (Real.exp (δ * u) * δ) u :=
      (((hasDerivAt_id' u).const_mul δ).exp).congr_deriv (by ring)
    have h1 := (hasDerivAt_cuspVolterraDeriv hm0 hm1 1 u).const_mul δ
    have h2 := hasDerivAt_cuspVolterraDeriv hm0 hm1 2 u
    exact (he.mul (h1.add h2).neg).congr_deriv (by dsimp [v'']; ring)
  -- Apply Energy Uniqueness to `w(u) = 2 * m * (1 - m) * besselH ω_sq u - v(u)`!
  let w : ℝ → ℝ := fun u => 2 * m * (1 - m) * besselH ω_sq u - v u
  let w' : ℝ → ℝ := fun u => 2 * m * (1 - m) * besselH' ω_sq u - v' u
  let w'' : ℝ → ℝ := fun u =>
    2 * m * (1 - m) * (-(ω_sq * besselH ω_sq u + 3 * besselH' ω_sq u / u)) - v'' u
  have hw_zero : ∀ u : ℝ, w u = 0 := by
    refine ode_uniqueness_energy hω
      (fun u => ((hasDerivAt_besselH ω_sq u).const_mul (2 * m * (1 - m))).sub (hv_deriv u))
      ((continuous_const.mul (continuous_besselH' ω_sq)).sub
        (continuous_iff_continuousAt.mpr fun u => (hv'_deriv u).continuousAt))
      (fun u hu => ((hasDerivAt_besselH' ω_sq u hu).const_mul (2 * m * (1 - m))).sub (hv'_deriv u))
      ?_ ?_ ?_
    · intro u hu
      have hode_v := cuspVolterraDeriv1_ode hm0 hm1 u
      dsimp [w, w', w'', v, v', v'']
      have h1 : u * (2 * m * (1 - m) * -(ω_sq * besselH ω_sq u + 3 * besselH' ω_sq u / u)) +
          3 * (2 * m * (1 - m) * besselH' ω_sq u) +
          ω_sq * u * (2 * m * (1 - m) * besselH ω_sq u) = 0 := by
        field_simp [hu]; ring
      have h2 : -(u * (Real.exp (δ * u) *
            -(δ ^ 2 * cuspVolterraDeriv 1 m u + 2 * δ * cuspVolterraDeriv 2 m u +
              cuspVolterraDeriv 3 m u))) -
          3 * (Real.exp (δ * u) * -(δ * cuspVolterraDeriv 1 m u + cuspVolterraDeriv 2 m u)) -
          ω_sq * u * (Real.exp (δ * u) * -cuspVolterraDeriv 1 m u) =
          Real.exp (δ * u) *
            (u * cuspVolterraDeriv 3 m u + (3 + 2 * δ * u) * cuspVolterraDeriv 2 m u +
              (3 * δ + (δ ^ 2 + ω_sq) * u) * cuspVolterraDeriv 1 m u) := by ring
      have h3 : u * (2 * m * (1 - m) * -(ω_sq * besselH ω_sq u + 3 * besselH' ω_sq u / u) -
            Real.exp (δ * u) * -(δ ^ 2 * cuspVolterraDeriv 1 m u +
              2 * δ * cuspVolterraDeriv 2 m u + cuspVolterraDeriv 3 m u)) +
          3 * (2 * m * (1 - m) * besselH' ω_sq u -
            Real.exp (δ * u) * -(δ * cuspVolterraDeriv 1 m u + cuspVolterraDeriv 2 m u)) +
          ω_sq * u * (2 * m * (1 - m) * besselH ω_sq u -
            Real.exp (δ * u) * -cuspVolterraDeriv 1 m u) =
          (u * (2 * m * (1 - m) * -(ω_sq * besselH ω_sq u + 3 * besselH' ω_sq u / u)) +
            3 * (2 * m * (1 - m) * besselH' ω_sq u) +
            ω_sq * u * (2 * m * (1 - m) * besselH ω_sq u)) +
          (-(u * (Real.exp (δ * u) *
              -(δ ^ 2 * cuspVolterraDeriv 1 m u + 2 * δ * cuspVolterraDeriv 2 m u +
                cuspVolterraDeriv 3 m u))) -
            3 * (Real.exp (δ * u) * -(δ * cuspVolterraDeriv 1 m u + cuspVolterraDeriv 2 m u)) -
            ω_sq * u * (Real.exp (δ * u) * -cuspVolterraDeriv 1 m u)) := by ring
      rw [h3, h1, h2, hpyth, one_mul, zero_add]
      dsimp [δ] at hode_v ⊢
      rw [hode_v, mul_zero]
    · simp [w, besselH, v, besselJ1Sq_zero_val, cuspVolterraDeriv_zero, cuspCoeff_succ,
        cuspCoeff_zero]; ring
    · simp only [w', besselH', v', ↓reduceIte, mul_zero, zero_sub, Real.exp_zero, one_mul,
        cuspVolterraDeriv_zero, cuspCoeff_succ, cuspCoeff_zero, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add, Nat.sub_self, Nat.sub_zero, tsub_self]
      dsimp [δ]; ring
  -- Therefore `-cuspIntegrand m u = cuspVolterraDeriv 1 m u` for ALL `u : ℝ`!
  have hderiv_eq : ∀ u : ℝ, -cuspIntegrand m u = cuspVolterraDeriv 1 m u := by
    intro u
    have hwu := hw_zero u
    dsimp [w, besselH, v, δ, ω_sq] at hwu
    have heq : 2 * m * (1 - m) * besselJ1Sq (4 * m * (1 - m) * u ^ 2) =
        Real.exp ((1 - 2 * m) * u) * (-cuspVolterraDeriv 1 m u) := by linarith
    have hexp_mul : Real.exp (-(1 - 2 * m) * u) * Real.exp ((1 - 2 * m) * u) = 1 := by
      rw [← Real.exp_add, show -(1 - 2 * m) * u + (1 - 2 * m) * u = 0 by ring, Real.exp_zero]
    unfold cuspIntegrand
    calc -(2 * m * (1 - m) * Real.exp (-(1 - 2 * m) * u) *
            besselJ1Sq (4 * m * (1 - m) * u ^ 2))
        = -(Real.exp (-(1 - 2 * m) * u) *
            (2 * m * (1 - m) * besselJ1Sq (4 * m * (1 - m) * u ^ 2))) := by ring
      _ = -(Real.exp (-(1 - 2 * m) * u) *
            (Real.exp ((1 - 2 * m) * u) * (-cuspVolterraDeriv 1 m u))) := by rw [heq]
      _ = (Real.exp (-(1 - 2 * m) * u) * Real.exp ((1 - 2 * m) * u)) *
            cuspVolterraDeriv 1 m u := by ring
      _ = cuspVolterraDeriv 1 m u := by rw [hexp_mul, one_mul]
  -- Integrate from `0` to `t` via FTC!
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hasDerivAt_cuspVolterraDeriv hm0 hm1 0 u)
    ((continuous_cuspIntegrand_u m).neg.congr hderiv_eq |>.intervalIntegrable 0 t)
  have hint_eq : (∫ u in (0 : ℝ)..t, cuspVolterraDeriv 1 m u) =
      -(∫ u in (0 : ℝ)..t, cuspIntegrand m u) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun u _ => (hderiv_eq u).symm
  unfold cuspH cuspVolterra
  rw [cuspVolterraDeriv_zero, cuspCoeff_zero] at hftc
  linarith

/-- Elementary Beta-convolution integral:
`∫ u in 0..t, ((t - u)^j / j!) * (u^k / k!) = t^(j + k + 1) / (j + k + 1)!`. -/
lemma integral_sub_pow_mul_pow (t : ℝ) :
    ∀ (k j : ℕ),
      (∫ u in (0 : ℝ)..t,
          ((t - u) ^ j / (j.factorial : ℝ)) * (u ^ k / (k.factorial : ℝ))) =
        t ^ (j + k + 1) / ((j + k + 1).factorial : ℝ)
  | 0, j => by
      have hd : ∀ u : ℝ,
          HasDerivAt (fun x : ℝ => -((t - x) ^ (j + 1) / ((j + 1).factorial : ℝ)))
            (((t - u) ^ j / (j.factorial : ℝ)) * (u ^ 0 / ((0 : ℕ).factorial : ℝ))) u := by
        intro u
        have hlin : HasDerivAt (fun x : ℝ => t - x) (-1 : ℝ) u :=
          (hasDerivAt_id' u).const_sub t
        have hpow := (hasDerivAt_pow_id (j + 1) (t - u)).comp u hlin
        refine ((hpow.div_const (((j + 1).factorial : ℝ))).neg).congr_deriv ?_
        have hfac : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ j
        have hne1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hne2 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
        simp only [Nat.add_sub_cancel, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
          mul_one]
        rw [hfac]; field_simp [hne1, hne2]
      have hcont : Continuous (fun u : ℝ =>
          ((t - u) ^ j / (j.factorial : ℝ)) * (u ^ 0 / ((0 : ℕ).factorial : ℝ))) :=
        (((continuous_const.sub continuous_id).pow j).div_const _).mul continuous_const
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
        (hcont.intervalIntegrable 0 t)]
      simp [sub_self, zero_pow (Nat.succ_ne_zero j)]
  | k + 1, j => by
      let F : ℝ → ℝ := fun x =>
        -(((t - x) ^ (j + 1) / ((j + 1).factorial : ℝ)) * (x ^ (k + 1) / ((k + 1).factorial : ℝ)))
      have hF_deriv : ∀ u : ℝ, HasDerivAt F
          (((t - u) ^ j / (j.factorial : ℝ)) * (u ^ (k + 1) / ((k + 1).factorial : ℝ)) -
            ((t - u) ^ (j + 1) / ((j + 1).factorial : ℝ)) * (u ^ k / (k.factorial : ℝ))) u := by
        intro u
        have hlin : HasDerivAt (fun x : ℝ => t - x) (-1 : ℝ) u :=
          (hasDerivAt_id' u).const_sub t
        have h1 : HasDerivAt (fun x : ℝ => (t - x) ^ (j + 1) / ((j + 1).factorial : ℝ))
            (-((t - u) ^ j / (j.factorial : ℝ))) u := by
          have := ((hasDerivAt_pow_id (j + 1) (t - u)).comp u hlin).div_const
            (((j + 1).factorial : ℝ))
          refine this.congr_deriv ?_
          have hfac : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_succ j
          have hne1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hne2 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
          rw [Nat.add_sub_cancel, hfac]; field_simp [hne1, hne2]
        have h2 : HasDerivAt (fun x : ℝ => x ^ (k + 1) / ((k + 1).factorial : ℝ))
            (u ^ k / (k.factorial : ℝ)) u := by
          have := (hasDerivAt_pow_id (k + 1) u).div_const (((k + 1).factorial : ℝ))
          refine this.congr_deriv ?_
          have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_succ k
          have hne1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hne2 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
          rw [Nat.add_sub_cancel, hfac]; field_simp [hne1, hne2]
        exact (h1.mul h2).neg.congr_deriv (by ring)
      have hc1 : Continuous (fun u : ℝ =>
          ((t - u) ^ j / (j.factorial : ℝ)) * (u ^ (k + 1) / ((k + 1).factorial : ℝ))) :=
        (((continuous_const.sub continuous_id).pow j).div_const _).mul
          ((continuous_pow (k + 1)).div_const _)
      have hc2 : Continuous (fun u : ℝ =>
          ((t - u) ^ (j + 1) / ((j + 1).factorial : ℝ)) * (u ^ k / (k.factorial : ℝ))) :=
        (((continuous_const.sub continuous_id).pow (j + 1)).div_const _).mul
          ((continuous_pow k).div_const _)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hF_deriv u)
        ((hc1.sub hc2).intervalIntegrable 0 t)
      have hFt : F t = 0 := by simp [F, sub_self, zero_pow (Nat.succ_ne_zero j)]
      have hF0 : F 0 = 0 := by simp [F, zero_pow (Nat.succ_ne_zero k)]
      rw [hFt, hF0, sub_zero,
        intervalIntegral.integral_sub (hc1.intervalIntegrable 0 t) (hc2.intervalIntegrable 0 t)]
        at hftc
      have hih := integral_sub_pow_mul_pow t k (j + 1)
      rw [show j + 1 + k + 1 = j + (k + 1) + 1 by omega] at hih
      linarith

private lemma continuous_finset_sum_type {α : Type} (s : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun u : ℝ => ∑ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      have hfun : (fun u : ℝ => ∑ i ∈ insert a s, f i u) = fun u => f a u + ∑ i ∈ s, f i u :=
        funext fun u => Finset.sum_insert ha
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_cont {α : Type} (s : Finset α) (f : α → ℝ → ℝ) (t : ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ u in (0 : ℝ)..t, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in (0 : ℝ)..t, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hfun : (fun u : ℝ => ∑ i ∈ insert a s, f i u) = fun u => f a u + ∑ i ∈ s, f i u :=
        funext fun u => Finset.sum_insert ha
      have hcont_s : Continuous (fun u : ℝ => ∑ i ∈ s, f i u) :=
        continuous_finset_sum_type s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
      rw [hfun, intervalIntegral.integral_add
        ((hf a (Finset.mem_insert_self a s)).intervalIntegrable 0 t)
        (hcont_s.intervalIntegrable 0 t),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- **EXACT VOLTERRA INTEGRAL EQUATION FOR `cuspVolterra`:**
For all `m ∈ [0, 1]` and all `t : ℝ`,
`cuspVolterra m t - m = (∫ u in 0..t, cuspVolterra m (t - u) * cuspVolterra m u) - ∫ u in 0..t, cuspVolterra m u`. -/
theorem cuspVolterra_eq_volterra_integral {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (t : ℝ) :
    cuspVolterra m t - m =
      (∫ u in (0 : ℝ)..t, cuspVolterra m (t - u) * cuspVolterra m u) -
        ∫ u in (0 : ℝ)..t, cuspVolterra m u := by
  let S : ℕ → ℝ → ℝ := fun N x =>
    ∑ n ∈ Finset.range N, cuspCoeff m n * x ^ n / (n.factorial : ℝ)
  let M : ℝ := Real.exp (3 * |t|)
  let tail : ℕ → ℝ := fun N =>
    Real.exp (3 * |t|) - ∑ n ∈ Finset.range N, (3 * |t|) ^ n / (n.factorial : ℝ)
  have hM_pos : 0 < M := Real.exp_pos _
  have hsum_exp : HasSum (fun n : ℕ => (3 * |t|) ^ n / (n.factorial : ℝ)) M := by
    simpa [M, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using
      (Real.summable_pow_div_factorial (3 * |t|)).hasSum
  have htail_tendsto : Filter.Tendsto tail Filter.atTop (nhds 0) := by
    have ht := hsum_exp.tendsto_sum_nat
    have : Filter.Tendsto (fun N => M - ∑ n ∈ Finset.range N, (3 * |t|) ^ n / (n.factorial : ℝ))
        Filter.atTop (nhds (M - M)) := tendsto_const_nhds.sub ht
    simpa [tail, M, sub_self] using this
  have htail_eq : ∀ N : ℕ,
      tail N = ∑' k : ℕ, (3 * |t|) ^ (k + N) / ((k + N).factorial : ℝ) := by
    intro N
    have hsplit := (Real.summable_pow_div_factorial (3 * |t|)).sum_add_tsum_nat_add N
    have hM_eq : (∑' n : ℕ, (3 * |t|) ^ n / (n.factorial : ℝ)) = M := hsum_exp.tsum_eq
    dsimp [tail]; linarith
  have htail_nn : ∀ N : ℕ, 0 ≤ tail N := by
    intro N; rw [htail_eq N]; exact tsum_nonneg fun k => by positivity
  -- Uniform partial-sum error and magnitude bounds on `|x| ≤ |t|`.
  have hS_bound : ∀ N : ℕ, ∀ x : ℝ, |x| ≤ |t| → |S N x| ≤ M := by
    intro N x hx
    calc |S N x|
        ≤ ∑ n ∈ Finset.range N, |cuspCoeff m n * x ^ n / (n.factorial : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.range N, (3 * |t|) ^ n / (n.factorial : ℝ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [abs_div, abs_mul, abs_pow,
            abs_of_pos (by exact_mod_cast Nat.factorial_pos n : (0 : ℝ) < (n.factorial : ℝ))]
          have ha := abs_cuspCoeff_le hm0 hm1 n
          have hp : |x| ^ n ≤ |t| ^ n := pow_le_pow_left₀ (abs_nonneg x) hx n
          have hmul : |cuspCoeff m n| * |x| ^ n ≤ (3 : ℝ) ^ n * |t| ^ n :=
            mul_le_mul ha hp (pow_nonneg (abs_nonneg x) n) (by positivity)
          rw [← mul_pow] at hmul
          exact div_le_div_of_nonneg_right hmul (by positivity)
      _ ≤ M := by linarith [htail_nn N]
  have hV_err : ∀ N : ℕ, ∀ x : ℝ, |x| ≤ |t| → |cuspVolterra m x - S N x| ≤ tail N := by
    intro N x hx
    have hsum := summable_cuspVolterraTerm hm0 hm1 0 x
    have hsplit := hsum.sum_add_tsum_nat_add N
    have hdiff : cuspVolterra m x - S N x =
        ∑' k : ℕ, cuspCoeff m (k + N) * x ^ (k + N) / ((k + N).factorial : ℝ) := by
      unfold cuspVolterra cuspVolterraDeriv; dsimp [S]
      simp only [Nat.add_zero] at hsplit ⊢
      linarith
    rw [hdiff, htail_eq N]
    have hsum_tail : Summable (fun k : ℕ =>
        cuspCoeff m (k + N) * x ^ (k + N) / ((k + N).factorial : ℝ)) := by
      have := (summable_nat_add_iff N).mpr hsum
      simpa [Nat.add_zero] using this
    have hsum_maj : Summable (fun k : ℕ => (3 * |t|) ^ (k + N) / ((k + N).factorial : ℝ)) :=
      (summable_nat_add_iff N).mpr (Real.summable_pow_div_factorial (3 * |t|))
    calc |∑' k : ℕ, cuspCoeff m (k + N) * x ^ (k + N) / ((k + N).factorial : ℝ)|
        = ‖∑' k : ℕ, cuspCoeff m (k + N) * x ^ (k + N) / ((k + N).factorial : ℝ)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖cuspCoeff m (k + N) * x ^ (k + N) / ((k + N).factorial : ℝ)‖ :=
          norm_tsum_le_tsum_norm hsum_tail.norm
      _ ≤ ∑' k : ℕ, (3 * |t|) ^ (k + N) / ((k + N).factorial : ℝ) := by
          refine hsum_tail.norm.tsum_le_tsum (fun k => ?_) hsum_maj
          rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
            abs_of_pos (by exact_mod_cast Nat.factorial_pos (k + N) :
              (0 : ℝ) < ((k + N).factorial : ℝ))]
          have ha := abs_cuspCoeff_le hm0 hm1 (k + N)
          have hp : |x| ^ (k + N) ≤ |t| ^ (k + N) := pow_le_pow_left₀ (abs_nonneg x) hx (k + N)
          have hmul : |cuspCoeff m (k + N)| * |x| ^ (k + N) ≤
              (3 : ℝ) ^ (k + N) * |t| ^ (k + N) :=
            mul_le_mul ha hp (pow_nonneg (abs_nonneg x) _) (by positivity)
          rw [← mul_pow] at hmul
          exact div_le_div_of_nonneg_right hmul (by positivity)
  have hV_bound : ∀ x : ℝ, |x| ≤ |t| → |cuspVolterra m x| ≤ M := by
    intro x hx
    have h := hV_err 0 x hx
    simp only [S, Finset.range_zero, Finset.sum_empty, sub_zero, tail] at h
    exact h
  have hV_cont : Continuous (cuspVolterra m) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hasDerivAt_cuspVolterraDeriv hm0 hm1 0 x).continuousAt
  have hS_cont : ∀ N : ℕ, Continuous (S N) := by
    intro N
    induction N with
    | zero =>
        have : S 0 = fun _ => 0 := funext fun x => by simp [S]
        rw [this]; exact continuous_const
    | succ n ih =>
        have : S (n + 1) = fun x => S n x + cuspCoeff m n * x ^ n / (n.factorial : ℝ) :=
          funext fun x => by simp [S, Finset.sum_range_succ]
        rw [this]
        exact ih.add ((continuous_const.mul (continuous_pow n)).div_const _)
  have huIcc_abs : ∀ u ∈ Set.uIcc (0 : ℝ) t, |u| ≤ |t| ∧ |t - u| ≤ |t| := by
    intro u hu
    rcases le_total 0 t with ht | ht
    · rw [Set.uIcc_of_le ht] at hu
      exact ⟨by rw [abs_of_nonneg hu.1, abs_of_nonneg ht]; exact hu.2,
             by rw [abs_of_nonneg (by linarith [hu.2]), abs_of_nonneg ht]; linarith [hu.1]⟩
    · rw [Set.uIcc_of_ge ht] at hu
      exact ⟨by rw [abs_of_nonpos hu.2, abs_of_nonpos ht]; linarith [hu.1],
             by rw [abs_of_nonpos (by linarith [hu.1]), abs_of_nonpos ht]; linarith [hu.2]⟩
  -- Limit 1: `∫ u in 0..t, S N (t - u) * S N u → ∫ u in 0..t, cuspVolterra m (t - u) * cuspVolterra m u`.
  have hlim_conv : Filter.Tendsto (fun N : ℕ => ∫ u in (0 : ℝ)..t, S N (t - u) * S N u)
      Filter.atTop (nhds (∫ u in (0 : ℝ)..t, cuspVolterra m (t - u) * cuspVolterra m u)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hscale : Filter.Tendsto (fun N => (2 * M * |t| + 1) * tail N) Filter.atTop (nhds 0) := by
      simpa using htail_tendsto.const_mul (2 * M * |t| + 1)
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hscale) ε hε
    refine ⟨N0, fun N hN => ?_⟩
    have hc1 : Continuous (fun u : ℝ => S N (t - u) * S N u) :=
      ((hS_cont N).comp (continuous_const.sub continuous_id)).mul (hS_cont N)
    have hc2 : Continuous (fun u : ℝ => cuspVolterra m (t - u) * cuspVolterra m u) :=
      (hV_cont.comp (continuous_const.sub continuous_id)).mul hV_cont
    have hsub : (∫ u in (0 : ℝ)..t, S N (t - u) * S N u) -
          (∫ u in (0 : ℝ)..t, cuspVolterra m (t - u) * cuspVolterra m u) =
        ∫ u in (0 : ℝ)..t, (S N (t - u) * S N u - cuspVolterra m (t - u) * cuspVolterra m u) :=
      (intervalIntegral.integral_sub (hc1.intervalIntegrable 0 t) (hc2.intervalIntegrable 0 t)).symm
    rw [Real.dist_eq, hsub]
    have hnorm : ‖∫ u in (0 : ℝ)..t,
          (S N (t - u) * S N u - cuspVolterra m (t - u) * cuspVolterra m u)‖ ≤
        (2 * M * tail N) * |t - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu => by
      have ⟨hu1, hu2⟩ := huIcc_abs u (Set.uIoc_subset_uIcc hu)
      have hdiff_id : S N (t - u) * S N u - cuspVolterra m (t - u) * cuspVolterra m u =
          (S N (t - u) - cuspVolterra m (t - u)) * S N u +
            cuspVolterra m (t - u) * (S N u - cuspVolterra m u) := by ring
      rw [Real.norm_eq_abs, hdiff_id]
      have he1 : |S N (t - u) - cuspVolterra m (t - u)| ≤ tail N := by
        rw [abs_sub_comm]; exact hV_err N (t - u) hu2
      have he2 : |S N u - cuspVolterra m u| ≤ tail N := by
        rw [abs_sub_comm]; exact hV_err N u hu1
      calc |(S N (t - u) - cuspVolterra m (t - u)) * S N u +
              cuspVolterra m (t - u) * (S N u - cuspVolterra m u)|
          ≤ |(S N (t - u) - cuspVolterra m (t - u)) * S N u| +
              |cuspVolterra m (t - u) * (S N u - cuspVolterra m u)| := abs_add_le _ _
        _ = |S N (t - u) - cuspVolterra m (t - u)| * |S N u| +
              |cuspVolterra m (t - u)| * |S N u - cuspVolterra m u| := by rw [abs_mul, abs_mul]
        _ ≤ tail N * M + M * tail N := by
            have hb1 := mul_le_mul he1 (hS_bound N u hu1) (abs_nonneg _) (htail_nn N)
            have hb2 := mul_le_mul (hV_bound (t - u) hu2) he2 (abs_nonneg _) (le_of_lt hM_pos)
            linarith
        _ = 2 * M * tail N := by ring)
    have hlt := hN0 N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (htail_nn N))] at hlt
    rw [Real.norm_eq_abs, sub_zero] at hnorm
    have : 2 * M * tail N * |t| ≤ (2 * M * |t| + 1) * tail N := by
      nlinarith [htail_nn N]
    linarith
  -- Limit 2: `∫ u in 0..t, S N u → ∫ u in 0..t, cuspVolterra m u`.
  have hlim_int : Filter.Tendsto (fun N : ℕ => ∫ u in (0 : ℝ)..t, S N u)
      Filter.atTop (nhds (∫ u in (0 : ℝ)..t, cuspVolterra m u)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hscale : Filter.Tendsto (fun N => (|t| + 1) * tail N) Filter.atTop (nhds 0) := by
      simpa using htail_tendsto.const_mul (|t| + 1)
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hscale) ε hε
    refine ⟨N0, fun N hN => ?_⟩
    have hsub : (∫ u in (0 : ℝ)..t, S N u) - (∫ u in (0 : ℝ)..t, cuspVolterra m u) =
        ∫ u in (0 : ℝ)..t, (S N u - cuspVolterra m u) :=
      (intervalIntegral.integral_sub
        ((hS_cont N).intervalIntegrable 0 t) (hV_cont.intervalIntegrable 0 t)).symm
    rw [Real.dist_eq, hsub]
    have hnorm : ‖∫ u in (0 : ℝ)..t, (S N u - cuspVolterra m u)‖ ≤ tail N * |t - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu => by
      have ⟨hu1, _⟩ := huIcc_abs u (Set.uIoc_subset_uIcc hu)
      rw [Real.norm_eq_abs, abs_sub_comm]; exact hV_err N u hu1)
    have hlt := hN0 N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (htail_nn N))] at hlt
    rw [Real.norm_eq_abs, sub_zero] at hnorm
    have : tail N * |t| ≤ (|t| + 1) * tail N := by nlinarith [htail_nn N]
    linarith
  -- Exact algebraic expansion of `∫ u in 0..t, S N (t - u) * S N u` into main part + tail!
  have hconv_expand : ∀ N : ℕ,
      (∫ u in (0 : ℝ)..t, S N (t - u) * S N u) =
        (S (N + 1) t - m) + (∫ u in (0 : ℝ)..t, S N u) +
          ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => N ≤ p.1 + p.2),
            cuspCoeff m p.1 * cuspCoeff m p.2 *
              (t ^ (p.1 + p.2 + 1) / ((p.1 + p.2 + 1).factorial : ℝ)) := by
    intro N
    have h1 : (∫ u in (0 : ℝ)..t, S N (t - u) * S N u) =
        ∑ p ∈ Finset.range N ×ˢ Finset.range N,
          cuspCoeff m p.1 * cuspCoeff m p.2 *
            (t ^ (p.1 + p.2 + 1) / ((p.1 + p.2 + 1).factorial : ℝ)) := by
      have hrew : (fun u : ℝ => S N (t - u) * S N u) =
          fun u => ∑ p ∈ Finset.range N ×ˢ Finset.range N,
            (cuspCoeff m p.1 * cuspCoeff m p.2) *
              (((t - u) ^ p.1 / (p.1.factorial : ℝ)) * (u ^ p.2 / (p.2.factorial : ℝ))) := by
        funext u
        dsimp [S]
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hrew, integral_finset_sum_cont (Finset.range N ×ˢ Finset.range N)
        (fun p u => (cuspCoeff m p.1 * cuspCoeff m p.2) *
          (((t - u) ^ p.1 / (p.1.factorial : ℝ)) * (u ^ p.2 / (p.2.factorial : ℝ)))) t]
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [intervalIntegral.integral_const_mul, integral_sub_pow_mul_pow t p.2 p.1]
      · intro p _
        exact continuous_const.mul
          ((((continuous_const.sub continuous_id).pow p.1).div_const _).mul
            ((continuous_pow p.2).div_const _))
    rw [h1, ← Finset.sum_filter_add_sum_filter_not (Finset.range N ×ˢ Finset.range N)
      (fun p => p.1 + p.2 < N)]
    have hnot : (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬ p.1 + p.2 < N) =
        (Finset.range N ×ˢ Finset.range N).filter (fun p => N ≤ p.1 + p.2) := by
      ext p; simp [not_lt]
    rw [hnot]
    -- Evaluate the `p.1 + p.2 < N` sum via `cuspCoeff` recurrence!
    have hmain : (∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N),
          cuspCoeff m p.1 * cuspCoeff m p.2 *
            (t ^ (p.1 + p.2 + 1) / ((p.1 + p.2 + 1).factorial : ℝ))) =
        (S (N + 1) t - m) + (∫ u in (0 : ℝ)..t, S N u) := by
      have hbij : (∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N),
            cuspCoeff m p.1 * cuspCoeff m p.2 *
              (t ^ (p.1 + p.2 + 1) / ((p.1 + p.2 + 1).factorial : ℝ))) =
          ∑ n ∈ Finset.range N,
            (∑ j ∈ Finset.range (n + 1), cuspCoeff m j * cuspCoeff m (n - j)) *
              (t ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
        have hsig :
            (∑ n ∈ Finset.range N,
              (∑ j ∈ Finset.range (n + 1), cuspCoeff m j * cuspCoeff m (n - j)) *
                (t ^ (n + 1) / ((n + 1).factorial : ℝ))) =
            ∑ q ∈ (Finset.range N).sigma (fun n => Finset.range (n + 1)),
              cuspCoeff m q.2 * cuspCoeff m (q.1 - q.2) *
                (t ^ (q.1 + 1) / ((q.1 + 1).factorial : ℝ)) := by
          rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl fun n _ => by rw [Finset.sum_mul]
        rw [hsig]
        refine Finset.sum_nbij' (fun p => ⟨p.1 + p.2, p.1⟩) (fun q => (q.2, q.1 - q.2))
          ?_ ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_sigma] at hp ⊢; omega
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_sigma] at hq ⊢; omega
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          exact Prod.ext rfl (by dsimp; omega)
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_range] at hq
          exact Sigma.ext (by dsimp; omega) (by dsimp; exact heq_of_eq rfl)
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          dsimp; rw [show p.1 + p.2 - p.1 = p.2 by omega]
      rw [hbij]
      have hrec : ∀ n : ℕ,
          (∑ j ∈ Finset.range (n + 1), cuspCoeff m j * cuspCoeff m (n - j)) =
            cuspCoeff m (n + 1) + cuspCoeff m n := by
        intro n; rw [cuspCoeff_succ]; ring
      simp only [hrec, add_mul, Finset.sum_add_distrib]
      have hSN1 : (∑ n ∈ Finset.range N,
            cuspCoeff m (n + 1) * (t ^ (n + 1) / ((n + 1).factorial : ℝ))) =
          S (N + 1) t - m := by
        dsimp [S]
        rw [Finset.sum_range_succ']
        simp only [cuspCoeff_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
        have : (∑ n ∈ Finset.range N,
              cuspCoeff m (n + 1) * t ^ (n + 1) / ((n + 1).factorial : ℝ)) =
            ∑ n ∈ Finset.range N,
              cuspCoeff m (n + 1) * (t ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
          Finset.sum_congr rfl fun n _ => by ring
        linarith
      have hIntS : (∫ u in (0 : ℝ)..t, S N u) =
          ∑ n ∈ Finset.range N, cuspCoeff m n * (t ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
        dsimp [S]
        rw [integral_finset_sum_cont (Finset.range N)
          (fun n u => cuspCoeff m n * u ^ n / (n.factorial : ℝ)) t]
        · refine Finset.sum_congr rfl fun n _ => ?_
          have hrew : (fun u : ℝ => cuspCoeff m n * u ^ n / (n.factorial : ℝ)) =
              fun u => cuspCoeff m n *
                (((t - u) ^ 0 / ((0 : ℕ).factorial : ℝ)) * (u ^ n / (n.factorial : ℝ))) := by
            funext u; simp [mul_div_assoc]
          rw [hrew, intervalIntegral.integral_const_mul, integral_sub_pow_mul_pow t n 0]
          simp
        · intro n _
          exact (continuous_const.mul (continuous_pow n)).div_const _
      rw [hSN1, hIntS]
    rw [hmain]
  -- Show the high-degree remainder `rem N → 0` as `N → ∞`!
  let rem : ℕ → ℝ := fun N =>
    ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => N ≤ p.1 + p.2),
      cuspCoeff m p.1 * cuspCoeff m p.2 *
        (t ^ (p.1 + p.2 + 1) / ((p.1 + p.2 + 1).factorial : ℝ))
  have hrem_tendsto : Filter.Tendsto rem Filter.atTop (nhds 0) := by
    have hbound : ∀ N : ℕ, |rem N| ≤ 2 * |t| * M * tail (N / 2) := by
      intro N
      have hterm : ∀ p : ℕ × ℕ,
          |cuspCoeff m p.1 * cuspCoeff m p.2 *
              (t ^ (p.1 + p.2 + 1) / ((p.1 + p.2 + 1).factorial : ℝ))| ≤
          |t| * ((3 * |t|) ^ p.1 / (p.1.factorial : ℝ)) *
            ((3 * |t|) ^ p.2 / (p.2.factorial : ℝ)) := by
        intro p
        rw [abs_mul, abs_mul, abs_div, abs_pow,
          abs_of_pos (by exact_mod_cast Nat.factorial_pos (p.1 + p.2 + 1) :
            (0 : ℝ) < ((p.1 + p.2 + 1).factorial : ℝ))]
        have ha1 := abs_cuspCoeff_le hm0 hm1 p.1
        have ha2 := abs_cuspCoeff_le hm0 hm1 p.2
        have hfac_nat : p.1.factorial * p.2.factorial ≤ (p.1 + p.2 + 1).factorial := by
          have h1 : p.1.factorial * p.2.factorial ≤ (p.1 + p.2).factorial := by
            have := Nat.factorial_mul_factorial_dvd_factorial_add p.1 p.2
            exact Nat.le_of_dvd (Nat.factorial_pos _) this
          exact le_trans h1 (Nat.factorial_le (by omega))
        have hfac_le : (p.1.factorial : ℝ) * (p.2.factorial : ℝ) ≤
            ((p.1 + p.2 + 1).factorial : ℝ) := by exact_mod_cast hfac_nat
        have hdiv : |t| ^ (p.1 + p.2 + 1) / ((p.1 + p.2 + 1).factorial : ℝ) ≤
            |t| ^ (p.1 + p.2 + 1) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) :=
          div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg t) _)
            (by positivity) hfac_le
        have hmul1 : |cuspCoeff m p.1| * |cuspCoeff m p.2| ≤
            (3 : ℝ) ^ p.1 * (3 : ℝ) ^ p.2 :=
          mul_le_mul ha1 ha2 (abs_nonneg _) (by positivity)
        have hmul2 := mul_le_mul hmul1 hdiv (by positivity) (by positivity)
        have hrew : (3 : ℝ) ^ p.1 * (3 : ℝ) ^ p.2 *
            (|t| ^ (p.1 + p.2 + 1) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) =
            |t| * ((3 * |t|) ^ p.1 / (p.1.factorial : ℝ)) *
              ((3 * |t|) ^ p.2 / (p.2.factorial : ℝ)) := by
          rw [pow_succ, pow_add, mul_pow, mul_pow]; ring
        linarith
      let f : ℕ → ℝ := fun k => (3 * |t|) ^ k / (k.factorial : ℝ)
      have hf_nn : ∀ k, 0 ≤ f k := fun k => by dsimp [f]; positivity
      have hsub : (Finset.range N ×ˢ Finset.range N).filter (fun p => N ≤ p.1 + p.2) ⊆
          ((Finset.Ico (N / 2) N) ×ˢ Finset.range N) ∪
            (Finset.range N ×ˢ (Finset.Ico (N / 2) N)) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
          Finset.mem_Ico] at hp ⊢
        omega
      have hunion_le :
          (∑ p ∈ ((Finset.Ico (N / 2) N) ×ˢ Finset.range N) ∪
              (Finset.range N ×ˢ (Finset.Ico (N / 2) N)), |t| * f p.1 * f p.2) ≤
          (∑ p ∈ (Finset.Ico (N / 2) N) ×ˢ Finset.range N, |t| * f p.1 * f p.2) +
            (∑ p ∈ Finset.range N ×ˢ (Finset.Ico (N / 2) N), |t| * f p.1 * f p.2) := by
        have h := Finset.sum_union_inter
          (s₁ := (Finset.Ico (N / 2) N) ×ˢ Finset.range N)
          (s₂ := Finset.range N ×ˢ (Finset.Ico (N / 2) N))
          (f := fun p : ℕ × ℕ => |t| * f p.1 * f p.2)
        have hinter_nn : 0 ≤ ∑ p ∈ ((Finset.Ico (N / 2) N) ×ˢ Finset.range N) ∩
            (Finset.range N ×ˢ (Finset.Ico (N / 2) N)), |t| * f p.1 * f p.2 :=
          Finset.sum_nonneg fun p _ => mul_nonneg (mul_nonneg (abs_nonneg t) (hf_nn p.1)) (hf_nn p.2)
        linarith
      calc |rem N|
          ≤ ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => N ≤ p.1 + p.2),
              |cuspCoeff m p.1 * cuspCoeff m p.2 *
                (t ^ (p.1 + p.2 + 1) / ((p.1 + p.2 + 1).factorial : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => N ≤ p.1 + p.2),
              |t| * f p.1 * f p.2 := Finset.sum_le_sum fun p _ => hterm p
        _ ≤ ∑ p ∈ ((Finset.Ico (N / 2) N) ×ˢ Finset.range N) ∪
              (Finset.range N ×ˢ (Finset.Ico (N / 2) N)), |t| * f p.1 * f p.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by
              exact mul_nonneg (mul_nonneg (abs_nonneg t) (hf_nn p.1)) (hf_nn p.2)
        _ ≤ (∑ p ∈ (Finset.Ico (N / 2) N) ×ˢ Finset.range N, |t| * f p.1 * f p.2) +
              (∑ p ∈ Finset.range N ×ˢ (Finset.Ico (N / 2) N), |t| * f p.1 * f p.2) := hunion_le
        _ = 2 * |t| * (∑ j ∈ Finset.Ico (N / 2) N, f j) * (∑ k ∈ Finset.range N, f k) := by
            have hA : (∑ p ∈ (Finset.Ico (N / 2) N) ×ˢ Finset.range N, |t| * f p.1 * f p.2) =
                |t| * (∑ j ∈ Finset.Ico (N / 2) N, f j) * (∑ k ∈ Finset.range N, f k) := by
              rw [Finset.sum_product]
              calc (∑ j ∈ Finset.Ico (N / 2) N, ∑ k ∈ Finset.range N, |t| * f j * f k)
                  = ∑ j ∈ Finset.Ico (N / 2) N, (|t| * f j) * (∑ k ∈ Finset.range N, f k) :=
                    Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
                _ = (∑ j ∈ Finset.Ico (N / 2) N, |t| * f j) * (∑ k ∈ Finset.range N, f k) :=
                    (Finset.sum_mul _ _ _).symm
                _ = |t| * (∑ j ∈ Finset.Ico (N / 2) N, f j) * (∑ k ∈ Finset.range N, f k) := by
                    rw [← Finset.mul_sum]
            have hB : (∑ p ∈ Finset.range N ×ˢ (Finset.Ico (N / 2) N), |t| * f p.1 * f p.2) =
                |t| * (∑ j ∈ Finset.Ico (N / 2) N, f j) * (∑ k ∈ Finset.range N, f k) := by
              rw [Finset.sum_product, Finset.sum_comm]
              calc (∑ j ∈ Finset.Ico (N / 2) N, ∑ k ∈ Finset.range N, |t| * f k * f j)
                  = ∑ j ∈ Finset.Ico (N / 2) N, (|t| * f j) * (∑ k ∈ Finset.range N, f k) :=
                    Finset.sum_congr rfl fun j _ => by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
                _ = (∑ j ∈ Finset.Ico (N / 2) N, |t| * f j) * (∑ k ∈ Finset.range N, f k) :=
                    (Finset.sum_mul _ _ _).symm
                _ = |t| * (∑ j ∈ Finset.Ico (N / 2) N, f j) * (∑ k ∈ Finset.range N, f k) := by
                    rw [← Finset.mul_sum]
            rw [hA, hB]; ring
        _ ≤ 2 * |t| * tail (N / 2) * M := by
            have hsumN : (∑ k ∈ Finset.range N, f k) ≤ M := by
              dsimp [f]; linarith [htail_nn N]
            have hIco : (∑ j ∈ Finset.Ico (N / 2) N, f j) ≤ tail (N / 2) := by
              have hdisj : (∑ j ∈ Finset.range (N / 2), f j) +
                  (∑ j ∈ Finset.Ico (N / 2) N, f j) = ∑ j ∈ Finset.range N, f j := by
                rw [← Finset.sum_union]
                · congr 1; ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
                  omega
                · rw [Finset.disjoint_left]; intro j hj1 hj2
                  simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
              dsimp [tail, f] at hsumN ⊢; linarith
            have h1 := mul_le_mul hIco hsumN (Finset.sum_nonneg fun k _ => hf_nn k) (htail_nn _)
            have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * |t|)
            linarith
        _ = 2 * |t| * M * tail (N / 2) := by ring
    have hdiv2 : Filter.Tendsto (fun N : ℕ => N / 2) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      exact fun b => ⟨2 * b, fun a ha => by omega⟩
    have hupper : Filter.Tendsto (fun N : ℕ => 2 * |t| * M * tail (N / 2))
        Filter.atTop (nhds 0) := by
      simpa using (htail_tendsto.comp hdiv2).const_mul (2 * |t| * M)
    have hlower : Filter.Tendsto (fun N : ℕ => -(2 * |t| * M * tail (N / 2)))
        Filter.atTop (nhds 0) := by
      simpa using hupper.neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper
      (fun N => (abs_le.mp (hbound N)).1) (fun N => (abs_le.mp (hbound N)).2)
  -- Finally equate the two limits of `∫ u in 0..t, S N (t - u) * S N u`!
  have hlim_S : Filter.Tendsto (fun N : ℕ => S (N + 1) t - m)
      Filter.atTop (nhds (cuspVolterra m t - m)) := by
    have h0 : Filter.Tendsto (fun N : ℕ => S N t) Filter.atTop (nhds (cuspVolterra m t)) := by
      have hs := (summable_cuspVolterraTerm hm0 hm1 0 t).hasSum.tendsto_sum_nat
      simpa [S, cuspVolterra, cuspVolterraDeriv] using hs
    exact (h0.comp (Filter.tendsto_add_atTop_nat 1)).sub tendsto_const_nhds
  have hlim_rhs : Filter.Tendsto
      (fun N : ℕ => (S (N + 1) t - m) + (∫ u in (0 : ℝ)..t, S N u) + rem N)
      Filter.atTop (nhds ((cuspVolterra m t - m) + (∫ u in (0 : ℝ)..t, cuspVolterra m u) + 0)) :=
    (hlim_S.add hlim_int).add hrem_tendsto
  have hlim_rhs' : Filter.Tendsto (fun N : ℕ => ∫ u in (0 : ℝ)..t, S N (t - u) * S N u)
      Filter.atTop (nhds ((cuspVolterra m t - m) + (∫ u in (0 : ℝ)..t, cuspVolterra m u))) := by
    simpa [hconv_expand, rem, add_zero] using hlim_rhs
  have heq := tendsto_nhds_unique hlim_conv hlim_rhs'
  linarith

/-- **EXACT NONLINEAR VOLTERRA INTEGRAL EQUATION FOR THE BESSEL GRAVITY-WELL SOLUTION `cuspH`:**
For EVERY `m ∈ [0, 1]` and EVERY `t : ℝ`,
`cuspH m t - m = (∫ u in 0..t, cuspH m (t - u) * cuspH m u) - ∫ u in 0..t, cuspH m u`! -/
theorem cuspH_volterra {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (t : ℝ) :
    cuspH m t - m =
      (∫ u in (0 : ℝ)..t, cuspH m (t - u) * cuspH m u) -
        ∫ u in (0 : ℝ)..t, cuspH m u := by
  have heq : cuspH m = cuspVolterra m := funext (cuspH_eq_cuspVolterra hm0 hm1)
  rw [heq]
  exact cuspVolterra_eq_volterra_integral hm0 hm1 t

end RootBitEstimation
