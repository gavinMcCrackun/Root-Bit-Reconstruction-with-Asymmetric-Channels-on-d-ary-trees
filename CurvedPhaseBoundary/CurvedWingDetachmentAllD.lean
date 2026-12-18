/-
Copyright (c) 2026 Root Bit Estimation Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Root Bit Estimation Contributors
-/
import Foundation.DTreeModel
import Foundation.PostEdgeLadderAllD
import CurvedPhaseBoundary.CurvedWingOnBoundaryEstimable
import KSLine.ShiftedRGD4Chalkboard
import KSLine.ShiftedRGAllD5Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Sqrt

/-!
# Global Unconditional Curved-Wing Detachment for ALL `d ≥ 2`

We give a completely self-contained, elementary formalization (importing ONLY `DTreeModel`,
`CurvedWingOnBoundaryEstimable`, `ShiftedRGAllD4`, and standard `Mathlib`, with zero `sorry`,
zero `native_decide`, and zero computer certificates) proving that for **EVERY** branching
degree `d ≥ 2` and **EVERY** `q ∈ (0, qStarD d)` — where
`qStarD d := (1 - 1 / √d) * (3 - √3) / 6` is the exact tricritical point
(`pStarD d / qStarD d = 2 + √3`) on the `d`-ary Kesten–Stigum line `pKS_D d q := 1 - 1 / √d - q`:

1. **Right ON the KS line (`estimableD_on_KS_of_lt_qStarD`):**
   `EstimableD d (pKS_D d q) q` holds for every `d ≥ 2` and every `0 < q < qStarD d`
   (and symmetrically for `pStarD d < q < 1 - 1 / √d`).
2. **Strict Curved-Wing Detachment (`pCritD_gt_pKS_of_lt_qStarD`):**
   `pKS_D d q < pCritD d q` for every `d ≥ 2` and every `0 < q < qStarD d`
   (and symmetrically for `pStarD d < q < 1 - 1 / √d`).
3. **Complete Exact `iff` Characterization of the KS Segment for ALL `d ≥ 4`
   (`pCritD_eq_pKS_iff_all_d_ge_4`, `estimableD_on_KS_iff_all_d_ge_4`):**
   Combining detachment with `ShiftedRGAllD4.not_estimableD_ks_of_ratio_le_tricritical_all_d_ge_4`
   (and standard below-KS estimability `estimableD_of_ks_gt_one`) yields, for EVERY `d ≥ 4` and
   EVERY `0 < q < 1 - 1 / √d`:
   - `pCritD d q = pKS_D d q ↔ qStarD d ≤ q ∧ q ≤ pStarD d`
   - `EstimableD d (pKS_D d q) q ↔ q < qStarD d ∨ pStarD d < q`
   (And the abstract `pCritD_eq_pKS_iff_of_ks_tight` gives the exact same `iff` for `d = 2` and
   `d = 3` immediately upon plugging in the `d = 2` and `d = 3` KS-segment tightness theorems.)

## Proof Architecture (Elementary Binary-Star Ladder, Zero `d`-Variable Combinatorics)
Along the exact `d`-ary linear ladder `X^{(k+1)} = X^{(k)} ⋆ X_{k+1}` (`k = 0, ..., d - 2`),
every binary-star step satisfies four purely 2-variable elementary inequalities:
1. **Tower-property variance monotonicity:** `V(A ⋆ B) ≥ V(A)` (3-line sum-of-squares identity).
2. **7-term quadratic boost:**
   `V(A ⋆ B) ≥ V(A) + V(B) + (3/4)(t^2 - 2) V(A) V(B) - C₁ (M₄(A) V(B) + V(A) M₄(B))`
   whenever `t^2 > 2` (i.e. `p^2 - 4 p q + q^2 > 0`), via `N^2 / (1 + x) ≥ N^2 (1 - x)`,
   Cauchy–Schwarz `M₃^2 ≤ V M₄`, and AM–GM.
3. **Quadratic variance upper bound:** `V(A ⋆ B) ≤ V(A) + V(B) + C₂ V(A) V(B)` (`C₂ = u / (1 - θ)`).
4. **Factored 4th-moment upper bound:** `M₄(A ⋆ B) ≤ M₄(A) + M₄(B) + C₄ V(A) V(B)`
   (`C₄ = 54 u^4 / (1 - θ)^3`), via the degree-4 zero-mean gauge
   `g₄(z) = 4 z^3 + 4 t z^4 - 3 z^5`.

Inducting along the ladder gives `V_{n+1} ≥ d θ^2 V_n + κ_d V_n^2 - K₁ V_n F_n` and
`F_{n+1} ≤ (1/2) F_n + K₂ V_n^2` (using `d θ^4 ≤ 1/d ≤ 1/2`). A 4-line induction on the invariant
`V_n > V_* ∨ V_n * exp(-4 K₁ F_n) ≥ (θ^2 / 2) V_*` forces `V_n ≥ (θ^2 / 2) V_* > 0` for all `n`,
hence `tvDistD d p q n ≥ V_* / 4 > 0` and `EstimableD d p q`.
-/

namespace CataloguedProofsAllD.CurvedWingDetachmentAllD

open scoped BigOperators
open RootBitEstimation RootBitEstimationD
open CataloguedProofsAllD.PostEdgeLadderAllD hiding kernQ4
open CataloguedProofsAllD.CurvedWingOnBoundaryEstimable

export CataloguedProofsAllD.PostEdgeLadderAllD (edgeM4)

/-! ### Part I: `d`-ary KS Line, Tricritical Endpoints, and `pCritD` -/

/-- The `d`-ary Kesten–Stigum line `p_KS^{(d)}(q) = 1 - 1 / √d - q`. -/
noncomputable def pKS_D (d : ℕ) (q : ℝ) : ℝ :=
  1 - 1 / Real.sqrt (d : ℝ) - q

/-- The lower tricritical endpoint `q*_d = (1 - 1 / √d) * (3 - √3) / 6` (`p*_d / q*_d = 2 + √3`). -/
noncomputable def qStarD (d : ℕ) : ℝ :=
  (1 - 1 / Real.sqrt (d : ℝ)) * (3 - Real.sqrt 3) / 6

/-- The upper tricritical endpoint `p*_d = (1 - 1 / √d) * (3 + √3) / 6` (`p*_d / q*_d = 2 + √3`). -/
noncomputable def pStarD (d : ℕ) : ℝ :=
  (1 - 1 / Real.sqrt (d : ℝ)) * (3 + Real.sqrt 3) / 6

/-- The exact critical threshold `p_crit^{(d)}(q)` for fixed `q` on the complete `d`-ary tree. -/
noncomputable def pCritD (d : ℕ) (q : ℝ) : ℝ :=
  sSup { p : ℝ | 0 ≤ p ∧ p ≤ 1 - q ∧ EstimableD d p q }

lemma sqrt_d_gt_one {d : ℕ} (hd : 2 ≤ d) : 1 < Real.sqrt (d : ℝ) := by
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ < Real.sqrt (d : ℝ) := Real.sqrt_lt_sqrt (by norm_num) hd1

lemma one_sub_inv_sqrt_d_pos {d : ℕ} (hd : 2 ≤ d) : 0 < 1 - 1 / Real.sqrt (d : ℝ) := by
  have h1 := sqrt_d_gt_one hd
  have hinv : 1 / Real.sqrt (d : ℝ) < 1 := (div_lt_one (by linarith)).mpr h1
  linarith

lemma sqrt3_bounds : (173 / 100 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 174 / 100 := by
  constructor
  · have h : (173 / 100 : ℝ) ^ 2 < 3 := by norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  · have h : (3 : ℝ) < (174 / 100 : ℝ) ^ 2 := by norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]

lemma pStarD_add_qStarD (d : ℕ) : pStarD d + qStarD d = 1 - 1 / Real.sqrt (d : ℝ) := by
  unfold pStarD qStarD; ring

lemma qStarD_pos {d : ℕ} (hd : 2 ≤ d) : 0 < qStarD d := by
  unfold qStarD
  have h1 := one_sub_inv_sqrt_d_pos hd
  have h3 := sqrt3_bounds.2
  nlinarith

lemma pStarD_pos {d : ℕ} (hd : 2 ≤ d) : 0 < pStarD d := by
  unfold pStarD
  have h1 := one_sub_inv_sqrt_d_pos hd
  have h3 := sqrt3_bounds.1
  nlinarith

lemma qStarD_lt_pStarD {d : ℕ} (hd : 2 ≤ d) : qStarD d < pStarD d := by
  unfold qStarD pStarD
  have h1 := one_sub_inv_sqrt_d_pos hd
  have h3 := sqrt3_bounds.1
  nlinarith

lemma pStarD_eq_ratio_mul_qStarD (d : ℕ) : pStarD d = (2 + Real.sqrt 3) * qStarD d := by
  unfold pStarD qStarD
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : 3 + Real.sqrt 3 = (2 + Real.sqrt 3) * (3 - Real.sqrt 3) := by nlinarith
  calc (1 - 1 / Real.sqrt (d : ℝ)) * (3 + Real.sqrt 3) / 6
        = (1 - 1 / Real.sqrt (d : ℝ)) * ((2 + Real.sqrt 3) * (3 - Real.sqrt 3)) / 6 := by rw [h3]
    _ = (2 + Real.sqrt 3) * ((1 - 1 / Real.sqrt (d : ℝ)) * (3 - Real.sqrt 3) / 6) := by ring

lemma ks_quad_pos_of_lt_qStarD {d : ℕ} (_hd : 2 ≤ d) {q : ℝ} (hq0 : 0 < q) (hq_lt : q < qStarD d) :
    0 < (pKS_D d q) ^ 2 - 4 * pKS_D d q * q + q ^ 2 := by
  have hp_gt : (2 + Real.sqrt 3) * q < pKS_D d q := by
    have hsum : pStarD d + qStarD d = 1 - 1 / Real.sqrt (d : ℝ) := pStarD_add_qStarD d
    have hrat : pStarD d = (2 + Real.sqrt 3) * qStarD d := pStarD_eq_ratio_mul_qStarD d
    have h3 : 0 < Real.sqrt 3 := by linarith [sqrt3_bounds.1]
    unfold pKS_D
    nlinarith
  have hp_gt2 : (2 - Real.sqrt 3) * q < pKS_D d q := by
    have h3 : 0 < Real.sqrt 3 := by linarith [sqrt3_bounds.1]
    nlinarith
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hfac : (pKS_D d q - (2 + Real.sqrt 3) * q) * (pKS_D d q - (2 - Real.sqrt 3) * q) =
      (pKS_D d q) ^ 2 - 4 * pKS_D d q * q + q ^ 2 := by
    nlinarith
  rw [← hfac]
  exact mul_pos (by linarith) (by linarith)

lemma pKS_D_pos_of_lt {d : ℕ} {q : ℝ} (hq_lt : q < 1 - 1 / Real.sqrt (d : ℝ)) :
    0 < pKS_D d q := by
  unfold pKS_D; linarith

lemma pKS_D_add_q_lt_one {d : ℕ} (hd : 2 ≤ d) (q : ℝ) : pKS_D d q + q < 1 := by
  unfold pKS_D
  have h1 : 0 < 1 / Real.sqrt (d : ℝ) := div_pos one_pos (by linarith [sqrt_d_gt_one hd])
  linarith

lemma d_mul_theta_sq_on_pKS {d : ℕ} (hd : 2 ≤ d) (q : ℝ) :
    (d : ℝ) * (1 - pKS_D d q - q) ^ 2 = 1 := by
  unfold pKS_D
  have hθ : 1 - (1 - 1 / Real.sqrt (d : ℝ) - q) - q = 1 / Real.sqrt (d : ℝ) := by ring
  rw [hθ, div_pow, one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (d : ℝ))]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  field_simp [hd0]

/-! ### Part II: Continuity of Channel Parameters -/

private lemma continuousAt_statU {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) :
    ContinuousAt (fun x : ℝ => statU x q) p := by
  unfold statU
  exact ((continuousAt_id.add continuousAt_const).pow 2).div
    (continuousAt_id.mul continuousAt_const) (mul_pos hp0 hq0).ne'

private lemma continuousAt_statT {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) :
    ContinuousAt (fun x : ℝ => statT x q) p := by
  have h : (fun x : ℝ => statT x q) =ᶠ[nhds p] (fun x : ℝ => (x - q) / Real.sqrt (x * q)) := by
    filter_upwards [eventually_gt_nhds hp0] with x hx
    exact statT_eq_ratio hx hq0
  refine ContinuousAt.congr ?_ h.symm
  exact (continuousAt_id.sub continuousAt_const).div
    ((continuousAt_id.mul continuousAt_const).sqrt)
    (Real.sqrt_pos.mpr (mul_pos hp0 hq0)).ne'

/-! ### Part III: Four Elementary Binary-Star Lemmas on Abstract Finite Measures -/

/-- Exact degree-4 zero-mean gauge `g₄(t, z) = 4 z^3 + 4 t z^4 - 3 z^5`. -/
def gaugeG4 (t z : ℝ) : ℝ :=
  4 * z ^ 3 + 4 * t * z ^ 4 - 3 * z ^ 5

/-- Exact 5-term degree-4 factored kernel `Q₄(t, x, y)`. -/
def kernQ4 (t x y : ℝ) : ℝ :=
  let D := 1 + x * y
  let v := t - x - y
  6 * D ^ 4 + 12 * D ^ 3 * t * v + 6 * D ^ 2 * (t ^ 2 - 2 * D) * v ^ 2 -
    4 * D * (2 * D + 1) * t * v ^ 3 + (3 * D ^ 2 + 2 * D + 1) * v ^ 4

/-- Bridge between numerator polynomial `kernQ4` and rational `PostEdgeLadderAllD.kernQ4`. -/
private lemma kernQ4_div_eq (t x y : ℝ) :
    kernQ4 t x y / (1 + x * y) ^ 3 = PostEdgeLadderAllD.kernQ4 t x y := by
  unfold kernQ4 PostEdgeLadderAllD.kernQ4; congr 1; ring

/-- Uniform elementary upper bound `kernQ4 t x y ≤ 54 * u^4`. -/
private lemma kernQ4_le {t x y u : ℝ} (hu : 1 ≤ u) (hD0 : 0 ≤ 1 + x * y) (hDu : 1 + x * y ≤ u)
    (ht : |t| ≤ Real.sqrt u) (hv : |t - x - y| ≤ Real.sqrt u) :
    kernQ4 t x y ≤ 54 * u ^ 4 := by
  set D := 1 + x * y; set v := t - x - y
  have hu0 : 0 ≤ u := by linarith
  have hsu2 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu0
  have ht2 : t ^ 2 ≤ u := by
    rw [← sq_abs t, ← hsu2]; exact sq_le_sq' (by linarith [abs_nonneg t]) ht
  have hv2 : v ^ 2 ≤ u := by
    rw [← sq_abs v, ← hsu2]; exact sq_le_sq' (by linarith [abs_nonneg v]) hv
  have htv : |t * v| ≤ u := by
    rw [abs_mul, ← hsu2, sq]; exact mul_le_mul ht hv (abs_nonneg v) (Real.sqrt_nonneg u)
  have hD2 : D ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hD0 hDu 2
  have hD3 : D ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hD0 hDu 3
  have hD4 : D ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ hD0 hDu 4
  have h2 : 12 * D ^ 3 * t * v ≤ 12 * u ^ 4 := by
    have hle := mul_le_mul_of_nonneg_left ((le_abs_self _).trans htv)
      (show 0 ≤ 12 * D ^ 3 by positivity)
    nlinarith only [hle, hD3, hu0]
  have h3 : 6 * D ^ 2 * (t ^ 2 - 2 * D) * v ^ 2 ≤ 6 * u ^ 4 := by
    have hprod : D ^ 2 * v ^ 2 ≤ u ^ 3 := by
      have hm := mul_le_mul hD2 hv2 (sq_nonneg v) (sq_nonneg u)
      linarith only [hm, show u ^ 2 * u = u ^ 3 by ring]
    have hle := mul_le_mul_of_nonneg_left (show t ^ 2 - 2 * D ≤ u by linarith only [ht2, hD0])
      (show 0 ≤ 6 * D ^ 2 * v ^ 2 by positivity)
    nlinarith only [hle, hprod, hu0]
  have h4 : -(4 * D * (2 * D + 1) * t * v ^ 3) ≤ 12 * u ^ 4 := by
    have habs : |t * v ^ 3| ≤ u ^ 2 := by
      rw [show t * v ^ 3 = (t * v) * v ^ 2 by ring, abs_mul, abs_of_nonneg (sq_nonneg v)]
      have hm := mul_le_mul htv hv2 (sq_nonneg v) hu0
      linarith only [hm, show u * u = u ^ 2 by ring]
    have hneg : -(t * v ^ 3) ≤ u ^ 2 := by linarith only [neg_le_abs (t * v ^ 3), habs]
    have hcoef : 4 * D * (2 * D + 1) ≤ 12 * u ^ 2 := by nlinarith only [hu, hD0, hDu, hD2]
    have hle := mul_le_mul_of_nonneg_left hneg (show 0 ≤ 4 * D * (2 * D + 1) by positivity)
    nlinarith only [hle, hcoef, sq_nonneg u]
  have h5 : (3 * D ^ 2 + 2 * D + 1) * v ^ 4 ≤ 6 * u ^ 4 := by
    have hcoef : 3 * D ^ 2 + 2 * D + 1 ≤ 6 * u ^ 2 := by nlinarith only [hu, hD0, hDu, hD2]
    have hv4 : v ^ 4 ≤ u ^ 2 := by
      rw [show v ^ 4 = (v ^ 2) ^ 2 by ring]; exact pow_le_pow_left₀ (sq_nonneg v) hv2 2
    have hm := mul_le_mul hcoef hv4 (by positivity) (by positivity)
    linarith only [hm, show 6 * u ^ 2 * u ^ 2 = 6 * u ^ 4 by ring]
  have hu4 : 0 ≤ u ^ 4 := by positivity
  unfold kernQ4; dsimp only
  change 6 * D ^ 4 + 12 * D ^ 3 * t * v + 6 * D ^ 2 * (t ^ 2 - 2 * D) * v ^ 2 -
      4 * D * (2 * D + 1) * t * v ^ 3 + (3 * D ^ 2 + 2 * D + 1) * v ^ 4 ≤ 54 * u ^ 4
  linarith [hD4, h2, h3, h4, h5, hu4]

/-- **Binary-Star Lemma B1 (3-Line Sum-of-Squares Tower Monotonicity):**
`V(A ⋆ B) ≥ V(A)` for any two independent zero-mean finite distributions with `1 + xA xB > 0`. -/
private lemma merge2_M2_ge_left {α β : Type*} [Fintype α] [Fintype β]
    (t : ℝ) (μA xA : α → ℝ) (μB xB : β → ℝ)
    (hμA : ∀ a, 0 ≤ μA a) (hμB : ∀ b, 0 ≤ μB b)
    (hB1 : ∑ b, μB b = 1) (hB0 : ∑ b, μB b * xB b = 0)
    (hD : ∀ a b, 0 < 1 + xA a * xB b) :
    ∑ a, μA a * xA a ^ 2 ≤
      ∑ a, ∑ b, μA a * μB b * mergeD (xA a) (xB b) * mergeX t (xA a) (xB b) ^ 2 := by
  have hinner : ∀ a : α,
      xA a ^ 2 ≤ ∑ b : β, μB b * mergeD (xA a) (xB b) * mergeX t (xA a) (xB b) ^ 2 := by
    intro a
    set x := xA a
    have hnn : 0 ≤ ∑ b : β, μB b * (1 + x * xB b) * (mergeX t x (xB b) - x) ^ 2 :=
      Finset.sum_nonneg fun b _ => mul_nonneg (mul_nonneg (hμB b) (hD a b).le) (sq_nonneg _)
    have hexp : ∑ b : β, μB b * (1 + x * xB b) * (mergeX t x (xB b) - x) ^ 2 =
        (∑ b : β, μB b * mergeD x (xB b) * mergeX t x (xB b) ^ 2) - x ^ 2 := by
      have hterm : ∀ b : β,
          μB b * (1 + x * xB b) * (mergeX t x (xB b) - x) ^ 2 =
            μB b * mergeD x (xB b) * mergeX t x (xB b) ^ 2 -
              2 * x * (μB b * (x + xB b + t * x * xB b)) +
              x ^ 2 * (μB b * (1 + x * xB b)) := fun b => by
        have hDb : 1 + x * xB b ≠ 0 := (hD a b).ne'
        unfold mergeD mergeX
        field_simp [hDb]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hN : ∑ b : β, μB b * (x + xB b + t * x * xB b) = x := by
        have : ∑ b : β, μB b * (x + xB b + t * x * xB b) =
            x * (∑ b, μB b) + (1 + t * x) * (∑ b, μB b * xB b) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ => by ring
        rw [this, hB1, hB0]; ring
      have hDsum : ∑ b : β, μB b * (1 + x * xB b) = 1 := by
        have : ∑ b : β, μB b * (1 + x * xB b) = (∑ b, μB b) + x * (∑ b, μB b * xB b) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ => by ring
        rw [this, hB1, hB0]; ring
      rw [hN, hDsum]; ring
    linarith
  calc ∑ a : α, μA a * xA a ^ 2
        ≤ ∑ a : α, μA a * (∑ b : β, μB b * mergeD (xA a) (xB b) * mergeX t (xA a) (xB b) ^ 2) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hinner a) (hμA a)
    _ = ∑ a : α, ∑ b : β, μA a * μB b * mergeD (xA a) (xB b) * mergeX t (xA a) (xB b) ^ 2 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring

/-- Elementary AM–GM helper: `c^2 ≤ a * b` with `0 ≤ a, b` implies `2 * c ≤ a + b`. -/
private lemma two_mul_le_add_of_sq_le {c a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : c ^ 2 ≤ a * b) : 2 * c ≤ a + b := by
  have h1 : (2 * c) ^ 2 ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  nlinarith

/-- Standalone 7-term expectation identity for the minorant `N^2 (1 - x y)` on independent
mean-zero finite measures. -/
private lemma merge2_seven_term_id {α β : Type*} [Fintype α] [Fintype β]
    (t : ℝ) (μA xA : α → ℝ) (μB xB : β → ℝ)
    (hA1 : ∑ a, μA a = 1) (hA0 : ∑ a, μA a * xA a = 0)
    (hB1 : ∑ b, μB b = 1) (hB0 : ∑ b, μB b * xB b = 0) :
    ∑ a, ∑ b, μA a * μB b * ((xA a + xB b + t * xA a * xB b) ^ 2 * (1 - xA a * xB b)) =
      (∑ a, μA a * xA a ^ 2) + (∑ b, μB b * xB b ^ 2) +
      (t ^ 2 - 2) * (∑ a, μA a * xA a ^ 2) * (∑ b, μB b * xB b ^ 2) -
      2 * t * ((∑ a, μA a * xA a ^ 3) * (∑ b, μB b * xB b ^ 2) +
               (∑ a, μA a * xA a ^ 2) * (∑ b, μB b * xB b ^ 3)) -
      t ^ 2 * (∑ a, μA a * xA a ^ 3) * (∑ b, μB b * xB b ^ 3) := by
  have hpoly : ∀ a b,
      μA a * μB b * ((xA a + xB b + t * xA a * xB b) ^ 2 * (1 - xA a * xB b)) =
        (μA a * xA a ^ 2) * μB b + μA a * (μB b * xB b ^ 2) +
        (t ^ 2 - 2) * ((μA a * xA a ^ 2) * (μB b * xB b ^ 2)) -
        (2 * t) * ((μA a * xA a ^ 3) * (μB b * xB b ^ 2)) -
        (2 * t) * ((μA a * xA a ^ 2) * (μB b * xB b ^ 3)) -
        t ^ 2 * ((μA a * xA a ^ 3) * (μB b * xB b ^ 3)) +
        2 * ((μA a * xA a) * (μB b * xB b)) +
        (2 * t) * ((μA a * xA a ^ 2) * (μB b * xB b)) +
        (2 * t) * ((μA a * xA a) * (μB b * xB b ^ 2)) -
        (μA a * xA a ^ 3) * (μB b * xB b) -
        (μA a * xA a) * (μB b * xB b ^ 3) := fun _ _ => by ring
  simp only [hpoly, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, hA1, hA0, hB1, hB0]
  ring

/-- **Binary-Star Lemma B2 (Exact 7-Term Quadratic Boost):**
Whenever `t^2 > 2`, letting `C₁ = 8 t^2 / (t^2 - 2) + t^2 / 2`:
`V(A ⋆ B) ≥ V(A) + V(B) + (3/4)(t^2 - 2) V(A) V(B) - C₁ (M₄(A) V(B) + V(A) M₄(B))`. -/
private lemma merge2_M2_ge_boost {α β : Type*} [Fintype α] [Fintype β]
    (t : ℝ) (ht2 : 2 < t ^ 2) (μA xA : α → ℝ) (μB xB : β → ℝ)
    (hμA : ∀ a, 0 ≤ μA a) (hμB : ∀ b, 0 ≤ μB b)
    (hA1 : ∑ a, μA a = 1) (hA0 : ∑ a, μA a * xA a = 0)
    (hB1 : ∑ b, μB b = 1) (hB0 : ∑ b, μB b * xB b = 0)
    (hD : ∀ a b, 0 < 1 + xA a * xB b) :
    let VA := ∑ a, μA a * xA a ^ 2
    let VB := ∑ b, μB b * xB b ^ 2
    let FA := ∑ a, μA a * xA a ^ 4
    let FB := ∑ b, μB b * xB b ^ 4
    let C1 := 8 * t ^ 2 / (t ^ 2 - 2) + t ^ 2 / 2
    VA + VB + (3 / 4) * (t ^ 2 - 2) * VA * VB - C1 * (FA * VB + VA * FB) ≤
      ∑ a, ∑ b, μA a * μB b * mergeD (xA a) (xB b) * mergeX t (xA a) (xB b) ^ 2 := by
  set VA := ∑ a, μA a * xA a ^ 2
  set VB := ∑ b, μB b * xB b ^ 2
  set M3A := ∑ a, μA a * xA a ^ 3
  set M3B := ∑ b, μB b * xB b ^ 3
  set FA := ∑ a, μA a * xA a ^ 4
  set FB := ∑ b, μB b * xB b ^ 4
  set C1 := 8 * t ^ 2 / (t ^ 2 - 2) + t ^ 2 / 2
  have hVA : 0 ≤ VA := Finset.sum_nonneg fun a _ => mul_nonneg (hμA a) (sq_nonneg _)
  have hVB : 0 ≤ VB := Finset.sum_nonneg fun b _ => mul_nonneg (hμB b) (sq_nonneg _)
  have hFA : 0 ≤ FA := Finset.sum_nonneg fun a _ => mul_nonneg (hμA a) (by positivity)
  have hFB : 0 ≤ FB := Finset.sum_nonneg fun b _ => mul_nonneg (hμB b) (by positivity)
  have hpt : ∀ a b,
      μA a * μB b * ((xA a + xB b + t * xA a * xB b) ^ 2 * (1 - xA a * xB b)) ≤
      μA a * μB b * mergeD (xA a) (xB b) * mergeX t (xA a) (xB b) ^ 2 := fun a b => by
    have hDb : 0 < 1 + xA a * xB b := hD a b
    have hdiff : mergeD (xA a) (xB b) * mergeX t (xA a) (xB b) ^ 2 -
        (xA a + xB b + t * xA a * xB b) ^ 2 * (1 - xA a * xB b) =
        (xA a + xB b + t * xA a * xB b) ^ 2 * (xA a * xB b) ^ 2 / (1 + xA a * xB b) := by
      unfold mergeD mergeX
      field_simp [hDb.ne']; ring
    have hrem : 0 ≤ (xA a + xB b + t * xA a * xB b) ^ 2 * (xA a * xB b) ^ 2 / (1 + xA a * xB b) :=
      div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hDb.le
    have hμ : 0 ≤ μA a * μB b := mul_nonneg (hμA a) (hμB b)
    nlinarith
  have hsum_le :
      ∑ a, ∑ b, μA a * μB b * ((xA a + xB b + t * xA a * xB b) ^ 2 * (1 - xA a * xB b)) ≤
      ∑ a, ∑ b, μA a * μB b * mergeD (xA a) (xB b) * mergeX t (xA a) (xB b) ^ 2 :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt a b
  have h7 := merge2_seven_term_id t μA xA μB xB hA1 hA0 hB1 hB0
  rw [h7] at hsum_le
  have hcsA : M3A ^ 2 ≤ VA * FA := moment3_sq_le_moment2_mul_moment4 μA xA hμA
  have hcsB : M3B ^ 2 ≤ VB * FB := moment3_sq_le_moment2_mul_moment4 μB xB hμB
  have hden : 0 < t ^ 2 - 2 := by linarith
  have ham_M3 : ∀ V M3 F : ℝ, 0 ≤ V → 0 ≤ F → M3 ^ 2 ≤ V * F →
      2 * (t * M3) ≤ (t ^ 2 - 2) / 8 * V + 8 * t ^ 2 / (t ^ 2 - 2) * F := fun V M3 F hV hF hcs =>
    two_mul_le_add_of_sq_le (by positivity) (by positivity) (by
      rw [show ((t ^ 2 - 2) / 8 * V) * (8 * t ^ 2 / (t ^ 2 - 2) * F) = t ^ 2 * (V * F) by
        field_simp [hden.ne']]
      nlinarith [sq_nonneg t])
  have h1 : 2 * t * (M3A * VB) ≤ (1 / 8) * (t ^ 2 - 2) * VA * VB +
      (8 * t ^ 2 / (t ^ 2 - 2)) * FA * VB := by
    have := mul_le_mul_of_nonneg_right (ham_M3 VA M3A FA hVA hFA hcsA) hVB; linarith
  have h2 : 2 * t * (VA * M3B) ≤ (1 / 8) * (t ^ 2 - 2) * VA * VB +
      (8 * t ^ 2 / (t ^ 2 - 2)) * VA * FB := by
    have := mul_le_mul_of_nonneg_left (ham_M3 VB M3B FB hVB hFB hcsB) hVA; linarith
  have h3 : t ^ 2 * M3A * M3B ≤ (t ^ 2 / 2) * (FA * VB + VA * FB) := by
    have hprod : (M3A * M3B) ^ 2 ≤ (FA * VB) * (VA * FB) := by
      calc (M3A * M3B) ^ 2 = M3A ^ 2 * M3B ^ 2 := by ring
        _ ≤ (VA * FA) * (VB * FB) := mul_le_mul hcsA hcsB (sq_nonneg _) (mul_nonneg hVA hFA)
        _ = (FA * VB) * (VA * FB) := by ring
    have ham := two_mul_le_add_of_sq_le (mul_nonneg hFA hVB) (mul_nonneg hVA hFB) hprod
    nlinarith [sq_nonneg t]
  dsimp only [C1]
  linarith [hsum_le, h1, h2, h3]

/-! ### Part IV: Pointwise Domain & Kernel Bounds Along the Linear Ladder -/

/-- Pointwise domain bounds on `1 + x y`, `t - x - y`, `kernQ2`, and `kernQ4 / D^3`. -/
private lemma ladder_domain_bounds {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n k : ℕ) (a : LadderState d n k) (b : DTree d n) :
    1 - (1 - p - q) ≤ 1 + ladderX d p q n k a * edgeX d p q n b ∧
    1 + ladderX d p q n k a * edgeX d p q n b ≤ statU p q ∧
    |statT p q - ladderX d p q n k a - edgeX d p q n b| ≤ Real.sqrt (statU p q) ∧
    kernQ2 (statT p q) (ladderX d p q n k a) (edgeX d p q n b) ≤ statU p q / (1 - (1 - p - q)) ∧
    kernQ4 (statT p q) (ladderX d p q n k a) (edgeX d p q n b) /
      (1 + ladderX d p q n k a * edgeX d p q n b) ^ 3 ≤
      54 * statU p q ^ 4 / (1 - (1 - p - q)) ^ 3 := by
  set θ := 1 - p - q; set x := ladderX d p q n k a; set y := edgeX d p q n b
  set α := Real.sqrt (p / q)
  have hθ0 : 0 < θ := by dsimp [θ]; linarith
  have hθ1 : θ < 1 := by dsimp [θ]; linarith
  have h1mθ : 0 < 1 - θ := by linarith
  have ⟨hα_pos, hinv, ht_eq, hu_eq⟩ := alpha_channel_ids hp0 hq0
  have hα : 0 < α := hα_pos
  have hsu_eq : α + 1 / α = Real.sqrt (statU p q) := by
    rw [← Real.sqrt_sq (add_nonneg hα.le (div_pos one_pos hα).le), hu_eq]
  have ⟨hx_lo, hx_hi⟩ := ladderX_bounds (d := d) hp0 hq0 hpq n k a
  have ⟨hy_lo, hy_hi⟩ := edgeX_bounds_general (d := d) hp0 hq0 hpq n b
  rw [← hinv] at hx_lo hy_lo
  have hkq := kernQ2_le_of_interval (x := x) (y := y) hα hθ0 hθ1 zero_lt_one le_rfl
    (by rw [neg_div]; exact hx_lo) (by simpa using hx_hi)
    (by rw [show -θ / α = -θ * (1 / α) by ring]; exact hy_lo) hy_hi
  rw [ht_eq, hu_eq, one_mul] at hkq
  have hy_lo' : -(1 / α) ≤ y := by nlinarith [div_pos one_pos hα]
  have hy_hi' : y ≤ α := by nlinarith
  have hD_hi : 1 + x * y ≤ statU p q := by
    have hsq : ∀ z : ℝ, -(1 / α) ≤ z → z ≤ α → z ^ 2 ≤ α ^ 2 + 1 / α ^ 2 := fun z h1 h2 => by
      have : (z + 1 / α) * (α - z) ≥ 0 := mul_nonneg (by linarith) (by linarith)
      have : α * (1 / α) = 1 := by field_simp [hα.ne']
      rcases le_total 0 z with hz | hz <;> nlinarith [sq_nonneg α, sq_nonneg (1 / α),
        show (1 / α) ^ 2 = 1 / α ^ 2 by ring]
    have hxy : x * y ≤ α ^ 2 + 1 / α ^ 2 := by
      nlinarith [sq_nonneg (x - y), hsq x hx_lo hx_hi, hsq y hy_lo' hy_hi']
    have hu_sum : statU p q = α ^ 2 + 1 / α ^ 2 + 2 := by
      rw [← hu_eq]; change (α + 1 / α) ^ 2 = _; field_simp [hα.ne']; ring
    linarith
  have hv_abs : |statT p q - x - y| ≤ Real.sqrt (statU p q) := by
    rw [← ht_eq, ← hsu_eq, abs_le]; constructor <;> linarith
  have hQ4 : kernQ4 (statT p q) x y / (1 + x * y) ^ 3 ≤ 54 * statU p q ^ 4 / (1 - θ) ^ 3 := by
    have hu1 : 1 ≤ statU p q := by linarith [statU_ge_four hp0 hq0]
    have hnum := kernQ4_le hu1 (by linarith [hkq.1]) hD_hi (statT_abs_le_sqrt_statU hp0 hq0) hv_abs
    have hD3 : (1 - θ) ^ 3 ≤ (1 + x * y) ^ 3 := pow_le_pow_left₀ h1mθ.le hkq.1 3
    exact le_trans (div_le_div_of_nonneg_right hnum (pow_pos (by linarith [hkq.1]) 3).le)
      (div_le_div_of_nonneg_left (by positivity) (pow_pos h1mθ 3) hD3)
  exact ⟨hkq.1, hD_hi, hv_abs, hkq.2, hQ4⟩

/-! ### Part V: All-`d` One-Step Moment Inequalities (`V_{n+1}` Lower & `F_{n+1}` Upper) -/

/-- Exact binary-star ladder constants for all `d ≥ 2` on the curved wing `p^2 - 4pq + q^2 > 0`. -/
noncomputable def wingC2 (p q : ℝ) : ℝ := statU p q / (1 - (1 - p - q))
noncomputable def wingC4 (p q : ℝ) : ℝ := 54 * statU p q ^ 4 / (1 - (1 - p - q)) ^ 3
noncomputable def wingC1 (p q : ℝ) : ℝ :=
  8 * statT p q ^ 2 / (statT p q ^ 2 - 2) + statT p q ^ 2 / 2
noncomputable def wingKappaD (d : ℕ) (p q : ℝ) : ℝ :=
  ((d : ℝ) - 1) * (1 - p - q) ^ 2 * (statT p q ^ 2 - 2) / 2
noncomputable def wingK1D (d : ℕ) (p q : ℝ) : ℝ :=
  3 * (d : ℝ) ^ 2 * (1 - p - q) ^ 2 * wingC1 p q
noncomputable def wingK2D (d : ℕ) (p q : ℝ) : ℝ :=
  (1 - p - q) ^ 4 * (d : ℝ) ^ 2 * wingC4 p q
noncomputable def wingEtaD (d : ℕ) (p q : ℝ) : ℝ :=
  min (1 / (2 * (d : ℝ) * wingC2 p q))
    (((d : ℝ) - 1) * (statT p q ^ 2 - 2) / (4 * (d : ℝ) ^ 3 * wingC1 p q * wingC4 p q))

/-- Exact Lyapunov barrier height `V_*(d, p, q) > 0`. -/
noncomputable def wingVStarD (d : ℕ) (p q : ℝ) : ℝ :=
  min (wingEtaD d p q)
    (min ((1 - p - q) ^ 2 / 2)
      (min (1 / (8 * wingK1D d p q * (1 - p - q) ^ 2 * statU p q))
        (min (wingKappaD d p q / (16 * wingK1D d p q * wingK2D d p q))
          (1 / wingKappaD d p q))))

/-- Exact allowable KS deficit `Δ_max(d, p, q) = (1/8) κ_d θ^2 V_* > 0`. -/
noncomputable def wingDeltaMaxD (d : ℕ) (p q : ℝ) : ℝ :=
  (1 / 8) * wingKappaD d p q * (1 - p - q) ^ 2 * wingVStarD d p q

private lemma wing_constants_pos {d : ℕ} (hd : 2 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hwing : 0 < p ^ 2 - 4 * p * q + q ^ 2) :
    0 < wingC2 p q ∧ 0 < wingC4 p q ∧ 0 < wingC1 p q ∧
    0 < wingKappaD d p q ∧ 0 < wingK1D d p q ∧ 0 < wingK2D d p q ∧
    0 < wingEtaD d p q ∧ 0 < wingVStarD d p q ∧ 0 < wingDeltaMaxD d p q := by
  have hθ : 0 < 1 - p - q := by linarith
  have h1mθ : 0 < 1 - (1 - p - q) := by linarith
  have hu : 0 < statU p q := statU_pos hp0 hq0
  have ht2 : 2 < statT p q ^ 2 := by
    have h := statT_sq_sub_two_eq hp0 hq0
    have hpos : 0 < (p ^ 2 - 4 * p * q + q ^ 2) / (p * q) := div_pos hwing (mul_pos hp0 hq0)
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hC2 : 0 < wingC2 p q := div_pos hu h1mθ
  have hC4 : 0 < wingC4 p q := div_pos (by positivity) (by positivity)
  have hC1 : 0 < wingC1 p q := by
    unfold wingC1
    have h1 : 0 < 8 * statT p q ^ 2 / (statT p q ^ 2 - 2) := div_pos (by nlinarith) (by linarith)
    have h2 : 0 < statT p q ^ 2 / 2 := by linarith
    linarith
  have hκ : 0 < wingKappaD d p q := by unfold wingKappaD; nlinarith [mul_pos hd1 (sq_pos_of_pos hθ)]
  have hK1 : 0 < wingK1D d p q := by unfold wingK1D; positivity
  have hK2 : 0 < wingK2D d p q := by unfold wingK2D; positivity
  have hη : 0 < wingEtaD d p q :=
    lt_min (by positivity) (div_pos (mul_pos hd1 (by linarith)) (by positivity))
  have hV : 0 < wingVStarD d p q :=
    lt_min hη (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have hΔ : 0 < wingDeltaMaxD d p q := by unfold wingDeltaMaxD; positivity
  exact ⟨hC2, hC4, hC1, hκ, hK1, hK2, hη, hV, hΔ⟩

/-- Simple induction lemma: `(1 + x)^k ≤ 1 + 2 k x` whenever `0 ≤ x` and `2 k x ≤ 1`. -/
private lemma one_add_pow_le_linear {x : ℝ} (hx : 0 ≤ x) :
    ∀ k : ℕ, 2 * (k : ℝ) * x ≤ 1 → (1 + x) ^ k ≤ 1 + 2 * (k : ℝ) * x
  | 0, _ => by simp
  | k + 1, hk => by
      have hk' : 2 * (k : ℝ) * x ≤ 1 := by
        have : (k : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_succ k
        nlinarith
      have ih := one_add_pow_le_linear hx k hk'
      rw [pow_succ]; push_cast at hk ⊢
      have h1 : (1 + x) ^ k * (1 + x) ≤ (1 + 2 * (k : ℝ) * x) * (1 + x) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have h2 : 2 * (k : ℝ) * x ^ 2 ≤ x := by nlinarith
      nlinarith

/-- Unconditional ladder monotonicity: `edgeM2 ≤ ladderMk k 2`. -/
private lemma dLadderM2_ge_base {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n : ℕ) : ∀ k : ℕ, edgeM2 d p q n ≤ ladderMk d p q n k 2
  | 0 => le_rfl
  | k + 1 => by
      have ih := dLadderM2_ge_base (d := d) hp0 hq0 hpq n k
      have h1mθ : 0 < 1 - (1 - p - q) := by linarith
      have hD : ∀ a b, 0 < 1 + ladderX d p q n k a * edgeX d p q n b := fun a b => by
        have h1 := (ladder_domain_bounds (d := d) hp0 hq0 hpq n k a b).1; linarith
      have hst := merge2_M2_ge_left (statT p q) (ladderMu d p q n k) (ladderX d p q n k)
        (edgeMu d p q n) (edgeX d p q n)
        (fun a => (ladderMu_pos (d := d) hp0 hq0 hpq n k a).le)
        (fun b => (edgeMu_pos (d := d) hp0 hq0 hpq n b).le)
        (sum_edgeMu (d := d) hp0 hq0 n) (sum_edgeMu_mul_edgeX (d := d) hp0 hq0 hpq n) hD
      rw [← ladderMk_succ_eq_merge (d := d) hp0 hq0 hpq n k 2] at hst
      exact le_trans ih hst

/-- Unconditional bounded one-step variance drop: `θ^2 V_n ≤ V_{n+1}` for all `d ≥ 1`. -/
private lemma edgeM2_succ_ge_theta_sq_mul {d : ℕ} (hd : 1 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (n : ℕ) :
    (1 - p - q) ^ 2 * edgeM2 d p q n ≤ edgeM2 d p q (n + 1) := by
  change _ ≤ edgePhiX d p q (fun x => x ^ 2) (n + 1)
  rw [edgePhiX_succ_eq_theta_pow_ladderMk (d := d) hd hp0 hq0 n 2]
  exact mul_le_mul_of_nonneg_left (dLadderM2_ge_base hp0 hq0 hpq n (d - 1)) (sq_nonneg _)

/-- Ladder `M₂` upper bound: whenever `2 d C₂ V_n ≤ 1`,
`ladderMk k 2 ≤ 2 (k + 1) V_n` for `k < d`. -/
private lemma dLadderM2_le_two_mul {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n : ℕ) (hV_C2 : 2 * (d : ℝ) * wingC2 p q * edgeM2 d p q n ≤ 1) :
    ∀ k : ℕ, k < d → ladderMk d p q n k 2 ≤ 2 * ((k + 1 : ℕ) : ℝ) * edgeM2 d p q n := by
  set V1 := edgeM2 d p q n
  have hV1 : 0 ≤ V1 := edgeM2_nonneg (d := d) hp0 hq0 hpq n
  have hC2_eq : wingC2 p q = statU p q / (p + q) := by unfold wingC2; congr 1; ring
  have hC2p : 0 < wingC2 p q := div_pos (statU_pos hp0 hq0) (by linarith)
  have hCV : 0 ≤ wingC2 p q * V1 := mul_nonneg hC2p.le hV1
  have hpow : ∀ k : ℕ, ladderMk d p q n k 2 ≤ ((k + 1 : ℕ) : ℝ) * V1 * (1 + wingC2 p q * V1) ^ k :=
    fun k => by
    induction k with
    | zero => change V1 ≤ ((0 + 1 : ℕ) : ℝ) * V1 * (1 + wingC2 p q * V1) ^ 0; simp
    | succ k ih =>
        have hst := ladderMk2_succ_le (d := d) hp0 hq0 hpq n k
        rw [← hC2_eq] at hst
        have hstep : ladderMk d p q n (k + 1) 2 ≤
            ladderMk d p q n k 2 * (1 + wingC2 p q * V1) + V1 := by linarith
        have h1le : 1 ≤ (1 + wingC2 p q * V1) ^ (k + 1) := one_le_pow₀ (by linarith)
        have hmul : ladderMk d p q n k 2 * (1 + wingC2 p q * V1) ≤
            ((k + 1 : ℕ) : ℝ) * V1 * (1 + wingC2 p q * V1) ^ (k + 1) := by
          calc _ ≤ (((k + 1 : ℕ) : ℝ) * V1 * (1 + wingC2 p q * V1) ^ k) * (1 + wingC2 p q * V1) :=
                mul_le_mul_of_nonneg_right ih (by linarith)
            _ = _ := by rw [pow_succ]; ring
        have hVle : V1 ≤ V1 * (1 + wingC2 p q * V1) ^ (k + 1) := by
          simpa using mul_le_mul_of_nonneg_left h1le hV1
        push_cast at hmul ⊢; linarith
  intro k hk
  have hk_le : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.le_of_lt hk)
  have h2kCV : 2 * (k : ℝ) * (wingC2 p q * V1) ≤ 1 := by
    have h1 : 2 * (k : ℝ) * (wingC2 p q * V1) ≤ 2 * (d : ℝ) * (wingC2 p q * V1) :=
      mul_le_mul_of_nonneg_right (by linarith) hCV
    linarith
  have hpow2 : (1 + wingC2 p q * V1) ^ k ≤ 2 :=
    (one_add_pow_le_linear hCV k h2kCV).trans (by linarith)
  calc ladderMk d p q n k 2
      ≤ ((k + 1 : ℕ) : ℝ) * V1 * (1 + wingC2 p q * V1) ^ k := hpow k
    _ ≤ ((k + 1 : ℕ) : ℝ) * V1 * 2 := mul_le_mul_of_nonneg_left hpow2 (by positivity)
    _ = 2 * ((k + 1 : ℕ) : ℝ) * V1 := by ring

/-- Ladder `M₄` upper bound: whenever `2 d C₂ V_n ≤ 1`,
`ladderMk k 4 ≤ (k + 1) F_n + C₄ (k + 1)^2 V_n^2` for `k < d`. -/
private lemma dLadderM4_le_quad {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (n : ℕ) (hV_C2 : 2 * (d : ℝ) * wingC2 p q * edgeM2 d p q n ≤ 1) :
    ∀ k : ℕ, k < d →
      ladderMk d p q n k 4 ≤ ((k + 1 : ℕ) : ℝ) * edgeM4 d p q n +
        wingC4 p q * ((k + 1 : ℕ) : ℝ) ^ 2 * edgeM2 d p q n ^ 2 := by
  set V1 := edgeM2 d p q n
  set F1 := edgeM4 d p q n
  have hV1 : 0 ≤ V1 := edgeM2_nonneg (d := d) hp0 hq0 hpq n
  have h1mθ : 0 < 1 - (1 - p - q) := by linarith
  have hC4p : 0 < wingC4 p q :=
    div_pos (by have := statU_pos hp0 hq0; positivity) (pow_pos h1mθ 3)
  intro k
  induction k with
  | zero =>
      intro _
      change F1 ≤ ((0 + 1 : ℕ) : ℝ) * F1 + wingC4 p q * ((0 + 1 : ℕ) : ℝ) ^ 2 * V1 ^ 2
      simp only [zero_add, Nat.cast_one, one_mul, one_pow, mul_one, le_add_iff_nonneg_right]
      positivity
  | succ k ih =>
      intro hk
      have hk' : k < d := Nat.lt_of_succ_lt hk
      have hih := ih hk'
      have hD4 : ladderD d p q n k 4 ≤ wingC4 p q * ladderMk d p q n k 2 * V1 := by
        rw [ladderD_eq_sum_k4 hp0 hq0 hpq n k, ← ladder_quad_sum_factor]
        exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (by rw [← kernQ4_div_eq]
                  exact (ladder_domain_bounds (d := d) hp0 hq0 hpq n k a b).2.2.2.2)
              (by positivity))
            (mul_nonneg (ladderMu_pos (d := d) hp0 hq0 hpq n k a).le
              (edgeMu_pos (d := d) hp0 hq0 hpq n b).le)
      have hstep : ladderMk d p q n (k + 1) 4 ≤
          ladderMk d p q n k 4 + F1 + wingC4 p q * ladderMk d p q n k 2 * V1 := by
        unfold ladderD at hD4
        change ladderMk d p q n (k + 1) 4 - ladderMk d p q n k 4 - F1 ≤ _ at hD4
        linarith
      have h2k := dLadderM2_le_two_mul hp0 hq0 hpq n hV_C2 k hk'
      have hmul : wingC4 p q * ladderMk d p q n k 2 * V1 ≤
          wingC4 p q * (2 * ((k + 1 : ℕ) : ℝ)) * V1 ^ 2 := by
        calc wingC4 p q * ladderMk d p q n k 2 * V1
            = (wingC4 p q * V1) * ladderMk d p q n k 2 := by ring
          _ ≤ (wingC4 p q * V1) * (2 * ((k + 1 : ℕ) : ℝ) * V1) :=
                mul_le_mul_of_nonneg_left h2k (mul_nonneg hC4p.le hV1)
          _ = wingC4 p q * (2 * ((k + 1 : ℕ) : ℝ)) * V1 ^ 2 := by ring
      have hsq_gap : ((k + 1 : ℕ) : ℝ) ^ 2 + 2 * ((k + 1 : ℕ) : ℝ) ≤
          ((k + 1 + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
      have hC4V2 : 0 ≤ wingC4 p q * V1 ^ 2 := mul_nonneg hC4p.le (sq_nonneg V1)
      have hquad : wingC4 p q * ((k + 1 : ℕ) : ℝ) ^ 2 * V1 ^ 2 +
          wingC4 p q * (2 * ((k + 1 : ℕ) : ℝ)) * V1 ^ 2 ≤
          wingC4 p q * ((k + 1 + 1 : ℕ) : ℝ) ^ 2 * V1 ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hsq_gap hC4V2; linarith
      push_cast at hih hquad hmul ⊢
      linarith only [hstep, hih, hmul, hquad]

/-- Ladder `M₂` quadratic boost lower bound for `k < d`. -/
private lemma dLadderM2_ge_boost {d : ℕ} (hd : 2 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hwing : 0 < p ^ 2 - 4 * p * q + q ^ 2)
    (n : ℕ) (hV_C2 : 2 * (d : ℝ) * wingC2 p q * edgeM2 d p q n ≤ 1) :
    ∀ k : ℕ, k < d →
      ((k + 1 : ℕ) : ℝ) * edgeM2 d p q n +
        (k : ℝ) * ((3 / 4) * (statT p q ^ 2 - 2)) * edgeM2 d p q n ^ 2 -
        3 * (k : ℝ) * (d : ℝ) * wingC1 p q * edgeM2 d p q n * edgeM4 d p q n -
        (k : ℝ) * (d : ℝ) ^ 2 * wingC1 p q * wingC4 p q * edgeM2 d p q n ^ 3 ≤
      ladderMk d p q n k 2 := by
  set V1 := edgeM2 d p q n
  set F1 := edgeM4 d p q n
  have hV1 : 0 ≤ V1 := edgeM2_nonneg (d := d) hp0 hq0 hpq n
  have hF1 : 0 ≤ F1 := edgeM4_nonneg (d := d) hp0 hq0 hpq n
  have ht2 : 2 < statT p q ^ 2 := by
    have h := statT_sq_sub_two_eq hp0 hq0
    have hpos : 0 < (p ^ 2 - 4 * p * q + q ^ 2) / (p * q) := div_pos hwing (mul_pos hp0 hq0)
    linarith
  have ⟨_, hC4p, hC1p, _, _, _, _, _, _⟩ := wing_constants_pos hd hp0 hq0 hpq hwing
  have h1mθ : 0 < 1 - (1 - p - q) := by linarith
  intro k
  induction k with
  | zero =>
      intro _
      change ((0 + 1 : ℕ) : ℝ) * V1 + (0 : ℝ) * ((3 / 4) * (statT p q ^ 2 - 2)) * V1 ^ 2 -
        3 * (0 : ℝ) * (d : ℝ) * wingC1 p q * V1 * F1 -
        (0 : ℝ) * (d : ℝ) ^ 2 * wingC1 p q * wingC4 p q * V1 ^ 3 ≤ V1
      simp
  | succ k ih =>
      intro hk
      have hk' : k < d := Nat.lt_of_succ_lt hk
      have hih := ih hk'
      have ⟨hA1, hA0⟩ := ladderMu_sum_and_mean (d := d) hp0 hq0 hpq n k
      have hD : ∀ a b, 0 < 1 + ladderX d p q n k a * edgeX d p q n b := fun a b => by
        have h1 := (ladder_domain_bounds (d := d) hp0 hq0 hpq n k a b).1; linarith
      have hboost := merge2_M2_ge_boost (statT p q) ht2 (ladderMu d p q n k) (ladderX d p q n k)
        (edgeMu d p q n) (edgeX d p q n)
        (fun a => (ladderMu_pos (d := d) hp0 hq0 hpq n k a).le)
        (fun b => (edgeMu_pos (d := d) hp0 hq0 hpq n b).le)
        hA1 hA0 (sum_edgeMu (d := d) hp0 hq0 n) (sum_edgeMu_mul_edgeX (d := d) hp0 hq0 hpq n) hD
      rw [← ladderMk_succ_eq_merge (d := d) hp0 hq0 hpq n k 2] at hboost
      have hstep : ladderMk d p q n k 2 + V1 +
          (3 / 4) * (statT p q ^ 2 - 2) * ladderMk d p q n k 2 * V1 -
          wingC1 p q * (ladderMk d p q n k 4 * V1 + ladderMk d p q n k 2 * F1) ≤
          ladderMk d p q n (k + 1) 2 := hboost
      have hk_d : ((k + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.le_of_lt hk)
      have hge1 : V1 ≤ ladderMk d p q n k 2 := dLadderM2_ge_base hp0 hq0 hpq n k
      have hle2 : ladderMk d p q n k 2 ≤ 2 * ((k + 1 : ℕ) : ℝ) * V1 :=
        dLadderM2_le_two_mul hp0 hq0 hpq n hV_C2 k hk'
      have hF4 : ladderMk d p q n k 4 ≤
          ((k + 1 : ℕ) : ℝ) * F1 + wingC4 p q * ((k + 1 : ℕ) : ℝ) ^ 2 * V1 ^ 2 :=
        dLadderM4_le_quad hp0 hq0 hpq n hV_C2 k hk'
      have hboost_quad : (3 / 4) * (statT p q ^ 2 - 2) * V1 ^ 2 ≤
          (3 / 4) * (statT p q ^ 2 - 2) * ladderMk d p q n k 2 * V1 := by
        have hc : 0 ≤ (3 / 4) * (statT p q ^ 2 - 2) * V1 := mul_nonneg (by linarith) hV1
        have := mul_le_mul_of_nonneg_left hge1 hc; linarith
      have herr1 : ladderMk d p q n k 4 * V1 ≤
          (d : ℝ) * F1 * V1 + wingC4 p q * (d : ℝ) ^ 2 * V1 ^ 3 := by
        have hk_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hsq : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by nlinarith
        have hA : ((k + 1 : ℕ) : ℝ) * F1 ≤ (d : ℝ) * F1 := mul_le_mul_of_nonneg_right hk_d hF1
        have hB : wingC4 p q * ((k + 1 : ℕ) : ℝ) ^ 2 * V1 ^ 2 ≤
            wingC4 p q * (d : ℝ) ^ 2 * V1 ^ 2 := by
          have := mul_le_mul_of_nonneg_left hsq (mul_nonneg hC4p.le (sq_nonneg V1)); linarith
        calc ladderMk d p q n k 4 * V1
            ≤ ((d : ℝ) * F1 + wingC4 p q * (d : ℝ) ^ 2 * V1 ^ 2) * V1 :=
              mul_le_mul_of_nonneg_right (by linarith) hV1
          _ = (d : ℝ) * F1 * V1 + wingC4 p q * (d : ℝ) ^ 2 * V1 ^ 3 := by ring
      have herr2 : ladderMk d p q n k 2 * F1 ≤ 2 * (d : ℝ) * V1 * F1 := by
        have hA : 2 * ((k + 1 : ℕ) : ℝ) * V1 ≤ 2 * (d : ℝ) * V1 := by
          have := mul_le_mul_of_nonneg_right hk_d (show 0 ≤ 2 * V1 by linarith); linarith
        calc ladderMk d p q n k 2 * F1 ≤ (2 * (d : ℝ) * V1) * F1 :=
              mul_le_mul_of_nonneg_right (hle2.trans hA) hF1
          _ = 2 * (d : ℝ) * V1 * F1 := by ring
      have herr_C1 : wingC1 p q * (ladderMk d p q n k 4 * V1 + ladderMk d p q n k 2 * F1) ≤
          wingC1 p q * (3 * (d : ℝ) * V1 * F1 + (d : ℝ) ^ 2 * wingC4 p q * V1 ^ 3) :=
        mul_le_mul_of_nonneg_left (by linarith) hC1p.le
      push_cast at hih ⊢
      linarith only [hstep, hih, hboost_quad, herr_C1]

/-- One-generation all-`d` ladder inequalities:
1. Unconditional bounded one-step drop: `θ^2 V_n ≤ V_{n+1}`.
2. Whenever `V_n ≤ wingEtaD d p q`, `d θ^2 ≤ 1`, and `p^2 - 4pq + q^2 > 0`:
   - `F_{n+1} ≤ (1/2) F_n + K₂ V_n^2`
   - `V_{n+1} ≥ d θ^2 V_n + κ_d V_n^2 - K₁ V_n F_n`. -/
private lemma all_d_one_step_wing_bounds {d : ℕ} (hd : 2 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hwing : 0 < p ^ 2 - 4 * p * q + q ^ 2)
    (hKS : (d : ℝ) * (1 - p - q) ^ 2 ≤ 1) (n : ℕ) :
    ((1 - p - q) ^ 2 * edgeM2 d p q n ≤ edgeM2 d p q (n + 1)) ∧
    (edgeM2 d p q n ≤ wingEtaD d p q →
      edgeM4 d p q (n + 1) ≤ (1 / 2) * edgeM4 d p q n + wingK2D d p q * edgeM2 d p q n ^ 2 ∧
      (d : ℝ) * (1 - p - q) ^ 2 * edgeM2 d p q n + wingKappaD d p q * edgeM2 d p q n ^ 2 -
        wingK1D d p q * edgeM2 d p q n * edgeM4 d p q n ≤ edgeM2 d p q (n + 1)) := by
  have hd1 : 1 ≤ d := by omega
  refine ⟨edgeM2_succ_ge_theta_sq_mul hd1 hp0 hq0 hpq n, fun hV_le_eta => ?_⟩
  set V1 := edgeM2 d p q n
  set F1 := edgeM4 d p q n
  have hV1 : 0 ≤ V1 := edgeM2_nonneg (d := d) hp0 hq0 hpq n
  have hF1 : 0 ≤ F1 := edgeM4_nonneg (d := d) hp0 hq0 hpq n
  have ⟨hC2p, hC4p, hC1p, _, _, _, _, _, _⟩ := wing_constants_pos hd hp0 hq0 hpq hwing
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hV_le_C2 : 2 * (d : ℝ) * wingC2 p q * V1 ≤ 1 := by
    have h1 : V1 ≤ 1 / (2 * (d : ℝ) * wingC2 p q) := le_trans hV_le_eta (min_le_left _ _)
    have hden : 0 < 2 * (d : ℝ) * wingC2 p q := by positivity
    linarith [(le_div_iff₀ hden).mp h1]
  have hsuccM2 : edgeM2 d p q (n + 1) = (1 - p - q) ^ 2 * ladderMk d p q n (d - 1) 2 :=
    edgePhiX_succ_eq_theta_pow_ladderMk (d := d) hd1 hp0 hq0 n 2
  have hsuccM4 : edgeM4 d p q (n + 1) = (1 - p - q) ^ 4 * ladderMk d p q n (d - 1) 4 :=
    edgePhiX_succ_eq_theta_pow_ladderMk (d := d) hd1 hp0 hq0 n 4
  have hdm1_lt : d - 1 < d := by omega
  have hdm1_cast : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by
    have : d - 1 + 1 = d := by omega
    rw [this]
  have hdm1_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := Nat.cast_sub hd1
  constructor
  · rw [hsuccM4]
    have hF := dLadderM4_le_quad hp0 hq0 hpq n hV_le_C2 (d - 1) hdm1_lt
    rw [hdm1_cast] at hF
    have hdθ4 : (d : ℝ) * (1 - p - q) ^ 4 ≤ 1 / 2 := by
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hθ2_le : (1 - p - q) ^ 2 ≤ 1 / 2 := by nlinarith
      calc (d : ℝ) * (1 - p - q) ^ 4 = ((d : ℝ) * (1 - p - q) ^ 2) * (1 - p - q) ^ 2 := by ring
        _ ≤ 1 * (1 / 2) := mul_le_mul hKS hθ2_le (sq_nonneg _) (by positivity)
        _ = 1 / 2 := one_mul _
    calc (1 - p - q) ^ 4 * ladderMk d p q n (d - 1) 4
        ≤ (1 - p - q) ^ 4 * ((d : ℝ) * F1 + wingC4 p q * (d : ℝ) ^ 2 * V1 ^ 2) :=
          mul_le_mul_of_nonneg_left hF (by positivity)
      _ = ((d : ℝ) * (1 - p - q) ^ 4) * F1 + wingK2D d p q * V1 ^ 2 := by unfold wingK2D; ring
      _ ≤ (1 / 2) * F1 + wingK2D d p q * V1 ^ 2 := by nlinarith
  · rw [hsuccM2]
    have hV := dLadderM2_ge_boost hd hp0 hq0 hpq hwing n hV_le_C2 (d - 1) hdm1_lt
    rw [hdm1_cast, hdm1_sub] at hV
    have hcubic : ((d : ℝ) - 1) * (d : ℝ) ^ 2 * wingC1 p q * wingC4 p q * V1 ^ 3 ≤
        ((d : ℝ) - 1) * ((1 / 4) * (statT p q ^ 2 - 2)) * V1 ^ 2 := by
      have h1 : V1 ≤ ((d : ℝ) - 1) * (statT p q ^ 2 - 2) /
          (4 * (d : ℝ) ^ 3 * wingC1 p q * wingC4 p q) :=
        le_trans hV_le_eta (min_le_right _ _)
      have hden : 0 < 4 * (d : ℝ) ^ 3 * wingC1 p q * wingC4 p q := by positivity
      have h2 := (le_div_iff₀ hden).mp h1
      have h3 : (d : ℝ) ^ 3 * wingC1 p q * wingC4 p q * V1 ≤
          (1 / 4) * ((d : ℝ) - 1) * (statT p q ^ 2 - 2) := by linarith
      have h4 : ((d : ℝ) - 1) * (d : ℝ) ^ 2 * wingC1 p q * wingC4 p q * V1 ≤
          (d : ℝ) ^ 3 * wingC1 p q * wingC4 p q * V1 := by
        have hnn : 0 ≤ (d : ℝ) ^ 2 * wingC1 p q * wingC4 p q * V1 := by positivity
        have hmul := mul_le_mul_of_nonneg_right (show (d : ℝ) - 1 ≤ (d : ℝ) by linarith) hnn
        linarith only [hmul]
      have h5 : ((d : ℝ) - 1) * (d : ℝ) ^ 2 * wingC1 p q * wingC4 p q * V1 ≤
          ((d : ℝ) - 1) * ((1 / 4) * (statT p q ^ 2 - 2)) := by linarith only [h3, h4]
      calc ((d : ℝ) - 1) * (d : ℝ) ^ 2 * wingC1 p q * wingC4 p q * V1 ^ 3
          = (((d : ℝ) - 1) * (d : ℝ) ^ 2 * wingC1 p q * wingC4 p q * V1) * V1 ^ 2 := by ring
        _ ≤ (((d : ℝ) - 1) * ((1 / 4) * (statT p q ^ 2 - 2))) * V1 ^ 2 :=
              mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
        _ = ((d : ℝ) - 1) * ((1 / 4) * (statT p q ^ 2 - 2)) * V1 ^ 2 := by ring
    have hK1_le : 3 * ((d : ℝ) - 1) * (d : ℝ) * wingC1 p q * V1 * F1 ≤
        3 * (d : ℝ) ^ 2 * wingC1 p q * V1 * F1 := by
      have hnn : 0 ≤ 3 * (d : ℝ) * wingC1 p q * V1 * F1 := by positivity
      have hmul := mul_le_mul_of_nonneg_right (show (d : ℝ) - 1 ≤ (d : ℝ) by linarith) hnn
      linarith only [hmul]
    have hclean : (d : ℝ) * V1 + ((d : ℝ) - 1) * ((1 / 2) * (statT p q ^ 2 - 2)) * V1 ^ 2 -
        3 * (d : ℝ) ^ 2 * wingC1 p q * V1 * F1 ≤ ladderMk d p q n (d - 1) 2 := by
      linarith only [hV, hcubic, hK1_le]
    have hmul := mul_le_mul_of_nonneg_left hclean (sq_nonneg (1 - p - q))
    calc (d : ℝ) * (1 - p - q) ^ 2 * V1 + wingKappaD d p q * V1 ^ 2 - wingK1D d p q * V1 * F1
        = (1 - p - q) ^ 2 * ((d : ℝ) * V1 +
            ((d : ℝ) - 1) * ((1 / 2) * (statT p q ^ 2 - 2)) * V1 ^ 2 -
            3 * (d : ℝ) ^ 2 * wingC1 p q * V1 * F1) := by unfold wingKappaD wingK1D; ring
      _ ≤ (1 - p - q) ^ 2 * ladderMk d p q n (d - 1) 2 := hmul

/-- Pure real-number Lyapunov one-step drift helper:
`V * exp(-4 K₁ F) ≤ V' * exp(-4 K₁ F')` whenever the coupled 1-step bounds hold. -/
private lemma lyap_step_ge {V F V' F' dθ2 κ K1 K2 : ℝ}
    (hV : 0 < V) (hF : 0 ≤ F) (hκ : 0 < κ) (hK1 : 0 < K1) (_hK2 : 0 < K2)
    (ha_le : κ * V ≤ 1) (hb_le : 4 * K1 * F ≤ 1 / 2)
    (hΔ_le : 1 - dθ2 ≤ (1 / 4) * (κ * V))
    (hK2_le : 4 * K1 * K2 * V ≤ (1 / 4) * κ)
    (hF' : F' ≤ (1 / 2) * F + K2 * V ^ 2)
    (hV' : dθ2 * V + κ * V ^ 2 - K1 * V * F ≤ V') :
    V * Real.exp (-4 * K1 * F) ≤ V' * Real.exp (-4 * K1 * F') := by
  set a := κ * V
  set b := K1 * F
  have ha_pos : 0 < a := mul_pos hκ hV
  have hb_nn : 0 ≤ b := mul_nonneg hK1.le hF
  have hb8 : b ≤ 1 / 8 := by linarith
  have hVratio : (1 + (3 / 4) * a - b) * V ≤ V' := by
    have h1 : (1 - dθ2) * V ≤ (1 / 4) * a * V := mul_le_mul_of_nonneg_right hΔ_le hV.le
    dsimp [a, b] at h1 ⊢
    nlinarith
  have hexp_diff : 1 + 2 * b - (1 / 4) * a ≤ Real.exp (4 * K1 * (F - F')) := by
    have hFdiff : (1 / 2) * F - K2 * V ^ 2 ≤ F - F' := by linarith
    have h1 : 4 * K1 * ((1 / 2) * F - K2 * V ^ 2) ≤ 4 * K1 * (F - F') :=
      mul_le_mul_of_nonneg_left hFdiff (by positivity)
    have h2 : 4 * K1 * K2 * V ^ 2 ≤ (1 / 4) * a := by
      calc 4 * K1 * K2 * V ^ 2 = (4 * K1 * K2 * V) * V := by ring
        _ ≤ ((1 / 4) * κ) * V := mul_le_mul_of_nonneg_right hK2_le hV.le
        _ = (1 / 4) * a := by dsimp [a]; ring
    have hlin : 2 * b - (1 / 4) * a ≤ 4 * K1 * (F - F') := by
      dsimp [b]; linarith
    calc 1 + 2 * b - (1 / 4) * a
          ≤ 1 + 4 * K1 * (F - F') := by linarith
      _ ≤ Real.exp (4 * K1 * (F - F')) := by linarith [Real.add_one_le_exp (4 * K1 * (F - F'))]
  have hprod_ge1 : 1 ≤ (1 + (3 / 4) * a - b) * (1 + 2 * b - (1 / 4) * a) := by
    have h1 : (1 + (3 / 4) * a - b) * (1 + 2 * b - (1 / 4) * a) - 1 =
        (1 / 2) * a * (1 - (3 / 8) * a) + b * (1 - 2 * b) + (7 / 4) * a * b := by ring
    nlinarith [mul_nonneg ha_pos.le hb_nn]
  have hf1_nn : 0 ≤ 1 + (3 / 4) * a - b := by linarith
  have hf2_nn : 0 ≤ 1 + 2 * b - (1 / 4) * a := by linarith
  have hstep1 : (1 + (3 / 4) * a - b) * (1 + 2 * b - (1 / 4) * a) * V ≤
      V' * Real.exp (4 * K1 * (F - F')) := by
    calc (1 + (3 / 4) * a - b) * (1 + 2 * b - (1 / 4) * a) * V
          = ((1 + (3 / 4) * a - b) * V) * (1 + 2 * b - (1 / 4) * a) := by ring
      _ ≤ V' * Real.exp (4 * K1 * (F - F')) :=
            mul_le_mul hVratio hexp_diff hf2_nn (le_trans (mul_nonneg hf1_nn hV.le) hVratio)
  have hstep2 : V ≤ V' * Real.exp (4 * K1 * (F - F')) := by nlinarith
  have hexp_eq : Real.exp (-4 * K1 * F') =
      Real.exp (-4 * K1 * F) * Real.exp (4 * K1 * (F - F')) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_eq]
  calc V * Real.exp (-4 * K1 * F)
        ≤ (V' * Real.exp (4 * K1 * (F - F'))) * Real.exp (-4 * K1 * F) :=
          mul_le_mul_of_nonneg_right hstep2 (Real.exp_pos _).le
    _ = V' * (Real.exp (-4 * K1 * F) * Real.exp (4 * K1 * (F - F'))) := by ring

/-! ### Part VI: 4-Line Exponential-Lyapunov Induction & Detachment Theorems -/

/-- **Main Engine (`estimableD_of_wing_off_KS`):**
For EVERY `d ≥ 2` and EVERY channel `(p, q)` with `0 < p`, `0 < q`, `p + q < 1`,
`p^2 - 4 p q + q^2 > 0`, `d (1 - p - q)^2 ≤ 1`, and `1 - d (1 - p - q)^2 ≤ wingDeltaMaxD d p q`,
root-bit reconstruction holds (`EstimableD d p q`) with explicit uniform lower bound
`tvDistD d p q n ≥ wingVStarD d p q / 4 > 0` for all `n`. -/
theorem estimableD_of_wing_off_KS {d : ℕ} (hd : 2 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hwing : 0 < p ^ 2 - 4 * p * q + q ^ 2)
    (hKS : (d : ℝ) * (1 - p - q) ^ 2 ≤ 1)
    (hΔ : 1 - (d : ℝ) * (1 - p - q) ^ 2 ≤ wingDeltaMaxD d p q) :
    EstimableD d p q := by
  have hθ : 0 < 1 - p - q := by linarith
  have hu : 0 < statU p q := statU_pos hp0 hq0
  have ⟨_, _, _, hκ, hK1, hK2, hη, hVstar, _⟩ := wing_constants_pos hd hp0 hq0 hpq hwing
  set θ := 1 - p - q
  set Vstar := wingVStarD d p q
  set K1 := wingK1D d p q
  set K2 := wingK2D d p q
  set κ := wingKappaD d p q
  set Ψ : ℕ → ℝ := fun n => edgeM2 d p q n * Real.exp (-4 * K1 * edgeM4 d p q n)
  -- Key inequalities implied by the `min` definition of `Vstar`
  have hV_eta : Vstar ≤ wingEtaD d p q := min_le_left _ _
  have hV_halfθ2 : Vstar ≤ θ ^ 2 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hV_exp : Vstar ≤ 1 / (8 * K1 * θ ^ 2 * statU p q) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hV_K2 : Vstar ≤ κ / (16 * K1 * K2) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hV_κ1 : Vstar ≤ 1 / κ :=
    (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h4K1_le_half : ∀ n : ℕ, edgeM2 d p q n ≤ Vstar →
      4 * K1 * edgeM4 d p q n ≤ 1 / 2 := fun n hVn => by
    have hF := edgeM4_le_theta_sq_statU_mul_edgeM2 (d := d) hp0 hq0 hpq n
    have hmul : 8 * K1 * θ ^ 2 * statU p q * Vstar ≤ 1 := by
      have hden : 0 < 8 * K1 * θ ^ 2 * statU p q := by positivity
      have := (le_div_iff₀ hden).mp hV_exp
      linarith
    have hF_le : edgeM4 d p q n ≤ θ ^ 2 * statU p q * Vstar := by
      calc edgeM4 d p q n ≤ θ ^ 2 * statU p q * edgeM2 d p q n := hF
        _ ≤ θ ^ 2 * statU p q * Vstar := mul_le_mul_of_nonneg_left hVn (by positivity)
    nlinarith
  have hexp_ge_half : ∀ n : ℕ, edgeM2 d p q n ≤ Vstar →
      (1 / 2 : ℝ) ≤ Real.exp (-4 * K1 * edgeM4 d p q n) := fun n hVn => by
    have h1 := h4K1_le_half n hVn
    have h2 := Real.add_one_le_exp (-4 * K1 * edgeM4 d p q n)
    linarith
  -- 4-line invariant induction: `∀ n, Vstar < V_n ∨ (θ^2 / 2) * Vstar ≤ Ψ n`
  have hinv : ∀ n : ℕ, Vstar < edgeM2 d p q n ∨ θ ^ 2 / 2 * Vstar ≤ Ψ n := by
    intro n
    induction n with
    | zero =>
        left
        rw [edgeM2_zero_eq_theta_sq (d := d) hp0 hq0]
        have : 0 < θ ^ 2 := sq_pos_of_pos hθ
        linarith
    | succ n ih =>
        have ⟨hdrop, hsteps⟩ := all_d_one_step_wing_bounds hd hp0 hq0 hpq hwing hKS n
        rcases lt_or_ge Vstar (edgeM2 d p q (n + 1)) with hbig | hsmall
        · exact Or.inl hbig
        · right
          rcases lt_or_ge Vstar (edgeM2 d p q n) with hVn_gt | hVn_le
          · -- Entered `[0, Vstar]` from above: `V_{n+1} ≥ θ^2 V_n > θ^2 Vstar` and `exp ≥ 1/2`
            have hVnext : θ ^ 2 * Vstar < edgeM2 d p q (n + 1) :=
              lt_of_lt_of_le (mul_lt_mul_of_pos_left hVn_gt (sq_pos_of_pos hθ)) hdrop
            have hexp := hexp_ge_half (n + 1) hsmall
            dsimp only [Ψ]
            calc θ ^ 2 / 2 * Vstar = (θ ^ 2 * Vstar) * (1 / 2) := by ring
              _ ≤ edgeM2 d p q (n + 1) * Real.exp (-4 * K1 * edgeM4 d p q (n + 1)) :=
                    mul_le_mul hVnext.le hexp (by norm_num) (le_trans (by positivity) hVnext.le)
          · -- Remained inside `[0, Vstar]`: apply Lyapunov drift!
            have hΨn_ge : θ ^ 2 / 2 * Vstar ≤ Ψ n :=
              ih.resolve_left (not_lt_of_ge hVn_le)
            have ⟨hFnext, hVnext⟩ := hsteps (le_trans hVn_le hV_eta)
            have hFn_nn : 0 ≤ edgeM4 d p q n := edgeM4_nonneg (d := d) hp0 hq0 hpq n
            have hexp_le1 : Real.exp (-4 * K1 * edgeM4 d p q n) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith)
            have hVn_ge : θ ^ 2 / 2 * Vstar ≤ edgeM2 d p q n := by
              have hVn_nn := edgeM2_nonneg (d := d) hp0 hq0 hpq n
              have hΨle : Ψ n ≤ edgeM2 d p q n := by
                dsimp only [Ψ]
                simpa using mul_le_mul_of_nonneg_left hexp_le1 hVn_nn
              linarith
            have hVn_pos : 0 < edgeM2 d p q n := lt_of_lt_of_le (by positivity) hVn_ge
            have ha_le : κ * edgeM2 d p q n ≤ 1 := by
              have h1 : κ * Vstar ≤ 1 := by linarith [(le_div_iff₀ hκ).mp hV_κ1]
              exact (mul_le_mul_of_nonneg_left hVn_le hκ.le).trans h1
            have hΔ_le : 1 - (d : ℝ) * θ ^ 2 ≤ (1 / 4) * (κ * edgeM2 d p q n) := by
              have h1 : (1 / 8) * κ * θ ^ 2 * Vstar ≤ (1 / 4) * (κ * edgeM2 d p q n) := by
                have := mul_le_mul_of_nonneg_left hVn_ge (show 0 ≤ (1 / 4) * κ by positivity)
                linarith
              exact le_trans hΔ h1
            have hK2_le : 4 * K1 * K2 * edgeM2 d p q n ≤ (1 / 4) * κ := by
              have hden : 0 < 16 * K1 * K2 := by positivity
              have h1 : 16 * K1 * K2 * Vstar ≤ κ := by linarith [(le_div_iff₀ hden).mp hV_K2]
              have h2 := mul_le_mul_of_nonneg_left hVn_le hden.le
              linarith
            exact le_trans hΨn_ge (lyap_step_ge hVn_pos hFn_nn hκ hK1 hK2 ha_le
              (h4K1_le_half n hVn_le) hΔ_le hK2_le hFnext hVnext)
  -- From `hinv`, `V_n ≥ (θ^2 / 2) * Vstar` for ALL `n`, hence `tvDistD ≥ Vstar / 4 > 0`!
  refine ⟨Vstar / 4, by positivity, fun n => ?_⟩
  have hVn_ge : θ ^ 2 / 2 * Vstar ≤ edgeM2 d p q n := by
    rcases hinv n with hgt | hΨ
    · have hθ1 : θ ^ 2 ≤ 1 := by
        have hθ_lt : θ < 1 := by dsimp [θ]; linarith
        nlinarith only [hθ, hθ_lt]
      have hhalf : θ ^ 2 / 2 * Vstar ≤ Vstar := by nlinarith only [hθ1, hVstar]
      linarith only [hhalf, hgt]
    · have hFn_nn : 0 ≤ edgeM4 d p q n := edgeM4_nonneg (d := d) hp0 hq0 hpq n
      have hexp_le1 : Real.exp (-4 * K1 * edgeM4 d p q n) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith only [hK1, hFn_nn])
      have hVn_nn := (edgeM2_nonneg_and_le_theta_sq (d := d) hp0 hq0 hpq n).1
      have hΨle : Ψ n ≤ edgeM2 d p q n := by
        dsimp only [Ψ]
        simpa using mul_le_mul_of_nonneg_left hexp_le1 hVn_nn
      exact le_trans hΨ hΨle
  have hrev := edgeM2_le_two_theta_sq_tvDistD (d := d) hp0 hq0 hpq n
  have hθ2pos : 0 < θ ^ 2 := sq_pos_of_pos hθ
  have h1 : θ ^ 2 * (Vstar / 2) ≤ θ ^ 2 * (2 * tvDistD d p q n) := by
    linarith only [hVn_ge, hrev]
  have h2 : Vstar / 2 ≤ 2 * tvDistD d p q n := le_of_mul_le_mul_left h1 hθ2pos
  linarith only [h2]

/-- **Main Theorem 1 (Estimability Right ON the KS Line Below Tricritical, ALL `d ≥ 2`):**
For EVERY `d ≥ 2` and EVERY `q ∈ (0, qStarD d)`, `EstimableD d (pKS_D d q) q` holds! -/
theorem estimableD_on_KS_of_lt_qStarD {d : ℕ} (hd : 2 ≤ d) {q : ℝ}
    (hq0 : 0 < q) (hq_lt : q < qStarD d) :
    EstimableD d (pKS_D d q) q := by
  have hq_lt_ks : q < 1 - 1 / Real.sqrt (d : ℝ) := by
    have hp := pStarD_pos hd
    linarith [pStarD_add_qStarD d]
  have hp0 := pKS_D_pos_of_lt hq_lt_ks
  have hpq := pKS_D_add_q_lt_one hd q
  have hwing := ks_quad_pos_of_lt_qStarD hd hq0 hq_lt
  have hks_eq := d_mul_theta_sq_on_pKS hd q
  have hΔpos := (wing_constants_pos hd hp0 hq0 hpq hwing).2.2.2.2.2.2.2.2
  exact estimableD_of_wing_off_KS hd hp0 hq0 hpq hwing (le_of_eq hks_eq) (by linarith)

/-- Continuity of `wingDeltaMaxD d p q` in `p` at any curved-wing interior point. -/
private lemma continuousAt_wingDeltaMaxD {d : ℕ} (hd : 2 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hwing : 0 < p ^ 2 - 4 * p * q + q ^ 2) :
    ContinuousAt (fun x : ℝ => wingDeltaMaxD d x q) p := by
  have hθ : 0 < 1 - p - q := by linarith
  have h1mθ : 0 < 1 - (1 - p - q) := by linarith
  have ht2 : 2 < statT p q ^ 2 := by
    have h := statT_sq_sub_two_eq hp0 hq0
    have hpos : 0 < (p ^ 2 - 4 * p * q + q ^ 2) / (p * q) := div_pos hwing (mul_pos hp0 hq0)
    linarith
  have ⟨hC2p, hC4p, hC1p, hκp, hK1p, hK2p, _, _, _⟩ := wing_constants_pos hd hp0 hq0 hpq hwing
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hc_θ : ContinuousAt (fun x : ℝ => 1 - x - q) p :=
    (continuousAt_const.sub continuousAt_id).sub continuousAt_const
  have hc_1mθ : ContinuousAt (fun x : ℝ => 1 - (1 - x - q)) p :=
    continuousAt_const.sub hc_θ
  have hc_u : ContinuousAt (fun x : ℝ => statU x q) p := continuousAt_statU hp0 hq0
  have hc_t : ContinuousAt (fun x : ℝ => statT x q) p := continuousAt_statT hp0 hq0
  have hc_t2m2 : ContinuousAt (fun x : ℝ => statT x q ^ 2 - 2) p :=
    (hc_t.pow 2).sub continuousAt_const
  have hc_C2 : ContinuousAt (fun x : ℝ => wingC2 x q) p :=
    hc_u.div hc_1mθ h1mθ.ne'
  have hc_C4 : ContinuousAt (fun x : ℝ => wingC4 x q) p :=
    (continuousAt_const.mul (hc_u.pow 4)).div (hc_1mθ.pow 3) (by positivity)
  have hc_C1 : ContinuousAt (fun x : ℝ => wingC1 x q) p :=
    ((continuousAt_const.mul (hc_t.pow 2)).div hc_t2m2 (by linarith)).add
      ((hc_t.pow 2).div_const 2)
  have hc_κ : ContinuousAt (fun x : ℝ => wingKappaD d x q) p :=
    (((continuousAt_const.mul (hc_θ.pow 2)).mul hc_t2m2).div_const 2)
  have hc_K1 : ContinuousAt (fun x : ℝ => wingK1D d x q) p :=
    (continuousAt_const.mul (hc_θ.pow 2)).mul hc_C1
  have hc_K2 : ContinuousAt (fun x : ℝ => wingK2D d x q) p :=
    ((hc_θ.pow 4).mul continuousAt_const).mul hc_C4
  have hu : 0 < statU p q := statU_pos hp0 hq0
  have hc_eta : ContinuousAt (fun x : ℝ => wingEtaD d x q) p :=
    (continuousAt_const.div (continuousAt_const.mul hc_C2)
      (by positivity : (0 : ℝ) < 2 * (d : ℝ) * wingC2 p q).ne').min
      ((continuousAt_const.mul hc_t2m2).div
        (((continuousAt_const.mul hc_C1).mul hc_C4))
        (by positivity : (0 : ℝ) < 4 * (d : ℝ) ^ 3 * wingC1 p q * wingC4 p q).ne')
  have hc_Vstar : ContinuousAt (fun x : ℝ => wingVStarD d x q) p :=
    hc_eta.min (((hc_θ.pow 2).div_const 2).min
      ((continuousAt_const.div ((((continuousAt_const.mul hc_K1).mul (hc_θ.pow 2)).mul hc_u))
          (by positivity : (0 : ℝ) < 8 * wingK1D d p q * (1 - p - q) ^ 2 * statU p q).ne').min
        ((hc_κ.div ((continuousAt_const.mul hc_K1).mul hc_K2)
            (by positivity : (0 : ℝ) < 16 * wingK1D d p q * wingK2D d p q).ne').min
          (continuousAt_const.div hc_κ hκp.ne'))))
  unfold wingDeltaMaxD
  exact ((continuousAt_const.mul hc_κ).mul (hc_θ.pow 2)).mul hc_Vstar

/-- Continuity perturbation off any curved-wing KS point `(p0, q)` to `p > p0`. -/
private lemma exists_estimableD_gt_of_on_ks_wing {d : ℕ} (hd : 2 ≤ d) {p0 q : ℝ}
    (hp0 : 0 < p0) (hq0 : 0 < q) (hpq0 : p0 + q < 1)
    (hwing0 : 0 < p0 ^ 2 - 4 * p0 * q + q ^ 2) (hks0 : (d : ℝ) * (1 - p0 - q) ^ 2 = 1) :
    ∃ p : ℝ, p0 < p ∧ p + q < 1 ∧ EstimableD d p q := by
  have hΔ0 : 0 < wingDeltaMaxD d p0 q :=
    (wing_constants_pos hd hp0 hq0 hpq0 hwing0).2.2.2.2.2.2.2.2
  have hc_g : ContinuousAt
      (fun x : ℝ => wingDeltaMaxD d x q - (1 - (d : ℝ) * (1 - x - q) ^ 2)) p0 :=
    (continuousAt_wingDeltaMaxD hd hp0 hq0 hpq0 hwing0).sub
      (continuousAt_const.sub (continuousAt_const.mul
        (((continuousAt_const.sub continuousAt_id).sub continuousAt_const).pow 2)))
  have hg0 : 0 < wingDeltaMaxD d p0 q - (1 - (d : ℝ) * (1 - p0 - q) ^ 2) := by rw [hks0]; linarith
  have hev_g := (hc_g.tendsto).eventually (Ioi_mem_nhds hg0)
  have hev_w : ∀ᶠ x in nhds p0, 0 < x ^ 2 - 4 * x * q + q ^ 2 := by
    have hc_w : ContinuousAt (fun x : ℝ => x ^ 2 - 4 * x * q + q ^ 2) p0 :=
      ((continuousAt_id.pow 2).sub
        ((continuousAt_const.mul continuousAt_id).mul continuousAt_const)).add
        continuousAt_const
    exact (hc_w.tendsto).eventually (Ioi_mem_nhds hwing0)
  have hev_sum : ∀ᶠ x in nhds p0, x + q < 1 :=
    ((continuousAt_id.add continuousAt_const).tendsto).eventually (Iio_mem_nhds hpq0)
  have hev_all := (hev_g.and hev_w).and hev_sum
  rw [Metric.eventually_nhds_iff] at hev_all
  obtain ⟨δ, hδ_pos, hδ⟩ := hev_all
  set p := p0 + δ / 2
  have hp_gt : p0 < p := by dsimp [p]; linarith
  have hdist : dist p p0 < δ := by
    rw [Real.dist_eq]; dsimp [p]
    rw [show p0 + δ / 2 - p0 = δ / 2 by ring, abs_of_pos (by positivity)]
    linarith
  obtain ⟨⟨hg_p, hw_p⟩, hsum_p⟩ := hδ hdist
  have hKS_p : (d : ℝ) * (1 - p - q) ^ 2 ≤ 1 := by
    have hθp : 0 < 1 - p - q := by linarith
    have hθ0 : 0 < 1 - p0 - q := by linarith
    have hle : (1 - p - q) ^ 2 ≤ (1 - p0 - q) ^ 2 := by nlinarith
    calc (d : ℝ) * (1 - p - q) ^ 2
        ≤ (d : ℝ) * (1 - p0 - q) ^ 2 := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := hks0
  exact ⟨p, by dsimp [p]; linarith, hsum_p,
    estimableD_of_wing_off_KS hd (by linarith) hq0 hsum_p hw_p hKS_p (by linarith)⟩

/-- **Main Theorem 2 (Strict Curved-Wing Detachment Beyond KS, ALL `d ≥ 2`):**
For EVERY `d ≥ 2` and EVERY `q ∈ (0, qStarD d)`, there exists `p > pKS_D d q` with
`p + q < 1` and `EstimableD d p q`; in particular, `pKS_D d q < pCritD d q`! -/
theorem exists_estimableD_beyond_KS_of_lt_qStarD {d : ℕ} (hd : 2 ≤ d) {q : ℝ}
    (hq0 : 0 < q) (hq_lt : q < qStarD d) :
    ∃ p : ℝ, pKS_D d q < p ∧ p + q < 1 ∧ EstimableD d p q :=
  exists_estimableD_gt_of_on_ks_wing hd
    (pKS_D_pos_of_lt (by linarith [pStarD_pos hd, pStarD_add_qStarD d]))
    hq0 (pKS_D_add_q_lt_one hd q) (ks_quad_pos_of_lt_qStarD hd hq0 hq_lt)
    (d_mul_theta_sq_on_pKS hd q)

theorem pCritD_gt_pKS_of_lt_qStarD {d : ℕ} (hd : 2 ≤ d) {q : ℝ}
    (hq0 : 0 < q) (hq_lt : q < qStarD d) :
    pKS_D d q < pCritD d q := by
  obtain ⟨p, hp_gt, hpq, hest⟩ := exists_estimableD_beyond_KS_of_lt_qStarD hd hq0 hq_lt
  have hq_lt_ks : q < 1 - 1 / Real.sqrt (d : ℝ) := by
    have hp := pStarD_pos hd; linarith [pStarD_add_qStarD d]
  have hp0 : 0 < p := lt_trans (pKS_D_pos_of_lt hq_lt_ks) hp_gt
  have hbdd : BddAbove { x : ℝ | 0 ≤ x ∧ x ≤ 1 - q ∧ EstimableD d x q } :=
    ⟨1 - q, fun _ hx => hx.2.1⟩
  have hle : p ≤ pCritD d q := le_csSup hbdd ⟨hp0.le, by linarith, hest⟩
  linarith

/-! ### Part VII: Elementary Below-KS Estimability (`d θ^2 > 1`) & Complete `iff` for All `d ≥ 4` -/

/-- Elementary below-KS estimability for ALL `d ≥ 2`: whenever `d (1 - p - q)^2 > 1`,
`EstimableD d p q` holds via the exact one-step variance lower bound
`V_{n+1} ≥ d θ^2 V_n - 4 d^2 θ^2 V_n^2` (from `ladderD2_ge_neg_two`). -/
theorem estimableD_of_ks_gt_one {d : ℕ} (hd : 2 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hBelowKS : 1 < (d : ℝ) * (1 - p - q) ^ 2) :
    EstimableD d p q := by
  have hd1 : 1 ≤ d := by omega
  have hθ : 0 < 1 - p - q := by linarith
  have hC2 : 0 < wingC2 p q := div_pos (statU_pos hp0 hq0) (by linarith)
  set θ := 1 - p - q
  set C_low := 4 * (d : ℝ) ^ 2 * θ ^ 2
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hClow_pos : 0 < C_low := by positivity
  set Vlow := min (θ ^ 2 / 2)
    (min (1 / (2 * (d : ℝ) * wingC2 p q)) (((d : ℝ) * θ ^ 2 - 1) / C_low))
  have hVlow_pos : 0 < Vlow :=
    lt_min (by positivity) (lt_min (by positivity) (div_pos (by linarith) hClow_pos))
  have hge_of_le : ∀ n : ℕ, edgeM2 d p q n ≤ Vlow → edgeM2 d p q n ≤ edgeM2 d p q (n + 1) := by
    intro n hVn
    set V1 := edgeM2 d p q n
    have hV1 : 0 ≤ V1 := edgeM2_nonneg (d := d) hp0 hq0 hpq n
    have hV_C2 : 2 * (d : ℝ) * wingC2 p q * V1 ≤ 1 := by
      have h1 : V1 ≤ 1 / (2 * (d : ℝ) * wingC2 p q) :=
        le_trans hVn ((min_le_right _ _).trans (min_le_left _ _))
      linarith [(le_div_iff₀ (show 0 < 2 * (d : ℝ) * wingC2 p q by positivity)).mp h1]
    have hlow_k : ∀ k : ℕ, k < d →
        ((k + 1 : ℕ) : ℝ) * V1 - 4 * (k : ℝ) * (d : ℝ) * V1 ^ 2 ≤ ladderMk d p q n k 2 := by
      intro k
      induction k with
      | zero => intro _; change ((0 + 1 : ℕ) : ℝ) * V1 - 4 * (0 : ℝ) * (d : ℝ) * V1 ^ 2 ≤ V1; simp
      | succ k ih =>
          intro hk
          have hk' : k < d := Nat.lt_of_succ_lt hk
          have hih := ih hk'
          have hD := ladderD2_ge_neg_two (d := d) hp0 hq0 hpq n k
          have hst : ladderMk d p q n k 2 + V1 - 2 * ladderMk d p q n k 2 * V1 ≤
              ladderMk d p q n (k + 1) 2 := by
            unfold ladderD at hD
            change -2 * ladderMk d p q n k 2 * V1 ≤
              ladderMk d p q n (k + 1) 2 - ladderMk d p q n k 2 - V1 at hD
            linarith
          have h2k := dLadderM2_le_two_mul hp0 hq0 hpq n hV_C2 k hk'
          have hk_d : ((k + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.le_of_lt hk)
          have h1 : ladderMk d p q n k 2 ≤ 2 * (d : ℝ) * V1 :=
            h2k.trans (by
              have := mul_le_mul_of_nonneg_right hk_d (show 0 ≤ 2 * V1 by linarith); linarith)
          have herr : 2 * ladderMk d p q n k 2 * V1 ≤ 4 * (d : ℝ) * V1 ^ 2 := by nlinarith
          push_cast at hih ⊢; linarith
    change V1 ≤ edgePhiX d p q (fun x => x ^ 2) (n + 1)
    rw [edgePhiX_succ_eq_theta_pow_ladderMk (d := d) hd1 hp0 hq0 n 2]
    have hlast := hlow_k (d - 1) (by omega)
    rw [show ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) by exact_mod_cast (show d - 1 + 1 = d by omega)]
      at hlast
    have hdm1_le : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.sub_le d 1)
    have hclean : (d : ℝ) * V1 - 4 * (d : ℝ) ^ 2 * V1 ^ 2 ≤ ladderMk d p q n (d - 1) 2 := by
      have := mul_le_mul_of_nonneg_right hdm1_le (show 0 ≤ 4 * (d : ℝ) * V1 ^ 2 by positivity)
      linarith
    have hC_bound : C_low * V1 ≤ (d : ℝ) * θ ^ 2 - 1 := by
      have h1 := le_trans hVn ((min_le_right _ _).trans (min_le_right _ _))
      linarith [(le_div_iff₀ hClow_pos).mp h1]
    have hmul := mul_le_mul_of_nonneg_left hclean (sq_nonneg θ)
    have hsq : C_low * V1 ^ 2 ≤ ((d : ℝ) * θ ^ 2 - 1) * V1 := by nlinarith
    dsimp [C_low] at hsq; linarith
  have hfloor : ∀ n : ℕ, θ ^ 2 * Vlow ≤ edgeM2 d p q n := by
    intro n
    induction n with
    | zero =>
        rw [edgeM2_zero_eq_theta_sq (d := d) hp0 hq0]
        have h1 : Vlow ≤ θ ^ 2 / 2 := min_le_left _ _
        have h2 : θ ^ 2 < 1 := by nlinarith
        nlinarith [sq_pos_of_pos hθ]
    | succ n ih =>
        rcases le_or_gt (edgeM2 d p q n) Vlow with hle | hgt
        · exact le_trans ih (hge_of_le n hle)
        · exact le_trans (mul_le_mul_of_nonneg_left hgt.le (sq_nonneg θ))
            (edgeM2_succ_ge_theta_sq_mul hd1 hp0 hq0 hpq n)
  refine ⟨Vlow / 2, by positivity, fun n => ?_⟩
  have hrev := edgeM2_le_two_theta_sq_tvDistD (d := d) hp0 hq0 hpq n
  have hfl := hfloor n
  nlinarith [sq_pos_of_pos hθ]

/-- Symmetric helper: `pKS_D d q < pCritD d q` on the upper wing `pStarD d < q < 1 - 1 / √d`. -/
theorem pCritD_gt_pKS_of_gt_pStarD {d : ℕ} (hd : 2 ≤ d) {q : ℝ}
    (hq_gt : pStarD d < q) (hq_lt : q < 1 - 1 / Real.sqrt (d : ℝ)) :
    pKS_D d q < pCritD d q := by
  set q' := pKS_D d q
  have hq'0 : 0 < q' := pKS_D_pos_of_lt hq_lt
  have hq'_lt : q' < qStarD d := by dsimp [q']; unfold pKS_D; linarith [pStarD_add_qStarD d]
  have hwing_sym : 0 < q' ^ 2 - 4 * q' * q + q ^ 2 := by
    have h1 := ks_quad_pos_of_lt_qStarD hd hq'0 hq'_lt
    rw [show pKS_D d q' = q by dsimp [q']; unfold pKS_D; ring] at h1; linarith
  obtain ⟨r, hr_gt, hsum_r, hest⟩ := exists_estimableD_gt_of_on_ks_wing hd hq'0
    (lt_trans (pStarD_pos hd) hq_gt) (pKS_D_add_q_lt_one hd q) hwing_sym
    (d_mul_theta_sq_on_pKS hd q)
  have hbdd : BddAbove { x : ℝ | 0 ≤ x ∧ x ≤ 1 - q ∧ EstimableD d x q } :=
    ⟨1 - q, fun _ hx => hx.2.1⟩
  have hle : r ≤ pCritD d q := le_csSup hbdd ⟨by linarith, by linarith, hest⟩
  linarith

/-- Symmetric helper: `EstimableD d (pKS_D d q) q` on the upper wing `pStarD d < q < 1 - 1 / √d`. -/
theorem estimableD_on_KS_of_gt_pStarD {d : ℕ} (hd : 2 ≤ d) {q : ℝ}
    (hq_gt : pStarD d < q) (hq_lt : q < 1 - 1 / Real.sqrt (d : ℝ)) :
    EstimableD d (pKS_D d q) q := by
  have hq'0 : 0 < pKS_D d q := pKS_D_pos_of_lt hq_lt
  have hq'_lt : pKS_D d q < qStarD d := by unfold pKS_D; linarith [pStarD_add_qStarD d]
  have hest := estimableD_on_KS_of_lt_qStarD hd hq'0 hq'_lt
  rw [show pKS_D d (pKS_D d q) = q by unfold pKS_D; ring] at hest
  exact (estimableD_swap d (pKS_D d q) q).mp hest

/-- General lower bound `pKS_D d q ≤ pCritD d q` for all `d ≥ 2` and `0 < q < 1 - 1 / √d`. -/
theorem pKS_D_le_pCritD {d : ℕ} (hd : 2 ≤ d) {q : ℝ}
    (hq0 : 0 < q) (hq_lt : q < 1 - 1 / Real.sqrt (d : ℝ)) :
    pKS_D d q ≤ pCritD d q := by
  have hp0 : 0 < pKS_D d q := pKS_D_pos_of_lt hq_lt
  have hbdd : BddAbove { x : ℝ | 0 ≤ x ∧ x ≤ 1 - q ∧ EstimableD d x q } :=
    ⟨1 - q, fun _ hx => hx.2.1⟩
  by_contra hlt
  push Not at hlt
  set p := max (pKS_D d q / 2) ((pCritD d q + pKS_D d q) / 2)
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hp_lt_ks : p < pKS_D d q := max_lt (by linarith) (by linarith)
  have hp_gt_cr : pCritD d q < p := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hpq : p + q < 1 := lt_trans (by linarith) (pKS_D_add_q_lt_one hd q)
  have hBelowKS : 1 < (d : ℝ) * (1 - p - q) ^ 2 := by
    have hθ0 : 0 < 1 - pKS_D d q - q := by
      have : 1 - pKS_D d q - q = 1 / Real.sqrt (d : ℝ) := by unfold pKS_D; ring
      rw [this]; exact div_pos one_pos (by linarith [sqrt_d_gt_one hd])
    have hlt_sq : (1 - pKS_D d q - q) ^ 2 < (1 - p - q) ^ 2 := by nlinarith
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    calc (1 : ℝ) = (d : ℝ) * (1 - pKS_D d q - q) ^ 2 := (d_mul_theta_sq_on_pKS hd q).symm
      _ < (d : ℝ) * (1 - p - q) ^ 2 := mul_lt_mul_of_pos_left hlt_sq hd_pos
  have hest := estimableD_of_ks_gt_one hd hp_pos hq0 hpq hBelowKS
  have hle : p ≤ pCritD d q := le_csSup hbdd ⟨hp_pos.le, by linarith, hest⟩
  linarith

/-- **Abstract Master `iff` Theorem (Applies to EVERY `d ≥ 2`, Including `d = 2, 3` and `d ≥ 4`!):**
Given KS-segment tightness on the closed tricritical segment `[qStarD d, pStarD d]`
(i.e. `¬ EstimableD d p q` for all `p, q > 0` with `d (1 - p - q)^2 ≤ 1` and
`(2 - √3) q ≤ p ≤ (2 + √3) q`, OR equivalently on the closed KS segment `p = pKS_D d q` plus
above-KS monotonicity), we obtain the complete `iff` characterization across `(0, 1 - 1/√d)`. -/
theorem estimableD_on_KS_iff_of_ks_tight {d : ℕ} (hd : 2 ≤ d)
    (hKS_tight : ∀ {q : ℝ}, qStarD d ≤ q → q ≤ pStarD d → ¬ EstimableD d (pKS_D d q) q) :
    ∀ {q : ℝ}, 0 < q → q < 1 - 1 / Real.sqrt (d : ℝ) →
      (EstimableD d (pKS_D d q) q ↔ q < qStarD d ∨ pStarD d < q) := by
  intro q hq0 hq_lt
  constructor
  · intro hest
    by_contra hnot
    push Not at hnot
    exact hKS_tight hnot.1 hnot.2 hest
  · rintro (hlt | hgt)
    · exact estimableD_on_KS_of_lt_qStarD hd hq0 hlt
    · exact estimableD_on_KS_of_gt_pStarD hd hgt hq_lt

/-- **Main Theorem 3 (Complete Unconditional On-KS `iff` Characterization for ALL `d ≥ 4`):**
Combines `ShiftedRGAllD4.not_estimableD_ks_of_ratio_le_tricritical_all_d_ge_4` (and bit-flip
symmetry) with `estimableD_on_KS_of_lt_qStarD` / `estimableD_on_KS_of_gt_pStarD` to prove
unconditionally for EVERY `d ≥ 4` and EVERY `0 < q < 1 - 1 / √d`:
  `EstimableD d (pKS_D d q) q ↔ q < qStarD d ∨ pStarD d < q`. -/
theorem estimableD_on_KS_iff_all_d_ge_4 {d : ℕ} (hd : 4 ≤ d) {q : ℝ}
    (hq0 : 0 < q) (hq_lt : q < 1 - 1 / Real.sqrt (d : ℝ)) :
    EstimableD d (pKS_D d q) q ↔ q < qStarD d ∨ pStarD d < q := by
  have hd2 : 2 ≤ d := by omega
  refine estimableD_on_KS_iff_of_ks_tight hd2 ?_ hq0 hq_lt
  intro q' hlo hhi
  have hq'0 : 0 < q' := lt_of_lt_of_le (qStarD_pos hd2) hlo
  have hq'_lt : q' < 1 - 1 / Real.sqrt (d : ℝ) := by
    have hqst := qStarD_pos hd2
    linarith [pStarD_add_qStarD d]
  have hp'0 : 0 < pKS_D d q' := pKS_D_pos_of_lt hq'_lt
  have hks : (d : ℝ) * (1 - pKS_D d q' - q') ^ 2 = 1 := d_mul_theta_sq_on_pKS hd2 q'
  have hsum : pKS_D d q' + q' < 1 := pKS_D_add_q_lt_one hd2 q'
  have h1 := pStarD_add_qStarD d
  have h2 := pStarD_eq_ratio_mul_qStarD d
  have h3 : 0 < Real.sqrt 3 := by linarith [sqrt3_bounds.1]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrat_hi : pKS_D d q' ≤ (2 + Real.sqrt 3) * q' := by unfold pKS_D; nlinarith
  have hrat_lo : (2 - Real.sqrt 3) * q' ≤ pKS_D d q' := by
    have hq_le : q' ≤ (2 + Real.sqrt 3) * pKS_D d q' := by unfold pKS_D; nlinarith
    have hmul : (2 - Real.sqrt 3) * (2 + Real.sqrt 3) = 1 := by nlinarith
    have h2m3 : 0 < 2 - Real.sqrt 3 := by linarith [sqrt3_bounds.2]
    calc (2 - Real.sqrt 3) * q' ≤ (2 - Real.sqrt 3) * ((2 + Real.sqrt 3) * pKS_D d q') :=
          mul_le_mul_of_nonneg_left hq_le h2m3.le
      _ = ((2 - Real.sqrt 3) * (2 + Real.sqrt 3)) * pKS_D d q' := by ring
      _ = pKS_D d q' := by rw [hmul, one_mul]
  have hsliver : pKS_D d q' ^ 2 - 4 * pKS_D d q' * q' + q' ^ 2 ≤ 0 := by
    have hfac : pKS_D d q' ^ 2 - 4 * pKS_D d q' * q' + q' ^ 2 =
        (pKS_D d q' - (2 + Real.sqrt 3) * q') * (pKS_D d q' - (2 - Real.sqrt 3) * q') := by
      nlinarith
    rw [hfac]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  if h4 : d = 4 then
    subst h4
    exact CataloguedProofsAllD.ShiftedRGD4Chalkboard.not_estimableD_ks_closed_segment_d4
      hp'0 hq'0 hsum hks hsliver
  else
    exact CataloguedProofsAllD.ShiftedRGAllD5Analytic.not_estimableD_ks_closed_segment_all_d_ge_5
      (by omega) hp'0 hq'0 hsum hks hsliver

end CataloguedProofsAllD.CurvedWingDetachmentAllD
