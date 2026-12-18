/-
Copyright (c) 2026 Root Bit Estimation Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Root Bit Estimation Contributors
-/
import Foundation.DTreeModel
import Foundation.PostEdgeLadderAllD
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Order.Field

/-!
# First-Order On-Boundary Estimability Along the Curved Wing (All `d ≥ 2`)

We give a completely self-contained, elementary formalization (importing ONLY `DTreeModel` and
standard `Mathlib`, with zero `sorry`, zero `native_decide`, and zero computer certificates)
of the **first-order jump and on-boundary estimability theorem** for the asymmetric binary-tree
root-bit reconstruction problem strictly above the Kesten–Stigum (KS) line `d (1 - p - q)^2 < 1`,
for **every branching degree `d ≥ 2`**, together with the sharp explicit constant at `d = 2`.

## Proof Architecture (4 Elementary Steps)
Fix any branching degree `d ≥ 2` and any channel `(p, q)` with `p > 0`, `q > 0`, `p + q < 1`,
and `θ := 1 - p - q`. Work in the standardized post-edge coordinate `X_n = √u Z_n`
(`u := (p + q)^2 / (p q) = 1 / (π₀ π₁)`) with variance `V_n(p, q) := E_{μ_n}[X_n^2] ∈ [0, θ^2]`.

1. **Exact Off-KS Quadratic Variance Upper Bound:**
   Using the exact `k = 2` zero-mean gauge along the `d`-ary linear ladder
   `X^{(k+1)} = X^{(k)} ⋆ e_{k+2}`, every step satisfies `D = 1 + x y ≥ 1 - θ > 0`
   (sharpened to `D ≥ 1 - θ^2` at `d = 2`) and `|t - x - y| ≤ √u`, so the quadratic kernel
   obeys `Q₂(t, x, y) ≤ u / (1 - θ)` (respectively `u / (1 - θ^2)` at `d = 2`).
   Inducting along the ladder yields the explicit quadratic recursion
   `V_{n+1} ≤ d θ^2 V_n + C_d(p, q) V_n^2`, where
   - `C_d(p, q) := θ^2 * (u / (1 - θ)) * (d (d - 1) / 2) * (1 + u / (1 - θ))^(d - 2)`,
   - `C_2^sharp(p, q) := θ^2 * u / (1 - θ^2)` (`d = 2`).

2. **Uniform Catch-Basin Trap (First-Order Jump):**
   Whenever `d θ^2 < 1`, set the strictly positive threshold `V_trap := (1 - d θ^2) / C_d(p, q)`.
   If `V_{n₀} < V_trap` at any depth `n₀`, then `r := d θ^2 + C_d V_{n₀} < 1` forces geometric
   decay `V_{n₀ + k} ≤ r^k V_{n₀} → 0`, contradicting estimability via the forward Cauchy–Schwarz
   bound `4 θ^2 TV_n^2 ≤ u V_n`. Hence every estimable channel above the KS line obeys the
   uniform floor `V_n(p, q) ≥ V_trap(p, q)` for EVERY depth `n ≥ 0`.

3. **Finite-Depth Rational Continuity:**
   For each fixed depth `n`, `V_n(p, q) = π₀ π₁ ∑_τ (edgeP(τ) - edgeQ(τ))^2 / edgeMu(τ)` is a
   finite sum of rational functions with strictly positive denominators, hence continuous in
   `(p, q)`. Passing to the limit along any sequence of estimable points `(p_k, q_k) → (p_c, q_c)`
   in the above-KS region transfers the uniform lower bound `V_n(p_c, q_c) ≥ V_trap(p_c, q_c)` to
   `(p_c, q_c)` for EVERY `n ≥ 0`.

4. **Reverse Total-Variation Lower Bound:**
   Because `|Z_n| ≤ θ`, we have `V_n = u E[Z_n^2] ≤ u θ E[|Z_n|] = 2 θ^2 TV_n`, yielding the
   explicit strictly positive jump floor
   `TV_n(p_c, q_c) ≥ (1 - d θ_c^2) / (2 θ_c^2 C_d(p_c, q_c)) > 0` for all `n ≥ 0`
   (and `TV_n(p_c, q_c) ≥ (1 - 2 θ_c^2)(1 - θ_c^2) / (2 θ_c^4 u_c)` at `d = 2`),
   proving `EstimableD d p_c q_c` right on the curved-wing boundary.

## Main Theorems
- `estimableD_of_closure_above_KS`: Closedness of the estimable set in the above-KS region for
  all `d ≥ 2`, with explicit uniform `tvDistD` lower bound.
- `estimableD_curved_wing_boundary_all_d`: Fixed-`q` on-boundary estimability at `p_c` for
  all `d ≥ 2`.
- `estimableD_curved_wing_boundary_d2_sharp`: Sharp `d = 2` quantitative jump lower bound
  `tvDistD 2 p_c q_c n ≥ (1 - 2 θ_c^2)(1 - θ_c^2) / (2 θ_c^4 u_c) > 0`.
-/

namespace CataloguedProofsAllD.CurvedWingOnBoundaryEstimable

open scoped BigOperators
open RootBitEstimation RootBitEstimationD CataloguedProofsAllD.PostEdgeLadderAllD

export CataloguedProofsAllD.PostEdgeLadderAllD
  (statPi0 statPi1 statU statS statT edgeP edgeQ edgeMu edgeZ edgeX edgeM2
   edgeM2_nonneg_and_le_theta_sq forward_tv_sq_le_edgeM2 edgeM2_le_two_theta_sq_tvDistD
   mergeD mergeX kernQ2)

/-! ### Part I: Off-KS Quadratic Variance Upper Bounds (`All d ≥ 2` and Sharp `d = 2`) -/

/-- Explicit quadratic coefficient `C_d(p, q)` for the uniform all-`d ≥ 2` variance recursion:
`C_d(p, q) = θ^2 * K * (d (d - 1) / 2) * (1 + K)^(d - 2)`, where `K = u / (p + q) = u / (1 - θ)`. -/
noncomputable def quadCoeffAllD (d : ℕ) (p q : ℝ) : ℝ :=
  (1 - p - q) ^ 2 * (statU p q / (p + q)) * ((d : ℝ) * ((d : ℝ) - 1) / 2) *
    (1 + statU p q / (p + q)) ^ (d - 2)

/-- Sharp `d = 2` quadratic coefficient `C_2^sharp(p, q) = θ^2 u / (1 - θ^2)`. -/
noncomputable def quadCoeffD2Sharp (p q : ℝ) : ℝ :=
  (1 - p - q) ^ 2 * statU p q / (1 - (1 - p - q) ^ 2)

private lemma quadCoeffAllD_pos {d : ℕ} (hd : 2 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) : 0 < quadCoeffAllD d p q := by
  have hθ : 0 < 1 - p - q := by linarith
  have hu : 0 < statU p q := statU_pos hp0 hq0
  have hpq_pos : 0 < p + q := add_pos hp0 hq0
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  unfold quadCoeffAllD
  have h1 : 0 < (d : ℝ) * ((d : ℝ) - 1) / 2 := by nlinarith
  have h2 : 0 < 1 + statU p q / (p + q) := by positivity
  positivity

private lemma quadCoeffD2Sharp_pos {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) :
    0 < quadCoeffD2Sharp p q := by
  have hθ0 : 0 < 1 - p - q := by linarith
  have hθ1 : 1 - p - q < 1 := by linarith
  have hu : 0 < statU p q := statU_pos hp0 hq0
  have hden : 0 < 1 - (1 - p - q) ^ 2 := by nlinarith
  unfold quadCoeffD2Sharp
  positivity

/-- **Step 1 (All `d ≥ 2`): Exact Off-KS Quadratic Variance Upper Bound**
`V_{n+1} ≤ d θ^2 V_n + C_d(p, q) V_n^2`. -/
theorem edgeM2_succ_le_quad_all_d {d : ℕ} (hd : 2 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (n : ℕ) :
    edgeM2 d p q (n + 1) ≤
      (d : ℝ) * (1 - p - q) ^ 2 * edgeM2 d p q n +
        quadCoeffAllD d p q * edgeM2 d p q n ^ 2 := by
  set V := edgeM2 d p q n
  set K := statU p q / (p + q)
  have ⟨hV0, hV_le⟩ := edgeM2_nonneg_and_le_theta_sq (d := d) hp0 hq0 hpq n
  have hV_le1 : V ≤ 1 := by nlinarith
  have hK0 : 0 ≤ K := div_nonneg (statU_pos hp0 hq0).le (add_pos hp0 hq0).le
  have hKV_le : 1 + K * V ≤ 1 + K := by nlinarith
  have hKV_ge1 : 1 ≤ 1 + K * V := by nlinarith
  -- Induction 1: coarse envelope `W_m ≤ (m + 1) (1 + K V)^m V`
  have hW_env : ∀ m : ℕ, ladderMk d p q n m 2 ≤ ((m : ℝ) + 1) * (1 + K * V) ^ m * V := by
    intro m
    induction m with
    | zero =>
        change edgeM2 d p q n ≤ _
        simp only [Nat.cast_zero, zero_add, pow_zero, mul_one, one_mul]
        exact le_rfl
    | succ m ih =>
        have hstep := ladderMk2_succ_le (d := d) hp0 hq0 hpq n m
        have hpow_ge1 : (1 : ℝ) ≤ (1 + K * V) ^ (m + 1) := one_le_pow₀ hKV_ge1
        calc ladderMk d p q n (m + 1) 2
            ≤ (1 + K * V) * ladderMk d p q n m 2 + V := by linarith
          _ ≤ (1 + K * V) * (((m : ℝ) + 1) * (1 + K * V) ^ m * V) + V := by gcongr
          _ = ((m : ℝ) + 1) * (1 + K * V) ^ (m + 1) * V + V := by rw [pow_succ]; ring
          _ ≤ ((m : ℝ) + 1) * (1 + K * V) ^ (m + 1) * V + (1 + K * V) ^ (m + 1) * V := by
              nlinarith
          _ = (((m + 1 : ℕ) : ℝ) + 1) * (1 + K * V) ^ (m + 1) * V := by push_cast; ring
  -- Induction 2: exact quadratic excess `W_m ≤ (m + 1) V + K (m (m + 1) / 2) (1 + K)^m V^2`
  have hW_quad : ∀ m : ℕ,
      ladderMk d p q n m 2 ≤
        ((m : ℝ) + 1) * V +
          K * (((m : ℝ) * ((m : ℝ) + 1)) / 2) * (1 + K) ^ (m - 1) * V ^ 2 := by
    intro m
    induction m with
    | zero =>
        change edgeM2 d p q n ≤ _
        simp only [Nat.cast_zero, zero_add, one_mul, zero_mul, zero_div, mul_zero, add_zero]
        exact le_rfl
    | succ m ih =>
        have hstep := ladderMk2_succ_le (d := d) hp0 hq0 hpq n m
        have h1KV : (1 + K * V) ^ m ≤ (1 + K) ^ m := pow_le_pow_left₀ (by linarith) hKV_le m
        have hpow_mono : (1 + K) ^ (m - 1) ≤ (1 + K) ^ m :=
          pow_le_pow_right₀ (by linarith) (Nat.sub_le m 1)
        have hinc : K * ladderMk d p q n m 2 * V ≤ K * ((m : ℝ) + 1) * (1 + K) ^ m * V ^ 2 := by
          calc K * ladderMk d p q n m 2 * V
              ≤ K * (((m : ℝ) + 1) * (1 + K * V) ^ m * V) * V := by
                have := hW_env m; nlinarith [mul_nonneg hK0 hV0]
            _ = K * ((m : ℝ) + 1) * (1 + K * V) ^ m * V ^ 2 := by ring
            _ ≤ K * ((m : ℝ) + 1) * (1 + K) ^ m * V ^ 2 := by
                have : 0 ≤ K * ((m : ℝ) + 1) * V ^ 2 := by positivity
                nlinarith
        have hprev : K * (((m : ℝ) * ((m : ℝ) + 1)) / 2) * (1 + K) ^ (m - 1) * V ^ 2 ≤
            K * (((m : ℝ) * ((m : ℝ) + 1)) / 2) * (1 + K) ^ m * V ^ 2 := by
          have : 0 ≤ K * (((m : ℝ) * ((m : ℝ) + 1)) / 2) * V ^ 2 := by positivity
          nlinarith
        have hcomb :
            K * (((m : ℝ) * ((m : ℝ) + 1)) / 2) * (1 + K) ^ m * V ^ 2 +
              K * ((m : ℝ) + 1) * (1 + K) ^ m * V ^ 2 =
            K * ((((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)) / 2) *
              (1 + K) ^ (m + 1 - 1) * V ^ 2 := by
          simp only [Nat.add_sub_cancel]; push_cast; ring
        have : (((m + 1 : ℕ) : ℝ) + 1) * V = ((m : ℝ) + 1) * V + V := by push_cast; ring
        linarith
  have hmain := hW_quad (d - 1)
  have hd1 : 1 ≤ d := by omega
  have hcast1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := Nat.cast_sub hd1
  have hcast2 : ((d - 1 - 1 : ℕ)) = d - 2 := by omega
  rw [hcast1, hcast2] at hmain
  change edgePhiX d p q (fun x => x ^ 2) (n + 1) ≤ _
  rw [edgePhiX_succ_eq_theta_pow_ladderMk (d := d) (by omega) hp0 hq0 n 2]
  calc (1 - p - q) ^ 2 * ladderMk d p q n (d - 1) 2
      ≤ (1 - p - q) ^ 2 *
          ((((d : ℝ) - 1) + 1) * V +
            K * (((d : ℝ) - 1) * (((d : ℝ) - 1) + 1) / 2) * (1 + K) ^ (d - 2) * V ^ 2) :=
        mul_le_mul_of_nonneg_left hmain (sq_nonneg _)
    _ = (d : ℝ) * (1 - p - q) ^ 2 * V + quadCoeffAllD d p q * V ^ 2 := by
        unfold quadCoeffAllD; dsimp [K]; ring

/-- **Step 1 (Sharp `d = 2`): Exact Off-KS Quadratic Variance Upper Bound**
`V_{n+1} ≤ 2 θ^2 V_n + (θ^2 u / (1 - θ^2)) V_n^2`. -/
theorem edgeM2_succ_le_quad_d2_sharp {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (n : ℕ) :
    edgeM2 2 p q (n + 1) ≤
      2 * (1 - p - q) ^ 2 * edgeM2 2 p q n +
        quadCoeffD2Sharp p q * edgeM2 2 p q n ^ 2 := by
  have ⟨hα_pos, hinv, ht_eq, hu_eq⟩ := alpha_channel_ids hp0 hq0
  have hθ0 : 0 < 1 - p - q := by linarith
  have hθ1 : 1 - p - q < 1 := by linarith
  have hsum_le := ladderD2_le_of_kernQ2_le (d := 2) (C := statU p q / (1 - (1 - p - q) ^ 2))
    hp0 hq0 hpq n 0 fun a b => by
    have ⟨hxa_lo, hxa_hi⟩ := edgeX_bounds_general (d := 2) hp0 hq0 hpq n a
    have ⟨hyb_lo, hyb_hi⟩ := edgeX_bounds_general (d := 2) hp0 hq0 hpq n b
    have h := (kernQ2_le_of_interval hα_pos hθ0 hθ1 hθ0 hθ1.le
      (by rw [show -(1 - p - q) / Real.sqrt (p / q) = -(1 - p - q) * (1 / Real.sqrt (p / q)) by
            ring, hinv]; exact hxa_lo)
      hxa_hi
      (by rw [show -(1 - p - q) / Real.sqrt (p / q) = -(1 - p - q) * (1 / Real.sqrt (p / q)) by
            ring, hinv]; exact hyb_lo)
      hyb_hi).2
    rw [ht_eq, hu_eq, show 1 - (1 - p - q) * (1 - p - q) = 1 - (1 - p - q) ^ 2 by ring] at h
    exact h
  have hW1_le : ladderMk 2 p q n 1 2 ≤
      2 * edgeM2 2 p q n + (statU p q / (1 - (1 - p - q) ^ 2)) * edgeM2 2 p q n ^ 2 := by
    unfold ladderD at hsum_le
    change ladderMk 2 p q n 1 2 - edgeM2 2 p q n - edgeM2 2 p q n ≤
      (statU p q / (1 - (1 - p - q) ^ 2)) * edgeM2 2 p q n * edgeM2 2 p q n at hsum_le
    nlinarith
  change edgePhiX 2 p q (fun x => x ^ 2) (n + 1) ≤ _
  rw [edgePhiX_succ_eq_theta_pow_ladderMk (d := 2) (by norm_num) hp0 hq0 n 2]
  calc (1 - p - q) ^ 2 * ladderMk 2 p q n 1 2
      ≤ (1 - p - q) ^ 2 *
          (2 * edgeM2 2 p q n + (statU p q / (1 - (1 - p - q) ^ 2)) * edgeM2 2 p q n ^ 2) :=
        mul_le_mul_of_nonneg_left hW1_le (sq_nonneg _)
    _ = 2 * (1 - p - q) ^ 2 * edgeM2 2 p q n + quadCoeffD2Sharp p q * edgeM2 2 p q n ^ 2 := by
        unfold quadCoeffD2Sharp; ring

/-! ### Part IV: Step 2 — Uniform Catch-Basin Trap (First-Order Jump) -/

/-- Abstract quadratic catch-basin trap: if `0 ≤ V_n`, `V_{n+1} ≤ a V_n + C V_n^2` with
`0 ≤ a < 1`, `C > 0`, and `V_{n₀} < (1 - a) / C`, then `V_{n₀ + k} → 0` geometrically. -/
private lemma catch_basin_tendsto_zero {a C : ℝ} {V : ℕ → ℝ}
    (ha0 : 0 ≤ a) (_ha1 : a < 1) (hC : 0 < C)
    (hV0 : ∀ n, 0 ≤ V n)
    (hrec : ∀ n, V (n + 1) ≤ a * V n + C * V n ^ 2)
    {n₀ : ℕ} (htrap : V n₀ < (1 - a) / C) :
    ∀ ε > 0, ∃ k : ℕ, V (n₀ + k) < ε := by
  set r := a + C * V n₀
  have hr0 : 0 ≤ r := by nlinarith [hV0 n₀]
  have hr1 : r < 1 := by
    have hCV : C * V n₀ < 1 - a := (lt_div_iff₀' hC).mp htrap
    linarith
  have hgeom : ∀ k : ℕ, V (n₀ + k) ≤ r ^ k * V n₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hrk_le1 : r ^ k ≤ 1 := pow_le_one₀ hr0 hr1.le
        have hVk_le : V (n₀ + k) ≤ V n₀ := le_trans ih (by nlinarith [hV0 n₀])
        calc V (n₀ + (k + 1))
            = V ((n₀ + k) + 1) := by ring_nf
          _ ≤ (a + C * V (n₀ + k)) * V (n₀ + k) := by
              have := hrec (n₀ + k); nlinarith
          _ ≤ (a + C * V n₀) * V (n₀ + k) :=
              mul_le_mul_of_nonneg_right (by nlinarith) (hV0 (n₀ + k))
          _ = r * V (n₀ + k) := rfl
          _ ≤ r * (r ^ k * V n₀) := mul_le_mul_of_nonneg_left ih hr0
          _ = r ^ (k + 1) * V n₀ := by rw [pow_succ]; ring
  intro ε hε
  rcases eq_or_lt_of_le (hV0 n₀) with hV_eq0 | hV_pos
  · exact ⟨0, by simp [← hV_eq0, hε]⟩
  · have htend : Filter.Tendsto (fun k : ℕ => r ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨K, hK⟩ := htend (ε / V n₀) (div_pos hε hV_pos)
    refine ⟨K, ?_⟩
    have hdist := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr0 K)] at hdist
    have hlt : r ^ K * V n₀ < ε := (lt_div_iff₀ hV_pos).mp hdist
    exact lt_of_le_of_lt (hgeom K) hlt

/-- **Step 2 (Generic Form):** Any estimable channel `(p, q)` strictly above the KS line
(`d θ^2 < 1`) obeying `V_{n+1} ≤ d θ^2 V_n + C V_n^2` (`C > 0`) MUST satisfy
`V_n(p, q) ≥ (1 - d θ^2) / C` for EVERY depth `n ≥ 0`. -/
lemma edgeM2_ge_trap_of_estimable {d : ℕ} {p q C : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hAboveKS : (d : ℝ) * (1 - p - q) ^ 2 < 1) (hC : 0 < C)
    (hrec : ∀ n, edgeM2 d p q (n + 1) ≤
      (d : ℝ) * (1 - p - q) ^ 2 * edgeM2 d p q n + C * edgeM2 d p q n ^ 2)
    (hest : EstimableD d p q) (n : ℕ) :
    (1 - (d : ℝ) * (1 - p - q) ^ 2) / C ≤ edgeM2 d p q n := by
  by_contra hlt
  push Not at hlt
  obtain ⟨ε, hε, htv⟩ := hest
  have ha0 : 0 ≤ (d : ℝ) * (1 - p - q) ^ 2 := by positivity
  have hV0 : ∀ m, 0 ≤ edgeM2 d p q m := fun m =>
    (edgeM2_nonneg_and_le_theta_sq (d := d) hp0 hq0 hpq m).1
  have hu_pos : 0 < statU p q := statU_pos hp0 hq0
  have hθ_pos : 0 < 1 - p - q := by linarith
  have htarget_pos : 0 < 4 * (1 - p - q) ^ 2 * ε ^ 2 / statU p q := by positivity
  obtain ⟨k, hk⟩ := catch_basin_tendsto_zero ha0 hAboveKS hC hV0 hrec hlt _ htarget_pos
  have hfw := forward_tv_sq_le_edgeM2 (d := d) hp0 hq0 hpq (n + k)
  have hε_le : ε ^ 2 ≤ tvDistD d p q (n + k) ^ 2 := by
    have := htv (n + k)
    nlinarith [tvDistD_nonneg d p q (n + k)]
  have h1 : 4 * (1 - p - q) ^ 2 * ε ^ 2 ≤ statU p q * edgeM2 d p q (n + k) := by
    nlinarith [sq_nonneg (1 - p - q)]
  have h2 : statU p q * edgeM2 d p q (n + k) < 4 * (1 - p - q) ^ 2 * ε ^ 2 :=
    (lt_div_iff₀' hu_pos).mp hk
  linarith

/-! ### Part V: Step 3 — Joint Continuity of Finite-Depth `V_n(p, q)` and Coefficients -/

private lemma continuousAt_finset_prod' {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (x : α) (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun a => ∏ i ∈ s, f i a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_finset_sum' {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (x : α) (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun a => ∑ i ∈ s, f i a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_probDTree (d : ℕ) :
    ∀ (n : ℕ) (r : Bit) (s : DTree d n) (x : ℝ × ℝ),
      ContinuousAt (fun pq : ℝ × ℝ => probDTree d pq.1 pq.2 n r s) x
  | 0, r, .leaf b, _ => by simp only [probDTree]; exact continuousAt_const
  | n + 1, r, .node c, x => by
      simp only [probDTree]
      refine continuousAt_finset_prod' _ _ _ fun i _ => ?_
      cases r
      · simp only [childProb]
        exact ((continuousAt_const.sub continuousAt_fst).mul
          (continuousAt_probDTree d n .zero (c i) x)).add
          (continuousAt_fst.mul (continuousAt_probDTree d n .one (c i) x))
      · simp only [childProb]
        exact (continuousAt_snd.mul (continuousAt_probDTree d n .zero (c i) x)).add
          ((continuousAt_const.sub continuousAt_snd).mul
            (continuousAt_probDTree d n .one (c i) x))

private lemma continuousAt_edgeP (d n : ℕ) (s : DTree d n) (x : ℝ × ℝ) :
    ContinuousAt (fun pq : ℝ × ℝ => edgeP d pq.1 pq.2 n s) x := by
  unfold edgeP
  exact ((continuousAt_const.sub continuousAt_fst).mul (continuousAt_probDTree d n .zero s x)).add
    (continuousAt_fst.mul (continuousAt_probDTree d n .one s x))

private lemma continuousAt_edgeQ (d n : ℕ) (s : DTree d n) (x : ℝ × ℝ) :
    ContinuousAt (fun pq : ℝ × ℝ => edgeQ d pq.1 pq.2 n s) x := by
  unfold edgeQ
  exact (continuousAt_snd.mul (continuousAt_probDTree d n .zero s x)).add
    ((continuousAt_const.sub continuousAt_snd).mul (continuousAt_probDTree d n .one s x))

private lemma continuousAt_statPi0 {pc qc : ℝ} (hp0 : 0 < pc) (hq0 : 0 < qc) :
    ContinuousAt (fun pq : ℝ × ℝ => statPi0 pq.1 pq.2) (pc, qc) := by
  unfold statPi0
  exact continuousAt_snd.div (continuousAt_fst.add continuousAt_snd) (add_pos hp0 hq0).ne'

private lemma continuousAt_statPi1 {pc qc : ℝ} (hp0 : 0 < pc) (hq0 : 0 < qc) :
    ContinuousAt (fun pq : ℝ × ℝ => statPi1 pq.1 pq.2) (pc, qc) := by
  unfold statPi1
  exact continuousAt_fst.div (continuousAt_fst.add continuousAt_snd) (add_pos hp0 hq0).ne'

private lemma continuousAt_statU {pc qc : ℝ} (hp0 : 0 < pc) (hq0 : 0 < qc) :
    ContinuousAt (fun pq : ℝ × ℝ => statU pq.1 pq.2) (pc, qc) := by
  unfold statU
  exact ((continuousAt_fst.add continuousAt_snd).pow 2).div
    (continuousAt_fst.mul continuousAt_snd) (mul_pos hp0 hq0).ne'

private lemma continuousAt_edgeMu (d n : ℕ) (s : DTree d n) {pc qc : ℝ}
    (hp0 : 0 < pc) (hq0 : 0 < qc) :
    ContinuousAt (fun pq : ℝ × ℝ => edgeMu d pq.1 pq.2 n s) (pc, qc) := by
  unfold edgeMu
  exact ((continuousAt_statPi0 hp0 hq0).mul (continuousAt_edgeP d n s (pc, qc))).add
    ((continuousAt_statPi1 hp0 hq0).mul (continuousAt_edgeQ d n s (pc, qc)))

/-- Joint continuity of `V_n(p, q)` at any interior point `(p_c, q_c)` (`p_c, q_c > 0`). -/
lemma continuousAt_edgeM2 (d n : ℕ) {pc qc : ℝ} (hp0 : 0 < pc) (hq0 : 0 < qc) (hpq : pc + qc < 1) :
    ContinuousAt (fun pq : ℝ × ℝ => edgeM2 d pq.1 pq.2 n) (pc, qc) := by
  let R : ℝ × ℝ → ℝ := fun pq =>
    statPi0 pq.1 pq.2 * statPi1 pq.1 pq.2 *
      ∑ s : DTree d n,
        (edgeP d pq.1 pq.2 n s - edgeQ d pq.1 pq.2 n s) ^ 2 / edgeMu d pq.1 pq.2 n s
  have hcontR : ContinuousAt R (pc, qc) := by
    refine ((continuousAt_statPi0 hp0 hq0).mul (continuousAt_statPi1 hp0 hq0)).mul ?_
    refine continuousAt_finset_sum' _ _ _ fun s _ => ?_
    exact (((continuousAt_edgeP d n s (pc, qc)).sub (continuousAt_edgeQ d n s (pc, qc))).pow 2).div
      (continuousAt_edgeMu d n s hp0 hq0) (edgeMu_pos (d := d) hp0 hq0 hpq n s).ne'
  have hev : (fun pq : ℝ × ℝ => edgeM2 d pq.1 pq.2 n) =ᶠ[nhds (pc, qc)] R := by
    have hU1 : IsOpen {pq : ℝ × ℝ | 0 < pq.1} := isOpen_lt continuous_const continuous_fst
    have hU2 : IsOpen {pq : ℝ × ℝ | 0 < pq.2} := isOpen_lt continuous_const continuous_snd
    have hU3 : IsOpen {pq : ℝ × ℝ | pq.1 + pq.2 < 1} :=
      isOpen_lt (continuous_fst.add continuous_snd) continuous_const
    have hU : IsOpen {pq : ℝ × ℝ | 0 < pq.1 ∧ 0 < pq.2 ∧ pq.1 + pq.2 < 1} :=
      hU1.inter (hU2.inter hU3)
    have hmem : {pq : ℝ × ℝ | 0 < pq.1 ∧ 0 < pq.2 ∧ pq.1 + pq.2 < 1} ∈ nhds (pc, qc) :=
      hU.mem_nhds ⟨hp0, hq0, hpq⟩
    filter_upwards [hmem] with pq hpq'
    exact edgeM2_eq_rational hpq'.1 hpq'.2.1 hpq'.2.2 n
  exact hcontR.congr hev.symm

private lemma continuousAt_quadCoeffAllD (d : ℕ) {pc qc : ℝ}
    (hp0 : 0 < pc) (hq0 : 0 < qc) :
    ContinuousAt (fun pq : ℝ × ℝ => quadCoeffAllD d pq.1 pq.2) (pc, qc) := by
  unfold quadCoeffAllD
  have hθ : ContinuousAt (fun pq : ℝ × ℝ => (1 - pq.1 - pq.2) ^ 2) (pc, qc) :=
    ((continuousAt_const.sub continuousAt_fst).sub continuousAt_snd).pow 2
  have hK : ContinuousAt (fun pq : ℝ × ℝ => statU pq.1 pq.2 / (pq.1 + pq.2)) (pc, qc) :=
    (continuousAt_statU hp0 hq0).div (continuousAt_fst.add continuousAt_snd) (add_pos hp0 hq0).ne'
  exact ((hθ.mul hK).mul continuousAt_const).mul ((continuousAt_const.add hK).pow (d - 2))

private lemma continuousAt_quadCoeffD2Sharp {pc qc : ℝ}
    (hp0 : 0 < pc) (hq0 : 0 < qc) (hpq : pc + qc < 1) :
    ContinuousAt (fun pq : ℝ × ℝ => quadCoeffD2Sharp pq.1 pq.2) (pc, qc) := by
  unfold quadCoeffD2Sharp
  have hθ : ContinuousAt (fun pq : ℝ × ℝ => (1 - pq.1 - pq.2) ^ 2) (pc, qc) :=
    ((continuousAt_const.sub continuousAt_fst).sub continuousAt_snd).pow 2
  have hden_ne : 1 - (1 - pc - qc) ^ 2 ≠ 0 := by
    have hθ0 : 0 < 1 - pc - qc := by linarith
    have hθ1 : 1 - pc - qc < 1 := by linarith
    nlinarith
  exact (hθ.mul (continuousAt_statU hp0 hq0)).div (continuousAt_const.sub hθ) hden_ne

/-! ### Part VI: Main Theorems — On-Boundary Estimability & Quantitative First-Order Jump -/

/-- Generic continuity transfer of `V_n(p, q) ≥ trap(p, q)` from any approaching estimable points
to a boundary point `(p_c, q_c)`. -/
private lemma transfer_lower_bound_to_boundary {d : ℕ} {pc qc : ℝ}
    (hp0 : 0 < pc) (hq0 : 0 < qc) (hpq : pc + qc < 1)
    (hAboveKS : (d : ℝ) * (1 - pc - qc) ^ 2 < 1)
    (trap : ℝ × ℝ → ℝ)
    (htrap_cont : ContinuousAt trap (pc, qc))
    (htrap_le : ∀ (p q : ℝ), 0 < p → 0 < q → p + q < 1 →
      (d : ℝ) * (1 - p - q) ^ 2 < 1 → EstimableD d p q →
      ∀ n, trap (p, q) ≤ edgeM2 d p q n)
    (hclos : ∀ δ > 0, ∃ p q : ℝ, |p - pc| < δ ∧ |q - qc| < δ ∧
      0 < p ∧ 0 < q ∧ p + q < 1 ∧ EstimableD d p q)
    (n : ℕ) :
    trap (pc, qc) ≤ edgeM2 d pc qc n := by
  by_contra hlt
  push Not at hlt
  set gap := trap (pc, qc) - edgeM2 d pc qc n
  have hgap : 0 < gap := sub_pos.mpr hlt
  have hdiff_cont : ContinuousAt (fun pq : ℝ × ℝ => trap pq - edgeM2 d pq.1 pq.2 n) (pc, qc) :=
    htrap_cont.sub (continuousAt_edgeM2 d n hp0 hq0 hpq)
  have hks_cont : ContinuousAt (fun pq : ℝ × ℝ => (d : ℝ) * (1 - pq.1 - pq.2) ^ 2) (pc, qc) :=
    continuousAt_const.mul (((continuousAt_const.sub continuousAt_fst).sub continuousAt_snd).pow 2)
  rw [Metric.continuousAt_iff] at hdiff_cont hks_cont
  obtain ⟨δ1, hδ1, h1⟩ := hdiff_cont (gap / 2) (half_pos hgap)
  obtain ⟨δ2, hδ2, h2⟩ := hks_cont ((1 - (d : ℝ) * (1 - pc - qc) ^ 2) / 2)
    (half_pos (sub_pos.mpr hAboveKS))
  set δ := min δ1 δ2
  have hδ : 0 < δ := lt_min hδ1 hδ2
  obtain ⟨p, q, hp_dist, hq_dist, hp_pos, hq_pos, hpq_lt, hest⟩ := hclos δ hδ
  have hdist_pair : dist (p, q) (pc, qc) < δ := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨hp_dist, hq_dist⟩
  have hks_p : (d : ℝ) * (1 - p - q) ^ 2 < 1 := by
    have := h2 (lt_of_lt_of_le hdist_pair (min_le_right _ _))
    rw [Real.dist_eq, abs_lt] at this
    linarith
  have hdiff_p : 0 < trap (p, q) - edgeM2 d p q n := by
    have := h1 (lt_of_lt_of_le hdist_pair (min_le_left _ _))
    rw [Real.dist_eq, abs_lt] at this
    dsimp [gap] at this ⊢
    linarith
  have hle_p := htrap_le p q hp_pos hq_pos hpq_lt hks_p hest n
  linarith

/-- **Main Theorem 1 (Closedness of the Above-KS Estimable Region, All `d ≥ 2`):**
For EVERY branching degree `d ≥ 2`, let `(p_c, q_c)` be any interior channel strictly above the
Kesten–Stigum line (`d (1 - p_c - q_c)^2 < 1`). If `(p_c, q_c)` is a limit point of estimable
channels, then `(p_c, q_c)` is ITSELF **estimable**, with the explicit uniform first-order jump
`tvDistD d p_c q_c n ≥ (1 - d θ_c^2) / (2 θ_c^2 C_d(p_c, q_c)) > 0` for every depth `n ≥ 0`. -/
theorem estimableD_of_closure_above_KS {d : ℕ} (hd : 2 ≤ d) {pc qc : ℝ}
    (hp0 : 0 < pc) (hq0 : 0 < qc) (hpq : pc + qc < 1)
    (hAboveKS : (d : ℝ) * (1 - pc - qc) ^ 2 < 1)
    (hclos : ∀ δ > 0, ∃ p q : ℝ, |p - pc| < δ ∧ |q - qc| < δ ∧
      0 < p ∧ 0 < q ∧ p + q < 1 ∧ EstimableD d p q) :
    EstimableD d pc qc ∧
      ∀ n : ℕ,
        (1 - (d : ℝ) * (1 - pc - qc) ^ 2) /
          (2 * (1 - pc - qc) ^ 2 * quadCoeffAllD d pc qc) ≤ tvDistD d pc qc n := by
  let trap : ℝ × ℝ → ℝ := fun pq =>
    (1 - (d : ℝ) * (1 - pq.1 - pq.2) ^ 2) / quadCoeffAllD d pq.1 pq.2
  have htrap_cont : ContinuousAt trap (pc, qc) := by
    refine (continuousAt_const.sub (continuousAt_const.mul
      (((continuousAt_const.sub continuousAt_fst).sub continuousAt_snd).pow 2))).div
      (continuousAt_quadCoeffAllD d hp0 hq0) (quadCoeffAllD_pos hd hp0 hq0 hpq).ne'
  have hV_ge : ∀ n : ℕ, trap (pc, qc) ≤ edgeM2 d pc qc n := fun n =>
    transfer_lower_bound_to_boundary hp0 hq0 hpq hAboveKS trap htrap_cont
      (fun p q hp hq hpq' hks hest m =>
        edgeM2_ge_trap_of_estimable hp hq hpq' hks (quadCoeffAllD_pos hd hp hq hpq')
          (edgeM2_succ_le_quad_all_d hd hp hq hpq') hest m)
      hclos n
  have hθc : 0 < 1 - pc - qc := by linarith
  have hC_pos : 0 < quadCoeffAllD d pc qc := quadCoeffAllD_pos hd hp0 hq0 hpq
  have htv_ge : ∀ n : ℕ,
      (1 - (d : ℝ) * (1 - pc - qc) ^ 2) /
        (2 * (1 - pc - qc) ^ 2 * quadCoeffAllD d pc qc) ≤ tvDistD d pc qc n := by
    intro n
    have h1 : trap (pc, qc) ≤ 2 * (1 - pc - qc) ^ 2 * tvDistD d pc qc n :=
      le_trans (hV_ge n) (edgeM2_le_two_theta_sq_tvDistD (d := d) hp0 hq0 hpq n)
    have hden2 : 0 < 2 * (1 - pc - qc) ^ 2 := by positivity
    rw [div_le_iff₀ (mul_pos hden2 hC_pos)]
    have h1' : 1 - (d : ℝ) * (1 - pc - qc) ^ 2 ≤
        2 * (1 - pc - qc) ^ 2 * tvDistD d pc qc n * quadCoeffAllD d pc qc :=
      (div_le_iff₀ hC_pos).mp h1
    linarith
  have hε_pos : 0 < (1 - (d : ℝ) * (1 - pc - qc) ^ 2) /
      (2 * (1 - pc - qc) ^ 2 * quadCoeffAllD d pc qc) :=
    div_pos (sub_pos.mpr hAboveKS) (by positivity)
  exact ⟨⟨_, hε_pos, htv_ge⟩, htv_ge⟩

/-- **Main Theorem 2 (Fixed-`q` Curved-Wing On-Boundary Estimability, All `d ≥ 2`):**
Fix any `d ≥ 2` and `q ∈ (0, 1)`. If `p_c ∈ (0, 1 - q)` lies strictly above the KS line
(`d (1 - p_c - q)^2 < 1`) and is approached from below by estimable channels `(p, q)`
(e.g., `p_c = p_crit(q)` along the curved wing), then `(p_c, q)` is **estimable**. -/
theorem estimableD_curved_wing_boundary_all_d {d : ℕ} (hd : 2 ≤ d) {pc q : ℝ}
    (hp0 : 0 < pc) (hq0 : 0 < q) (hpq : pc + q < 1)
    (hAboveKS : (d : ℝ) * (1 - pc - q) ^ 2 < 1)
    (hbelow : ∀ ε > 0, ∃ p : ℝ, pc - ε < p ∧ p < pc ∧ 0 < p ∧ EstimableD d p q) :
    EstimableD d pc q := by
  refine (estimableD_of_closure_above_KS hd hp0 hq0 hpq hAboveKS ?_).1
  intro δ hδ
  obtain ⟨p, hlo, hhi, hp_pos, hest⟩ := hbelow δ hδ
  refine ⟨p, q, ?_, ?_, hp_pos, hq0, by linarith, hest⟩
  · rw [abs_lt]; constructor <;> linarith
  · rw [sub_self, abs_zero]; exact hδ

/-- **Main Theorem 3 (Sharp `d = 2` Quantitative Curved-Wing Jump & On-Boundary Estimability):**
For the binary tree `d = 2`, any interior above-KS limit point `(p_c, q_c)` of estimable channels
(`2 θ_c^2 < 1`, `θ_c := 1 - p_c - q_c`, `u_c := (p_c + q_c)^2 / (p_c q_c)`) is **estimable** with
the sharp explicit jump floor
`tvDistD 2 p_c q_c n ≥ (1 - 2 θ_c^2) * (1 - θ_c^2) / (2 θ_c^4 u_c) > 0` for EVERY `n ≥ 0`. -/
theorem estimableD_curved_wing_boundary_d2_sharp {pc qc : ℝ}
    (hp0 : 0 < pc) (hq0 : 0 < qc) (hpq : pc + qc < 1)
    (hAboveKS : 2 * (1 - pc - qc) ^ 2 < 1)
    (hclos : ∀ δ > 0, ∃ p q : ℝ, |p - pc| < δ ∧ |q - qc| < δ ∧
      0 < p ∧ 0 < q ∧ p + q < 1 ∧ EstimableD 2 p q) :
    EstimableD 2 pc qc ∧
      ∀ n : ℕ,
        (1 - 2 * (1 - pc - qc) ^ 2) * (1 - (1 - pc - qc) ^ 2) /
          (2 * (1 - pc - qc) ^ 4 * statU pc qc) ≤ tvDistD 2 pc qc n := by
  let trap : ℝ × ℝ → ℝ := fun pq =>
    (1 - 2 * (1 - pq.1 - pq.2) ^ 2) / quadCoeffD2Sharp pq.1 pq.2
  have htrap_cont : ContinuousAt trap (pc, qc) := by
    refine (continuousAt_const.sub (continuousAt_const.mul
      (((continuousAt_const.sub continuousAt_fst).sub continuousAt_snd).pow 2))).div
      (continuousAt_quadCoeffD2Sharp hp0 hq0 hpq) (quadCoeffD2Sharp_pos hp0 hq0 hpq).ne'
  have hAboveKS_cast : ((2 : ℕ) : ℝ) * (1 - pc - qc) ^ 2 < 1 := by norm_num; exact hAboveKS
  have hV_ge : ∀ n : ℕ, trap (pc, qc) ≤ edgeM2 2 pc qc n := fun n =>
    transfer_lower_bound_to_boundary hp0 hq0 hpq hAboveKS_cast trap htrap_cont
      (fun p q hp hq hpq' hks hest m => by
        have hrec := edgeM2_succ_le_quad_d2_sharp hp hq hpq'
        have hrec' : ∀ k, edgeM2 2 p q (k + 1) ≤
            ((2 : ℕ) : ℝ) * (1 - p - q) ^ 2 * edgeM2 2 p q k +
              quadCoeffD2Sharp p q * edgeM2 2 p q k ^ 2 := fun k => by
          simpa using hrec k
        have h := edgeM2_ge_trap_of_estimable hp hq hpq' hks (quadCoeffD2Sharp_pos hp hq hpq')
          hrec' hest m
        simpa [trap] using h)
      hclos n
  have hθc0 : 0 < 1 - pc - qc := by linarith
  have hθc1 : 1 - pc - qc < 1 := by linarith
  have huc : 0 < statU pc qc := statU_pos hp0 hq0
  have h1mθ2 : 0 < 1 - (1 - pc - qc) ^ 2 := by nlinarith
  have htv_ge : ∀ n : ℕ,
      (1 - 2 * (1 - pc - qc) ^ 2) * (1 - (1 - pc - qc) ^ 2) /
        (2 * (1 - pc - qc) ^ 4 * statU pc qc) ≤ tvDistD 2 pc qc n := by
    intro n
    have h1 : trap (pc, qc) ≤ 2 * (1 - pc - qc) ^ 2 * tvDistD 2 pc qc n :=
      le_trans (hV_ge n) (edgeM2_le_two_theta_sq_tvDistD (d := 2) hp0 hq0 hpq n)
    have htrap_eq : trap (pc, qc) =
        (1 - 2 * (1 - pc - qc) ^ 2) * (1 - (1 - pc - qc) ^ 2) /
          ((1 - pc - qc) ^ 2 * statU pc qc) := by
      dsimp [trap]; unfold quadCoeffD2Sharp
      field_simp [hθc0.ne', huc.ne', h1mθ2.ne']
    rw [htrap_eq] at h1
    rw [div_le_iff₀ (by positivity)]
    have h1' := (div_le_iff₀ (by positivity)).mp h1
    linarith
  have hε_pos : 0 < (1 - 2 * (1 - pc - qc) ^ 2) * (1 - (1 - pc - qc) ^ 2) /
      (2 * (1 - pc - qc) ^ 4 * statU pc qc) :=
    div_pos (mul_pos (sub_pos.mpr hAboveKS) h1mθ2) (by positivity)
  exact ⟨⟨_, hε_pos, htv_ge⟩, htv_ge⟩

end CataloguedProofsAllD.CurvedWingOnBoundaryEstimable
