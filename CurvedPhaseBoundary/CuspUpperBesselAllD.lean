/-
Copyright (c) 2026 Root Bit Estimation Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Root Bit Estimation Contributors
-/
import CurvedPhaseBoundary.CuspUpperBesselAllD.Volterra
import CurvedPhaseBoundary.CuspBesselLowerAllD

/-!
# Exact All-`d` Bessel-`J₀` Cusp Asymptotic Upper Bound & Exact Two-Sided Limit (`d ≥ 2`)

This module completes the uniform all-`d` (`d ≥ 2`) matching Bessel-`J₀` cusp upper bound and
combines it with `CuspBesselLowerAllD.pCritD_bessel_cusp_lower_bound_all_d` to prove the exact
two-sided cusp asymptotic limit for EVERY branching degree `d ≥ 2`:
$$\lim_{q \to 0^+} \left(1 - \frac{1}{d} - p_{\mathrm{crit}}^{(d)}(q)\right)\ln\frac{1}{q}
  \;=\; \gamma_{\mathrm{crit}}^{(d)}
  \;:=\; \frac{j_{0,1}\,\ln d}{2\,d\,\sqrt{m^*(1 - m^*)}}
  \;\approx\; 2.54172377\,\frac{\ln d}{d}.$$

## Contents
- **Stage 0 (`stage0_zchannel_ceiling_all_d`):** Exact `d`-ary Z-channel recursion
  `u_{n+1} = 1 - (1 - (1 - p) u_n)^d` with elementary concavity/Bernoulli contraction bound
  `(1 - p) u_n ≤ (1 + ε₀/2) V_amp + r^n` (`r ≤ exp (-(9 / 10) α_d) < 1`), delivering
  `Degrades C_start (edgeTreeChanD d p q N₀)`.
- **Stage 3 (`stage3_renyi_basin_entry_all_d`):** Rényi-`(1 + ε)` contraction basin entry at
  `ε = 2 α_d / ln d` with `d (1 - p)^{1 + ε} ≤ 1 - α_d / 4`, closing `¬ EstimableD d p q` via
  `not_estimableD_of_renyi_basin_all_d`.
- **Flagship Upper Bound (`not_estimableD_cusp_matching_asymptotic_all_d`):** Full 4-stage
  Blackwell chain (Stage 0 → Stage 1 exponential wave → Stage 2 stretched Bessel-`J₀` Volterra
  flow → Stage 3 Rényi-`(1 + ε)` basin) proving `¬ EstimableD d p q` for all `γ < γ_crit^{(d)}`.
- **Grand Finale (`pCritD_cusp_exact_limit_all_d`):** Exact two-sided limit for EVERY `d ≥ 2`.
-/

namespace CataloguedProofsAllD.CuspUpperBesselAllD

open scoped Topology
open RootBitEstimation RootBitEstimationD CataloguedProofsAllD
open CataloguedProofsAllD.CurvedWingDetachmentAllD
open CataloguedProofsAllD.BlackwellContinuityAllD
open CataloguedProofsAllD.CuspBesselLowerAllD

/-! ### Part IV.A: Stage 0 — Exact `d`-ary Z-Channel Logistic Ceiling -/

/-- The 2-atom Z-channel `Z(u)` (`P true = u, P false = 1 - u`; `Q true = 0, Q false = 1`). -/
private def zChanD (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : BinChan Bool where
  P b := if b then u else 1 - u
  Q b := if b then 0 else 1
  P_nonneg b := by cases b <;> simp <;> linarith
  Q_nonneg b := by cases b <;> simp
  sum_P := by simp
  sum_Q := by simp

/-- Exact `d`-ary Z-channel recursion `u_0 = 1`, `u_{n+1} = 1 - (1 - (1 - p) u_n)^d`. -/
private noncomputable def zRecD (d : ℕ) (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => 1 - (1 - (1 - p) * zRecD d p n) ^ d

/-- Exact degradation `Degrades (zChanD (1 - (1 - a)^d)) (prodChanD d (zChanD a))` for ALL `d`. -/
private lemma degrades_zChanD_prodD (d : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    let b : ℝ := 1 - (1 - a) ^ d
    have hb0 : 0 ≤ b := by
      have : (1 - a) ^ d ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      linarith
    have hb1 : b ≤ 1 := by
      have : 0 ≤ (1 - a) ^ d := pow_nonneg (by linarith) d
      linarith
    Degrades (zChanD b hb0 hb1) (prodChanD d (zChanD a ha0 ha1)) := by
  dsimp only
  set b : ℝ := 1 - (1 - a) ^ d
  have hb0 : 0 ≤ b := by
    have : (1 - a) ^ d ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    dsimp [b]; linarith
  have hb1 : b ≤ 1 := by
    have : 0 ≤ (1 - a) ^ d := pow_nonneg (by linarith) d
    dsimp [b]; linarith
  let allF : Fin d → Bool := fun _ => false
  have hP_allF : (prodChanD d (zChanD a ha0 ha1)).P allF = (1 - a) ^ d := by
    simp [prodChanD, zChanD, allF]
  have hQ_eq : ∀ y : Fin d → Bool, (prodChanD d (zChanD a ha0 ha1)).Q y =
      if y = allF then 1 else 0 := by
    intro y
    by_cases hy : y = allF
    · subst hy; simp [prodChanD, zChanD, allF]
    · simp only [hy, ↓reduceIte]
      have hex : ∃ i : Fin d, y i = true := by
        by_contra hall; push Not at hall
        exact hy (funext fun i => by cases h : y i <;> [rfl; exact absurd h (hall i)])
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [zChanD, hi₀])
  by_cases hbz : b = 0
  · have hP_one : (prodChanD d (zChanD a ha0 ha1)).P allF = 1 := by
      rw [hP_allF]; dsimp [b] at hbz; linarith
    have hP_other : ∀ y : Fin d → Bool, y ≠ allF →
        (prodChanD d (zChanD a ha0 ha1)).P y = 0 := by
      intro y hy
      have hsum := (prodChanD d (zChanD a ha0 ha1)).sum_P
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ allF), hP_one] at hsum
      have hrest0 : ∑ x ∈ Finset.univ.erase allF, (prodChanD d (zChanD a ha0 ha1)).P x = 0 := by
        linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ =>
        (prodChanD d (zChanD a ha0 ha1)).P_nonneg x)).mp hrest0 y
        (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩)
    refine ⟨fun _ y => if y = allF then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro _ y; dsimp only; split_ifs <;> norm_num
    · intro _; simp
    · intro y
      change (prodChanD d (zChanD a ha0 ha1)).P y =
        ∑ x : Bool, (zChanD b hb0 hb1).P x * (if y = allF then 1 else 0)
      simp only [Fintype.sum_bool, zChanD, ↓reduceIte, Bool.false_eq_true, hbz, zero_mul,
        sub_zero, one_mul, zero_add]
      by_cases hy : y = allF
      · subst hy; simp only [↓reduceIte]; exact hP_one
      · simp only [hy, ↓reduceIte]; exact hP_other y hy
    · intro y
      change (prodChanD d (zChanD a ha0 ha1)).Q y =
        ∑ x : Bool, (zChanD b hb0 hb1).Q x * (if y = allF then 1 else 0)
      simp only [Fintype.sum_bool, zChanD, ↓reduceIte, Bool.false_eq_true, zero_mul, one_mul,
        zero_add]
      exact hQ_eq y
  · have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hbz)
    let K : Bool → (Fin d → Bool) → ℝ := fun x y =>
      if x then (if y = allF then 0 else (prodChanD d (zChanD a ha0 ha1)).P y / b)
      else (if y = allF then 1 else 0)
    refine ⟨K, ?_, ?_, ?_, ?_⟩
    · intro x y; cases x <;> dsimp [K]
      · split_ifs <;> norm_num
      · split_ifs
        · exact le_rfl
        · exact div_nonneg ((prodChanD d (zChanD a ha0 ha1)).P_nonneg y) hb_pos.le
    · intro x; cases x
      · simp [K]
      · dsimp [K]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ allF)]
        simp only [↓reduceIte, zero_add]
        have hcg : (∑ y ∈ Finset.univ.erase allF,
              if y = allF then 0 else (prodChanD d (zChanD a ha0 ha1)).P y / b) =
            (∑ y ∈ Finset.univ.erase allF, (prodChanD d (zChanD a ha0 ha1)).P y) / b := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun y hy => by simp [(Finset.mem_erase.mp hy).1]
        rw [hcg]
        have hsum := (prodChanD d (zChanD a ha0 ha1)).sum_P
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ allF), hP_allF] at hsum
        have hnum : (∑ y ∈ Finset.univ.erase allF, (prodChanD d (zChanD a ha0 ha1)).P y) = b := by
          dsimp [b]; linarith
        rw [hnum, div_self hbz]
    · intro y
      change (prodChanD d (zChanD a ha0 ha1)).P y = ∑ x : Bool, (zChanD b hb0 hb1).P x * K x y
      simp only [Fintype.sum_bool, zChanD, K, ↓reduceIte, Bool.false_eq_true]
      by_cases hy : y = allF
      · subst hy
        simp only [↓reduceIte, mul_zero, mul_one, zero_add]
        change (prodChanD d (zChanD a ha0 ha1)).P allF = 1 - b
        rw [hP_allF]; dsimp [b]; ring
      · simp only [hy, ↓reduceIte, mul_zero, add_zero]
        exact (mul_div_cancel₀ _ hbz).symm
    · intro y
      change (prodChanD d (zChanD a ha0 ha1)).Q y = ∑ x : Bool, (zChanD b hb0 hb1).Q x * K x y
      simp only [Fintype.sum_bool, zChanD, K, ↓reduceIte, Bool.false_eq_true, zero_mul, one_mul,
        zero_add]
      exact hQ_eq y

set_option maxHeartbeats 600000 in
-- Algebraic and Bernoulli-concavity estimates for the d-ary Z-channel recursion.
/-- Elementary `d`-ary Z-channel bounds & exponential convergence to `(1 + ε₀ / 2) V_amp`. -/
private lemma zRecD_bounds {d : ℕ} (hd : 2 ≤ d) {p ε₀ : ℝ}
    (hp0 : 0 < p) (hα_pos : 0 < (d : ℝ) * (1 - p) - 1)
    (hα_le : (d : ℝ) * (1 - p) - 1 ≤ min (1 / 1000) (ε₀ / 16))
    (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 2) :
    let α_d : ℝ := (d : ℝ) * (1 - p) - 1
    let V_amp : ℝ := 2 * α_d / ((d : ℝ) * ((d : ℝ) - 1) * (1 - p))
    let W : ℝ := (1 + ε₀ / 2) * V_amp
    let r : ℝ := (d : ℝ) * (1 - p) * (1 - W) ^ (d - 1)
    0 ≤ r ∧ r ≤ Real.exp (-(9 / 10 : ℝ) * α_d) ∧
    ∀ n : ℕ, 0 ≤ zRecD d p n ∧ zRecD d p n ≤ 1 ∧ (1 - p) * zRecD d p n ≤ W + r ^ n := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  set α_d : ℝ := (d : ℝ) * (1 - p) - 1
  have hα_1000 : α_d ≤ 1 / 1000 := hα_le.trans (min_le_left _ _)
  have hα_ε : α_d ≤ ε₀ / 16 := hα_le.trans (min_le_right _ _)
  have hd1mp_pos : 0 < (d : ℝ) * (1 - p) := by linarith
  have h1mp_pos : 0 < 1 - p := by nlinarith only [hd_pos, hd1mp_pos]
  set C2 : ℝ := (d : ℝ) * ((d : ℝ) - 1) / 2
  set V_amp : ℝ := 2 * α_d / ((d : ℝ) * ((d : ℝ) - 1) * (1 - p))
  set W : ℝ := (1 + ε₀ / 2) * V_amp
  set r : ℝ := (d : ℝ) * (1 - p) * (1 - W) ^ (d - 1)
  have hVamp_pos : 0 < V_amp := by dsimp [V_amp]; positivity
  have hW_pos : 0 < W := by dsimp [W]; positivity
  have h1mp_C2_Vamp : (1 - p) * C2 * V_amp = α_d := by
    dsimp [C2, V_amp]; field_simp [hd_pos.ne', hdm1_pos.ne', h1mp_pos.ne']
  have hdVamp_le : (d : ℝ) * V_amp ≤ 4 * α_d := by
    have hV_eq : V_amp = 2 * α_d / (((d : ℝ) - 1) * ((d : ℝ) * (1 - p))) := by
      dsimp [V_amp]; ring
    have hrew : (d : ℝ) * V_amp =
        (2 * α_d / ((d : ℝ) * (1 - p))) * ((d : ℝ) / ((d : ℝ) - 1)) := by
      rw [hV_eq]; field_simp [hd_pos.ne', hdm1_pos.ne', h1mp_pos.ne']
    rw [hrew]
    have h1 : 2 * α_d / ((d : ℝ) * (1 - p)) ≤ 2 * α_d :=
      div_le_self (by positivity) (by linarith)
    have h2 : (d : ℝ) / ((d : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ hdm1_pos]; linarith
    nlinarith only [h1, h2, hα_pos, div_nonneg (show 0 ≤ 2 * α_d by positivity) hd1mp_pos.le]
  have hW_le_half : W ≤ 1 / 2 := by
    have h1 : V_amp ≤ 2 * α_d := by nlinarith only [hd_ge2, hdVamp_le, hVamp_pos]
    dsimp [W]; nlinarith only [h1, hα_1000, hε₀, hε₀_le, hVamp_pos]
  have hr_nn : 0 ≤ r := by
    dsimp [r]; exact mul_nonneg hd1mp_pos.le (pow_nonneg (by linarith) _)
  -- Contraction rate bound: `r = d(1-p)(1-W)^{d-1} ≤ exp (-(9/10) α_d)`.
  have hr_le : r ≤ Real.exp (-(9 / 10 : ℝ) * α_d) := by
    have hdm1_V : (19 / 10 : ℝ) * α_d ≤ ((d : ℝ) - 1) * V_amp := by
      have hV_eq : ((d : ℝ) - 1) * V_amp = 2 * α_d / ((d : ℝ) * (1 - p)) := by
        dsimp [V_amp]; field_simp [hd_pos.ne', hdm1_pos.ne', h1mp_pos.ne']
      rw [hV_eq, le_div_iff₀ hd1mp_pos]
      nlinarith only [hα_pos, hα_1000]
    have hdm1_W : (19 / 10 : ℝ) * α_d ≤ ((d : ℝ) - 1) * W := by
      dsimp [W]
      have h1 : ((d : ℝ) - 1) * V_amp ≤ ((d : ℝ) - 1) * ((1 + ε₀ / 2) * V_amp) := by
        have h0 : 0 ≤ ((d : ℝ) - 1) * (ε₀ / 2 * V_amp) := by positivity
        linarith [show ((d : ℝ) - 1) * ((1 + ε₀ / 2) * V_amp) =
          ((d : ℝ) - 1) * V_amp + ((d : ℝ) - 1) * (ε₀ / 2 * V_amp) by ring]
      linarith only [hdm1_V, h1]
    have h1mW_exp : (1 - W) ^ (d - 1) ≤ Real.exp (-(((d : ℝ) - 1) * W)) := by
      have h1 : 1 - W ≤ Real.exp (-W) := by linarith [Real.add_one_le_exp (-W)]
      have hpow := pow_le_pow_left₀ (by linarith) h1 (d - 1)
      rw [← Real.exp_nat_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hpow
      convert hpow using 2; ring
    have hd1p_exp : (d : ℝ) * (1 - p) ≤ Real.exp α_d := by
      have := Real.add_one_le_exp α_d; dsimp [α_d] at this ⊢; linarith
    have hprod := mul_le_mul hd1p_exp h1mW_exp (pow_nonneg (by linarith) _) (Real.exp_pos _).le
    rw [← Real.exp_add] at hprod
    exact hprod.trans (Real.exp_le_exp.mpr (by linarith only [hdm1_W]))
  -- Sub-fixpoint inequality `g(W) := (1 - p) * (1 - (1 - W)^d) ≤ W`.
  have hgW_le : (1 - p) * (1 - (1 - W) ^ d) ≤ W := by
    have hcub := one_sub_pow_tail_le_cubic_allD hW_pos.le (by linarith) d
    have hmul := mul_le_mul_of_nonneg_left hcub h1mp_pos.le
    have hquad_eq : (1 - p) * (((d : ℝ) * ((d : ℝ) - 1) / 2) * W ^ 2) =
        (1 + ε₀ / 2) * α_d * W := by
      calc (1 - p) * (((d : ℝ) * ((d : ℝ) - 1) / 2) * W ^ 2)
          = ((1 - p) * C2 * V_amp) * ((1 + ε₀ / 2) * W) := by dsimp [C2, W]; ring
        _ = α_d * ((1 + ε₀ / 2) * W) := by rw [h1mp_C2_Vamp]
        _ = (1 + ε₀ / 2) * α_d * W := by ring
    have hcub_le : (1 - p) * (((d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) / 6) * W ^ 3) ≤
        (ε₀ / 2) * α_d * W := by
      have h1 : (1 - p) * (((d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) / 6) * W ^ 3) ≤
          (1 - p) * C2 * V_amp * ((1 + ε₀ / 2) ^ 2 * ((d : ℝ) * V_amp) * W / 3) := by
        have hdm2 : (d : ℝ) - 2 ≤ (d : ℝ) := by linarith
        have hnn : 0 ≤ (1 - p) * C2 * W ^ 3 / 3 := by dsimp [C2]; positivity
        have hm := mul_le_mul_of_nonneg_right hdm2 hnn
        have hrew1 : ((d : ℝ) - 2) * ((1 - p) * C2 * W ^ 3 / 3) =
            (1 - p) * (((d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) / 6) * W ^ 3) := by
          dsimp [C2]; ring
        have hrew2 : (d : ℝ) * ((1 - p) * C2 * W ^ 3 / 3) =
            (1 - p) * C2 * V_amp * ((1 + ε₀ / 2) ^ 2 * ((d : ℝ) * V_amp) * W / 3) := by
          dsimp [W]; ring
        linarith only [hm, hrew1, hrew2]
      rw [h1mp_C2_Vamp] at h1
      have h2 : (1 + ε₀ / 2) ^ 2 * ((d : ℝ) * V_amp) / 3 ≤ 4 * α_d := by
        have hsq : (1 + ε₀ / 2) ^ 2 ≤ 2 := by nlinarith only [hε₀, hε₀_le]
        have hm := mul_le_mul hsq hdVamp_le (by positivity) (by norm_num)
        linarith only [hm, hα_pos]
      have h3 : α_d * ((1 + ε₀ / 2) ^ 2 * ((d : ℝ) * V_amp) * W / 3) ≤ 4 * α_d ^ 2 * W := by
        have hm := mul_le_mul_of_nonneg_right h2 hW_pos.le
        have hm2 := mul_le_mul_of_nonneg_left hm hα_pos.le
        linarith only [hm2,
          show α_d * ((1 + ε₀ / 2) ^ 2 * ((d : ℝ) * V_amp) / 3 * W) =
            α_d * ((1 + ε₀ / 2) ^ 2 * ((d : ℝ) * V_amp) * W / 3) by ring,
          show α_d * (4 * α_d * W) = 4 * α_d ^ 2 * W by ring]
      have h4 : 4 * α_d ^ 2 * W ≤ (ε₀ / 2) * α_d * W := by
        have hm := mul_le_mul_of_nonneg_left hα_ε (show 0 ≤ 4 * α_d * W by positivity)
        have hnn : 0 ≤ ε₀ * α_d * W := by positivity
        linarith only [hm, hnn]
      linarith only [h1, h3, h4]
    have hlin : (1 - p) * ((d : ℝ) * W) = W + α_d * W := by dsimp [α_d]; ring
    linarith only [hmul, hlin, hquad_eq, hcub_le,
      show (1 - p) * ((d : ℝ) * W - ((d : ℝ) * ((d : ℝ) - 1) / 2) * W ^ 2 +
          ((d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) / 6) * W ^ 3) =
        (1 - p) * ((d : ℝ) * W) - (1 - p) * (((d : ℝ) * ((d : ℝ) - 1) / 2) * W ^ 2) +
        (1 - p) * (((d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) / 6) * W ^ 3) by ring]
  change 0 ≤ r ∧ r ≤ Real.exp (-(9 / 10 : ℝ) * α_d) ∧
    ∀ n : ℕ, 0 ≤ zRecD d p n ∧ zRecD d p n ≤ 1 ∧ (1 - p) * zRecD d p n ≤ W + r ^ n
  refine ⟨hr_nn, hr_le, fun n => ?_⟩
  induction n with
  | zero =>
      dsimp only [zRecD]; rw [pow_zero, mul_one]
      exact ⟨zero_le_one, le_rfl, by linarith [hp0, hW_pos]⟩
  | succ n ih =>
      rcases ih with ⟨h0, h1, hhi⟩
      set w : ℝ := (1 - p) * zRecD d p n
      have hw0 : 0 ≤ w := mul_nonneg h1mp_pos.le h0
      have hw1 : w ≤ 1 := by dsimp [w]; nlinarith only [hp0, h0, h1]
      have hsucc : zRecD d p (n + 1) = 1 - (1 - w) ^ d := by dsimp [zRecD, w]
      have h0' : 0 ≤ zRecD d p (n + 1) := by
        rw [hsucc]
        linarith [pow_le_one₀ (by linarith : 0 ≤ 1 - w) (by linarith : 1 - w ≤ 1) (n := d)]
      have h1' : zRecD d p (n + 1) ≤ 1 := by
        rw [hsucc]; linarith [pow_nonneg (by linarith : 0 ≤ 1 - w) d]
      refine ⟨h0', h1', ?_⟩
      rw [hsucc]
      rcases le_total w W with hwW | hWw
      · have hmono : (1 - W) ^ d ≤ (1 - w) ^ d :=
          pow_le_pow_left₀ (by linarith) (by linarith) d
        have hstep : (1 - p) * (1 - (1 - w) ^ d) ≤ (1 - p) * (1 - (1 - W) ^ d) :=
          mul_le_mul_of_nonneg_left (by linarith) h1mp_pos.le
        have hrn : 0 ≤ r ^ (n + 1) := pow_nonneg hr_nn (n + 1)
        linarith only [hstep, hgW_le, hrn]
      · -- Concavity step via Bernoulli on `(1 - w) = (1 - W) * (1 - (w - W) / (1 - W))`:
        have h1mW_pos : 0 < 1 - W := by linarith
        set t : ℝ := (w - W) / (1 - W)
        have ht0 : 0 ≤ t := div_nonneg (by linarith) h1mW_pos.le
        have ht_le1 : t ≤ 1 := (div_le_one h1mW_pos).mpr (by linarith)
        have hfac : 1 - w = (1 - W) * (1 - t) := by
          dsimp [t]; field_simp [h1mW_pos.ne']; ring
        have hbern : 1 - (d : ℝ) * t ≤ (1 - t) ^ d := bernoulli_ge_allD ht0 ht_le1 d
        have hpow_ge : (1 - W) ^ d - (d : ℝ) * (1 - W) ^ (d - 1) * (w - W) ≤ (1 - w) ^ d := by
          rw [hfac, mul_pow]
          have hm := mul_le_mul_of_nonneg_left hbern (pow_nonneg h1mW_pos.le d)
          have hrew : (1 - W) ^ d * (1 - (d : ℝ) * t) =
              (1 - W) ^ d - (d : ℝ) * (1 - W) ^ (d - 1) * (w - W) := by
            have hpow_sp : (1 - W) ^ d = (1 - W) ^ (d - 1) * (1 - W) := by
              conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
            dsimp [t]
            rw [mul_sub, mul_one, hpow_sp]
            field_simp [h1mW_pos.ne']
          linarith only [hm, hrew]
        have hstep : (1 - p) * (1 - (1 - w) ^ d) - (1 - p) * (1 - (1 - W) ^ d) ≤ r * (w - W) := by
          have hm := mul_le_mul_of_nonneg_left (show (1 - W) ^ d - (1 - w) ^ d ≤
            (d : ℝ) * (1 - W) ^ (d - 1) * (w - W) by linarith only [hpow_ge]) h1mp_pos.le
          dsimp [r]; linarith only [hm]
        have hw_le : w ≤ W + r ^ n := hhi
        have hmul_r : r * (w - W) ≤ r * r ^ n :=
          mul_le_mul_of_nonneg_left (by linarith only [hw_le]) hr_nn
        rw [pow_succ']; linarith only [hstep, hgW_le, hmul_r]

/-- Exact degradation `Degrades (zChanD (zRecD d p n)) (exactDTreeChan d p q n)` for all `n`. -/
private lemma degrades_zChanD_exactDTreeChan {d : ℕ} (hd : 2 ≤ d) {p q ε₀ : ℝ}
    (hp0 : 0 < p) (hα_pos : 0 < (d : ℝ) * (1 - p) - 1)
    (hα_le : (d : ℝ) * (1 - p) - 1 ≤ min (1 / 1000) (ε₀ / 16))
    (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 2)
    (hq0 : 0 ≤ q) (hpq : p + q ≤ 1) (n : ℕ) :
    let hp1 : p ≤ 1 := by
      have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      nlinarith only [this, hα_pos]
    let hq1 : q ≤ 1 := by linarith
    let hb := (zRecD_bounds hd hp0 hα_pos hα_le hε₀ hε₀_le).2.2 n
    Degrades (zChanD (zRecD d p n) hb.1 hb.2.1)
      (exactDTreeChan d hp0.le hp1 hq0 hq1 n) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hp1_lt : p < 1 := by nlinarith only [hd_pos, hα_pos]
  have hp1 : p ≤ 1 := hp1_lt.le
  have hq1 : q ≤ 1 := by linarith
  induction n with
  | zero =>
      dsimp only [zRecD]
      refine ⟨fun x t => if x then (if t = .leaf .zero then 1 else 0)
        else (if t = .leaf .one then 1 else 0), ?_, ?_, ?_, ?_⟩
      · intro x t; cases x <;> dsimp only <;> split_ifs <;> norm_num
      · intro x; cases x <;> rw [sum_dTree_zero] <;> simp
      · intro t; simp only [Fintype.sum_bool]
        cases t with | leaf b => cases b <;> simp [exactDTreeChan, probDTree, zChanD]
      · intro t; simp only [Fintype.sum_bool]
        cases t with | leaf b => cases b <;> simp [exactDTreeChan, probDTree, zChanD]
  | succ n ih =>
      set u := zRecD d p n
      have hub := (zRecD_bounds hd hp0 hα_pos hα_le hε₀ hε₀_le).2.2 n
      set a := (1 - p) * u
      have ha0 : 0 ≤ a := mul_nonneg (by linarith) hub.1
      have ha1 : a ≤ 1 := by dsimp [a]; nlinarith [hub.2.1]
      have hedge_pq := degrades_edgeStep hp0.le hp1 hq0 hq1 ih
      have hedge_0 := degrades_edgeStep_zero_q hp0.le hp1_lt hq0 hpq
        (zChanD u hub.1 hub.2.1)
      have hz_eq : Degrades (zChanD a ha0 ha1)
          (edgeStep hp0.le hp1 le_rfl zero_le_one (zChanD u hub.1 hub.2.1)) := by
        refine ⟨fun x y => if x = y then 1 else 0, ?_, ?_, ?_, ?_⟩
        · intro x y; dsimp only; split_ifs <;> norm_num
        · intro x; simp
        · intro y; simp only [Fintype.sum_bool]; cases y
          · simp [edgeStep, childProb, zChanD, a]; ring
          · simp [edgeStep, childProb, zChanD, a]
        · intro y; simp only [Fintype.sum_bool]; cases y <;> simp [edgeStep, childProb, zChanD]
      have hedge_tot : Degrades (zChanD a ha0 ha1) (edgeTreeChanD d hp0.le hp1 hq0 hq1 n) :=
        degrades_trans (degrades_trans hz_eq hedge_0) hedge_pq
      have hsucc_prod := (degrades_exactDTreeChan_succ_of_edge d hp0.le hp1 hq0 hq1 hedge_tot).1
      have hprod_z := degrades_zChanD_prodD d ha0 ha1
      have hrec_eq : zRecD d p (n + 1) = 1 - (1 - a) ^ d := rfl
      have hub1 := (zRecD_bounds hd hp0 hα_pos hα_le hε₀ hε₀_le).2.2 (n + 1)
      have hcast : Degrades (zChanD (zRecD d p (n + 1)) hub1.1 hub1.2.1)
          (zChanD (1 - (1 - a) ^ d)
            (by linarith [pow_le_one₀ (by linarith : 0 ≤ 1 - a) (by linarith : 1 - a ≤ 1) (n := d)])
            (by linarith [pow_nonneg (by linarith : 0 ≤ 1 - a) d])) := by
        refine ⟨fun x y => if x = y then 1 else 0, ?_, ?_, ?_, ?_⟩
        · intro x y; dsimp only; split_ifs <;> norm_num
        · intro x; simp
        · intro y; simp only [Fintype.sum_bool]; cases y <;> simp [zChanD, hrec_eq]
        · intro y; simp only [Fintype.sum_bool]; cases y <;> simp [zChanD]
      exact degrades_trans (degrades_trans hcast hprod_z) hsucc_prod

/-- **All-`d` Stage 0 Exact Z-Channel Ceiling Theorem (`d ≥ 2`):**
For ANY grid channel `C_start` whose tail dominates `V_amp * (1 + ε₀)` on `1 ≤ j ≤ M`, there
exists a finite depth `N₀` with `Degrades C_start (edgeTreeChanD d p q N₀)`! -/
lemma stage0_zchannel_ceiling_all_d {d M : ℕ} (hd : 2 ≤ d) {p q h ε₀ : ℝ}
    (hp0 : 0 < p) (hα_pos : 0 < (d : ℝ) * (1 - p) - 1)
    (hα_le : (d : ℝ) * (1 - p) - 1 ≤ min (1 / 1000) (ε₀ / 16))
    (hq0 : 0 < q) (hpq : p + q < 1)
    (hh : 0 < h) (hMh : (M : ℝ) * h = Real.log ((1 - p) / q))
    (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 2)
    {v₀ : ℕ → ℝ} (hv₀ : IsGridTail M v₀)
    (hv₀_ge : ∀ j : ℕ, 1 ≤ j → j ≤ M →
      let α_d : ℝ := (d : ℝ) * (1 - p) - 1
      let V_amp : ℝ := 2 * α_d / ((d : ℝ) * ((d : ℝ) - 1) * (1 - p))
      V_amp * (1 + ε₀) ≤ v₀ j) :
    let hp1 : p ≤ 1 := by
      have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      nlinarith only [this, hα_pos]
    let hq1 : q ≤ 1 := by linarith
    ∃ N₀ : ℕ, Degrades (gridUpperChan M h hh v₀ hv₀)
      (edgeTreeChanD d hp0.le hp1 hq0.le hq1 N₀) := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hp1_lt : p < 1 := by nlinarith only [hd_pos, hα_pos]
  have hp1 : p ≤ 1 := hp1_lt.le
  have hq1 : q ≤ 1 := by linarith
  have h1mp_pos : 0 < 1 - p := by nlinarith only [hd_pos, hα_pos]
  set α_d : ℝ := (d : ℝ) * (1 - p) - 1
  set V_amp : ℝ := 2 * α_d / ((d : ℝ) * ((d : ℝ) - 1) * (1 - p))
  have hVamp_pos : 0 < V_amp := by dsimp [V_amp]; positivity
  have hzb := zRecD_bounds hd hp0 hα_pos hα_le hε₀ hε₀_le
  dsimp only at hzb
  set W : ℝ := (1 + ε₀ / 2) * V_amp
  set r : ℝ := (d : ℝ) * (1 - p) * (1 - W) ^ (d - 1)
  have hr_nn : 0 ≤ r := hzb.1
  have hr_lt1 : r < 1 := lt_of_le_of_lt hzb.2.1 (Real.exp_lt_one_iff.mpr (by linarith))
  have hlim : Filter.Tendsto (fun n : ℕ => r ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt1
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim ((ε₀ / 2) * V_amp) (by positivity)
  have hpow_le : r ^ N₀ ≤ (ε₀ / 2) * V_amp := by
    have h1 := hN₀ N₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr_nn N₀)] at h1
    exact h1.le
  refine ⟨N₀, ?_⟩
  have hzbN := hzb.2.2 N₀
  set zN := zChanD (zRecD d p N₀) hzbN.1 hzbN.2.1
  set eZ := edgeStep hp0.le hp1 hq0.le hq1 zN
  have hdeg_z : Degrades eZ (edgeTreeChanD d hp0.le hp1 hq0.le hq1 N₀) :=
    degrades_edgeStep hp0.le hp1 hq0.le hq1
      (degrades_zChanD_exactDTreeChan hd hp0 hα_pos hα_le hε₀ hε₀_le hq0.le hpq.le N₀)
  have hexpM : Real.exp ((M : ℝ) * h) = (1 - p) / q := by
    rw [hMh, Real.exp_log (div_pos h1mp_pos hq0)]
  have hdeg_grid : Degrades (gridUpperChan M h hh v₀ hv₀) eZ := by
    refine degrades_gridUpperChan_of_hockeyStick hh hv₀ ?_ ?_
    · intro b hQ0
      change q * zN.P b + (1 - q) * zN.Q b = 0 at hQ0
      have hP0 : zN.P b = 0 := by
        have h1 : 0 ≤ q * zN.P b := mul_nonneg hq0.le (zN.P_nonneg b)
        have h2 : 0 ≤ (1 - q) * zN.Q b := mul_nonneg (by linarith) (zN.Q_nonneg b)
        exact (mul_eq_zero.mp (by linarith : q * zN.P b = 0)).resolve_left hq0.ne'
      have hQ0' : zN.Q b = 0 := by
        have h1 : 0 ≤ q * zN.P b := mul_nonneg hq0.le (zN.P_nonneg b)
        have h2 : 0 ≤ (1 - q) * zN.Q b := mul_nonneg (by linarith) (zN.Q_nonneg b)
        exact (mul_eq_zero.mp (by linarith : (1 - q) * zN.Q b = 0)).resolve_left (by linarith)
      change (1 - p) * zN.P b + p * zN.Q b = 0
      rw [hP0, hQ0']; ring
    · intro k
      have hkM : k.val ≤ M := by omega
      have hlam_ge1 : 1 ≤ Real.exp ((k.val : ℝ) * h) := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by positivity)
      have hhs_eZ : hockeyStick eZ (Real.exp ((k.val : ℝ) * h)) =
          (1 - p) * zRecD d p N₀ * (1 - Real.exp (((k.val : ℝ) - (M : ℝ)) * h)) := by
        unfold hockeyStick
        rw [Fintype.sum_bool]
        have hfalse : max 0 (eZ.P false - Real.exp ((k.val : ℝ) * h) * eZ.Q false) = 0 := by
          refine max_eq_left ?_
          dsimp [eZ, edgeStep, childProb, zN, zChanD]
          have h1 : (1 - p) * (1 - zRecD d p N₀) + p ≤ q * (1 - zRecD d p N₀) + (1 - q) := by
            nlinarith [hzbN.1, hpq]
          have hqnn : 0 ≤ q * (1 - zRecD d p N₀) + (1 - q) := by nlinarith [hzbN.2.1, hq0, hpq]
          nlinarith
        have htrue_eq : eZ.P true - Real.exp ((k.val : ℝ) * h) * eZ.Q true =
            (1 - p) * zRecD d p N₀ * (1 - Real.exp (((k.val : ℝ) - (M : ℝ)) * h)) := by
          dsimp [eZ, edgeStep, childProb, zN, zChanD]
          have hsp : Real.exp (((k.val : ℝ) - (M : ℝ)) * h) =
              Real.exp ((k.val : ℝ) * h) / Real.exp ((M : ℝ) * h) := by
            rw [← Real.exp_sub]; congr 1; ring
          rw [hsp, hexpM, div_div_eq_mul_div, mul_sub, mul_one]
          have hcancel : (1 - p) * zRecD d p N₀ * (Real.exp ((k.val : ℝ) * h) * q / (1 - p)) =
              Real.exp ((k.val : ℝ) * h) * (q * zRecD d p N₀) := by
            field_simp [h1mp_pos.ne']
          rw [hcancel]; ring
        have htrue_nn : 0 ≤ (1 - p) * zRecD d p N₀ *
            (1 - Real.exp (((k.val : ℝ) - (M : ℝ)) * h)) := by
          have hexp_le : Real.exp (((k.val : ℝ) - (M : ℝ)) * h) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
              (sub_nonpos.mpr (by exact_mod_cast hkM)) hh.le)
          have h1 : 0 ≤ (1 - p) * zRecD d p N₀ := mul_nonneg h1mp_pos.le hzbN.1
          nlinarith only [hexp_le, h1]
        rw [hfalse, add_zero, htrue_eq, max_eq_right htrue_nn]
      have hhs_c : V_amp * (1 + ε₀) * (1 - Real.exp (((k.val : ℝ) - (M : ℝ)) * h)) ≤
          hockeyStick (gridUpperChan M h hh v₀ hv₀) (Real.exp ((k.val : ℝ) * h)) := by
        rw [hockeyStick_gridUpperChan_eq hh hv₀ k.val hkM]
        have h1eh : 0 ≤ 1 - Real.exp (-h) := by
          linarith [Real.exp_le_one_iff.mpr (show -h ≤ 0 by linarith)]
        have hsum_ge : V_amp * (1 + ε₀) *
              ∑ j ∈ Finset.Ico k.val M, Real.exp (((k.val : ℝ) - (j : ℝ)) * h) ≤
            ∑ j ∈ Finset.Ico k.val M, Real.exp (((k.val : ℝ) - (j : ℝ)) * h) * v₀ (j + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj => ?_
          simp only [Finset.mem_Ico] at hj
          have h1 := hv₀_ge (j + 1) (by omega) (by omega)
          dsimp only at h1
          have h2 := mul_le_mul_of_nonneg_left h1
            (Real.exp_pos (((k.val : ℝ) - (j : ℝ)) * h)).le
          linarith
        have htel : (1 - Real.exp (-h)) *
              ∑ j ∈ Finset.Ico k.val M, Real.exp (((k.val : ℝ) - (j : ℝ)) * h) =
            1 - Real.exp (((k.val : ℝ) - (M : ℝ)) * h) := by
          rw [Finset.mul_sum]
          have hterm : ∀ j ∈ Finset.Ico k.val M,
              (1 - Real.exp (-h)) * Real.exp (((k.val : ℝ) - (j : ℝ)) * h) =
              Real.exp (((k.val : ℝ) - (j : ℝ)) * h) -
                Real.exp (((k.val : ℝ) - ((j + 1 : ℕ) : ℝ)) * h) := fun j _ => by
            have hexp : Real.exp (((k.val : ℝ) - ((j + 1 : ℕ) : ℝ)) * h) =
                Real.exp (((k.val : ℝ) - (j : ℝ)) * h) * Real.exp (-h) := by
              rw [← Real.exp_add]; congr 1; push_cast; ring
            rw [hexp]; ring
          rw [Finset.sum_congr rfl hterm,
            sum_Ico_telesc_allD (fun n => Real.exp (((k.val : ℝ) - (n : ℝ)) * h)) k.val M hkM]
          simp
        have hmul := mul_le_mul_of_nonneg_left hsum_ge h1eh
        rw [show (1 - Real.exp (-h)) * (V_amp * (1 + ε₀) *
            ∑ j ∈ Finset.Ico k.val M, Real.exp (((k.val : ℝ) - (j : ℝ)) * h)) =
          V_amp * (1 + ε₀) * ((1 - Real.exp (-h)) *
            ∑ j ∈ Finset.Ico k.val M, Real.exp (((k.val : ℝ) - (j : ℝ)) * h)) by ring,
          htel] at hmul
        exact hmul
      have hw_le : (1 - p) * zRecD d p N₀ ≤ V_amp * (1 + ε₀) := by
        have hW_add : W + (ε₀ / 2) * V_amp = V_amp * (1 + ε₀) := by dsimp [W]; ring
        linarith only [hzbN.2.2, hpow_le, hW_add]
      have h1et_nn : 0 ≤ 1 - Real.exp (((k.val : ℝ) - (M : ℝ)) * h) :=
        by linarith [Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (Nat.cast_le.mpr hkM)) hh.le)]
      rw [hhs_eZ]
      exact (mul_le_mul_of_nonneg_right hw_le h1et_nn).trans hhs_c
  exact degrades_trans hdeg_grid hdeg_z

/-! ### Part IV.B: Stage 3 — All-`d` Rényi-`(1 + ε)` Basin Entry -/

set_option maxHeartbeats 600000 in
-- Grid summation and integral comparison for the Rényi-(1 + ε) power divergence bound.
/-- Zero-discretization-error Rényi-`(1 + ε)` upper bound on a single-exponential-core grid
channel! -/
private lemma renyiPowerPhi_gridUpperChan_le_allD {M : ℕ} {h V_amp m_bot ε : ℝ}
    (hh : 0 < h) (hVamp : 0 ≤ V_amp) (hmb : 0 ≤ m_bot)
    (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 4)
    {v : ℕ → ℝ} (hv : IsGridTail M v)
    (hv_le : ∀ j : ℕ, 1 ≤ j → j ≤ M →
      v j ≤ 6 * V_amp * Real.exp (-((j : ℝ) * h) / 2) + V_amp * m_bot) :
    renyiPowerPhi ε (gridUpperChan M h hh v hv) ≤
      24 * V_amp * ε + V_amp * m_bot * Real.exp (ε * (M : ℝ) * h) := by
  set c := gridUpperChan M h hh v hv
  have h1 : 1 + renyiPowerPhi ε c = ∑ j : Fin (M + 2), c.Q j * (c.P j / c.Q j) ^ (1 + ε) := by
    unfold renyiPowerPhi
    have hsplit : (∑ j : Fin (M + 2), c.Q j * ((c.P j / c.Q j) ^ (1 + ε) - 1)) =
        (∑ j : Fin (M + 2), c.Q j * (c.P j / c.Q j) ^ (1 + ε)) - ∑ j : Fin (M + 2), c.Q j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, c.sum_Q]; ring
  have hsum_eq : (∑ j : Fin (M + 2), c.Q j * (c.P j / c.Q j) ^ (1 + ε)) =
      ∑ j ∈ Finset.range (M + 1), (v j - v (j + 1)) * Real.exp (ε * ((j : ℝ) * h)) := by
    rw [sum_fin_succ_split_allD (M + 1)]
    have hlast : c.Q ⟨M + 1, by omega⟩ *
        (c.P ⟨M + 1, by omega⟩ / c.Q ⟨M + 1, by omega⟩) ^ (1 + ε) = 0 := by
      have hP0 : c.P ⟨M + 1, by omega⟩ = 0 := by
        dsimp [c, gridUpperChan]; simp [show ¬ (M + 1 ≤ M) by omega]
      rw [hP0, zero_div, Real.zero_rpow (by linarith), mul_zero]
    rw [hlast, add_zero]
    have hterm : ∀ j : Fin (M + 1), c.Q ⟨j.val, by omega⟩ *
        (c.P ⟨j.val, by omega⟩ / c.Q ⟨j.val, by omega⟩) ^ (1 + ε) =
        (v j.val - v (j.val + 1)) * Real.exp (ε * ((j.val : ℝ) * h)) := by
      intro j
      have hjM : j.val ≤ M := by omega
      have hPeq : c.P ⟨j.val, by omega⟩ = v j.val - v (j.val + 1) := by
        dsimp [c, gridUpperChan]; simp [hjM]
      have hQeq : c.Q ⟨j.val, by omega⟩ =
          Real.exp (-((j.val : ℝ) * h)) * (v j.val - v (j.val + 1)) := by
        dsimp [c, gridUpperChan]; simp [hjM]
      rw [hPeq, hQeq]
      rcases eq_or_lt_of_le (show 0 ≤
          v j.val - v (j.val + 1) by linarith [(hv.anti j.val hjM).2]) with hd0 | hd_pos
      · rw [← hd0]; simp
      · have hrat : (v j.val - v (j.val + 1)) /
            (Real.exp (-((j.val : ℝ) * h)) * (v j.val - v (j.val + 1))) =
            Real.exp ((j.val : ℝ) * h) := by
          have hexp : Real.exp ((j.val : ℝ) * h) * Real.exp (-((j.val : ℝ) * h)) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          rw [div_eq_iff (mul_pos (Real.exp_pos _) hd_pos).ne', ← mul_assoc, hexp, one_mul]
        have hrpow_exp : Real.exp ((j.val : ℝ) * h) ^ (1 + ε) =
            Real.exp ((j.val : ℝ) * h * (1 + ε)) := by
          rw [← Real.exp_log (Real.rpow_pos_of_pos (Real.exp_pos _) _),
            Real.log_rpow (Real.exp_pos _), Real.log_exp]; congr 1; ring
        rw [hrat, hrpow_exp]
        have hexp2 : Real.exp (-((j.val : ℝ) * h)) * Real.exp ((j.val : ℝ) * h * (1 + ε)) =
            Real.exp (ε * ((j.val : ℝ) * h)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [show Real.exp (-((j.val : ℝ) * h)) * (v j.val - v (j.val + 1)) *
          Real.exp ((j.val : ℝ) * h * (1 + ε)) =
          (v j.val - v (j.val + 1)) * (Real.exp (-((j.val : ℝ) * h)) *
            Real.exp ((j.val : ℝ) * h * (1 + ε))) by ring, hexp2]
    simp_rw [hterm]
    exact Fin.sum_univ_eq_sum_range (fun j =>
      (v j - v (j + 1)) * Real.exp (ε * ((j : ℝ) * h))) (M + 1)
  have hp_one : (∑ j ∈ Finset.range (M + 1), (v j - v (j + 1))) = 1 := by
    rw [sum_range_telesc_allD v (M + 1), hv.v0, hv.vM1, sub_zero]
  have hphi_eq : renyiPowerPhi ε c =
      ∑ j ∈ Finset.Ico 1 (M + 1), v j *
        (Real.exp (ε * ((j : ℝ) * h)) - Real.exp (ε * (((j - 1 : ℕ) : ℝ) * h))) := by
    let w : ℕ → ℝ := fun j => Real.exp (ε * ((j : ℝ) * h)) - 1
    have hw0 : w 0 = 0 := by simp [w]
    have hdiff : renyiPowerPhi ε c = ∑ j ∈ Finset.range (M + 1), (v j - v (j + 1)) * w j := by
      have hsub : (∑ j ∈ Finset.range (M + 1), (v j - v (j + 1)) * Real.exp (ε * ((j : ℝ) * h))) -
          (∑ j ∈ Finset.range (M + 1), (v j - v (j + 1))) =
          ∑ j ∈ Finset.range (M + 1), (v j - v (j + 1)) * w j := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by dsimp [w]; ring
      linarith
    rw [hdiff]
    have hind : ∀ N : ℕ, (∑ j ∈ Finset.range (N + 1), (v j - v (j + 1)) * w j) =
        (∑ j ∈ Finset.Ico 1 (N + 1), v j * (w j - w (j - 1))) - v (N + 1) * w N := by
      intro N; induction N with
      | zero => simp [hw0]
      | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          conv_rhs => rw [Finset.sum_Ico_succ_top (show 1 ≤ N + 1 by omega)]
          simp only [Nat.add_sub_cancel]; ring
    rw [hind M, hv.vM1, zero_mul, sub_zero]
    exact Finset.sum_congr rfl fun j _ => by dsimp [w]; ring
  rw [hphi_eq]
  have hdw_nn : ∀ j ∈ Finset.Ico 1 (M + 1),
      0 ≤ Real.exp (ε * ((j : ℝ) * h)) - Real.exp (ε * (((j - 1 : ℕ) : ℝ) * h)) := by
    intro j hj; simp only [Finset.mem_Ico] at hj
    have hle : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show j - 1 ≤ j by omega)
    have hexp : Real.exp (ε * (((j - 1 : ℕ) : ℝ) * h)) ≤ Real.exp (ε * ((j : ℝ) * h)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle hh.le) hε0.le)
    linarith
  have hsum_split : (∑ j ∈ Finset.Ico 1 (M + 1), v j *
        (Real.exp (ε * ((j : ℝ) * h)) - Real.exp (ε * (((j - 1 : ℕ) : ℝ) * h)))) ≤
      (6 * V_amp) * (∑ j ∈ Finset.Ico 1 (M + 1), Real.exp (-((j : ℝ) * h) / 2) *
        (Real.exp (ε * ((j : ℝ) * h)) - Real.exp (ε * (((j - 1 : ℕ) : ℝ) * h)))) +
      (V_amp * m_bot) * (∑ j ∈ Finset.Ico 1 (M + 1),
        (Real.exp (ε * ((j : ℝ) * h)) - Real.exp (ε * (((j - 1 : ℕ) : ℝ) * h)))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    simp only [Finset.mem_Ico] at hj
    have h1 := mul_le_mul_of_nonneg_right (hv_le j hj.1 (by omega))
      (hdw_nn j (Finset.mem_Ico.mpr hj))
    linarith [show (6 * V_amp * Real.exp (-((j : ℝ) * h) / 2) + V_amp * m_bot) *
      (Real.exp (ε * ((j : ℝ) * h)) - Real.exp (ε * (((j - 1 : ℕ) : ℝ) * h))) =
      6 * V_amp * (Real.exp (-((j : ℝ) * h) / 2) *
        (Real.exp (ε * ((j : ℝ) * h)) - Real.exp (ε * (((j - 1 : ℕ) : ℝ) * h)))) +
      V_amp * m_bot * (Real.exp (ε * ((j : ℝ) * h)) -
        Real.exp (ε * (((j - 1 : ℕ) : ℝ) * h))) by ring]
  have hcore_le : (∑ j ∈ Finset.Ico 1 (M + 1), Real.exp (-((j : ℝ) * h) / 2) *
        (Real.exp (ε * ((j : ℝ) * h)) - Real.exp (ε * (((j - 1 : ℕ) : ℝ) * h)))) ≤ 4 * ε := by
    have hce : Continuous (fun x : ℝ => ε * Real.exp (-(1 / 2 - ε) * x)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hpiece : ∀ j ∈ Finset.Ico 1 (M + 1),
        Real.exp (-((j : ℝ) * h) / 2) *
          (Real.exp (ε * ((j : ℝ) * h)) - Real.exp (ε * (((j - 1 : ℕ) : ℝ) * h))) ≤
        ∫ x in (((j - 1 : ℕ) : ℝ) * h)..((j : ℝ) * h), ε * Real.exp (-(1 / 2 - ε) * x) := by
      intro j hj; simp only [Finset.mem_Ico] at hj
      have hle_end : ((j - 1 : ℕ) : ℝ) * h ≤ (j : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show j - 1 ≤ j by omega)) hh.le
      have hftc : Real.exp (ε * ((j : ℝ) * h)) - Real.exp (ε * (((j - 1 : ℕ) : ℝ) * h)) =
          ∫ x in (((j - 1 : ℕ) : ℝ) * h)..((j : ℝ) * h), ε * Real.exp (ε * x) := by
        have hd : ∀ x ∈ Set.uIcc (((j - 1 : ℕ) : ℝ) * h) ((j : ℝ) * h),
            HasDerivAt (fun t => Real.exp (ε * t)) (ε * Real.exp (ε * x)) x := fun x _ =>
          (((hasDerivAt_id' x).const_mul ε).exp).congr_deriv (by ring)
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
            continuous_id))).intervalIntegrable _ _)).symm
      rw [hftc, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hle_end
        ((continuous_const.mul (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _)
        (hce.intervalIntegrable _ _) fun x hx => ?_
      have hexp : Real.exp (-((j : ℝ) * h) / 2) * Real.exp (ε * x) ≤
          Real.exp (-(1 / 2 - ε) * x) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [hx.2])
      have h1 := mul_le_mul_of_nonneg_left hexp hε0.le
      linarith [show Real.exp (-((j : ℝ) * h) / 2) * (ε * Real.exp (ε * x)) =
        ε * (Real.exp (-((j : ℝ) * h) / 2) * Real.exp (ε * x)) by ring]
    have hsplit_int : ∀ N : ℕ,
        (∫ x in (0 : ℝ)..((N : ℝ) * h), ε * Real.exp (-(1 / 2 - ε) * x)) =
        ∑ j ∈ Finset.Ico 1 (N + 1),
          ∫ x in (((j - 1 : ℕ) : ℝ) * h)..((j : ℝ) * h), ε * Real.exp (-(1 / 2 - ε) * x) := by
      intro N; induction N with
      | zero => simp
      | succ N ih =>
          rw [Finset.sum_Ico_succ_top (by omega), ← ih]
          simp only [Nat.add_sub_cancel]
          exact (intervalIntegral.integral_add_adjacent_intervals
            (hce.intervalIntegrable _ _) (hce.intervalIntegrable _ _)).symm
    have hsum_int : (∑ j ∈ Finset.Ico 1 (M + 1), Real.exp (-((j : ℝ) * h) / 2) *
          (Real.exp (ε * ((j : ℝ) * h)) - Real.exp (ε * (((j - 1 : ℕ) : ℝ) * h)))) ≤
        ∫ x in (0 : ℝ)..((M : ℝ) * h), ε * Real.exp (-(1 / 2 - ε) * x) := by
      rw [hsplit_int M]; exact Finset.sum_le_sum hpiece
    have heval : (∫ x in (0 : ℝ)..((M : ℝ) * h), ε * Real.exp (-(1 / 2 - ε) * x)) =
        (ε / (1 / 2 - ε)) * (1 - Real.exp (-(1 / 2 - ε) * ((M : ℝ) * h))) := by
      have hden_ne : (1 / 2 : ℝ) - ε ≠ 0 := by linarith
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) ((M : ℝ) * h),
          HasDerivAt (fun t => -(ε / (1 / 2 - ε)) * Real.exp (-(1 / 2 - ε) * t))
            (ε * Real.exp (-(1 / 2 - ε) * x)) x := fun x _ => by
        have hlin := ((hasDerivAt_id' x).const_mul (-(1 / 2 - ε))).exp.const_mul
          (-(ε / (1 / 2 - ε)))
        refine hlin.congr_deriv ?_
        have hcancel : (ε / (1 / 2 - ε)) * (1 / 2 - ε) = ε := div_mul_cancel₀ ε hden_ne
        rw [show -(ε / (1 / 2 - ε)) * (Real.exp (-(1 / 2 - ε) * x) * (-(1 / 2 - ε) * 1)) =
          ((ε / (1 / 2 - ε)) * (1 / 2 - ε)) * Real.exp (-(1 / 2 - ε) * x) by ring, hcancel]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hce.intervalIntegrable _ _),
        mul_zero, Real.exp_zero]; ring
    rw [heval] at hsum_int
    have hdiv_le : ε / (1 / 2 - ε) ≤ 4 * ε := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have h1e_le : 1 - Real.exp (-(1 / 2 - ε) * ((M : ℝ) * h)) ≤ 1 := by
      linarith [Real.exp_pos (-(1 / 2 - ε) * ((M : ℝ) * h))]
    have h1e_nn : 0 ≤ 1 - Real.exp (-(1 / 2 - ε) * ((M : ℝ) * h)) := by
      linarith [Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (show -(1 / 2 - ε) ≤ 0 by linarith [hε_le]) (mul_nonneg (Nat.cast_nonneg M) hh.le))]
    nlinarith only [hsum_int, hdiv_le, h1e_le, h1e_nn,
      div_nonneg hε0.le (by linarith : (0 : ℝ) ≤ 1 / 2 - ε)]
  have hbulk_le : (∑ j ∈ Finset.Ico 1 (M + 1),
        (Real.exp (ε * ((j : ℝ) * h)) - Real.exp (ε * (((j - 1 : ℕ) : ℝ) * h)))) ≤
      Real.exp (ε * (M : ℝ) * h) := by
    have htel : ∀ N : ℕ, (∑ j ∈ Finset.Ico 1 (N + 1),
          (Real.exp (ε * ((j : ℝ) * h)) - Real.exp (ε * (((j - 1 : ℕ) : ℝ) * h)))) =
        Real.exp (ε * ((N : ℝ) * h)) - 1 := by
      intro N; induction N with
      | zero => simp
      | succ N ih =>
          rw [Finset.sum_Ico_succ_top (by omega), ih]; simp only [Nat.add_sub_cancel]; ring
    rw [htel M, show ε * ((M : ℝ) * h) = ε * (M : ℝ) * h by ring]; linarith
  have h1 := mul_le_mul_of_nonneg_left hcore_le (by positivity : (0 : ℝ) ≤ 6 * V_amp)
  have h2 := mul_le_mul_of_nonneg_left hbulk_le (by positivity : (0 : ℝ) ≤ V_amp * m_bot)
  linarith

set_option maxHeartbeats 600000 in
-- Stage 3 Rényi-(1 + ε) basin entry combining DPI, d-fold product identity, and contraction basin.
/-- **All-`d` Stage 3 Rényi-`(1 + ε)` Basin Entry Theorem (`¬ EstimableD d p q`, `d ≥ 2`):**
At `ε = 2 α_d / Real.log d` (`α_d = d (1 - p) - 1 ≤ 1 / 10000`), `prodChanD d C_bot` enters the
exact Rényi-`(1 + ε)` contraction basin with `c_ε = (1 - p)^(1 + ε)` and kills `EstimableD d p q`!
-/
lemma stage3_renyi_basin_entry_all_d {d M N_end : ℕ} (hd : 2 ≤ d) {p q h : ℝ}
    (hα_pos : 0 < (d : ℝ) * (1 - p) - 1) (hα_le : (d : ℝ) * (1 - p) - 1 ≤ 1 / 10000)
    (hq0 : 0 < q) (hpq : p + q < 1) (hh : 0 < h)
    (hεM : (2 * ((d : ℝ) * (1 - p) - 1) / Real.log (d : ℝ)) * ((M : ℝ) * h) ≤ 7)
    {v : ℕ → ℝ} (hv : IsGridTail M v)
    (hv_le : ∀ j : ℕ, 1 ≤ j → j ≤ M →
      let α_d : ℝ := (d : ℝ) * (1 - p) - 1
      let V_amp : ℝ := 2 * α_d / ((d : ℝ) * ((d : ℝ) - 1) * (1 - p))
      v j ≤ 6 * V_amp * Real.exp (-((j : ℝ) * h) / 2) + V_amp * (1 / (100 * Real.exp 7)))
    (hdeg : Degrades (gridUpperChan M h hh v hv)
      (edgeTreeChanD d (p := p) (q := q)
        (by
          have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          nlinarith)
        (by
          have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
          nlinarith)
        hq0.le (by
          have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          nlinarith) N_end)) :
    ¬ EstimableD d p q := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  set α_d : ℝ := (d : ℝ) * (1 - p) - 1
  have hd1mp_pos : 0 < (d : ℝ) * (1 - p) := by linarith
  have h1mp_pos : 0 < 1 - p := by nlinarith only [hd_pos, hd1mp_pos]
  have hp0 : 0 < p := by nlinarith only [hd_ge2, hα_le]
  have hp1 : p < 1 := by linarith
  have hq1 : q < 1 := by linarith
  have hlogd_ge : (3 / 5 : ℝ) ≤ Real.log (d : ℝ) := by
    have hlog2 := log_inv_one_sub_ge_three_fifths_allD (p := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)
    rw [show (1 : ℝ) / (1 - (1 / 2 : ℝ)) = 2 by norm_num] at hlog2
    exact hlog2.trans (Real.log_le_log (by norm_num) hd_ge2)
  have hlogd_pos : 0 < Real.log (d : ℝ) := by linarith
  set ε : ℝ := 2 * α_d / Real.log (d : ℝ)
  have hε0 : 0 < ε := div_pos (by positivity) hlogd_pos
  have hε_le : ε ≤ 1 / 3000 := by
    dsimp [ε]; rw [div_le_iff₀ hlogd_pos]; nlinarith only [hα_le, hlogd_ge]
  have hε_lt1 : ε < 1 := by linarith
  set c_ε : ℝ := (1 - p) ^ (1 + ε)
  have hcε_pos : 0 < c_ε := Real.rpow_pos_of_pos h1mp_pos (1 + ε)
  -- Prove `d * c_ε ≤ 1 - α_d / 4`!
  have hdcε_le : (d : ℝ) * c_ε ≤ 1 - α_d / 4 := by
    have hlog_eq : Real.log ((d : ℝ) * c_ε) =
        -ε * Real.log (d : ℝ) + (1 + ε) * Real.log (1 + α_d) := by
      have h1 : 1 - p = (1 + α_d) / (d : ℝ) := by
        dsimp [α_d]; field_simp [hd_pos.ne']; ring
      rw [Real.log_mul hd_pos.ne' hcε_pos.ne']
      dsimp [c_ε]
      rw [Real.log_rpow h1mp_pos, h1, Real.log_div (by linarith) hd_pos.ne']
      ring
    have hlog_le : Real.log ((d : ℝ) * c_ε) ≤ -(α_d / 2) := by
      rw [hlog_eq]
      have hεld : ε * Real.log (d : ℝ) = 2 * α_d := div_mul_cancel₀ _ hlogd_pos.ne'
      have hlog1 : Real.log (1 + α_d) ≤ α_d := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + α_d by linarith); linarith
      nlinarith only [hεld, hlog1, hε0, hε_le, hα_pos]
    have hexp_le : (d : ℝ) * c_ε ≤ Real.exp (-(α_d / 2)) := by
      have h1 := Real.exp_le_exp.mpr hlog_le
      rwa [Real.exp_log (by positivity)] at h1
    have hinv : Real.exp (-(α_d / 2)) ≤ 1 - α_d / 4 := by
      have h1 : 1 + α_d / 2 ≤ Real.exp (α_d / 2) := by linarith [Real.add_one_le_exp (α_d / 2)]
      have hprod : Real.exp (-(α_d / 2)) * Real.exp (α_d / 2) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h2 : 1 ≤ (1 - α_d / 4) * (1 + α_d / 2) := by nlinarith only [hα_pos, hα_le]
      have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(α_d / 2))).le
      rw [hprod] at hm
      nlinarith only [hm, h2, hα_pos]
    exact hexp_le.trans hinv
  have hdcε_lt1 : (d : ℝ) * c_ε < 1 := by linarith only [hdcε_le, hα_pos]
  have hthresh : α_d / 8 ≤ min (1 / (2 * (d : ℝ) * c_ε))
      ((1 - (d : ℝ) * c_ε) / (2 * (d : ℝ) ^ 2 * c_ε ^ 2)) := by
    refine le_min ?_ ?_
    · rw [le_div_iff₀ (by positivity)]
      nlinarith only [hdcε_lt1, hα_pos, hα_le]
    · rw [le_div_iff₀ (by positivity)]
      have hsq : ((d : ℝ) * c_ε) ^ 2 ≤ 1 := by
        have := pow_le_one₀ (by positivity : 0 ≤ (d : ℝ) * c_ε) hdcε_lt1.le (n := 2)
        linarith
      have h1 : (2 * (d : ℝ) ^ 2 * c_ε ^ 2) * (α_d / 8) = ((d : ℝ) * c_ε) ^ 2 * (α_d / 4) := by
        ring
      nlinarith only [h1, hsq, hdcε_le, hα_pos]
  -- Bound `renyiPowerPhi ε (exactDTreeChan d (N_end + 1))` via `prodChanD d C_bot`!
  set C_bot := gridUpperChan M h hh v hv
  have hdeg_succ := (degrades_exactDTreeChan_succ_of_edge d hp0.le hp1.le hq0.le hq1.le hdeg).1
  have habs_prod : ∀ x : Fin d → Fin (M + 2), (prodChanD d C_bot).Q x = 0 →
      (prodChanD d C_bot).P x = 0 := by
    intro x hQ0
    dsimp [prodChanD] at hQ0 ⊢
    obtain ⟨i₀, _, hi₀⟩ := Finset.prod_eq_zero_iff.mp hQ0
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (gridUpperChan_absCont hh hv (x i₀) hi₀)
  have hdpi : renyiPowerPhi ε (exactDTreeChan d hp0.le hp1.le hq0.le hq1.le (N_end + 1)) ≤
      renyiPowerPhi ε (prodChanD d C_bot) :=
    renyiPowerPhi_le_of_degrades hε0 hdeg_succ habs_prod
      (probDTree_pos_of_pos d hp0 hp1 hq0 hq1 N_end .zero)
      (probDTree_pos_of_pos d hp0 hp1 hq0 hq1 N_end .one)
  set V_amp : ℝ := 2 * α_d / ((d : ℝ) * ((d : ℝ) - 1) * (1 - p))
  have hVamp_pos : 0 < V_amp := by dsimp [V_amp]; positivity
  have hdVamp_le : (d : ℝ) * V_amp ≤ 4 * α_d := by
    have hV_eq : V_amp = 2 * α_d / (((d : ℝ) - 1) * ((d : ℝ) * (1 - p))) := by
      dsimp [V_amp]; ring
    have hrew : (d : ℝ) * V_amp =
        (2 * α_d / ((d : ℝ) * (1 - p))) * ((d : ℝ) / ((d : ℝ) - 1)) := by
      rw [hV_eq]; field_simp [hd_pos.ne', hdm1_pos.ne', h1mp_pos.ne']
    rw [hrew]
    have h1 : 2 * α_d / ((d : ℝ) * (1 - p)) ≤ 2 * α_d :=
      div_le_self (by positivity) (by linarith)
    have h2 : (d : ℝ) / ((d : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ hdm1_pos]; linarith
    nlinarith only [h1, h2, hα_pos, div_nonneg (show 0 ≤ 2 * α_d by positivity) hd1mp_pos.le]
  have hPhi_bot_nn : 0 ≤ renyiPowerPhi ε C_bot := by
    have h1 : 0 ≤ 1 + renyiPowerPhi ε C_bot := by
      have hrew : 1 + renyiPowerPhi ε C_bot =
          ∑ j : Fin (M + 2), C_bot.Q j * (C_bot.P j / C_bot.Q j) ^ (1 + ε) := by
        unfold renyiPowerPhi
        have hsp : (∑ j : Fin (M + 2), C_bot.Q j * ((C_bot.P j / C_bot.Q j) ^ (1 + ε) - 1)) =
            (∑ j : Fin (M + 2), C_bot.Q j * (C_bot.P j / C_bot.Q j) ^ (1 + ε)) -
              ∑ j : Fin (M + 2), C_bot.Q j := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [hsp, C_bot.sum_Q]; ring
      rw [hrew]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (C_bot.Q_nonneg j)
        (Real.rpow_nonneg (div_nonneg (C_bot.P_nonneg j) (C_bot.Q_nonneg j)) _)
    -- Actually prove `0 ≤ renyiPowerPhi ε C_bot` directly from `x^(1+ε) - 1 ≥ (1+ε)(x - 1)`!
    unfold renyiPowerPhi
    have hpt : ∀ j : Fin (M + 2),
        (1 + ε) * (C_bot.P j - C_bot.Q j) ≤
          C_bot.Q j * ((C_bot.P j / C_bot.Q j) ^ (1 + ε) - 1) := by
      intro j
      rcases eq_or_lt_of_le (C_bot.Q_nonneg j) with hQj0 | hQj_pos
      · have hPj0 : C_bot.P j = 0 := gridUpperChan_absCont hh hv j hQj0.symm
        rw [← hQj0, hPj0]; simp
      · set r := C_bot.P j / C_bot.Q j
        have hr0 : 0 ≤ r := div_nonneg (C_bot.P_nonneg j) hQj_pos.le
        have hconv : 1 + (1 + ε) * (r - 1) ≤ r ^ (1 + ε) := by
          -- By convexity of `r ↦ r^(1+ε)` on `[0, ∞)`, or elementary `r = 0` vs `r > 0`:
          rcases eq_or_lt_of_le hr0 with hr_eq | hr_pos
          · rw [← hr_eq, Real.zero_rpow (by linarith)]; linarith
          · have h1 : ε * (1 - 1 / r) ≤ ε * Real.log r := by
              have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos hr_pos)
              rw [one_div, Real.log_inv] at hlog
              have hm := mul_le_mul_of_nonneg_left (show 1 - r⁻¹ ≤ Real.log r by linarith) hε0.le
              simpa [one_div] using hm
            have hber := Real.add_one_le_exp (ε * Real.log r)
            have hrpow : r ^ (1 + ε) = r * Real.exp (ε * Real.log r) := by
              rw [Real.rpow_add hr_pos, Real.rpow_one, Real.rpow_def_of_pos hr_pos]
              congr 2; ring
            have hmul := mul_le_mul_of_nonneg_left
              (show 1 + ε * (1 - 1 / r) ≤ Real.exp (ε * Real.log r) by linarith) hr_pos.le
            have hrew : r * (1 + ε * (1 - 1 / r)) = 1 + (1 + ε) * (r - 1) := by
              field_simp [hr_pos.ne']; ring
            linarith
        have hm := mul_le_mul_of_nonneg_left (show (1 + ε) * (r - 1) ≤ r ^ (1 + ε) - 1 by linarith)
          hQj_pos.le
        have hrew : C_bot.Q j * ((1 + ε) * (r - 1)) = (1 + ε) * (C_bot.P j - C_bot.Q j) := by
          dsimp [r]; field_simp [hQj_pos.ne']
        linarith only [hm, hrew]
    calc (0 : ℝ) = (1 + ε) * (∑ j : Fin (M + 2), C_bot.P j - ∑ j : Fin (M + 2), C_bot.Q j) := by
          rw [C_bot.sum_P, C_bot.sum_Q, sub_self, mul_zero]
      _ = ∑ j : Fin (M + 2), (1 + ε) * (C_bot.P j - C_bot.Q j) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      _ ≤ ∑ j : Fin (M + 2), C_bot.Q j * ((C_bot.P j / C_bot.Q j) ^ (1 + ε) - 1) :=
          Finset.sum_le_sum fun j _ => hpt j
  have hdPhi_bot : (d : ℝ) * renyiPowerPhi ε C_bot ≤ (72 / 1000 : ℝ) * α_d := by
    have h1 : renyiPowerPhi ε C_bot ≤
        24 * V_amp * ε + V_amp * (1 / (100 * Real.exp 7)) * Real.exp (ε * (M : ℝ) * h) :=
      renyiPowerPhi_gridUpperChan_le_allD hh hVamp_pos.le (by positivity) hε0 (by linarith)
        hv hv_le
    have hexp_le : Real.exp (ε * (M : ℝ) * h) ≤ Real.exp 7 := by
      rw [show ε * (M : ℝ) * h = ε * ((M : ℝ) * h) by ring]
      exact Real.exp_le_exp.mpr hεM
    have hbulk : V_amp * (1 / (100 * Real.exp 7)) * Real.exp (ε * (M : ℝ) * h) ≤ V_amp / 100 := by
      have ha := mul_le_mul_of_nonneg_left hexp_le
        (show 0 ≤ V_amp * (1 / (100 * Real.exp 7)) by positivity)
      have hcancel : V_amp * (1 / (100 * Real.exp 7)) * Real.exp 7 = V_amp / 100 := by
        field_simp [(Real.exp_pos 7).ne']
      linarith only [ha, hcancel]
    have hcore : 24 * V_amp * ε ≤ (8 / 1000 : ℝ) * V_amp := by
      have hm := mul_le_mul_of_nonneg_left hε_le (show 0 ≤ 24 * V_amp by positivity)
      linarith only [hm]
    have hbot : renyiPowerPhi ε C_bot ≤ (18 / 1000 : ℝ) * V_amp := by
      linarith only [h1, hbulk, hcore]
    have hm := mul_le_mul_of_nonneg_left hbot hd_pos.le
    linarith only [hm, hdVamp_le,
      show (d : ℝ) * ((18 / 1000 : ℝ) * V_amp) = (18 / 1000 : ℝ) * ((d : ℝ) * V_amp) by ring,
      show (18 / 1000 : ℝ) * (4 * α_d) = (72 / 1000 : ℝ) * α_d by ring]
  have hPhi_prod : renyiPowerPhi ε (prodChanD d C_bot) ≤ α_d / 8 := by
    have hid := one_add_renyiPowerPhi_prodChanD d hε0 C_bot
    have hquad := one_add_pow_sub_linear_le_allD hPhi_bot_nn d (by linarith only [hdPhi_bot, hα_le])
    have hsq : (d : ℝ) ^ 2 * renyiPowerPhi ε C_bot ^ 2 ≤ (1 / 1000 : ℝ) * α_d := by
      have h1 : ((d : ℝ) * renyiPowerPhi ε C_bot) ^ 2 ≤ ((72 / 1000 : ℝ) * α_d) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hd_pos.le hPhi_bot_nn) hdPhi_bot 2
      have hrew : (d : ℝ) ^ 2 * renyiPowerPhi ε C_bot ^ 2 =
          ((d : ℝ) * renyiPowerPhi ε C_bot) ^ 2 := by ring
      nlinarith only [h1, hrew, hα_pos, hα_le]
    linarith only [hid, hquad, hdPhi_bot, hsq, hα_pos]
  refine not_estimableD_of_renyi_basin_all_d (N := N_end) hd hp0 hq0 hpq hε0 hcε_pos hdcε_lt1
    ?_ ?_
  · intro m; dsimp only
    have hge1 : 1 ≤ N_end + 1 + m := by omega
    generalize N_end + 1 + m = n at hge1 ⊢
    cases n with
    | zero => omega
    | succ k =>
        exact renyiPowerPhi_edgeStep_le_one_sub_p hε0 hε_lt1 hp0 hq0.le hpq _
          (probDTree_pos_of_pos d hp0 hp1 hq0 hq1 k .zero)
          (probDTree_pos_of_pos d hp0 hp1 hq0 hq1 k .one)
  · dsimp only
    exact hdpi.trans (hPhi_prod.trans hthresh)

/-! ### Part V: Bessel Helper Bounds & Flagship All-`d` Matching Asymptotic Upper Bound -/

/-- Explicit lower bound `1 / 20 ≤ besselJ1Sq z` on `[0, 10]` via alternating pair truncation. -/
private lemma besselJ1Sq_ge_one_twentieth_of_le_ten {z : ℝ} (hz0 : 0 ≤ z) (hz10 : z ≤ 10) :
    (1 / 20 : ℝ) ≤ besselJ1Sq z := by
  have hpair : ∀ k : ℕ, 2 ≤ k → 0 ≤ besselJ1Term z (2 * k) + besselJ1Term z (2 * k + 1) := by
    intro k hk
    unfold besselJ1Term
    have heven : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, heven]; norm_num
    rw [heven, hodd]
    have hfac1 : ((2 * k + 1).factorial : ℝ) = ((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (2 * k)
    have hfac2 : ((2 * k + 2).factorial : ℝ) =
        ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (2 * k + 1)
    have hpow : (4 : ℝ) ^ (2 * k + 1) = 4 * (4 : ℝ) ^ (2 * k) := by rw [pow_succ]; ring
    have hzpow : z ^ (2 * k + 1) = z * z ^ (2 * k) := by rw [pow_succ]; ring
    have hden_pos :
        0 < ((2 * k).factorial : ℝ) * ((2 * k + 1).factorial : ℝ) * 2 * (4 : ℝ) ^ (2 * k) := by
      have : (0 : ℝ) < ((2 * k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * k)
      have : (0 : ℝ) < ((2 * k + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (2 * k + 1)
      positivity
    have hfactor :
        1 / (((2 * k).factorial : ℝ) * ((2 * k + 1).factorial : ℝ) * 2 * (4 : ℝ) ^ (2 * k)) *
          z ^ (2 * k) +
        -1 / (((2 * k + 1).factorial : ℝ) * ((2 * k + 2).factorial : ℝ) * 2 *
          (4 : ℝ) ^ (2 * k + 1)) * z ^ (2 * k + 1) =
        (z ^ (2 * k) /
          (((2 * k).factorial : ℝ) * ((2 * k + 1).factorial : ℝ) * 2 * (4 : ℝ) ^ (2 * k))) *
          (1 - z / (4 * ((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 2 : ℕ) : ℝ))) := by
      rw [hfac2, hfac1, hpow, hzpow]
      have hne1 : ((2 * k).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2 * k)
      have hne2 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne3 : ((2 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne4 : (4 : ℝ) ^ (2 * k) ≠ 0 := by positivity
      field_simp [hne1, hne2, hne3, hne4]; ring
    rw [hfactor]
    refine mul_nonneg (div_nonneg (pow_nonneg hz0 _) (le_of_lt hden_pos)) ?_
    rw [sub_nonneg, div_le_one (by positivity)]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast; nlinarith
  have htsum_ge : (∑ j ∈ Finset.range 4, besselJ1Term z j) ≤ besselJ1Sq z := by
    unfold besselJ1Sq
    have hsplit := (summable_besselJ1Term z).sum_add_tsum_nat_add 4
    have htail_nn : 0 ≤ ∑' n : ℕ, besselJ1Term z (n + 4) := by
      have hsum_sh : Summable (fun n : ℕ => besselJ1Term z (n + 4)) :=
        (summable_nat_add_iff 4).mpr (summable_besselJ1Term z)
      have heven : Summable (fun k : ℕ => besselJ1Term z (2 * (k + 2))) :=
        (summable_besselJ1Term z).comp_injective
          (show Function.Injective (fun k : ℕ => 2 * (k + 2)) from
            fun a b hab => by dsimp only at hab; omega)
      have hodd : Summable (fun k : ℕ => besselJ1Term z (2 * (k + 2) + 1)) :=
        (summable_besselJ1Term z).comp_injective
          (show Function.Injective (fun k : ℕ => 2 * (k + 2) + 1) from
            fun a b hab => by dsimp only at hab; omega)
      have hpair_sum : (∑' n : ℕ, besselJ1Term z (n + 4)) =
          ∑' k : ℕ, (besselJ1Term z (2 * (k + 2)) + besselJ1Term z (2 * (k + 2) + 1)) := by
        rw [heven.tsum_add hodd]
        have hpart : ∀ N : ℕ, (∑ n ∈ Finset.range (2 * N), besselJ1Term z (n + 4)) =
            (∑ k ∈ Finset.range N, besselJ1Term z (2 * (k + 2))) +
            (∑ k ∈ Finset.range N, besselJ1Term z (2 * (k + 2) + 1)) := by
          intro N
          induction N with
          | zero => simp
          | succ N ih =>
              rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ,
                Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
              have h1 : 2 * N + 4 = 2 * (N + 2) := by omega
              have h2 : 2 * N + 1 + 4 = 2 * (N + 2) + 1 := by omega
              rw [h1, h2]; ring
        have ht1 := (hsum_sh.hasSum.tendsto_sum_nat).comp
          (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩ :
            Filter.Tendsto (fun N : ℕ => 2 * N) Filter.atTop Filter.atTop)
        have ht2 := (heven.hasSum.tendsto_sum_nat).add (hodd.hasSum.tendsto_sum_nat)
        exact tendsto_nhds_unique ht1 (ht2.congr fun N => (hpart N).symm)
      rw [hpair_sum]
      exact tsum_nonneg fun k => hpair (k + 2) (by omega)
    linarith
  have hpoly : (∑ j ∈ Finset.range 4, besselJ1Term z j) =
      1 / 2 - z / 16 + z ^ 2 / 384 - z ^ 3 / 18432 := by
    simp [Finset.sum_range_succ, besselJ1Term, Nat.factorial]; ring
  have hpoly_ge : (1 / 20 : ℝ) ≤ 1 / 2 - z / 16 + z ^ 2 / 384 - z ^ 3 / 18432 := by
    have hid : 1 / 2 - z / 16 + z ^ 2 / 384 - z ^ 3 / 18432 - 1496 / 18432 =
        (10 - z) * ((z - 19) ^ 2 + 411) / 18432 := by ring
    have hnn : 0 ≤ (10 - z) * ((z - 19) ^ 2 + 411) / 18432 :=
      div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by norm_num)
    linarith
  linarith

/-- Explicit uniform Lipschitz bound `|besselJ1Sq b - besselJ1Sq a| ≤ 20 * |b - a|` on `[0, 10]`. -/
private lemma besselJ1Sq_lip_on_ten {a b : ℝ} (ha0 : 0 ≤ a) (ha10 : a ≤ 10)
    (hb0 : 0 ≤ b) (hb10 : b ≤ 10) :
    |besselJ1Sq b - besselJ1Sq a| ≤ 20 * |b - a| := by
  have hsub : besselJ1Sq b - besselJ1Sq a =
      ∑' k : ℕ, (besselJ1Term b k - besselJ1Term a k) := by
    unfold besselJ1Sq
    exact ((summable_besselJ1Term b).tsum_sub (summable_besselJ1Term a)).symm
  have hpow_diff : ∀ k : ℕ, |b ^ k - a ^ k| ≤ (k : ℝ) * (10 : ℝ) ^ (k - 1) * |b - a| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hstep : b ^ (k + 1) - a ^ (k + 1) = (b - a) * b ^ k + a * (b ^ k - a ^ k) := by
          rw [pow_succ, pow_succ]; ring
        rw [hstep]
        have htri := abs_add_le ((b - a) * b ^ k) (a * (b ^ k - a ^ k))
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hb0 k), abs_of_nonneg ha0] at htri
        have hbk : b ^ k ≤ 10 ^ k := pow_le_pow_left₀ hb0 hb10 k
        have h1 : |b - a| * b ^ k ≤ 10 ^ k * |b - a| := by
          have := mul_le_mul_of_nonneg_left hbk (abs_nonneg (b - a)); linarith
        cases k with
        | zero => simp
        | succ j =>
            have h2 : a * |b ^ (j + 1) - a ^ (j + 1)| ≤
                ((j + 1 : ℕ) : ℝ) * 10 ^ (j + 1) * |b - a| := by
              have hmul1 := mul_le_mul_of_nonneg_left ih ha0
              simp only [Nat.add_sub_cancel] at hmul1
              have hmul2 : a * (((j + 1 : ℕ) : ℝ) * 10 ^ j * |b - a|) ≤
                  10 * (((j + 1 : ℕ) : ℝ) * 10 ^ j * |b - a|) :=
                mul_le_mul_of_nonneg_right ha10 (by positivity)
              have hpow : 10 * (((j + 1 : ℕ) : ℝ) * 10 ^ j * |b - a|) =
                  ((j + 1 : ℕ) : ℝ) * 10 ^ (j + 1) * |b - a| := by rw [pow_succ]; ring
              linarith
            have hsum : 10 ^ (j + 1) * |b - a| + ((j + 1 : ℕ) : ℝ) * 10 ^ (j + 1) * |b - a| =
                ((j : ℝ) + 1 + 1) * 10 ^ (j + 1) * |b - a| := by push_cast; ring
            simpa [Nat.add_sub_cancel] using le_trans htri (by linarith)
  have hterm : ∀ k : ℕ, ‖besselJ1Term b k - besselJ1Term a k‖ ≤
      ((5 / 2 : ℝ) ^ k / (k.factorial : ℝ)) * |b - a| := by
    intro k
    rw [Real.norm_eq_abs]
    unfold besselJ1Term
    rw [← mul_sub, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow]
    have hden_pos : 0 < (k.factorial : ℝ) * ((k + 1).factorial : ℝ) * 2 * (4 : ℝ) ^ k := by
      have : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have : (0 : ℝ) < ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
      positivity
    rw [abs_of_pos hden_pos]
    cases k with
    | zero => simp
    | succ j =>
        have hpd := hpow_diff (j + 1)
        simp only [Nat.add_sub_cancel] at hpd
        have hfac : ((j + 2).factorial : ℝ) = ((j + 2 : ℕ) : ℝ) * ((j + 1).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ (j + 1)
        have h1 : 1 / (((j + 1).factorial : ℝ) * ((j + 2).factorial : ℝ) * 2 *
              (4 : ℝ) ^ (j + 1)) * |b ^ (j + 1) - a ^ (j + 1)| ≤
            1 / (((j + 1).factorial : ℝ) * ((j + 2).factorial : ℝ) * 2 *
              (4 : ℝ) ^ (j + 1)) * (((j + 1 : ℕ) : ℝ) * 10 ^ j * |b - a|) :=
          mul_le_mul_of_nonneg_left hpd (by positivity)
        have hle_coef : (((j + 1 : ℕ) : ℝ) * 10 ^ j) /
            (((j + 1).factorial : ℝ) * ((j + 2).factorial : ℝ) * 2 * (4 : ℝ) ^ (j + 1)) ≤
            (5 / 2 : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
          have h52 : (5 / 2 : ℝ) = 10 / 4 := by norm_num
          rw [h52, div_pow, div_le_div_iff₀ hden_pos (by positivity)]
          have h10 : (10 : ℝ) ^ (j + 1) = 10 * 10 ^ j := by rw [pow_succ]; ring
          have hj_le : ((j + 1 : ℕ) : ℝ) ≤ ((j + 2).factorial : ℝ) := by
            rw [hfac]
            have h2 : (1 : ℝ) ≤ ((j + 1).factorial : ℝ) := by
              exact_mod_cast Nat.factorial_pos (j + 1)
            have h3 : ((j + 1 : ℕ) : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
            nlinarith
          have h4ne : (4 : ℝ) ^ (j + 1) ≠ 0 := by positivity
          have hrhs : 10 * 10 ^ j / (4 : ℝ) ^ (j + 1) *
              (((j + 1).factorial : ℝ) * ((j + 1 + 1).factorial : ℝ) * 2 * (4 : ℝ) ^ (j + 1)) =
              20 * ((j + 2).factorial : ℝ) * (10 ^ j * ((j + 1).factorial : ℝ)) := by
            field_simp [h4ne]; ring
          rw [h10, hrhs]
          have hfac1 : ((j + 1 : ℕ) : ℝ) ≤ 20 * ((j + 2).factorial : ℝ) := by linarith
          have hprod_nn : 0 ≤ 10 ^ j * ((j + 1).factorial : ℝ) := by positivity
          have hmul := mul_le_mul_of_nonneg_right hfac1 hprod_nn
          linarith [show ((j + 1 : ℕ) : ℝ) * 10 ^ j * ((j + 1).factorial : ℝ) =
            ((j + 1 : ℕ) : ℝ) * (10 ^ j * ((j + 1).factorial : ℝ)) by ring]
        have hrew : 1 / (((j + 1).factorial : ℝ) * ((j + 2).factorial : ℝ) * 2 *
              (4 : ℝ) ^ (j + 1)) * (((j + 1 : ℕ) : ℝ) * 10 ^ j * |b - a|) =
            (((j + 1 : ℕ) : ℝ) * 10 ^ j) /
              (((j + 1).factorial : ℝ) * ((j + 2).factorial : ℝ) * 2 * (4 : ℝ) ^ (j + 1)) *
              |b - a| := by ring
        have h2 := mul_le_mul_of_nonneg_right hle_coef (abs_nonneg (b - a))
        linarith
  have hsum_maj : Summable (fun k : ℕ => ((5 / 2 : ℝ) ^ k / (k.factorial : ℝ)) * |b - a|) :=
    (Real.summable_pow_div_factorial (5 / 2 : ℝ)).mul_right _
  have hnorm_le : |besselJ1Sq b - besselJ1Sq a| ≤
      ∑' k : ℕ, ((5 / 2 : ℝ) ^ k / (k.factorial : ℝ)) * |b - a| := by
    rw [hsub]
    calc |∑' k : ℕ, (besselJ1Term b k - besselJ1Term a k)|
        = ‖∑' k : ℕ, (besselJ1Term b k - besselJ1Term a k)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖besselJ1Term b k - besselJ1Term a k‖ :=
            norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ =>
              norm_nonneg _) hterm hsum_maj)
      _ ≤ ∑' k : ℕ, ((5 / 2 : ℝ) ^ k / (k.factorial : ℝ)) * |b - a| :=
            (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum_maj).tsum_le_tsum
              hterm hsum_maj
  have htsum_exp : (∑' k : ℕ, (5 / 2 : ℝ) ^ k / (k.factorial : ℝ)) = Real.exp (5 / 2 : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [tsum_mul_right, htsum_exp] at hnorm_le
  have hexp_le20 : Real.exp (5 / 2 : ℝ) ≤ 20 := by
    have h1' : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    have h2' : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
      have hprod : Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (1 / 4 : ℝ)]
    have hpow10 : Real.exp (5 / 2 : ℝ) = Real.exp (1 / 4 : ℝ) ^ 10 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [hpow10]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le h2' 10).trans (by norm_num)
  nlinarith [abs_nonneg (b - a)]

private lemma cuspIntegrand_uniform_bounds_allD {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    (∀ t ∈ Set.Icc (0 : ℝ) (31 / 10),
      0 ≤ cuspIntegrand m t ∧ cuspIntegrand m t ≤ Real.exp 4) ∧
    (∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) (31 / 10) → b ∈ Set.Icc (0 : ℝ) (31 / 10) →
      |cuspIntegrand m b - cuspIntegrand m a| ≤ 80 * Real.exp 4 * |b - a|) := by
  have h1mm : 0 ≤ 1 - m := by linarith
  have hm_prod : 4 * m * (1 - m) ≤ 1 := by nlinarith [sq_nonneg (2 * m - 1)]
  have hz10 : ∀ t ∈ Set.Icc (0 : ℝ) (31 / 10), 4 * m * (1 - m) * t ^ 2 ≤ 10 := fun t ht => by
    have hsq : t ^ 2 ≤ (31 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
    nlinarith [sq_nonneg t]
  have hexp_le : ∀ t ∈ Set.Icc (0 : ℝ) (31 / 10), Real.exp (-(1 - 2 * m) * t) ≤ Real.exp 4 :=
    fun t ht => Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2])
  have hj1_bounds : ∀ t ∈ Set.Icc (0 : ℝ) (31 / 10),
      0 ≤ besselJ1Sq (4 * m * (1 - m) * t ^ 2) ∧ besselJ1Sq (4 * m * (1 - m) * t ^ 2) ≤ 1 / 2 := by
    intro t ht
    have h0 : 0 ≤ 4 * m * (1 - m) * t ^ 2 := by positivity
    have h10 := hz10 t ht
    refine ⟨le_trans (by norm_num) (besselJ1Sq_ge_one_twentieth_of_le_ten h0 h10), ?_⟩
    have h3 := besselJ1Sq_le_partial3 h0 (by linarith)
    nlinarith
  refine ⟨fun t ht => ?_, fun a b ha hb => ?_⟩
  · unfold cuspIntegrand
    have hj := hj1_bounds t ht
    have he := hexp_le t ht
    refine ⟨mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm0) h1mm)
      (Real.exp_pos _).le) hj.1, ?_⟩
    have h2 : 2 * m * (1 - m) * Real.exp (-(1 - 2 * m) * t) ≤ (1 / 2 : ℝ) * Real.exp 4 :=
      mul_le_mul (by linarith) he (Real.exp_pos _).le (by norm_num)
    have h3 := mul_le_mul h2 hj.2 hj.1 (by positivity)
    linarith [Real.exp_pos 4]
  · unfold cuspIntegrand
    let f1 : ℝ → ℝ := fun t => Real.exp (-(1 - 2 * m) * t)
    let f2 : ℝ → ℝ := fun t => besselJ1Sq (4 * m * (1 - m) * t ^ 2)
    have hrew : 2 * m * (1 - m) * f1 b * f2 b - 2 * m * (1 - m) * f1 a * f2 a =
        2 * m * (1 - m) * ((f1 b - f1 a) * f2 b + f1 a * (f2 b - f2 a)) := by ring
    rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
    have hf1_lip : |f1 b - f1 a| ≤ Real.exp 4 * |b - a| := by
      have hderiv : ∀ s ∈ Set.uIcc a b, HasDerivAt f1 (-(1 - 2 * m) * f1 s) s := fun s _ =>
        (((hasDerivAt_id' s).const_mul (-(1 - 2 * m))).exp).congr_deriv (by ring)
      have hcont : Continuous (fun s => -(1 - 2 * m) * f1 s) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
      have hbd : ∀ s ∈ Set.uIoc a b, ‖-(1 - 2 * m) * f1 s‖ ≤ Real.exp 4 := by
        intro s hs
        have hsIcc : s ∈ Set.Icc (0 : ℝ) (31 / 10) :=
          Set.uIcc_subset_Icc ha hb (Set.uIoc_subset_uIcc hs)
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
        have h12 : |1 - 2 * m| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hmul := mul_le_mul_of_nonneg_right h12 (Real.exp_pos (-(1 - 2 * m) * s)).le
        linarith [hexp_le s hsIcc]
      simpa [Real.norm_eq_abs, abs_sub_comm] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) hbd
    have hf2_lip : |f2 b - f2 a| ≤ 140 * |b - a| := by
      have hlip := besselJ1Sq_lip_on_ten (by positivity) (hz10 a ha) (by positivity) (hz10 b hb)
      have hdiff : |4 * m * (1 - m) * b ^ 2 - 4 * m * (1 - m) * a ^ 2| ≤ 7 * |b - a| := by
        have hba0 : 0 ≤ b + a := by linarith [ha.1, hb.1]
        rw [show 4 * m * (1 - m) * b ^ 2 - 4 * m * (1 - m) * a ^ 2 =
            (4 * m * (1 - m) * (b + a)) * (b - a) by ring, abs_mul,
          abs_of_nonneg (by positivity)]
        have hba : 4 * m * (1 - m) * (b + a) ≤ 7 :=
          (mul_le_mul_of_nonneg_right hm_prod hba0).trans (by linarith [ha.2, hb.2])
        exact mul_le_mul_of_nonneg_right hba (abs_nonneg (b - a))
      dsimp [f2]; linarith
    have htri := abs_add_le ((f1 b - f1 a) * f2 b) (f1 a * (f2 b - f2 a))
    rw [abs_mul, abs_mul, abs_of_nonneg (hj1_bounds b hb).1,
      abs_of_pos (Real.exp_pos _)] at htri
    have h1 := mul_le_mul hf1_lip (hj1_bounds b hb).2 (hj1_bounds b hb).1 (by positivity)
    have h2 := mul_le_mul (hexp_le a ha) hf2_lip (abs_nonneg _) (Real.exp_pos _).le
    dsimp only [f1, f2] at h1 h2
    have htot : |(f1 b - f1 a) * f2 b + f1 a * (f2 b - f2 a)| ≤ 160 * Real.exp 4 * |b - a| := by
      have hnn : 0 ≤ Real.exp 4 * |b - a| := by positivity
      linarith
    have hmul := mul_le_mul (show 2 * m * (1 - m) ≤ 1 / 2 by linarith) htot (abs_nonneg _)
      (by norm_num)
    linarith [show (1 / 2 : ℝ) * (160 * Real.exp 4 * |b - a|) = 80 * Real.exp 4 * |b - a| by ring]

private lemma cuspH_uniform_pos_below_fold_allD {j01 mStar s_max m_bot m_top : ℝ}
    (hj_mem : j01 ∈ Set.Ioo (240 / 100 : ℝ) (241 / 100)) (hj_zero : besselJ0 j01 = 0)
    (hm_mem : mStar ∈ Set.Ioo (1 / 2 : ℝ) (4 / 5))
    (hH_zero : cuspH mStar (j01 / (2 * Real.sqrt (mStar * (1 - mStar)))) = 0)
    (hs_lt : s_max < j01 / (2 * Real.sqrt (mStar * (1 - mStar))))
    (hmb0 : 0 < m_bot) (hmb_le : m_bot ≤ m_top) (hmt1 : m_top < 1) :
    let t0Star : ℝ := j01 / (2 * Real.sqrt (mStar * (1 - mStar)))
    let c_m : ℝ := min (m_bot * (1 - m_bot)) (m_top * (1 - m_top))
    let c_int : ℝ := c_m * Real.exp (-4) / 10
    0 < c_int ∧
    (∀ m ∈ Set.Icc m_bot m_top, ∀ s ∈ Set.Icc (0 : ℝ) t0Star, c_int ≤ cuspIntegrand m s) ∧
    (∀ m ∈ Set.Icc m_bot m_top, ∀ s ∈ Set.Icc (0 : ℝ) s_max,
      c_int * (t0Star - s_max) ≤ cuspH m s) := by
  obtain ⟨ht0_lt, hH_nn⟩ := cuspH_nonneg_at_fold hj_mem hj_zero hm_mem hH_zero
  set t0Star : ℝ := j01 / (2 * Real.sqrt (mStar * (1 - mStar)))
  set c_m : ℝ := min (m_bot * (1 - m_bot)) (m_top * (1 - m_top))
  set c_int : ℝ := c_m * Real.exp (-4) / 10
  have hcm_pos : 0 < c_m :=
    lt_min (mul_pos hmb0 (by linarith)) (mul_pos (by linarith) (by linarith))
  have hc_int_pos : 0 < c_int := by dsimp [c_int]; positivity
  have hint_ge : ∀ m ∈ Set.Icc m_bot m_top, ∀ s ∈ Set.Icc (0 : ℝ) t0Star,
      c_int ≤ cuspIntegrand m s := by
    intro m hm s hs
    have hm0 : 0 ≤ m := by linarith [hm.1]
    have hm1 : m ≤ 1 := by linarith [hm.2]
    have hprod_ge : c_m ≤ m * (1 - m) := by
      rcases le_total m (1 / 2) with hhalf | hhalf
      · exact (min_le_left _ _).trans (by
          have : m * (1 - m) - m_bot * (1 - m_bot) = (m - m_bot) * (1 - m - m_bot) := by ring
          nlinarith [hm.1, hhalf])
      · exact (min_le_right _ _).trans (by
          have : m * (1 - m) - m_top * (1 - m_top) = (m_top - m) * (m + m_top - 1) := by ring
          nlinarith [hm.2, hhalf])
    have hz0 : 0 ≤ 4 * m * (1 - m) * s ^ 2 := by
      have : 0 ≤ 1 - m := by linarith
      positivity
    have hz10 : 4 * m * (1 - m) * s ^ 2 ≤ 10 := by
      have h1 : 4 * m * (1 - m) ≤ 1 := by nlinarith [sq_nonneg (2 * m - 1)]
      have h2 : s ^ 2 ≤ (31 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hs.1 (le_trans hs.2 ht0_lt.le) 2
      nlinarith [sq_nonneg s]
    have hj1 := besselJ1Sq_ge_one_twentieth_of_le_ten hz0 hz10
    have hexp : Real.exp (-4) ≤ Real.exp (-(1 - 2 * m) * s) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2, ht0_lt])
    unfold cuspIntegrand
    have h1 : 2 * c_m * Real.exp (-4) ≤ 2 * m * (1 - m) * Real.exp (-(1 - 2 * m) * s) := by
      have hb := mul_le_mul (show 2 * c_m ≤ 2 * m * (1 - m) by linarith) hexp
        (Real.exp_pos _).le (by linarith)
      linarith [show 2 * m * (1 - m) * Real.exp (-(1 - 2 * m) * s) =
        (2 * m * (1 - m)) * Real.exp (-(1 - 2 * m) * s) by ring]
    have h2 := mul_le_mul h1 hj1 (by norm_num) (by positivity)
    dsimp [c_int]; linarith
  refine ⟨hc_int_pos, hint_ge, fun m hm s hs => ?_⟩
  have hsub : cuspH m s - cuspH m t0Star = ∫ u in s..t0Star, cuspIntegrand m u := by
    unfold cuspH
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (μ := MeasureTheory.volume)
      ((continuous_cuspIntegrand_u m).intervalIntegrable 0 s)
      ((continuous_cuspIntegrand_u m).intervalIntegrable s t0Star)
    linarith
  have hint_mono : c_int * (t0Star - s_max) ≤ ∫ u in s..t0Star, cuspIntegrand m u := by
    have hle : (∫ _ in s..t0Star, c_int) ≤ ∫ u in s..t0Star, cuspIntegrand m u :=
      intervalIntegral.integral_mono_on (le_trans hs.2 hs_lt.le) intervalIntegrable_const
        ((continuous_cuspIntegrand_u m).intervalIntegrable s t0Star)
        fun u hu => hint_ge m hm u ⟨le_trans hs.1 hu.1, hu.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have h1 : c_int * (t0Star - s_max) ≤ (t0Star - s) * c_int := by nlinarith [hs.2, hc_int_pos]
    linarith
  have hnn := hH_nn m ⟨by linarith [hm.1], by linarith [hm.2]⟩
  dsimp only [c_int] at hint_mono
  linarith

set_option maxHeartbeats 400000 in
-- Integral Lipschitz bound on cuspH with Bessel J₀/J₁ estimates.
private lemma cuspH_lip_m_allD {m₁ m₂ s : ℝ}
    (hm₁ : m₁ ∈ Set.Icc (0 : ℝ) 1) (hm₂ : m₂ ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) (31 / 10)) :
    |cuspH m₂ s - cuspH m₁ s| ≤ 4 * Real.exp 4 * |m₂ - m₁| := by
  have hj0_bd : ∀ z ∈ Set.Icc (0 : ℝ) 10, |besselJ0Sq z| ≤ 4 := by
    intro z hz
    have hcont_d : Continuous (fun u : ℝ => -(1 / 2 : ℝ) * besselJ1Sq u) :=
      continuous_const.mul continuous_besselJ1Sq
    have hftc : besselJ0Sq z - besselJ0Sq 0 =
        ∫ u in (0 : ℝ)..z, (-(1 / 2 : ℝ) * besselJ1Sq u) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_besselJ0Sq u)
        (hcont_d.intervalIntegrable 0 z)).symm
    have hj0_0 : besselJ0Sq 0 = 1 := besselJ0Sq_zero
    have hlo : (∫ _ in (0 : ℝ)..z, (-(1 / 4 : ℝ))) ≤
        ∫ u in (0 : ℝ)..z, (-(1 / 2 : ℝ) * besselJ1Sq u) :=
      intervalIntegral.integral_mono_on hz.1 intervalIntegrable_const
        (hcont_d.intervalIntegrable 0 z) fun u hu => by
          have h1 := besselJ1Sq_le_partial3 hu.1 (by linarith only [hu.2, hz.2])
          have h1_le : besselJ1Sq u ≤ 1 / 2 := by nlinarith only [h1, hu.1, hu.2, hz.2]
          linarith only [h1_le]
    have hhi : (∫ u in (0 : ℝ)..z, (-(1 / 2 : ℝ) * besselJ1Sq u)) ≤ ∫ _ in (0 : ℝ)..z, (0 : ℝ) :=
      intervalIntegral.integral_mono_on hz.1 (hcont_d.intervalIntegrable 0 z)
        intervalIntegrable_const fun u hu => by
          linarith only [besselJ1Sq_ge_one_twentieth_of_le_ten hu.1 (le_trans hu.2 hz.2)]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
    rw [abs_le]; constructor <;> linarith only [hftc, hj0_0, hlo, hhi, hz.1, hz.2]
  have hcont : Continuous (fun m : ℝ =>
      Real.exp (-(1 - 2 * m) * s) * besselJ0Sq (4 * m * (1 - m) * s ^ 2)) :=
    (Real.continuous_exp.comp
      (((continuous_const.sub (continuous_const.mul continuous_id)).neg).mul continuous_const)).mul
      (continuous_besselJ0Sq.comp
        (((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id)).mul
          continuous_const))
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (a := m₁) (b := m₂)
    (fun m _ => hasDerivAt_cuspH_m m s) (hcont.intervalIntegrable m₁ m₂)]
  have hbd : ∀ m ∈ Set.uIoc m₁ m₂,
      ‖Real.exp (-(1 - 2 * m) * s) * besselJ0Sq (4 * m * (1 - m) * s ^ 2)‖ ≤ 4 * Real.exp 4 := by
    intro m hm
    have hmIcc : m ∈ Set.Icc (0 : ℝ) 1 := Set.uIcc_subset_Icc hm₁ hm₂ (Set.uIoc_subset_uIcc hm)
    have hm0 : 0 ≤ m := hmIcc.1
    have h1mm : 0 ≤ 1 - m := by linarith only [hmIcc.2]
    have hz0 : 0 ≤ 4 * m * (1 - m) * s ^ 2 := by positivity
    have hz10 : 4 * m * (1 - m) * s ^ 2 ≤ 10 := by
      have h1 : 4 * m * (1 - m) ≤ 1 := by nlinarith only [sq_nonneg (2 * m - 1)]
      have h2 : s ^ 2 ≤ (31 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hs.1 hs.2 2
      have h3 := mul_le_mul h1 h2 (sq_nonneg s) zero_le_one
      linarith only [h3]
    have he : Real.exp (-(1 - 2 * m) * s) ≤ Real.exp 4 :=
      Real.exp_le_exp.mpr (by nlinarith only [hmIcc.1, hmIcc.2, hs.1, hs.2])
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := mul_le_mul he (hj0_bd _ ⟨hz0, hz10⟩) (abs_nonneg _) (Real.exp_pos 4).le
    linarith only [h1]
  simpa [Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := m₁) (b := m₂) hbd

private lemma mkProfileTail_valid_allD {M : ℕ} {h V_amp κ t₀ : ℝ}
    (hh : 0 < h) (hVamp : 0 < V_amp) (hκ : 0 < κ) (hκMh : κ * ((M : ℝ) * h) ≤ t₀)
    {h_prof h_prof' : ℝ → ℝ} (hh'_cont : Continuous h_prof')
    (hh_deriv : ∀ u, HasDerivAt h_prof (h_prof' u) u)
    (hh_nn : ∀ u ∈ Set.Icc (0 : ℝ) t₀, 0 ≤ h_prof u ∧ h_prof u ≤ 2)
    (hh'_np : ∀ u ∈ Set.Icc (0 : ℝ) t₀, h_prof' u ≤ 0)
    (hV0_le1 : 8 * V_amp ≤ 1) :
    let v : ℕ → ℝ := fun j =>
      if j = 0 then 1
      else if j ≤ M then
        6 * V_amp * Real.exp (-((j : ℝ) * h) / 2) + V_amp * h_prof (κ * ((j : ℝ) * h))
      else 0
    IsGridTail M v ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ M →
      v j = 6 * V_amp * Real.exp (-((j : ℝ) * h) / 2) + V_amp * h_prof (κ * ((j : ℝ) * h)) := by
  intro v
  have hanti_h : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t₀ → h_prof b ≤ h_prof a := by
    intro a b ha hab hb
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
      (fun u _ => hh_deriv u) (hh'_cont.intervalIntegrable a b)
    have hnp : (∫ u in a..b, h_prof' u) ≤ ∫ _ in a..b, (0 : ℝ) :=
      intervalIntegral.integral_mono_on hab (hh'_cont.intervalIntegrable a b)
        intervalIntegrable_const fun u hu => hh'_np u ⟨le_trans ha hu.1, le_trans hu.2 hb⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at hnp; linarith
  have hv_eq : ∀ j : ℕ, 1 ≤ j → j ≤ M →
      v j = 6 * V_amp * Real.exp (-((j : ℝ) * h) / 2) + V_amp * h_prof (κ * ((j : ℝ) * h)) := by
    intro j hj1 hjM; dsimp [v]; simp [show j ≠ 0 by omega, hjM]
  refine ⟨⟨by simp [v], by dsimp [v]; simp [show ¬ (M + 1 ≤ M) by omega], ?_⟩, hv_eq⟩
  intro j hjM
  have hnn_j1 : 0 ≤ v (j + 1) := by
    by_cases h1 : j + 1 ≤ M
    · rw [hv_eq (j + 1) (by omega) h1]
      have hmem : κ * (((j + 1 : ℕ) : ℝ) * h) ∈ Set.Icc (0 : ℝ) t₀ := by
        have hleM : ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1
        exact ⟨by positivity, le_trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hleM hh.le) hκ.le) hκMh⟩
      have h0 := (hh_nn _ hmem).1; positivity
    · dsimp [v]; simp [h1]
  refine ⟨hnn_j1, ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · simp only [zero_add]
    have hv0 : v 0 = 1 := by simp [v]
    rw [hv0]
    by_cases h1 : 1 ≤ M
    · rw [hv_eq 1 le_rfl h1]
      have hmem : κ * ((1 : ℝ) * h) ∈ Set.Icc (0 : ℝ) t₀ := by
        have hleM : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1
        exact ⟨by positivity, le_trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hleM hh.le) hκ.le) hκMh⟩
      have he1 : Real.exp (-((1 : ℝ) * h) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith only [hVamp, hV0_le1, he1, (hh_nn _ hmem).2]
    · dsimp [v]; simp [h1]
  · rw [hv_eq j hj_pos hjM]
    by_cases h1 : j + 1 ≤ M
    · rw [hv_eq (j + 1) (by omega) h1]
      have hmem1 : κ * (((j + 1 : ℕ) : ℝ) * h) ≤ t₀ :=
        le_trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hh.le) hκ.le) hκMh
      have he : Real.exp (-(((j + 1 : ℕ) : ℝ) * h) / 2) ≤ Real.exp (-((j : ℝ) * h) / 2) :=
        Real.exp_le_exp.mpr (by push_cast; linarith)
      have hh_le := hanti_h (κ * ((j : ℝ) * h)) (κ * (((j + 1 : ℕ) : ℝ) * h)) (by positivity)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by push_cast; linarith) hh.le)
          hκ.le) hmem1
      nlinarith only [hVamp, he, hh_le]
    · have hvj1 : v (j + 1) = 0 := by dsimp [v]; simp [h1]
      rw [hvj1]
      have hmem : κ * ((j : ℝ) * h) ∈ Set.Icc (0 : ℝ) t₀ :=
        ⟨by positivity, le_trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hjM) hh.le) hκ.le) hκMh⟩
      have h0 := (hh_nn _ hmem).1; positivity

set_option maxHeartbeats 1600000 in
-- Four-stage all-d Bessel-J₀ cusp asymptotic upper bound (Stages 0 → 1 → 2 → 3).
/-- **FLAGSHIP ALL-`d` MATCHING BESSEL-`J₀` CUSP UPPER BOUND (`d ≥ 2`):**
For EVERY branching degree `d ≥ 2`, the exact Bessel fold constant
`γ_crit^{(d)} = (j01 * ln d) / (2 * d * √(mStar * (1 - mStar)))`, and EVERY `γ < γ_crit^{(d)}`,
there exists `q₀ > 0` such that for ALL `0 < q < q₀` and ALL
`1 - 1 / d - γ / Real.log (1 / q) ≤ p ≤ 1 - q`, **`¬ EstimableD d p q`** holds! -/
theorem not_estimableD_cusp_matching_asymptotic_all_d {d : ℕ} (hd : 2 ≤ d) {j01 mStar γ : ℝ}
    (hj_mem : j01 ∈ Set.Ioo (240 / 100 : ℝ) (241 / 100)) (hj_zero : besselJ0 j01 = 0)
    (hm_mem : mStar ∈ Set.Ioo (1 / 2 : ℝ) (4 / 5))
    (hH_zero : cuspH mStar (j01 / (2 * Real.sqrt (mStar * (1 - mStar)))) = 0)
    (hγ_lt : γ < (j01 * Real.log (d : ℝ)) / (2 * (d : ℝ) * Real.sqrt (mStar * (1 - mStar)))) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q : ℝ, 0 < q → q < q₀ →
      ∀ p : ℝ, 1 - 1 / (d : ℝ) - γ / Real.log (1 / q) ≤ p → p ≤ 1 - q →
        ¬ EstimableD d p q := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  have hm0_s : 0 < mStar := by linarith [hm_mem.1]
  have hm1_s : mStar < 1 := by linarith [hm_mem.2]
  have hsq_pos : 0 < Real.sqrt (mStar * (1 - mStar)) :=
    Real.sqrt_pos.mpr (mul_pos hm0_s (by linarith only [hm1_s]))
  set t0Star : ℝ := j01 / (2 * Real.sqrt (mStar * (1 - mStar)))
  have ht0S_pos : 0 < t0Star := div_pos (by linarith [hj_mem.1]) (by positivity)
  obtain ⟨ht0S_lt, _⟩ := cuspH_nonneg_at_fold hj_mem hj_zero hm_mem hH_zero
  set γ_crit : ℝ := (j01 * Real.log (d : ℝ)) / (2 * (d : ℝ) * Real.sqrt (mStar * (1 - mStar)))
  have hγ_eq : γ_crit = (Real.log (d : ℝ) / (d : ℝ)) * t0Star := by
    dsimp [γ_crit, t0Star]; ring
  have hγ_crit_pos : 0 < γ_crit := by rw [hγ_eq]; positivity
  set γ' : ℝ := max γ (γ_crit / 2)
  have hγ'_pos : 0 < γ' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hγ'_lt : γ' < γ_crit := max_lt hγ_lt (by linarith)
  have hγ_le_γ' : γ ≤ γ' := le_max_left _ _
  -- Stage 1 & Stage 2 geometric parameters (depending ONLY on `d, j01, mStar, γ'`!):
  set t_target : ℝ := (d : ℝ) * γ' / Real.log (d : ℝ)
  have ht_target_pos : 0 < t_target := div_pos (by positivity) hlogd_pos
  have ht_target_lt : t_target < t0Star := by
    dsimp [t_target]; rw [div_lt_iff₀ hlogd_pos]
    rw [hγ_eq] at hγ'_lt
    have hm := mul_lt_mul_of_pos_left hγ'_lt hd_pos
    rw [show (d : ℝ) * (Real.log (d : ℝ) / (d : ℝ) * t0Star) =
      t0Star * Real.log (d : ℝ) by field_simp [hd_pos.ne']] at hm
    exact hm
  set t₀ : ℝ := (t_target + t0Star) / 2
  have ht₀_pos : 0 < t₀ := by dsimp [t₀]; linarith
  have ht_target_lt_t₀ : t_target < t₀ := by dsimp [t₀]; linarith
  have ht₀_lt_t0S : t₀ < t0Star := by dsimp [t₀]; linarith
  have ht₀_lt_31 : t₀ < 31 / 10 := lt_trans ht₀_lt_t0S ht0S_lt
  set β : ℝ := (1 + t0Star / t₀) / 2
  have hβ_gt1 : 1 < β := by
    dsimp [β]; linarith [(one_lt_div ht₀_pos).mpr ht₀_lt_t0S]
  have hβ_pos : 0 < β := by linarith only [hβ_gt1]
  have hβ_lt2 : β < 2 := by
    dsimp [β]; linarith [(div_lt_iff₀ ht₀_pos).mpr (show t0Star < 2 * t₀ by dsimp [t₀]; linarith)]
  have hβt₀_lt : β * t₀ < t0Star := by
    have h1 : β * t₀ = (t₀ + t0Star) / 2 := by
      dsimp [β]; field_simp [ht₀_pos.ne']
    linarith
  have hβt₀_lt_31 : β * t₀ < 31 / 10 := lt_trans hβt₀_lt ht0S_lt
  set ε₀ : ℝ := 1 / (100 * Real.exp 7)
  set b_max : ℝ := 3 / (100 * Real.exp 7)
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hε₀_lt : ε₀ < 1 / 2 := by
    dsimp [ε₀]; rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ Real.exp 7 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hb_max_pos : 0 < b_max := by dsimp [b_max]; positivity
  set m_bot : ℝ := 1 / (100 * Real.exp 7)
  set m_top : ℝ := 1 - 1 / (1000 * Real.exp 11)
  have hmb_pos : 0 < m_bot := by dsimp [m_bot]; positivity
  have hmt_lt1 : m_top < 1 := by
    dsimp [m_top]; linarith [div_pos one_pos (show 0 < 1000 * Real.exp 11 by positivity)]
  have hmb_le_mt : m_bot ≤ m_top := by
    dsimp [m_bot, m_top]
    have he7 : (1 : ℝ) ≤ Real.exp 7 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
    have he11 : (1 : ℝ) ≤ Real.exp 11 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
    have h1 : 1 / (100 * Real.exp 7) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : 1 / (1000 * Real.exp 11) ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hS2_pos := cuspH_uniform_pos_below_fold_allD hj_mem hj_zero hm_mem hH_zero
    hβt₀_lt hmb_pos hmb_le_mt hmt_lt1
  dsimp only at hS2_pos
  set c_m : ℝ := min (m_bot * (1 - m_bot)) (m_top * (1 - m_top))
  set c_int : ℝ := c_m * Real.exp (-4) / 10
  have hc_int_pos : 0 < c_int := hS2_pos.1
  let η_S1 : ℝ := ε₀
  let hmin_S1 : ℝ := 1 / 2
  let M1_S1 : ℝ := 1
  let M2_S1 : ℝ := 1
  set η_S2 : ℝ := (β - 1) * c_int
  set hmin_S2 : ℝ := c_int * (t0Star - β * t₀)
  set M1_S2 : ℝ := 2 * Real.exp 4
  set M2_S2 : ℝ := 320 * Real.exp 4
  have hη_S2_pos : 0 < η_S2 := mul_pos (by linarith) hc_int_pos
  have hhmin_S2_pos : 0 < hmin_S2 := mul_pos hc_int_pos (by linarith)
  set c₀_S1 : ℝ := min (min η_S1 hmin_S1) 1
  set c₀_S2 : ℝ := min (min η_S2 hmin_S2) 1
  have hc₀_S1_pos : 0 < c₀_S1 := lt_min (lt_min hε₀_pos (by norm_num)) one_pos
  have hc₀_S2_pos : 0 < c₀_S2 := lt_min (lt_min hη_S2_pos hhmin_S2_pos) one_pos
  -- Choose ONE common `t₂ ≥ 10` for both Stage 1 and Stage 2:
  set A_t2 : ℝ :=
    max (288 / η_S1) (max (32 * M1_S1 / η_S1) (max (288 / η_S2) (32 * M1_S2 / η_S2))) + 1
  have hA_t2_pos : 0 < A_t2 := by
    dsimp [A_t2]; have : 0 < 288 / η_S1 := by positivity
    linarith [le_max_left (288 / η_S1) (max (32 * M1_S1 / η_S1) (max (288 / η_S2)
      (32 * M1_S2 / η_S2)))]
  set t₂ : ℝ := max 10 (4 * Real.log A_t2)
  have ht₂_ge : 10 ≤ t₂ := le_max_left _ _
  have ht₂_log : 4 * Real.log A_t2 ≤ t₂ := le_max_right _ _
  have hexp_t2_4 : Real.exp (-t₂ / 4) ≤ 1 / A_t2 := by
    have h1 : A_t2 ≤ Real.exp (t₂ / 4) := by
      have hex := Real.exp_le_exp.mpr (show Real.log A_t2 ≤ t₂ / 4 by linarith)
      rwa [Real.exp_log hA_t2_pos] at hex
    rw [le_div_iff₀ hA_t2_pos]
    have hprod : Real.exp (-t₂ / 4) * Real.exp (t₂ / 4) = 1 := by
      rw [← Real.exp_add, show -t₂ / 4 + t₂ / 4 = 0 by ring, Real.exp_zero]
    nlinarith only [h1, hprod, Real.exp_pos (-t₂ / 4)]
  have hexp_t2_full : Real.exp (-t₂) ≤ 1 / A_t2 :=
    (Real.exp_le_exp.mpr (by linarith)).trans hexp_t2_4
  have ht₂_core_S1 : 72 * Real.exp (-t₂ / 4) ≤ η_S1 / 4 := by
    have hA : 288 / η_S1 ≤ A_t2 := by
      dsimp [A_t2]; linarith [le_max_left (288 / η_S1) (max (32 * M1_S1 / η_S1)
        (max (288 / η_S2) (32 * M1_S2 / η_S2)))]
    have h1 : 72 * Real.exp (-t₂ / 4) ≤ 72 / A_t2 := by
      have hm := mul_le_mul_of_nonneg_left hexp_t2_4 (by norm_num : (0 : ℝ) ≤ 72)
      linarith only [hm, show 72 * (1 / A_t2) = 72 / A_t2 by ring]
    exact h1.trans ((div_le_iff₀ hA_t2_pos).mpr (by linarith only [(div_le_iff₀ hε₀_pos).mp hA]))
  have ht₂_shift_S1 : 8 * M1_S1 * Real.exp (-t₂) ≤ η_S1 / 4 := by
    have hA : 32 * M1_S1 / η_S1 ≤ A_t2 := by
      dsimp [A_t2]
      linarith [le_trans (le_max_left (32 * M1_S1 / η_S1) (max (288 / η_S2) (32 * M1_S2 / η_S2)))
        (le_max_right (288 / η_S1) _)]
    have h1 : 8 * M1_S1 * Real.exp (-t₂) ≤ 8 * M1_S1 / A_t2 := by
      have hm := mul_le_mul_of_nonneg_left hexp_t2_full (by positivity : (0 : ℝ) ≤ 8 * M1_S1)
      linarith only [hm, show 8 * M1_S1 * (1 / A_t2) = 8 * M1_S1 / A_t2 by ring]
    exact h1.trans ((div_le_iff₀ hA_t2_pos).mpr (by linarith only [(div_le_iff₀ hε₀_pos).mp hA]))
  have ht₂_core_S2 : 72 * Real.exp (-t₂ / 4) ≤ η_S2 / 4 := by
    have hA : 288 / η_S2 ≤ A_t2 := by
      dsimp [A_t2]
      linarith [le_trans (le_max_left (288 / η_S2) (32 * M1_S2 / η_S2))
        (le_trans (le_max_right (32 * M1_S1 / η_S1) _) (le_max_right (288 / η_S1) _))]
    have h1 : 72 * Real.exp (-t₂ / 4) ≤ 72 / A_t2 := by
      have hm := mul_le_mul_of_nonneg_left hexp_t2_4 (by norm_num : (0 : ℝ) ≤ 72)
      linarith only [hm, show 72 * (1 / A_t2) = 72 / A_t2 by ring]
    exact h1.trans ((div_le_iff₀ hA_t2_pos).mpr (by linarith only [(div_le_iff₀ hη_S2_pos).mp hA]))
  have ht₂_shift_S2 : 8 * M1_S2 * Real.exp (-t₂) ≤ η_S2 / 4 := by
    have hA : 32 * M1_S2 / η_S2 ≤ A_t2 := by
      dsimp [A_t2]
      linarith [le_trans (le_max_right (288 / η_S2) (32 * M1_S2 / η_S2))
        (le_trans (le_max_right (32 * M1_S1 / η_S1) _) (le_max_right (288 / η_S1) _))]
    have h1 : 8 * M1_S2 * Real.exp (-t₂) ≤ 8 * M1_S2 / A_t2 := by
      have hm := mul_le_mul_of_nonneg_left hexp_t2_full (by positivity : (0 : ℝ) ≤ 8 * M1_S2)
      linarith only [hm, show 8 * M1_S2 * (1 / A_t2) = 8 * M1_S2 / A_t2 by ring]
    exact h1.trans ((div_le_iff₀ hA_t2_pos).mpr (by linarith only [(div_le_iff₀ hη_S2_pos).mp hA]))
  -- Choose ONE uniform `α_max > 0` for `α_d = d * γ' / Real.log (1 / q)`:
  set B_vol1 : ℝ := 100 * M1_S1 + 4 * M2_S1 * (1 + t₀)
  set B_vol2 : ℝ := 100 * M1_S2 + 4 * M2_S2 * (1 + t₀)
  have hB1_pos : 0 < B_vol1 := by dsimp [B_vol1, M1_S1, M2_S1]; positivity
  have hB2_pos : 0 < B_vol2 := by dsimp [B_vol2, M1_S2, M2_S2]; positivity
  have hgap_logd : 0 < Real.log (d : ℝ) - (d : ℝ) * γ' / t₀ := by
    have h1 : (d : ℝ) * γ' / t₀ < Real.log (d : ℝ) := by
      rw [div_lt_iff₀ ht₀_pos]
      have := (div_lt_iff₀ hlogd_pos).mp ht_target_lt_t₀
      linarith
    linarith
  set α_max : ℝ := min (1 / 10000) (min (ε₀ / 16) (min (Real.log (d : ℝ) - (d : ℝ) * γ' / t₀)
    (min (η_S1 / (4 * B_vol1)) (min (η_S2 / (4 * B_vol2))
      (min (min c₀_S1 c₀_S2 / 262144) (min (min hmin_S1 hmin_S2 / 512)
        (Real.exp (-t₂ / 2) / 100000)))))))
  have hαmax_pos : 0 < α_max := by
    dsimp [α_max]
    refine lt_min (by norm_num) (lt_min (by positivity) (lt_min hgap_logd
      (lt_min (by positivity) (lt_min (by positivity)
        (lt_min (div_pos (lt_min hc₀_S1_pos hc₀_S2_pos)
        (by norm_num)) (lt_min (div_pos (lt_min (by norm_num) hhmin_S2_pos) (by norm_num))
          (by positivity)))))))
  set L_min : ℝ := max ((d : ℝ) * γ' / α_max) (t₂ + 2 * Real.log (d : ℝ) + 12) + 1
  have hLmin_pos : 0 < L_min := by
    dsimp [L_min]; linarith [le_max_right ((d : ℝ) * γ' / α_max) (t₂ + 2 * Real.log (d : ℝ) + 12)]
  set q₀ : ℝ := min (1 / (10000 * (d : ℝ))) (min ((1 / 2) * Real.exp (-t₂)) (Real.exp (-L_min)))
  have hq₀_pos : 0 < q₀ := lt_min (by positivity) (lt_min (by positivity) (Real.exp_pos _))
  refine ⟨q₀, hq₀_pos, fun q hq0 hq_lt p hp_ge hp_le => ?_⟩
  have hq_10000d : q ≤ 1 / (10000 * (d : ℝ)) := le_of_lt (lt_of_lt_of_le hq_lt (min_le_left _ _))
  have hq_t2 : q ≤ (1 / 2) * Real.exp (-t₂) :=
    le_of_lt (lt_of_lt_of_le hq_lt ((min_le_right _ _).trans (min_le_left _ _)))
  have hq_exp : q < Real.exp (-L_min) :=
    lt_of_lt_of_le hq_lt ((min_le_right _ _).trans (min_le_right _ _))
  have hL_gt : L_min < Real.log (1 / q) := by
    have h1 : Real.exp L_min < 1 / q := by
      rw [lt_div_iff₀ hq0]
      have hmul := mul_lt_mul_of_pos_right hq_exp (Real.exp_pos L_min)
      have hexp : Real.exp (-L_min) * Real.exp L_min = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linarith
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos L_min) h1
  have hL_pos : 0 < Real.log (1 / q) := lt_trans hLmin_pos hL_gt
  set δ : ℝ := γ' / Real.log (1 / q)
  set p_t : ℝ := 1 - 1 / (d : ℝ) - δ
  set α_d : ℝ := (d : ℝ) * (1 - p_t) - 1
  have hα_eq : α_d = (d : ℝ) * γ' / Real.log (1 / q) := by
    dsimp [α_d, p_t, δ]; field_simp [hd_pos.ne', hL_pos.ne']; ring
  have hα_pos : 0 < α_d := by rw [hα_eq]; positivity
  have hα_le_max : α_d ≤ α_max := by
    rw [hα_eq, div_le_iff₀ hL_pos]
    have h1 : (d : ℝ) * γ' / α_max < Real.log (1 / q) := by
      have : (d : ℝ) * γ' / α_max ≤ L_min := by
        dsimp [L_min]; linarith [le_max_left ((d : ℝ) * γ' / α_max)
          (t₂ + 2 * Real.log (d : ℝ) + 12)]
      linarith
    have h2 := mul_lt_mul_of_pos_right h1 hαmax_pos
    rw [div_mul_cancel₀ _ hαmax_pos.ne'] at h2; linarith
  have hα_10000 : α_d ≤ 1 / 10000 := hα_le_max.trans (min_le_left _ _)
  have hα_1000 : α_d ≤ 1 / 1000 := by linarith
  have hα_ε0 : α_d ≤ ε₀ / 16 := hα_le_max.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα_gap : α_d ≤ Real.log (d : ℝ) - (d : ℝ) * γ' / t₀ :=
    hα_le_max.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hα_vol1_bd : α_d ≤ η_S1 / (4 * B_vol1) :=
    hα_le_max.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hα_vol2_bd : α_d ≤ η_S2 / (4 * B_vol2) :=
    hα_le_max.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hα_cub_bd : α_d ≤ min c₀_S1 c₀_S2 / 262144 :=
    hα_le_max.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))))))
  have hα_hmin_bd : α_d ≤ min hmin_S1 hmin_S2 / 512 :=
    hα_le_max.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))))
  have hα_t2_bd : α_d ≤ Real.exp (-t₂ / 2) / 100000 :=
    hα_le_max.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))))))
  have hp_lo : 49 / 100 ≤ p_t := by nlinarith only [hd_ge2, hα_1000]
  have hp0_t : 0 < p_t := by linarith
  have h1mp_t : 0 < 1 - p_t := by nlinarith only [hd_pos, hα_pos]
  have hp_test_le : p_t ≤ p := by
    dsimp [p_t, δ]
    have hdiv : γ / Real.log (1 / q) ≤ γ' / Real.log (1 / q) :=
      div_le_div_of_nonneg_right hγ_le_γ' hL_pos.le
    linarith
  have hq_lt_1mp : q < 1 - p_t := by
    have h1 : 1 / (d : ℝ) < 1 - p_t := by rw [div_lt_iff₀ hd_pos]; linarith
    have h2 : 1 / (10000 * (d : ℝ)) < 1 / (d : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hd_pos]; linarith
    linarith
  have hpq_t : p_t + q < 1 := by linarith
  -- By 2D all-`d` Blackwell monotonicity (`not_estimableD_mono`), it suffices to kill `(p_t, q)`!
  refine not_estimableD_mono hp0_t.le hq0.le hp_test_le le_rfl (by linarith) ?_
  set c_max : ℝ := Real.log ((1 - p_t) / q)
  set s_p : ℝ := Real.log (1 / (1 - p_t))
  have hc_lt_L : c_max ≤ Real.log (1 / q) := by
    dsimp [c_max]
    exact Real.log_le_log (div_pos h1mp_t hq0) (div_le_div_of_nonneg_right (by linarith) hq0.le)
  have hsp_le_logd : s_p ≤ Real.log (d : ℝ) := by
    dsimp [s_p]
    refine Real.log_le_log (div_pos one_pos h1mp_t) ?_
    rw [div_le_iff₀ h1mp_t]; linarith
  have hc_eq_sub : c_max = Real.log (1 / q) - s_p := by
    dsimp [c_max, s_p]
    rw [show (1 - p_t) / q = (1 / q) / (1 / (1 - p_t)) by field_simp [hq0.ne', h1mp_t.ne'],
      Real.log_div (div_pos one_pos hq0).ne' (div_pos one_pos h1mp_t).ne']
  have hc_ge_t2 : t₂ + s_p + 10 ≤ c_max := by
    have hL_t2 : t₂ + 2 * Real.log (d : ℝ) + 12 ≤ Real.log (1 / q) := by
      have : t₂ + 2 * Real.log (d : ℝ) + 12 ≤ L_min := by
        dsimp [L_min]; linarith [le_max_right ((d : ℝ) * γ' / α_max)
          (t₂ + 2 * Real.log (d : ℝ) + 12)]
      linarith
    linarith only [hc_eq_sub, hsp_le_logd, hL_t2]
  have hsp_ge : (3 / 5 : ℝ) ≤ s_p := log_inv_one_sub_ge_three_fifths_allD hp_lo (by linarith)
  have hsp_pos : 0 < s_p := by linarith
  have hc_pos : 0 < c_max := by linarith
  set V_amp : ℝ := 2 * α_d / ((d : ℝ) * ((d : ℝ) - 1) * (1 - p_t))
  have hVamp_pos : 0 < V_amp := by dsimp [V_amp]; positivity
  have hV0_le1 : 8 * V_amp ≤ 1 := by
    have h1 : 1 ≤ ((d : ℝ) - 1) * ((d : ℝ) * (1 - p_t)) := by nlinarith only [hd_ge2, hα_pos]
    have hV_le : V_amp ≤ 2 * α_d := by
      have hrew : V_amp = 2 * α_d / (((d : ℝ) - 1) * ((d : ℝ) * (1 - p_t))) := by
        dsimp [V_amp]; ring
      rw [hrew]; exact div_le_self (by positivity) h1
    linarith only [hV_le, hα_10000]
  set κ : ℝ := α_d / ((d : ℝ) * (1 - p_t) * s_p)
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  -- Verify `κ * c_max ≤ t₀`!
  have hκ_cmax : κ * c_max ≤ t₀ := by
    have hsp_ge_logd : Real.log (d : ℝ) - α_d ≤ s_p := by
      have h1 : 1 / (1 - p_t) = (d : ℝ) / (1 + α_d) := by
        dsimp [α_d]; field_simp [h1mp_t.ne', hd_pos.ne']; ring
      have h2 : s_p = Real.log (d : ℝ) - Real.log (1 + α_d) := by
        dsimp [s_p]; rw [h1, Real.log_div hd_pos.ne' (by linarith)]
      have h3 : Real.log (1 + α_d) ≤ α_d := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + α_d by linarith); linarith
      linarith
    have hden_pos : 0 < Real.log (d : ℝ) - α_d := by
      have : 0 < (d : ℝ) * γ' / t₀ := by positivity
      linarith only [hα_gap, this]
    have hden_ge : Real.log (d : ℝ) - α_d ≤ (d : ℝ) * (1 - p_t) * s_p := by
      have h1 : (1 : ℝ) * (Real.log (d : ℝ) - α_d) ≤ ((d : ℝ) * (1 - p_t)) * s_p :=
        mul_le_mul (by linarith) hsp_ge_logd hden_pos.le (by linarith)
      linarith
    have h1 : κ * c_max ≤ (α_d / (Real.log (d : ℝ) - α_d)) * Real.log (1 / q) := by
      dsimp [κ]
      exact mul_le_mul (div_le_div_of_nonneg_left hα_pos.le hden_pos hden_ge) hc_lt_L hc_pos.le
        (by positivity)
    have h2 : (α_d / (Real.log (d : ℝ) - α_d)) * Real.log (1 / q) =
        (d : ℝ) * γ' / (Real.log (d : ℝ) - α_d) := by
      rw [hα_eq]; field_simp [hL_pos.ne', hden_pos.ne']
    have h3 : (d : ℝ) * γ' / (Real.log (d : ℝ) - α_d) ≤ t₀ := by
      rw [div_le_iff₀ hden_pos]
      have hm := mul_le_mul_of_nonneg_right
        (show (d : ℝ) * γ' / t₀ ≤ Real.log (d : ℝ) - α_d by linarith only [hα_gap]) ht₀_pos.le
      rw [div_mul_cancel₀ _ ht₀_pos.ne'] at hm; linarith
    linarith only [h1, h2, h3]
  -- Choose ONE fine grid `M ≥ 2`, `h = c_max / M` working for BOTH Stage 1 & Stage 2!
  set h_req1 : ℝ :=
    min (1 / 10) (min ((1 / 16) * α_d * c₀_S1) (Real.exp (-t₂ / 2) / 1000))
  set h_req2 : ℝ :=
    min (1 / 10) (min ((1 / 16) * α_d * c₀_S2) (Real.exp (-t₂ / 2) / 1000))
  have hh_req1_pos : 0 < h_req1 := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hh_req2_pos : 0 < h_req2 := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  set D_grid : ℝ := max (3 + 2 * α_d * M1_S1) (3 + 2 * α_d * M1_S2)
  have hD_pos : 0 < D_grid := lt_of_lt_of_le (by dsimp [M1_S1]; positivity) (le_max_left _ _)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (c_max * D_grid / min h_req1 h_req2)
  set M : ℕ := max 2 M₀
  have hM1_nat : 1 ≤ M := le_trans (by omega : 1 ≤ 2) (le_max_left 2 M₀)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  set h : ℝ := c_max / (M : ℝ)
  have hh_pos : 0 < h := div_pos hc_pos hM_pos
  have hMh : (M : ℝ) * h = Real.log ((1 - p_t) / q) := mul_div_cancel₀ c_max hM_pos.ne'
  have hMh_ge : t₂ + s_p + 10 ≤ (M : ℝ) * h := by rw [hMh]; exact hc_ge_t2
  have hκMh : κ * ((M : ℝ) * h) ≤ t₀ := by rw [hMh]; exact hκ_cmax
  have hh_D : D_grid * h ≤ min h_req1 h_req2 := by
    have hM_gt : c_max * D_grid / min h_req1 h_req2 < (M : ℝ) :=
      lt_of_lt_of_le hM₀ (by exact_mod_cast le_max_right 2 M₀)
    have h1 := (div_lt_iff₀ (lt_min hh_req1_pos hh_req2_pos)).mp hM_gt
    dsimp [h]; rw [show D_grid * (c_max / (M : ℝ)) = c_max * D_grid / (M : ℝ) by ring,
      div_le_iff₀ hM_pos]; linarith
  have hh_small_S1 : (3 + 2 * α_d * M1_S1) * h ≤ h_req1 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hh_pos.le).trans (hh_D.trans (min_le_left _ _))
  have hh_small_S2 : (3 + 2 * α_d * M1_S2) * h ≤ h_req2 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hh_pos.le).trans (hh_D.trans (min_le_right _ _))
  have hα_vol_S1 : α_d * B_vol1 ≤ η_S1 / 4 := by
    have h2 := (le_div_iff₀ (by positivity : 0 < 4 * B_vol1)).mp hα_vol1_bd; linarith only [h2]
  have hα_vol_S2 : α_d * B_vol2 ≤ η_S2 / 4 := by
    have h2 := (le_div_iff₀ (by positivity : 0 < 4 * B_vol2)).mp hα_vol2_bd; linarith only [h2]
  have hα_small_S1 : α_d ≤
      min (1 / 1000) (min (c₀_S1 / 262144) (min (hmin_S1 / 512) (Real.exp (-t₂ / 2) / 100000))) :=
    le_min hα_1000 (le_min (hα_cub_bd.trans (div_le_div_of_nonneg_right (min_le_left _ _)
      (by norm_num))) (le_min (hα_hmin_bd.trans (div_le_div_of_nonneg_right (min_le_left _ _)
        (by norm_num))) hα_t2_bd))
  have hα_small_S2 : α_d ≤
      min (1 / 1000) (min (c₀_S2 / 262144) (min (hmin_S2 / 512) (Real.exp (-t₂ / 2) / 100000))) :=
    le_min hα_1000 (le_min (hα_cub_bd.trans (div_le_div_of_nonneg_right (min_le_right _ _)
      (by norm_num))) (le_min (hα_hmin_bd.trans (div_le_div_of_nonneg_right (min_le_right _ _)
        (by norm_num))) hα_t2_bd))
  -- **STAGE 1 FAMILY** (`b ∈ [0, b_max]`):
  have hS1_valid : ∀ b : ℝ, 0 ≤ b → b ≤ b_max →
      let v : ℕ → ℝ := fun j =>
        if j = 0 then 1
        else if j ≤ M then 6 * V_amp * Real.exp (-((j : ℝ) * h) / 2) +
          V_amp * expWave ε₀ b (κ * ((j : ℝ) * h))
        else 0
      IsGridTail M v ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ M →
        v j = 6 * V_amp * Real.exp (-((j : ℝ) * h) / 2) +
          V_amp * expWave ε₀ b (κ * ((j : ℝ) * h)) := by
    intro b hb0 hb_le
    refine mkProfileTail_valid_allD (h_prof := expWave ε₀ b)
      (h_prof' := fun u => -2 * b * Real.exp (2 * u)) hh_pos hVamp_pos hκ_pos hκMh
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      (hasDerivAt_expWave ε₀ b) ?_ ?_ hV0_le1
    · intro u hu; unfold expWave
      have he7 : Real.exp (2 * u) ≤ Real.exp 7 :=
        Real.exp_le_exp.mpr (by linarith [hu.2, ht₀_lt_31])
      have hb_prod : b * Real.exp (2 * u) ≤ 3 / 100 := by
        have h1 := mul_le_mul hb_le he7 (Real.exp_pos _).le hb_max_pos.le
        have h2 : b_max * Real.exp 7 = 3 / 100 := by
          dsimp [b_max]; field_simp [(Real.exp_pos 7).ne']
        linarith
      have hnn : 0 ≤ b * Real.exp (2 * u) := mul_nonneg hb0 (Real.exp_pos _).le
      exact ⟨by linarith, by linarith⟩
    · intro u _; have : 0 ≤ b * Real.exp (2 * u) := mul_nonneg hb0 (Real.exp_pos _).le; linarith
  obtain ⟨R₁₀, hR₁₀⟩ := exists_nat_gt (b_max * Real.exp 7 / ((1 / 8 : ℝ) * α_d * c₀_S1))
  set R₁ : ℕ := max 1 R₁₀
  have hR₁_pos : (0 : ℝ) < (R₁ : ℝ) := by exact_mod_cast (show 0 < R₁ by omega)
  let bSeq : ℕ → ℝ := fun r => min b_max ((r : ℝ) * (b_max / (R₁ : ℝ)))
  have hbSeq_mem : ∀ r : ℕ, 0 ≤ bSeq r ∧ bSeq r ≤ b_max := fun r =>
    ⟨le_min hb_max_pos.le (by positivity), min_le_left _ _⟩
  let vS1 : ℕ → ℕ → ℝ := fun r j =>
    if j = 0 then 1
    else if j ≤ M then 6 * V_amp * Real.exp (-((j : ℝ) * h) / 2) +
      V_amp * expWave ε₀ (bSeq r) (κ * ((j : ℝ) * h))
    else 0
  have hvS1_valid : ∀ r : ℕ, IsGridTail M (vS1 r) := fun r =>
    (hS1_valid (bSeq r) (hbSeq_mem r).1 (hbSeq_mem r).2).1
  have hvS1_eq : ∀ r j : ℕ, 1 ≤ j → j ≤ M →
      vS1 r j = 6 * V_amp * Real.exp (-((j : ℝ) * h) / 2) +
        V_amp * expWave ε₀ (bSeq r) (κ * ((j : ℝ) * h)) := fun r j hj1 hjM =>
    (hS1_valid (bSeq r) (hbSeq_mem r).1 (hbSeq_mem r).2).2 j hj1 hjM
  let CS1 : ℕ → BinChan (Fin (M + 2)) := fun r => gridUpperChan M h hh_pos (vS1 r) (hvS1_valid r)
  -- **STAGE 0 → STAGE 1 BASE:**
  obtain ⟨N₀, hbase_S1⟩ : ∃ N₀ : ℕ, Degrades (CS1 0)
      (edgeTreeChanD d hp0_t.le (by linarith) hq0.le (by linarith) N₀) := by
    refine stage0_zchannel_ceiling_all_d hd hp0_t hα_pos (le_min hα_1000 hα_ε0) hq0 hpq_t
      hh_pos hMh hε₀_pos hε₀_lt.le (hvS1_valid 0) ?_
    intro j hj1 hjM
    change V_amp * (1 + ε₀) ≤ vS1 0 j
    rw [hvS1_eq 0 j hj1 hjM]
    have hb0_eq : bSeq 0 = 0 := by dsimp [bSeq]; simp [hb_max_pos.le]
    rw [hb0_eq]; unfold expWave; simp only [zero_mul, sub_zero]
    have hcore_nn : 0 ≤ 6 * V_amp * Real.exp (-((j : ℝ) * h) / 2) := by positivity
    linarith only [hcore_nn]
  -- **STAGE 1 CHAIN:**
  have hchain_S1 : Degrades (CS1 R₁)
      (edgeTreeChanD d hp0_t.le (by linarith) hq0.le (by linarith) (N₀ + R₁)) := by
    refine degrades_edgeD_chain d hp0_t.le (by linarith) hq0.le (by linarith)
      CS1 N₀ R₁ hbase_S1 fun r hr => ?_
    set b₁ := bSeq r
    set b₂ := bSeq (r + 1)
    have hb1 := hbSeq_mem r
    have hb_max_e7 : b_max * Real.exp 7 = 3 / 100 := by
      dsimp [b_max]; field_simp [(Real.exp_pos 7).ne']
    have hmarg := unified_volterra_step_margin_all_d hd (h_prof := expWave ε₀ b₁)
      (h_prof' := fun u => -2 * b₁ * Real.exp (2 * u))
      ht₀_pos (by norm_num : (0 : ℝ) ≤ M1_S1) (by norm_num : (0 : ℝ) ≤ M2_S1) hε₀_pos
      (by norm_num : (0 : ℝ) < hmin_S1)
      (continuous_const.sub (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))))
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      (hasDerivAt_expWave ε₀ b₁)
      (fun u hu => by
        unfold expWave
        have he7 : Real.exp (2 * u) ≤ Real.exp 7 :=
          Real.exp_le_exp.mpr (by linarith [hu.2, ht₀_lt_31])
        have hb_prod : b₁ * Real.exp (2 * u) ≤ 3 / 100 := by
          have h1 := mul_le_mul hb1.2 he7 (Real.exp_pos _).le hb_max_pos.le
          linarith only [h1, hb_max_e7]
        have hnn : 0 ≤ b₁ * Real.exp (2 * u) := mul_nonneg hb1.1 (Real.exp_pos _).le
        dsimp [hmin_S1]; exact ⟨by linarith [hε₀_pos], by linarith [hε₀_lt]⟩)
      (fun u hu => by
        have he7 : Real.exp (2 * u) ≤ Real.exp 7 :=
          Real.exp_le_exp.mpr (by linarith [hu.2, ht₀_lt_31])
        have hb_prod : b₁ * Real.exp (2 * u) ≤ 3 / 100 := by
          have h1 := mul_le_mul hb1.2 he7 (Real.exp_pos _).le hb_max_pos.le
          linarith only [h1, hb_max_e7]
        have hnn : 0 ≤ b₁ * Real.exp (2 * u) := mul_nonneg hb1.1 (Real.exp_pos _).le
        exact ⟨by dsimp [M1_S1]; linarith, by linarith⟩)
      (fun a b ha hb => by
        have hderiv : ∀ x ∈ Set.uIcc a b,
            HasDerivAt (fun t => -2 * b₁ * Real.exp (2 * t)) (-4 * b₁ * Real.exp (2 * x)) x :=
          fun x _ => ((((hasDerivAt_id' x).const_mul (2 : ℝ)).exp).const_mul (-2 * b₁)).congr_deriv
            (by ring)
        have hcont : Continuous (fun x => -4 * b₁ * Real.exp (2 * x)) :=
          continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
        rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
        have hbd : ∀ x ∈ Set.uIoc a b, ‖-4 * b₁ * Real.exp (2 * x)‖ ≤ M2_S1 := by
          intro x hx
          have hxI : x ∈ Set.Icc (0 : ℝ) t₀ := Set.uIcc_subset_Icc ha hb (Set.uIoc_subset_uIcc hx)
          have he7 : Real.exp (2 * x) ≤ Real.exp 7 :=
            Real.exp_le_exp.mpr (by linarith [hxI.2, ht₀_lt_31])
          have hb_prod : b₁ * Real.exp (2 * x) ≤ 3 / 100 := by
            have h1 := mul_le_mul hb1.2 he7 (Real.exp_pos _).le hb_max_pos.le
            linarith only [h1, hb_max_e7]
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
            abs_of_nonneg hb1.1, abs_of_pos (Real.exp_pos _)]
          dsimp [M2_S1]; linarith
        simpa [Real.norm_eq_abs, abs_sub_comm] using
          intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) hbd)
      (fun u hu => (expWave_volterra_neg hε₀_pos hε₀_lt hb1.1 hu.1).2)
      hα_pos hq0 hq_10000d hM1_nat hh_pos hMh ht₂_ge hMh_ge hq_t2
      hκMh ht₂_core_S1 ht₂_shift_S1 hα_vol_S1 hα_small_S1 hh_small_S1
      (hvS1_valid r) (hvS1_eq r)
    refine degrades_volterra_step_of_close_all_d (d := d) hp0_t hq0 hpq_t hh_pos
      (hvS1_valid r) (hvS1_valid (r + 1)) hmarg ?_
    intro j hj1 hjM
    rw [hvS1_eq r j hj1 hjM, hvS1_eq (r + 1) j hj1 hjM]
    change (6 * V_amp * Real.exp (-((j : ℝ) * h) / 2) +
        V_amp * expWave ε₀ b₁ (κ * ((j : ℝ) * h))) -
      (6 * V_amp * Real.exp (-((j : ℝ) * h) / 2) +
        V_amp * expWave ε₀ b₂ (κ * ((j : ℝ) * h))) ≤ _
    unfold expWave
    have hdiff_b : b₂ - b₁ ≤ b_max / (R₁ : ℝ) := by
      dsimp [b₁, b₂, bSeq]
      have h1 : (r : ℝ) * (b_max / (R₁ : ℝ)) ≤ b_max := by
        have hr_le : (r : ℝ) ≤ (R₁ : ℝ) := by exact_mod_cast hr.le
        have h2 := mul_le_mul_of_nonneg_right hr_le (div_nonneg hb_max_pos.le hR₁_pos.le)
        rwa [mul_div_cancel₀ _ hR₁_pos.ne'] at h2
      have h2 : ((r + 1 : ℕ) : ℝ) * (b_max / (R₁ : ℝ)) ≤ b_max := by
        have hr_le : ((r + 1 : ℕ) : ℝ) ≤ (R₁ : ℝ) := by exact_mod_cast (show r + 1 ≤ R₁ by omega)
        have h3 := mul_le_mul_of_nonneg_right hr_le (div_nonneg hb_max_pos.le hR₁_pos.le)
        rwa [mul_div_cancel₀ _ hR₁_pos.ne'] at h3
      rw [min_eq_right h1, min_eq_right h2]; push_cast; linarith
    have hκj_le : κ * ((j : ℝ) * h) ≤ t₀ :=
      le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hjM) hh_pos.le) hκ_pos.le) hκMh
    have he7 : Real.exp (2 * (κ * ((j : ℝ) * h))) ≤ Real.exp 7 :=
      Real.exp_le_exp.mpr (by linarith [ht₀_lt_31])
    have hstep_le : b_max / (R₁ : ℝ) * Real.exp 7 ≤ (1 / 8 : ℝ) * α_d * c₀_S1 := by
      have hR_gt : b_max * Real.exp 7 / ((1 / 8 : ℝ) * α_d * c₀_S1) < (R₁ : ℝ) :=
        lt_of_lt_of_le hR₁₀ (by exact_mod_cast le_max_right 1 R₁₀)
      have h1 := (div_lt_iff₀ (show 0 < (1 / 8 : ℝ) * α_d * c₀_S1 by positivity)).mp hR_gt
      rw [show b_max / (R₁ : ℝ) * Real.exp 7 = b_max * Real.exp 7 / (R₁ : ℝ) by ring,
        div_le_iff₀ hR₁_pos]; linarith
    have hprod := mul_le_mul hdiff_b he7 (Real.exp_pos _).le (div_nonneg hb_max_pos.le hR₁_pos.le)
    have hfin := mul_le_mul_of_nonneg_left (hprod.trans hstep_le) hVamp_pos.le
    linarith only [hfin,
      show (6 * V_amp * Real.exp (-((j : ℝ) * h) / 2) +
          V_amp * (1 + ε₀ - b₁ * Real.exp (2 * (κ * ((j : ℝ) * h))))) -
        (6 * V_amp * Real.exp (-((j : ℝ) * h) / 2) +
          V_amp * (1 + ε₀ - b₂ * Real.exp (2 * (κ * ((j : ℝ) * h))))) =
        V_amp * ((b₂ - b₁) * Real.exp (2 * (κ * ((j : ℝ) * h)))) by ring,
      show V_amp * ((1 / 8 : ℝ) * α_d * c₀_S1) = (1 / 8 : ℝ) * α_d * V_amp * c₀_S1 by ring]
  -- **STAGE 2 FAMILY** (`m ∈ [m_bot, m_top]`):
  have hS2_valid : ∀ m : ℝ, m ∈ Set.Icc m_bot m_top →
      let v : ℕ → ℝ := fun j =>
        if j = 0 then 1
        else if j ≤ M then 6 * V_amp * Real.exp (-((j : ℝ) * h) / 2) +
          V_amp * cuspH m (β * (κ * ((j : ℝ) * h)))
        else 0
      IsGridTail M v ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ M →
        v j = 6 * V_amp * Real.exp (-((j : ℝ) * h) / 2) +
          V_amp * cuspH m (β * (κ * ((j : ℝ) * h))) := by
    intro m hm
    have hm0 : 0 ≤ m := by linarith [hm.1]
    have hm1 : m ≤ 1 := by linarith [hm.2]
    refine mkProfileTail_valid_allD (h_prof := fun u => cuspH m (β * u))
      (h_prof' := fun u => -β * cuspIntegrand m (β * u)) hh_pos hVamp_pos hκ_pos hκMh
      (continuous_const.mul ((continuous_cuspIntegrand_u m).comp (continuous_const.mul
        continuous_id)))
      (fun u => by
        have hlin : HasDerivAt (fun x : ℝ => β * x) β u :=
          ((hasDerivAt_id' u).const_mul β).congr_deriv (by ring)
        exact ((hasDerivAt_cuspH_t m (β * u)).comp u hlin).congr_deriv (by ring))
      (fun u hu => by
        have hβu : β * u ∈ Set.Icc (0 : ℝ) (β * t₀) :=
          ⟨mul_nonneg hβ_pos.le hu.1, mul_le_mul_of_nonneg_left hu.2 hβ_pos.le⟩
        have hlo := hS2_pos.2.2 m hm (β * u) hβu
        have hhi : cuspH m (β * u) ≤ m := by
          unfold cuspH
          have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..(β * u), cuspIntegrand m s :=
            intervalIntegral.integral_nonneg hβu.1 fun s hs =>
              (cuspIntegrand_uniform_bounds_allD hm0 hm1).1 s ⟨hs.1,
                le_trans hs.2 (by linarith [hβu.2, hβt₀_lt_31])⟩ |>.1
          linarith
        exact ⟨le_trans hhmin_S2_pos.le hlo, by linarith⟩)
      (fun u hu => by
        have hβu : β * u ∈ Set.Icc (0 : ℝ) (31 / 10) :=
          ⟨mul_nonneg hβ_pos.le hu.1,
            le_trans (mul_le_mul_of_nonneg_left hu.2 hβ_pos.le) hβt₀_lt_31.le⟩
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
          ((cuspIntegrand_uniform_bounds_allD hm0 hm1).1 (β * u) hβu).1)
      hV0_le1
  obtain ⟨R₂₀, hR₂₀⟩ := exists_nat_gt
    (4 * Real.exp 4 * (m_top - m_bot) / ((1 / 8 : ℝ) * α_d * c₀_S2))
  set R₂ : ℕ := max 1 R₂₀
  have hR₂_pos : (0 : ℝ) < (R₂ : ℝ) := by exact_mod_cast (show 0 < R₂ by omega)
  let mSeq : ℕ → ℝ := fun r => max m_bot (m_top - (r : ℝ) * ((m_top - m_bot) / (R₂ : ℝ)))
  have hmSeq_mem : ∀ r : ℕ, mSeq r ∈ Set.Icc m_bot m_top := fun r =>
    ⟨le_max_left _ _, max_le hmb_le_mt (by
      have : 0 ≤ (r : ℝ) * ((m_top - m_bot) / (R₂ : ℝ)) :=
        mul_nonneg (Nat.cast_nonneg r) (div_nonneg (by linarith) hR₂_pos.le)
      linarith)⟩
  let vS2 : ℕ → ℕ → ℝ := fun r j =>
    if j = 0 then 1
    else if j ≤ M then 6 * V_amp * Real.exp (-((j : ℝ) * h) / 2) +
      V_amp * cuspH (mSeq r) (β * (κ * ((j : ℝ) * h)))
    else 0
  have hvS2_valid : ∀ r : ℕ, IsGridTail M (vS2 r) := fun r =>
    (hS2_valid (mSeq r) (hmSeq_mem r)).1
  have hvS2_eq : ∀ r j : ℕ, 1 ≤ j → j ≤ M →
      vS2 r j = 6 * V_amp * Real.exp (-((j : ℝ) * h) / 2) +
        V_amp * cuspH (mSeq r) (β * (κ * ((j : ℝ) * h))) := fun r j hj1 hjM =>
    (hS2_valid (mSeq r) (hmSeq_mem r)).2 j hj1 hjM
  let CS2 : ℕ → BinChan (Fin (M + 2)) := fun r => gridUpperChan M h hh_pos (vS2 r) (hvS2_valid r)
  -- **HANDOFF STAGE 1 (`b_max`) → STAGE 2 (`m_top`):**
  have hhandoff : Degrades (CS2 0) (CS1 R₁) := by
    refine degrades_gridUpperChan_of_hockeyStick hh_pos (hvS2_valid 0)
      (gridUpperChan_absCont hh_pos (hvS1_valid R₁)) ?_
    intro k
    have hkM : k.val ≤ M := by omega
    rw [hockeyStick_gridUpperChan_eq hh_pos (hvS1_valid R₁) k.val hkM,
      hockeyStick_gridUpperChan_eq hh_pos (hvS2_valid 0) k.val hkM]
    have h1eh : 0 ≤ 1 - Real.exp (-h) := by
      linarith [Real.exp_le_one_iff.mpr (show -h ≤ 0 by linarith)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) h1eh
    simp only [Finset.mem_Ico] at hj
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [hvS1_eq R₁ (j + 1) (by omega) (by omega), hvS2_eq 0 (j + 1) (by omega) (by omega)]
    have hbR1 : bSeq R₁ = b_max := by dsimp [bSeq]; rw [mul_div_cancel₀ _ hR₁_pos.ne', min_self]
    have hm0_eq : mSeq 0 = m_top := by dsimp [mSeq]; simp [hmb_le_mt]
    rw [hbR1, hm0_eq]
    set u : ℝ := κ * (((j + 1 : ℕ) : ℝ) * h)
    have hu0 : 0 ≤ u := by dsimp [u]; positivity
    have hu_le : u ≤ t₀ :=
      le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (show j + 1 ≤ M by omega)) hh_pos.le)
        hκ_pos.le) hκMh
    have hS1_hi : expWave ε₀ b_max u ≤ 1 - 2 / (100 * Real.exp 7) := by
      unfold expWave
      have he1 : 1 ≤ Real.exp (2 * u) := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
      dsimp [ε₀, b_max]
      have hm := mul_le_mul_of_nonneg_left he1 (by positivity : 0 ≤ 3 / (100 * Real.exp 7))
      linarith only [hm,
        show 3 / (100 * Real.exp 7) - 1 / (100 * Real.exp 7) = 2 / (100 * Real.exp 7) by ring]
    have hS2_lo : 1 - 2 / (100 * Real.exp 7) ≤ cuspH m_top (β * u) := by
      unfold cuspH
      have hβu_le : β * u ≤ 31 / 10 :=
        le_trans (mul_le_mul_of_nonneg_left hu_le hβ_pos.le) hβt₀_lt_31.le
      have hint_le : (∫ s in (0 : ℝ)..(β * u), cuspIntegrand m_top s) ≤
          4 * (1 - m_top) * Real.exp 4 := by
        have hle : (∫ s in (0 : ℝ)..(β * u), cuspIntegrand m_top s) ≤
            ∫ _ in (0 : ℝ)..(β * u), (1 - m_top) * Real.exp 4 :=
          intervalIntegral.integral_mono_on (by positivity)
            ((continuous_cuspIntegrand_u m_top).intervalIntegrable 0 (β * u))
            intervalIntegrable_const fun s hs => by
            unfold cuspIntegrand
            have hmt0 : 0 ≤ m_top := by linarith only [hmb_pos, hmb_le_mt]
            have h1mm : 0 ≤ 1 - m_top := by linarith only [hmt_lt1]
            have hz0 : 0 ≤ 4 * m_top * (1 - m_top) * s ^ 2 := by positivity
            have hz10 : 4 * m_top * (1 - m_top) * s ^ 2 ≤ 10 := by
              have h1 : 4 * m_top * (1 - m_top) ≤ 1 := by nlinarith only [sq_nonneg (2 * m_top - 1)]
              have h2 : s ^ 2 ≤ (31 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hs.1 (le_trans hs.2 hβu_le) 2
              linarith only [mul_le_mul h1 h2 (sq_nonneg s) zero_le_one]
            have hj1 : besselJ1Sq (4 * m_top * (1 - m_top) * s ^ 2) ≤ 1 / 2 := by
              have h3 := besselJ1Sq_le_partial3 hz0 (by linarith only [hz10])
              nlinarith only [h3, hz0, hz10]
            have hj1_nn : 0 ≤ besselJ1Sq (4 * m_top * (1 - m_top) * s ^ 2) :=
              le_trans (by norm_num) (besselJ1Sq_ge_one_twentieth_of_le_ten hz0 hz10)
            have he4 : Real.exp (-(1 - 2 * m_top) * s) ≤ Real.exp 4 :=
              Real.exp_le_exp.mpr (by nlinarith only [hs.1, hs.2, hβu_le, hmt0, hmt_lt1])
            have h1 := mul_le_mul (show 2 * m_top * (1 - m_top) ≤ 2 * (1 - m_top) by
              nlinarith only [hmt_lt1, h1mm]) he4 (Real.exp_pos _).le (by linarith)
            have h2 := mul_le_mul h1 hj1 hj1_nn (by positivity)
            linarith only [h2,
              show 2 * (1 - m_top) * Real.exp 4 * (1 / 2 : ℝ) = (1 - m_top) * Real.exp 4 by ring]
        rw [intervalIntegral.integral_const, smul_eq_mul] at hle
        have h1mm : 0 ≤ (1 - m_top) * Real.exp 4 := by
          have : 0 ≤ 1 - m_top := by linarith
          positivity
        nlinarith only [hle, hβu_le, h1mm]
      have hgap : (1 - m_top) * (1 + 4 * Real.exp 4) ≤ 2 / (100 * Real.exp 7) := by
        dsimp [m_top]
        rw [show 1 - (1 - 1 / (1000 * Real.exp 11)) = 1 / (1000 * Real.exp 11) by ring]
        have he11 : Real.exp 11 = Real.exp 7 * Real.exp 4 := by
          rw [← Real.exp_add]; congr 1; norm_num
        have he4_ge : (1 : ℝ) ≤ Real.exp 4 := by
          rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
        rw [he11, show 1 / (1000 * (Real.exp 7 * Real.exp 4)) * (1 + 4 * Real.exp 4) =
          (1 + 4 * Real.exp 4) / (1000 * Real.exp 4 * Real.exp 7) by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [he4_ge, Real.exp_pos 7]
      linarith
    nlinarith only [hS1_hi, hS2_lo, hVamp_pos]
  have hbase_S2 : Degrades (CS2 0)
      (edgeTreeChanD d hp0_t.le (by linarith) hq0.le (by linarith) (N₀ + R₁)) :=
    degrades_trans hhandoff hchain_S1
  -- **STAGE 2 CHAIN:**
  have hchain_S2 : Degrades (CS2 R₂)
      (edgeTreeChanD d hp0_t.le (by linarith) hq0.le (by linarith) (N₀ + R₁ + R₂)) := by
    refine degrades_edgeD_chain d hp0_t.le (by linarith) hq0.le (by linarith)
      CS2 (N₀ + R₁) R₂ hbase_S2 fun r hr => ?_
    set m₁ := mSeq r
    set m₂ := mSeq (r + 1)
    have hm1 := hmSeq_mem r
    have hm2 := hmSeq_mem (r + 1)
    have hm1_0 : 0 < m₁ := lt_of_lt_of_le hmb_pos hm1.1
    have hm1_1 : m₁ < 1 := lt_of_le_of_lt hm1.2 hmt_lt1
    have hmarg := unified_volterra_step_margin_all_d hd (h_prof := fun u => cuspH m₁ (β * u))
      (h_prof' := fun u => -β * cuspIntegrand m₁ (β * u))
      ht₀_pos (by dsimp [M1_S2]; positivity) (by dsimp [M2_S2]; positivity) hη_S2_pos hhmin_S2_pos
      ((continuous_cuspH m₁).comp (continuous_const.mul continuous_id))
      (continuous_const.mul ((continuous_cuspIntegrand_u m₁).comp (continuous_const.mul
        continuous_id)))
      (fun u => by
        have hlin : HasDerivAt (fun x : ℝ => β * x) β u :=
          ((hasDerivAt_id' u).const_mul β).congr_deriv (by ring)
        exact ((hasDerivAt_cuspH_t m₁ (β * u)).comp u hlin).congr_deriv (by ring))
      (fun u hu => by
        have hβu : β * u ∈ Set.Icc (0 : ℝ) (β * t₀) :=
          ⟨mul_nonneg hβ_pos.le hu.1, mul_le_mul_of_nonneg_left hu.2 hβ_pos.le⟩
        have hlo := hS2_pos.2.2 m₁ hm1 (β * u) hβu
        have hhi : cuspH m₁ (β * u) ≤ m₁ := by
          unfold cuspH
          have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..(β * u), cuspIntegrand m₁ s :=
            intervalIntegral.integral_nonneg hβu.1 fun s hs =>
              (cuspIntegrand_uniform_bounds_allD hm1_0.le hm1_1.le).1 s
                ⟨hs.1, le_trans hs.2 (by linarith [hβu.2, hβt₀_lt_31])⟩ |>.1
          linarith
        exact ⟨hlo, by linarith⟩)
      (fun u hu => by
        have hβu : β * u ∈ Set.Icc (0 : ℝ) (31 / 10) :=
          ⟨mul_nonneg hβ_pos.le hu.1,
            le_trans (mul_le_mul_of_nonneg_left hu.2 hβ_pos.le) hβt₀_lt_31.le⟩
        have hb := (cuspIntegrand_uniform_bounds_allD hm1_0.le hm1_1.le).1 (β * u) hβu
        have h1 := mul_le_mul hβ_lt2.le hb.2 hb.1 (by norm_num)
        have h2 : 0 ≤ β * cuspIntegrand m₁ (β * u) := mul_nonneg hβ_pos.le hb.1
        exact ⟨by dsimp [M1_S2]; linarith only [h1], by linarith only [h2]⟩)
      (fun a b ha hb => by
        have ha' : β * a ∈ Set.Icc (0 : ℝ) (31 / 10) :=
          ⟨mul_nonneg hβ_pos.le ha.1,
            le_trans (mul_le_mul_of_nonneg_left ha.2 hβ_pos.le) hβt₀_lt_31.le⟩
        have hb' : β * b ∈ Set.Icc (0 : ℝ) (31 / 10) :=
          ⟨mul_nonneg hβ_pos.le hb.1,
            le_trans (mul_le_mul_of_nonneg_left hb.2 hβ_pos.le) hβt₀_lt_31.le⟩
        have hlip :=
          (cuspIntegrand_uniform_bounds_allD hm1_0.le hm1_1.le).2 (β * a) (β * b) ha' hb'
        rw [show β * b - β * a = β * (b - a) by ring, abs_mul, abs_of_pos hβ_pos] at hlip
        rw [show -β * cuspIntegrand m₁ (β * b) - -β * cuspIntegrand m₁ (β * a) =
            (-β) * (cuspIntegrand m₁ (β * b) - cuspIntegrand m₁ (β * a)) by ring,
          abs_mul, abs_neg, abs_of_pos hβ_pos]
        have h1 := mul_le_mul_of_nonneg_left hlip hβ_pos.le
        rw [show β * (80 * Real.exp 4 * (β * |b - a|)) =
          β ^ 2 * (80 * Real.exp 4 * |b - a|) by ring] at h1
        have h2 := mul_le_mul_of_nonneg_right (show β ^ 2 ≤ 4 by nlinarith only [hβ_gt1, hβ_lt2])
          (show (0 : ℝ) ≤ 80 * Real.exp 4 * |b - a| by positivity)
        dsimp [M2_S2]; linarith only [h1, h2])
      (fun u hu => by
        have hβu_nn : 0 ≤ β * u := mul_nonneg hβ_pos.le hu.1
        have hβu_le : β * u ≤ 31 / 10 :=
          le_trans (mul_le_mul_of_nonneg_left hu.2 hβ_pos.le) hβt₀_lt_31.le
        have hz10 : 4 * m₁ * (1 - m₁) * (β * u) ^ 2 ≤ 10 := by
          have h1 : 4 * m₁ * (1 - m₁) ≤ 1 := by nlinarith only [sq_nonneg (2 * m₁ - 1)]
          have h2 : (β * u) ^ 2 ≤ (31 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hβu_nn hβu_le 2
          linarith only [mul_le_mul h1 h2 (sq_nonneg (β * u)) zero_le_one]
        have hid := (stretched_cuspH_volterra_neg hm1_0 hm1_1 hβ_gt1 hu.1 hz10).1
        dsimp only at hid; rw [hid]
        have hci := hS2_pos.2.1 m₁ hm1 (β * u)
          ⟨hβu_nn, le_trans (mul_le_mul_of_nonneg_left hu.2 hβ_pos.le) hβt₀_lt.le⟩
        have hmul := mul_le_mul_of_nonneg_left hci (show 0 ≤ β - 1 by linarith only [hβ_gt1])
        dsimp [η_S2, c_int, c_m] at hmul ⊢; linarith only [hmul])
      hα_pos hq0 hq_10000d hM1_nat hh_pos hMh ht₂_ge hMh_ge hq_t2
      hκMh ht₂_core_S2 ht₂_shift_S2 hα_vol_S2 hα_small_S2 hh_small_S2
      (hvS2_valid r) (hvS2_eq r)
    refine degrades_volterra_step_of_close_all_d (d := d) hp0_t hq0 hpq_t hh_pos
      (hvS2_valid r) (hvS2_valid (r + 1)) hmarg ?_
    intro j hj1 hjM
    rw [hvS2_eq r j hj1 hjM, hvS2_eq (r + 1) j hj1 hjM]
    set s : ℝ := β * (κ * ((j : ℝ) * h))
    change (6 * V_amp * Real.exp (-((j : ℝ) * h) / 2) + V_amp * cuspH m₁ s) -
      (6 * V_amp * Real.exp (-((j : ℝ) * h) / 2) + V_amp * cuspH m₂ s) ≤ _
    have hs_mem : s ∈ Set.Icc (0 : ℝ) (31 / 10) := by
      have hκj : κ * ((j : ℝ) * h) ≤ t₀ :=
        le_trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hjM) hh_pos.le) hκ_pos.le) hκMh
      exact ⟨by dsimp [s]; positivity,
        le_trans (mul_le_mul_of_nonneg_left hκj hβ_pos.le) hβt₀_lt_31.le⟩
    have hlip := cuspH_lip_m_allD (m₁ := m₂) (m₂ := m₁)
      ⟨(lt_of_lt_of_le hmb_pos hm2.1).le, (lt_of_le_of_lt hm2.2 hmt_lt1).le⟩
      ⟨(lt_of_lt_of_le hmb_pos hm1.1).le, (lt_of_le_of_lt hm1.2 hmt_lt1).le⟩ hs_mem
    have hdm : |m₁ - m₂| ≤ (m_top - m_bot) / (R₂ : ℝ) := by
      have hmt_sub_nn : 0 ≤ m_top - m_bot := by linarith only [hmb_le_mt]
      have h1 : m_bot ≤ m_top - (r : ℝ) * ((m_top - m_bot) / (R₂ : ℝ)) := by
        have h2 := mul_le_mul_of_nonneg_right (show (r : ℝ) ≤ (R₂ : ℝ) by exact_mod_cast hr.le)
          (div_nonneg hmt_sub_nn hR₂_pos.le)
        rw [mul_div_cancel₀ _ hR₂_pos.ne'] at h2; linarith
      have h2 : m_bot ≤ m_top - ((r + 1 : ℕ) : ℝ) * ((m_top - m_bot) / (R₂ : ℝ)) := by
        have h3 := mul_le_mul_of_nonneg_right
          (show ((r + 1 : ℕ) : ℝ) ≤ (R₂ : ℝ) by exact_mod_cast (show r + 1 ≤ R₂ by omega))
          (div_nonneg hmt_sub_nn hR₂_pos.le)
        rw [mul_div_cancel₀ _ hR₂_pos.ne'] at h3; linarith
      dsimp [m₁, m₂, mSeq]; rw [max_eq_right h1, max_eq_right h2]
      have hdiff_eq : (m_top - (r : ℝ) * ((m_top - m_bot) / (R₂ : ℝ))) -
          (m_top - ((r + 1 : ℕ) : ℝ) * ((m_top - m_bot) / (R₂ : ℝ))) =
          (m_top - m_bot) / (R₂ : ℝ) := by push_cast; ring
      rw [hdiff_eq, abs_of_nonneg (div_nonneg hmt_sub_nn hR₂_pos.le)]
    have hstep_le : 4 * Real.exp 4 * ((m_top - m_bot) / (R₂ : ℝ)) ≤ (1 / 8 : ℝ) * α_d * c₀_S2 := by
      have hR_gt : 4 * Real.exp 4 * (m_top - m_bot) / ((1 / 8 : ℝ) * α_d * c₀_S2) < (R₂ : ℝ) :=
        lt_of_lt_of_le hR₂₀ (by exact_mod_cast le_max_right 1 R₂₀)
      have h1 := (div_lt_iff₀ (show 0 < (1 / 8 : ℝ) * α_d * c₀_S2 by positivity)).mp hR_gt
      rw [show 4 * Real.exp 4 * ((m_top - m_bot) / (R₂ : ℝ)) =
        4 * Real.exp 4 * (m_top - m_bot) / (R₂ : ℝ) by ring, div_le_iff₀ hR₂_pos]; linarith
    have hdiff_h : cuspH m₁ s - cuspH m₂ s ≤ (1 / 8 : ℝ) * α_d * c₀_S2 := by
      have h1 := (abs_le.mp hlip).2
      have h2 := mul_le_mul_of_nonneg_left hdm (show (0 : ℝ) ≤ 4 * Real.exp 4 by positivity)
      linarith only [h1, h2, hstep_le]
    have hfin := mul_le_mul_of_nonneg_left hdiff_h hVamp_pos.le
    linarith only [hfin,
      show (6 * V_amp * Real.exp (-((j : ℝ) * h) / 2) + V_amp * cuspH m₁ s) -
        (6 * V_amp * Real.exp (-((j : ℝ) * h) / 2) + V_amp * cuspH m₂ s) =
        V_amp * (cuspH m₁ s - cuspH m₂ s) by ring,
      show V_amp * ((1 / 8 : ℝ) * α_d * c₀_S2) = (1 / 8 : ℝ) * α_d * V_amp * c₀_S2 by ring]
  -- **STAGE 3 BASIN ENTRY:**
  have hεM : (2 * α_d / Real.log (d : ℝ)) * ((M : ℝ) * h) ≤ 7 := by
    rw [hMh]
    have h1 : (2 * α_d / Real.log (d : ℝ)) * c_max ≤
        (2 * α_d / Real.log (d : ℝ)) * Real.log (1 / q) :=
      mul_le_mul_of_nonneg_left hc_lt_L (by positivity)
    have h2 : (2 * α_d / Real.log (d : ℝ)) * Real.log (1 / q) = 2 * t_target := by
      dsimp [t_target]; rw [hα_eq]; field_simp [hL_pos.ne', hlogd_pos.ne']
    linarith only [h1, h2, ht_target_lt, ht0S_lt]
  refine stage3_renyi_basin_entry_all_d hd hα_pos hα_10000 hq0 hpq_t hh_pos hεM
    (hvS2_valid R₂) ?_ hchain_S2
  intro j hj1 hjM
  dsimp only
  change vS2 R₂ j ≤ 6 * V_amp * Real.exp (-((j : ℝ) * h) / 2) + V_amp * (1 / (100 * Real.exp 7))
  rw [hvS2_eq R₂ j hj1 hjM]
  have hmR2 : mSeq R₂ = m_bot := by
    dsimp [mSeq]; rw [mul_div_cancel₀ _ hR₂_pos.ne', sub_sub_cancel, max_self]
  rw [hmR2]
  have hH_le : cuspH m_bot (β * (κ * ((j : ℝ) * h))) ≤ m_bot := by
    unfold cuspH
    have hκj : κ * ((j : ℝ) * h) ≤ t₀ :=
      le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hjM) hh_pos.le) hκ_pos.le) hκMh
    have hβu : β * (κ * ((j : ℝ) * h)) ≤ 31 / 10 :=
      le_trans (mul_le_mul_of_nonneg_left hκj hβ_pos.le) hβt₀_lt_31.le
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..(β * (κ * ((j : ℝ) * h))), cuspIntegrand m_bot s :=
      intervalIntegral.integral_nonneg (by positivity) fun s hs =>
        (cuspIntegrand_uniform_bounds_allD hmb_pos.le (by linarith)).1 s
          ⟨hs.1, le_trans hs.2 hβu⟩ |>.1
    linarith
  have hmul := mul_le_mul_of_nonneg_left hH_le hVamp_pos.le
  dsimp [m_bot] at hmul ⊢
  linarith only [hmul]

/-! ### GRAND FINALE — Exact All-`d` Two-Sided Bessel-`J₀` Cusp Limit (`d ≥ 2`) -/

/-- **GRAND FINALE — EXACT TWO-SIDED BESSEL-`J₀` CUSP LIMIT FOR ALL `d ≥ 2`:**
Combines `CuspBesselLowerAllD.pCritD_bessel_cusp_lower_bound_all_d` with our uniform 4-stage
matching upper bound `not_estimableD_cusp_matching_asymptotic_all_d` on the unique first positive
zero `j01 ∈ (2.40, 2.41)` of `besselJ0` (positive on `[0, 2.40]`, unique zero on `[0, 2.41]`) and
the unique fold parameter `mStar ∈ (1/2, 4/5)` from `bessel_fold_exists` to prove for EVERY
branching degree `d ≥ 2`, with Lean-verified bracket `2.54 < γ_crit / (ln d / d) < 2.55`:
$$\lim_{q \to 0^+} \left(1 - \frac{1}{d} - p_{\mathrm{crit}}^{(d)}(q)\right)\ln\frac{1}{q}
  \;=\; \frac{j_{0,1}\,\ln d}{2\,d\,\sqrt{m^*(1 - m^*)}}.$$ -/
theorem pCritD_cusp_exact_limit_all_d {d : ℕ} (hd : 2 ≤ d) :
    ∃ j01 ∈ Set.Ioo (240 / 100 : ℝ) (241 / 100),
      besselJ0 j01 = 0 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) (240 / 100), 0 < besselJ0 x) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) (241 / 100), besselJ0 x = 0 → x = j01) ∧
      ∃ mStar ∈ Set.Ioo (1 / 2 : ℝ) (4 / 5),
        cuspH mStar (j01 / (2 * Real.sqrt (mStar * (1 - mStar)))) = 0 ∧
        (∀ m ∈ Set.Icc (1 / 2 : ℝ) (4 / 5),
          cuspH m (j01 / (2 * Real.sqrt (m * (1 - m)))) = 0 → m = mStar) ∧
        let γ_crit : ℝ :=
          (j01 * Real.log (d : ℝ)) / (2 * (d : ℝ) * Real.sqrt (mStar * (1 - mStar)))
        (254 / 100 : ℝ) < γ_crit / (Real.log (d : ℝ) / (d : ℝ)) ∧
        γ_crit / (Real.log (d : ℝ) / (d : ℝ)) < (255 / 100 : ℝ) ∧
        Filter.Tendsto (fun q : ℝ => (1 - 1 / (d : ℝ) - pCritD d q) * Real.log (1 / q))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds γ_crit) := by
  obtain ⟨j01, hj_mem, hj_zero, hj_pos, hj_uniq,
    mStar, hm_mem, hH_zero, hm_uniq, ht0_gt, ht0_lt, hInt_pos⟩ := bessel_fold_exists
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  have hm0 : 0 < mStar := by linarith [hm_mem.1]
  have hm1 : mStar < 1 := by linarith [hm_mem.2]
  have hsq_pos : 0 < Real.sqrt (mStar * (1 - mStar)) :=
    Real.sqrt_pos.mpr (mul_pos hm0 (by linarith only [hm1]))
  have hratio_eq :
      ((j01 * Real.log (d : ℝ)) / (2 * (d : ℝ) * Real.sqrt (mStar * (1 - mStar)))) /
        (Real.log (d : ℝ) / (d : ℝ)) =
      j01 / (2 * Real.sqrt (mStar * (1 - mStar))) := by
    field_simp [hd_pos.ne', hlogd_pos.ne', hsq_pos.ne']
  refine ⟨j01, hj_mem, hj_zero, hj_pos, hj_uniq, mStar, hm_mem, hH_zero, hm_uniq,
    by rw [hratio_eq]; exact ht0_gt,
    by rw [hratio_eq]; exact ht0_lt, ?_⟩
  set t0Star : ℝ := j01 / (2 * Real.sqrt (mStar * (1 - mStar)))
  set γ_crit : ℝ := (j01 * Real.log (d : ℝ)) / (2 * (d : ℝ) * Real.sqrt (mStar * (1 - mStar)))
  have ht0_pos : 0 < t0Star := div_pos (by linarith [hj_mem.1]) (by positivity)
  have hγ_eq : (Real.log (d : ℝ) / (d : ℝ)) * t0Star = γ_crit := by
    dsimp [γ_crit, t0Star]; ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  obtain ⟨q₁, hq₁_pos, hlo⟩ :=
    pCritD_bessel_cusp_lower_bound_all_d hd hm0 hm1 ht0_pos (show 0 < ε / 2 by positivity)
      (le_of_eq hH_zero) hInt_pos
  obtain ⟨q₃, hq₃_pos, hest_lo⟩ :=
    estimableD_bessel_cusp_asymptotic_all_d hd hm0 hm1 ht0_pos (show 0 < ε / 2 by positivity)
      (le_of_eq hH_zero) hInt_pos
  obtain ⟨q₂, hq₂_pos, hhi⟩ :=
    not_estimableD_cusp_matching_asymptotic_all_d hd hj_mem hj_zero hm_mem hH_zero
      (show γ_crit - ε / 2 < γ_crit by linarith)
  set C_lo : ℝ := γ_crit + ε / 2
  have hClo_pos : 0 < C_lo := by
    have : 0 < γ_crit := by rw [← hγ_eq]; positivity
    dsimp [C_lo]; linarith
  set q₀ : ℝ := min q₁ (min q₂ (min q₃ (min (1 / 2) (Real.exp (-(2 * C_lo + 1))))))
  have hq₀_pos : 0 < q₀ :=
    lt_min hq₁_pos (lt_min hq₂_pos (lt_min hq₃_pos (lt_min (by norm_num) (Real.exp_pos _))))
  refine ⟨q₀, hq₀_pos, fun q hq_dist hq_pos => ?_⟩
  have hq_pos' : 0 < q := hq_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hq_pos'] at hq_dist
  have hq_lt1 : q < q₁ := lt_of_lt_of_le hq_dist (min_le_left _ _)
  have hq_lt2 : q < q₂ := lt_of_lt_of_le hq_dist ((min_le_right _ _).trans (min_le_left _ _))
  have hq_lt3 : q < q₃ :=
    lt_of_lt_of_le hq_dist ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hq_half : q < 1 / 2 :=
    lt_of_lt_of_le hq_dist ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hq_exp : q < Real.exp (-(2 * C_lo + 1)) :=
    lt_of_lt_of_le hq_dist ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hL_gt : 2 * C_lo + 1 < Real.log (1 / q) := by
    have h1 : Real.exp (2 * C_lo + 1) < 1 / q := by
      rw [lt_div_iff₀ hq_pos']
      have hmul := mul_lt_mul_of_pos_right hq_exp (Real.exp_pos (2 * C_lo + 1))
      have hexp : Real.exp (-(2 * C_lo + 1)) * Real.exp (2 * C_lo + 1) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linarith
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos (2 * C_lo + 1)) h1
  have hL_pos : 0 < Real.log (1 / q) := by linarith
  have hupper := (hlo q hq_pos' hq_lt1).2
  rw [hγ_eq] at hupper
  have hpCrit_le : pCritD d q ≤ 1 - 1 / (d : ℝ) - (γ_crit - ε / 2) / Real.log (1 / q) := by
    have hmem0 : (0 : ℝ) ∈ {p : ℝ | 0 ≤ p ∧ p ≤ 1 - q ∧ EstimableD d p q} := by
      refine ⟨le_rfl, by linarith, hest_lo q hq_pos' hq_lt3 0 le_rfl ?_⟩
      rw [hγ_eq]
      have h1d : (1 / 2 : ℝ) ≤ 1 - 1 / (d : ℝ) := by
        have : 1 / (d : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hd_pos (by norm_num)]; linarith
        linarith
      have hdiv : C_lo / Real.log (1 / q) ≤ 1 / 2 := by rw [div_le_iff₀ hL_pos]; linarith
      dsimp [C_lo] at hdiv; linarith
    refine csSup_le ⟨0, hmem0⟩ ?_
    rintro p ⟨_, hp_le, hest⟩
    by_contra hgt
    push Not at hgt
    exact hhi q hq_pos' hq_lt2 p (le_of_lt hgt) hp_le hest
  have hlower : γ_crit - ε / 2 ≤ (1 - 1 / (d : ℝ) - pCritD d q) * Real.log (1 / q) :=
    (div_le_iff₀ hL_pos).mp (by linarith)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end CataloguedProofsAllD.CuspUpperBesselAllD
