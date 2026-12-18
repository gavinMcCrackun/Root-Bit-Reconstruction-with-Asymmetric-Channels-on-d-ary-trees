/-
Copyright (c) 2026 Root Bit Estimation Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Root Bit Estimation Contributors
-/
import CurvedPhaseBoundary.CuspUpperBesselAllD.Core

/-!
# Exact All-`d` Bessel-`J₀` Cusp Upper Bound — Part III (Volterra Super-Solution Engine)

This module proves the uniform all-`d` (`d ≥ 2`) three-region Volterra super-solution drift and
single-step Blackwell degradation engine:
1. `region3_pointwise_volterra_drift_all_d`: pointwise Volterra super-solution drift of
   `V(x) = 6 V_amp e^{-x/2} + V_amp h_prof (κ x)` for every `d ≥ 2`, with exact scaling identities
   `(1 - p) * C(d, 2) * V_amp ^ 2 = α_d * V_amp` and `d * (1 - p) * s_p * κ = α_d` (where
   `α_d := d * (1 - p) - 1 > 0`).
2. `edgeInvLLR_bounds_all_d`: elementary rational bounds on `a = edgeInvLLR p q t` across
   Region 1 (`0 ≤ t ≤ 1 / (50 d)`), Region 2 (`1 / (50 d) ≤ t ≤ t₂`), and Region 3
   (`t₂ ≤ t < c_max`), completely uniform in `d ≥ 2`.
3. `unified_volterra_step_margin_all_d`: uniform strict negative hockey-stick margin
   `HS(edgeStep (prodChanD d c), e^{k h}) ≤ HS(c, e^{k h}) - (1 / 8) α_d V_amp c₀ (1 - e^{(k-M)h})`
   across all `0 ≤ k ≤ M`, absorbing both the `O(h)` discretization error and the `O(α_d^2 V_amp)`
   `d`-ary cubic remainder `2 d^3 V(0)^3`.
4. `degrades_volterra_step_of_close_all_d`: turns the uniform margin into a single-step Blackwell
   degradation `Degrades c₂ (edgeStep (prodChanD d c₁))` between close grid profiles.
-/

namespace CataloguedProofsAllD.CuspUpperBesselAllD

open RootBitEstimation CataloguedProofsAllD CataloguedProofsAllD.BlackwellContinuityAllD

/-! ### Elementary Exponential Helpers -/

private lemma integral_mul_exp_neg_half_le_allD {y : ℝ} (hy : 0 ≤ y) :
    (∫ u in (0 : ℝ)..y, u * Real.exp (-u / 2)) ≤ 4 := by
  let F : ℝ → ℝ := fun u => -(2 * u + 4) * Real.exp (-u / 2)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) y, HasDerivAt F (u * Real.exp (-u / 2)) u := by
    intro u _
    have he : HasDerivAt (fun x : ℝ => Real.exp (-x / 2)) (Real.exp (-u / 2) * (-1 / 2)) u := by
      have hlin : HasDerivAt (fun x : ℝ => -x / 2) (-1 / 2) u := by
        have h1 : (fun x : ℝ => -x / 2) = fun x => (-1 / 2 : ℝ) * x := funext fun x => by ring
        rw [h1]; exact ((hasDerivAt_id' u).const_mul (-1 / 2 : ℝ)).congr_deriv (by ring)
      exact hlin.exp
    have hp : HasDerivAt (fun x : ℝ => -(2 * x + 4)) (-2) u :=
      ((((hasDerivAt_id' u).const_mul (2 : ℝ)).add_const 4).neg).congr_deriv (by ring)
    exact (hp.mul he).congr_deriv (by ring)
  have hcont : Continuous (fun u : ℝ => u * Real.exp (-u / 2)) :=
    continuous_id.mul (Real.continuous_exp.comp (continuous_id.neg.div_const 2))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 y)]
  dsimp [F]; rw [neg_zero, zero_div, Real.exp_zero]
  have hnn : 0 ≤ (2 * y + 4) * Real.exp (-y / 2) := by positivity
  linarith

private lemma integral_exp_neg_sub_half_le_allD {y : ℝ} (_hy : 0 ≤ y) :
    (∫ u in (0 : ℝ)..y, Real.exp (-(y - u) / 2)) ≤ 2 := by
  let F : ℝ → ℝ := fun u => 2 * Real.exp (-(y - u) / 2)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) y, HasDerivAt F (Real.exp (-(y - u) / 2)) u := by
    intro u _
    have hlin : HasDerivAt (fun x : ℝ => -(y - x) / 2) (1 / 2) u := by
      have h1 : (fun x : ℝ => -(y - x) / 2) = fun x => (1 / 2 : ℝ) * x + (-y / 2) :=
        funext fun x => by ring
      rw [h1]; exact (((hasDerivAt_id' u).const_mul (1 / 2 : ℝ)).add_const _).congr_deriv (by ring)
    exact (hlin.exp.const_mul (2 : ℝ)).congr_deriv (by ring)
  have hcont : Continuous (fun u : ℝ => Real.exp (-(y - u) / 2)) :=
    Real.continuous_exp.comp (((continuous_const.sub continuous_id).neg).div_const 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 y)]
  dsimp [F]; rw [sub_self, neg_zero, zero_div, Real.exp_zero]
  linarith [Real.exp_pos (-(y - 0) / 2)]

/-! ### Region 3 Pointwise Volterra Super-Solution Drift (All `d ≥ 2`) -/

set_option maxHeartbeats 800000 in
-- Multi-piece continuous Volterra drift decomposition (core, bulk, cross terms) for all d ≥ 2.
/-- **All-`d` Region 3 Pointwise Volterra Super-Solution Drift (`d ≥ 2`):**
For ANY smooth non-increasing profile `h_prof` on `[0, t₀]` with Volterra defect `≤ -η_V < 0`,
and `V(x) = 6 * V_amp * exp (-x / 2) + V_amp * h_prof (κ * x)` with
`α_d = d * (1 - p) - 1`, `V_amp = 2 * α_d / (d * (d - 1) * (1 - p))`,
`κ = α_d / (d * (1 - p) * s_p)`:
on every `x ≥ t₂` with `x + s_eff ≤ c_max` (`κ * c_max ≤ t₀`),
`(1 - p) * contConvTailD d V V' (x + s_eff) - V x ≤ -(1 / 4) * α_d * V_amp * η_V`! -/
lemma region3_pointwise_volterra_drift_all_d {d : ℕ} (hd : 2 ≤ d)
    {h_prof h_prof' : ℝ → ℝ} {t₀ M1 M2 η_V : ℝ}
    (ht₀ : 0 < t₀) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (_hη : 0 < η_V)
    (hh_cont : Continuous h_prof) (hh'_cont : Continuous h_prof')
    (hh_deriv : ∀ u, HasDerivAt h_prof (h_prof' u) u)
    (hh_bds : ∀ u ∈ Set.Icc (0 : ℝ) t₀, 0 ≤ h_prof u ∧ h_prof u ≤ 2)
    (hh'_bds : ∀ u ∈ Set.Icc (0 : ℝ) t₀, -M1 ≤ h_prof' u ∧ h_prof' u ≤ 0)
    (hh'_lip : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) t₀ → b ∈ Set.Icc (0 : ℝ) t₀ →
      |h_prof' b - h_prof' a| ≤ M2 * |b - a|)
    (hvol : ∀ u ∈ Set.Icc (0 : ℝ) t₀,
      h_prof' u + h_prof u -
        (h_prof 0 * h_prof u + ∫ s in (0 : ℝ)..u, h_prof' s * h_prof (u - s)) ≤ -η_V)
    {p s_eff t₂ c_max : ℝ}
    (hα_pos : 0 < (d : ℝ) * (1 - p) - 1)
    (hα_le : (d : ℝ) * (1 - p) - 1 ≤ 1 / 1000)
    (ht₂_ge : 10 ≤ t₂) (_hc_pos : 0 < c_max)
    (hs_eff_lo : 1 / 2 ≤ s_eff) (hs_eff_le : s_eff ≤ Real.log (1 / (1 - p)))
    (hs_eff_gap : Real.log (1 / (1 - p)) - s_eff ≤ 4 * Real.exp (-t₂))
    (hκ_cmax : (((d : ℝ) * (1 - p) - 1) /
      ((d : ℝ) * (1 - p) * Real.log (1 / (1 - p)))) * c_max ≤ t₀)
    (ht₂_core : 72 * Real.exp (-t₂ / 4) ≤ η_V / 4)
    (ht₂_shift : 8 * M1 * Real.exp (-t₂) ≤ η_V / 4)
    (hα_vol : ((d : ℝ) * (1 - p) - 1) * (100 * M1 + 4 * M2 * (1 + t₀)) ≤ η_V / 4)
    {x : ℝ} (hx_lo : t₂ ≤ x) (hxy_hi : x + s_eff ≤ c_max) :
    let α_d : ℝ := (d : ℝ) * (1 - p) - 1
    let s_p : ℝ := Real.log (1 / (1 - p))
    let V_amp : ℝ := 2 * α_d / ((d : ℝ) * ((d : ℝ) - 1) * (1 - p))
    let κ : ℝ := α_d / ((d : ℝ) * (1 - p) * s_p)
    let V : ℝ → ℝ := fun z => 6 * V_amp * Real.exp (-z / 2) + V_amp * h_prof (κ * z)
    let V' : ℝ → ℝ := fun z => -3 * V_amp * Real.exp (-z / 2) + V_amp * κ * h_prof' (κ * z)
    (1 - p) * contConvTailD d V V' (x + s_eff) - V x ≤ -(1 / 4 : ℝ) * α_d * V_amp * η_V := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  set α_d : ℝ := (d : ℝ) * (1 - p) - 1
  set s_p : ℝ := Real.log (1 / (1 - p))
  set C2 : ℝ := (d : ℝ) * ((d : ℝ) - 1) / 2
  have hC2_pos : 0 < C2 := by dsimp [C2]; positivity
  have hd1mp_pos : 0 < (d : ℝ) * (1 - p) := by linarith
  have h1mp_pos : 0 < 1 - p := by nlinarith only [hd_pos, hd1mp_pos]
  have hp_lo : 49 / 100 ≤ p := by nlinarith only [hd_ge2, hα_le]
  have hp_lt1 : p < 1 := by linarith
  have hsp_ge : (3 / 5 : ℝ) ≤ s_p := log_inv_one_sub_ge_three_fifths_allD hp_lo hp_lt1
  have hsp_pos : 0 < s_p := by linarith
  set V_amp : ℝ := 2 * α_d / ((d : ℝ) * ((d : ℝ) - 1) * (1 - p))
  set κ : ℝ := α_d / ((d : ℝ) * (1 - p) * s_p)
  have hVamp_pos : 0 < V_amp := by dsimp [V_amp]; positivity
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  -- Exact all-`d` scaling identities:
  have h1mp_C2_Vamp : (1 - p) * C2 * V_amp = α_d := by
    dsimp [C2, V_amp]; field_simp [hd_pos.ne', hdm1_pos.ne', h1mp_pos.ne']
  have h1mp_C2_V2 : (1 - p) * C2 * V_amp ^ 2 = α_d * V_amp := by
    rw [sq, ← mul_assoc, h1mp_C2_Vamp]
  have hd_sp_κ : (d : ℝ) * (1 - p) * s_p * κ = α_d := by
    dsimp [κ]; field_simp [hd1mp_pos.ne', hsp_pos.ne']
  have hκ_sp_le : κ * s_p ≤ α_d := by
    have h1 : (d : ℝ) * (1 - p) * (κ * s_p) = α_d := by linarith only [hd_sp_κ]
    nlinarith only [h1, hα_pos, hκ_pos, hsp_pos]
  have hκ_seff_le : κ * s_eff ≤ α_d :=
    (mul_le_mul_of_nonneg_left hs_eff_le hκ_pos.le).trans hκ_sp_le
  have hκ_le : κ ≤ 2 * α_d := by
    dsimp [κ]; rw [div_le_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ 2 * ((d : ℝ) * (1 - p) * s_p) := by nlinarith only [hα_pos, hsp_ge]
    nlinarith only [h1, hα_pos]
  let Vc : ℝ → ℝ := fun z => 6 * V_amp * Real.exp (-z / 2)
  let Vc' : ℝ → ℝ := fun z => -3 * V_amp * Real.exp (-z / 2)
  let Vb : ℝ → ℝ := fun z => V_amp * h_prof (κ * z)
  let Vb' : ℝ → ℝ := fun z => V_amp * κ * h_prof' (κ * z)
  let V : ℝ → ℝ := fun z => Vc z + Vb z
  let V' : ℝ → ℝ := fun z => Vc' z + Vb' z
  set y : ℝ := x + s_eff
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by dsimp [y]; linarith
  have hκx_mem : κ * x ∈ Set.Icc (0 : ℝ) t₀ :=
    ⟨by positivity, le_trans (mul_le_mul_of_nonneg_left
      (by linarith only [hxy_hi, hs_eff_lo]) hκ_pos.le) hκ_cmax⟩
  have hκy_mem : κ * y ∈ Set.Icc (0 : ℝ) t₀ :=
    ⟨by positivity, le_trans (mul_le_mul_of_nonneg_left hxy_hi hκ_pos.le) hκ_cmax⟩
  have hcVc : Continuous Vc :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.div_const 2))
  have hcVc' : Continuous Vc' :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.div_const 2))
  have hcVb : Continuous Vb :=
    continuous_const.mul (hh_cont.comp (continuous_const.mul continuous_id))
  have hcVb' : Continuous Vb' :=
    continuous_const.mul (hh'_cont.comp (continuous_const.mul continuous_id))
  -- Split `∫_0^y V(y - u) (-V' u) du` into 4 pieces:
  have hI_split : (∫ u in (0 : ℝ)..y, V (y - u) * (-V' u)) =
      (∫ u in (0 : ℝ)..y, Vc (y - u) * (-Vc' u)) +
      (∫ u in (0 : ℝ)..y, Vb (y - u) * (-Vc' u)) +
      (∫ u in (0 : ℝ)..y, Vc (y - u) * (-Vb' u)) +
      (∫ u in (0 : ℝ)..y, Vb (y - u) * (-Vb' u)) := by
    have h1 : Continuous (fun u => Vc (y - u) * (-Vc' u)) :=
      (hcVc.comp (continuous_const.sub continuous_id)).mul hcVc'.neg
    have h2 : Continuous (fun u => Vb (y - u) * (-Vc' u)) :=
      (hcVb.comp (continuous_const.sub continuous_id)).mul hcVc'.neg
    have h3 : Continuous (fun u => Vc (y - u) * (-Vb' u)) :=
      (hcVc.comp (continuous_const.sub continuous_id)).mul hcVb'.neg
    have h4 : Continuous (fun u => Vb (y - u) * (-Vb' u)) :=
      (hcVb.comp (continuous_const.sub continuous_id)).mul hcVb'.neg
    have h12 : Continuous (fun u =>
        Vc (y - u) * (-Vc' u) + Vb (y - u) * (-Vc' u)) := h1.add h2
    have h123 : Continuous (fun u =>
        (Vc (y - u) * (-Vc' u) + Vb (y - u) * (-Vc' u)) + Vc (y - u) * (-Vb' u)) := h12.add h3
    have hcg : (∫ u in (0 : ℝ)..y, V (y - u) * (-V' u)) =
        ∫ u in (0 : ℝ)..y,
          (((Vc (y - u) * (-Vc' u) + Vb (y - u) * (-Vc' u)) + Vc (y - u) * (-Vb' u)) +
            Vb (y - u) * (-Vb' u)) :=
      intervalIntegral.integral_congr fun u _ => by dsimp [V, V']; ring
    rw [hcg,
      intervalIntegral.integral_add (h123.intervalIntegrable 0 y) (h4.intervalIntegrable 0 y),
      intervalIntegral.integral_add (h12.intervalIntegrable 0 y) (h3.intervalIntegrable 0 y),
      intervalIntegral.integral_add (h1.intervalIntegrable 0 y) (h2.intervalIntegrable 0 y)]
  -- Piece 1: Core linear decay `d * (1 - p) * Vc y - Vc x ≤ 0` (uniform for ALL `d ≥ 2`!).
  have hcore_lin : (d : ℝ) * (1 - p) * Vc y - Vc x ≤ 0 := by
    dsimp [Vc, y]
    have hsp : Real.exp (-(x + s_eff) / 2) = Real.exp (-x / 2) * Real.exp (-s_eff / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsp]
    have he14 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
    have he_se : Real.exp (-s_eff / 2) ≤ 4 / 5 := by
      have h1 : Real.exp (1 / 4 : ℝ) ≤ Real.exp (s_eff / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      have hprod : Real.exp (-s_eff / 2) * Real.exp (s_eff / 2) = 1 := by
        rw [← Real.exp_add, show -s_eff / 2 + s_eff / 2 = 0 by ring, Real.exp_zero]
      nlinarith only [he14, h1, hprod, Real.exp_pos (-s_eff / 2)]
    have hfac : (d : ℝ) * (1 - p) * Real.exp (-s_eff / 2) ≤ 1 := by
      nlinarith only [hα_le, he_se, hd1mp_pos, Real.exp_pos (-s_eff / 2)]
    have hnn : 0 ≤ 6 * V_amp * Real.exp (-x / 2) := by positivity
    nlinarith only [hfac, hnn]
  -- Piece 2: Core × Core `∫_0^y Vc(y-u)(-Vc' u) ≤ 72 * V_amp^2 * exp (-t₂ / 4)`.
  have hcore_core : (∫ u in (0 : ℝ)..y, Vc (y - u) * (-Vc' u)) ≤
      72 * V_amp ^ 2 * Real.exp (-t₂ / 4) := by
    have hcg : (∫ u in (0 : ℝ)..y, Vc (y - u) * (-Vc' u)) =
        ∫ _ in (0 : ℝ)..y, 18 * V_amp ^ 2 * Real.exp (-y / 2) :=
      intervalIntegral.integral_congr fun u _ => by
        dsimp [Vc, Vc']
        have hexp : Real.exp (-(y - u) / 2) * Real.exp (-u / 2) = Real.exp (-y / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        calc 6 * V_amp * Real.exp (-(y - u) / 2) * -(-3 * V_amp * Real.exp (-u / 2))
            = 18 * V_amp ^ 2 * (Real.exp (-(y - u) / 2) * Real.exp (-u / 2)) := by ring
          _ = 18 * V_amp ^ 2 * Real.exp (-y / 2) := by rw [hexp]
    rw [hcg, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hsplit_e : Real.exp (-y / 2) = Real.exp (-y / 4) * Real.exp (-y / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    have hy_e4 : y * Real.exp (-y / 4) ≤ 4 := by
      have h1 : y / 4 ≤ Real.exp (y / 4) := by linarith [Real.add_one_le_exp (y / 4)]
      have hprod : Real.exp (-y / 4) * Real.exp (y / 4) = 1 := by
        rw [← Real.exp_add, show -y / 4 + y / 4 = 0 by ring, Real.exp_zero]
      nlinarith only [h1, hprod, Real.exp_pos (-y / 4)]
    have he_t2 : Real.exp (-y / 4) ≤ Real.exp (-t₂ / 4) :=
      Real.exp_le_exp.mpr (by dsimp [y]; linarith)
    rw [hsplit_e]
    have h1 : y * (Real.exp (-y / 4) * Real.exp (-y / 4)) ≤ 4 * Real.exp (-t₂ / 4) := by
      have ha := mul_le_mul hy_e4 he_t2 (Real.exp_pos _).le (by norm_num)
      linarith only [ha, show (y * Real.exp (-y / 4)) * Real.exp (-y / 4) =
        y * (Real.exp (-y / 4) * Real.exp (-y / 4)) by ring]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 18 * V_amp ^ 2 by positivity)
    linarith only [h2,
      show y * (18 * V_amp ^ 2 * (Real.exp (-y / 4) * Real.exp (-y / 4))) =
        18 * V_amp ^ 2 * (y * (Real.exp (-y / 4) * Real.exp (-y / 4))) by ring,
      show 18 * V_amp ^ 2 * (4 * Real.exp (-t₂ / 4)) = 72 * V_amp ^ 2 * Real.exp (-t₂ / 4) by ring]
  -- Piece 3a: `∫_0^y Vb(y-u)(-Vc' u) - Vc 0 * Vb y ≤ 12 * κ * M1 * V_amp^2`.
  have hbc1 : (∫ u in (0 : ℝ)..y, Vb (y - u) * (-Vc' u)) - Vc 0 * Vb y ≤
      12 * κ * M1 * V_amp ^ 2 := by
    have hVc_int : (∫ u in (0 : ℝ)..y, (-Vc' u)) = Vc 0 - Vc y := by
      have hd' : ∀ u ∈ Set.uIcc (0 : ℝ) y, HasDerivAt (fun z => -Vc z) (-Vc' u) u := fun u _ => by
        dsimp [Vc, Vc']
        have hlin : HasDerivAt (fun z : ℝ => -z / 2) (-1 / 2) u := by
          have : (fun z : ℝ => -z / 2) = fun z => (-1 / 2 : ℝ) * z := funext fun z => by ring
          rw [this]; exact ((hasDerivAt_id' u).const_mul (-1 / 2 : ℝ)).congr_deriv (by ring)
        exact ((hlin.exp.const_mul (6 * V_amp)).neg).congr_deriv (by ring)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd'
        (hcVc'.neg.intervalIntegrable 0 y)
      linarith
    have hsub : (∫ u in (0 : ℝ)..y, Vb (y - u) * (-Vc' u)) - Vc 0 * Vb y =
        (∫ u in (0 : ℝ)..y, (Vb (y - u) - Vb y) * (-Vc' u)) - Vc y * Vb y := by
      have h1 : (∫ u in (0 : ℝ)..y, (Vb (y - u) - Vb y) * (-Vc' u)) =
          (∫ u in (0 : ℝ)..y, Vb (y - u) * (-Vc' u)) -
            Vb y * ∫ u in (0 : ℝ)..y, (-Vc' u) := by
        have hrew : (∫ u in (0 : ℝ)..y, (Vb (y - u) - Vb y) * (-Vc' u)) =
            ∫ u in (0 : ℝ)..y, (Vb (y - u) * (-Vc' u) - Vb y * (-Vc' u)) :=
          intervalIntegral.integral_congr fun u _ => by ring
        have hfa : Continuous (fun u => Vb (y - u) * (-Vc' u)) :=
          (hcVb.comp (continuous_const.sub continuous_id)).mul hcVc'.neg
        have hfb : Continuous (fun u => Vb y * (-Vc' u)) := continuous_const.mul hcVc'.neg
        rw [hrew, intervalIntegral.integral_sub (hfa.intervalIntegrable 0 y)
          (hfb.intervalIntegrable 0 y), intervalIntegral.integral_const_mul]
      rw [h1, hVc_int]; ring
    rw [hsub]
    have hVcVb_nn : 0 ≤ Vc y * Vb y := by
      have h1 : 0 ≤ Vc y := by dsimp [Vc]; positivity
      have h2 : 0 ≤ Vb y := mul_nonneg hVamp_pos.le (hh_bds (κ * y) hκy_mem).1
      exact mul_nonneg h1 h2
    have hVb_lip : ∀ u ∈ Set.Icc (0 : ℝ) y, Vb (y - u) - Vb y ≤ V_amp * κ * M1 * u := by
      intro u hu
      have hftc : h_prof (κ * y) - h_prof (κ * (y - u)) =
          ∫ s in (κ * (y - u))..(κ * y), h_prof' s :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hh_deriv s)
          (hh'_cont.intervalIntegrable _ _)).symm
      have hlo : (∫ _ in (κ * (y - u))..(κ * y), (-M1)) ≤
          ∫ s in (κ * (y - u))..(κ * y), h_prof' s :=
        intervalIntegral.integral_mono_on (by nlinarith [hu.1, hκ_pos])
          intervalIntegrable_const (hh'_cont.intervalIntegrable _ _) fun s hs =>
            (hh'_bds s ⟨le_trans (mul_nonneg hκ_pos.le (by linarith [hu.2])) hs.1,
              le_trans hs.2 hκy_mem.2⟩).1
      rw [intervalIntegral.integral_const, smul_eq_mul] at hlo
      have hdiff : h_prof (κ * (y - u)) - h_prof (κ * y) ≤ M1 * (κ * u) := by
        linarith [show (κ * y - κ * (y - u)) * (-M1) = -(M1 * (κ * u)) by ring]
      have hmul := mul_le_mul_of_nonneg_left hdiff hVamp_pos.le
      dsimp [Vb]; linarith
    have hint_le : (∫ u in (0 : ℝ)..y, (Vb (y - u) - Vb y) * (-Vc' u)) ≤
        (3 * κ * M1 * V_amp ^ 2) * ∫ u in (0 : ℝ)..y, u * Real.exp (-u / 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hy0
        ((((hcVb.comp (continuous_const.sub continuous_id)).sub continuous_const).mul
          hcVc'.neg).intervalIntegrable 0 y)
        ((continuous_const.mul (continuous_id.mul
          (Real.continuous_exp.comp (continuous_id.neg.div_const 2)))).intervalIntegrable 0 y)
        fun u hu => ?_
      have hnn : 0 ≤ -Vc' u := by
        dsimp [Vc']
        rw [show -(-3 * V_amp * Real.exp (-u / 2)) = 3 * V_amp * Real.exp (-u / 2) by ring]
        positivity
      have h1 := mul_le_mul_of_nonneg_right (hVb_lip u hu) hnn
      dsimp [Vc'] at h1 ⊢
      linarith [show V_amp * κ * M1 * u * -(-3 * V_amp * Real.exp (-u / 2)) =
        3 * κ * M1 * V_amp ^ 2 * (u * Real.exp (-u / 2)) by ring]
    have h4 := integral_mul_exp_neg_half_le_allD hy0
    have hmul := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 3 * κ * M1 * V_amp ^ 2 by positivity)
    linarith
  -- Piece 3b: `∫_0^y Vc(y-u)(-Vb' u) ≤ 12 * κ * M1 * V_amp^2`.
  have hbc2 : (∫ u in (0 : ℝ)..y, Vc (y - u) * (-Vb' u)) ≤ 12 * κ * M1 * V_amp ^ 2 := by
    have hint_le : (∫ u in (0 : ℝ)..y, Vc (y - u) * (-Vb' u)) ≤
        (6 * κ * M1 * V_amp ^ 2) * ∫ u in (0 : ℝ)..y, Real.exp (-(y - u) / 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hy0
        (((hcVc.comp (continuous_const.sub continuous_id)).mul hcVb'.neg).intervalIntegrable 0 y)
        ((continuous_const.mul (Real.continuous_exp.comp
          (((continuous_const.sub continuous_id).neg).div_const 2))).intervalIntegrable 0 y)
        fun u hu => ?_
      have hku : κ * u ∈ Set.Icc (0 : ℝ) t₀ :=
        ⟨mul_nonneg hκ_pos.le hu.1, le_trans (mul_le_mul_of_nonneg_left hu.2 hκ_pos.le) hκy_mem.2⟩
      have hder_le : -Vb' u ≤ V_amp * κ * M1 := by
        dsimp [Vb']; have h1 := (hh'_bds (κ * u) hku).1
        have h3 := mul_le_mul_of_nonneg_left (show -h_prof' (κ * u) ≤ M1 by linarith)
          (show 0 ≤ V_amp * κ by positivity)
        linarith
      have h1 := mul_le_mul_of_nonneg_left hder_le (show 0 ≤ Vc (y - u) by dsimp [Vc]; positivity)
      dsimp [Vc] at h1 ⊢
      linarith [show 6 * V_amp * Real.exp (-(y - u) / 2) * (V_amp * κ * M1) =
        6 * κ * M1 * V_amp ^ 2 * Real.exp (-(y - u) / 2) by ring]
    have h2 := integral_exp_neg_sub_half_le_allD hy0
    have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 6 * κ * M1 * V_amp ^ 2 by positivity)
    linarith
  -- Piece 4: Bulk × Bulk change of variable + shift + Taylor bound.
  have hbb_cov : (∫ u in (0 : ℝ)..y, Vb (y - u) * (-Vb' u)) =
      V_amp ^ 2 * ∫ w in (0 : ℝ)..(κ * y), (-h_prof' w) * h_prof (κ * y - w) := by
    let g : ℝ → ℝ := fun w => (-h_prof' w) * h_prof (κ * y - w)
    have hg_cont : Continuous g :=
      hh'_cont.neg.mul (hh_cont.comp (continuous_const.sub continuous_id))
    let F : ℝ → ℝ := fun z => ∫ w in (0 : ℝ)..z, g w
    have hF_deriv : ∀ z, HasDerivAt F (g z) z := fun z =>
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 z)
        (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
    have hcomp : ∀ u ∈ Set.uIcc (0 : ℝ) y,
        HasDerivAt (fun z => V_amp ^ 2 * F (κ * z)) (Vb (y - u) * (-Vb' u)) u := by
      intro u _
      have hlin : HasDerivAt (fun z : ℝ => κ * z) κ u :=
        ((hasDerivAt_id' u).const_mul κ).congr_deriv (by ring)
      refine (((hF_deriv (κ * u)).comp u hlin).const_mul (V_amp ^ 2)).congr_deriv ?_
      dsimp [g, Vb, Vb']; rw [show κ * y - κ * u = κ * (y - u) by ring]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp
      (((hcVb.comp (continuous_const.sub continuous_id)).mul hcVb'.neg).intervalIntegrable 0 y)
    rw [hftc]; dsimp [F]; rw [mul_zero, intervalIntegral.integral_same, mul_zero, sub_zero]
  let convD : ℝ → ℝ := fun z =>
    h_prof 0 * h_prof z + ∫ w in (0 : ℝ)..z, h_prof' w * h_prof (z - w)
  have hconvD_shift : convD (κ * x) - convD (κ * y) ≤ (4 * M1 + M2 * t₀) * (κ * s_eff) := by
    have hκxy : κ * x ≤ κ * y :=
      mul_le_mul_of_nonneg_left (by dsimp [y]; linarith only [hs_eff_lo]) hκ_pos.le
    have h1 : h_prof 0 * h_prof (κ * x) - h_prof 0 * h_prof (κ * y) ≤ 2 * M1 * (κ * s_eff) := by
      have hftc : h_prof (κ * y) - h_prof (κ * x) = ∫ s in (κ * x)..(κ * y), h_prof' s :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hh_deriv s)
          (hh'_cont.intervalIntegrable _ _)).symm
      have hlo : (∫ _ in (κ * x)..(κ * y), (-M1)) ≤ ∫ s in (κ * x)..(κ * y), h_prof' s :=
        intervalIntegral.integral_mono_on hκxy intervalIntegrable_const
          (hh'_cont.intervalIntegrable _ _) fun s hs =>
            (hh'_bds s ⟨le_trans hκx_mem.1 hs.1, le_trans hs.2 hκy_mem.2⟩).1
      rw [intervalIntegral.integral_const, smul_eq_mul] at hlo
      have hdiff : h_prof (κ * x) - h_prof (κ * y) ≤ M1 * (κ * s_eff) := by
        dsimp [y] at hlo hftc
        linarith [show (κ * (x + s_eff) - κ * x) * (-M1) = -(M1 * (κ * s_eff)) by ring]
      have h0 := hh_bds 0 ⟨le_rfl, ht₀.le⟩
      have ha := mul_le_mul_of_nonneg_left hdiff h0.1
      have hb := mul_le_mul_of_nonneg_right h0.2 (show 0 ≤ M1 * (κ * s_eff) by positivity)
      linarith only [ha, hb]
    have h2 : (∫ w in (0 : ℝ)..(κ * x), h_prof' w * h_prof (κ * x - w)) -
        (∫ w in (0 : ℝ)..(κ * y), h_prof' w * h_prof (κ * y - w)) ≤
        (2 * M1 + M2 * t₀) * (κ * s_eff) := by
      have hcy : Continuous (fun w => h_prof' w * h_prof (κ * y - w)) :=
        hh'_cont.mul (hh_cont.comp (continuous_const.sub continuous_id))
      have hcx : Continuous (fun w => h_prof' w * h_prof (κ * x - w)) :=
        hh'_cont.mul (hh_cont.comp (continuous_const.sub continuous_id))
      have hsp : (∫ w in (0 : ℝ)..(κ * y), h_prof' w * h_prof (κ * y - w)) =
          (∫ w in (0 : ℝ)..(κ * x), h_prof' w * h_prof (κ * y - w)) +
          (∫ w in (κ * x)..(κ * y), h_prof' w * h_prof (κ * y - w)) :=
        (intervalIntegral.integral_add_adjacent_intervals (hcy.intervalIntegrable 0 (κ * x))
          (hcy.intervalIntegrable (κ * x) (κ * y))).symm
      have htail_ge : -(2 * M1 * (κ * s_eff)) ≤
          ∫ w in (κ * x)..(κ * y), h_prof' w * h_prof (κ * y - w) := by
        have hlo : (∫ _ in (κ * x)..(κ * y), (-(2 * M1))) ≤
            ∫ w in (κ * x)..(κ * y), h_prof' w * h_prof (κ * y - w) :=
          intervalIntegral.integral_mono_on hκxy intervalIntegrable_const
            (hcy.intervalIntegrable (κ * x) (κ * y)) fun w hw => by
              have hwI : w ∈ Set.Icc (0 : ℝ) t₀ :=
                ⟨le_trans hκx_mem.1 hw.1, le_trans hw.2 hκy_mem.2⟩
              have hdiffI : κ * y - w ∈ Set.Icc (0 : ℝ) t₀ :=
                ⟨by linarith [hw.2], by linarith [hw.1, hκy_mem.2, hκx_mem.1]⟩
              nlinarith only [(hh'_bds w hwI).1, (hh'_bds w hwI).2, (hh_bds _ hdiffI).1,
                (hh_bds _ hdiffI).2]
        rw [intervalIntegral.integral_const, smul_eq_mul] at hlo
        dsimp [y] at hlo
        linarith [show (κ * (x + s_eff) - κ * x) * (-(2 * M1)) = -(2 * M1 * (κ * s_eff)) by ring]
      have hmain_np : (∫ w in (0 : ℝ)..(κ * x), h_prof' w * h_prof (κ * x - w)) -
          (∫ w in (0 : ℝ)..(κ * x), h_prof' w * h_prof (κ * y - w)) ≤ 0 := by
        rw [← intervalIntegral.integral_sub (hcx.intervalIntegrable 0 (κ * x))
          (hcy.intervalIntegrable 0 (κ * x))]
        have hle0 : (∫ w in (0 : ℝ)..(κ * x), (h_prof' w * h_prof (κ * x - w) -
              h_prof' w * h_prof (κ * y - w))) ≤ ∫ _ in (0 : ℝ)..(κ * x), (0 : ℝ) :=
          intervalIntegral.integral_mono_on hκx_mem.1 ((hcx.sub hcy).intervalIntegrable 0 (κ * x))
            intervalIntegrable_const fun w hw => by
              have hwI : w ∈ Set.Icc (0 : ℝ) t₀ := ⟨hw.1, le_trans hw.2 hκx_mem.2⟩
              have hanti : h_prof (κ * y - w) ≤ h_prof (κ * x - w) := by
                have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := κ * x - w)
                  (b := κ * y - w) (fun s _ => hh_deriv s) (hh'_cont.intervalIntegrable _ _)
                have hnp : (∫ s in (κ * x - w)..(κ * y - w), h_prof' s) ≤
                    ∫ _ in (κ * x - w)..(κ * y - w), (0 : ℝ) :=
                  intervalIntegral.integral_mono_on (by linarith only [hκxy])
                    (hh'_cont.intervalIntegrable _ _) intervalIntegrable_const fun s hs =>
                      (hh'_bds s ⟨by linarith [hw.2, hs.1], by linarith [hw.1, hs.2, hκy_mem.2]⟩).2
                rw [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at hnp
                linarith
              nlinarith only [hanti, (hh'_bds w hwI).2]
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at hle0; exact hle0
      have hM2_nn : 0 ≤ M2 * t₀ * (κ * s_eff) := by positivity
      linarith
    dsimp [convD]; linarith
  have htaylor : h_prof (κ * y) - h_prof (κ * x) ≤
      κ * s_eff * h_prof' (κ * x) + M2 * (κ * s_eff) ^ 2 := by
    have hκxy : κ * x ≤ κ * y :=
      mul_le_mul_of_nonneg_left (by dsimp [y]; linarith only [hs_eff_lo]) hκ_pos.le
    have hftc : h_prof (κ * y) - h_prof (κ * x) = ∫ s in (κ * x)..(κ * y), h_prof' s :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hh_deriv s)
        (hh'_cont.intervalIntegrable _ _)).symm
    rw [hftc]
    have hle : (∫ s in (κ * x)..(κ * y), h_prof' s) ≤
        ∫ _ in (κ * x)..(κ * y), (h_prof' (κ * x) + M2 * (κ * s_eff)) :=
      intervalIntegral.integral_mono_on hκxy (hh'_cont.intervalIntegrable _ _)
        intervalIntegrable_const fun s hs => by
          have hsI : s ∈ Set.Icc (0 : ℝ) t₀ := ⟨le_trans hκx_mem.1 hs.1, le_trans hs.2 hκy_mem.2⟩
          have hlip := hh'_lip (κ * x) s hκx_mem hsI
          have hdist : |s - κ * x| ≤ κ * s_eff := by
            rw [abs_of_nonneg (by linarith [hs.1])]; dsimp [y] at hs; linarith [hs.2]
          have habs := (abs_le.mp hlip).2
          have hmul := mul_le_mul_of_nonneg_left hdist hM2
          linarith only [habs, hmul]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    dsimp [y] at hle
    linarith [show (κ * (x + s_eff) - κ * x) * (h_prof' (κ * x) + M2 * (κ * s_eff)) =
      κ * s_eff * h_prof' (κ * x) + M2 * (κ * s_eff) ^ 2 by ring]
  -- Assemble all pieces of `(1 - p) * contConvTailD d V V' y - V x`:
  have hmain_comb : (1 - p) * contConvTailD d V V' y - V x ≤
      α_d * V_amp * (h_prof' (κ * x) + h_prof (κ * x) - convD (κ * x)) +
      α_d * V_amp * (72 * Real.exp (-t₂ / 4)) +
      α_d * V_amp * (8 * M1 * Real.exp (-t₂)) +
      α_d * V_amp * (α_d * (100 * M1 + 4 * M2 * (1 + t₀))) := by
    unfold contConvTailD
    change (1 - p) * (((d : ℝ) - C2 * V 0) * V y +
        C2 * ∫ u in (0 : ℝ)..y, V (y - u) * (-V' u)) - (Vc x + Vb x) ≤ _
    rw [hI_split, hbb_cov]
    have hVc0 : Vc 0 = 6 * V_amp := by dsimp [Vc]; simp
    have hVb0 : Vb 0 = V_amp * h_prof 0 := by dsimp [Vb]; simp
    have hV0_Vc : 0 ≤ (Vc 0 + Vb 0) * Vc y := by
      have : 0 ≤ Vc 0 := by rw [hVc0]; positivity
      have : 0 ≤ Vb 0 := by rw [hVb0]; exact mul_nonneg hVamp_pos.le (hh_bds 0 ⟨le_rfl, ht₀.le⟩).1
      have : 0 ≤ Vc y := by dsimp [Vc]; positivity
      positivity
    have hbb_eq : -Vb 0 * Vb y + V_amp ^ 2 * ∫ w in (0 : ℝ)..(κ * y),
        (-h_prof' w) * h_prof (κ * y - w) = -(V_amp ^ 2 * convD (κ * y)) := by
      dsimp [convD, Vb]; rw [mul_zero]
      have hneg : (∫ w in (0 : ℝ)..(κ * y), (-h_prof' w) * h_prof (κ * y - w)) =
          -(∫ w in (0 : ℝ)..(κ * y), h_prof' w * h_prof (κ * y - w)) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun w _ => by ring
      rw [hneg]; ring
    have hraw : (1 - p) * (((d : ℝ) - C2 * V 0) * V y +
          C2 * ((∫ u in (0 : ℝ)..y, Vc (y - u) * (-Vc' u)) +
            (∫ u in (0 : ℝ)..y, Vb (y - u) * (-Vc' u)) +
            (∫ u in (0 : ℝ)..y, Vc (y - u) * (-Vb' u)) +
            V_amp ^ 2 * ∫ w in (0 : ℝ)..(κ * y), (-h_prof' w) * h_prof (κ * y - w))) -
          (Vc x + Vb x) ≤
        ((d : ℝ) * (1 - p) * Vb y - Vb x - (1 - p) * C2 * V_amp ^ 2 * convD (κ * y)) +
        (1 - p) * C2 * (72 * V_amp ^ 2 * Real.exp (-t₂ / 4) + 24 * κ * M1 * V_amp ^ 2) := by
      have hexp : ((d : ℝ) - C2 * V 0) * V y =
          (d : ℝ) * Vc y + (d : ℝ) * Vb y - C2 * ((Vc 0 + Vb 0) * Vc y) -
            C2 * (Vc 0 * Vb y) - C2 * (Vb 0 * Vb y) := by dsimp [V]; ring
      rw [hexp]
      have hlin_sub : (1 - p) * ((d : ℝ) * Vc y + (d : ℝ) * Vb y - C2 * ((Vc 0 + Vb 0) * Vc y) -
            C2 * (Vc 0 * Vb y) - C2 * (Vb 0 * Vb y) +
            C2 * ((∫ u in (0 : ℝ)..y, Vc (y - u) * (-Vc' u)) +
              (∫ u in (0 : ℝ)..y, Vb (y - u) * (-Vc' u)) +
              (∫ u in (0 : ℝ)..y, Vc (y - u) * (-Vb' u)) +
              V_amp ^ 2 * ∫ w in (0 : ℝ)..(κ * y), (-h_prof' w) * h_prof (κ * y - w))) -
            (Vc x + Vb x) =
          ((d : ℝ) * (1 - p) * Vc y - Vc x) - (1 - p) * C2 * ((Vc 0 + Vb 0) * Vc y) +
          ((d : ℝ) * (1 - p) * Vb y - Vb x + (1 - p) * C2 * (-Vb 0 * Vb y +
            V_amp ^ 2 * ∫ w in (0 : ℝ)..(κ * y), (-h_prof' w) * h_prof (κ * y - w))) +
          (1 - p) * C2 * ((∫ u in (0 : ℝ)..y, Vc (y - u) * (-Vc' u)) +
            ((∫ u in (0 : ℝ)..y, Vb (y - u) * (-Vc' u)) - Vc 0 * Vb y) +
            (∫ u in (0 : ℝ)..y, Vc (y - u) * (-Vb' u))) := by ring
      rw [hlin_sub, hbb_eq]
      have h1C2 : 0 ≤ (1 - p) * C2 := by positivity
      have ha := mul_le_mul_of_nonneg_left hV0_Vc h1C2
      have hb := mul_le_mul_of_nonneg_left (show
        (∫ u in (0 : ℝ)..y, Vc (y - u) * (-Vc' u)) +
        ((∫ u in (0 : ℝ)..y, Vb (y - u) * (-Vc' u)) - Vc 0 * Vb y) +
        (∫ u in (0 : ℝ)..y, Vc (y - u) * (-Vb' u)) ≤
        72 * V_amp ^ 2 * Real.exp (-t₂ / 4) + 24 * κ * M1 * V_amp ^ 2 by
          linarith only [hcore_core, hbc1, hbc2]) h1C2
      linarith only [hcore_lin, ha, hb,
        show (1 - p) * C2 * -(V_amp ^ 2 * convD (κ * y)) =
          -((1 - p) * C2 * V_amp ^ 2 * convD (κ * y)) by ring]
    have hbulk_le : (d : ℝ) * (1 - p) * Vb y - Vb x - (1 - p) * C2 * V_amp ^ 2 * convD (κ * y) ≤
        α_d * V_amp * (h_prof' (κ * x) + h_prof (κ * x) - convD (κ * x)) +
        α_d * V_amp * (8 * M1 * Real.exp (-t₂)) +
        α_d * V_amp * (2 * M2 * α_d + (4 * M1 + M2 * t₀) * α_d) := by
      have h1 : (d : ℝ) * (1 - p) * Vb y - Vb x =
          α_d * Vb x + (d : ℝ) * (1 - p) * V_amp * (h_prof (κ * y) - h_prof (κ * x)) := by
        dsimp [Vb, α_d]; ring
      have h2 : (d : ℝ) * (1 - p) * V_amp * (h_prof (κ * y) - h_prof (κ * x)) ≤
          (d : ℝ) * (1 - p) * V_amp * (κ * s_eff * h_prof' (κ * x) + M2 * (κ * s_eff) ^ 2) :=
        mul_le_mul_of_nonneg_left htaylor (by positivity)
      have h3 : (d : ℝ) * (1 - p) * V_amp * (κ * s_eff * h_prof' (κ * x)) =
          α_d * V_amp * h_prof' (κ * x) +
          (d : ℝ) * (1 - p) * V_amp * κ * (s_p - s_eff) * (-h_prof' (κ * x)) := by
        have hrew : (d : ℝ) * (1 - p) * V_amp * (κ * s_p * h_prof' (κ * x)) =
            α_d * V_amp * h_prof' (κ * x) := by
          rw [show (d : ℝ) * (1 - p) * V_amp * (κ * s_p * h_prof' (κ * x)) =
            ((d : ℝ) * (1 - p) * s_p * κ) * V_amp * h_prof' (κ * x) by ring, hd_sp_κ]
        linarith [show (d : ℝ) * (1 - p) * V_amp * (κ * s_eff * h_prof' (κ * x)) =
          (d : ℝ) * (1 - p) * V_amp * (κ * s_p * h_prof' (κ * x)) +
          (d : ℝ) * (1 - p) * V_amp * κ * (s_p - s_eff) * (-h_prof' (κ * x)) by ring]
      have h4 : (d : ℝ) * (1 - p) * V_amp * κ * (s_p - s_eff) * (-h_prof' (κ * x)) ≤
          α_d * V_amp * (8 * M1 * Real.exp (-t₂)) := by
        have hder : -h_prof' (κ * x) ≤ M1 := by linarith [(hh'_bds (κ * x) hκx_mem).1]
        have hder_nn : 0 ≤ -h_prof' (κ * x) := by linarith [(hh'_bds (κ * x) hκx_mem).2]
        have hcoef : (d : ℝ) * (1 - p) * κ = α_d / s_p := by
          rw [eq_div_iff hsp_pos.ne']; linarith only [hd_sp_κ]
        have hrew : (d : ℝ) * (1 - p) * V_amp * κ * (s_p - s_eff) * (-h_prof' (κ * x)) =
            α_d * V_amp * ((1 / s_p) * ((s_p - s_eff) * (-h_prof' (κ * x)))) := by
          rw [show (d : ℝ) * (1 - p) * V_amp * κ * (s_p - s_eff) * (-h_prof' (κ * x)) =
            ((d : ℝ) * (1 - p) * κ) * V_amp * ((s_p - s_eff) * (-h_prof' (κ * x))) by ring,
            hcoef]
          ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hinv : 1 / s_p ≤ 2 := by rw [div_le_iff₀ hsp_pos]; linarith only [hsp_ge]
        have ha := mul_le_mul hs_eff_gap hder hder_nn (by positivity)
        have hb := mul_le_mul hinv ha (mul_nonneg (by linarith) hder_nn) (by norm_num)
        linarith only [hb, show (2 : ℝ) * (4 * Real.exp (-t₂) * M1) = 8 * M1 * Real.exp (-t₂) by
          ring]
      have h5 : (d : ℝ) * (1 - p) * V_amp * (M2 * (κ * s_eff) ^ 2) ≤
          α_d * V_amp * (2 * M2 * α_d) := by
        have hd_se : (d : ℝ) * (1 - p) * (κ * s_eff) ≤ α_d := by
          have ha := mul_le_mul_of_nonneg_left hs_eff_le (show 0 ≤ (d : ℝ) * (1 - p) * κ by
            positivity)
          linarith only [ha, hd_sp_κ,
            show (d : ℝ) * (1 - p) * κ * s_p = (d : ℝ) * (1 - p) * s_p * κ by ring,
            show (d : ℝ) * (1 - p) * κ * s_eff = (d : ℝ) * (1 - p) * (κ * s_eff) by ring]
        have hrew : (d : ℝ) * (1 - p) * V_amp * (M2 * (κ * s_eff) ^ 2) =
            V_amp * (((d : ℝ) * (1 - p) * (κ * s_eff)) * (M2 * (κ * s_eff))) := by ring
        rw [hrew]
        have hm1 : M2 * (κ * s_eff) ≤ M2 * α_d := mul_le_mul_of_nonneg_left hκ_seff_le hM2
        have hm2 := mul_le_mul hd_se hm1 (by positivity) hα_pos.le
        have hm3 := mul_le_mul_of_nonneg_left hm2 hVamp_pos.le
        have hnn : 0 ≤ α_d * V_amp * (M2 * α_d) := by positivity
        linarith only [hm3, hnn,
          show V_amp * (α_d * (M2 * α_d)) = α_d * V_amp * (M2 * α_d) by ring,
          show α_d * V_amp * (2 * M2 * α_d) = 2 * (α_d * V_amp * (M2 * α_d)) by ring]
      have h6 : -(1 - p) * C2 * V_amp ^ 2 * convD (κ * y) ≤
          -α_d * V_amp * convD (κ * x) + α_d * V_amp * ((4 * M1 + M2 * t₀) * α_d) := by
        have hse : (4 * M1 + M2 * t₀) * (κ * s_eff) ≤ (4 * M1 + M2 * t₀) * α_d :=
          mul_le_mul_of_nonneg_left hκ_seff_le (by positivity)
        have hmul := mul_le_mul_of_nonneg_left (hconvD_shift.trans hse)
          (show 0 ≤ α_d * V_amp by positivity)
        have hrew : (1 - p) * C2 * V_amp ^ 2 * convD (κ * y) = α_d * V_amp * convD (κ * y) := by
          rw [h1mp_C2_V2]
        linarith only [hmul, hrew]
      dsimp [Vb] at h1; linarith only [h1, h2, h3, h4, h5, h6]
    have hcore_err : (1 - p) * C2 * (72 * V_amp ^ 2 * Real.exp (-t₂ / 4) +
          24 * κ * M1 * V_amp ^ 2) =
        α_d * V_amp * (72 * Real.exp (-t₂ / 4) + 24 * M1 * κ) := by
      calc (1 - p) * C2 * (72 * V_amp ^ 2 * Real.exp (-t₂ / 4) + 24 * κ * M1 * V_amp ^ 2)
          = ((1 - p) * C2 * V_amp ^ 2) * (72 * Real.exp (-t₂ / 4) + 24 * M1 * κ) := by ring
        _ = (α_d * V_amp) * (72 * Real.exp (-t₂ / 4) + 24 * M1 * κ) := by rw [h1mp_C2_V2]
        _ = α_d * V_amp * (72 * Real.exp (-t₂ / 4) + 24 * M1 * κ) := by ring
    have hκ_err : 2 * M2 * α_d + (4 * M1 + M2 * t₀) * α_d + 24 * M1 * κ ≤
        α_d * (100 * M1 + 4 * M2 * (1 + t₀)) := by
      have h1 : 24 * M1 * κ ≤ 48 * M1 * α_d := by
        have hm := mul_le_mul_of_nonneg_left hκ_le (show 0 ≤ 24 * M1 by positivity)
        linarith only [hm]
      have hnn1 : 0 ≤ M1 * α_d := by positivity
      have hnn2 : 0 ≤ M2 * α_d := by positivity
      have hnn3 : 0 ≤ M2 * t₀ * α_d := by positivity
      linarith only [h1, hnn1, hnn2, hnn3]
    have hmul_κ := mul_le_mul_of_nonneg_left hκ_err (show 0 ≤ α_d * V_amp by positivity)
    linarith only [hraw, hbulk_le, hcore_err, hmul_κ]
  have hvol_x := hvol (κ * x) hκx_mem
  have hmul_vol := mul_le_mul_of_nonneg_left hvol_x (show 0 ≤ α_d * V_amp by positivity)
  have hmul_c1 := mul_le_mul_of_nonneg_left ht₂_core (show 0 ≤ α_d * V_amp by positivity)
  have hmul_c2 := mul_le_mul_of_nonneg_left ht₂_shift (show 0 ≤ α_d * V_amp by positivity)
  have hmul_c3 := mul_le_mul_of_nonneg_left hα_vol (show 0 ≤ α_d * V_amp by positivity)
  linarith only [hmain_comb, hmul_vol, hmul_c1, hmul_c2, hmul_c3]

/-! ### Three-Regime `edgeInvLLR` Rational Bounds (Uniform in `d ≥ 2`) -/

set_option maxHeartbeats 600000 in
-- Three-regime rational LLR inequalities across Region 1, Region 2, and Region 3 for all d ≥ 2.
/-- Elementary `d`-uniform bounds on `a = edgeInvLLR p q t` across Regions 1, 2, and 3 (`d ≥ 2`). -/
lemma edgeInvLLR_bounds_all_d {d : ℕ} (hd : 2 ≤ d) {p q t c_max : ℝ}
    (hα_pos : 0 < (d : ℝ) * (1 - p) - 1) (hα_le : (d : ℝ) * (1 - p) - 1 ≤ 1 / 1000)
    (hq0 : 0 < q) (hq_le : q ≤ 1 / (10000 * (d : ℝ)))
    (hc_eq : c_max = Real.log ((1 - p) / q))
    (ht0 : 0 ≤ t) (ht_lt : t < c_max) :
    let a : ℝ := edgeInvLLR p q t
    let s_p : ℝ := Real.log (1 / (1 - p))
    t ≤ a ∧
    (1 - p) - q * Real.exp t = (1 - p) * (1 - Real.exp (t - c_max)) ∧
    (t ≤ 1 / (50 * (d : ℝ)) → a ≤ 1 / 20 ∧ 1 - Real.exp (-a) ≤ 1 / 20) ∧
    (1 / (50 * (d : ℝ)) ≤ t → t + s_p + 10 ≤ c_max →
      Real.exp (-(a - t) / 2) ≤ 399 / 400 ∧ a < c_max) ∧
    (∀ t₂ : ℝ, 10 ≤ t₂ → t₂ ≤ t → q ≤ (1 / 2) * Real.exp (-t₂) →
      s_p - 4 * Real.exp (-t₂) ≤ a - t ∧
      (1 / (3 * (1 - p))) * Real.exp (t - c_max) ≤
        Real.exp (a - c_max) - Real.exp (t - c_max)) := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have h1mp_lo : 1 / (d : ℝ) < 1 - p := by rw [div_lt_iff₀ hd_pos]; linarith
  have h1mp_pos : 0 < 1 - p := lt_trans (by positivity) h1mp_lo
  have h1mp_hi : 1 - p ≤ 1001 / (1000 * (d : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hp_lo : 49 / 100 ≤ p := by nlinarith only [hd_ge2, hα_le]
  have hp_lt1 : p < 1 := by linarith
  have hq_lt_1mp : q < 1 - p := lt_of_le_of_lt hq_le (lt_of_lt_of_le
    (by rw [div_lt_div_iff₀ (by positivity) hd_pos]; linarith) h1mp_lo.le)
  have hexp_c : Real.exp c_max = (1 - p) / q := by
    rw [hc_eq, Real.exp_log (div_pos h1mp_pos hq0)]
  have het_lt : Real.exp t < (1 - p) / q := by
    rw [← hexp_c]; exact Real.exp_lt_exp.mpr ht_lt
  have hden_pos : 0 < (1 - p) - q * Real.exp t := by
    have := (lt_div_iff₀ hq0).mp het_lt; linarith [mul_comm (Real.exp t) q]
  have het_ge1 : 1 ≤ Real.exp t := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr ht0
  have hnum_ge : (1 - p) - q * Real.exp t ≤ (1 - q) * Real.exp t - p := by
    nlinarith only [hp_lo, hq0, hq_lt_1mp, het_ge1]
  have hnum_pos : 0 < (1 - q) * Real.exp t - p := lt_of_lt_of_le hden_pos hnum_ge
  set a : ℝ := edgeInvLLR p q t
  set s_p : ℝ := Real.log (1 / (1 - p))
  have hea : Real.exp a = ((1 - q) * Real.exp t - p) / ((1 - p) - q * Real.exp t) :=
    Real.exp_log (div_pos hnum_pos hden_pos)
  have hta : t ≤ a := by
    have h1 : Real.exp t ≤ Real.exp a := by
      rw [hea, le_div_iff₀ hden_pos]
      have : 0 ≤ (Real.exp t - 1) * (p + q * Real.exp t) := by
        have : 0 ≤ p + q * Real.exp t := by positivity
        nlinarith only [het_ge1, this]
      nlinarith only [this]
    exact Real.exp_le_exp.mp h1
  have hden_id : (1 - p) - q * Real.exp t = (1 - p) * (1 - Real.exp (t - c_max)) := by
    rw [Real.exp_sub, hexp_c, div_div_eq_mul_div, mul_sub, mul_one, mul_comm (Real.exp t) q,
      mul_div_cancel₀ _ h1mp_pos.ne']
  have heat_eq : Real.exp (a - t) =
      ((1 - q) - p * Real.exp (-t)) / ((1 - p) - q * Real.exp t) := by
    rw [Real.exp_sub, hea, div_div]
    have hprod : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h1 : (1 - q) * Real.exp t - p = ((1 - q) - p * Real.exp (-t)) * Real.exp t := by
      rw [show ((1 - q) - p * Real.exp (-t)) * Real.exp t =
        (1 - q) * Real.exp t - p * (Real.exp (-t) * Real.exp t) by ring, hprod, mul_one]
    rw [h1]; exact mul_div_mul_right _ _ (Real.exp_pos t).ne'
  refine ⟨hta, hden_id, ?_, ?_, ?_⟩
  · -- Region 1 (`0 ≤ t ≤ 1 / (50 d)`): `a ≤ 1 / 20` and `1 - exp (-a) ≤ 1 / 20`.
    intro ht_r1
    have he_lo : 1 - 1 / (50 * (d : ℝ)) ≤ Real.exp (-(1 / (50 * (d : ℝ)))) := by
      linarith [Real.add_one_le_exp (-(1 / (50 * (d : ℝ))))]
    have het_hi : Real.exp t ≤ 1 + 1 / (49 * (d : ℝ)) := by
      have h1 : Real.exp t ≤ Real.exp (1 / (50 * (d : ℝ))) := Real.exp_le_exp.mpr ht_r1
      have hprod : Real.exp (1 / (50 * (d : ℝ))) * Real.exp (-(1 / (50 * (d : ℝ)))) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hfac : (1 + 1 / (49 * (d : ℝ))) * (1 - 1 / (50 * (d : ℝ))) ≥ 1 := by
        have hpos50 : (0 : ℝ) < 50 * (d : ℝ) := by positivity
        have hpos49 : (0 : ℝ) < 49 * (d : ℝ) := by positivity
        have h1d : (1 + 1 / (49 * (d : ℝ))) * (1 - 1 / (50 * (d : ℝ))) - 1 =
            ((d : ℝ) - 1) / (49 * 50 * (d : ℝ) ^ 2) := by field_simp [hd_pos.ne']; ring
        have hnn : 0 ≤ ((d : ℝ) - 1) / (49 * 50 * (d : ℝ) ^ 2) := by
          have : 0 ≤ (d : ℝ) - 1 := by linarith
          positivity
        linarith only [h1d, hnn]
      have he_pos : 0 < Real.exp (1 / (50 * (d : ℝ))) := Real.exp_pos _
      have he_lo_pos : 0 < 1 - 1 / (50 * (d : ℝ)) := by
        have : 1 / (50 * (d : ℝ)) ≤ 1 / 100 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      nlinarith only [h1, he_lo, hprod, hfac, he_pos, he_lo_pos]
    have het_le2 : Real.exp t ≤ 2 := by
      have : 1 / (49 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    have hea_le : Real.exp a ≤ 21 / 20 := by
      rw [hea, div_le_iff₀ hden_pos]
      have hqt : q * Real.exp t ≤ 2 / (10000 * (d : ℝ)) := by
        have h1 := mul_le_mul hq_le het_le2 (Real.exp_pos t).le (by positivity)
        linarith only [h1, show 1 / (10000 * (d : ℝ)) * 2 = 2 / (10000 * (d : ℝ)) by ring]
      have h1d_cmp : 1 / (49 * (d : ℝ)) + (1 / 20 : ℝ) * (2 / (10000 * (d : ℝ))) ≤
          (1 / 20 : ℝ) * (1 / (d : ℝ)) := by
        have h1 : 1 / (49 * (d : ℝ)) + (1 / 20 : ℝ) * (2 / (10000 * (d : ℝ))) =
            (1 / 49 + 1 / 100000) * (1 / (d : ℝ)) := by ring
        rw [h1]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      linarith only [het_hi, hqt, h1d_cmp, h1mp_lo]
    have ha_le : a ≤ 1 / 20 := by
      have h1 : a = Real.log (Real.exp a) := (Real.log_exp a).symm
      rw [h1]; linarith [Real.log_le_sub_one_of_pos (Real.exp_pos a), hea_le]
    have h1ea : 1 - Real.exp (-a) ≤ 1 / 20 := by
      have hprod : Real.exp a * Real.exp (-a) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith only [hea_le, hprod, Real.exp_pos (-a)]
    exact ⟨ha_le, h1ea⟩
  · -- Region 2 (`1 / (50 d) ≤ t` and `t + s_p + 10 ≤ c_max`):
    intro ht_lo hc_gap
    have he_lo : 1 + 1 / (50 * (d : ℝ)) ≤ Real.exp (1 / (50 * (d : ℝ))) := by
      linarith [Real.add_one_le_exp (1 / (50 * (d : ℝ)))]
    have het_neg : Real.exp (-t) ≤ 1 - 1 / (51 * (d : ℝ)) := by
      have h1 : Real.exp (1 / (50 * (d : ℝ))) ≤ Real.exp t := Real.exp_le_exp.mpr ht_lo
      have hprod : Real.exp (-t) * Real.exp t = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hfac : (1 - 1 / (51 * (d : ℝ))) * (1 + 1 / (50 * (d : ℝ))) ≥ 1 := by
        have h1d : (1 - 1 / (51 * (d : ℝ))) * (1 + 1 / (50 * (d : ℝ))) - 1 =
            ((d : ℝ) - 1) / (50 * 51 * (d : ℝ) ^ 2) := by field_simp [hd_pos.ne']; ring
        have hnn : 0 ≤ ((d : ℝ) - 1) / (50 * 51 * (d : ℝ) ^ 2) := by
          have : 0 ≤ (d : ℝ) - 1 := by linarith
          positivity
        linarith only [h1d, hnn]
      have hden_ge : 1 + 1 / (50 * (d : ℝ)) ≤ Real.exp t := le_trans he_lo h1
      have hpos1 : 0 < 1 + 1 / (50 * (d : ℝ)) := by positivity
      nlinarith only [hden_ge, hprod, hfac, Real.exp_pos (-t), hpos1]
    have hsq_le : (400 / 399 : ℝ) ^ 2 ≤ Real.exp (a - t) := by
      rw [heat_eq, le_div_iff₀ hden_pos]
      have hden_le : (1 - p) - q * Real.exp t ≤ 1 - p := by
        nlinarith only [hq0, Real.exp_pos t]
      have hstep1 : p * (1 / (51 * (d : ℝ))) ≤ p * (1 - Real.exp (-t)) :=
        mul_le_mul_of_nonneg_left (by linarith only [het_neg]) (by linarith only [hp_lo])
      have hstep2 : (49 / 5100 : ℝ) * (1 / (d : ℝ)) ≤ p * (1 / (51 * (d : ℝ))) := by
        have hm := mul_le_mul_of_nonneg_right hp_lo (show 0 ≤ 1 / (51 * (d : ℝ)) by positivity)
        linarith only [hm, show (49 / 100 : ℝ) * (1 / (51 * (d : ℝ))) =
          (49 / 5100 : ℝ) * (1 / (d : ℝ)) by ring]
      have hstep3 : ((400 / 399 : ℝ) ^ 2 - 1) * (1 - p) + q ≤ (49 / 5100 : ℝ) * (1 / (d : ℝ)) := by
        have ha : ((400 / 399 : ℝ) ^ 2 - 1) * (1 - p) ≤
            ((400 / 399 : ℝ) ^ 2 - 1) * (1001 / (1000 * (d : ℝ))) :=
          mul_le_mul_of_nonneg_left h1mp_hi (by norm_num)
        have hcomb : ((400 / 399 : ℝ) ^ 2 - 1) * (1001 / (1000 * (d : ℝ))) +
            1 / (10000 * (d : ℝ)) =
            (((400 / 399 : ℝ) ^ 2 - 1) * (1001 / 1000) + 1 / 10000) * (1 / (d : ℝ)) := by ring
        have hnum : (((400 / 399 : ℝ) ^ 2 - 1) * (1001 / 1000) + 1 / 10000 : ℝ) ≤ 49 / 5100 := by
          norm_num
        have hb := mul_le_mul_of_nonneg_right hnum (show 0 ≤ 1 / (d : ℝ) by positivity)
        linarith only [ha, hq_le, hcomb, hb]
      have hden_mul : (400 / 399 : ℝ) ^ 2 * ((1 - p) - q * Real.exp t) ≤
          (400 / 399 : ℝ) ^ 2 * (1 - p) :=
        mul_le_mul_of_nonneg_left hden_le (by norm_num)
      linarith only [hstep1, hstep2, hstep3, hden_mul,
        show (1 - q) - p * Real.exp (-t) = (1 - p) + p * (1 - Real.exp (-t)) - q by ring]
    have hhalf_ge : (400 / 399 : ℝ) ≤ Real.exp ((a - t) / 2) := by
      have hsq : Real.exp ((a - t) / 2) ^ 2 = Real.exp (a - t) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      nlinarith only [hsq_le, hsq, Real.exp_pos ((a - t) / 2)]
    have hneg_le : Real.exp (-(a - t) / 2) ≤ 399 / 400 := by
      have hprod : Real.exp (-(a - t) / 2) * Real.exp ((a - t) / 2) = 1 := by
        rw [← Real.exp_add, show -(a - t) / 2 + (a - t) / 2 = 0 by ring, Real.exp_zero]
      nlinarith only [hhalf_ge, hprod, Real.exp_pos (-(a - t) / 2)]
    have ha_lt_c : a < c_max := by
      have hsp_nn : 0 ≤ s_p := le_trans (by norm_num)
        (log_inv_one_sub_ge_three_fifths_allD hp_lo hp_lt1)
      have he10 : Real.exp (t - c_max) ≤ 1 / (2 : ℝ) ^ 10 := by
        have h1 : Real.exp (t - c_max) ≤ Real.exp (-(10 : ℕ)) :=
          Real.exp_le_exp.mpr (by push_cast; linarith)
        exact h1.trans (exp_neg_nat_le_inv_two_pow_allD 10)
      have hden_ge : (1 / 2 : ℝ) * (1 - p) ≤ (1 - p) - q * Real.exp t := by
        rw [hden_id]
        have h1 : (1 / 2 : ℝ) ≤ 1 - Real.exp (t - c_max) := by
          have : (1 / (2 : ℝ) ^ 10 : ℝ) ≤ 1 / 2 := by norm_num
          linarith only [he10, this]
        linarith only [mul_le_mul_of_nonneg_left h1 h1mp_pos.le]
      have hea_lt : Real.exp a < Real.exp c_max := by
        rw [hea, div_lt_iff₀ hden_pos]
        have he_sp : Real.exp s_p = 1 / (1 - p) := Real.exp_log (div_pos one_pos h1mp_pos)
        have hec_ge : (1024 / (1 - p)) * Real.exp t ≤ Real.exp c_max := by
          have h1 : Real.exp (t + s_p + (10 : ℕ)) ≤ Real.exp c_max :=
            Real.exp_le_exp.mpr (by push_cast; linarith)
          rw [Real.exp_add, Real.exp_add, he_sp] at h1
          have h210 : (1024 : ℝ) ≤ Real.exp ((10 : ℕ) : ℝ) := by
            have h := exp_neg_nat_le_inv_two_pow_allD 10
            have hprod : Real.exp (-((10 : ℕ) : ℝ)) * Real.exp ((10 : ℕ) : ℝ) = 1 := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
            have hm := mul_le_mul_of_nonneg_right h (Real.exp_pos ((10 : ℕ) : ℝ)).le
            rw [hprod] at hm
            norm_num at hm ⊢
            linarith
          have h2 := mul_le_mul_of_nonneg_left h210
            (show 0 ≤ Real.exp t * (1 / (1 - p)) by positivity)
          linarith only [h1, h2,
            show Real.exp t * (1 / (1 - p)) * 1024 = (1024 / (1 - p)) * Real.exp t by ring]
        have hnum_le : (1 - q) * Real.exp t - p ≤ Real.exp t := by
          nlinarith only [hp_lo, hq0, Real.exp_pos t]
        have hmul := mul_le_mul hec_ge hden_ge (by positivity) (by positivity)
        have hcancel : (1024 / (1 - p)) * Real.exp t * ((1 / 2 : ℝ) * (1 - p)) =
            512 * Real.exp t := by field_simp [h1mp_pos.ne']; ring
        rw [hcancel] at hmul
        nlinarith only [hnum_le, hmul, Real.exp_pos t]
      exact Real.exp_lt_exp.mp hea_lt
    exact ⟨hneg_le, ha_lt_c⟩
  · -- Region 3 (`10 ≤ t₂ ≤ t`, `q ≤ (1 / 2) * exp (-t₂)`):
    intro t₂ ht₂_ge ht₂_le hq_t₂
    have he_neg_t2 : Real.exp (-t₂) ≤ 1 / (2 : ℝ) ^ 10 :=
      (Real.exp_le_exp.mpr (by push_cast; linarith)).trans (exp_neg_nat_le_inv_two_pow_allD 10)
    set x : ℝ := q + p * Real.exp (-t)
    have hx_le : x ≤ 2 * Real.exp (-t₂) := by
      have het : Real.exp (-t) ≤ Real.exp (-t₂) := Real.exp_le_exp.mpr (by linarith)
      dsimp [x]; nlinarith only [hp_lo, hp_lt1, hq_t₂, het, Real.exp_pos (-t₂)]
    have hx0 : 0 ≤ x := by dsimp [x]; positivity
    have hx_100 : x ≤ 1 / 100 := by
      have : (2 : ℝ) * (1 / (2 : ℝ) ^ 10) ≤ 1 / 100 := by norm_num
      linarith only [hx_le, he_neg_t2, this]
    have h1mx : 0 < 1 - x := by linarith
    have heat_x : Real.exp (a - t) = (1 - x) / ((1 - p) - q * Real.exp t) := by
      rw [heat_eq]; dsimp [x]; congr 1; ring
    have hge : (1 - x) / (1 - p) ≤ Real.exp (a - t) := by
      rw [heat_x]
      exact div_le_div_of_nonneg_left h1mx.le hden_pos (by nlinarith only [hq0, Real.exp_pos t])
    constructor
    · have hlog_ge : Real.log ((1 - x) / (1 - p)) ≤ a - t := by
        have := Real.log_le_log (div_pos h1mx h1mp_pos) hge
        rwa [Real.log_exp] at this
      have hlog_split : Real.log ((1 - x) / (1 - p)) = s_p - Real.log (1 / (1 - x)) := by
        have h1 : (1 - x) / (1 - p) = (1 / (1 - p)) / (1 / (1 - x)) := by
          simp only [one_div, div_inv_eq_mul, inv_mul_eq_div]
        dsimp [s_p]
        rw [h1, Real.log_div (div_pos one_pos h1mp_pos).ne' (div_pos one_pos h1mx).ne']
      have hlog_x : Real.log (1 / (1 - x)) ≤ 2 * x := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos h1mx)
        have h2 : 1 / (1 - x) ≤ 1 + 2 * x := by rw [div_le_iff₀ h1mx]; nlinarith only [hx0, hx_100]
        linarith
      linarith only [hlog_ge, hlog_split, hlog_x, hx_le]
    · have hsplit : Real.exp (a - c_max) = Real.exp (t - c_max) * Real.exp (a - t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit]
      have hgap : 1 / (3 * (1 - p)) ≤ Real.exp (a - t) - 1 := by
        have h1 : (1 - x) / (1 - p) - 1 = (p - x) / (1 - p) := by
          field_simp [h1mp_pos.ne']; ring
        have h2 : 1 / (3 * (1 - p)) ≤ (p - x) / (1 - p) := by
          rw [div_le_div_iff₀ (by positivity) h1mp_pos]
          nlinarith only [hp_lo, hx_100, h1mp_pos]
        linarith only [hge, h1, h2]
      have hm := mul_le_mul_of_nonneg_left hgap (Real.exp_pos (t - c_max)).le
      linarith only [hm,
        show Real.exp (t - c_max) * (Real.exp (a - t) - 1) =
          Real.exp (t - c_max) * Real.exp (a - t) - Real.exp (t - c_max) by ring,
        show Real.exp (t - c_max) * (1 / (3 * (1 - p))) =
          (1 / (3 * (1 - p))) * Real.exp (t - c_max) by ring]

/-! ### Unified 3-Region Volterra Super-Solution Margin (All `d ≥ 2`) -/

set_option maxHeartbeats 1600000 in
-- Three-region all-d Volterra margin combining quadratic, core, and continuous-convolution regimes.
/-- **All-`d` Unified 3-Region Volterra Super-Solution Margin Theorem (`d ≥ 2`):**
For ANY smooth Volterra super-solution profile `(h_prof, h_prof')` on `[0, t₀]` (Stage 1 `expWave`
OR Stage 2 stretched `cuspH`), the single-exponential core profile
`V(x) = 6 V_amp e^{-x/2} + V_amp h_prof (κ x)` produces a uniform strict negative hockey-stick
margin across ALL grid points `0 ≤ k ≤ M`:
`hockeyStick (edgeStep (prodChanD d c)) (exp (k h)) ≤
  hockeyStick c (exp (k h)) - (1 / 8) * α_d * V_amp * c₀ * (1 - exp ((k - M) h))`! -/
lemma unified_volterra_step_margin_all_d {d : ℕ} (hd : 2 ≤ d)
    {h_prof h_prof' : ℝ → ℝ} {t₀ M1 M2 η_V h_min : ℝ}
    (ht₀ : 0 < t₀) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hη : 0 < η_V) (hhmin : 0 < h_min)
    (hh_cont : Continuous h_prof) (hh'_cont : Continuous h_prof')
    (hh_deriv : ∀ u, HasDerivAt h_prof (h_prof' u) u)
    (hh_bds : ∀ u ∈ Set.Icc (0 : ℝ) t₀, h_min ≤ h_prof u ∧ h_prof u ≤ 2)
    (hh'_bds : ∀ u ∈ Set.Icc (0 : ℝ) t₀, -M1 ≤ h_prof' u ∧ h_prof' u ≤ 0)
    (hh'_lip : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) t₀ → b ∈ Set.Icc (0 : ℝ) t₀ →
      |h_prof' b - h_prof' a| ≤ M2 * |b - a|)
    (hvol : ∀ u ∈ Set.Icc (0 : ℝ) t₀,
      h_prof' u + h_prof u -
        (h_prof 0 * h_prof u + ∫ s in (0 : ℝ)..u, h_prof' s * h_prof (u - s)) ≤ -η_V)
    {p q t₂ h : ℝ} {M : ℕ}
    (hα_pos : 0 < (d : ℝ) * (1 - p) - 1)
    (hq0 : 0 < q) (hq_le : q ≤ 1 / (10000 * (d : ℝ)))
    (hM1_nat : 1 ≤ M) (hh : 0 < h)
    (hMh : (M : ℝ) * h = Real.log ((1 - p) / q))
    (ht₂_ge : 10 ≤ t₂) (hcmax_ge : t₂ + Real.log (1 / (1 - p)) + 10 ≤ (M : ℝ) * h)
    (hq_t₂ : q ≤ (1 / 2) * Real.exp (-t₂))
    (hκ_cmax : (((d : ℝ) * (1 - p) - 1) /
      ((d : ℝ) * (1 - p) * Real.log (1 / (1 - p)))) * ((M : ℝ) * h) ≤ t₀)
    (ht₂_core : 72 * Real.exp (-t₂ / 4) ≤ η_V / 4)
    (ht₂_shift : 8 * M1 * Real.exp (-t₂) ≤ η_V / 4)
    (hα_vol : ((d : ℝ) * (1 - p) - 1) * (100 * M1 + 4 * M2 * (1 + t₀)) ≤ η_V / 4)
    (hα_small : (d : ℝ) * (1 - p) - 1 ≤
      min (1 / 1000) (min (min (min η_V h_min) 1 / 262144)
        (min (h_min / 512) (Real.exp (-t₂ / 2) / 100000))))
    (hh_small : (3 + 2 * ((d : ℝ) * (1 - p) - 1) * M1) * h ≤
      min (1 / 10) (min ((1 / 16) * ((d : ℝ) * (1 - p) - 1) * min (min η_V h_min) 1)
        (Real.exp (-t₂ / 2) / 1000)))
    {v : ℕ → ℝ} (hv : IsGridTail M v)
    (hv_eq : ∀ j : ℕ, 1 ≤ j → j ≤ M →
      let α_d : ℝ := (d : ℝ) * (1 - p) - 1
      let s_p : ℝ := Real.log (1 / (1 - p))
      let V_amp : ℝ := 2 * α_d / ((d : ℝ) * ((d : ℝ) - 1) * (1 - p))
      let κ : ℝ := α_d / ((d : ℝ) * (1 - p) * s_p)
      v j = 6 * V_amp * Real.exp (-((j : ℝ) * h) / 2) + V_amp * h_prof (κ * ((j : ℝ) * h))) :
    let α_d : ℝ := (d : ℝ) * (1 - p) - 1
    let V_amp : ℝ := 2 * α_d / ((d : ℝ) * ((d : ℝ) - 1) * (1 - p))
    let c₀ : ℝ := min (min η_V h_min) 1
    let c := gridUpperChan M h hh v hv
    let hp0 : 0 ≤ p := by
      have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hα1000 : α_d ≤ 1 / 1000 := hα_small.trans (min_le_left _ _)
      nlinarith only [hd_ge2, hα1000]
    let hp1 : p ≤ 1 := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      nlinarith only [hd_pos, hα_pos]
    let hq1 : q ≤ 1 := by
      have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have : 1 / (10000 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    let e := edgeStep hp0 hp1 hq0.le hq1 (prodChanD d c)
    ∀ k : ℕ, k ≤ M →
      hockeyStick e (Real.exp ((k : ℝ) * h)) ≤
        hockeyStick c (Real.exp ((k : ℝ) * h)) -
          (1 / 8 : ℝ) * α_d * V_amp * c₀ * (1 - Real.exp (((k : ℝ) - (M : ℝ)) * h)) := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  set α_d : ℝ := (d : ℝ) * (1 - p) - 1
  set c₀ : ℝ := min (min η_V h_min) 1
  have hc₀_pos : 0 < c₀ := lt_min (lt_min hη hhmin) one_pos
  have hc₀_le_η : c₀ ≤ η_V := (min_le_left _ _).trans (min_le_left _ _)
  have hc₀_le_hm : c₀ ≤ h_min := (min_le_left _ _).trans (min_le_right _ _)
  have hc₀_le1 : c₀ ≤ 1 := min_le_right _ _
  have hα_1000 : α_d ≤ 1 / 1000 := hα_small.trans (min_le_left _ _)
  have hα_cub : α_d ≤ c₀ / 262144 :=
    hα_small.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα_hmin : α_d ≤ h_min / 512 :=
    hα_small.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hα_t2 : α_d ≤ Real.exp (-t₂ / 2) / 100000 :=
    hα_small.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hd1mp_pos : 0 < (d : ℝ) * (1 - p) := by linarith
  have h1mp_pos : 0 < 1 - p := by nlinarith only [hd_pos, hd1mp_pos]
  have hp_lo : 49 / 100 ≤ p := by nlinarith only [hd_ge2, hα_1000]
  have hp0_lt : 0 < p := by linarith
  have hp0 : 0 ≤ p := hp0_lt.le
  have hp1 : p ≤ 1 := by linarith
  have hq_lt_1mp : q < 1 - p := by
    have h1 : 1 / (d : ℝ) < 1 - p := by rw [div_lt_iff₀ hd_pos]; linarith
    have h2 : 1 / (10000 * (d : ℝ)) < 1 / (d : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hd_pos]; linarith
    linarith
  have hpq : p + q < 1 := by linarith
  have hq1 : q ≤ 1 := by linarith
  set c_max : ℝ := (M : ℝ) * h
  set s_p : ℝ := Real.log (1 / (1 - p))
  set C2 : ℝ := (d : ℝ) * ((d : ℝ) - 1) / 2
  have hC2_pos : 0 < C2 := by dsimp [C2]; positivity
  set V_amp : ℝ := 2 * α_d / ((d : ℝ) * ((d : ℝ) - 1) * (1 - p))
  set κ : ℝ := α_d / ((d : ℝ) * (1 - p) * s_p)
  set c := gridUpperChan M h hh v hv
  set e := edgeStep hp0 hp1 hq0.le hq1 (prodChanD d c)
  have hsp_ge : (3 / 5 : ℝ) ≤ s_p := log_inv_one_sub_ge_three_fifths_allD hp_lo (by linarith)
  have hsp_pos : 0 < s_p := by linarith
  have hc_pos : 0 < c_max := by dsimp [c_max]; linarith
  have hVamp_pos : 0 < V_amp := by dsimp [V_amp]; positivity
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  have h1mp_C2_Vamp : (1 - p) * C2 * V_amp = α_d := by
    dsimp [C2, V_amp]; field_simp [hd_pos.ne', hdm1_pos.ne', h1mp_pos.ne']
  have h1mp_C2_V2 : (1 - p) * C2 * V_amp ^ 2 = α_d * V_amp := by
    rw [sq, ← mul_assoc, h1mp_C2_Vamp]
  have hκ_le : κ ≤ 2 * α_d := by
    dsimp [κ]; rw [div_le_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ 2 * ((d : ℝ) * (1 - p) * s_p) := by nlinarith only [hα_pos, hsp_ge]
    nlinarith only [h1, hα_pos]
  -- Crucial `d`-uniform cubic scaling bound: `(1 - p) * d^3 * V_amp^2 ≤ 16 * α_d^2`!
  have hcub_scale : (1 - p) * (d : ℝ) ^ 3 * V_amp ^ 2 ≤ 16 * α_d ^ 2 := by
    have hV_eq : V_amp = 2 * α_d / (((d : ℝ) - 1) * ((d : ℝ) * (1 - p))) := by
      dsimp [V_amp]; ring
    have hratio : (d : ℝ) / ((d : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ hdm1_pos]; linarith
    have hrew : (1 - p) * (d : ℝ) ^ 3 * V_amp ^ 2 =
        (4 * α_d ^ 2 / ((d : ℝ) * (1 - p))) * ((d : ℝ) / ((d : ℝ) - 1)) ^ 2 := by
      rw [hV_eq]; field_simp [hd_pos.ne', hdm1_pos.ne', h1mp_pos.ne']; ring
    rw [hrew]
    have h1 : 4 * α_d ^ 2 / ((d : ℝ) * (1 - p)) ≤ 4 * α_d ^ 2 :=
      div_le_self (by positivity) (by linarith)
    have h2 : ((d : ℝ) / ((d : ℝ) - 1)) ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ (by positivity) hratio 2; linarith
    nlinarith only [h1, h2, sq_nonneg α_d, div_nonneg (show 0 ≤ 4 * α_d ^ 2 by positivity)
      hd1mp_pos.le]
  -- Upper bound on `d * V_amp`: `d * V_amp ≤ 4 * α_d` (hence `V_amp ≤ 2 * α_d`).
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
  let V : ℝ → ℝ := fun z => 6 * V_amp * Real.exp (-z / 2) + V_amp * h_prof (κ * z)
  let V' : ℝ → ℝ := fun z => -3 * V_amp * Real.exp (-z / 2) + V_amp * κ * h_prof' (κ * z)
  set L_V : ℝ := V_amp * (3 + 2 * α_d * M1)
  have hLV_nn : 0 ≤ L_V := by dsimp [L_V]; positivity
  have hV_cont : Continuous V :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.div_const 2))).add
      (continuous_const.mul (hh_cont.comp (continuous_const.mul continuous_id)))
  have hV'_cont : Continuous V' :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.div_const 2))).add
      (continuous_const.mul (hh'_cont.comp (continuous_const.mul continuous_id)))
  have hV_deriv : ∀ u, HasDerivAt V (V' u) u := fun u => by
    have h1 : HasDerivAt (fun z : ℝ => 6 * V_amp * Real.exp (-z / 2))
        (-3 * V_amp * Real.exp (-u / 2)) u := by
      have hlin : HasDerivAt (fun z : ℝ => -z / 2) (-1 / 2) u := by
        have : (fun z : ℝ => -z / 2) = fun z => (-1 / 2 : ℝ) * z := funext fun z => by ring
        rw [this]; exact ((hasDerivAt_id' u).const_mul (-1 / 2 : ℝ)).congr_deriv (by ring)
      exact (hlin.exp.const_mul (6 * V_amp)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun z : ℝ => V_amp * h_prof (κ * z)) (V_amp * κ * h_prof' (κ * u)) u := by
      have hlin : HasDerivAt (fun z : ℝ => κ * z) κ u :=
        ((hasDerivAt_id' u).const_mul κ).congr_deriv (by ring)
      exact (((hh_deriv (κ * u)).comp u hlin).const_mul V_amp).congr_deriv (by ring)
    exact h1.add h2
  have hV'_bds : ∀ u ∈ Set.Icc (0 : ℝ) c_max, -L_V ≤ V' u ∧ V' u ≤ 0 := by
    intro u hu
    have hku : κ * u ∈ Set.Icc (0 : ℝ) t₀ :=
      ⟨mul_nonneg hκ_pos.le hu.1, le_trans (mul_le_mul_of_nonneg_left hu.2 hκ_pos.le) hκ_cmax⟩
    have hder := hh'_bds (κ * u) hku
    have he1 : Real.exp (-u / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.1])
    have he0 : 0 < Real.exp (-u / 2) := Real.exp_pos _
    dsimp [V', L_V]
    constructor
    · have h1 : -V_amp * (2 * α_d * M1) ≤ V_amp * κ * h_prof' (κ * u) := by
        have hb : V_amp * κ ≤ V_amp * (2 * α_d) := mul_le_mul_of_nonneg_left hκ_le hVamp_pos.le
        have hc : -(V_amp * κ * M1) ≤ V_amp * κ * h_prof' (κ * u) := by
          have := mul_le_mul_of_nonneg_left hder.1 (show 0 ≤ V_amp * κ by positivity)
          linarith only [this]
        have hd' : V_amp * κ * M1 ≤ V_amp * (2 * α_d) * M1 := mul_le_mul_of_nonneg_right hb hM1
        linarith only [hc, hd']
      have h2 : -(3 * V_amp) ≤ -3 * V_amp * Real.exp (-u / 2) := by nlinarith only [hVamp_pos, he1]
      linarith only [h1, h2]
    · have h1 : -3 * V_amp * Real.exp (-u / 2) ≤ 0 := by nlinarith only [hVamp_pos, he0]
      have h2 : V_amp * κ * h_prof' (κ * u) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hder.2
      linarith only [h1, h2]
  have hV_anti : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ c_max → V b ≤ V a := by
    intro a b ha hab hb
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
      (fun u _ => hV_deriv u) (hV'_cont.intervalIntegrable a b)
    have hnp : (∫ u in a..b, V' u) ≤ ∫ _ in a..b, (0 : ℝ) :=
      intervalIntegral.integral_mono_on hab (hV'_cont.intervalIntegrable a b)
        intervalIntegrable_const fun u hu => (hV'_bds u ⟨le_trans ha hu.1, le_trans hu.2 hb⟩).2
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at hnp; linarith
  have hV_lip : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ c_max → V a - V b ≤ L_V * (b - a) := by
    intro a b ha hab hb
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
      (fun u _ => hV_deriv u) (hV'_cont.intervalIntegrable a b)
    have hlo : (∫ _ in a..b, (-L_V)) ≤ ∫ u in a..b, V' u :=
      intervalIntegral.integral_mono_on hab intervalIntegrable_const
        (hV'_cont.intervalIntegrable a b) fun u hu =>
          (hV'_bds u ⟨le_trans ha hu.1, le_trans hu.2 hb⟩).1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hlo; linarith
  have hV0_le8 : V 0 ≤ 8 * V_amp := by
    dsimp [V]; rw [neg_zero, zero_div, Real.exp_zero, mul_one, mul_zero]
    have hh2 := (hh_bds 0 ⟨le_rfl, ht₀.le⟩).2
    nlinarith only [hVamp_pos, hh2]
  have hV0_nn : 0 ≤ V 0 := by
    dsimp [V]; rw [neg_zero, zero_div, Real.exp_zero, mul_one, mul_zero]
    have h0 := le_trans hhmin.le (hh_bds 0 ⟨le_rfl, ht₀.le⟩).1
    positivity
  have hV0_dm1 : ((d : ℝ) - 1) * V 0 ≤ 1 := by
    have h1 : ((d : ℝ) - 1) * V 0 ≤ 8 * ((d : ℝ) - 1) * V_amp := by
      have hm := mul_le_mul_of_nonneg_left hV0_le8 hdm1_pos.le; linarith only [hm]
    have h2 : ((d : ℝ) - 1) * V_amp ≤ 2 * α_d := by
      have hV_eq : V_amp = 2 * α_d / (((d : ℝ) - 1) * ((d : ℝ) * (1 - p))) := by
        dsimp [V_amp]; ring
      rw [hV_eq, show ((d : ℝ) - 1) * (2 * α_d / (((d : ℝ) - 1) * ((d : ℝ) * (1 - p)))) =
        2 * α_d / ((d : ℝ) * (1 - p)) by field_simp [hdm1_pos.ne', hd1mp_pos.ne']]
      exact div_le_self (by positivity) (by linarith)
    nlinarith only [h1, h2, hα_1000]
  have hV_floor : ∀ u ∈ Set.Icc (0 : ℝ) c_max, V_amp * h_min ≤ V u := fun u hu => by
    have hku : κ * u ∈ Set.Icc (0 : ℝ) t₀ :=
      ⟨mul_nonneg hκ_pos.le hu.1, le_trans (mul_le_mul_of_nonneg_left hu.2 hκ_pos.le) hκ_cmax⟩
    have h1 := (hh_bds (κ * u) hku).1
    have h2 : 0 ≤ 6 * V_amp * Real.exp (-u / 2) := by positivity
    dsimp [V]; nlinarith only [h1, h2, hVamp_pos]
  have hv1_le8 : v 1 ≤ 8 * V_amp := by
    rw [hv_eq 1 le_rfl hM1_nat]
    have h1 : (1 : ℝ) * h ≤ c_max := by
      dsimp [c_max]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM1_nat) hh.le
    exact (hV_anti 0 ((1 : ℝ) * h) le_rfl (by positivity) h1).trans hV0_le8
  have hv1_nn : 0 ≤ v 1 := hv.nonneg (by omega)
  have hLVh_r1 : L_V * h ≤ (1 / 10 : ℝ) * V_amp := by
    have h1 := hh_small.trans (min_le_left _ _)
    have hm := mul_le_mul_of_nonneg_left h1 hVamp_pos.le
    dsimp [L_V]; linarith only [hm]
  have hLVh_c0 : L_V * h ≤ (1 / 16 : ℝ) * α_d * V_amp * c₀ := by
    have h1 := hh_small.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hm := mul_le_mul_of_nonneg_left h1 hVamp_pos.le
    dsimp [L_V]; linarith only [hm]
  have hLVh_t2 : L_V * h ≤ V_amp * Real.exp (-t₂ / 2) / 1000 := by
    have h1 := hh_small.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hm := mul_le_mul_of_nonneg_left h1 hVamp_pos.le
    dsimp [L_V]; linarith only [hm]
  -- Core & bulk integral helpers:
  have hIc_eq : ∀ z : ℝ, (∫ x in z..c_max, Real.exp (z - x) * (6 * V_amp * Real.exp (-x / 2))) =
      4 * V_amp * (Real.exp (-z / 2) - Real.exp (z - 3 * c_max / 2)) := by
    intro z
    have hderiv : ∀ x ∈ Set.uIcc z c_max,
        HasDerivAt (fun u => -4 * V_amp * Real.exp (z - 3 * u / 2))
          (Real.exp (z - x) * (6 * V_amp * Real.exp (-x / 2))) x := fun x _ => by
      have hlin : HasDerivAt (fun u : ℝ => z - 3 * u / 2) (-3 / 2) x := by
        have h1 : (fun u : ℝ => z - 3 * u / 2) = fun u => (-3 / 2 : ℝ) * u + z :=
          funext fun u => by ring
        rw [h1]; exact (((hasDerivAt_id' x).const_mul (-3 / 2 : ℝ)).add_const z).congr_deriv
          (by ring)
      refine (hlin.exp.const_mul (-4 * V_amp)).congr_deriv ?_
      have hexp : Real.exp (z - x) * Real.exp (-x / 2) = Real.exp (z - 3 * x / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [show Real.exp (z - x) * (6 * V_amp * Real.exp (-x / 2)) =
        6 * V_amp * (Real.exp (z - x) * Real.exp (-x / 2)) by ring, hexp]; ring
    have hcont : Continuous (fun x => Real.exp (z - x) * (6 * V_amp * Real.exp (-x / 2))) :=
      (Real.continuous_exp.comp (continuous_const.sub continuous_id)).mul
        (continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.div_const 2)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable z c_max)]
    rw [show z - 3 * z / 2 = -z / 2 by ring]; ring
  have hIb_le : ∀ z₁ z₂ : ℝ, 0 ≤ z₁ → z₁ ≤ z₂ → z₂ ≤ c_max →
      (∫ x in z₂..c_max, Real.exp (z₂ - x) * (V_amp * h_prof (κ * x))) ≤
        (∫ x in z₁..c_max, Real.exp (z₁ - x) * (V_amp * h_prof (κ * x))) ∧
      (∫ x in z₁..c_max, Real.exp (z₁ - x) * (V_amp * h_prof (κ * x))) ≤ 2 * V_amp := by
    intro z₁ z₂ hz₁ hz12 hz₂
    have hsh : ∀ z : ℝ, (∫ x in z..c_max, Real.exp (z - x) * (V_amp * h_prof (κ * x))) =
        ∫ u in (0 : ℝ)..(c_max - z), Real.exp (-u) * (V_amp * h_prof (κ * (z + u))) := by
      intro z
      have h1 := intervalIntegral.integral_comp_add_left
        (fun x => Real.exp (z - x) * (V_amp * h_prof (κ * x))) z (a := (0 : ℝ)) (b := c_max - z)
      rw [add_zero, add_sub_cancel] at h1; rw [← h1]
      exact intervalIntegral.integral_congr fun u _ => by rw [show z - (z + u) = -u by ring]
    rw [hsh z₁, hsh z₂]
    have hcu : ∀ z : ℝ, Continuous (fun u => Real.exp (-u) * (V_amp * h_prof (κ * (z + u)))) :=
      fun z => (Real.continuous_exp.comp continuous_id.neg).mul
        (continuous_const.mul (hh_cont.comp (continuous_const.mul (continuous_const.add
          continuous_id))))
    constructor
    · have hsplit : (∫ u in (0 : ℝ)..(c_max - z₁),
            Real.exp (-u) * (V_amp * h_prof (κ * (z₁ + u)))) =
          (∫ u in (0 : ℝ)..(c_max - z₂), Real.exp (-u) * (V_amp * h_prof (κ * (z₁ + u)))) +
          (∫ u in (c_max - z₂)..(c_max - z₁),
            Real.exp (-u) * (V_amp * h_prof (κ * (z₁ + u)))) :=
        (intervalIntegral.integral_add_adjacent_intervals
          ((hcu z₁).intervalIntegrable 0 (c_max - z₂))
          ((hcu z₁).intervalIntegrable (c_max - z₂) (c_max - z₁))).symm
      rw [hsplit]
      have htail_nn : 0 ≤ ∫ u in (c_max - z₂)..(c_max - z₁),
          Real.exp (-u) * (V_amp * h_prof (κ * (z₁ + u))) :=
        intervalIntegral.integral_nonneg (by linarith) fun u hu => by
          have hku : κ * (z₁ + u) ∈ Set.Icc (0 : ℝ) t₀ :=
            ⟨mul_nonneg hκ_pos.le (by linarith [hz₁, hz₂, hu.1]),
              le_trans (mul_le_mul_of_nonneg_left (by linarith [hu.2]) hκ_pos.le) hκ_cmax⟩
          have hnn := le_trans hhmin.le (hh_bds _ hku).1
          positivity
      have hmain_le : (∫ u in (0 : ℝ)..(c_max - z₂),
            Real.exp (-u) * (V_amp * h_prof (κ * (z₂ + u)))) ≤
          ∫ u in (0 : ℝ)..(c_max - z₂), Real.exp (-u) * (V_amp * h_prof (κ * (z₁ + u))) :=
        intervalIntegral.integral_mono_on (by linarith) ((hcu z₂).intervalIntegrable _ _)
          ((hcu z₁).intervalIntegrable _ _) fun u hu => by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hVamp_pos.le)
              (Real.exp_pos _).le
            have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := κ * (z₁ + u))
              (b := κ * (z₂ + u)) (fun s _ => hh_deriv s) (hh'_cont.intervalIntegrable _ _)
            have hnp : (∫ s in (κ * (z₁ + u))..(κ * (z₂ + u)), h_prof' s) ≤
                ∫ _ in (κ * (z₁ + u))..(κ * (z₂ + u)), (0 : ℝ) :=
              intervalIntegral.integral_mono_on
                (mul_le_mul_of_nonneg_left (by linarith only [hz12]) hκ_pos.le)
                (hh'_cont.intervalIntegrable _ _) intervalIntegrable_const fun s hs =>
                  (hh'_bds s ⟨le_trans (mul_nonneg hκ_pos.le (by linarith [hz₁, hu.1])) hs.1,
                    le_trans hs.2 (le_trans (mul_le_mul_of_nonneg_left (by linarith [hu.2])
                      hκ_pos.le) hκ_cmax)⟩).2
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at hnp; linarith
      linarith
    · have hle : (∫ u in (0 : ℝ)..(c_max - z₁), Real.exp (-u) * (V_amp * h_prof (κ * (z₁ + u)))) ≤
          ∫ u in (0 : ℝ)..(c_max - z₁), (2 * V_amp) * Real.exp (-u) :=
        intervalIntegral.integral_mono_on (by linarith) ((hcu z₁).intervalIntegrable _ _)
          ((continuous_const.mul (Real.continuous_exp.comp continuous_id.neg)).intervalIntegrable
            _ _) fun u hu => by
            have hku : κ * (z₁ + u) ∈ Set.Icc (0 : ℝ) t₀ :=
              ⟨mul_nonneg hκ_pos.le (by linarith [hz₁, hu.1]),
                le_trans (mul_le_mul_of_nonneg_left (by linarith [hu.2]) hκ_pos.le) hκ_cmax⟩
            have hm := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hh_bds _ hku).2 hVamp_pos.le) (Real.exp_pos (-u)).le
            linarith only [hm]
      have hftc : (∫ u in (0 : ℝ)..(c_max - z₁), (2 * V_amp) * Real.exp (-u)) =
          2 * V_amp * (1 - Real.exp (-(c_max - z₁))) := by
        have hd' : ∀ u ∈ Set.uIcc (0 : ℝ) (c_max - z₁),
            HasDerivAt (fun x => -(2 * V_amp) * Real.exp (-x)) ((2 * V_amp) * Real.exp (-u)) u :=
          fun u _ => (((hasDerivAt_id' u).neg.exp).const_mul (-(2 * V_amp))).congr_deriv
            (by simp only [Pi.neg_apply]; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd'
          ((continuous_const.mul (Real.continuous_exp.comp continuous_id.neg)).intervalIntegrable
            _ _), neg_zero, Real.exp_zero]; ring
      rw [hftc] at hle
      nlinarith only [hle, hVamp_pos, Real.exp_pos (-(c_max - z₁))]
  -- Prove the unified bound for every `k ≤ M`!
  dsimp only
  intro k hkM
  rcases eq_or_lt_of_le hkM with hk_eq | hk_lt
  · rw [hk_eq]
    obtain ⟨hM_eq, _⟩ := hockeyStick_edgeStep_prodD_eq (d := d) hh hp0_lt hq0 hpq hMh hv
    have hM_c : hockeyStick c (Real.exp ((M : ℝ) * h)) = 0 := by
      rw [hockeyStick_gridUpperChan_eq hh hv M le_rfl]; simp
    change hockeyStick e (Real.exp ((M : ℝ) * h)) ≤ _
    rw [hM_eq, hM_c]; simp
  · set t : ℝ := (k : ℝ) * h
    have ht0 : 0 ≤ t := by dsimp [t]; positivity
    have ht_lt : t < c_max := by
      dsimp [t, c_max]; exact mul_lt_mul_of_pos_right (by exact_mod_cast hk_lt) hh
    have h1et_nn : 0 ≤ 1 - Real.exp (t - c_max) := by
      linarith [Real.exp_le_one_iff.mpr (show t - c_max ≤ 0 by linarith)]
    have h1et_le1 : 1 - Real.exp (t - c_max) ≤ 1 := by linarith [Real.exp_pos (t - c_max)]
    have htc_eq : ((k : ℝ) - (M : ℝ)) * h = t - c_max := by dsimp [t, c_max]; ring
    rw [htc_eq]
    change hockeyStick e (Real.exp t) ≤
      hockeyStick c (Real.exp t) -
        (1 / 8 : ℝ) * α_d * V_amp * c₀ * (1 - Real.exp (t - c_max))
    have hdisc_c := hockeyStick_gridUpperChan_cont_diff hh hLV_nn hV_cont hV_anti hV_lip hv
      hv_eq k hkM
    dsimp only at hdisc_c
    set Λc_t : ℝ := ∫ x in t..c_max, Real.exp (t - x) * V x
    have hdisc_c2 : Λc_t - hockeyStick c (Real.exp t) ≤
        L_V * h * (1 - Real.exp (t - c_max)) := by
      have h2 := hdisc_c.2; rw [htc_eq] at h2; exact h2
    have hΛc_split : ∀ z : ℝ, (∫ x in z..c_max, Real.exp (z - x) * V x) =
        (∫ x in z..c_max, Real.exp (z - x) * (6 * V_amp * Real.exp (-x / 2))) +
        (∫ x in z..c_max, Real.exp (z - x) * (V_amp * h_prof (κ * x))) := by
      intro z
      have h1 : Continuous (fun x => Real.exp (z - x) * (6 * V_amp * Real.exp (-x / 2))) :=
        (Real.continuous_exp.comp (continuous_const.sub continuous_id)).mul
          (continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.div_const 2)))
      have h2 : Continuous (fun x => Real.exp (z - x) * (V_amp * h_prof (κ * x))) :=
        (Real.continuous_exp.comp (continuous_const.sub continuous_id)).mul
          (continuous_const.mul (hh_cont.comp (continuous_const.mul continuous_id)))
      rw [← intervalIntegral.integral_add (h1.intervalIntegrable z c_max)
        (h2.intervalIntegrable z c_max)]
      exact intervalIntegral.integral_congr fun x _ => by dsimp [V]; ring
    obtain ⟨hta, hden_id, hr1_bds, hr2_bds, hr3_bds⟩ :=
      edgeInvLLR_bounds_all_d hd hα_pos hα_1000 hq0 hq_le hMh ht0 ht_lt
    set a : ℝ := edgeInvLLR p q t
    have ha0 : 0 ≤ a := le_trans ht0 hta
    -- Split into Region 1 (`t ≤ 1/(50 d)`), Region 2 (`1/(50 d) < t ≤ t₂`), Region 3 (`t₂ < t`).
    by_cases ht_r1 : t ≤ 1 / (50 * (d : ℝ))
    · -- **Region 1 (`0 ≤ t ≤ 1 / (50 d)`):** Quadratic `-C(d, 2) A^2` crushes `α_d` linear excess!
      obtain ⟨ha_le, h1ea_le⟩ := hr1_bds ht_r1
      have ha_le_c : a ≤ c_max := by linarith
      set A : ℝ := ∑ i : Fin (M + 1), (v i.val - v (i.val + 1)) *
        max 0 (1 - Real.exp (a - (i.val : ℝ) * h))
      set I_a : ℝ := ∫ x in a..c_max, Real.exp (a - x) * V x
      have hquad : hockeyStick e (Real.exp t) ≤
          ((1 - p) - q * Real.exp t) *
            (1 - (1 - A) ^ d + C2 * (1 - Real.exp (-a)) * v 1 ^ 2) := by
        have hq' := hockeyStick_edgeStep_prodD_le_quad (d := d) hh hp0_lt hq0 hpq hMh hv k hk_lt
        dsimp only [C2]; exact hq'
      have hA_bds : A ≤ I_a ∧ I_a - L_V * h ≤ A :=
        discrete_hockeyStick_at_a_bounds_allD hh hLV_nn ha0 ha_le_c hV_cont hV_anti hV_lip hv hv_eq
      have hIa_le6 : I_a ≤ 6 * V_amp := by
        dsimp [I_a]; rw [hΛc_split a, hIc_eq a]
        have he1 : Real.exp (-a / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have he2 : 0 < Real.exp (a - 3 * c_max / 2) := Real.exp_pos _
        have hib := (hIb_le a a ha0 le_rfl ha_le_c).2
        nlinarith only [hVamp_pos, he1, he2, hib]
      have hIa_le_Λc : I_a ≤ Λc_t := by
        dsimp [I_a, Λc_t]; rw [hΛc_split a, hΛc_split t, hIc_eq a, hIc_eq t]
        have h1 : Real.exp (-a / 2) ≤ Real.exp (-t / 2) := Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp (t - 3 * c_max / 2) ≤ Real.exp (a - 3 * c_max / 2) :=
          Real.exp_le_exp.mpr (by linarith)
        have hib := (hIb_le t a ht0 hta ha_le_c).1
        nlinarith only [hVamp_pos, h1, h2, hib]
      have hIc_a_ge : (38 / 10 : ℝ) * V_amp ≤
          ∫ x in a..c_max, Real.exp (a - x) * (6 * V_amp * Real.exp (-x / 2)) := by
        rw [hIc_eq a]
        have h1 : (39 / 40 : ℝ) ≤ Real.exp (-a / 2) := by linarith [Real.add_one_le_exp (-a / 2)]
        have h2 : Real.exp (a - 3 * c_max / 2) ≤ 1 / (2 : ℝ) ^ 10 :=
          (Real.exp_le_exp.mpr (by push_cast; linarith)).trans (exp_neg_nat_le_inv_two_pow_allD 10)
        have h210 : (1 / (2 : ℝ) ^ 10 : ℝ) ≤ 1 / 40 := by norm_num
        nlinarith only [hVamp_pos, h1, h2, h210]
      have hIb_a_nn : 0 ≤ ∫ x in a..c_max, Real.exp (a - x) * (V_amp * h_prof (κ * x)) :=
        intervalIntegral.integral_nonneg ha_le_c fun x hx => by
          have hkx : κ * x ∈ Set.Icc (0 : ℝ) t₀ :=
            ⟨mul_nonneg hκ_pos.le (le_trans ha0 hx.1),
              le_trans (mul_le_mul_of_nonneg_left hx.2 hκ_pos.le) hκ_cmax⟩
          have hnn := le_trans hhmin.le (hh_bds _ hkx).1
          positivity
      have hA_ge : (37 / 10 : ℝ) * V_amp ≤ A := by
        have : (38 / 10 : ℝ) * V_amp ≤ I_a := by dsimp [I_a]; rw [hΛc_split a]; linarith
        linarith only [this, hA_bds.2, hLVh_r1]
      have hA_nn : 0 ≤ A := by linarith only [hA_ge, hVamp_pos]
      have hA_le6 : A ≤ 6 * V_amp := hA_bds.1.trans hIa_le6
      have hA_le1 : A ≤ 1 := by
        have h1 : V_amp ≤ 2 * α_d := by nlinarith only [hd_ge2, hdVamp_le, hVamp_pos]
        nlinarith only [hA_le6, h1, hα_1000]
      have h1ea_nn : 0 ≤ 1 - Real.exp (-a) := by
        linarith [Real.exp_le_one_iff.mpr (show -a ≤ 0 by linarith)]
      have hpow_le : 1 - (1 - A) ^ d ≤
          (d : ℝ) * A - C2 * A ^ 2 + ((d : ℝ) ^ 3 / 6) * A ^ 3 := by
        dsimp only [C2]
        have h1 := one_sub_pow_tail_le_cubic_allD hA_nn hA_le1 d
        have h2 : (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) / 6 ≤ (d : ℝ) ^ 3 / 6 := by
          have : (d : ℝ) ^ 3 - (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) =
              3 * (d : ℝ) ^ 2 - 2 * (d : ℝ) := by ring
          nlinarith only [this, hd_ge2]
        have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hA_nn 3)
        linarith only [h1, h3]
      have hquad_nn : 0 ≤ 1 - (1 - A) ^ d + C2 * (1 - Real.exp (-a)) * v 1 ^ 2 := by
        have h1 : (1 - A) ^ d ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        have h2 : 0 ≤ C2 * (1 - Real.exp (-a)) * v 1 ^ 2 := by positivity
        linarith
      have hden_le : (1 - p) - q * Real.exp t ≤ 1 - p := by nlinarith only [hq0, Real.exp_pos t]
      have he_le : hockeyStick e (Real.exp t) ≤
          (1 - p) * ((d : ℝ) * A - C2 * A ^ 2 + ((d : ℝ) ^ 3 / 6) * A ^ 3 +
            C2 * (1 - Real.exp (-a)) * v 1 ^ 2) := by
        have h1 := hquad.trans (mul_le_mul_of_nonneg_right hden_le hquad_nn)
        have h2 := mul_le_mul_of_nonneg_left (show 1 - (1 - A) ^ d +
            C2 * (1 - Real.exp (-a)) * v 1 ^ 2 ≤
            (d : ℝ) * A - C2 * A ^ 2 + ((d : ℝ) ^ 3 / 6) * A ^ 3 +
            C2 * (1 - Real.exp (-a)) * v 1 ^ 2 by linarith only [hpow_le]) h1mp_pos.le
        exact h1.trans h2
      have hΛc_le6 : Λc_t ≤ 6 * V_amp := by
        dsimp [Λc_t]; rw [hΛc_split t, hIc_eq t]
        have he1 : Real.exp (-t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have he2 : 0 < Real.exp (t - 3 * c_max / 2) := Real.exp_pos _
        have hib := (hIb_le t t ht0 le_rfl ht_lt.le).2
        nlinarith only [hVamp_pos, he1, he2, hib]
      have hlin_part : (d : ℝ) * (1 - p) * A - Λc_t ≤ 6 * α_d * V_amp := by
        have h1 := mul_le_mul_of_nonneg_left (hA_bds.1.trans hIa_le_Λc) hd1mp_pos.le
        have h2 := mul_le_mul_of_nonneg_left hΛc_le6 hα_pos.le
        linarith only [h1, h2,
          show (d : ℝ) * (1 - p) * Λc_t - Λc_t = α_d * Λc_t by dsimp [α_d]; ring,
          show α_d * (6 * V_amp) = 6 * α_d * V_amp by ring]
      have hneg_quad : -(1 - p) * C2 * A ^ 2 ≤ -13 * α_d * V_amp := by
        have hA_sq : (13 : ℝ) * V_amp ^ 2 ≤ A ^ 2 := by nlinarith only [hA_ge, hVamp_pos]
        have h1 := mul_le_mul_of_nonneg_left hA_sq (show 0 ≤ (1 - p) * C2 by positivity)
        linarith only [h1, h1mp_C2_V2,
          show (1 - p) * C2 * (13 * V_amp ^ 2) = 13 * ((1 - p) * C2 * V_amp ^ 2) by ring]
      have hcub_part : (1 - p) * (((d : ℝ) ^ 3 / 6) * A ^ 3) ≤ α_d * V_amp := by
        have hA3 : A ^ 3 ≤ 216 * V_amp ^ 3 := by
          have := pow_le_pow_left₀ hA_nn hA_le6 3; linarith [show (6 * V_amp) ^ 3 = 216 * V_amp ^ 3
            by ring]
        have h1 : (1 - p) * (((d : ℝ) ^ 3 / 6) * A ^ 3) ≤
            36 * ((1 - p) * (d : ℝ) ^ 3 * V_amp ^ 2) * V_amp := by
          have hm := mul_le_mul_of_nonneg_left hA3 (show 0 ≤ (1 - p) * ((d : ℝ) ^ 3 / 6) by
            positivity)
          linarith only [hm,
            show (1 - p) * ((d : ℝ) ^ 3 / 6) * (216 * V_amp ^ 3) =
              36 * ((1 - p) * (d : ℝ) ^ 3 * V_amp ^ 2) * V_amp by ring]
        have h2 : 36 * ((1 - p) * (d : ℝ) ^ 3 * V_amp ^ 2) * V_amp ≤ 576 * α_d ^ 2 * V_amp := by
          have hm := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcub_scale (by norm_num : (0 : ℝ) ≤ 36)) hVamp_pos.le
          linarith only [hm]
        have h3 : 576 * α_d ^ 2 * V_amp ≤ α_d * V_amp := by
          have hm : 576 * α_d ≤ 1 := by linarith only [hα_1000]
          have hpos : 0 ≤ α_d * V_amp := mul_nonneg hα_pos.le hVamp_pos.le
          have hmul := mul_le_mul_of_nonneg_right hm hpos
          linarith only [hmul,
            show 576 * α_d * (α_d * V_amp) = 576 * α_d ^ 2 * V_amp by ring]
        linarith only [h1, h2, h3]
      have herr_part : (1 - p) * (C2 * (1 - Real.exp (-a)) * v 1 ^ 2) ≤ 4 * α_d * V_amp := by
        have hv2 : v 1 ^ 2 ≤ 64 * V_amp ^ 2 := by nlinarith only [hv1_nn, hv1_le8]
        have h1 : (1 - Real.exp (-a)) * v 1 ^ 2 ≤ 4 * V_amp ^ 2 := by
          nlinarith only [hv2, h1ea_nn, h1ea_le, sq_nonneg V_amp]
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (1 - p) * C2 by positivity)
        linarith only [h2, h1mp_C2_V2,
          show (1 - p) * (C2 * (1 - Real.exp (-a)) * v 1 ^ 2) =
            (1 - p) * C2 * ((1 - Real.exp (-a)) * v 1 ^ 2) by ring,
          show (1 - p) * C2 * (4 * V_amp ^ 2) = 4 * ((1 - p) * C2 * V_amp ^ 2) by ring]
      have hmargin_le : (1 / 8 : ℝ) * α_d * V_amp * c₀ * (1 - Real.exp (t - c_max)) ≤
          (1 / 8 : ℝ) * α_d * V_amp := by
        have h1 : c₀ * (1 - Real.exp (t - c_max)) ≤ 1 := by
          nlinarith only [hc₀_pos, hc₀_le1, h1et_nn, h1et_le1]
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (1 / 8 : ℝ) * α_d * V_amp by positivity)
        linarith only [h2]
      have hLV_le : L_V * h * (1 - Real.exp (t - c_max)) ≤ (1 / 16 : ℝ) * α_d * V_amp := by
        have h1 : L_V * h ≤ (1 / 16 : ℝ) * α_d * V_amp := by
          have ha := mul_le_mul_of_nonneg_left hc₀_le1
            (show 0 ≤ (1 / 16 : ℝ) * α_d * V_amp by positivity)
          linarith only [hLVh_c0, ha]
        have h2 := mul_le_mul_of_nonneg_left h1et_le1 (show 0 ≤ L_V * h by positivity)
        linarith only [h1, h2]
      have hexp_e : (1 - p) * ((d : ℝ) * A - C2 * A ^ 2 + ((d : ℝ) ^ 3 / 6) * A ^ 3 +
            C2 * (1 - Real.exp (-a)) * v 1 ^ 2) =
          (d : ℝ) * (1 - p) * A + (-(1 - p) * C2 * A ^ 2) +
          (1 - p) * (((d : ℝ) ^ 3 / 6) * A ^ 3) +
          (1 - p) * (C2 * (1 - Real.exp (-a)) * v 1 ^ 2) := by ring
      have hpos_aV : 0 ≤ α_d * V_amp := by positivity
      linarith only [he_le, hexp_e, hlin_part, hneg_quad, hcub_part, herr_part,
        hdisc_c2, hmargin_le, hLV_le, hpos_aV]
    · push Not at ht_r1
      by_cases ht_r2 : t ≤ t₂
      · -- **Region 2 (`1 / (50 d) < t ≤ t₂`):** Core contraction swamps `O(α_d)`!
        obtain ⟨hcontr, ha_lt_c⟩ := hr2_bds ht_r1.le (by linarith)
        set A : ℝ := ∑ i : Fin (M + 1), (v i.val - v (i.val + 1)) *
          max 0 (1 - Real.exp (a - (i.val : ℝ) * h))
        set I_a : ℝ := ∫ x in a..c_max, Real.exp (a - x) * V x
        have hquad : hockeyStick e (Real.exp t) ≤
            ((1 - p) - q * Real.exp t) *
              (1 - (1 - A) ^ d + C2 * (1 - Real.exp (-a)) * v 1 ^ 2) := by
          have hq' := hockeyStick_edgeStep_prodD_le_quad (d := d) hh hp0_lt hq0 hpq hMh hv k hk_lt
          dsimp only [C2]; exact hq'
        have hA_bds : A ≤ I_a ∧ I_a - L_V * h ≤ A :=
          discrete_hockeyStick_at_a_bounds_allD hh hLV_nn ha0 ha_lt_c.le hV_cont hV_anti hV_lip
            hv hv_eq
        have hIa_le6 : I_a ≤ 6 * V_amp := by
          dsimp [I_a]; rw [hΛc_split a, hIc_eq a]
          have he1 : Real.exp (-a / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have he2 : 0 < Real.exp (a - 3 * c_max / 2) := Real.exp_pos _
          have hib := (hIb_le a a ha0 le_rfl ha_lt_c.le).2
          nlinarith only [hVamp_pos, he1, he2, hib]
        have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i _ =>
          mul_nonneg (by linarith [(hv.anti i.val (by omega)).2]) (le_max_left _ _)
        have hA_le1 : A ≤ 1 := by
          have h1 : V_amp ≤ 2 * α_d := by nlinarith only [hd_ge2, hdVamp_le, hVamp_pos]
          nlinarith only [hA_bds.1, hIa_le6, h1, hα_1000]
        have h1ea_nn : 0 ≤ 1 - Real.exp (-a) := by
          linarith [Real.exp_le_one_iff.mpr (show -a ≤ 0 by linarith)]
        have h1ea_le1 : 1 - Real.exp (-a) ≤ 1 := by linarith [Real.exp_pos (-a)]
        have hquad_nn : 0 ≤ 1 - (1 - A) ^ d + C2 * (1 - Real.exp (-a)) * v 1 ^ 2 := by
          have h1 : (1 - A) ^ d ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
          have h2 : 0 ≤ C2 * (1 - Real.exp (-a)) * v 1 ^ 2 := by positivity
          linarith
        have hbern : 1 - (1 - A) ^ d ≤ (d : ℝ) * A := by
          linarith only [bernoulli_ge_allD hA_nn hA_le1 d]
        have he_le : hockeyStick e (Real.exp t) ≤
            (d : ℝ) * (1 - p) * I_a + (1 - p) * C2 * v 1 ^ 2 := by
          have hden_le : (1 - p) - q * Real.exp t ≤ 1 - p := by nlinarith only [hq0, Real.exp_pos t]
          have h1 := hquad.trans (mul_le_mul_of_nonneg_right hden_le hquad_nn)
          have h2 : 1 - (1 - A) ^ d + C2 * (1 - Real.exp (-a)) * v 1 ^ 2 ≤
              (d : ℝ) * I_a + C2 * v 1 ^ 2 := by
            have ha := mul_le_mul_of_nonneg_left hA_bds.1 hd_pos.le
            have hb := mul_le_mul_of_nonneg_right h1ea_le1 (show 0 ≤ C2 * v 1 ^ 2 by positivity)
            linarith only [hbern, ha, hb,
              show C2 * (1 - Real.exp (-a)) * v 1 ^ 2 = (1 - Real.exp (-a)) * (C2 * v 1 ^ 2) by
                ring]
          have h3 := mul_le_mul_of_nonneg_left h2 h1mp_pos.le
          linarith only [h1, h3]
        -- Core decay: `d (1 - p) I_c(a) - I_c(t) ≤ -(1 / 500) V_amp e^{-t₂ / 2}`.
        have hcore_dec : (d : ℝ) * (1 - p) * (∫ x in a..c_max, Real.exp (a - x) *
              (6 * V_amp * Real.exp (-x / 2))) -
            (∫ x in t..c_max, Real.exp (t - x) * (6 * V_amp * Real.exp (-x / 2))) ≤
            -(1 / 500 : ℝ) * V_amp * Real.exp (-t₂ / 2) := by
          rw [hIc_eq a, hIc_eq t]
          have hea_split : Real.exp (-a / 2) = Real.exp (-t / 2) * Real.exp (-(a - t) / 2) := by
            rw [← Real.exp_add]; congr 1; ring
          have het_tail : Real.exp (t - 3 * c_max / 2) =
              Real.exp (-t / 2) * Real.exp ((3 / 2 : ℝ) * (t - c_max)) := by
            rw [← Real.exp_add]; congr 1; ring
          have htail_le : Real.exp ((3 / 2 : ℝ) * (t - c_max)) ≤ 1 / 2000 := by
            have h1 : Real.exp ((3 / 2 : ℝ) * (t - c_max)) ≤ Real.exp (-(15 : ℕ)) :=
              Real.exp_le_exp.mpr (by push_cast; linarith)
            have h2 := h1.trans (exp_neg_nat_le_inv_two_pow_allD 15)
            have h3 : (1 / (2 : ℝ) ^ 15 : ℝ) ≤ 1 / 2000 := by norm_num
            linarith
          have hd1p_le : (d : ℝ) * (1 - p) ≤ 1001 / 1000 := by linarith
          have hcoef : (d : ℝ) * (1 - p) * Real.exp (-(a - t) / 2) - 1 +
              Real.exp ((3 / 2 : ℝ) * (t - c_max)) ≤ -(1 / 2000 : ℝ) := by
            nlinarith only [hd1p_le, hcontr, htail_le, Real.exp_pos (-(a - t) / 2)]
          have het_ge : Real.exp (-t₂ / 2) ≤ Real.exp (-t / 2) :=
            Real.exp_le_exp.mpr (by linarith)
          rw [hea_split, het_tail]
          have hdrop : 0 ≤ (d : ℝ) * (1 - p) * Real.exp (a - 3 * c_max / 2) := by positivity
          have h1 : (d : ℝ) * (1 - p) * (Real.exp (-t / 2) * Real.exp (-(a - t) / 2) -
                Real.exp (a - 3 * c_max / 2)) -
              (Real.exp (-t / 2) - Real.exp (-t / 2) * Real.exp ((3 / 2 : ℝ) * (t - c_max))) ≤
              -(1 / 2000 : ℝ) * Real.exp (-t / 2) := by
            have hm := mul_le_mul_of_nonneg_left hcoef (Real.exp_pos (-t / 2)).le
            linarith only [hm, hdrop,
              show (d : ℝ) * (1 - p) * (Real.exp (-t / 2) * Real.exp (-(a - t) / 2) -
                Real.exp (a - 3 * c_max / 2)) -
                (Real.exp (-t / 2) - Real.exp (-t / 2) * Real.exp ((3 / 2 : ℝ) * (t - c_max))) =
                Real.exp (-t / 2) * ((d : ℝ) * (1 - p) * Real.exp (-(a - t) / 2) - 1 +
                  Real.exp ((3 / 2 : ℝ) * (t - c_max))) -
                (d : ℝ) * (1 - p) * Real.exp (a - 3 * c_max / 2) by ring,
              show Real.exp (-t / 2) * (-(1 / 2000 : ℝ)) =
                -(1 / 2000 : ℝ) * Real.exp (-t / 2) by ring]
          have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * V_amp by positivity)
          have h3 := mul_le_mul_of_nonneg_left het_ge (show 0 ≤ (1 / 500 : ℝ) * V_amp by positivity)
          linarith only [h2, h3,
            show (d : ℝ) * (1 - p) * (4 * V_amp * (Real.exp (-t / 2) * Real.exp (-(a - t) / 2) -
              Real.exp (a - 3 * c_max / 2))) -
              4 * V_amp * (Real.exp (-t / 2) -
                Real.exp (-t / 2) * Real.exp ((3 / 2 : ℝ) * (t - c_max))) =
              4 * V_amp * ((d : ℝ) * (1 - p) * (Real.exp (-t / 2) * Real.exp (-(a - t) / 2) -
                Real.exp (a - 3 * c_max / 2)) -
                (Real.exp (-t / 2) - Real.exp (-t / 2) * Real.exp ((3 / 2 : ℝ) * (t - c_max))))
              by ring,
            show 4 * V_amp * (-(1 / 2000 : ℝ) * Real.exp (-t / 2)) =
              -((1 / 500 : ℝ) * V_amp * Real.exp (-t / 2)) by ring,
            show -(1 / 500 : ℝ) * V_amp * Real.exp (-t₂ / 2) =
              -((1 / 500 : ℝ) * V_amp * Real.exp (-t₂ / 2)) by ring]
        have hbulk_ex : (d : ℝ) * (1 - p) * (∫ x in a..c_max, Real.exp (a - x) *
              (V_amp * h_prof (κ * x))) -
            (∫ x in t..c_max, Real.exp (t - x) * (V_amp * h_prof (κ * x))) ≤
            2 * α_d * V_amp := by
          have hib := hIb_le t a ht0 hta ha_lt_c.le
          have h1 := mul_le_mul_of_nonneg_left hib.1 hd1mp_pos.le
          have h2 := mul_le_mul_of_nonneg_left hib.2 hα_pos.le
          linarith only [h1, h2,
            show (d : ℝ) * (1 - p) *
                (∫ x in t..c_max, Real.exp (t - x) * (V_amp * h_prof (κ * x))) -
              (∫ x in t..c_max, Real.exp (t - x) * (V_amp * h_prof (κ * x))) =
              α_d * (∫ x in t..c_max, Real.exp (t - x) * (V_amp * h_prof (κ * x))) by
                dsimp [α_d]; ring,
            show α_d * (2 * V_amp) = 2 * α_d * V_amp by ring]
        have hV2 : (1 - p) * C2 * v 1 ^ 2 ≤ 64 * α_d * V_amp := by
          have hv2 : v 1 ^ 2 ≤ 64 * V_amp ^ 2 := by nlinarith only [hv1_nn, hv1_le8]
          have h2 := mul_le_mul_of_nonneg_left hv2 (show 0 ≤ (1 - p) * C2 by positivity)
          linarith only [h2, h1mp_C2_V2,
            show (1 - p) * C2 * (64 * V_amp ^ 2) = 64 * ((1 - p) * C2 * V_amp ^ 2) by ring]
        have hcomb : (d : ℝ) * (1 - p) * I_a - Λc_t + (1 - p) * C2 * v 1 ^ 2 ≤
            -(1 / 500 : ℝ) * V_amp * Real.exp (-t₂ / 2) + 66 * α_d * V_amp := by
          dsimp [I_a, Λc_t]; rw [hΛc_split a, hΛc_split t]
          linarith only [hcore_dec, hbulk_ex, hV2,
            show (d : ℝ) * (1 - p) *
              ((∫ x in a..c_max, Real.exp (a - x) * (6 * V_amp * Real.exp (-x / 2))) +
                (∫ x in a..c_max, Real.exp (a - x) * (V_amp * h_prof (κ * x)))) -
              ((∫ x in t..c_max, Real.exp (t - x) * (6 * V_amp * Real.exp (-x / 2))) +
                (∫ x in t..c_max, Real.exp (t - x) * (V_amp * h_prof (κ * x)))) =
              ((d : ℝ) * (1 - p) * (∫ x in a..c_max, Real.exp (a - x) * (6 * V_amp *
                Real.exp (-x / 2))) -
                (∫ x in t..c_max, Real.exp (t - x) * (6 * V_amp * Real.exp (-x / 2)))) +
              ((d : ℝ) * (1 - p) * (∫ x in a..c_max, Real.exp (a - x) * (V_amp * h_prof (κ * x))) -
                (∫ x in t..c_max, Real.exp (t - x) * (V_amp * h_prof (κ * x)))) by ring]
        have hLV_r2 : L_V * h * (1 - Real.exp (t - c_max)) ≤ V_amp * Real.exp (-t₂ / 2) / 1000 := by
          have h1 := mul_le_mul_of_nonneg_left h1et_le1 (show 0 ≤ L_V * h by positivity)
          linarith only [h1, hLVh_t2]
        have hmargin_r2 : (1 / 8 : ℝ) * α_d * V_amp * c₀ * (1 - Real.exp (t - c_max)) ≤
            (1 / 8 : ℝ) * α_d * V_amp := by
          have h1 : c₀ * (1 - Real.exp (t - c_max)) ≤ 1 := by
            nlinarith only [hc₀_pos, hc₀_le1, h1et_nn, h1et_le1]
          have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (1 / 8 : ℝ) * α_d * V_amp by positivity)
          linarith only [h2]
        have hsmall : 66 * α_d * V_amp + (1 / 8 : ℝ) * α_d * V_amp ≤
            (1 / 1000 : ℝ) * V_amp * Real.exp (-t₂ / 2) := by
          have h1 := mul_le_mul_of_nonneg_left hα_t2
            (show 0 ≤ (66 + 1 / 8 : ℝ) * V_amp by positivity)
          have hnn : 0 ≤ V_amp * Real.exp (-t₂ / 2) := by positivity
          linarith only [h1, hnn,
            show (66 + 1 / 8 : ℝ) * V_amp * α_d =
              66 * α_d * V_amp + (1 / 8 : ℝ) * α_d * V_amp by ring,
            show (66 + 1 / 8 : ℝ) * V_amp * (Real.exp (-t₂ / 2) / 100000) =
              ((66 + 1 / 8 : ℝ) / 100000) * (V_amp * Real.exp (-t₂ / 2)) by ring]
        linarith only [he_le, hcomb, hdisc_c2, hLV_r2, hmargin_r2, hsmall,
          show -(1 / 500 : ℝ) * V_amp * Real.exp (-t₂ / 2) +
            V_amp * Real.exp (-t₂ / 2) / 1000 +
            (1 / 1000 : ℝ) * V_amp * Real.exp (-t₂ / 2) = 0 by ring]
      · -- **Region 3 (`t₂ < t < c_max`):** Continuous convolution + cubic remainder + telescoping!
        push Not at ht_r2
        have hcont_bd := hockeyStick_edgeStep_prodD_le_cont hd hh hp0_lt hq0 hpq hMh hV_cont
          hV'_cont hV_deriv hV0_dm1 hV_anti (fun u hu => (hV'_bds u hu).2) hv hv_eq k hk_lt
        dsimp only at hcont_bd
        by_cases ha_ge : c_max ≤ a
        · -- **Case 3A (`c_max ≤ a`):** Exact `(1 - e^{t - c_max})` factor on both sides!
          have he_le : hockeyStick e (Real.exp t) ≤
              ((1 - p) - q * Real.exp t) * C2 * v 1 ^ 2 := hcont_bd.1 ha_ge
          rw [hden_id] at he_le
          have hΛ_ge : V_amp * h_min * (1 - Real.exp (t - c_max)) ≤ Λc_t := by
            have hc_l : Continuous (fun x : ℝ => Real.exp (t - x) * (V_amp * h_min)) :=
              (Real.continuous_exp.comp (continuous_const.sub continuous_id)).mul continuous_const
            have hc_r : Continuous (fun x : ℝ => Real.exp (t - x) * V x) :=
              (Real.continuous_exp.comp (continuous_const.sub continuous_id)).mul hV_cont
            have hle : (∫ x in t..c_max, Real.exp (t - x) * (V_amp * h_min)) ≤ Λc_t :=
              intervalIntegral.integral_mono_on ht_lt.le
                (hc_l.intervalIntegrable t c_max) (hc_r.intervalIntegrable t c_max)
                fun x hx => mul_le_mul_of_nonneg_left
                  (hV_floor x ⟨le_trans ht0 hx.1, hx.2⟩) (Real.exp_pos _).le
            have hint_e : (∫ x in t..c_max, Real.exp (t - x) * (V_amp * h_min)) =
                V_amp * h_min * (1 - Real.exp (t - c_max)) := by
              rw [intervalIntegral.integral_mul_const]
              have hd' : ∀ x ∈ Set.uIcc t c_max,
                  HasDerivAt (fun y => -Real.exp (t - y)) (Real.exp (t - x)) x := fun x _ =>
                (((hasDerivAt_const x t).sub (hasDerivAt_id' x)).exp.neg).congr_deriv
                  (by simp only [Pi.sub_apply]; ring)
              rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd'
                ((Real.continuous_exp.comp (continuous_const.sub continuous_id)).intervalIntegrable
                  _ _), sub_self, Real.exp_zero]; ring
            rw [hint_e] at hle; exact hle
          have hv2 : (1 - p) * C2 * v 1 ^ 2 ≤ 64 * α_d * V_amp := by
            have hsq : v 1 ^ 2 ≤ 64 * V_amp ^ 2 := by nlinarith only [hv1_nn, hv1_le8]
            have h2 := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (1 - p) * C2 by positivity)
            linarith only [h2, h1mp_C2_V2,
              show (1 - p) * C2 * (64 * V_amp ^ 2) = 64 * ((1 - p) * C2 * V_amp ^ 2) by ring]
          have hdom : 64 * α_d * V_amp + (1 / 16 : ℝ) * α_d * V_amp * c₀ +
              (1 / 8 : ℝ) * α_d * V_amp * c₀ ≤ V_amp * h_min := by
            have h1 : 64 * α_d * V_amp ≤ (1 / 8 : ℝ) * V_amp * h_min := by
              have hm := mul_le_mul_of_nonneg_left hα_hmin (show 0 ≤ 64 * V_amp by positivity)
              linarith only [hm, show 64 * V_amp * α_d = 64 * α_d * V_amp by ring,
                show 64 * V_amp * (h_min / 512) = (1 / 8 : ℝ) * V_amp * h_min by ring]
            have h2 : (3 / 16 : ℝ) * α_d * V_amp * c₀ ≤ (3 / 16 : ℝ) * V_amp * h_min := by
              have ha : α_d * c₀ ≤ h_min := by nlinarith only [hα_pos, hα_1000, hc₀_pos, hc₀_le_hm]
              have hm := mul_le_mul_of_nonneg_left ha (show 0 ≤ (3 / 16 : ℝ) * V_amp by positivity)
              linarith only [hm]
            have hpos_Vh : 0 ≤ V_amp * h_min := by positivity
            linarith only [h1, h2, hpos_Vh]
          have hstep1 : (1 - p) * (1 - Real.exp (t - c_max)) * C2 * v 1 ^ 2 ≤
              (64 * α_d * V_amp) * (1 - Real.exp (t - c_max)) := by
            have hrew : (1 - p) * (1 - Real.exp (t - c_max)) * C2 * v 1 ^ 2 =
                ((1 - p) * C2 * v 1 ^ 2) * (1 - Real.exp (t - c_max)) := by ring
            rw [hrew]; exact mul_le_mul_of_nonneg_right hv2 h1et_nn
          have hstep2 := mul_le_mul_of_nonneg_right hLVh_c0 h1et_nn
          have hstep3 := mul_le_mul_of_nonneg_right hdom h1et_nn
          rw [add_mul, add_mul] at hstep3
          linarith only [he_le, hΛ_ge, hstep1, hstep2, hstep3, hdisc_c2]
        · -- **Case 3B (`a < c_max`):** Pointwise Volterra drift + cubic remainder + telescoping!
          push Not at ha_ge
          have he_le : hockeyStick e (Real.exp t) ≤
              ((1 - p) - q * Real.exp t) *
                (∫ z in a..c_max, Real.exp (a - z) *
                  (contConvTailD d V V' z + 2 * (d : ℝ) ^ 3 * V 0 ^ 3)) +
              Real.exp (t - c_max) * C2 * v 1 ^ 2 := hcont_bd.2 ha_ge
          obtain ⟨hr3_gap, htail_gap⟩ := hr3_bds t₂ ht₂_ge ht_r2.le hq_t₂
          set s_eff : ℝ := s_p - 4 * Real.exp (-t₂)
          have hse_le_at : s_eff ≤ a - t := hr3_gap
          have hse_ge : (1 / 2 : ℝ) ≤ s_eff := by
            have h1 : Real.exp (-t₂) ≤ 1 / (2 : ℝ) ^ 10 :=
              (Real.exp_le_exp.mpr (by push_cast; linarith)).trans
                (exp_neg_nat_le_inv_two_pow_allD 10)
            have h2 : 4 * (1 / (2 : ℝ) ^ 10 : ℝ) ≤ 1 / 10 := by norm_num
            dsimp [s_eff]; linarith
          have hse_le_sp : s_eff ≤ s_p := by dsimp [s_eff]; linarith [Real.exp_pos (-t₂)]
          have hse_gap : s_p - s_eff ≤ 4 * Real.exp (-t₂) := by dsimp [s_eff]; linarith
          have hU_cont : Continuous (contConvTailD d V V') :=
            continuous_contConvTailD d hV_cont hV'_cont
          have hG_nn : ∀ z ∈ Set.Icc (0 : ℝ) c_max,
              0 ≤ contConvTailD d V V' z + 2 * (d : ℝ) ^ 3 * V 0 ^ 3 := by
            intro z hz
            unfold contConvTailD
            have hVz : 0 ≤ V z := le_trans (by positivity) (hV_floor z hz)
            have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..z, V (z - u) * (-V' u) :=
              intervalIntegral.integral_nonneg hz.1 fun u hu =>
                mul_nonneg (le_trans (by positivity) (hV_floor (z - u) ⟨by linarith [hu.2],
                  by linarith [hu.1, hz.2]⟩))
                  (by linarith [(hV'_bds u ⟨hu.1, le_trans hu.2 hz.2⟩).2])
            -- Check `(d : ℝ) - C2 * V 0 ≥ 0`: `C2 * V 0 ≤ 4 d (d-1) V_amp ≤ 16 d α_d ≤ d`.
            have hC2V0 : ((d : ℝ) * ((d : ℝ) - 1) / 2) * V 0 ≤ (d : ℝ) := by
              have hC2_nn : 0 ≤ (d : ℝ) * ((d : ℝ) - 1) / 2 := hC2_pos.le
              have h1 : ((d : ℝ) * ((d : ℝ) - 1) / 2) * V 0 ≤
                  4 * ((d : ℝ) - 1) * ((d : ℝ) * V_amp) := by
                have hm := mul_le_mul_of_nonneg_left hV0_le8 hC2_nn
                linarith only [hm]
              have h2 : 4 * ((d : ℝ) - 1) * ((d : ℝ) * V_amp) ≤ 16 * ((d : ℝ) - 1) * α_d := by
                have hm := mul_le_mul_of_nonneg_left hdVamp_le (show 0 ≤ 4 * ((d : ℝ) - 1) by
                  positivity)
                linarith only [hm]
              nlinarith only [h1, h2, hα_1000, hd_ge2]
            have hcub_nn : 0 ≤ 2 * (d : ℝ) ^ 3 * V 0 ^ 3 := by positivity
            have hC2_nn : 0 ≤ (d : ℝ) * ((d : ℝ) - 1) / 2 := hC2_pos.le
            nlinarith only [hC2V0, hVz, hC2_nn, hint_nn, hcub_nn]
          have hconv_nn : 0 ≤ ∫ z in a..c_max, Real.exp (a - z) *
              (contConvTailD d V V' z + 2 * (d : ℝ) ^ 3 * V 0 ^ 3) :=
            intervalIntegral.integral_nonneg ha_ge.le fun z hz =>
              mul_nonneg (Real.exp_pos _).le (hG_nn z ⟨le_trans ha0 hz.1, hz.2⟩)
          have he_le1 : hockeyStick e (Real.exp t) ≤
              (1 - p) * (∫ z in a..c_max, Real.exp (a - z) *
                (contConvTailD d V V' z + 2 * (d : ℝ) ^ 3 * V 0 ^ 3)) +
              Real.exp (t - c_max) * C2 * v 1 ^ 2 := by
            have hden_le : (1 - p) - q * Real.exp t ≤ 1 - p := by
              nlinarith only [hq0, Real.exp_pos t]
            linarith only [he_le, mul_le_mul_of_nonneg_right hden_le hconv_nn]
          set Δa : ℝ := a - t
          have hmid_ge : t ≤ c_max - Δa := by dsimp [Δa]; linarith
          have hmid_le : c_max - Δa ≤ c_max := by dsimp [Δa]; linarith
          have hshift_U : (∫ z in a..c_max, Real.exp (a - z) *
                (contConvTailD d V V' z + 2 * (d : ℝ) ^ 3 * V 0 ^ 3)) =
              ∫ x in t..(c_max - Δa), Real.exp (t - x) *
                (contConvTailD d V V' (x + Δa) + 2 * (d : ℝ) ^ 3 * V 0 ^ 3) := by
            have h1 := intervalIntegral.integral_comp_add_right
              (fun z => Real.exp (a - z) *
                (contConvTailD d V V' z + 2 * (d : ℝ) ^ 3 * V 0 ^ 3)) Δa
              (a := t) (b := c_max - Δa)
            rw [show t + Δa = a by dsimp [Δa]; ring, sub_add_cancel] at h1
            rw [← h1]
            exact intervalIntegral.integral_congr fun x _ => by
              rw [show a - (x + Δa) = t - x by dsimp [Δa]; ring]
          have hceV : Continuous (fun x => Real.exp (t - x) * V x) :=
            (Real.continuous_exp.comp (continuous_const.sub continuous_id)).mul hV_cont
          have hΛ_split : Λc_t =
              (∫ x in t..(c_max - Δa), Real.exp (t - x) * V x) +
              (∫ x in (c_max - Δa)..c_max, Real.exp (t - x) * V x) :=
            (intervalIntegral.integral_add_adjacent_intervals
              (hceV.intervalIntegrable t (c_max - Δa))
              (hceV.intervalIntegrable (c_max - Δa) c_max)).symm
          -- Bound the cubic remainder `(1 - p) * 2 * d^3 * V 0 ^ 3 ≤ (1 / 16) * α_d * V_amp * c₀`!
          have hcub_rem : (1 - p) * (2 * (d : ℝ) ^ 3 * V 0 ^ 3) ≤
              (1 / 16 : ℝ) * α_d * V_amp * c₀ := by
            have hV03 : V 0 ^ 3 ≤ 512 * V_amp ^ 3 := by
              have := pow_le_pow_left₀ hV0_nn hV0_le8 3
              linarith [show (8 * V_amp) ^ 3 = 512 * V_amp ^ 3 by ring]
            have h1 : (1 - p) * (2 * (d : ℝ) ^ 3 * V 0 ^ 3) ≤
                1024 * ((1 - p) * (d : ℝ) ^ 3 * V_amp ^ 2) * V_amp := by
              have hm := mul_le_mul_of_nonneg_left hV03
                (show 0 ≤ (1 - p) * (2 * (d : ℝ) ^ 3) by positivity)
              linarith only [hm,
                show (1 - p) * (2 * (d : ℝ) ^ 3) * (512 * V_amp ^ 3) =
                  1024 * ((1 - p) * (d : ℝ) ^ 3 * V_amp ^ 2) * V_amp by ring]
            have h2 : 1024 * ((1 - p) * (d : ℝ) ^ 3 * V_amp ^ 2) * V_amp ≤
                16384 * α_d ^ 2 * V_amp := by
              have hm := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hcub_scale (by norm_num : (0 : ℝ) ≤ 1024)) hVamp_pos.le
              linarith only [hm]
            have h3 : 16384 * α_d ^ 2 * V_amp ≤ (1 / 16 : ℝ) * α_d * V_amp * c₀ := by
              have hm := mul_le_mul_of_nonneg_left hα_cub
                (show 0 ≤ 16384 * α_d * V_amp by positivity)
              linarith only [hm,
                show 16384 * α_d * V_amp * α_d = 16384 * α_d ^ 2 * V_amp by ring,
                show 16384 * α_d * V_amp * (c₀ / 262144) = (1 / 16 : ℝ) * α_d * V_amp * c₀ by ring]
            linarith only [h1, h2, h3]
          -- Piece 1: Pointwise Volterra drift + cubic remainder on `[t, c_max - Δa]`!
          have hceG : Continuous (fun x => Real.exp (t - x) *
              (contConvTailD d V V' (x + Δa) + 2 * (d : ℝ) ^ 3 * V 0 ^ 3)) :=
            (Real.continuous_exp.comp (continuous_const.sub continuous_id)).mul
              ((hU_cont.comp (continuous_id.add continuous_const)).add continuous_const)
          have hJ1_diff : (1 - p) * (∫ x in t..(c_max - Δa), Real.exp (t - x) *
                (contConvTailD d V V' (x + Δa) + 2 * (d : ℝ) ^ 3 * V 0 ^ 3)) -
              (∫ x in t..(c_max - Δa), Real.exp (t - x) * V x) ≤
              -(3 / 16 : ℝ) * α_d * V_amp * c₀ * (1 - Real.exp (a - c_max)) := by
            have hceG' : Continuous (fun x => (1 - p) * (Real.exp (t - x) *
                (contConvTailD d V V' (x + Δa) + 2 * (d : ℝ) ^ 3 * V 0 ^ 3))) :=
              continuous_const.mul hceG
            rw [← intervalIntegral.integral_const_mul,
              ← intervalIntegral.integral_sub (hceG'.intervalIntegrable _ _)
                (hceV.intervalIntegrable _ _)]
            have hle : (∫ x in t..(c_max - Δa),
                  ((1 - p) * (Real.exp (t - x) * (contConvTailD d V V' (x + Δa) +
                    2 * (d : ℝ) ^ 3 * V 0 ^ 3)) - Real.exp (t - x) * V x)) ≤
                ∫ x in t..(c_max - Δa),
                  Real.exp (t - x) * (-(3 / 16 : ℝ) * α_d * V_amp * c₀) := by
              refine intervalIntegral.integral_mono_on hmid_ge
                (((continuous_const.mul hceG).sub hceV).intervalIntegrable _ _)
                (((Real.continuous_exp.comp (continuous_const.sub continuous_id)).mul
                  continuous_const).intervalIntegrable _ _) fun x hx => ?_
              have hanti_U : contConvTailD d V V' (x + Δa) ≤ contConvTailD d V V' (x + s_eff) :=
                contConvTailD_anti hd hV_cont hV'_cont hV_deriv hV0_dm1 hV_anti
                  (fun u hu => (hV'_bds u hu).2) (by linarith [hx.1]) (by linarith)
                  (by linarith [hx.2])
              have hdrift : (1 - p) * contConvTailD d V V' (x + s_eff) - V x ≤
                  -(1 / 4 : ℝ) * α_d * V_amp * η_V :=
                region3_pointwise_volterra_drift_all_d hd ht₀ hM1 hM2 hη hh_cont hh'_cont
                  hh_deriv (fun u hu => ⟨le_trans hhmin.le (hh_bds u hu).1, (hh_bds u hu).2⟩)
                  hh'_bds hh'_lip hvol hα_pos hα_1000 ht₂_ge hc_pos hse_ge hse_le_sp hse_gap
                  hκ_cmax ht₂_core ht₂_shift hα_vol (by linarith [hx.1]) (by linarith [hx.2])
              have hpt : (1 - p) * (contConvTailD d V V' (x + Δa) +
                    2 * (d : ℝ) ^ 3 * V 0 ^ 3) - V x ≤
                  -(3 / 16 : ℝ) * α_d * V_amp * c₀ := by
                have h1 := mul_le_mul_of_nonneg_left hanti_U h1mp_pos.le
                have h2 : -(1 / 4 : ℝ) * α_d * V_amp * η_V ≤ -(1 / 4 : ℝ) * α_d * V_amp * c₀ := by
                  have hm := mul_le_mul_of_nonneg_left hc₀_le_η
                    (show 0 ≤ (1 / 4 : ℝ) * α_d * V_amp by positivity)
                  linarith only [hm]
                linarith only [h1, h2, hdrift, hcub_rem]
              have hmul := mul_le_mul_of_nonneg_left hpt (Real.exp_pos (t - x)).le
              linarith only [hmul,
                show (1 - p) * (Real.exp (t - x) * (contConvTailD d V V' (x + Δa) +
                  2 * (d : ℝ) ^ 3 * V 0 ^ 3)) - Real.exp (t - x) * V x =
                  Real.exp (t - x) * ((1 - p) * (contConvTailD d V V' (x + Δa) +
                    2 * (d : ℝ) ^ 3 * V 0 ^ 3) - V x) by ring]
            have heval : (∫ x in t..(c_max - Δa),
                  Real.exp (t - x) * (-(3 / 16 : ℝ) * α_d * V_amp * c₀)) =
                -(3 / 16 : ℝ) * α_d * V_amp * c₀ * (1 - Real.exp (a - c_max)) := by
              rw [intervalIntegral.integral_mul_const]
              have hd' : ∀ x ∈ Set.uIcc t (c_max - Δa),
                  HasDerivAt (fun y => -Real.exp (t - y)) (Real.exp (t - x)) x := fun x _ =>
                (((hasDerivAt_const x t).sub (hasDerivAt_id' x)).exp.neg).congr_deriv
                  (by simp only [Pi.sub_apply]; ring)
              rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd'
                ((Real.continuous_exp.comp (continuous_const.sub continuous_id)).intervalIntegrable
                  _ _), sub_self, Real.exp_zero, show t - (c_max - Δa) = a - c_max by
                    dsimp [Δa]; ring]; ring
            rw [heval] at hle; exact hle
          -- Piece 2: Tail integral `J₂` absorbs `e^{t - c_max} C2 v_1^2` AND telescopes!
          have hJ2_ge : V_amp * h_min * (Real.exp (a - c_max) - Real.exp (t - c_max)) ≤
              ∫ x in (c_max - Δa)..c_max, Real.exp (t - x) * V x := by
            have hc_l : Continuous (fun x : ℝ => Real.exp (t - x) * (V_amp * h_min)) :=
              (Real.continuous_exp.comp (continuous_const.sub continuous_id)).mul continuous_const
            have hle : (∫ x in (c_max - Δa)..c_max, Real.exp (t - x) * (V_amp * h_min)) ≤
                ∫ x in (c_max - Δa)..c_max, Real.exp (t - x) * V x :=
              intervalIntegral.integral_mono_on hmid_le
                (hc_l.intervalIntegrable _ _) (hceV.intervalIntegrable _ _)
                fun x hx => mul_le_mul_of_nonneg_left
                  (hV_floor x ⟨le_trans (le_trans ht0 hmid_ge) hx.1, hx.2⟩) (Real.exp_pos _).le
            have heval : (∫ x in (c_max - Δa)..c_max, Real.exp (t - x) * (V_amp * h_min)) =
                V_amp * h_min * (Real.exp (a - c_max) - Real.exp (t - c_max)) := by
              rw [intervalIntegral.integral_mul_const]
              have hd' : ∀ x ∈ Set.uIcc (c_max - Δa) c_max,
                  HasDerivAt (fun y => -Real.exp (t - y)) (Real.exp (t - x)) x := fun x _ =>
                (((hasDerivAt_const x t).sub (hasDerivAt_id' x)).exp.neg).congr_deriv
                  (by simp only [Pi.sub_apply]; ring)
              rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd'
                ((Real.continuous_exp.comp (continuous_const.sub continuous_id)).intervalIntegrable
                  _ _), show t - (c_max - Δa) = a - c_max by dsimp [Δa]; ring]; ring
            rw [heval] at hle; exact hle
          have htail_nn : 0 ≤ Real.exp (a - c_max) - Real.exp (t - c_max) :=
            le_trans (by positivity) htail_gap
          have hJ2_half1 : Real.exp (t - c_max) * C2 * v 1 ^ 2 ≤
              (1 / 2 : ℝ) * V_amp * h_min * (Real.exp (a - c_max) - Real.exp (t - c_max)) := by
            have hv2 : C2 * v 1 ^ 2 ≤ (64 / (1 - p)) * α_d * V_amp := by
              have hsq : v 1 ^ 2 ≤ 64 * V_amp ^ 2 := by nlinarith only [hv1_nn, hv1_le8]
              have h1 : (1 - p) * (C2 * v 1 ^ 2) ≤ 64 * α_d * V_amp := by
                have hm := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (1 - p) * C2 by positivity)
                linarith only [hm, h1mp_C2_V2,
                  show (1 - p) * (C2 * v 1 ^ 2) = (1 - p) * C2 * v 1 ^ 2 by ring,
                  show (1 - p) * C2 * (64 * V_amp ^ 2) = 64 * ((1 - p) * C2 * V_amp ^ 2) by ring]
              rw [show (64 / (1 - p)) * α_d * V_amp = (64 * α_d * V_amp) / (1 - p) by ring,
                le_div_iff₀ h1mp_pos]
              linarith only [h1]
            have hdom : (64 / (1 - p)) * α_d * V_amp ≤
                (1 / 2 : ℝ) * V_amp * h_min * (1 / (3 * (1 - p))) := by
              have hm := mul_le_mul_of_nonneg_left hα_hmin
                (show 0 ≤ (64 / (1 - p)) * V_amp by positivity)
              have hpos_rhs : 0 ≤ V_amp * h_min / (1 - p) := by positivity
              have hrew1 : (64 / (1 - p)) * V_amp * (h_min / 512) =
                  (1 / 8 : ℝ) * (V_amp * h_min / (1 - p)) := by ring
              have hrew2 : (1 / 2 : ℝ) * V_amp * h_min * (1 / (3 * (1 - p))) =
                  (1 / 6 : ℝ) * (V_amp * h_min / (1 - p)) := by field_simp [h1mp_pos.ne']; ring
              linarith only [hm, hpos_rhs, hrew1, hrew2,
                show (64 / (1 - p)) * V_amp * α_d = (64 / (1 - p)) * α_d * V_amp by ring]
            have h1 := mul_le_mul_of_nonneg_left (hv2.trans hdom) (Real.exp_pos (t - c_max)).le
            have h2 := mul_le_mul_of_nonneg_left htail_gap
              (show 0 ≤ (1 / 2 : ℝ) * V_amp * h_min by positivity)
            linarith only [h1, h2,
              show Real.exp (t - c_max) * C2 * v 1 ^ 2 =
                Real.exp (t - c_max) * (C2 * v 1 ^ 2) by ring,
              show Real.exp (t - c_max) * ((1 / 2 : ℝ) * V_amp * h_min * (1 / (3 * (1 - p)))) =
                (1 / 2 : ℝ) * V_amp * h_min * ((1 / (3 * (1 - p))) * Real.exp (t - c_max)) by ring]
          have hJ2_half2 : (3 / 16 : ℝ) * α_d * V_amp * c₀ *
                (Real.exp (a - c_max) - Real.exp (t - c_max)) ≤
              (1 / 2 : ℝ) * V_amp * h_min * (Real.exp (a - c_max) - Real.exp (t - c_max)) := by
            have ha : α_d * c₀ ≤ h_min := by nlinarith only [hα_pos, hα_1000, hc₀_pos, hc₀_le_hm]
            have hm := mul_le_mul_of_nonneg_left ha (show 0 ≤ (3 / 16 : ℝ) * V_amp by positivity)
            have hnn : 0 ≤ V_amp * h_min := by positivity
            have hcoef : (3 / 16 : ℝ) * α_d * V_amp * c₀ ≤ (1 / 2 : ℝ) * V_amp * h_min := by
              linarith only [hm, hnn]
            exact mul_le_mul_of_nonneg_right hcoef htail_nn
          have hLV_r3 : L_V * h * (1 - Real.exp (t - c_max)) ≤
              (1 / 16 : ℝ) * α_d * V_amp * c₀ * (1 - Real.exp (t - c_max)) :=
            mul_le_mul_of_nonneg_right hLVh_c0 h1et_nn
          rw [hshift_U] at he_le1
          have htel : (3 / 16 : ℝ) * α_d * V_amp * c₀ * (1 - Real.exp (a - c_max)) +
              (3 / 16 : ℝ) * α_d * V_amp * c₀ * (Real.exp (a - c_max) - Real.exp (t - c_max)) =
              (3 / 16 : ℝ) * α_d * V_amp * c₀ * (1 - Real.exp (t - c_max)) := by ring
          linarith only [he_le1, hdisc_c2, hΛ_split, hJ1_diff, hJ2_ge, hJ2_half1, hJ2_half2,
            hLV_r3, htel]

/-! ### Single-Step Blackwell Degradation Between Close Grid Profiles (All `d ≥ 2`) -/

/-- **All-`d` Single-Step Degradation Between Close Profiles (`Degrades c₂ (edgeStep ..)`):**
If `c₁` satisfies `unified_volterra_step_margin_all_d` and `v₁ j - v₂ j ≤ (1/8) α_d V_amp c₀`,
then `c₂` Blackwell-dominates `edgeStep (prodChanD d c₁)`! -/
lemma degrades_volterra_step_of_close_all_d {d : ℕ}
    {p q h α_d V_amp c₀ : ℝ} {M : ℕ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hh : 0 < h)
    {v₁ v₂ : ℕ → ℝ} (hv₁ : IsGridTail M v₁) (hv₂ : IsGridTail M v₂)
    (hmargin : ∀ k : ℕ, k ≤ M →
      let hp1 : p ≤ 1 := by linarith
      let hq1 : q ≤ 1 := by linarith
      hockeyStick (edgeStep hp0.le hp1 hq0.le hq1
          (prodChanD d (gridUpperChan M h hh v₁ hv₁))) (Real.exp ((k : ℝ) * h)) ≤
        hockeyStick (gridUpperChan M h hh v₁ hv₁) (Real.exp ((k : ℝ) * h)) -
          (1 / 8 : ℝ) * α_d * V_amp * c₀ * (1 - Real.exp (((k : ℝ) - (M : ℝ)) * h)))
    (hclose : ∀ j : ℕ, 1 ≤ j → j ≤ M →
      v₁ j - v₂ j ≤ (1 / 8 : ℝ) * α_d * V_amp * c₀) :
    let hp1 : p ≤ 1 := by linarith
    let hq1 : q ≤ 1 := by linarith
    Degrades (gridUpperChan M h hh v₂ hv₂)
      (edgeStep hp0.le hp1 hq0.le hq1
        (prodChanD d (gridUpperChan M h hh v₁ hv₁))) := by
  have hp1 : p ≤ 1 := by linarith
  have hq1 : q ≤ 1 := by linarith
  set c₁ := gridUpperChan M h hh v₁ hv₁
  set c₂ := gridUpperChan M h hh v₂ hv₂
  refine degrades_gridUpperChan_of_hockeyStick hh hv₂ ?_ ?_
  · intro x hQ0
    change q * (prodChanD d c₁).P x + (1 - q) * (prodChanD d c₁).Q x = 0 at hQ0
    have hP0 : (prodChanD d c₁).P x = 0 := by
      have h1 : 0 ≤ q * (prodChanD d c₁).P x := mul_nonneg hq0.le ((prodChanD d c₁).P_nonneg x)
      have h2 : 0 ≤ (1 - q) * (prodChanD d c₁).Q x :=
        mul_nonneg (by linarith) ((prodChanD d c₁).Q_nonneg x)
      exact (mul_eq_zero.mp (by linarith : q * (prodChanD d c₁).P x = 0)).resolve_left hq0.ne'
    have hQ0' : (prodChanD d c₁).Q x = 0 := by
      have h1 : 0 ≤ q * (prodChanD d c₁).P x := mul_nonneg hq0.le ((prodChanD d c₁).P_nonneg x)
      have h2 : 0 ≤ (1 - q) * (prodChanD d c₁).Q x :=
        mul_nonneg (by linarith) ((prodChanD d c₁).Q_nonneg x)
      exact (mul_eq_zero.mp (by linarith : (1 - q) * (prodChanD d c₁).Q x = 0)).resolve_left
        (by linarith)
    change (1 - p) * (prodChanD d c₁).P x + p * (prodChanD d c₁).Q x = 0
    rw [hP0, hQ0']; ring
  · intro k
    have hkM : k.val ≤ M := by omega
    have hm := hmargin k.val hkM
    dsimp only at hm
    have hdiff : hockeyStick c₁ (Real.exp ((k.val : ℝ) * h)) -
        hockeyStick c₂ (Real.exp ((k.val : ℝ) * h)) ≤
        (1 / 8 : ℝ) * α_d * V_amp * c₀ * (1 - Real.exp (((k.val : ℝ) - (M : ℝ)) * h)) := by
      rw [hockeyStick_gridUpperChan_eq hh hv₁ k.val hkM,
        hockeyStick_gridUpperChan_eq hh hv₂ k.val hkM, ← mul_sub, ← Finset.sum_sub_distrib]
      have h1eh : 0 ≤ 1 - Real.exp (-h) := by
        linarith [Real.exp_le_one_iff.mpr (show -h ≤ 0 by linarith)]
      have hsum_le : (∑ j ∈ Finset.Ico k.val M,
            (Real.exp (((k.val : ℝ) - (j : ℝ)) * h) * v₁ (j + 1) -
              Real.exp (((k.val : ℝ) - (j : ℝ)) * h) * v₂ (j + 1))) ≤
          ((1 / 8 : ℝ) * α_d * V_amp * c₀) *
            ∑ j ∈ Finset.Ico k.val M, Real.exp (((k.val : ℝ) - (j : ℝ)) * h) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        simp only [Finset.mem_Ico] at hj
        have h1 := hclose (j + 1) (by omega) (by omega)
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (((k.val : ℝ) - (j : ℝ)) * h)).le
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
      have hmul := mul_le_mul_of_nonneg_left hsum_le h1eh
      rw [show (1 - Real.exp (-h)) * (((1 / 8 : ℝ) * α_d * V_amp * c₀) *
          ∑ j ∈ Finset.Ico k.val M, Real.exp (((k.val : ℝ) - (j : ℝ)) * h)) =
        ((1 / 8 : ℝ) * α_d * V_amp * c₀) * ((1 - Real.exp (-h)) *
          ∑ j ∈ Finset.Ico k.val M, Real.exp (((k.val : ℝ) - (j : ℝ)) * h)) by ring, htel] at hmul
      exact hmul
    linarith only [hm, hdiff]

end CataloguedProofsAllD.CuspUpperBesselAllD
