/-
Copyright (c) 2026 Root Bit Estimation Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Root Bit Estimation Contributors
-/
import Foundation.BlackwellLorenzCore
import Foundation.GWTreePercolationAllD
import CurvedPhaseBoundary.BlackwellContinuityAllD

/-!
# Lower-Bound Completeness of Self-Trapping Gravity-Well Channels (All `d ≥ 2`)

This file proves uniformly for **every integer branching degree `d ≥ 2`** that the Self-Trapping
Gravity-Well method is complete up to arbitrarily small `ε > 0` below every solvable point:

If `2 ≤ d`, `0 ≤ p < p'`, `0 < q`, `p' + q < 1`, and `EstimableD d p' q`, then for sufficiently
large depth `n`, the exact finite depth-`(n + 1)` `d`-ary tree channel
`exactDTreeChan d p' q (n + 1)` **itself** is a self-trapping gravity-well channel at `(p, q)`:
`0 < chanTV (exactDTreeChan d p' q (n + 1))` and
`Degrades (treeStepD d p q (exactDTreeChan d p' q (n + 1))) (exactDTreeChan d p' q (n + 1))`!

## Elementary Proof Architecture (All `d ≥ 2`, Zero Polynomial Root Formulas)
- **Part I (Reuse):** `prodChanD`, `edgeChan`, `treeStepD`, `exactDTreeChan`, `degrades_treeStepD`,
  `degrades_exactDTreeChan_of_self_trapping`, and `estimableD_of_self_trapping_chan` are imported
  directly from `CurvedPhaseBoundary.BlackwellContinuityAllD`; `chanLorenz` and the constructive
  finite Blackwell theorem `lorenz_le_implies_degrades` from `Foundation.BlackwellLorenzCore`.
- **Part II (`chanLorenz_treeStepD_strict_lift`):** Exact global all-`d` mixture-lift inequality
  with constant `c_lift = a^d / (1 - a^d)` (`a = (p' - p) / (1 - p - q)`), proved via the subset
  expansion of `∏ i : Fin d, ((1 - a) E₁.P (u i) + a E₁.Q (u i))` and the explicit subset-erasure
  degradation kernel `K_S`.
- **Part III (`treeLorenzD_uniform_converge`):** Antitone uniform convergence `L_{n+1} ↓ L_∞`
  of exact depth-`n` `d`-ary tree Lorenz curves on `[0, 1]`.
- **Part IV (Degree-Free Endpoint Slope Pinning):** For `f_d(r) = T(r)^d`, the logarithmic
  derivative of `f_d(r) / r` has a **quadratic** numerator
  `N_d(r) = d (1 - p - q) r - ((1 - p) r + p) (q r + (1 - q))` for **every** `d ≥ 2`!
  When `EstimableD d p' q` holds (`d (1 - p' - q) > 1`), `N_d` has exactly two roots
  `0 < α_- < 1 < α_+`, making `Φ_d(r) = log(f_d(r)) - log(r)` strictly decreasing on `(0, α_-]`,
  strictly increasing on `[α_-, α_+]`, and strictly decreasing on `[α_+, ∞)`. Hence the iterated
  ratio envelopes converge monotonically (`rMaxSeq ↓ r_+ > α_+ > 1`, `rMinSeq ↑ r_- < α_- < 1`)
  to the unique non-unit fixed points of `f_d`, with `f_d(r) > r` on `(1, r_+)` and `f_d(r) < r`
  on `(r_-, 1)`. The `d`-fold product test `f_n^{⊗ d}` pins the endpoint slopes of `L_∞` at `0+`
  and `1-` to `r_+` and `r_-`.
- **Part V (`exists_self_trapping_exactDTreeChan_of_estimableD`):** 3-region synthesis
  (`[0, η₁]`, `[1 - η₂, 1]`, interior) + constructive Blackwell theorem.
-/

namespace CataloguedProofsAllD.GravityWellCompletenessAllD

open scoped BigOperators
open RootBitEstimation RootBitEstimationD
open CataloguedProofsAllD.BlackwellContinuityAllD

/-! ### Part I: Elementary Positivity & All-`d` Supercriticality Helpers -/

/-- Strict positivity of every leaf configuration probability at depth `n + 1` when
`0 < p, q < 1`. -/
lemma probDTree_pos_of_pos {d : ℕ} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ (n : ℕ) (r : Bit) (t : DTree d (n + 1)), 0 < probDTree d p q (n + 1) r t
  | 0, r, .node c => by
      simp only [probDTree]
      refine Finset.prod_pos fun i _ => ?_
      cases h : c i with
      | leaf b =>
          cases r <;> cases b <;> simp [childProb, probDTree] <;> linarith
  | n + 1, r, .node c => by
      simp only [probDTree]
      refine Finset.prod_pos fun i _ => ?_
      have h0 := probDTree_pos_of_pos (d := d) hp0 hp1 hq0 hq1 n .zero (c i)
      have h1 := probDTree_pos_of_pos (d := d) hp0 hp1 hq0 hq1 n .one (c i)
      cases r <;> simp only [childProb] <;> nlinarith

/-- Whenever `EstimableD d p q` holds (`d ≥ 2`, `p, q ≥ 0`, `p + q < 1`), the 1-bit `d`-ary
Galton–Watson branching factor satisfies `1 < d * (1 - p - q)`. -/
lemma one_lt_d_mul_theta_of_estimableD {d : ℕ} (hd : 2 ≤ d) {p q : ℝ}
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hpq : p + q < 1) (hest : EstimableD d p q) :
    1 < (d : ℝ) * (1 - p - q) := by
  by_contra hle
  push Not at hle
  have hgw : (d : ℝ) * |1 - p - q| ≤ 1 := by
    rwa [abs_of_pos (by linarith : 0 < 1 - p - q)]
  exact not_estimableD_of_gw_le_one hd hp0 (by linarith) hq0 (by linarith) hgw hest

/-! ### Part II: Exact Global All-`d` Mixture-Lift Inequality -/

/-- For a channel `E` and subset `S ⊆ Fin d`, the coordinate-erased product channel replacing
coordinates `i ∉ S` with pure `E.Q` noise. -/
private def subsetProdChan {α : Type*} [Fintype α] (d : ℕ) (E : BinChan α) (S : Finset (Fin d)) :
    BinChan (Fin d → α) where
  P u := ∏ i : Fin d, if i ∈ S then E.P (u i) else E.Q (u i)
  Q u := ∏ i : Fin d, E.Q (u i)
  P_nonneg u := Finset.prod_nonneg fun i _ => by
    split_ifs
    · exact E.P_nonneg (u i)
    · exact E.Q_nonneg (u i)
  Q_nonneg u := Finset.prod_nonneg fun i _ => E.Q_nonneg (u i)
  sum_P := by
    rw [← Fintype.prod_sum (fun (i : Fin d) (x : α) => if i ∈ S then E.P x else E.Q x)]
    refine Finset.prod_eq_one fun i _ => ?_
    split_ifs
    · exact E.sum_P
    · exact E.sum_Q
  sum_Q := by
    rw [← Fintype.prod_sum]
    simp [E.sum_Q]

/-- Every subset-erased product channel `subsetProdChan d E S` is a degradation of `prodChanD d E`
via the independent coordinate kernel keeping `i ∈ S` and resampling `E.Q` on `i ∉ S`. -/
private lemma degrades_prodChanD_subsetProdChan {α : Type*} [Fintype α] (d : ℕ) (E : BinChan α)
    (S : Finset (Fin d)) :
    Degrades (prodChanD d E) (subsetProdChan d E S) := by
  classical
  refine ⟨fun u v => ∏ i : Fin d, (if i ∈ S then (if u i = v i then 1 else 0) else E.Q (v i)),
    ?_, ?_, ?_, ?_⟩
  · intro u v
    refine Finset.prod_nonneg fun i _ => ?_
    split_ifs
    · norm_num
    · norm_num
    · exact E.Q_nonneg (v i)
  · intro u
    dsimp only
    rw [← Fintype.prod_sum
      (fun (i : Fin d) (x : α) => if i ∈ S then (if u i = x then 1 else 0) else E.Q x)]
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi, E.sum_Q]
  · intro v
    change (∏ i : Fin d, if i ∈ S then E.P (v i) else E.Q (v i)) =
      ∑ u : Fin d → α, (∏ i : Fin d, E.P (u i)) *
        (∏ i : Fin d, if i ∈ S then (if u i = v i then 1 else 0) else E.Q (v i))
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum
      (fun (i : Fin d) (x : α) =>
        E.P x * (if i ∈ S then (if x = v i then 1 else 0) else E.Q (v i)))]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
    · simp only [hi, ↓reduceIte, ← Finset.sum_mul, E.sum_P, one_mul]
  · intro v
    change (∏ i : Fin d, E.Q (v i)) =
      ∑ u : Fin d → α, (∏ i : Fin d, E.Q (u i)) *
        (∏ i : Fin d, if i ∈ S then (if u i = v i then 1 else 0) else E.Q (v i))
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum
      (fun (i : Fin d) (x : α) =>
        E.Q x * (if i ∈ S then (if x = v i then 1 else 0) else E.Q (v i)))]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
    · simp only [hi, ↓reduceIte, ← Finset.sum_mul, E.sum_Q, one_mul]

/-- **Exact Global All-`d` Mixture-Lift Inequality:**
For `d ≥ 1`, `0 ≤ p < p'`, `0 ≤ q`, `p' + q < 1`, letting `a := (p' - p) / (1 - p - q) ∈ (0, 1)`,
for EVERY finite binary channel `c` and EVERY `x ∈ [0, 1]`:
`L(treeStepD d p' q c, x) + (a^d / (1 - a^d)) * (L(treeStepD d p' q c, x) - x)`
`≤ L(treeStepD d p q c, x)`. -/
theorem chanLorenz_treeStepD_strict_lift {α : Type*} [Fintype α] {d : ℕ} (hd : 1 ≤ d)
    {p p' q : ℝ} (hp0 : 0 ≤ p) (hpp' : p < p') (hq0 : 0 ≤ q) (hpq' : p' + q < 1)
    (c : BinChan α) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    let a : ℝ := (p' - p) / (1 - p - q)
    chanLorenz
        (treeStepD d (le_of_lt (lt_of_le_of_lt hp0 hpp')) (by linarith) hq0 (by linarith) c) x +
      (a ^ d / (1 - a ^ d)) *
        (chanLorenz
          (treeStepD d (le_of_lt (lt_of_le_of_lt hp0 hpp')) (by linarith) hq0 (by linarith) c) x -
          x) ≤
      chanLorenz (treeStepD d hp0 (by linarith) hq0 (by linarith) c) x := by
  classical
  intro a
  have hp1 : p ≤ 1 := by linarith
  have hp'0 : 0 ≤ p' := le_of_lt (lt_of_le_of_lt hp0 hpp')
  have hp'1 : p' ≤ 1 := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hθ_pos : 0 < 1 - p - q := by linarith
  have ha_pos : 0 < a := div_pos (sub_pos.mpr hpp') hθ_pos
  have ha_lt1 : a < 1 := (div_lt_one hθ_pos).mpr (by linarith)
  have h1ma_pos : 0 < 1 - a := sub_pos.mpr ha_lt1
  have had_lt1 : a ^ d < 1 := pow_lt_one₀ ha_pos.le ha_lt1 (by omega)
  have h1mad_pos : 0 < 1 - a ^ d := sub_pos.mpr had_lt1
  let E₁ := edgeChan hp0 hp1 hq0 hq1 c
  let E₂ := edgeChan hp'0 hp'1 hq0 hq1 c
  let T₁ := treeStepD d hp0 hp1 hq0 hq1 c
  let T₂ := treeStepD d hp'0 hp'1 hq0 hq1 c
  have hEP : ∀ y, E₂.P y = (1 - a) * E₁.P y + a * E₁.Q y := by
    intro y
    dsimp [E₁, E₂, edgeChan, childProb, a]
    field_simp [ne_of_gt hθ_pos]
    ring
  let w : Finset (Fin d) → ℝ := fun S => (1 - a) ^ S.card * a ^ (Finset.univ \ S).card
  have hw_nonneg : ∀ S : Finset (Fin d), 0 ≤ w S := fun S =>
    mul_nonneg (pow_nonneg h1ma_pos.le _) (pow_nonneg ha_pos.le _)
  have hw_empty : w ∅ = a ^ d := by
    simp [w]
  have hsum_w : ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset, w S = 1 := by
    have h1 := Finset.prod_add (fun _ : Fin d => (1 - a)) (fun _ : Fin d => a) Finset.univ
    have hadd : (∏ _i : Fin d, ((1 - a) + a)) = (1 : ℝ) := by simp
    rw [hadd] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp [w]
  have hsum_w_erase :
      ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅, w S = 1 - a ^ d := by
    have hsplit :=
      Finset.add_sum_erase (Finset.univ : Finset (Fin d)).powerset w (Finset.empty_mem_powerset _)
    rw [hw_empty, hsum_w] at hsplit
    linarith
  have hT2_expand : ∀ u : Fin d → α,
      T₂.P u = ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset,
        w S * (subsetProdChan d E₁ S).P u := by
    intro u
    change (∏ i : Fin d, E₂.P (u i)) = _
    simp_rw [hEP]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hS_sub : S ⊆ Finset.univ := Finset.mem_powerset.mp hS
    have h1 : (∏ i ∈ S, (1 - a) * E₁.P (u i)) = (1 - a) ^ S.card * ∏ i ∈ S, E₁.P (u i) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    have h2 : (∏ i ∈ Finset.univ \ S, a * E₁.Q (u i)) =
        a ^ (Finset.univ \ S).card * ∏ i ∈ Finset.univ \ S, E₁.Q (u i) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    have h3 : (subsetProdChan d E₁ S).P u =
        (∏ i ∈ S, E₁.P (u i)) * (∏ i ∈ Finset.univ \ S, E₁.Q (u i)) := by
      change (∏ i ∈ Finset.univ, if i ∈ S then E₁.P (u i) else E₁.Q (u i)) = _
      rw [Finset.prod_ite]
      have hfil1 : Finset.univ.filter (fun i : Fin d => i ∈ S) = S := by
        ext i; simp
      have hfil2 : Finset.univ.filter (fun i : Fin d => i ∉ S) = Finset.univ \ S := by
        ext i; simp
      rw [hfil1, hfil2]
    rw [h1, h2, h3]
    dsimp [w]
    ring
  have hbound : chanLorenz T₂ x ≤ (1 - a ^ d) * chanLorenz T₁ x + a ^ d * x := by
    refine csSup_le (chanLorenzSet_nonempty T₂ hx0 hx1) ?_
    rintro s ⟨f, hf, hQ, rfl⟩
    have hQ₁ : ∑ u : Fin d → α, f u * T₁.Q u = x := by
      simpa [T₁, T₂, treeStepD, prodChanD, edgeChan, childProb] using hQ
    have hS_le : ∀ S : Finset (Fin d),
        ∑ u : Fin d → α, f u * (subsetProdChan d E₁ S).P u ≤ chanLorenz T₁ x := by
      intro S
      have hQ_S : ∑ u : Fin d → α, f u * (subsetProdChan d E₁ S).Q u = x := hQ₁
      have hmem : (∑ u : Fin d → α, f u * (subsetProdChan d E₁ S).P u) ∈
          chanLorenzSet (subsetProdChan d E₁ S) x := ⟨f, hf, hQ_S, rfl⟩
      have hdeg : Degrades T₁ (subsetProdChan d E₁ S) :=
        degrades_prodChanD_subsetProdChan d E₁ S
      exact (le_chanLorenz_of_mem _ hmem).trans (chanLorenz_le_of_degrades hdeg hx0 hx1)
    have hempty_eq : ∑ u : Fin d → α, f u * (subsetProdChan d E₁ ∅).P u = x := by
      simpa [subsetProdChan, T₁, treeStepD, prodChanD] using hQ₁
    have hsum_eq : ∑ u : Fin d → α, f u * T₂.P u =
        w ∅ * x + ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅,
          w S * (∑ u : Fin d → α, f u * (subsetProdChan d E₁ S).P u) := by
      calc
        ∑ u : Fin d → α, f u * T₂.P u
          = ∑ u : Fin d → α, ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset,
              w S * (f u * (subsetProdChan d E₁ S).P u) := by
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [hT2_expand u, Finset.mul_sum]
                exact Finset.sum_congr rfl fun S _ => by ring
        _ = ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset,
              w S * (∑ u : Fin d → α, f u * (subsetProdChan d E₁ S).P u) := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun S _ => (Finset.mul_sum _ _ _).symm
        _ = w ∅ * (∑ u : Fin d → α, f u * (subsetProdChan d E₁ ∅).P u) +
              ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅,
                w S * (∑ u : Fin d → α, f u * (subsetProdChan d E₁ S).P u) :=
              (Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)).symm
        _ = w ∅ * x + ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅,
              w S * (∑ u : Fin d → α, f u * (subsetProdChan d E₁ S).P u) := by
              rw [hempty_eq]
    have hrest_le :
        ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅,
          w S * (∑ u : Fin d → α, f u * (subsetProdChan d E₁ S).P u) ≤
        (1 - a ^ d) * chanLorenz T₁ x := by
      calc
        ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅,
            w S * (∑ u : Fin d → α, f u * (subsetProdChan d E₁ S).P u)
          ≤ ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅, w S * chanLorenz T₁ x :=
              Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hS_le S) (hw_nonneg S)
        _ = (∑ S ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅, w S) * chanLorenz T₁ x := by
              rw [Finset.sum_mul]
        _ = (1 - a ^ d) * chanLorenz T₁ x := by rw [hsum_w_erase]
    rw [hsum_eq, hw_empty]
    linarith
  have hmul :
      (1 - a ^ d) * (chanLorenz T₂ x + (a ^ d / (1 - a ^ d)) * (chanLorenz T₂ x - x)) =
        chanLorenz T₂ x - a ^ d * x := by
    field_simp [ne_of_gt h1mad_pos]
    ring
  have hgoal :
      (1 - a ^ d) * (chanLorenz T₂ x + (a ^ d / (1 - a ^ d)) * (chanLorenz T₂ x - x)) ≤
        (1 - a ^ d) * chanLorenz T₁ x := by
    rw [hmul]; linarith
  exact le_of_mul_le_mul_left hgoal h1mad_pos

/-! ### Part III: Elementary Uniform Convergence (`L_{n+1} ↓ L_∞`) for All `d` -/

/-- Exact depth-`n` `d`-ary tree Lorenz curve at `(p, q)`. -/
noncomputable def treeLorenzD (d : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) (x : ℝ) : ℝ :=
  chanLorenz (exactDTreeChan d hp0 hp1 hq0 hq1 n) x

/-- Pointwise limit Lorenz curve `L_∞(x) := ⨅ n, L_{n+1}(x)` of the exact `d`-ary tree process. -/
noncomputable def treeLorenzInfD (d : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (x : ℝ) : ℝ :=
  ⨅ n : ℕ, treeLorenzD d hp0 hp1 hq0 hq1 (n + 1) x

/-- Each generation `exactDTreeChan d n` degrades to `exactDTreeChan d (n + 1)`. -/
lemma degrades_exactDTreeChan_succ (d : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ n : ℕ, Degrades (exactDTreeChan d hp0 hp1 hq0 hq1 n)
                      (exactDTreeChan d hp0 hp1 hq0 hq1 (n + 1))
  | 0 => degrades_exactDTreeChan_zero d hp0 hp1 hq0 hq1 _
  | n + 1 =>
      let hL := (degrades_exactDTreeChan_succ_iff d hp0 hp1 hq0 hq1 n).1
      let hM := degrades_treeStepD d hp0 hp1 hq0 hq1
        (degrades_exactDTreeChan_succ d hp0 hp1 hq0 hq1 n)
      let hR := (degrades_exactDTreeChan_succ_iff d hp0 hp1 hq0 hq1 (n + 1)).2
      degrades_trans (degrades_trans hL hM) hR

lemma treeLorenzD_antitone (d : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Antitone (fun n : ℕ => treeLorenzD d hp0 hp1 hq0 hq1 n x) :=
  antitone_nat_of_succ_le fun n =>
    chanLorenz_le_of_degrades (degrades_exactDTreeChan_succ d hp0 hp1 hq0 hq1 n) hx0 hx1

lemma treeLorenzD_succ_antitone (d : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Antitone (fun n : ℕ => treeLorenzD d hp0 hp1 hq0 hq1 (n + 1) x) :=
  fun _ _ h => treeLorenzD_antitone d hp0 hp1 hq0 hq1 hx0 hx1 (Nat.add_le_add_right h 1)

lemma treeLorenzD_succ_eq_treeStepD (d : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    treeLorenzD d hp0 hp1 hq0 hq1 (n + 1) x =
      chanLorenz (treeStepD d hp0 hp1 hq0 hq1 (exactDTreeChan d hp0 hp1 hq0 hq1 n)) x :=
  le_antisymm
    (chanLorenz_le_of_degrades (degrades_exactDTreeChan_succ_iff d hp0 hp1 hq0 hq1 n).2 hx0 hx1)
    (chanLorenz_le_of_degrades (degrades_exactDTreeChan_succ_iff d hp0 hp1 hq0 hq1 n).1 hx0 hx1)

lemma treeLorenzD_succ_bddBelow (d : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    BddBelow (Set.range (fun n : ℕ => treeLorenzD d hp0 hp1 hq0 hq1 (n + 1) x)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact chanLorenz_nonneg _ hx0 hx1

lemma treeLorenzInfD_le (d : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    treeLorenzInfD d hp0 hp1 hq0 hq1 x ≤ treeLorenzD d hp0 hp1 hq0 hq1 (n + 1) x :=
  ciInf_le (treeLorenzD_succ_bddBelow d hp0 hp1 hq0 hq1 hx0 hx1) n

lemma self_le_treeLorenzInfD (d : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ≤ treeLorenzInfD d hp0 hp1 hq0 hq1 x :=
  le_ciInf fun _ => self_le_chanLorenz _ hx0 hx1

lemma treeLorenzInfD_le_one (d : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    treeLorenzInfD d hp0 hp1 hq0 hq1 x ≤ 1 :=
  (treeLorenzInfD_le d hp0 hp1 hq0 hq1 0 hx0 hx1).trans (chanLorenz_le_one _ hx0 hx1)

lemma treeLorenzInfD_zero (d : ℕ) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    treeLorenzInfD d (le_of_lt hp0) (le_of_lt hp1) (le_of_lt hq0) (le_of_lt hq1) 0 = 0 := by
  refine le_antisymm ?_ (self_le_treeLorenzInfD d _ _ _ _ le_rfl zero_le_one)
  calc
    treeLorenzInfD d (le_of_lt hp0) (le_of_lt hp1) (le_of_lt hq0) (le_of_lt hq1) 0
      ≤ treeLorenzD d (le_of_lt hp0) (le_of_lt hp1) (le_of_lt hq0) (le_of_lt hq1) 1 0 :=
          treeLorenzInfD_le d _ _ _ _ 0 le_rfl zero_le_one
    _ = 0 := chanLorenz_zero_of_Q_pos _ (probDTree_pos_of_pos hp0 hp1 hq0 hq1 0 .one)

lemma treeLorenzInfD_one (d : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    treeLorenzInfD d hp0 hp1 hq0 hq1 1 = 1 :=
  le_antisymm (treeLorenzInfD_le_one d hp0 hp1 hq0 hq1 zero_le_one le_rfl)
    (self_le_treeLorenzInfD d hp0 hp1 hq0 hq1 zero_le_one le_rfl)

lemma treeLorenzInfD_concaveOn (d : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (treeLorenzInfD d hp0 hp1 hq0 hq1) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  refine le_ciInf fun n => ?_
  have hconc :=
    (chanLorenz_concaveOn (exactDTreeChan d hp0 hp1 hq0 hq1 (n + 1))).2 hx hy ha hb hab
  simp only [smul_eq_mul] at hconc
  have hxle := treeLorenzInfD_le d hp0 hp1 hq0 hq1 n hx.1 hx.2
  have hyle := treeLorenzInfD_le d hp0 hp1 hq0 hq1 n hy.1 hy.2
  have h1 : a * treeLorenzInfD d hp0 hp1 hq0 hq1 x ≤
      a * treeLorenzD d hp0 hp1 hq0 hq1 (n + 1) x := mul_le_mul_of_nonneg_left hxle ha
  have h2 : b * treeLorenzInfD d hp0 hp1 hq0 hq1 y ≤
      b * treeLorenzD d hp0 hp1 hq0 hq1 (n + 1) y := mul_le_mul_of_nonneg_left hyle hb
  exact (add_le_add h1 h2).trans hconc

lemma treeLorenzInfD_monotoneOn (d : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    MonotoneOn (treeLorenzInfD d hp0 hp1 hq0 hq1) (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  refine le_ciInf fun n => ?_
  exact (treeLorenzInfD_le d hp0 hp1 hq0 hq1 n hx.1 hx.2).trans
    (chanLorenz_monotoneOn (exactDTreeChan d hp0 hp1 hq0 hq1 (n + 1)) hx hy hxy)

/-- Single-edge likelihood-ratio update `T(r) = ((1 - p) r + p) / (q r + (1 - q))`. -/
noncomputable def gwEdgeT (p q r : ℝ) : ℝ := ((1 - p) * r + p) / (q * r + (1 - q))

lemma gwEdgeT_pos {p q r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hr : 0 ≤ r) : 0 < gwEdgeT p q r := by
  unfold gwEdgeT
  have hnum : 0 < (1 - p) * r + p := by nlinarith
  have hden : 0 < q * r + (1 - q) := by nlinarith
  exact div_pos hnum hden

lemma gwEdgeT_strictMonoOn {p q : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 < q) (hpq : p + q < 1)
    {r₁ r₂ : ℝ} (hr1 : 0 ≤ r₁) (hlt : r₁ < r₂) :
    gwEdgeT p q r₁ < gwEdgeT p q r₂ := by
  have hq1 : q < 1 := by linarith
  have hden1 : 0 < q * r₁ + (1 - q) := by nlinarith
  have hden2 : 0 < q * r₂ + (1 - q) := by nlinarith
  unfold gwEdgeT
  rw [div_lt_div_iff₀ hden1 hden2]
  have hdiff : ((1 - p) * r₂ + p) * (q * r₁ + (1 - q)) -
      ((1 - p) * r₁ + p) * (q * r₂ + (1 - q)) = (1 - p - q) * (r₂ - r₁) := by ring
  nlinarith

lemma gwEdgeT_monoOn {p q : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 < q) (hpq : p + q < 1)
    {r₁ r₂ : ℝ} (hr1 : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    gwEdgeT p q r₁ ≤ gwEdgeT p q r₂ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (gwEdgeT_strictMonoOn hp0 hq0 hpq hr1 hlt)

lemma childProb_ratio_bounds {p q P Q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    (p / (1 - q)) * (q * P + (1 - q) * Q) ≤ (1 - p) * P + p * Q ∧
    (1 - p) * P + p * Q ≤ ((1 - p) / q) * (q * P + (1 - q) * Q) := by
  have h1mq : 0 < 1 - q := by linarith
  have hcross : p * q ≤ (1 - p) * (1 - q) := by nlinarith
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ h1mq]
    nlinarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ hq0]
    nlinarith

/-- Initial depth-`1` likelihood-ratio lower bound `(p / (1 - q))^d`. -/
noncomputable def gwRMin1D (d : ℕ) (p q : ℝ) : ℝ := (p / (1 - q)) ^ d

/-- Initial depth-`1` likelihood-ratio upper bound `((1 - p) / q)^d`. -/
noncomputable def gwRMax1D (d : ℕ) (p q : ℝ) : ℝ := ((1 - p) / q) ^ d

/-- One-generation `d`-ary extremal ratio map `f_d(r) = T(r)^d`. -/
noncomputable def gwStepFD (d : ℕ) (p q r : ℝ) : ℝ := (gwEdgeT p q r) ^ d

lemma exactDTreeChan_depth1_ratio_bounds (d : ℕ) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (n : ℕ) (t : DTree d (n + 1)) :
    gwRMin1D d p q *
        (exactDTreeChan d (le_of_lt hp0) (by linarith) (le_of_lt hq0) (by linarith) (n + 1)).Q t ≤
      (exactDTreeChan d (le_of_lt hp0) (by linarith) (le_of_lt hq0) (by linarith) (n + 1)).P t ∧
    (exactDTreeChan d (le_of_lt hp0) (by linarith) (le_of_lt hq0) (by linarith) (n + 1)).P t ≤
      gwRMax1D d p q *
        (exactDTreeChan d (le_of_lt hp0) (by linarith) (le_of_lt hq0) (by linarith) (n + 1)).Q t :=
  by
  have hp1 : p ≤ 1 := by linarith
  have hq1 : q ≤ 1 := by linarith
  have h1mq : 0 < 1 - q := by linarith
  have hlo_nn : 0 ≤ p / (1 - q) := div_nonneg hp0.le h1mq.le
  have hhi_nn : 0 ≤ (1 - p) / q := div_nonneg (by linarith) hq0.le
  cases t with
  | node c =>
      have hfactor : ∀ i : Fin d,
          (p / (1 - q)) *
            childProb p q (probDTree d p q n .zero) (probDTree d p q n .one) .one (c i) ≤
            childProb p q (probDTree d p q n .zero) (probDTree d p q n .one) .zero (c i) ∧
          childProb p q (probDTree d p q n .zero) (probDTree d p q n .one) .zero (c i) ≤
            ((1 - p) / q) *
            childProb p q (probDTree d p q n .zero) (probDTree d p q n .one) .one (c i) := by
        intro i
        exact childProb_ratio_bounds hp0 hq0 hpq
          (probDTree_nonneg hp0.le hp1 hq0.le hq1 n .zero (c i))
          (probDTree_nonneg hp0.le hp1 hq0.le hq1 n .one (c i))
      have hQ_nn : ∀ i : Fin d,
          0 ≤ childProb p q (probDTree d p q n .zero) (probDTree d p q n .one) .one (c i) :=
        fun i => childProb_nonneg hp0.le hp1 hq0.le hq1
          (probDTree_nonneg hp0.le hp1 hq0.le hq1 n .zero)
          (probDTree_nonneg hp0.le hp1 hq0.le hq1 n .one) .one (c i)
      have hP_nn : ∀ i : Fin d,
          0 ≤ childProb p q (probDTree d p q n .zero) (probDTree d p q n .one) .zero (c i) :=
        fun i => childProb_nonneg hp0.le hp1 hq0.le hq1
          (probDTree_nonneg hp0.le hp1 hq0.le hq1 n .zero)
          (probDTree_nonneg hp0.le hp1 hq0.le hq1 n .one) .zero (c i)
      simp only [exactDTreeChan, probDTree, gwRMin1D, gwRMax1D]
      constructor
      · have hprod :
            (∏ i : Fin d,
              (p / (1 - q)) * childProb p q (probDTree d p q n .zero)
                (probDTree d p q n .one) .one (c i)) ≤
            ∏ i : Fin d,
              childProb p q (probDTree d p q n .zero) (probDTree d p q n .one) .zero (c i) := by
          gcongr with i _
          · exact fun j _ => mul_nonneg hlo_nn (hQ_nn j)
          · exact (hfactor i).1
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
        exact hprod
      · have hprod :
            (∏ i : Fin d,
              childProb p q (probDTree d p q n .zero) (probDTree d p q n .one) .zero (c i)) ≤
            ∏ i : Fin d,
              ((1 - p) / q) * childProb p q (probDTree d p q n .zero)
                (probDTree d p q n .one) .one (c i) := by
          gcongr with i _
          · exact fun j _ => hP_nn j
          · exact (hfactor i).2
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
        exact hprod

/-- **Elementary Uniform Convergence `L_{n+1} ↓ L_∞` on `[0, 1]` (All `d`):**
Uses only monotonicity and uniform `gwRMax1D`-Lipschitz continuity on a finite grid. -/
theorem treeLorenzD_uniform_converge (d : ℕ) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) :
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        treeLorenzD d (le_of_lt hp0) (by linarith) (le_of_lt hq0) (by linarith) (n + 1) x -
          treeLorenzInfD d (le_of_lt hp0) (by linarith) (le_of_lt hq0) (by linarith) x ≤ ε := by
  intro ε hε
  have hp1 : p ≤ 1 := by linarith
  have hq1 : q ≤ 1 := by linarith
  set R : ℝ := gwRMax1D d p q
  have hR_pos : 0 < R := by
    dsimp [R, gwRMax1D]
    have : 0 < 1 - p := by linarith
    positivity
  obtain ⟨M0, hM0⟩ := exists_nat_gt (2 * R / ε)
  set M : ℕ := max 1 M0
  have hM_pos_nat : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 M0)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos_nat
  have hM_gt : 2 * R / ε < (M : ℝ) :=
    lt_of_lt_of_le hM0 (Nat.cast_le.mpr (le_max_right 1 M0))
  have hRM : R / (M : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hM_pos]
    have hmul := (div_lt_iff₀ hε).mp hM_gt
    linarith
  let g : Fin (M + 1) → ℝ := fun k => (k : ℝ) / (M : ℝ)
  have hg_mem : ∀ k : Fin (M + 1), g k ∈ Set.Icc (0 : ℝ) 1 := by
    intro k
    dsimp [g]
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hM_pos)
    · rw [div_le_one hM_pos]
      exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.isLt)
  have hex_grid : ∀ k : Fin (M + 1),
      ∃ Nk : ℕ,
        treeLorenzD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 (Nk + 1) (g k) <
          treeLorenzInfD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 (g k) + ε / 2 := by
    intro k
    have hlt : treeLorenzInfD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 (g k) <
        treeLorenzInfD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 (g k) + ε / 2 := by linarith
    exact exists_lt_of_ciInf_lt hlt
  choose Nfun hNfun using hex_grid
  refine ⟨Finset.univ.sup Nfun, ?_⟩
  intro n hn x hx
  set k_nat : ℕ := min M ⌊x * (M : ℝ)⌋₊
  have hk_lt : k_nat < M + 1 := Nat.lt_succ_of_le (min_le_left M _)
  let k : Fin (M + 1) := ⟨k_nat, hk_lt⟩
  have hgk_le_x : g k ≤ x := by
    dsimp [g, k, k_nat]
    rw [div_le_iff₀ hM_pos]
    rcases le_total M ⌊x * (M : ℝ)⌋₊ with hMle | hleM
    · rw [min_eq_left hMle]
      have hxM_nn : 0 ≤ x * (M : ℝ) := mul_nonneg hx.1 (le_of_lt hM_pos)
      have hfloor := Nat.floor_le hxM_nn
      have hcast : (M : ℝ) ≤ (⌊x * (M : ℝ)⌋₊ : ℝ) := Nat.cast_le.mpr hMle
      linarith
    · rw [min_eq_right hleM]
      exact Nat.floor_le (mul_nonneg hx.1 (le_of_lt hM_pos))
  have hx_sub_gk : x - g k ≤ 1 / (M : ℝ) := by
    dsimp [g, k, k_nat]
    rcases le_total M ⌊x * (M : ℝ)⌋₊ with hMle | hleM
    · rw [min_eq_left hMle, div_self (ne_of_gt hM_pos)]
      have : 0 ≤ 1 / (M : ℝ) := div_nonneg zero_le_one (le_of_lt hM_pos)
      linarith [hx.2]
    · rw [min_eq_right hleM]
      have hlt : x * (M : ℝ) < (⌊x * (M : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hdiv : x < ((⌊x * (M : ℝ)⌋₊ : ℝ) + 1) / (M : ℝ) := (lt_div_iff₀ hM_pos).mpr hlt
      rw [add_div] at hdiv
      linarith
  have hNle : Nfun k ≤ n := le_trans (Finset.le_sup (Finset.mem_univ k)) hn
  have hgrid_n :
      treeLorenzD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 (n + 1) (g k) <
        treeLorenzInfD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 (g k) + ε / 2 :=
    lt_of_le_of_lt
      (treeLorenzD_succ_antitone d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1
        (hg_mem k).1 (hg_mem k).2 hNle)
      (hNfun k)
  have hlip :
      treeLorenzD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 (n + 1) x -
        treeLorenzD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 (n + 1) (g k) ≤
      R * (x - g k) :=
    chanLorenz_sub_le_mul_sub (exactDTreeChan d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 (n + 1))
      (fun t => (exactDTreeChan_depth1_ratio_bounds d hp0 hq0 hpq n t).2)
      (hg_mem k).1 hx.2 hgk_le_x
  have hinf_mono :
      treeLorenzInfD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 (g k) ≤
        treeLorenzInfD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 x :=
    treeLorenzInfD_monotoneOn d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 (hg_mem k) hx hgk_le_x
  have hRmul : R * (x - g k) ≤ R / (M : ℝ) := by
    calc
      R * (x - g k) ≤ R * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left hx_sub_gk (le_of_lt hR_pos)
      _ = R / (M : ℝ) := by ring
  linarith

/-! ### Part IV: Degree-Free Endpoint Pinning via Quadratic Log-Derivative -/

/-- Iterated upper likelihood-ratio envelope `rMaxSeqD n = f_d^[n] (((1 - p) / q)^d)`. -/
noncomputable def gwRMaxSeqD (d : ℕ) (p q : ℝ) (n : ℕ) : ℝ :=
  (gwStepFD d p q)^[n] (gwRMax1D d p q)

/-- Iterated lower likelihood-ratio envelope `rMinSeqD n = f_d^[n] ((p / (1 - q))^d)`. -/
noncomputable def gwRMinSeqD (d : ℕ) (p q : ℝ) (n : ℕ) : ℝ :=
  (gwStepFD d p q)^[n] (gwRMin1D d p q)

/-- Upper extremal fixed point `r_+ := ⨅ n, rMaxSeqD n > 1`. -/
noncomputable def gwRPlusD (d : ℕ) (p q : ℝ) : ℝ :=
  ⨅ n : ℕ, gwRMaxSeqD d p q n

/-- Lower extremal fixed point `r_- := ⨆ n, rMinSeqD n ∈ (0, 1)`. -/
noncomputable def gwRMinusD (d : ℕ) (p q : ℝ) : ℝ :=
  ⨆ n : ℕ, gwRMinSeqD d p q n

lemma gwRMaxSeqD_zero (d : ℕ) (p q : ℝ) : gwRMaxSeqD d p q 0 = gwRMax1D d p q := rfl
lemma gwRMinSeqD_zero (d : ℕ) (p q : ℝ) : gwRMinSeqD d p q 0 = gwRMin1D d p q := rfl

lemma gwRMaxSeqD_succ (d : ℕ) (p q : ℝ) (n : ℕ) :
    gwRMaxSeqD d p q (n + 1) = gwStepFD d p q (gwRMaxSeqD d p q n) :=
  Function.iterate_succ_apply' (gwStepFD d p q) n (gwRMax1D d p q)

lemma gwRMinSeqD_succ (d : ℕ) (p q : ℝ) (n : ℕ) :
    gwRMinSeqD d p q (n + 1) = gwStepFD d p q (gwRMinSeqD d p q n) :=
  Function.iterate_succ_apply' (gwStepFD d p q) n (gwRMin1D d p q)

lemma gwStepFD_pos {d : ℕ} {p q r : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hr : 0 ≤ r) :
    0 < gwStepFD d p q r :=
  pow_pos (gwEdgeT_pos hp0 hp1 hq0 hq1 hr) d

lemma gwStepFD_strictMonoOn {d : ℕ} (hd : 1 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    {r₁ r₂ : ℝ} (hr1 : 0 ≤ r₁) (hlt : r₁ < r₂) :
    gwStepFD d p q r₁ < gwStepFD d p q r₂ := by
  have h1 : 0 ≤ gwEdgeT p q r₁ := (gwEdgeT_pos hp0 (by linarith) hq0 (by linarith) hr1).le
  have hltT := gwEdgeT_strictMonoOn hp0.le hq0 hpq hr1 hlt
  exact pow_lt_pow_left₀ hltT h1 (by omega)

lemma continuousAt_gwStepFD (d : ℕ) {p q r : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hr : 0 ≤ r) :
    ContinuousAt (gwStepFD d p q) r := by
  unfold gwStepFD gwEdgeT
  have hden : q * r + (1 - q) ≠ 0 := ne_of_gt (by nlinarith)
  exact (((continuousAt_const.mul continuousAt_id).add continuousAt_const).div
    ((continuousAt_const.mul continuousAt_id).add continuousAt_const) hden).pow d

/-- Log-ratio displacement `Φ_d(r) = d log((1 - p) r + p) - d log(q r + (1 - q)) - log r`.
Its sign agrees with `f_d(r) - r` for all `r > 0`. -/
private noncomputable def gwPhi (d : ℕ) (p q r : ℝ) : ℝ :=
  (d : ℝ) * Real.log ((1 - p) * r + p) - (d : ℝ) * Real.log (q * r + (1 - q)) - Real.log r

/-- Quadratic numerator `N_d(r) = d (1 - p - q) r - ((1 - p) r + p) (q r + (1 - q))` of `Φ_d'(r)`.
Its degree is 2 for EVERY `d ≥ 2`! -/
private noncomputable def gwQuadN (d : ℕ) (p q r : ℝ) : ℝ :=
  (d : ℝ) * (1 - p - q) * r - ((1 - p) * r + p) * (q * r + (1 - q))

private noncomputable def gwCritB (d : ℕ) (p q : ℝ) : ℝ :=
  (d : ℝ) * (1 - p - q) - (1 - p) * (1 - q) - p * q

private noncomputable def gwCritDisc (d : ℕ) (p q : ℝ) : ℝ :=
  (gwCritB d p q) ^ 2 - 4 * ((1 - p) * q) * (p * (1 - q))

private noncomputable def gwAlphaMinus (d : ℕ) (p q : ℝ) : ℝ :=
  (gwCritB d p q - Real.sqrt (gwCritDisc d p q)) / (2 * ((1 - p) * q))

private noncomputable def gwAlphaPlus (d : ℕ) (p q : ℝ) : ℝ :=
  (gwCritB d p q + Real.sqrt (gwCritDisc d p q)) / (2 * ((1 - p) * q))

private lemma gwPhi_eq_log_sub_log (d : ℕ) {p q r : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hr : 0 < r) :
    gwPhi d p q r = Real.log (gwStepFD d p q r) - Real.log r := by
  have hnum_ne : (1 - p) * r + p ≠ 0 := ne_of_gt (by nlinarith)
  have hden_ne : q * r + (1 - q) ≠ 0 := ne_of_gt (by nlinarith)
  unfold gwPhi gwStepFD gwEdgeT
  rw [Real.log_pow, Real.log_div hnum_ne hden_ne]
  ring

private lemma gwPhi_one (d : ℕ) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    gwPhi d p q 1 = 0 := by
  rw [gwPhi_eq_log_sub_log d hp0 hp1 hq0 hq1 zero_lt_one]
  have hT1 : gwEdgeT p q 1 = 1 := by
    unfold gwEdgeT
    have hden : q * 1 + (1 - q) = 1 := by ring
    have hnum : (1 - p) * 1 + p = 1 := by ring
    rw [hnum, hden, div_one]
  simp [gwStepFD, hT1]

private lemma gwPhi_pos_iff (d : ℕ) {p q r : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hr : 0 < r) :
    0 < gwPhi d p q r ↔ r < gwStepFD d p q r := by
  rw [gwPhi_eq_log_sub_log d hp0 hp1 hq0 hq1 hr, sub_pos,
    Real.log_lt_log_iff hr (gwStepFD_pos hp0 hp1 hq0 hq1 hr.le)]

private lemma gwPhi_neg_iff (d : ℕ) {p q r : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hr : 0 < r) :
    gwPhi d p q r < 0 ↔ gwStepFD d p q r < r := by
  rw [gwPhi_eq_log_sub_log d hp0 hp1 hq0 hq1 hr, sub_neg,
    Real.log_lt_log_iff (gwStepFD_pos hp0 hp1 hq0 hq1 hr.le) hr]

private lemma gwPhi_zero_iff (d : ℕ) {p q r : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hr : 0 < r) :
    gwPhi d p q r = 0 ↔ gwStepFD d p q r = r := by
  rw [gwPhi_eq_log_sub_log d hp0 hp1 hq0 hq1 hr, sub_eq_zero]
  constructor
  · intro h
    exact (Real.log_injOn_pos (gwStepFD_pos hp0 hp1 hq0 hq1 hr.le) hr) h
  · intro h; rw [h]

private lemma hasDerivAt_gwPhi (d : ℕ) {p q r : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hr : 0 < r) :
    HasDerivAt (gwPhi d p q)
      (gwQuadN d p q r / (r * ((1 - p) * r + p) * (q * r + (1 - q)))) r := by
  have hnum_pos : 0 < (1 - p) * r + p := by nlinarith
  have hden_pos : 0 < q * r + (1 - q) := by nlinarith
  have h1 : HasDerivAt (fun x : ℝ => (1 - p) * x + p) (1 - p) r := by
    simpa using ((hasDerivAt_id r).const_mul (1 - p)).add_const p
  have h1log : HasDerivAt (fun x : ℝ => Real.log ((1 - p) * x + p))
      ((1 - p) / ((1 - p) * r + p)) r := h1.log hnum_pos.ne'
  have h2 : HasDerivAt (fun x : ℝ => q * x + (1 - q)) q r := by
    simpa using ((hasDerivAt_id r).const_mul q).add_const (1 - q)
  have h2log : HasDerivAt (fun x : ℝ => Real.log (q * x + (1 - q)))
      (q / (q * r + (1 - q))) r := h2.log hden_pos.ne'
  have h3log : HasDerivAt Real.log r⁻¹ r := Real.hasDerivAt_log hr.ne'
  have hcomb := ((h1log.const_mul (d : ℝ)).sub (h2log.const_mul (d : ℝ))).sub h3log
  have hval :
      (d : ℝ) * ((1 - p) / ((1 - p) * r + p)) - (d : ℝ) * (q / (q * r + (1 - q))) - r⁻¹ =
        gwQuadN d p q r / (r * ((1 - p) * r + p) * (q * r + (1 - q))) := by
    unfold gwQuadN
    field_simp [hr.ne', hnum_pos.ne', hden_pos.ne']
    ring
  rw [hval] at hcomb
  exact hcomb

private lemma gwCritDisc_pos {d : ℕ} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hsuper : 1 < (d : ℝ) * (1 - p - q)) :
    0 < gwCritDisc d p q := by
  set A : ℝ := (1 - p) * q
  set C : ℝ := p * (1 - q)
  have hA : 0 < A := mul_pos (by linarith) hq0
  have hC : 0 < C := mul_pos hp0 (by linarith)
  have hB_gt : A + C < gwCritB d p q := by
    dsimp [A, C, gwCritB]
    linarith
  unfold gwCritDisc
  have h1 : (A + C) ^ 2 - 4 * A * C = (A - C) ^ 2 := by ring
  have h2 : (A + C) ^ 2 < (gwCritB d p q) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (A - C)]

private lemma gwQuadN_factor {d : ℕ} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hsuper : 1 < (d : ℝ) * (1 - p - q)) (r : ℝ) :
    gwQuadN d p q r = -((1 - p) * q) * (r - gwAlphaMinus d p q) * (r - gwAlphaPlus d p q) := by
  have hA_pos : 0 < (1 - p) * q := mul_pos (by linarith) hq0
  have hD_pos : 0 < gwCritDisc d p q := gwCritDisc_pos hp0 hp1 hq0 hq1 hsuper
  have hsq : Real.sqrt (gwCritDisc d p q) ^ 2 = gwCritDisc d p q := Real.sq_sqrt hD_pos.le
  have hsum : ((1 - p) * q) * (gwAlphaMinus d p q + gwAlphaPlus d p q) = gwCritB d p q := by
    unfold gwAlphaMinus gwAlphaPlus
    field_simp [hA_pos.ne']
    ring
  have hprod : ((1 - p) * q) * (gwAlphaMinus d p q * gwAlphaPlus d p q) = p * (1 - q) := by
    unfold gwAlphaMinus gwAlphaPlus
    have h1 : ((1 - p) * q) *
        (((gwCritB d p q - Real.sqrt (gwCritDisc d p q)) / (2 * ((1 - p) * q))) *
         ((gwCritB d p q + Real.sqrt (gwCritDisc d p q)) / (2 * ((1 - p) * q)))) =
        (gwCritB d p q ^ 2 - Real.sqrt (gwCritDisc d p q) ^ 2) / (4 * ((1 - p) * q)) := by
      field_simp [hA_pos.ne']
      ring
    rw [h1, hsq]
    unfold gwCritDisc
    field_simp [hA_pos.ne']
    ring
  have hexp : gwQuadN d p q r =
      -((1 - p) * q) * r ^ 2 + gwCritB d p q * r - p * (1 - q) := by
    unfold gwQuadN gwCritB; ring
  rw [hexp, ← hsum, ← hprod]
  ring

private lemma gwAlpha_bounds {d : ℕ} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hsuper : 1 < (d : ℝ) * (1 - p - q)) :
    0 < gwAlphaMinus d p q ∧ gwAlphaMinus d p q < 1 ∧ 1 < gwAlphaPlus d p q := by
  have hA_pos : 0 < (1 - p) * q := mul_pos (by linarith) hq0
  have hC_pos : 0 < p * (1 - q) := mul_pos hp0 (by linarith)
  have hD_pos : 0 < gwCritDisc d p q := gwCritDisc_pos hp0 hp1 hq0 hq1 hsuper
  have hsqrt_pos : 0 < Real.sqrt (gwCritDisc d p q) := Real.sqrt_pos.mpr hD_pos
  have hlt : gwAlphaMinus d p q < gwAlphaPlus d p q := by
    unfold gwAlphaMinus gwAlphaPlus
    have h2A : 0 < 2 * ((1 - p) * q) := by positivity
    rw [div_lt_div_iff_of_pos_right h2A]
    linarith
  have hN1_pos : 0 < gwQuadN d p q 1 := by
    unfold gwQuadN
    have h1 : ((1 - p) * 1 + p) * (q * 1 + (1 - q)) = 1 := by ring
    rw [h1, mul_one]; linarith
  rw [gwQuadN_factor hp0 hp1 hq0 hq1 hsuper 1] at hN1_pos
  have hprod_neg : (1 - gwAlphaMinus d p q) * (1 - gwAlphaPlus d p q) < 0 := by nlinarith
  have ham_lt1 : gwAlphaMinus d p q < 1 := by nlinarith
  have h1_ltap : 1 < gwAlphaPlus d p q := by nlinarith
  have hN0_neg : gwQuadN d p q 0 < 0 := by
    unfold gwQuadN; nlinarith
  rw [gwQuadN_factor hp0 hp1 hq0 hq1 hsuper 0] at hN0_neg
  have hprod_pos : 0 < gwAlphaMinus d p q * gwAlphaPlus d p q := by nlinarith
  have ham_pos : 0 < gwAlphaMinus d p q := by nlinarith
  exact ⟨ham_pos, ham_lt1, h1_ltap⟩

private lemma gwPhi_strictAntiOn_left {d : ℕ} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hsuper : 1 < (d : ℝ) * (1 - p - q)) :
    StrictAntiOn (gwPhi d p q) (Set.Ioc 0 (gwAlphaMinus d p q)) := by
  have hb := gwAlpha_bounds hp0 hp1 hq0 hq1 hsuper
  have hA_pos : 0 < (1 - p) * q := mul_pos (by linarith) hq0
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (gwAlphaMinus d p q)) ?_ ?_
  · intro r hr
    exact (hasDerivAt_gwPhi d hp0 hp1 hq0 hq1 hr.1).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ioc] at hr
    rw [(hasDerivAt_gwPhi d hp0 hp1 hq0 hq1 hr.1).deriv]
    have hden_pos : 0 < r * ((1 - p) * r + p) * (q * r + (1 - q)) := by
      have h1 : 0 < (1 - p) * r + p := by nlinarith [hr.1]
      have h2 : 0 < q * r + (1 - q) := by nlinarith [hr.1]
      exact mul_pos (mul_pos hr.1 h1) h2
    have hN_neg : gwQuadN d p q r < 0 := by
      rw [gwQuadN_factor hp0 hp1 hq0 hq1 hsuper r]
      have h1 : 0 < gwAlphaMinus d p q - r := sub_pos.mpr hr.2
      have h2 : 0 < gwAlphaPlus d p q - r := by linarith [hr.2, hb.2.1, hb.2.2]
      have hrew : -((1 - p) * q) * (r - gwAlphaMinus d p q) * (r - gwAlphaPlus d p q) =
          -((1 - p) * q * (gwAlphaMinus d p q - r) * (gwAlphaPlus d p q - r)) := by ring
      rw [hrew]
      have hpos : 0 < (1 - p) * q * (gwAlphaMinus d p q - r) * (gwAlphaPlus d p q - r) :=
        mul_pos (mul_pos hA_pos h1) h2
      linarith
    exact div_neg_of_neg_of_pos hN_neg hden_pos

private lemma gwPhi_strictMonoOn_mid {d : ℕ} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hsuper : 1 < (d : ℝ) * (1 - p - q)) :
    StrictMonoOn (gwPhi d p q) (Set.Icc (gwAlphaMinus d p q) (gwAlphaPlus d p q)) := by
  have hb := gwAlpha_bounds hp0 hp1 hq0 hq1 hsuper
  have hA_pos : 0 < (1 - p) * q := mul_pos (by linarith) hq0
  refine strictMonoOn_of_deriv_pos (convex_Icc (gwAlphaMinus d p q) (gwAlphaPlus d p q)) ?_ ?_
  · intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hb.1 hr.1
    exact (hasDerivAt_gwPhi d hp0 hp1 hq0 hq1 hr_pos).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Icc] at hr
    have hr_pos : 0 < r := lt_trans hb.1 hr.1
    rw [(hasDerivAt_gwPhi d hp0 hp1 hq0 hq1 hr_pos).deriv]
    have hden_pos : 0 < r * ((1 - p) * r + p) * (q * r + (1 - q)) := by
      have h1 : 0 < (1 - p) * r + p := by nlinarith
      have h2 : 0 < q * r + (1 - q) := by nlinarith
      positivity
    have hN_pos : 0 < gwQuadN d p q r := by
      rw [gwQuadN_factor hp0 hp1 hq0 hq1 hsuper r]
      have h1 : 0 < r - gwAlphaMinus d p q := sub_pos.mpr hr.1
      have h2 : 0 < gwAlphaPlus d p q - r := sub_pos.mpr hr.2
      have hrew : -((1 - p) * q) * (r - gwAlphaMinus d p q) * (r - gwAlphaPlus d p q) =
          (1 - p) * q * (r - gwAlphaMinus d p q) * (gwAlphaPlus d p q - r) := by ring
      rw [hrew]
      positivity
    exact div_pos hN_pos hden_pos

private lemma gwPhi_strictAntiOn_right {d : ℕ} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hsuper : 1 < (d : ℝ) * (1 - p - q)) :
    StrictAntiOn (gwPhi d p q) (Set.Ici (gwAlphaPlus d p q)) := by
  have hb := gwAlpha_bounds hp0 hp1 hq0 hq1 hsuper
  have hA_pos : 0 < (1 - p) * q := mul_pos (by linarith) hq0
  refine strictAntiOn_of_deriv_neg (convex_Ici (gwAlphaPlus d p q)) ?_ ?_
  · intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le (lt_trans zero_lt_one hb.2.2) hr
    exact (hasDerivAt_gwPhi d hp0 hp1 hq0 hq1 hr_pos).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    have hr_pos : 0 < r := lt_trans (lt_trans zero_lt_one hb.2.2) hr
    rw [(hasDerivAt_gwPhi d hp0 hp1 hq0 hq1 hr_pos).deriv]
    have hden_pos : 0 < r * ((1 - p) * r + p) * (q * r + (1 - q)) := by
      have h1 : 0 < (1 - p) * r + p := by nlinarith
      have h2 : 0 < q * r + (1 - q) := by nlinarith
      positivity
    have hN_neg : gwQuadN d p q r < 0 := by
      rw [gwQuadN_factor hp0 hp1 hq0 hq1 hsuper r]
      have hrap : gwAlphaPlus d p q < r := Set.mem_Ioi.mp hr
      have h1 : 0 < r - gwAlphaMinus d p q := by linarith [hb.2.1, hb.2.2, hrap]
      have h2 : 0 < r - gwAlphaPlus d p q := sub_pos.mpr hrap
      have hpos : 0 < (1 - p) * q * (r - gwAlphaMinus d p q) * (r - gwAlphaPlus d p q) :=
        mul_pos (mul_pos hA_pos h1) h2
      nlinarith
    exact div_neg_of_neg_of_pos hN_neg hden_pos

private lemma gwStepFD_rMax1_lt {d : ℕ} (hd : 1 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) :
    gwStepFD d p q (gwRMax1D d p q) < gwRMax1D d p q := by
  have hq1 : q < 1 := by linarith
  have hmax_pos : 0 < gwRMax1D d p q := by
    unfold gwRMax1D
    have h1mp : 0 < 1 - p := by linarith
    positivity
  have hT_lt : gwEdgeT p q (gwRMax1D d p q) < (1 - p) / q := by
    unfold gwEdgeT
    have hden : 0 < q * gwRMax1D d p q + (1 - q) := by nlinarith
    rw [div_lt_div_iff₀ hden hq0]
    have : p * q < (1 - p) * (1 - q) := by nlinarith
    nlinarith
  have hT_nn : 0 ≤ gwEdgeT p q (gwRMax1D d p q) :=
    (gwEdgeT_pos hp0 (by linarith) hq0 hq1 hmax_pos.le).le
  exact pow_lt_pow_left₀ hT_lt hT_nn (by omega)

private lemma gwRMin1_lt_gwStepFD {d : ℕ} (hd : 1 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) :
    gwRMin1D d p q < gwStepFD d p q (gwRMin1D d p q) := by
  have hq1 : q < 1 := by linarith
  have h1mq : 0 < 1 - q := by linarith
  have hmin_pos : 0 < gwRMin1D d p q := by unfold gwRMin1D; positivity
  have hT_gt : p / (1 - q) < gwEdgeT p q (gwRMin1D d p q) := by
    unfold gwEdgeT
    have hden : 0 < q * gwRMin1D d p q + (1 - q) := by nlinarith
    rw [div_lt_div_iff₀ h1mq hden]
    have : p * q < (1 - p) * (1 - q) := by nlinarith
    nlinarith
  exact pow_lt_pow_left₀ hT_gt (div_nonneg hp0.le h1mq.le) (by omega)

private lemma gwAlphaPlus_lt_gwRMax1D {d : ℕ} (hd : 1 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hsuper : 1 < (d : ℝ) * (1 - p - q)) :
    gwAlphaPlus d p q < gwRMax1D d p q := by
  have hp1 : p < 1 := by linarith
  have hq1 : q < 1 := by linarith
  have hb := gwAlpha_bounds hp0 hp1 hq0 hq1 hsuper
  have hgt1 : 1 < gwRMax1D d p q := by
    unfold gwRMax1D
    have h1 : 1 < (1 - p) / q := (one_lt_div hq0).mpr (by linarith)
    exact one_lt_pow₀ h1 (by omega)
  have hphi_neg : gwPhi d p q (gwRMax1D d p q) < 0 :=
    (gwPhi_neg_iff d hp0 hp1 hq0 hq1 (lt_trans zero_lt_one hgt1)).mpr
      (gwStepFD_rMax1_lt hd hp0 hq0 hpq)
  by_contra hle
  push Not at hle
  have hphi_pos : 0 < gwPhi d p q (gwRMax1D d p q) := by
    rw [← gwPhi_one d hp0 hp1 hq0 hq1]
    exact gwPhi_strictMonoOn_mid hp0 hp1 hq0 hq1 hsuper
      ⟨hb.2.1.le, hb.2.2.le⟩ ⟨(lt_trans hb.2.1 hgt1).le, hle⟩ hgt1
  linarith

private lemma gwRMin1D_lt_gwAlphaMinus {d : ℕ} (hd : 1 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hsuper : 1 < (d : ℝ) * (1 - p - q)) :
    gwRMin1D d p q < gwAlphaMinus d p q := by
  have hp1 : p < 1 := by linarith
  have hq1 : q < 1 := by linarith
  have h1mq : 0 < 1 - q := by linarith
  have hb := gwAlpha_bounds hp0 hp1 hq0 hq1 hsuper
  have hpos : 0 < gwRMin1D d p q := by unfold gwRMin1D; positivity
  have hlt1 : gwRMin1D d p q < 1 := by
    unfold gwRMin1D
    have h1 : p / (1 - q) < 1 := (div_lt_one h1mq).mpr (by linarith)
    exact pow_lt_one₀ (div_nonneg hp0.le h1mq.le) h1 (by omega)
  have hphi_pos : 0 < gwPhi d p q (gwRMin1D d p q) :=
    (gwPhi_pos_iff d hp0 hp1 hq0 hq1 hpos).mpr (gwRMin1_lt_gwStepFD hd hp0 hq0 hpq)
  by_contra hle
  push Not at hle
  have hphi_neg : gwPhi d p q (gwRMin1D d p q) < 0 := by
    rw [← gwPhi_one d hp0 hp1 hq0 hq1]
    exact gwPhi_strictMonoOn_mid hp0 hp1 hq0 hq1 hsuper
      ⟨hle, (lt_trans hlt1 hb.2.2).le⟩ ⟨hb.2.1.le, hb.2.2.le⟩ hlt1
  linarith

private lemma gwRMaxSeqD_gt_alphaPlus_and_strictAnti {d : ℕ} (hd : 1 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hsuper : 1 < (d : ℝ) * (1 - p - q)) :
    ∀ n : ℕ, gwAlphaPlus d p q < gwRMaxSeqD d p q n ∧
      gwRMaxSeqD d p q (n + 1) < gwRMaxSeqD d p q n
  | 0 => by
      refine ⟨gwAlphaPlus_lt_gwRMax1D hd hp0 hq0 hpq hsuper, ?_⟩
      rw [gwRMaxSeqD_succ, gwRMaxSeqD_zero]
      exact gwStepFD_rMax1_lt hd hp0 hq0 hpq
  | n + 1 => by
      have hp1 : p < 1 := by linarith
      have hq1 : q < 1 := by linarith
      have hb := gwAlpha_bounds hp0 hp1 hq0 hq1 hsuper
      have ih := gwRMaxSeqD_gt_alphaPlus_and_strictAnti hd hp0 hq0 hpq hsuper n
      have hap_pos : 0 < gwAlphaPlus d p q := lt_trans zero_lt_one hb.2.2
      have hf_ap : gwAlphaPlus d p q < gwStepFD d p q (gwAlphaPlus d p q) := by
        rw [← gwPhi_pos_iff d hp0 hp1 hq0 hq1 hap_pos, ← gwPhi_one d hp0 hp1 hq0 hq1]
        exact gwPhi_strictMonoOn_mid hp0 hp1 hq0 hq1 hsuper
          ⟨hb.2.1.le, hb.2.2.le⟩ ⟨(lt_trans hb.2.1 hb.2.2).le, le_rfl⟩ hb.2.2
      have hgt : gwAlphaPlus d p q < gwRMaxSeqD d p q (n + 1) := by
        rw [gwRMaxSeqD_succ]
        exact lt_trans hf_ap (gwStepFD_strictMonoOn hd hp0 hq0 hpq hap_pos.le ih.1)
      refine ⟨hgt, ?_⟩
      have hnn : 0 ≤ gwRMaxSeqD d p q (n + 1) := (lt_trans hap_pos hgt).le
      calc gwRMaxSeqD d p q (n + 2)
          = gwStepFD d p q (gwRMaxSeqD d p q (n + 1)) := gwRMaxSeqD_succ d p q (n + 1)
        _ < gwStepFD d p q (gwRMaxSeqD d p q n) :=
            gwStepFD_strictMonoOn hd hp0 hq0 hpq hnn ih.2
        _ = gwRMaxSeqD d p q (n + 1) := (gwRMaxSeqD_succ d p q n).symm

private lemma gwRMinSeqD_pos_and_lt_alphaMinus_and_strictMono {d : ℕ} (hd : 1 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hsuper : 1 < (d : ℝ) * (1 - p - q)) :
    ∀ n : ℕ, 0 < gwRMinSeqD d p q n ∧ gwRMinSeqD d p q n < gwAlphaMinus d p q ∧
      gwRMinSeqD d p q n < gwRMinSeqD d p q (n + 1)
  | 0 => by
      have h1mq : 0 < 1 - q := by linarith
      have hpos : 0 < gwRMinSeqD d p q 0 := by
        rw [gwRMinSeqD_zero]; unfold gwRMin1D; positivity
      refine ⟨hpos, gwRMin1D_lt_gwAlphaMinus hd hp0 hq0 hpq hsuper, ?_⟩
      rw [gwRMinSeqD_succ, gwRMinSeqD_zero]
      exact gwRMin1_lt_gwStepFD hd hp0 hq0 hpq
  | n + 1 => by
      have hp1 : p < 1 := by linarith
      have hq1 : q < 1 := by linarith
      have hb := gwAlpha_bounds hp0 hp1 hq0 hq1 hsuper
      have ih := gwRMinSeqD_pos_and_lt_alphaMinus_and_strictMono hd hp0 hq0 hpq hsuper n
      have hpos : 0 < gwRMinSeqD d p q (n + 1) := lt_trans ih.1 ih.2.2
      have hf_am : gwStepFD d p q (gwAlphaMinus d p q) < gwAlphaMinus d p q := by
        rw [← gwPhi_neg_iff d hp0 hp1 hq0 hq1 hb.1, ← gwPhi_one d hp0 hp1 hq0 hq1]
        exact gwPhi_strictMonoOn_mid hp0 hp1 hq0 hq1 hsuper
          ⟨le_rfl, (lt_trans hb.2.1 hb.2.2).le⟩ ⟨hb.2.1.le, hb.2.2.le⟩ hb.2.1
      have hlt : gwRMinSeqD d p q (n + 1) < gwAlphaMinus d p q := by
        rw [gwRMinSeqD_succ]
        exact lt_trans (gwStepFD_strictMonoOn hd hp0 hq0 hpq ih.1.le ih.2.1) hf_am
      refine ⟨hpos, hlt, ?_⟩
      rw [gwRMinSeqD_succ, gwRMinSeqD_succ]
      exact gwStepFD_strictMonoOn hd hp0 hq0 hpq ih.1.le ih.2.2

lemma tendsto_gwRMaxSeqD {d : ℕ} (hd : 1 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hsuper : 1 < (d : ℝ) * (1 - p - q)) :
    Filter.Tendsto (gwRMaxSeqD d p q) Filter.atTop (nhds (gwRPlusD d p q)) := by
  have hanti : Antitone (gwRMaxSeqD d p q) :=
    antitone_nat_of_succ_le fun n =>
      (gwRMaxSeqD_gt_alphaPlus_and_strictAnti hd hp0 hq0 hpq hsuper n).2.le
  have hbdd : BddBelow (Set.range (gwRMaxSeqD d p q)) := by
    refine ⟨gwAlphaPlus d p q, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (gwRMaxSeqD_gt_alphaPlus_and_strictAnti hd hp0 hq0 hpq hsuper n).1.le
  exact tendsto_atTop_ciInf hanti hbdd

lemma tendsto_gwRMinSeqD {d : ℕ} (hd : 1 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hsuper : 1 < (d : ℝ) * (1 - p - q)) :
    Filter.Tendsto (gwRMinSeqD d p q) Filter.atTop (nhds (gwRMinusD d p q)) := by
  have hmono : Monotone (gwRMinSeqD d p q) :=
    monotone_nat_of_le_succ fun n =>
      (gwRMinSeqD_pos_and_lt_alphaMinus_and_strictMono hd hp0 hq0 hpq hsuper n).2.2.le
  have hbdd : BddAbove (Set.range (gwRMinSeqD d p q)) := by
    refine ⟨gwAlphaMinus d p q, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (gwRMinSeqD_pos_and_lt_alphaMinus_and_strictMono hd hp0 hq0 hpq hsuper n).2.1.le
  exact tendsto_atTop_ciSup hmono hbdd

lemma gwRMinusD_lt_one_lt_gwRPlusD {d : ℕ} (hd : 1 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hsuper : 1 < (d : ℝ) * (1 - p - q)) :
    0 < gwRMinusD d p q ∧ gwRMinusD d p q < 1 ∧ 1 < gwRPlusD d p q := by
  have hp1 : p < 1 := by linarith
  have hq1 : q < 1 := by linarith
  have hb := gwAlpha_bounds hp0 hp1 hq0 hq1 hsuper
  have hbdd_min : BddAbove (Set.range (gwRMinSeqD d p q)) := by
    refine ⟨gwAlphaMinus d p q, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (gwRMinSeqD_pos_and_lt_alphaMinus_and_strictMono hd hp0 hq0 hpq hsuper n).2.1.le
  have hm_pos : 0 < gwRMinusD d p q :=
    lt_of_lt_of_le
      (gwRMinSeqD_pos_and_lt_alphaMinus_and_strictMono hd hp0 hq0 hpq hsuper 0).1
      (le_ciSup hbdd_min 0)
  have hm_le_am : gwRMinusD d p q ≤ gwAlphaMinus d p q :=
    ciSup_le fun n =>
      (gwRMinSeqD_pos_and_lt_alphaMinus_and_strictMono hd hp0 hq0 hpq hsuper n).2.1.le
  have hap_le_rp : gwAlphaPlus d p q ≤ gwRPlusD d p q :=
    le_ciInf fun n =>
      (gwRMaxSeqD_gt_alphaPlus_and_strictAnti hd hp0 hq0 hpq hsuper n).1.le
  exact ⟨hm_pos, lt_of_le_of_lt hm_le_am hb.2.1, lt_of_lt_of_le hb.2.2 hap_le_rp⟩

private lemma gwStepFD_gwRPlusD {d : ℕ} (hd : 1 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hsuper : 1 < (d : ℝ) * (1 - p - q)) :
    gwStepFD d p q (gwRPlusD d p q) = gwRPlusD d p q := by
  have hq1 : q < 1 := by linarith
  have hb := gwRMinusD_lt_one_lt_gwRPlusD hd hp0 hq0 hpq hsuper
  have htend := tendsto_gwRMaxSeqD hd hp0 hq0 hpq hsuper
  have htend_succ : Filter.Tendsto (fun n => gwRMaxSeqD d p q (n + 1)) Filter.atTop
      (nhds (gwRPlusD d p q)) := (Filter.tendsto_add_atTop_iff_nat 1).mpr htend
  have htend_f : Filter.Tendsto (fun n => gwStepFD d p q (gwRMaxSeqD d p q n)) Filter.atTop
      (nhds (gwStepFD d p q (gwRPlusD d p q))) :=
    (continuousAt_gwStepFD d hq0 hq1 (lt_trans zero_lt_one hb.2.2).le (p := p)).tendsto.comp htend
  have hfun_eq : (fun n => gwRMaxSeqD d p q (n + 1)) =
      (fun n => gwStepFD d p q (gwRMaxSeqD d p q n)) := funext (gwRMaxSeqD_succ d p q)
  rw [hfun_eq] at htend_succ
  exact tendsto_nhds_unique htend_f htend_succ

private lemma gwStepFD_gwRMinusD {d : ℕ} (hd : 1 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hsuper : 1 < (d : ℝ) * (1 - p - q)) :
    gwStepFD d p q (gwRMinusD d p q) = gwRMinusD d p q := by
  have hq1 : q < 1 := by linarith
  have hb := gwRMinusD_lt_one_lt_gwRPlusD hd hp0 hq0 hpq hsuper
  have htend := tendsto_gwRMinSeqD hd hp0 hq0 hpq hsuper
  have htend_succ : Filter.Tendsto (fun n => gwRMinSeqD d p q (n + 1)) Filter.atTop
      (nhds (gwRMinusD d p q)) := (Filter.tendsto_add_atTop_iff_nat 1).mpr htend
  have htend_f : Filter.Tendsto (fun n => gwStepFD d p q (gwRMinSeqD d p q n)) Filter.atTop
      (nhds (gwStepFD d p q (gwRMinusD d p q))) :=
    (continuousAt_gwStepFD d hq0 hq1 hb.1.le (p := p)).tendsto.comp htend
  have hfun_eq : (fun n => gwRMinSeqD d p q (n + 1)) =
      (fun n => gwStepFD d p q (gwRMinSeqD d p q n)) := funext (gwRMinSeqD_succ d p q)
  rw [hfun_eq] at htend_succ
  exact tendsto_nhds_unique htend_f htend_succ

/-- For every `r ∈ (1, r_+)`, `r < f_d(r)` (unique upper fixed point!). -/
lemma gwStepFD_gt_self_of_Ioo_one_rPlus {d : ℕ} (hd : 1 ≤ d) {p q r : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hsuper : 1 < (d : ℝ) * (1 - p - q))
    (h1 : 1 < r) (h2 : r < gwRPlusD d p q) : r < gwStepFD d p q r := by
  have hp1 : p < 1 := by linarith
  have hq1 : q < 1 := by linarith
  have hα := gwAlpha_bounds hp0 hp1 hq0 hq1 hsuper
  have hrp_ge : gwAlphaPlus d p q ≤ gwRPlusD d p q :=
    le_ciInf fun n =>
      (gwRMaxSeqD_gt_alphaPlus_and_strictAnti hd hp0 hq0 hpq hsuper n).1.le
  have hrp_pos : 0 < gwRPlusD d p q := lt_of_lt_of_le (lt_trans zero_lt_one hα.2.2) hrp_ge
  have hphi_rp : gwPhi d p q (gwRPlusD d p q) = 0 :=
    (gwPhi_zero_iff d hp0 hp1 hq0 hq1 hrp_pos).mpr (gwStepFD_gwRPlusD hd hp0 hq0 hpq hsuper)
  rw [← gwPhi_pos_iff d hp0 hp1 hq0 hq1 (lt_trans zero_lt_one h1)]
  rcases le_or_gt r (gwAlphaPlus d p q) with hle | hgt
  · rw [← gwPhi_one d hp0 hp1 hq0 hq1]
    exact gwPhi_strictMonoOn_mid hp0 hp1 hq0 hq1 hsuper
      ⟨hα.2.1.le, hα.2.2.le⟩ ⟨(lt_trans hα.2.1 h1).le, hle⟩ h1
  · rw [← hphi_rp]
    exact gwPhi_strictAntiOn_right hp0 hp1 hq0 hq1 hsuper hgt.le hrp_ge h2

/-- For every `r ∈ (r_-, 1)`, `f_d(r) < r` (unique lower fixed point!). -/
lemma gwStepFD_lt_self_of_Ioo_rMinus_one {d : ℕ} (hd : 1 ≤ d) {p q r : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hsuper : 1 < (d : ℝ) * (1 - p - q))
    (h1 : gwRMinusD d p q < r) (h2 : r < 1) : gwStepFD d p q r < r := by
  have hp1 : p < 1 := by linarith
  have hq1 : q < 1 := by linarith
  have hα := gwAlpha_bounds hp0 hp1 hq0 hq1 hsuper
  have hrm := gwRMinusD_lt_one_lt_gwRPlusD hd hp0 hq0 hpq hsuper
  have hrm_le : gwRMinusD d p q ≤ gwAlphaMinus d p q :=
    ciSup_le fun n =>
      (gwRMinSeqD_pos_and_lt_alphaMinus_and_strictMono hd hp0 hq0 hpq hsuper n).2.1.le
  have hr_pos : 0 < r := lt_trans hrm.1 h1
  have hphi_rm : gwPhi d p q (gwRMinusD d p q) = 0 :=
    (gwPhi_zero_iff d hp0 hp1 hq0 hq1 hrm.1).mpr (gwStepFD_gwRMinusD hd hp0 hq0 hpq hsuper)
  rw [← gwPhi_neg_iff d hp0 hp1 hq0 hq1 hr_pos]
  rcases le_or_gt r (gwAlphaMinus d p q) with hle | hgt
  · rw [← hphi_rm]
    exact gwPhi_strictAntiOn_left hp0 hp1 hq0 hq1 hsuper ⟨hrm.1, hrm_le⟩ ⟨hr_pos, hle⟩ h1
  · rw [← gwPhi_one d hp0 hp1 hq0 hq1]
    exact gwPhi_strictMonoOn_mid hp0 hp1 hq0 hq1 hsuper
      ⟨hgt.le, (lt_trans h2 hα.2.2).le⟩ ⟨hα.2.1.le, hα.2.2.le⟩ h2

/-- Exact `d`-ary tree likelihood-ratio envelope: every symbol of `exactDTreeChan d (n + 1)` has
ratio in `[gwRMinSeqD d p q n, gwRMaxSeqD d p q n]`. -/
lemma exactDTreeChan_ratio_envelope (d : ℕ) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) :
    ∀ (n : ℕ) (t : DTree d (n + 1)),
      gwRMinSeqD d p q n *
          (exactDTreeChan d (le_of_lt hp0) (by linarith) (le_of_lt hq0) (by linarith) (n + 1)).Q t ≤
        (exactDTreeChan d (le_of_lt hp0) (by linarith) (le_of_lt hq0) (by linarith) (n + 1)).P t ∧
      (exactDTreeChan d (le_of_lt hp0) (by linarith) (le_of_lt hq0) (by linarith) (n + 1)).P t ≤
        gwRMaxSeqD d p q n *
          (exactDTreeChan d (le_of_lt hp0) (by linarith) (le_of_lt hq0) (by linarith) (n + 1)).Q t
  | 0, t => exactDTreeChan_depth1_ratio_bounds d hp0 hq0 hpq 0 t
  | n + 1, .node c => by
      have hp1 : p < 1 := by linarith
      have hq1 : q < 1 := by linarith
      have hmin_nn : 0 ≤ gwRMinSeqD d p q n := by
        clear c
        induction n with
        | zero =>
            rw [gwRMinSeqD_zero]; unfold gwRMin1D
            exact pow_nonneg (div_nonneg hp0.le (by linarith)) d
        | succ k ih =>
            rw [gwRMinSeqD_succ]
            exact (gwStepFD_pos hp0 hp1 hq0 hq1 ih).le
      have hmax_nn : 0 ≤ gwRMaxSeqD d p q n := by
        clear c hmin_nn
        induction n with
        | zero =>
            rw [gwRMaxSeqD_zero]; unfold gwRMax1D
            exact pow_nonneg (div_nonneg (by linarith) hq0.le) d
        | succ k ih =>
            rw [gwRMaxSeqD_succ]
            exact (gwStepFD_pos hp0 hp1 hq0 hq1 ih).le
      let r : Fin d → ℝ := fun i =>
        probDTree d p q (n + 1) .zero (c i) / probDTree d p q (n + 1) .one (c i)
      have hchild_eq : ∀ i : Fin d,
          childProb p q (probDTree d p q (n + 1) .zero) (probDTree d p q (n + 1) .one) .zero (c i) =
            gwEdgeT p q (r i) *
              childProb p q (probDTree d p q (n + 1) .zero)
                (probDTree d p q (n + 1) .one) .one (c i) := by
        intro i
        have hQu : 0 < probDTree d p q (n + 1) .one (c i) :=
          probDTree_pos_of_pos hp0 hp1 hq0 hq1 n .one (c i)
        have hPu : 0 ≤ probDTree d p q (n + 1) .zero (c i) :=
          probDTree_nonneg hp0.le hp1.le hq0.le hq1.le (n + 1) .zero (c i)
        have hr_nn : 0 ≤ r i := div_nonneg hPu hQu.le
        have hden : 0 < q * r i + (1 - q) := by nlinarith
        dsimp [r, childProb, gwEdgeT]
        field_simp [hQu.ne', hden.ne']
      have hr_bounds : ∀ i : Fin d, gwRMinSeqD d p q n ≤ r i ∧ r i ≤ gwRMaxSeqD d p q n := by
        intro i
        have hih := exactDTreeChan_ratio_envelope d hp0 hq0 hpq n (c i)
        have hQu : 0 < probDTree d p q (n + 1) .one (c i) :=
          probDTree_pos_of_pos hp0 hp1 hq0 hq1 n .one (c i)
        exact ⟨(le_div_iff₀ hQu).mpr hih.1, (div_le_iff₀ hQu).mpr hih.2⟩
      have hT_lo : ∀ i : Fin d, gwEdgeT p q (gwRMinSeqD d p q n) ≤ gwEdgeT p q (r i) := fun i =>
        gwEdgeT_monoOn hp0.le hq0 hpq hmin_nn (hr_bounds i).1
      have hT_hi : ∀ i : Fin d, gwEdgeT p q (r i) ≤ gwEdgeT p q (gwRMaxSeqD d p q n) := fun i =>
        gwEdgeT_monoOn hp0.le hq0 hpq (le_trans hmin_nn (hr_bounds i).1) (hr_bounds i).2
      have hTmin_nn : 0 ≤ gwEdgeT p q (gwRMinSeqD d p q n) :=
        (gwEdgeT_pos hp0 hp1 hq0 hq1 hmin_nn).le
      have hTr_nn : ∀ i : Fin d, 0 ≤ gwEdgeT p q (r i) := fun i =>
        (gwEdgeT_pos hp0 hp1 hq0 hq1 (le_trans hmin_nn (hr_bounds i).1)).le
      have hQnode_nn : 0 ≤ probDTree d p q (n + 2) .one (.node c) :=
        probDTree_nonneg hp0.le hp1.le hq0.le hq1.le (n + 2) .one (.node c)
      have hPnode : probDTree d p q (n + 2) .zero (.node c) =
          (∏ i : Fin d, gwEdgeT p q (r i)) * probDTree d p q (n + 2) .one (.node c) := by
        change (∏ i : Fin d,
            childProb p q (probDTree d p q (n + 1) .zero)
              (probDTree d p q (n + 1) .one) .zero (c i)) =
          (∏ i : Fin d, gwEdgeT p q (r i)) *
          (∏ i : Fin d,
            childProb p q (probDTree d p q (n + 1) .zero)
              (probDTree d p q (n + 1) .one) .one (c i))
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => hchild_eq i
      change gwRMinSeqD d p q (n + 1) * probDTree d p q (n + 2) .one (.node c) ≤
          probDTree d p q (n + 2) .zero (.node c) ∧
        probDTree d p q (n + 2) .zero (.node c) ≤
          gwRMaxSeqD d p q (n + 1) * probDTree d p q (n + 2) .one (.node c)
      rw [hPnode, gwRMinSeqD_succ, gwRMaxSeqD_succ]
      unfold gwStepFD
      constructor
      · refine mul_le_mul_of_nonneg_right ?_ hQnode_nn
        have hprod :
            (∏ _i : Fin d, gwEdgeT p q (gwRMinSeqD d p q n)) ≤
              ∏ i : Fin d, gwEdgeT p q (r i) := by
          gcongr with i _
          exact hT_lo i
        simpa [Finset.prod_const] using hprod
      · refine mul_le_mul_of_nonneg_right ?_ hQnode_nn
        have hprod :
            (∏ i : Fin d, gwEdgeT p q (r i)) ≤
              ∏ _i : Fin d, gwEdgeT p q (gwRMaxSeqD d p q n) := by
          gcongr with i _
          · exact fun j _ => hTr_nn j
          · exact hT_hi i
        simpa [Finset.prod_const] using hprod

lemma treeLorenzInfD_le_rPlus_mul {d : ℕ} (hd : 1 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hsuper : 1 < (d : ℝ) * (1 - p - q))
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    treeLorenzInfD d (le_of_lt hp0) (by linarith) (le_of_lt hq0) (by linarith) x ≤
      gwRPlusD d p q * x := by
  have htend : Filter.Tendsto (fun n => gwRMaxSeqD d p q n * x) Filter.atTop
      (nhds (gwRPlusD d p q * x)) :=
    (tendsto_gwRMaxSeqD hd hp0 hq0 hpq hsuper).mul_const x
  refine ge_of_tendsto htend (Filter.Eventually.of_forall fun n => ?_)
  exact (treeLorenzInfD_le d _ _ _ _ n hx0 hx1).trans
    (chanLorenz_le_mul_of_ratio_le _
      (fun t => (exactDTreeChan_ratio_envelope d hp0 hq0 hpq n t).2) hx0 hx1)

lemma rMinus_mul_le_one_sub_treeLorenzInfD {d : ℕ} (hd : 1 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hsuper : 1 < (d : ℝ) * (1 - p - q))
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    gwRMinusD d p q * (1 - x) ≤
      1 - treeLorenzInfD d (le_of_lt hp0) (by linarith) (le_of_lt hq0) (by linarith) x := by
  have htend : Filter.Tendsto (fun n => gwRMinSeqD d p q n * (1 - x)) Filter.atTop
      (nhds (gwRMinusD d p q * (1 - x))) :=
    (tendsto_gwRMinSeqD hd hp0 hq0 hpq hsuper).mul_const (1 - x)
  refine le_of_tendsto htend (Filter.Eventually.of_forall fun n => ?_)
  have h1 := mul_one_sub_le_one_sub_chanLorenz_of_le_ratio
    (exactDTreeChan d (le_of_lt hp0) (by linarith) (le_of_lt hq0) (by linarith) (n + 1))
    (fun t => (exactDTreeChan_ratio_envelope d hp0 hq0 hpq n t).1) hx0 hx1
  have h2 := treeLorenzInfD_le d (le_of_lt hp0) (by linarith) (le_of_lt hq0) (by linarith)
    n hx0 hx1
  dsimp [treeLorenzD] at h2
  linarith

/-- The set of secant slopes `L_∞(x) / x` for `x ∈ (0, 1]`. -/
def treeSlopeZeroSetD (d : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : Set ℝ :=
  { s : ℝ | ∃ x ∈ Set.Ioc (0 : ℝ) 1, s = treeLorenzInfD d hp0 hp1 hq0 hq1 x / x }

/-- The set of secant slopes `(1 - L_∞(x)) / (1 - x)` for `x ∈ [0, 1)`. -/
def treeSlopeOneSetD (d : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : Set ℝ :=
  { s : ℝ | ∃ x ∈ Set.Ico (0 : ℝ) 1, s = (1 - treeLorenzInfD d hp0 hp1 hq0 hq1 x) / (1 - x) }

/-- **All-`d` Endpoint Pinning at `x = 0+` (`sup_{x ∈ (0, 1]} L_∞(x) / x = r_+`):**
Proved by the one-generation `d`-fold product test `f_n^{⊗ d}` + uniform convergence. -/
theorem treeLorenzInfD_slope_zero_eq_rPlus {d : ℕ} (hd : 2 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hest : EstimableD d p q) :
    sSup (treeSlopeZeroSetD d (le_of_lt hp0) (by linarith) (le_of_lt hq0) (by linarith)) =
      gwRPlusD d p q := by
  have hd1 : 1 ≤ d := by omega
  have hp1 : p ≤ 1 := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hsuper : 1 < (d : ℝ) * (1 - p - q) :=
    one_lt_d_mul_theta_of_estimableD hd hp0.le hq0.le hpq hest
  set S := treeSlopeZeroSetD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1
  set sPlus := sSup S
  have hS_ne : S.Nonempty := ⟨1, 1, ⟨zero_lt_one, le_rfl⟩, by rw [treeLorenzInfD_one, div_one]⟩
  have hS_bdd : BddAbove S := by
    refine ⟨gwRPlusD d p q, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [div_le_iff₀ hx.1]
    exact treeLorenzInfD_le_rPlus_mul hd1 hp0 hq0 hpq hsuper hx.1.le hx.2
  have hsPlus_le : sPlus ≤ gwRPlusD d p q := by
    refine csSup_le hS_ne ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [div_le_iff₀ hx.1]
    exact treeLorenzInfD_le_rPlus_mul hd1 hp0 hq0 hpq hsuper hx.1.le hx.2
  rcases hest with ⟨ε₀, hε₀, htv⟩
  have hLinf_half : 1 / 2 + ε₀ / 2 ≤
      treeLorenzInfD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 (1 / 2) := by
    refine le_ciInf fun n => ?_
    have htri := chanTV_mul_min_le_chanLorenz_sub
      (exactDTreeChan d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 (n + 1))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hmin : min (1 / 2 : ℝ) (1 - 1 / 2) = 1 / 2 := by norm_num
    rw [hmin, chanTV_exactDTreeChan] at htri
    have hn := htv (n + 1)
    dsimp [treeLorenzD]
    linarith
  have h1_lt_sPlus : 1 < sPlus := by
    have hmem : (treeLorenzInfD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 (1 / 2) / (1 / 2)) ∈ S :=
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    have hle := le_csSup hS_bdd hmem
    linarith
  refine le_antisymm hsPlus_le ?_
  by_contra hlt
  push Not at hlt
  have hf_gt : sPlus < gwStepFD d p q sPlus :=
    gwStepFD_gt_self_of_Ioo_one_rPlus hd1 hp0 hq0 hpq hsuper h1_lt_sPlus hlt
  have hcont := continuousAt_gwStepFD d hq0 (by linarith : q < 1)
    (lt_trans zero_lt_one h1_lt_sPlus).le (p := p)
  have hnhds : {r : ℝ | sPlus < gwStepFD d p q r} ∈ nhds sPlus :=
    hcont.preimage_mem_nhds (Ioi_mem_nhds hf_gt)
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨δc, hδc_pos, hball⟩
  set s' : ℝ := max 1 (sPlus - δc / 2)
  have hs'_ge1 : 1 ≤ s' := le_max_left _ _
  have hs'_lt : s' < sPlus := max_lt h1_lt_sPlus (by linarith)
  have hs'_ball : s' ∈ Metric.ball sPlus δc := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs'_lt)]
    have : sPlus - δc / 2 ≤ s' := le_max_right _ _
    linarith
  have hfs'_gt : sPlus < gwStepFD d p q s' := hball hs'_ball
  obtain ⟨val, ⟨x₀, hx₀, rfl⟩, hval_gt⟩ := exists_lt_of_lt_csSup hS_ne hs'_lt
  have hLinf_gt : s' * x₀ < treeLorenzInfD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 x₀ :=
    (lt_div_iff₀ hx₀.1).mp hval_gt
  have h1mq : 0 < 1 - q := by linarith
  set Xmin : ℝ := ((1 - q) * x₀) ^ d
  have hXmin_pos : 0 < Xmin := by dsimp [Xmin]; have := hx₀.1; positivity
  set δ : ℝ := (gwStepFD d p q s' - sPlus) * Xmin
  have hδ_pos : 0 < δ := mul_pos (sub_pos.mpr hfs'_gt) hXmin_pos
  obtain ⟨N, hN⟩ := treeLorenzD_uniform_converge d hp0 hq0 hpq (δ / 2) (by linarith)
  let C := exactDTreeChan d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 (N + 1)
  have hLN1_gt : s' * x₀ < chanLorenz C x₀ :=
    lt_of_lt_of_le hLinf_gt
      (treeLorenzInfD_le d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 N hx₀.1.le hx₀.2)
  obtain ⟨y₀, ⟨f, hf, hfQ, rfl⟩, hy₀_gt⟩ :=
    exists_lt_of_lt_csSup (chanLorenzSet_nonempty C hx₀.1.le hx₀.2) hLN1_gt
  set y : ℝ := ∑ t, f t * C.P t
  have hy_nn : 0 ≤ y := Finset.sum_nonneg fun t _ => mul_nonneg (hf t).1 (C.P_nonneg t)
  let T := treeStepD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 C
  let g : (Fin d → DTree d (N + 1)) → ℝ := fun u => ∏ i : Fin d, f (u i)
  have hg_bounds : ∀ u, 0 ≤ g u ∧ g u ≤ 1 := fun u => by
    dsimp [g]
    refine ⟨Finset.prod_nonneg fun i _ => (hf (u i)).1, ?_⟩
    calc (∏ i : Fin d, f (u i))
        ≤ ∏ _i : Fin d, (1 : ℝ) := by
          gcongr with i _
          · exact fun j _ => (hf (u j)).1
          · exact (hf (u i)).2
      _ = 1 := by simp
  set X : ℝ := ∑ u, g u * T.Q u
  set Y : ℝ := ∑ u, g u * T.P u
  have hX_eq : X = (q * y + (1 - q) * x₀) ^ d := by
    have h1 : ∑ t, f t * childProb p q C.P C.Q .one t = q * y + (1 - q) * x₀ := by
      simp only [childProb, mul_add]
      rw [Finset.sum_add_distrib]
      have ha : ∑ t, f t * (q * C.P t) = q * y := by
        dsimp [y]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
      have hb : ∑ t, f t * ((1 - q) * C.Q t) = (1 - q) * x₀ := by
        rw [← hfQ, Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
      rw [ha, hb]
    dsimp [X, g, T, treeStepD, prodChanD, edgeChan]
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (_ : Fin d) (t : DTree d (N + 1)) =>
      f t * childProb p q C.P C.Q .one t)]
    simp [h1]
  have hY_eq : Y = ((1 - p) * y + p * x₀) ^ d := by
    have h1 : ∑ t, f t * childProb p q C.P C.Q .zero t = (1 - p) * y + p * x₀ := by
      simp only [childProb, mul_add]
      rw [Finset.sum_add_distrib]
      have ha : ∑ t, f t * ((1 - p) * C.P t) = (1 - p) * y := by
        dsimp [y]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
      have hb : ∑ t, f t * (p * C.Q t) = p * x₀ := by
        rw [← hfQ, Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
      rw [ha, hb]
    dsimp [Y, g, T, treeStepD, prodChanD, edgeChan]
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (_ : Fin d) (t : DTree d (N + 1)) =>
      f t * childProb p q C.P C.Q .zero t)]
    simp [h1]
  have hX_ge_min : Xmin ≤ X := by
    rw [hX_eq]; dsimp [Xmin]
    have hbase : (1 - q) * x₀ ≤ q * y + (1 - q) * x₀ := by nlinarith
    have hpos_base : 0 ≤ (1 - q) * x₀ := mul_nonneg h1mq.le hx₀.1.le
    exact pow_le_pow_left₀ hpos_base hbase d
  have hX_pos : 0 < X := lt_of_lt_of_le hXmin_pos hX_ge_min
  have hX_le1 : X ≤ 1 := by
    calc
      X ≤ ∑ u, 1 * T.Q u :=
        Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hg_bounds u).2 (T.Q_nonneg u)
      _ = 1 := by simp [T.sum_Q]
  have hY_eq_fX : Y = gwStepFD d p q (y / x₀) * X := by
    have hbase_pos : 0 < q * y + (1 - q) * x₀ := by
      have hqy : 0 ≤ q * y := mul_nonneg hq0.le hy_nn
      have h1mqu : 0 < (1 - q) * x₀ := mul_pos h1mq hx₀.1
      linarith only [hqy, h1mqu]
    have hT_eq : gwEdgeT p q (y / x₀) = ((1 - p) * y + p * x₀) / (q * y + (1 - q) * x₀) := by
      unfold gwEdgeT
      have hx0_ne : x₀ ≠ 0 := hx₀.1.ne'
      have hnum : ((1 - p) * (y / x₀) + p) * x₀ = (1 - p) * y + p * x₀ := by field_simp [hx0_ne]
      have hden : (q * (y / x₀) + (1 - q)) * x₀ = q * y + (1 - q) * x₀ := by field_simp [hx0_ne]
      rw [← hnum, ← hden, mul_div_mul_right _ _ hx0_ne]
    rw [hY_eq, hX_eq]
    unfold gwStepFD
    rw [hT_eq, div_pow, div_mul_cancel₀ _ (pow_pos hbase_pos d).ne']
  have hs'_lt_ratio : s' < y / x₀ := (lt_div_iff₀ hx₀.1).mpr hy₀_gt
  have hY_gt : gwStepFD d p q s' * X < Y := by
    rw [hY_eq_fX]
    exact mul_lt_mul_of_pos_right
      (gwStepFD_strictMonoOn hd1 hp0 hq0 hpq (le_trans zero_le_one hs'_ge1) hs'_lt_ratio) hX_pos
  have hY_le_L2 : Y ≤ treeLorenzD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 (N + 2) X := by
    rw [treeLorenzD_succ_eq_treeStepD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 (N + 1)
      hX_pos.le hX_le1]
    exact le_chanLorenz_of_mem T ⟨g, hg_bounds, rfl, rfl⟩
  have hunif := hN (N + 1) (Nat.le_succ N) X ⟨hX_pos.le, hX_le1⟩
  have hLinf_X_gt : sPlus * X < treeLorenzInfD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 X := by
    have hgap : δ ≤ (gwStepFD d p q s' - sPlus) * X :=
      mul_le_mul_of_nonneg_left hX_ge_min (sub_pos.mpr hfs'_gt).le
    linarith
  have hmem_X : (treeLorenzInfD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 X / X) ∈ S :=
    ⟨X, ⟨hX_pos, hX_le1⟩, rfl⟩
  have hle_sPlus : treeLorenzInfD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 X / X ≤ sPlus :=
    le_csSup hS_bdd hmem_X
  have := (div_le_iff₀ hX_pos).mp hle_sPlus
  linarith

/-- **All-`d` Endpoint Pinning at `x = 1-` (`inf_{x ∈ [0, 1)} (1 - L_∞(x)) / (1 - x) = r_-`):**
Symmetric one-generation `d`-fold product test `1 - f_n^{⊗ d}` + uniform convergence. -/
theorem treeLorenzInfD_slope_one_eq_rMinus {d : ℕ} (hd : 2 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hest : EstimableD d p q) :
    sInf (treeSlopeOneSetD d (le_of_lt hp0) (by linarith) (le_of_lt hq0) (by linarith)) =
      gwRMinusD d p q := by
  have hd1 : 1 ≤ d := by omega
  have hp1 : p ≤ 1 := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hsuper : 1 < (d : ℝ) * (1 - p - q) :=
    one_lt_d_mul_theta_of_estimableD hd hp0.le hq0.le hpq hest
  set S := treeSlopeOneSetD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1
  set sMinus := sInf S
  have hS_ne : S.Nonempty := by
    refine ⟨1, 0, ⟨le_rfl, zero_lt_one⟩, ?_⟩
    rw [treeLorenzInfD_zero d hp0 (by linarith) hq0 (by linarith)]
    norm_num
  have hS_bdd : BddBelow S := by
    refine ⟨gwRMinusD d p q, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [le_div_iff₀ (sub_pos.mpr hx.2)]
    exact rMinus_mul_le_one_sub_treeLorenzInfD hd1 hp0 hq0 hpq hsuper hx.1 hx.2.le
  have hrMinus_le : gwRMinusD d p q ≤ sMinus := by
    refine le_csInf hS_ne ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [le_div_iff₀ (sub_pos.mpr hx.2)]
    exact rMinus_mul_le_one_sub_treeLorenzInfD hd1 hp0 hq0 hpq hsuper hx.1 hx.2.le
  rcases hest with ⟨ε₀, hε₀, htv⟩
  have hLinf_half : 1 / 2 + ε₀ / 2 ≤
      treeLorenzInfD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 (1 / 2) := by
    refine le_ciInf fun n => ?_
    have htri := chanTV_mul_min_le_chanLorenz_sub
      (exactDTreeChan d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 (n + 1))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hmin : min (1 / 2 : ℝ) (1 - 1 / 2) = 1 / 2 := by norm_num
    rw [hmin, chanTV_exactDTreeChan] at htri
    have hn := htv (n + 1)
    dsimp [treeLorenzD]
    linarith
  have hsMinus_lt1 : sMinus < 1 := by
    have hmem :
        ((1 - treeLorenzInfD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 (1 / 2)) / (1 - 1 / 2)) ∈ S :=
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    have hle : sMinus ≤
        (1 - treeLorenzInfD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 (1 / 2)) / (1 - 1 / 2) :=
      csInf_le hS_bdd hmem
    have hdiv :
        (1 - treeLorenzInfD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 (1 / 2)) / (1 - 1 / 2) =
          2 * (1 - treeLorenzInfD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 (1 / 2)) := by ring
    linarith only [hle, hdiv, hLinf_half, hε₀]
  refine le_antisymm ?_ hrMinus_le
  by_contra hlt
  push Not at hlt
  have hbounds := gwRMinusD_lt_one_lt_gwRPlusD hd1 hp0 hq0 hpq hsuper
  have hf_lt : gwStepFD d p q sMinus < sMinus :=
    gwStepFD_lt_self_of_Ioo_rMinus_one hd1 hp0 hq0 hpq hsuper hlt hsMinus_lt1
  have hcont := continuousAt_gwStepFD d hq0 (by linarith : q < 1)
    (lt_trans hbounds.1 hlt).le (p := p)
  have hnhds : {r : ℝ | gwStepFD d p q r < sMinus} ∈ nhds sMinus :=
    hcont.preimage_mem_nhds (Iio_mem_nhds hf_lt)
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨δc, hδc_pos, hball⟩
  set s' : ℝ := min 1 (sMinus + δc / 2)
  have hs'_gt : sMinus < s' := lt_min hsMinus_lt1 (by linarith)
  have hs'_ball : s' ∈ Metric.ball sMinus δc := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs'_gt)]
    have : s' ≤ sMinus + δc / 2 := min_le_right _ _
    linarith
  have hfs'_lt : gwStepFD d p q s' < sMinus := hball hs'_ball
  obtain ⟨val, ⟨x₀, hx₀, rfl⟩, hval_lt⟩ := exists_lt_of_csInf_lt hS_ne hs'_gt
  set u₀ : ℝ := 1 - x₀
  have hu₀_pos : 0 < u₀ := sub_pos.mpr hx₀.2
  have hLinf_gt : 1 - s' * u₀ < treeLorenzInfD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 x₀ := by
    have h1 := (div_lt_iff₀ hu₀_pos).mp hval_lt
    linarith
  have h1mq : 0 < 1 - q := by linarith
  set Umin : ℝ := ((1 - q) * u₀) ^ d
  have hUmin_pos : 0 < Umin := by dsimp [Umin]; positivity
  set δ : ℝ := (sMinus - gwStepFD d p q s') * Umin
  have hδ_pos : 0 < δ := mul_pos (sub_pos.mpr hfs'_lt) hUmin_pos
  obtain ⟨N, hN⟩ := treeLorenzD_uniform_converge d hp0 hq0 hpq (δ / 2) (by linarith)
  let C := exactDTreeChan d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 (N + 1)
  have hLN1_gt : 1 - s' * u₀ < chanLorenz C x₀ :=
    lt_of_lt_of_le hLinf_gt
      (treeLorenzInfD_le d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 N hx₀.1 hx₀.2.le)
  obtain ⟨val1, ⟨h, hh, hhQ, rfl⟩, hval1_gt⟩ :=
    exists_lt_of_lt_csSup (chanLorenzSet_nonempty C hx₀.1 hx₀.2.le) hLN1_gt
  let f : DTree d (N + 1) → ℝ := fun t => 1 - h t
  have hf : ∀ t, 0 ≤ f t ∧ f t ≤ 1 := fun t => by
    dsimp [f]; constructor <;> linarith [(hh t).1, (hh t).2]
  have hfQ : ∑ t, f t * C.Q t = u₀ := by
    have hsub : ∑ t, (1 - h t) * C.Q t = ∑ t, C.Q t - ∑ t, h t * C.Q t := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    dsimp [f, u₀]
    rw [hsub, C.sum_Q, hhQ]
  set y : ℝ := ∑ t, f t * C.P t
  have hy_nn : 0 ≤ y := Finset.sum_nonneg fun t _ => mul_nonneg (hf t).1 (C.P_nonneg t)
  have hy_lt : y < s' * u₀ := by
    have hsub : y = ∑ t, C.P t - ∑ t, h t * C.P t := by
      dsimp [y, f]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [hsub, C.sum_P]
    linarith
  let T := treeStepD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 C
  let g : (Fin d → DTree d (N + 1)) → ℝ := fun u => 1 - ∏ i : Fin d, f (u i)
  have hg_bounds : ∀ u, 0 ≤ g u ∧ g u ≤ 1 := fun u => by
    dsimp [g]
    have h1 : 0 ≤ ∏ i : Fin d, f (u i) := Finset.prod_nonneg fun i _ => (hf (u i)).1
    have h2 : (∏ i : Fin d, f (u i)) ≤ 1 := by
      calc (∏ i : Fin d, f (u i))
          ≤ ∏ _i : Fin d, (1 : ℝ) := by
            gcongr with i _
            · exact fun j _ => (hf (u j)).1
            · exact (hf (u i)).2
        _ = 1 := by simp
    constructor <;> linarith
  set U : ℝ := ∑ u, (∏ i : Fin d, f (u i)) * T.Q u
  set V : ℝ := ∑ u, (∏ i : Fin d, f (u i)) * T.P u
  have hU_eq : U = (q * y + (1 - q) * u₀) ^ d := by
    have h1 : ∑ t, f t * childProb p q C.P C.Q .one t = q * y + (1 - q) * u₀ := by
      simp only [childProb, mul_add]
      rw [Finset.sum_add_distrib]
      have ha : ∑ t, f t * (q * C.P t) = q * y := by
        dsimp [y]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
      have hb : ∑ t, f t * ((1 - q) * C.Q t) = (1 - q) * u₀ := by
        rw [← hfQ, Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
      rw [ha, hb]
    dsimp [U, T, treeStepD, prodChanD, edgeChan]
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (_ : Fin d) (t : DTree d (N + 1)) =>
      f t * childProb p q C.P C.Q .one t)]
    simp [h1]
  have hV_eq : V = ((1 - p) * y + p * u₀) ^ d := by
    have h1 : ∑ t, f t * childProb p q C.P C.Q .zero t = (1 - p) * y + p * u₀ := by
      simp only [childProb, mul_add]
      rw [Finset.sum_add_distrib]
      have ha : ∑ t, f t * ((1 - p) * C.P t) = (1 - p) * y := by
        dsimp [y]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
      have hb : ∑ t, f t * (p * C.Q t) = p * u₀ := by
        rw [← hfQ, Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
      rw [ha, hb]
    dsimp [V, T, treeStepD, prodChanD, edgeChan]
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (_ : Fin d) (t : DTree d (N + 1)) =>
      f t * childProb p q C.P C.Q .zero t)]
    simp [h1]
  have hU_ge_min : Umin ≤ U := by
    rw [hU_eq]; dsimp [Umin]
    have hbase : (1 - q) * u₀ ≤ q * y + (1 - q) * u₀ := by
      have : 0 ≤ q * y := mul_nonneg hq0.le hy_nn
      linarith only [this]
    have hpos_base : 0 ≤ (1 - q) * u₀ := mul_nonneg h1mq.le hu₀_pos.le
    exact pow_le_pow_left₀ hpos_base hbase d
  have hU_pos : 0 < U := lt_of_lt_of_le hUmin_pos hU_ge_min
  have hU_le1 : U ≤ 1 := by
    calc
      U ≤ ∑ u, 1 * T.Q u := by
        refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right ?_ (T.Q_nonneg u)
        calc (∏ i : Fin d, f (u i))
            ≤ ∏ _i : Fin d, (1 : ℝ) := by
              gcongr with i _
              · exact fun j _ => (hf (u j)).1
              · exact (hf (u i)).2
          _ = 1 := by simp
      _ = 1 := by simp [T.sum_Q]
  have hV_eq_fU : V = gwStepFD d p q (y / u₀) * U := by
    have hbase_pos : 0 < q * y + (1 - q) * u₀ := by
      have hqy : 0 ≤ q * y := mul_nonneg hq0.le hy_nn
      have h1mqu : 0 < (1 - q) * u₀ := mul_pos h1mq hu₀_pos
      linarith only [hqy, h1mqu]
    have hT_eq : gwEdgeT p q (y / u₀) = ((1 - p) * y + p * u₀) / (q * y + (1 - q) * u₀) := by
      unfold gwEdgeT
      have hu0_ne : u₀ ≠ 0 := hu₀_pos.ne'
      have hnum : ((1 - p) * (y / u₀) + p) * u₀ = (1 - p) * y + p * u₀ := by field_simp [hu0_ne]
      have hden : (q * (y / u₀) + (1 - q)) * u₀ = q * y + (1 - q) * u₀ := by field_simp [hu0_ne]
      rw [← hnum, ← hden, mul_div_mul_right _ _ hu0_ne]
    rw [hV_eq, hU_eq]
    unfold gwStepFD
    rw [hT_eq, div_pow, div_mul_cancel₀ _ (pow_pos hbase_pos d).ne']
  have hratio_lt : y / u₀ < s' := (div_lt_iff₀ hu₀_pos).mpr hy_lt
  have hV_lt : V < gwStepFD d p q s' * U := by
    rw [hV_eq_fU]
    exact mul_lt_mul_of_pos_right
      (gwStepFD_strictMonoOn hd1 hp0 hq0 hpq (div_nonneg hy_nn hu₀_pos.le) hratio_lt) hU_pos
  have hgQ : ∑ u, g u * T.Q u = 1 - U := by
    have hsub : ∑ u, (1 - ∏ i : Fin d, f (u i)) * T.Q u = ∑ u, T.Q u - U := by
      dsimp [U]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    dsimp [g]; rw [hsub, T.sum_Q]
  have hgP : ∑ u, g u * T.P u = 1 - V := by
    have hsub : ∑ u, (1 - ∏ i : Fin d, f (u i)) * T.P u = ∑ u, T.P u - V := by
      dsimp [V]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    dsimp [g]; rw [hsub, T.sum_P]
  have h1mU_mem : 1 - U ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨by linarith only [hU_le1], by linarith only [hU_pos]⟩
  have hL2_ge : 1 - V ≤ treeLorenzD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 (N + 2) (1 - U) := by
    rw [treeLorenzD_succ_eq_treeStepD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 (N + 1)
      h1mU_mem.1 h1mU_mem.2.le]
    exact le_chanLorenz_of_mem T ⟨g, hg_bounds, hgQ, hgP.symm⟩
  have hunif := hN (N + 1) (Nat.le_succ N) (1 - U) ⟨h1mU_mem.1, h1mU_mem.2.le⟩
  have h1mLinf_lt :
      1 - treeLorenzInfD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 (1 - U) < sMinus * U := by
    have hgap : δ ≤ (sMinus - gwStepFD d p q s') * U :=
      mul_le_mul_of_nonneg_left hU_ge_min (sub_pos.mpr hfs'_lt).le
    have hgap_expand : (sMinus - gwStepFD d p q s') * U = sMinus * U - gwStepFD d p q s' * U := by
      ring
    linarith only [hL2_ge, hV_lt, hunif, hgap, hgap_expand, hδ_pos]
  have hmem_U :
      ((1 - treeLorenzInfD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 (1 - U)) /
        (1 - (1 - U))) ∈ S :=
    ⟨1 - U, h1mU_mem, rfl⟩
  have hge_sMinus :
      sMinus ≤ (1 - treeLorenzInfD d (le_of_lt hp0) hp1 (le_of_lt hq0) hq1 (1 - U)) / U := by
    have h := csInf_le hS_bdd hmem_U
    have h1m : 1 - (1 - U) = U := by ring
    rwa [h1m] at h
  have hmul_ge := (le_div_iff₀ hU_pos).mp hge_sMinus
  linarith only [h1mLinf_lt, hmul_ge]

/-! ### Part V: 3-Region Synthesis & All-`d` Main Completeness Theorems -/

/-- **All-`d` Exact-Tree Self-Trapping Completeness Theorem:**
For EVERY integer branching degree `d ≥ 2`, if `0 ≤ p < p'`, `0 < q`, `p' + q < 1`, and
`EstimableD d p' q`, then for sufficiently large depth `n`, the exact finite depth-`(n + 1)`
`d`-ary tree channel `C := exactDTreeChan d p' q (n + 1)` **itself** has `0 < chanTV C` and
traps itself under one `(p, q)` `d`-ary tree step:
`Degrades (treeStepD d p q C) C`! -/
theorem exists_self_trapping_exactDTreeChan_of_estimableD {d : ℕ} (hd : 2 ≤ d) {p p' q : ℝ}
    (hp0 : 0 ≤ p) (hpp' : p < p') (hq0 : 0 < q) (hpq' : p' + q < 1)
    (hest : EstimableD d p' q) :
    ∃ n : ℕ,
      0 < chanTV (exactDTreeChan d (le_of_lt (lt_of_le_of_lt hp0 hpp')) (by linarith)
        (le_of_lt hq0) (by linarith) (n + 1)) ∧
      Degrades
        (treeStepD d hp0 (by linarith) (le_of_lt hq0) (by linarith)
          (exactDTreeChan d (le_of_lt (lt_of_le_of_lt hp0 hpp')) (by linarith)
            (le_of_lt hq0) (by linarith) (n + 1)))
        (exactDTreeChan d (le_of_lt (lt_of_le_of_lt hp0 hpp')) (by linarith)
          (le_of_lt hq0) (by linarith) (n + 1)) := by
  have hd1 : 1 ≤ d := by omega
  have hp1 : p ≤ 1 := by linarith
  have hp'0 : 0 < p' := lt_of_le_of_lt hp0 hpp'
  have hp'1 : p' ≤ 1 := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hsuper : 1 < (d : ℝ) * (1 - p' - q) :=
    one_lt_d_mul_theta_of_estimableD hd hp'0.le hq0.le hpq' hest
  have hbounds := gwRMinusD_lt_one_lt_gwRPlusD hd1 hp'0 hq0 hpq' hsuper
  -- Mixture-lift constant `c_lift = a^d / (1 - a^d) > 0` from Part II.
  set a : ℝ := (p' - p) / (1 - p - q)
  have hθ_pos : 0 < 1 - p - q := by linarith
  have ha_pos : 0 < a := div_pos (sub_pos.mpr hpp') hθ_pos
  have ha_lt1 : a < 1 := (div_lt_one hθ_pos).mpr (by linarith)
  have had_lt1 : a ^ d < 1 := pow_lt_one₀ ha_pos.le ha_lt1 (by omega)
  have h1mad_pos : 0 < 1 - a ^ d := sub_pos.mpr had_lt1
  set c_lift : ℝ := a ^ d / (1 - a ^ d)
  have hc_pos : 0 < c_lift := div_pos (pow_pos ha_pos d) h1mad_pos
  -- Region 1 (`[0, η₁]`): use `sup L_∞(x)/x = r_+` and `rMaxSeqD ↓ r_+`.
  set ε₁ : ℝ := (c_lift / 2) * (gwRPlusD d p' q - 1)
  have hε₁_pos : 0 < ε₁ := mul_pos (by linarith) (sub_pos.mpr hbounds.2.2)
  set s₁ : ℝ := gwRPlusD d p' q - (c_lift / (2 * (1 + c_lift))) * (gwRPlusD d p' q - 1)
  have hs₁_lt : s₁ < gwRPlusD d p' q := by
    have hterm : 0 < (c_lift / (2 * (1 + c_lift))) * (gwRPlusD d p' q - 1) := by
      have : 0 < gwRPlusD d p' q - 1 := sub_pos.mpr hbounds.2.2
      positivity
    dsimp [s₁]; linarith
  have hs₁_lift : (1 + c_lift) * s₁ - c_lift = gwRPlusD d p' q + ε₁ := by
    dsimp [s₁, ε₁]
    have h1pc : 1 + c_lift ≠ 0 := ne_of_gt (by linarith)
    field_simp [h1pc]
    ring
  have hS0_ne : (treeSlopeZeroSetD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1).Nonempty :=
    ⟨1, 1, ⟨zero_lt_one, le_rfl⟩, by rw [treeLorenzInfD_one, div_one]⟩
  have hS0_eq := treeLorenzInfD_slope_zero_eq_rPlus hd hp'0 hq0 hpq' hest
  rw [← hS0_eq] at hs₁_lt
  obtain ⟨_, ⟨η₁, hη₁, rfl⟩, hη₁_gt⟩ := exists_lt_of_lt_csSup hS0_ne hs₁_lt
  have hLinf_η₁ : s₁ * η₁ ≤ treeLorenzInfD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 η₁ :=
    le_of_lt ((lt_div_iff₀ hη₁.1).mp hη₁_gt)
  have hreg1_inf : ∀ x ∈ Set.Icc (0 : ℝ) η₁,
      (gwRPlusD d p' q + ε₁) * x ≤
        treeLorenzInfD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 x +
          c_lift * (treeLorenzInfD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 x - x) := by
    intro x hx
    set t : ℝ := x / η₁
    have ht0 : 0 ≤ t := div_nonneg hx.1 hη₁.1.le
    have ht1 : t ≤ 1 := (div_le_one hη₁.1).mpr hx.2
    have hcomb : (1 - t) * 0 + t * η₁ = x := by
      dsimp [t]; field_simp [hη₁.1.ne']; ring
    have hconc := (treeLorenzInfD_concaveOn d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1).2
      ⟨le_rfl, zero_le_one⟩ ⟨hη₁.1.le, hη₁.2⟩ (sub_nonneg.mpr ht1) ht0 (by ring)
    simp only [smul_eq_mul] at hconc
    rw [hcomb, treeLorenzInfD_zero d hp'0 (by linarith) hq0 (by linarith),
      mul_zero, zero_add] at hconc
    have hs₁x : s₁ * x ≤ treeLorenzInfD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 x := by
      have h1 : t * (s₁ * η₁) ≤
          t * treeLorenzInfD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 η₁ :=
        mul_le_mul_of_nonneg_left hLinf_η₁ ht0
      have h2 : t * (s₁ * η₁) = s₁ * x := by
        dsimp [t]; field_simp [hη₁.1.ne']
      linarith only [hconc, h1, h2]
    have hmul : ((1 + c_lift) * s₁ - c_lift) * x ≤
        treeLorenzInfD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 x +
          c_lift * (treeLorenzInfD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 x - x) := by
      nlinarith only [hs₁x, hc_pos]
    rwa [hs₁_lift] at hmul
  have hev1 : ∀ᶠ n in Filter.atTop, gwRMaxSeqD d p' q n < gwRPlusD d p' q + ε₁ :=
    (tendsto_gwRMaxSeqD hd1 hp'0 hq0 hpq' hsuper).eventually
      (gt_mem_nhds (by linarith only [hε₁_pos]))
  rcases Filter.eventually_atTop.mp hev1 with ⟨N₁, hN₁⟩
  -- Region 2 (`[x₂, 1]`): use `inf (1 - L_∞(x))/(1 - x) = r_-` and `rMinSeqD ↑ r_-`.
  set ε₂ : ℝ := (c_lift / 2) * (1 - gwRMinusD d p' q)
  have hε₂_pos : 0 < ε₂ := mul_pos (by linarith) (sub_pos.mpr hbounds.2.1)
  set s₂ : ℝ := gwRMinusD d p' q + (c_lift / (2 * (1 + c_lift))) * (1 - gwRMinusD d p' q)
  have hs₂_gt : gwRMinusD d p' q < s₂ := by
    have hterm : 0 < (c_lift / (2 * (1 + c_lift))) * (1 - gwRMinusD d p' q) := by
      have : 0 < 1 - gwRMinusD d p' q := sub_pos.mpr hbounds.2.1
      positivity
    dsimp [s₂]; linarith
  have hs₂_lift : (1 + c_lift) * s₂ - c_lift = gwRMinusD d p' q - ε₂ := by
    dsimp [s₂, ε₂]
    have h1pc : 1 + c_lift ≠ 0 := ne_of_gt (by linarith)
    field_simp [h1pc]
    ring
  have hS1_ne : (treeSlopeOneSetD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1).Nonempty := by
    refine ⟨1, 0, ⟨le_rfl, zero_lt_one⟩, ?_⟩
    rw [treeLorenzInfD_zero d hp'0 (by linarith) hq0 (by linarith)]
    norm_num
  have hS1_eq := treeLorenzInfD_slope_one_eq_rMinus hd hp'0 hq0 hpq' hest
  rw [← hS1_eq] at hs₂_gt
  obtain ⟨_, ⟨x₂, hx₂, rfl⟩, hx₂_lt⟩ := exists_lt_of_csInf_lt hS1_ne hs₂_gt
  set η₂ : ℝ := 1 - x₂
  have hη₂_pos : 0 < η₂ := sub_pos.mpr hx₂.2
  have hLinf_x₂ :
      1 - treeLorenzInfD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 x₂ ≤ s₂ * η₂ :=
    le_of_lt ((div_lt_iff₀ hη₂_pos).mp hx₂_lt)
  have hreg2_inf : ∀ x ∈ Set.Icc x₂ 1,
      1 - (gwRMinusD d p' q - ε₂) * (1 - x) ≤
        treeLorenzInfD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 x +
          c_lift * (treeLorenzInfD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 x - x) := by
    intro x hx
    set t : ℝ := (1 - x) / η₂
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.2) hη₂_pos.le
    have ht1 : t ≤ 1 := (div_le_one hη₂_pos).mpr (by dsimp [η₂]; linarith only [hx.1])
    have hcomb : t * x₂ + (1 - t) * 1 = x := by
      have hne : 1 - x₂ ≠ 0 := (sub_pos.mpr hx₂.2).ne'
      dsimp [t, η₂]; field_simp [hne]; ring
    have hconc := (treeLorenzInfD_concaveOn d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1).2
      ⟨hx₂.1, hx₂.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht0 (sub_nonneg.mpr ht1) (by ring)
    simp only [smul_eq_mul] at hconc
    rw [hcomb, treeLorenzInfD_one] at hconc
    have h1mL :
        1 - treeLorenzInfD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 x ≤ s₂ * (1 - x) := by
      have h1 : t * (1 - treeLorenzInfD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 x₂) ≤
          t * (s₂ * η₂) := mul_le_mul_of_nonneg_left hLinf_x₂ ht0
      have h2 : t * (s₂ * η₂) = s₂ * (1 - x) := by
        dsimp [t]; field_simp [hη₂_pos.ne']
      linarith only [hconc, h1, h2]
    have hmul : 1 - ((1 + c_lift) * s₂ - c_lift) * (1 - x) ≤
        treeLorenzInfD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 x +
          c_lift * (treeLorenzInfD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 x - x) := by
      nlinarith only [h1mL, hc_pos]
    rwa [hs₂_lift] at hmul
  have hev2 : ∀ᶠ n in Filter.atTop, gwRMinusD d p' q - ε₂ < gwRMinSeqD d p' q n :=
    (tendsto_gwRMinSeqD hd1 hp'0 hq0 hpq' hsuper).eventually
      (lt_mem_nhds (by linarith only [hε₂_pos]))
  rcases Filter.eventually_atTop.mp hev2 with ⟨N₂, hN₂⟩
  -- Region 3 (Interior): triangle TV lower bound + uniform convergence.
  rcases hest with ⟨ε₀, hε₀, htv⟩
  set η : ℝ := min η₁ η₂
  have hη_pos : 0 < η := lt_min hη₁.1 hη₂_pos
  obtain ⟨N₃, hN₃⟩ :=
    treeLorenzD_uniform_converge d hp'0 hq0 hpq' (c_lift * ε₀ * η) (by positivity)
  obtain ⟨N, hN_ge1, hN_ge2, hN_ge3⟩ : ∃ N : ℕ, N₁ ≤ N ∧ N₂ ≤ N ∧ N₃ ≤ N :=
    ⟨max N₁ (max N₂ N₃), le_max_left _ _,
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  let C := exactDTreeChan d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 (N + 1)
  refine ⟨N, ?_, ?_⟩
  · rw [chanTV_exactDTreeChan]
    exact lt_of_lt_of_le hε₀ (htv (N + 1))
  · have hQC_pos : ∀ t : DTree d (N + 1), 0 < C.Q t :=
      probDTree_pos_of_pos hp'0 (by linarith only [hq0, hpq']) hq0
        (by linarith only [hp'0, hpq']) N .one
    have hQT_pos : ∀ u : Fin d → DTree d (N + 1),
        0 < (treeStepD d hp0 hp1 (le_of_lt hq0) hq1 C).Q u := by
      intro u
      change 0 < ∏ i : Fin d, (edgeChan hp0 hp1 (le_of_lt hq0) hq1 C).Q (u i)
      refine Finset.prod_pos fun i _ => ?_
      dsimp [edgeChan, childProb]
      have hPnn := C.P_nonneg (u i)
      have hQp := hQC_pos (u i)
      have h1mq : 0 < 1 - q := by linarith only [hp'0, hpq']
      nlinarith only [hq0, hPnn, hQp, h1mq]
    refine lorenz_le_implies_degrades hQT_pos hQC_pos ?_
    intro x hx
    have hlift := chanLorenz_treeStepD_strict_lift hd1 hp0 hpp' hq0.le hpq' C hx.1 hx.2
    dsimp only at hlift
    have hL2_eq :
        chanLorenz (treeStepD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 C) x =
          treeLorenzD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 (N + 2) x :=
      (treeLorenzD_succ_eq_treeStepD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1
        (N + 1) hx.1 hx.2).symm
    have hLinf_le_L2 : treeLorenzInfD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 x ≤
        treeLorenzD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 (N + 2) x :=
      treeLorenzInfD_le d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 (N + 1) hx.1 hx.2
    have hrhs : treeLorenzInfD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 x +
        c_lift * (treeLorenzInfD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 x - x) ≤
        chanLorenz (treeStepD d hp0 hp1 (le_of_lt hq0) hq1 C) x := by
      rw [hL2_eq] at hlift
      have hlift' : treeLorenzD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 (N + 2) x +
          c_lift * (treeLorenzD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 (N + 2) x - x) ≤
          chanLorenz (treeStepD d hp0 hp1 (le_of_lt hq0) hq1 C) x := hlift
      nlinarith only [hlift', hLinf_le_L2, hc_pos]
    suffices hmid : chanLorenz C x ≤
        treeLorenzInfD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 x +
          c_lift * (treeLorenzInfD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 x - x) from
      hmid.trans hrhs
    by_cases h1 : x ≤ η₁
    · have hC_le : chanLorenz C x ≤ gwRMaxSeqD d p' q N * x :=
        chanLorenz_le_mul_of_ratio_le C
          (fun t => (exactDTreeChan_ratio_envelope d hp'0 hq0 hpq' N t).2) hx.1 hx.2
      have hmax_le : gwRMaxSeqD d p' q N ≤ gwRPlusD d p' q + ε₁ := (hN₁ N hN_ge1).le
      calc
        chanLorenz C x ≤ gwRMaxSeqD d p' q N * x := hC_le
        _ ≤ (gwRPlusD d p' q + ε₁) * x := mul_le_mul_of_nonneg_right hmax_le hx.1
        _ ≤ treeLorenzInfD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 x +
              c_lift * (treeLorenzInfD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 x - x) :=
            hreg1_inf x ⟨hx.1, h1⟩
    · by_cases h2 : x₂ ≤ x
      · have hC_le : gwRMinSeqD d p' q N * (1 - x) ≤ 1 - chanLorenz C x :=
          mul_one_sub_le_one_sub_chanLorenz_of_le_ratio C
            (fun t => (exactDTreeChan_ratio_envelope d hp'0 hq0 hpq' N t).1) hx.1 hx.2
        have hmin_ge : gwRMinusD d p' q - ε₂ ≤ gwRMinSeqD d p' q N := (hN₂ N hN_ge2).le
        have hmul : (gwRMinusD d p' q - ε₂) * (1 - x) ≤ gwRMinSeqD d p' q N * (1 - x) :=
          mul_le_mul_of_nonneg_right hmin_ge (sub_nonneg.mpr hx.2)
        have hreg2 := hreg2_inf x ⟨h2, hx.2⟩
        linarith only [hC_le, hmul, hreg2]
      · push Not at h1 h2
        have hmin_ge : η ≤ min x (1 - x) := by
          refine le_min ?_ ?_
          · exact le_trans (min_le_left η₁ η₂) h1.le
          · have : η₂ < 1 - x := by dsimp [η₂]; linarith only [h2]
            exact le_trans (min_le_right η₁ η₂) this.le
        have hLinf_sub : ε₀ * η ≤
            treeLorenzInfD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 x - x := by
          suffices h : x + ε₀ * η ≤
              treeLorenzInfD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 x by linarith only [h]
          refine le_ciInf fun n => ?_
          have htri := chanTV_mul_min_le_chanLorenz_sub
            (exactDTreeChan d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 (n + 1)) hx.1 hx.2
          rw [chanTV_exactDTreeChan] at htri
          have hn := htv (n + 1)
          have hprod : ε₀ * η ≤ tvDistD d p' q (n + 1) * min x (1 - x) :=
            mul_le_mul hn hmin_ge hη_pos.le (le_trans hε₀.le hn)
          dsimp [treeLorenzD]
          linarith only [htri, hprod]
        have hunif := hN₃ N hN_ge3 x hx
        have hlift_ge : c_lift * ε₀ * η ≤
            c_lift * (treeLorenzInfD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 x - x) := by
          have := mul_le_mul_of_nonneg_left hLinf_sub hc_pos.le
          linarith only [this]
        have hunif' : chanLorenz C x -
            treeLorenzInfD d (le_of_lt hp'0) hp'1 (le_of_lt hq0) hq1 x ≤ c_lift * ε₀ * η := hunif
        linarith only [hunif', hlift_ge]

/-- **All-`d` Finite `Fin K` Self-Trapping Completeness:**
For EVERY `d ≥ 2` and EVERY `0 ≤ p < p'`, `0 < q`, `p' + q < 1` with `EstimableD d p' q`,
there exists a finite channel `c : BinChan (Fin K)` with `0 < chanTV c` that is self-trapping
at `(p, q)`: `Degrades (treeStepD d p q c) c`. -/
theorem exists_self_trapping_chan_of_estimableD {d : ℕ} (hd : 2 ≤ d) {p p' q : ℝ}
    (hp0 : 0 ≤ p) (hpp' : p < p') (hq0 : 0 < q) (hpq' : p' + q < 1)
    (hest : EstimableD d p' q) :
    ∃ (K : ℕ) (c : BinChan (Fin K)),
      0 < chanTV c ∧
      Degrades (treeStepD d hp0 (by linarith) (le_of_lt hq0) (by linarith) c) c := by
  obtain ⟨n, htv, htrap⟩ :=
    exists_self_trapping_exactDTreeChan_of_estimableD hd hp0 hpp' hq0 hpq' hest
  let C := exactDTreeChan d (le_of_lt (lt_of_le_of_lt hp0 hpp')) (by linarith)
    (le_of_lt hq0) (by linarith) (n + 1)
  let K : ℕ := Fintype.card (DTree d (n + 1))
  let e : DTree d (n + 1) ≃ Fin K := Fintype.equivFin (DTree d (n + 1))
  let c : BinChan (Fin K) := reindexChan C e
  refine ⟨K, c, ?_, ?_⟩
  · rw [chanTV_reindex C e]
    exact htv
  · have hdeg_back : Degrades c C := (degrades_reindex C e).2
    have hdeg_fwd : Degrades C c := (degrades_reindex C e).1
    have hstep := degrades_treeStepD d hp0 (by linarith) (le_of_lt hq0) (by linarith) hdeg_back
    exact degrades_trans (degrades_trans hstep htrap) hdeg_fwd

end CataloguedProofsAllD.GravityWellCompletenessAllD
