/-
Copyright (c) 2026 Root Bit Estimation Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Root Bit Estimation Contributors
-/
import Computable.GravityWellCompletenessAllD

/-!
# Uniform All-`d ≥ 2` Turing Computability of the Phase Boundary `p_crit^{(d)}(q)`

We formalize a **100% computable** (non-`noncomputable`, zero `sorry`, zero `native_decide`)
rational-arithmetic algorithm
`approxPCritAllD (d : ℕ) (hd : 2 ≤ d) (q ε : ℚ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hε : 0 < ε) : ℚ`
that computes the exact `d`-ary tree root-bit reconstruction phase boundary
`CurvedWingDetachmentAllD.pCritD d q` to within ANY prescribed rational accuracy `ε > 0` across
the ENTIRE interval `q ∈ [0, 1) ∩ ℚ`, uniformly for **every integer branching degree `d ≥ 2`**.

## Architecture
1. **All-`d` Exact Rational Upper Semi-Decider (`upperCertAllD`, `upperCertAllD_sound`,
   `upperCertAllD_complete_iff`):** Using `CurvedWingOnBoundaryEstimable`, for every `d ≥ 2` and
   every rational channel `(p, q)` strictly above the KS line (`d (1 - p - q)^2 < 1`),
   `¬ EstimableD d p q ↔ ∃ n : ℕ, edgeM2Q d p q n < vTrapAllDQ d p q`.
2. **Exact Rational Lorenz-Curve Dominance (`lorenzDominatesQ`, `lorenzDominatesQ_iff_degrades`):**
   Using the constructive finite Blackwell theorem (`Foundation.BlackwellLorenzCore`), Blackwell
   degradation between two strictly positive finite rational channels is decidable over `ℚ`:
   sort both channels by descending likelihood ratio `P_i / Q_i` via `Tuple.sort`, and check
   piecewise-linear Lorenz dominance at the finitely many vertices of the target channel.
3. **Computable All-`d` Lower Semi-Decider (`lowerCertAllD`, `lowerCertAllD_sound`,
   `lowerCertAllD_complete`):** Encodes `DTree d (n + 1) ≃ Fin (dTreeCard d (n + 1))` and
   `(Fin d → Fin m) ≃ Fin (m ^ d)` computably, builds exact rational `d`-ary tree tables
   `exactDTreePQ` / `exactDTreeQQ` and one-step `d`-ary product tables `treeStepDPQ` /
   `treeStepDQQ`, and checks positive TV + self-trapping Lorenz dominance at `(p, q)`.
   Soundness follows from `BlackwellContinuityAllD.estimableD_of_self_trapping_chan`, and
   completeness follows from
   `GravityWellCompletenessAllD.exists_self_trapping_exactDTreeChan_of_estimableD`.
4. **Total Halting Algorithm (`approxPCritAllD`, `approxPCritAllD_spec`):** Combines exact
   Galton–Watson endpoints (`1 - 1 / d` at `q = 0`, `0` for `q ≥ 1 - 1 / d`) with computable
   dovetailing via `Nat.find` over `0 < q < 1 - 1 / d`.
-/

namespace CataloguedProofsAllD.ComputableBoundaryAllD

open scoped BigOperators
open RootBitEstimation RootBitEstimationD
open CataloguedProofsAllD.PostEdgeLadderAllD
open CataloguedProofsAllD.CurvedWingOnBoundaryEstimable
open CataloguedProofsAllD.CurvedWingDetachmentAllD
open CataloguedProofsAllD.BlackwellContinuityAllD
open CataloguedProofsAllD.GravityWellCompletenessAllD

/-! ### Part I: Exact Rational Tree Variance & All-`d` Upper Semi-Decider -/

/-- Computable rational single-edge child probability kernel. -/
def childProbQ {α : Type*} (p q : ℚ) (f0 f1 : α → ℚ) : Bit → α → ℚ
  | .zero, x => (1 - p) * f0 x + p * f1 x
  | .one,  x => q * f0 x + (1 - q) * f1 x

lemma childProbQ_cast {α : Type*} (p q : ℚ) (f0 f1 : α → ℚ) (r : Bit) (x : α) :
    ((childProbQ p q f0 f1 r x : ℚ) : ℝ) =
      childProb (p : ℝ) (q : ℝ) (fun y => (f0 y : ℝ)) (fun y => (f1 y : ℝ)) r x := by
  cases r <;> simp [childProbQ, childProb]

/-- Computable rational leaf distribution on the complete `d`-ary tree of depth `n`. -/
def probDTreeQ (d : ℕ) (p q : ℚ) : (n : ℕ) → Bit → DTree d n → ℚ
  | 0, r, .leaf b => if r = b then 1 else 0
  | n + 1, r, .node c =>
      ∏ i : Fin d, childProbQ p q (probDTreeQ d p q n .zero) (probDTreeQ d p q n .one) r (c i)

lemma probDTreeQ_cast (d : ℕ) (p q : ℚ) :
    ∀ (n : ℕ) (r : Bit) (t : DTree d n),
      ((probDTreeQ d p q n r t : ℚ) : ℝ) = probDTree d (p : ℝ) (q : ℝ) n r t
  | 0, r, .leaf b => by
      simp only [probDTreeQ, probDTree]
      split_ifs <;> simp
  | n + 1, r, .node c => by
      simp only [probDTreeQ, probDTree, Rat.cast_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [childProbQ_cast]
      have h0 : (fun y => ((probDTreeQ d p q n .zero y : ℚ) : ℝ)) =
          probDTree d (p : ℝ) (q : ℝ) n .zero := funext (probDTreeQ_cast d p q n .zero)
      have h1 : (fun y => ((probDTreeQ d p q n .one y : ℚ) : ℝ)) =
          probDTree d (p : ℝ) (q : ℝ) n .one := funext (probDTreeQ_cast d p q n .one)
      rw [h0, h1]

/-- Computable rational stationary quantities and exact post-edge variance `V_n(p, q)` (all `d`). -/
def statPi0Q (p q : ℚ) : ℚ := q / (p + q)
def statPi1Q (p q : ℚ) : ℚ := p / (p + q)
def statUQ (p q : ℚ) : ℚ := (p + q) ^ 2 / (p * q)

def edgePQ (d : ℕ) (p q : ℚ) (n : ℕ) (s : DTree d n) : ℚ :=
  (1 - p) * probDTreeQ d p q n .zero s + p * probDTreeQ d p q n .one s

def edgeQQ (d : ℕ) (p q : ℚ) (n : ℕ) (s : DTree d n) : ℚ :=
  q * probDTreeQ d p q n .zero s + (1 - q) * probDTreeQ d p q n .one s

def edgeMuQ (d : ℕ) (p q : ℚ) (n : ℕ) (s : DTree d n) : ℚ :=
  statPi0Q p q * edgePQ d p q n s + statPi1Q p q * edgeQQ d p q n s

def edgeM2Q (d : ℕ) (p q : ℚ) (n : ℕ) : ℚ :=
  statPi0Q p q * statPi1Q p q *
    ∑ s : DTree d n, (edgePQ d p q n s - edgeQQ d p q n s) ^ 2 / edgeMuQ d p q n s

lemma statPi0Q_cast (p q : ℚ) : ((statPi0Q p q : ℚ) : ℝ) = statPi0 (p : ℝ) (q : ℝ) := by
  simp [statPi0Q, statPi0]

lemma statPi1Q_cast (p q : ℚ) : ((statPi1Q p q : ℚ) : ℝ) = statPi1 (p : ℝ) (q : ℝ) := by
  simp [statPi1Q, statPi1]

lemma statUQ_cast (p q : ℚ) : ((statUQ p q : ℚ) : ℝ) = statU (p : ℝ) (q : ℝ) := by
  simp [statUQ, statU]

lemma edgePQ_cast (d : ℕ) (p q : ℚ) (n : ℕ) (s : DTree d n) :
    ((edgePQ d p q n s : ℚ) : ℝ) = edgeP d (p : ℝ) (q : ℝ) n s := by
  simp [edgePQ, edgeP, probDTreeQ_cast]

lemma edgeQQ_cast (d : ℕ) (p q : ℚ) (n : ℕ) (s : DTree d n) :
    ((edgeQQ d p q n s : ℚ) : ℝ) = edgeQ d (p : ℝ) (q : ℝ) n s := by
  simp [edgeQQ, edgeQ, probDTreeQ_cast]

lemma edgeMuQ_cast (d : ℕ) (p q : ℚ) (n : ℕ) (s : DTree d n) :
    ((edgeMuQ d p q n s : ℚ) : ℝ) = edgeMu d (p : ℝ) (q : ℝ) n s := by
  simp [edgeMuQ, edgeMu, statPi0Q_cast, statPi1Q_cast, edgePQ_cast, edgeQQ_cast]

lemma edgeM2Q_cast {d : ℕ} {p q : ℚ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (n : ℕ) :
    ((edgeM2Q d p q n : ℚ) : ℝ) = edgeM2 d (p : ℝ) (q : ℝ) n := by
  have hp0R : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  have hq0R : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  have hpqR : (p : ℝ) + (q : ℝ) < 1 := by exact_mod_cast hpq
  rw [edgeM2_eq_rational hp0R hq0R hpqR n]
  unfold edgeM2Q
  push_cast
  simp only [statPi0Q_cast, statPi1Q_cast, edgePQ_cast, edgeQQ_cast, edgeMuQ_cast]

/-- Computable rational quadratic recursion coefficient `C_d(p, q)` matching `quadCoeffAllD`. -/
def quadCoeffAllDQ (d : ℕ) (p q : ℚ) : ℚ :=
  (1 - p - q) ^ 2 * (statUQ p q / (p + q)) * ((d : ℚ) * ((d : ℚ) - 1) / 2) *
    (1 + statUQ p q / (p + q)) ^ (d - 2)

/-- Computable rational catch-basin threshold `V_trap(d, p, q) = (1 - d θ^2) / C_d(p, q)`. -/
def vTrapAllDQ (d : ℕ) (p q : ℚ) : ℚ :=
  (1 - (d : ℚ) * (1 - p - q) ^ 2) / quadCoeffAllDQ d p q

lemma quadCoeffAllDQ_cast (d : ℕ) (p q : ℚ) :
    ((quadCoeffAllDQ d p q : ℚ) : ℝ) = quadCoeffAllD d (p : ℝ) (q : ℝ) := by
  unfold quadCoeffAllDQ quadCoeffAllD
  push_cast
  simp [statUQ_cast]

lemma vTrapAllDQ_cast (d : ℕ) (p q : ℚ) :
    ((vTrapAllDQ d p q : ℚ) : ℝ) =
      (1 - (d : ℝ) * (1 - (p : ℝ) - (q : ℝ)) ^ 2) / quadCoeffAllD d (p : ℝ) (q : ℝ) := by
  unfold vTrapAllDQ
  push_cast
  rw [quadCoeffAllDQ_cast]

/-- **Computable All-`d` Upper Semi-Decider (`Bool`):**
Tests whether the exact finite rational depth-`n` variance `edgeM2Q d p q n` has entered the
proven exponential catch basin `V_n < V_trap`. -/
def upperCertAllD (d : ℕ) (p q : ℚ) (n : ℕ) : Bool :=
  decide (2 ≤ d ∧ 0 < p ∧ 0 < q ∧ p + q < 1 ∧ (d : ℚ) * (1 - p - q) ^ 2 < 1 ∧
    edgeM2Q d p q n < vTrapAllDQ d p q)

/-- **Soundness of `upperCertAllD` (All `d ≥ 2`):**
Whenever `upperCertAllD d p q n = true`, the channel `(p, q)` is provably non-estimable. -/
theorem upperCertAllD_sound {d : ℕ} {p q : ℚ} {n : ℕ}
    (hcert : upperCertAllD d p q n = true) :
    ¬ EstimableD d (p : ℝ) (q : ℝ) := by
  unfold upperCertAllD at hcert
  rw [decide_eq_true_eq] at hcert
  rcases hcert with ⟨hd, hp0, hq0, hpq, hks, hlt⟩
  have hp0R : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  have hq0R : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  have hpqR : (p : ℝ) + (q : ℝ) < 1 := by exact_mod_cast hpq
  have hksR : (d : ℝ) * (1 - (p : ℝ) - (q : ℝ)) ^ 2 < 1 := by exact_mod_cast hks
  have hCpos : 0 < quadCoeffAllD d (p : ℝ) (q : ℝ) := by
    unfold quadCoeffAllD
    have hθ : 0 < 1 - (p : ℝ) - (q : ℝ) := by linarith
    have hu : 0 < statU (p : ℝ) (q : ℝ) := by unfold statU; positivity
    have hpq_pos : 0 < (p : ℝ) + (q : ℝ) := by linarith
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h1 : 0 < (d : ℝ) * ((d : ℝ) - 1) / 2 := by nlinarith
    have h2 : 0 < 1 + statU (p : ℝ) (q : ℝ) / ((p : ℝ) + (q : ℝ)) := by positivity
    positivity
  intro hest
  have hfloor := edgeM2_ge_trap_of_estimable hp0R hq0R hpqR hksR hCpos
    (edgeM2_succ_le_quad_all_d hd hp0R hq0R hpqR) hest n
  have hltR : ((edgeM2Q d p q n : ℚ) : ℝ) < ((vTrapAllDQ d p q : ℚ) : ℝ) := by
    exact_mod_cast hlt
  rw [edgeM2Q_cast hp0 hq0 hpq n, vTrapAllDQ_cast] at hltR
  linarith

/-- **Soundness + Halting Completeness of `upperCertAllD` (All `d ≥ 2`):**
For EVERY branching degree `d ≥ 2` and EVERY rational channel `(p, q)` strictly above the KS line,
the computable rational test `upperCertAllD d p q n` eventually returns `true` IF AND ONLY IF
`(p, q)` is non-estimable! -/
theorem upperCertAllD_complete_iff {d : ℕ} (hd : 2 ≤ d) {p q : ℚ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1)
    (hAboveKS : (d : ℝ) * (1 - (p : ℝ) - (q : ℝ)) ^ 2 < 1) :
    (∃ n : ℕ, upperCertAllD d p q n = true) ↔ ¬ EstimableD d (p : ℝ) (q : ℝ) := by
  constructor
  · rintro ⟨n, hn⟩
    exact upperCertAllD_sound hn
  · intro hnot
    have hp0R : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
    have hq0R : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
    have hpqR : (p : ℝ) + (q : ℝ) < 1 := by exact_mod_cast hpq
    have hθ : 0 < 1 - (p : ℝ) - (q : ℝ) := by linarith
    have hCpos : 0 < quadCoeffAllD d (p : ℝ) (q : ℝ) := by
      unfold quadCoeffAllD
      have hu : 0 < statU (p : ℝ) (q : ℝ) := by unfold statU; positivity
      have hpq_pos : 0 < (p : ℝ) + (q : ℝ) := by linarith
      have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have h1 : 0 < (d : ℝ) * ((d : ℝ) - 1) / 2 := by nlinarith
      have h2 : 0 < 1 + statU (p : ℝ) (q : ℝ) / ((p : ℝ) + (q : ℝ)) := by positivity
      positivity
    set vtrap : ℝ :=
      (1 - (d : ℝ) * (1 - (p : ℝ) - (q : ℝ)) ^ 2) / quadCoeffAllD d (p : ℝ) (q : ℝ)
    have hvtrap_pos : 0 < vtrap := div_pos (sub_pos.mpr hAboveKS) hCpos
    set ε : ℝ := vtrap / (2 * (1 - (p : ℝ) - (q : ℝ)) ^ 2)
    have hε_pos : 0 < ε := div_pos hvtrap_pos (by positivity)
    have hex : ∃ n : ℕ, tvDistD d (p : ℝ) (q : ℝ) n < ε := by
      by_contra hall
      push Not at hall
      exact hnot ⟨ε, hε_pos, hall⟩
    obtain ⟨n, hn⟩ := hex
    have hM2_lt : edgeM2 d (p : ℝ) (q : ℝ) n < vtrap := by
      have hrev := edgeM2_le_two_theta_sq_tvDistD (d := d) hp0R hq0R hpqR n
      have hmul : 2 * (1 - (p : ℝ) - (q : ℝ)) ^ 2 * tvDistD d (p : ℝ) (q : ℝ) n < vtrap := by
        have h2θ : 0 < 2 * (1 - (p : ℝ) - (q : ℝ)) ^ 2 := by positivity
        calc 2 * (1 - (p : ℝ) - (q : ℝ)) ^ 2 * tvDistD d (p : ℝ) (q : ℝ) n
            < 2 * (1 - (p : ℝ) - (q : ℝ)) ^ 2 * ε := mul_lt_mul_of_pos_left hn h2θ
          _ = vtrap := by dsimp [ε]; field_simp [h2θ.ne']
      linarith
    refine ⟨n, ?_⟩
    unfold upperCertAllD
    rw [decide_eq_true_eq]
    have hksQ : (d : ℚ) * (1 - p - q) ^ 2 < 1 := by exact_mod_cast hAboveKS
    have hltQ : edgeM2Q d p q n < vTrapAllDQ d p q := by
      have hcast : ((edgeM2Q d p q n : ℚ) : ℝ) < ((vTrapAllDQ d p q : ℚ) : ℝ) := by
        rw [edgeM2Q_cast hp0 hq0 hpq n, vTrapAllDQ_cast]
        exact hM2_lt
      exact_mod_cast hcast
    exact ⟨hd, hp0, hq0, hpq, hksQ, hltQ⟩

/-! ### Part II: Computable Rational Lorenz Dominance (`ℚ`-Decidable Blackwell Theorem) -/

/-- Computable permutation sorting `Fin m` in descending likelihood ratio `P i / Q i`. -/
def sortPermQ {m : ℕ} (P Q : Fin m → ℚ) : Equiv.Perm (Fin m) :=
  Tuple.sort (fun i : Fin m => -(P i / Q i))

/-- Computable rational prefix sum `∑_{i < k} w i`. -/
def prefSumQ {m : ℕ} (w : Fin m → ℚ) (k : ℕ) : ℚ :=
  ∑ i : Fin m, if (i : ℕ) < k then w i else 0

/-- Computable exact rational Lorenz evaluation for an already-sorted channel `(P, Q)`. -/
def lorenzAtSortedQ {m : ℕ} (P Q : Fin m → ℚ) (y : ℚ) : ℚ :=
  ∑ i : Fin m,
    (max 0 (min (prefSumQ Q ((i : ℕ) + 1)) y - prefSumQ Q (i : ℕ)) / Q i) * P i

/-- Computable exact rational Lorenz evaluation `L_c(y)` for any finite rational channel
`(P, Q)`. -/
def lorenzAtQ {m : ℕ} (P Q : Fin m → ℚ) (y : ℚ) : ℚ :=
  let σ := sortPermQ P Q
  lorenzAtSortedQ (fun i => P (σ i)) (fun i => Q (σ i)) y

/-- **Computable Finite Blackwell Dominance Test (`Bool`):**
Returns `true` iff `L_{c₂}(x) ≤ L_{c₁}(x)` at every rational vertex `x_k` of the sorted
target channel `c₂` (which by piecewise linearity + concavity is equivalent to `Degrades c₁ c₂`). -/
def lorenzDominatesQ {m₁ m₂ : ℕ} (P₁ Q₁ : Fin m₁ → ℚ) (P₂ Q₂ : Fin m₂ → ℚ) : Bool :=
  let σ₂ := sortPermQ P₂ Q₂
  let P₂s : Fin m₂ → ℚ := fun j => P₂ (σ₂ j)
  let Q₂s : Fin m₂ → ℚ := fun j => Q₂ (σ₂ j)
  decide (∀ k : Fin (m₂ + 1), prefSumQ P₂s k.val ≤ lorenzAtQ P₁ Q₁ (prefSumQ Q₂s k.val))

private lemma prefSumQ_cast {m : ℕ} (w : Fin m → ℚ) (k : ℕ) :
    ((prefSumQ w k : ℚ) : ℝ) = prefSum (fun i => (w i : ℝ)) k := by
  unfold prefSumQ prefSum
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

private lemma sortPermQ_antitone {m : ℕ} (P Q : Fin m → ℚ) :
    Antitone
      (fun i : Fin m => ((P (sortPermQ P Q i) : ℚ) : ℝ) / ((Q (sortPermQ P Q i) : ℚ) : ℝ)) := by
  intro i j hij
  have hmono : -(P (sortPermQ P Q i) / Q (sortPermQ P Q i)) ≤
      -(P (sortPermQ P Q j) / Q (sortPermQ P Q j)) :=
    Tuple.monotone_sort (fun k : Fin m => -(P k / Q k)) hij
  have hq : P (sortPermQ P Q j) / Q (sortPermQ P Q j) ≤
      P (sortPermQ P Q i) / Q (sortPermQ P Q i) := by linarith
  dsimp only
  exact_mod_cast hq

private lemma lorenzAtQ_cast_eq_chanLorenz {m : ℕ} (P Q : Fin m → ℚ) (c : BinChan (Fin m))
    (hP : ∀ i, c.P i = (P i : ℝ)) (hQ : ∀ i, c.Q i = (Q i : ℝ))
    (hQpos : ∀ i, 0 < c.Q i) {y : ℚ} (hy0 : 0 ≤ (y : ℝ)) (hy1 : (y : ℝ) ≤ 1) :
    ((lorenzAtQ P Q y : ℚ) : ℝ) = chanLorenz c (y : ℝ) := by
  set σ := sortPermQ P Q
  let cs : BinChan (Fin m) := reindexChan c σ.symm
  have hcsP : ∀ i, cs.P i = (P (σ i) : ℝ) := fun i => by
    simp [cs, reindexChan, hP]
  have hcsQ : ∀ i, cs.Q i = (Q (σ i) : ℝ) := fun i => by
    simp [cs, reindexChan, hQ]
  have hcsQpos : ∀ i, 0 < cs.Q i := fun i => by
    simpa [cs, reindexChan] using hQpos (σ i)
  have hsorted : Antitone (fun i : Fin m => cs.P i / cs.Q i) := by
    intro i j hij
    dsimp only
    rw [hcsP i, hcsQ i, hcsP j, hcsQ j]
    exact sortPermQ_antitone P Q hij
  have hgreedy := sorted_greedy_eq_chanLorenz cs hcsQpos hsorted hy0 hy1
  have hre : chanLorenz cs (y : ℝ) = chanLorenz c (y : ℝ) :=
    chanLorenz_reindex c σ.symm hy0 hy1
  rw [← hre, ← hgreedy]
  unfold lorenzAtQ lorenzAtSortedQ
  dsimp only [σ]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ((prefSumQ (fun j => Q (σ j)) ((i : ℕ) + 1) : ℚ) : ℝ) =
      prefSum cs.Q ((i : ℕ) + 1) := by
    rw [prefSumQ_cast]; congr 1; funext j; exact (hcsQ j).symm
  have h2 : ((prefSumQ (fun j => Q (σ j)) (i : ℕ) : ℚ) : ℝ) = prefSum cs.Q (i : ℕ) := by
    rw [prefSumQ_cast]; congr 1; funext j; exact (hcsQ j).symm
  rw [h1, h2, ← hcsQ i, ← hcsP i]

private lemma sorted_chanLorenz_le_of_vertices {m : ℕ} (d : BinChan (Fin m))
    (hQ : ∀ i, 0 < d.Q i) (hsorted : Antitone (fun i : Fin m => d.P i / d.Q i))
    {α : Type*} [Fintype α] (c₁ : BinChan α)
    (hverts : ∀ k : Fin (m + 1), prefSum d.P k.val ≤ chanLorenz c₁ (prefSum d.Q k.val)) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, chanLorenz d x ≤ chanLorenz c₁ x := by
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt1
  · rw [chanLorenz_one, chanLorenz_one]
  · set u : ℕ → ℝ := prefSum d.Q
    have hu0 : u 0 = 0 := prefSum_zero d.Q
    have hum : u m = 1 := (prefSum_self d.Q).trans d.sum_Q
    have hu_mono : Monotone u := prefSum_mono d.Q_nonneg
    have hu_step : ∀ i : Fin m, u ((i : ℕ) + 1) = u (i : ℕ) + d.Q i := fun i =>
      prefSum_succ d.Q i.isLt
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0
      have hsum := d.sum_Q
      rw [Fin.sum_univ_zero] at hsum
      norm_num at hsum
    let S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => x < u ((i : ℕ) + 1))
    have hS_ne : S.Nonempty := by
      refine ⟨⟨m - 1, by omega⟩, ?_⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hm1 : m - 1 + 1 = m := by omega
      rw [hm1, hum]
      exact hx_lt1
    set k : Fin m := S.min' hS_ne
    have hk_gt : x < u ((k : ℕ) + 1) := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
    have hk_le : u (k : ℕ) ≤ x := by
      by_cases hk0 : (k : ℕ) = 0
      · rw [hk0, hu0]; exact hx.1
      · let kprev : Fin m := ⟨(k : ℕ) - 1, by omega⟩
        have hlt : kprev < k := Fin.lt_def.mpr (by dsimp [kprev]; omega)
        have hnotS : kprev ∉ S := fun hm => not_le_of_gt hlt (Finset.min'_le S kprev hm)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotS
        have hsucc : (kprev : ℕ) + 1 = (k : ℕ) := by dsimp [kprev]; omega
        rwa [hsucc] at hnotS
    set t : ℝ := (x - u (k : ℕ)) / d.Q k
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hk_le) (hQ k).le
    have ht1 : t ≤ 1 := by
      rw [div_le_one (hQ k)]
      linarith [hu_step k]
    have hx_comb : (1 - t) * u (k : ℕ) + t * u ((k : ℕ) + 1) = x := by
      rw [hu_step k]
      dsimp [t]
      field_simp [(hQ k).ne']
      ring
    have hdx : chanLorenz d x =
        (1 - t) * prefSum d.P (k : ℕ) + t * prefSum d.P ((k : ℕ) + 1) := by
      rw [← sorted_greedy_eq_chanLorenz d hQ hsorted hx.1 hx.2]
      have hterm : ∀ i : Fin m,
          (max 0 (min (u ((i : ℕ) + 1)) x - u (i : ℕ)) / d.Q i) * d.P i =
          (if (i : ℕ) < (k : ℕ) then d.P i else 0) + (if i = k then t * d.P k else 0) := by
        intro i
        rcases lt_trichotomy i k with hilt | rfl | higt
        · have hule : u ((i : ℕ) + 1) ≤ x :=
            le_trans (hu_mono (Nat.succ_le_of_lt hilt)) hk_le
          rw [min_eq_left hule, hu_step i]
          have hsub : u (i : ℕ) + d.Q i - u (i : ℕ) = d.Q i := by ring
          rw [hsub, max_eq_right (hQ i).le, div_self (hQ i).ne', one_mul]
          have hne : i ≠ k := ne_of_lt hilt
          simp [Fin.lt_def.mp hilt, hne]
        · have hmin : min (u ((k : ℕ) + 1)) x = x := min_eq_right hk_gt.le
          rw [hmin, max_eq_right (sub_nonneg.mpr hk_le)]
          simp [t]
        · have hne : i ≠ k := ne_of_gt higt
          have hnlt : ¬ ((i : ℕ) < (k : ℕ)) := not_lt.mpr (le_of_lt higt)
          have hle0 : min (u ((i : ℕ) + 1)) x - u (i : ℕ) ≤ 0 := by
            have h1 : x ≤ u (i : ℕ) :=
              le_trans hk_gt.le (hu_mono (Nat.succ_le_of_lt higt))
            linarith [min_le_right (u ((i : ℕ) + 1)) x]
          rw [max_eq_left hle0, zero_div, zero_mul]
          simp [hnlt, hne]
      change ∑ i : Fin m, (max 0 (min (u ((i : ℕ) + 1)) x - u (i : ℕ)) / d.Q i) * d.P i = _
      simp_rw [hterm, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      change prefSum d.P (k : ℕ) + t * d.P k = _
      rw [prefSum_succ d.P k.isLt]
      ring
    have huk_mem : u (k : ℕ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨prefSum_nonneg d.Q_nonneg _, (hu_mono (le_of_lt k.isLt)).trans hum.le⟩
    have huk1_mem : u ((k : ℕ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨prefSum_nonneg d.Q_nonneg _, (hu_mono (Nat.succ_le_of_lt k.isLt)).trans hum.le⟩
    have hconc :=
      (chanLorenz_concaveOn c₁).2 huk_mem huk1_mem (by linarith : 0 ≤ 1 - t) ht0 (by ring)
    simp only [smul_eq_mul] at hconc
    rw [hx_comb] at hconc
    have hv1 : prefSum d.P (k : ℕ) ≤ chanLorenz c₁ (u (k : ℕ)) :=
      hverts ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
    have hv2 : prefSum d.P ((k : ℕ) + 1) ≤ chanLorenz c₁ (u ((k : ℕ) + 1)) :=
      hverts ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
    rw [hdx]
    have hmul1 : (1 - t) * prefSum d.P (k : ℕ) ≤ (1 - t) * chanLorenz c₁ (u (k : ℕ)) :=
      mul_le_mul_of_nonneg_left hv1 (by linarith)
    have hmul2 : t * prefSum d.P ((k : ℕ) + 1) ≤ t * chanLorenz c₁ (u ((k : ℕ) + 1)) :=
      mul_le_mul_of_nonneg_left hv2 ht0
    linarith

/-- **Exact Equivalence of `lorenzDominatesQ` and Blackwell Degradation `Degrades`:**
For any two strictly positive finite rational channels lifted to `BinChan`, the computable
rational check `lorenzDominatesQ` returns `true` IF AND ONLY IF `Degrades c₁ c₂`! -/
theorem lorenzDominatesQ_iff_degrades {m₁ m₂ : ℕ}
    (P₁ Q₁ : Fin m₁ → ℚ) (P₂ Q₂ : Fin m₂ → ℚ)
    (c₁ : BinChan (Fin m₁)) (c₂ : BinChan (Fin m₂))
    (hP₁ : ∀ i, c₁.P i = (P₁ i : ℝ)) (hQ₁ : ∀ i, c₁.Q i = (Q₁ i : ℝ))
    (hP₂ : ∀ j, c₂.P j = (P₂ j : ℝ)) (hQ₂ : ∀ j, c₂.Q j = (Q₂ j : ℝ))
    (hQ₁pos : ∀ i, 0 < c₁.Q i) (hQ₂pos : ∀ j, 0 < c₂.Q j) :
    lorenzDominatesQ P₁ Q₁ P₂ Q₂ = true ↔ Degrades c₁ c₂ := by
  set σ₂ := sortPermQ P₂ Q₂
  let d₂ : BinChan (Fin m₂) := reindexChan c₂ σ₂.symm
  have hd₂P : ∀ j, d₂.P j = (P₂ (σ₂ j) : ℝ) := fun j => by
    simp [d₂, reindexChan, hP₂]
  have hd₂Q : ∀ j, d₂.Q j = (Q₂ (σ₂ j) : ℝ) := fun j => by
    simp [d₂, reindexChan, hQ₂]
  have hd₂Qpos : ∀ j, 0 < d₂.Q j := fun j => by
    simpa [d₂, reindexChan] using hQ₂pos (σ₂ j)
  have hd₂_sorted : Antitone (fun j : Fin m₂ => d₂.P j / d₂.Q j) := by
    intro i j hij
    dsimp only
    rw [hd₂P i, hd₂Q i, hd₂P j, hd₂Q j]
    exact sortPermQ_antitone P₂ Q₂ hij
  have hQ₂_cast : ∀ k : ℕ,
      ((prefSumQ (fun j => Q₂ (σ₂ j)) k : ℚ) : ℝ) = prefSum d₂.Q k := fun k => by
    rw [prefSumQ_cast]; congr 1; funext j; exact (hd₂Q j).symm
  have hP₂_cast : ∀ k : ℕ,
      ((prefSumQ (fun j => P₂ (σ₂ j)) k : ℚ) : ℝ) = prefSum d₂.P k := fun k => by
    rw [prefSumQ_cast]; congr 1; funext j; exact (hd₂P j).symm
  have hx_mem : ∀ k : Fin (m₂ + 1),
      0 ≤ ((prefSumQ (fun j => Q₂ (σ₂ j)) k.val : ℚ) : ℝ) ∧
      ((prefSumQ (fun j => Q₂ (σ₂ j)) k.val : ℚ) : ℝ) ≤ 1 := fun k => by
    rw [hQ₂_cast k.val]
    refine ⟨prefSum_nonneg d₂.Q_nonneg k.val, ?_⟩
    have hum : prefSum d₂.Q m₂ = 1 := (prefSum_self d₂.Q).trans d₂.sum_Q
    exact (prefSum_mono d₂.Q_nonneg (Nat.le_of_lt_succ k.isLt)).trans hum.le
  constructor
  · intro hdom
    unfold lorenzDominatesQ at hdom
    rw [decide_eq_true_eq] at hdom
    have hverts : ∀ k : Fin (m₂ + 1),
        prefSum d₂.P k.val ≤ chanLorenz c₁ (prefSum d₂.Q k.val) := by
      intro k
      have hkR : ((prefSumQ (fun j => P₂ (σ₂ j)) k.val : ℚ) : ℝ) ≤
          ((lorenzAtQ P₁ Q₁ (prefSumQ (fun j => Q₂ (σ₂ j)) k.val) : ℚ) : ℝ) := by
        exact_mod_cast hdom k
      rw [hP₂_cast k.val, lorenzAtQ_cast_eq_chanLorenz P₁ Q₁ c₁ hP₁ hQ₁ hQ₁pos
        (hx_mem k).1 (hx_mem k).2, hQ₂_cast k.val] at hkR
      exact hkR
    have hlor_d₂ : ∀ x ∈ Set.Icc (0 : ℝ) 1, chanLorenz d₂ x ≤ chanLorenz c₁ x :=
      sorted_chanLorenz_le_of_vertices d₂ hd₂Qpos hd₂_sorted c₁ hverts
    have hlor_c₂ : ∀ x ∈ Set.Icc (0 : ℝ) 1, chanLorenz c₂ x ≤ chanLorenz c₁ x := by
      intro x hx
      rw [← chanLorenz_reindex c₂ σ₂.symm hx.1 hx.2]
      exact hlor_d₂ x hx
    exact lorenz_le_implies_degrades hQ₁pos hQ₂pos hlor_c₂
  · intro hdeg
    unfold lorenzDominatesQ
    rw [decide_eq_true_eq]
    intro k
    have hxk := hx_mem k
    have hdeg_d₂ : Degrades c₁ d₂ := degrades_trans hdeg (degrades_reindex c₂ σ₂.symm).1
    have hle_lor : chanLorenz d₂ (prefSum d₂.Q k.val) ≤ chanLorenz c₁ (prefSum d₂.Q k.val) := by
      rw [← hQ₂_cast k.val]
      exact chanLorenz_le_of_degrades hdeg_d₂ hxk.1 hxk.2
    have hfeas : prefSum d₂.P k.val ≤ chanLorenz d₂ (prefSum d₂.Q k.val) := by
      refine le_chanLorenz_of_mem d₂
        ⟨fun j : Fin m₂ => if (j : ℕ) < k.val then 1 else 0, ?_, ?_, ?_⟩
      · intro j; dsimp only; split_ifs <;> norm_num
      · unfold prefSum
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : (j : ℕ) < k.val <;> simp [h]
      · unfold prefSum
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : (j : ℕ) < k.val <;> simp [h]
    have hreal : ((prefSumQ (fun j => P₂ (σ₂ j)) k.val : ℚ) : ℝ) ≤
        ((lorenzAtQ P₁ Q₁ (prefSumQ (fun j => Q₂ (σ₂ j)) k.val) : ℚ) : ℝ) := by
      rw [hP₂_cast k.val, lorenzAtQ_cast_eq_chanLorenz P₁ Q₁ c₁ hP₁ hQ₁ hQ₁pos hxk.1 hxk.2,
        hQ₂_cast k.val]
      exact hfeas.trans hle_lor
    exact_mod_cast hreal

/-! ### Part III: Computable Canonical Equivalences & All-`d` Lower Semi-Decider -/

/-- Computable splitting `(Fin (d + 1) → α) ≃ α × (Fin d → α)`. -/
def finSuccFunEquiv {α : Type*} (d : ℕ) : (Fin (d + 1) → α) ≃ α × (Fin d → α) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv f := funext fun i => Fin.cases rfl (fun _ => rfl) i
  right_inv p := by rcases p with ⟨a, g⟩; rfl

/-- Computable canonical equivalence `(Fin d → Fin m) ≃ Fin (m ^ d)`. -/
def finFunEquivFinPow : (d m : ℕ) → (Fin d → Fin m) ≃ Fin (m ^ d)
  | 0, _ =>
      { toFun := fun _ => ⟨0, by simp⟩
        invFun := fun _ i => Fin.elim0 i
        left_inv := fun f => funext fun i => Fin.elim0 i
        right_inv := fun x => by
          apply Fin.ext
          have hx := x.isLt
          simp only [pow_zero] at hx
          change (0 : ℕ) = x.val
          omega }
  | d + 1, m =>
      (finSuccFunEquiv d).trans
        ((Equiv.prodCongr (Equiv.refl (Fin m)) (finFunEquivFinPow d m)).trans
          (finProdFinEquiv.trans (finCongr (pow_succ' m d).symm)))

/-- Number of depth-`n` complete `d`-ary tree leaf configurations (`2^(d^n)`). -/
def dTreeCard (d : ℕ) : ℕ → ℕ
  | 0 => 2
  | n + 1 => (dTreeCard d n) ^ d

/-- Computable canonical equivalence `DTree d n ≃ Fin (dTreeCard d n)`. -/
def dTreeEquivFin (d : ℕ) : (n : ℕ) → DTree d n ≃ Fin (dTreeCard d n)
  | 0 =>
      (DTree.equivZero d).trans
        { toFun := fun b => match b with
            | .zero => ⟨0, by simp [dTreeCard]⟩
            | .one => ⟨1, by simp [dTreeCard]⟩
          invFun := fun i => if i.val = 0 then .zero else .one
          left_inv := fun b => by cases b <;> rfl
          right_inv := fun i => by fin_cases i <;> rfl }
  | n + 1 =>
      (DTree.equivSucc d n).trans
        ((Equiv.arrowCongr (Equiv.refl (Fin d)) (dTreeEquivFin d n)).trans
          (finFunEquivFinPow d (dTreeCard d n)))

/-- Computable rational depth-`(n + 1)` `d`-ary tree channel tables indexed by `Fin`. -/
def exactDTreePQ (d : ℕ) (p' q : ℚ) (n : ℕ) : Fin (dTreeCard d (n + 1)) → ℚ :=
  fun i => probDTreeQ d p' q (n + 1) .zero ((dTreeEquivFin d (n + 1)).symm i)

def exactDTreeQQ (d : ℕ) (p' q : ℚ) (n : ℕ) : Fin (dTreeCard d (n + 1)) → ℚ :=
  fun i => probDTreeQ d p' q (n + 1) .one ((dTreeEquivFin d (n + 1)).symm i)

/-- Computable rational one-generation `d`-ary tree step on `Fin m`-indexed tables. -/
def treeStepDPQ (d : ℕ) {m : ℕ} (p q : ℚ) (P Q : Fin m → ℚ) : Fin (m ^ d) → ℚ :=
  fun idx =>
    let tup := (finFunEquivFinPow d m).symm idx
    ∏ i : Fin d, childProbQ p q P Q .zero (tup i)

def treeStepDQQ (d : ℕ) {m : ℕ} (p q : ℚ) (P Q : Fin m → ℚ) : Fin (m ^ d) → ℚ :=
  fun idx =>
    let tup := (finFunEquivFinPow d m).symm idx
    ∏ i : Fin d, childProbQ p q P Q .one (tup i)

/-- Computable rational total variation distance of a `Fin m`-indexed channel. -/
def chanTVQ {m : ℕ} (P Q : Fin m → ℚ) : ℚ :=
  (1 / 2 : ℚ) * ∑ i : Fin m, |P i - Q i|

private lemma chanTVQ_cast {m : ℕ} (P Q : Fin m → ℚ) (c : BinChan (Fin m))
    (hP : ∀ i, c.P i = (P i : ℝ)) (hQ : ∀ i, c.Q i = (Q i : ℝ)) :
    ((chanTVQ P Q : ℚ) : ℝ) = chanTV c := by
  unfold chanTVQ chanTV
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hP i, hQ i]

/-- **Computable All-`d` Lower Semi-Decider (`Bool`):**
Tests whether the exact finite rational depth-`(n + 1)` `d`-ary tree channel at `(p', q)` (`p < p'`)
is a nontrivial self-trapping gravity well at `(p, q)` via `lorenzDominatesQ`. -/
def lowerCertAllD (d : ℕ) (p q p' : ℚ) (n : ℕ) : Bool :=
  if 2 ≤ d ∧ 0 < p ∧ p < p' ∧ 0 < q ∧ p' + q < 1 then
    let P := exactDTreePQ d p' q n
    let Q := exactDTreeQQ d p' q n
    let P1 := treeStepDPQ d p q P Q
    let Q1 := treeStepDQQ d p q P Q
    decide (0 < chanTVQ P Q) && lorenzDominatesQ P1 Q1 P Q
  else
    false

/-- **Soundness of `lowerCertAllD` (All `d ≥ 2`):**
Whenever `lowerCertAllD d p q p' n = true`, the `d`-ary tree channel `(p, q)` is provably
estimable! -/
theorem lowerCertAllD_sound {d : ℕ} {p q p' : ℚ} {n : ℕ}
    (hcert : lowerCertAllD d p q p' n = true) :
    2 ≤ d ∧ 0 < p ∧ 0 < q ∧ p + q < 1 ∧ EstimableD d (p : ℝ) (q : ℝ) := by
  unfold lowerCertAllD at hcert
  split_ifs at hcert with hcond
  · rcases hcond with ⟨hd, hp0, hpp', hq0, hp'q⟩
    rw [Bool.and_eq_true, decide_eq_true_eq] at hcert
    rcases hcert with ⟨htvQ, hdom⟩
    have hp0R : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
    have hp'0R : (0 : ℝ) < (p' : ℝ) := by exact_mod_cast (lt_trans hp0 hpp')
    have hq0R : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
    have hp'qR : (p' : ℝ) + (q : ℝ) < 1 := by exact_mod_cast hp'q
    have hpqR : (p : ℝ) + (q : ℝ) < 1 := by
      have : (p : ℝ) < (p' : ℝ) := by exact_mod_cast hpp'
      linarith
    have hpqQ : p + q < 1 := by linarith
    let e := dTreeEquivFin d (n + 1)
    let ePow := finFunEquivFinPow d (dTreeCard d (n + 1))
    let Craw := exactDTreeChan d hp'0R.le (by linarith) hq0R.le (by linarith) (n + 1)
    let c₂ : BinChan (Fin (dTreeCard d (n + 1))) := reindexChan Craw e
    let c₁raw := treeStepD d hp0R.le (by linarith) hq0R.le (by linarith) c₂
    let c₁ : BinChan (Fin ((dTreeCard d (n + 1)) ^ d)) := reindexChan c₁raw ePow
    have hc₂P : ∀ i, c₂.P i = (exactDTreePQ d p' q n i : ℝ) := fun i => by
      simp [c₂, reindexChan, Craw, exactDTreeChan, exactDTreePQ, probDTreeQ_cast, e]
    have hc₂Q : ∀ i, c₂.Q i = (exactDTreeQQ d p' q n i : ℝ) := fun i => by
      simp [c₂, reindexChan, Craw, exactDTreeChan, exactDTreeQQ, probDTreeQ_cast, e]
    have hc₁P :
        ∀ i, c₁.P i = (treeStepDPQ d p q (exactDTreePQ d p' q n) (exactDTreeQQ d p' q n) i : ℝ) :=
      by
      intro i
      simp only [c₁, reindexChan, c₁raw, treeStepD, prodChanD, edgeChan, treeStepDPQ,
        Rat.cast_prod, childProbQ_cast, ePow]
      have hPfun : (fun y => (exactDTreePQ d p' q n y : ℝ)) = c₂.P :=
        funext fun y => (hc₂P y).symm
      have hQfun : (fun y => (exactDTreeQQ d p' q n y : ℝ)) = c₂.Q :=
        funext fun y => (hc₂Q y).symm
      rw [hPfun, hQfun]
    have hc₁Q :
        ∀ i, c₁.Q i = (treeStepDQQ d p q (exactDTreePQ d p' q n) (exactDTreeQQ d p' q n) i : ℝ) :=
      by
      intro i
      simp only [c₁, reindexChan, c₁raw, treeStepD, prodChanD, edgeChan, treeStepDQQ,
        Rat.cast_prod, childProbQ_cast, ePow]
      have hPfun : (fun y => (exactDTreePQ d p' q n y : ℝ)) = c₂.P :=
        funext fun y => (hc₂P y).symm
      have hQfun : (fun y => (exactDTreeQQ d p' q n y : ℝ)) = c₂.Q :=
        funext fun y => (hc₂Q y).symm
      rw [hPfun, hQfun]
    have hc₂Qpos : ∀ j, 0 < c₂.Q j := fun j =>
      probDTree_pos_of_pos hp'0R (by linarith) hq0R (by linarith) n .one (e.symm j)
    have hc₂Ppos : ∀ j, 0 < c₂.P j := fun j =>
      probDTree_pos_of_pos hp'0R (by linarith) hq0R (by linarith) n .zero (e.symm j)
    have hc₁Qpos : ∀ idx, 0 < c₁.Q idx := fun idx => by
      change 0 < ∏ i : Fin d, (edgeChan hp0R.le (by linarith) hq0R.le (by linarith) c₂).Q
        ((ePow.symm idx) i)
      refine Finset.prod_pos fun i _ => ?_
      dsimp [edgeChan, childProb]
      nlinarith [hc₂Ppos ((ePow.symm idx) i), hc₂Qpos ((ePow.symm idx) i)]
    have hdeg12 : Degrades c₁ c₂ :=
      (lorenzDominatesQ_iff_degrades _ _ _ _ c₁ c₂ hc₁P hc₁Q hc₂P hc₂Q hc₁Qpos hc₂Qpos).mp hdom
    have htrap : Degrades c₁raw c₂ :=
      degrades_trans (degrades_reindex c₁raw ePow).1 hdeg12
    have htv_pos : 0 < chanTV c₂ := by
      have htvR : (0 : ℝ) < ((chanTVQ (exactDTreePQ d p' q n) (exactDTreeQQ d p' q n) : ℚ) : ℝ) :=
        by exact_mod_cast htvQ
      rwa [chanTVQ_cast _ _ c₂ hc₂P hc₂Q] at htvR
    have hest : EstimableD d (p : ℝ) (q : ℝ) :=
      estimableD_of_self_trapping_chan d hp0R.le (by linarith) hq0R.le (by linarith)
        c₂ htv_pos htrap
    exact ⟨hd, hp0, hq0, hpqQ, hest⟩

/-- **Halting Completeness of `lowerCertAllD` (All `d ≥ 2`):**
For EVERY `d ≥ 2` and EVERY rational `(p, q)` with `0 < p`, `0 < q`, and `p < pCritD d q`,
there exist a rational `p' > p` and a finite depth `n : ℕ` where
`lowerCertAllD d p q p' n = true`! -/
theorem lowerCertAllD_complete {d : ℕ} (hd : 2 ≤ d) {p q : ℚ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hbelow : (p : ℝ) < pCritD d (q : ℝ)) :
    ∃ (p' : ℚ) (n : ℕ), lowerCertAllD d p q p' n = true := by
  have hp0R : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  have hq0R : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  have hne : ({ r : ℝ | 0 ≤ r ∧ r ≤ 1 - (q : ℝ) ∧ EstimableD d r (q : ℝ) }).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h0 : pCritD d (q : ℝ) = 0 := by unfold pCritD; rw [hempty, Real.sSup_empty]
    linarith
  obtain ⟨r, ⟨_, hr_le, hr_est⟩, hp_lt_r⟩ := exists_lt_of_lt_csSup hne hbelow
  obtain ⟨p', hpp'R, hp'rR⟩ := exists_rat_btwn hp_lt_r
  have hpp' : p < p' := by exact_mod_cast hpp'R
  have hp'0 : 0 < p' := lt_trans hp0 hpp'
  have hp'0R : (0 : ℝ) < (p' : ℝ) := by exact_mod_cast hp'0
  have hp'qR : (p' : ℝ) + (q : ℝ) < 1 := by linarith
  have hp'q : p' + q < 1 := by exact_mod_cast hp'qR
  have hp'_est : EstimableD d (p' : ℝ) (q : ℝ) :=
    estimableD_mono hp'0R.le hq0R.le hp'rR.le le_rfl (by linarith) hr_est
  obtain ⟨n, htv_raw, htrap_raw⟩ :=
    exists_self_trapping_exactDTreeChan_of_estimableD hd hp0R.le hpp'R hq0R hp'qR hp'_est
  let e := dTreeEquivFin d (n + 1)
  let ePow := finFunEquivFinPow d (dTreeCard d (n + 1))
  let Craw := exactDTreeChan d hp'0R.le (by linarith) hq0R.le (by linarith) (n + 1)
  let c₂ : BinChan (Fin (dTreeCard d (n + 1))) := reindexChan Craw e
  let c₁raw := treeStepD d hp0R.le (by linarith) hq0R.le (by linarith) c₂
  let c₁ : BinChan (Fin ((dTreeCard d (n + 1)) ^ d)) := reindexChan c₁raw ePow
  have hc₂P : ∀ i, c₂.P i = (exactDTreePQ d p' q n i : ℝ) := fun i => by
    simp [c₂, reindexChan, Craw, exactDTreeChan, exactDTreePQ, probDTreeQ_cast, e]
  have hc₂Q : ∀ i, c₂.Q i = (exactDTreeQQ d p' q n i : ℝ) := fun i => by
    simp [c₂, reindexChan, Craw, exactDTreeChan, exactDTreeQQ, probDTreeQ_cast, e]
  have hc₁P :
      ∀ i, c₁.P i = (treeStepDPQ d p q (exactDTreePQ d p' q n) (exactDTreeQQ d p' q n) i : ℝ) :=
    by
    intro i
    simp only [c₁, reindexChan, c₁raw, treeStepD, prodChanD, edgeChan, treeStepDPQ,
      Rat.cast_prod, childProbQ_cast, ePow]
    have hPfun : (fun y => (exactDTreePQ d p' q n y : ℝ)) = c₂.P :=
      funext fun y => (hc₂P y).symm
    have hQfun : (fun y => (exactDTreeQQ d p' q n y : ℝ)) = c₂.Q :=
      funext fun y => (hc₂Q y).symm
    rw [hPfun, hQfun]
  have hc₁Q :
      ∀ i, c₁.Q i = (treeStepDQQ d p q (exactDTreePQ d p' q n) (exactDTreeQQ d p' q n) i : ℝ) :=
    by
    intro i
    simp only [c₁, reindexChan, c₁raw, treeStepD, prodChanD, edgeChan, treeStepDQQ,
      Rat.cast_prod, childProbQ_cast, ePow]
    have hPfun : (fun y => (exactDTreePQ d p' q n y : ℝ)) = c₂.P :=
      funext fun y => (hc₂P y).symm
    have hQfun : (fun y => (exactDTreeQQ d p' q n y : ℝ)) = c₂.Q :=
      funext fun y => (hc₂Q y).symm
    rw [hPfun, hQfun]
  have hc₂Qpos : ∀ j, 0 < c₂.Q j := fun j =>
    probDTree_pos_of_pos hp'0R (by linarith) hq0R (by linarith) n .one (e.symm j)
  have hc₂Ppos : ∀ j, 0 < c₂.P j := fun j =>
    probDTree_pos_of_pos hp'0R (by linarith) hq0R (by linarith) n .zero (e.symm j)
  have hc₁Qpos : ∀ idx, 0 < c₁.Q idx := fun idx => by
    change 0 < ∏ i : Fin d, (edgeChan hp0R.le (by linarith) hq0R.le (by linarith) c₂).Q
      ((ePow.symm idx) i)
    refine Finset.prod_pos fun i _ => ?_
    dsimp [edgeChan, childProb]
    nlinarith [hc₂Ppos ((ePow.symm idx) i), hc₂Qpos ((ePow.symm idx) i)]
  have hdeg_step : Degrades c₁raw c₂ :=
    degrades_trans
      (degrades_trans
        (degrades_treeStepD d hp0R.le (by linarith) hq0R.le (by linarith)
          (degrades_reindex Craw e).2)
        htrap_raw)
      (degrades_reindex Craw e).1
  have hdeg12 : Degrades c₁ c₂ :=
    degrades_trans (degrades_reindex c₁raw ePow).2 hdeg_step
  have hdom : lorenzDominatesQ
      (treeStepDPQ d p q (exactDTreePQ d p' q n) (exactDTreeQQ d p' q n))
      (treeStepDQQ d p q (exactDTreePQ d p' q n) (exactDTreeQQ d p' q n))
      (exactDTreePQ d p' q n) (exactDTreeQQ d p' q n) = true :=
    (lorenzDominatesQ_iff_degrades _ _ _ _ c₁ c₂ hc₁P hc₁Q hc₂P hc₂Q hc₁Qpos hc₂Qpos).mpr hdeg12
  have htv_pos : 0 < chanTV c₂ := by rw [chanTV_reindex]; exact htv_raw
  have htvQ : 0 < chanTVQ (exactDTreePQ d p' q n) (exactDTreeQQ d p' q n) := by
    have hcast : (0 : ℝ) < ((chanTVQ (exactDTreePQ d p' q n) (exactDTreeQQ d p' q n) : ℚ) : ℝ) :=
      by rw [chanTVQ_cast _ _ c₂ hc₂P hc₂Q]; exact htv_pos
    exact_mod_cast hcast
  refine ⟨p', n, ?_⟩
  unfold lowerCertAllD
  simp only [hd, hp0, hpp', hq0, hp'q, and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨htvQ, hdom⟩

/-! ### Part IV: Total Computable All-`d` Algorithm `approxPCritAllD` on `[0, 1) ∩ ℚ` -/

private lemma pCritD_at_zero {d : ℕ} (hd : 2 ≤ d) : pCritD d 0 = 1 - 1 / (d : ℝ) := by
  unfold pCritD
  have hset : { p : ℝ | 0 ≤ p ∧ p ≤ 1 - 0 ∧ EstimableD d p 0 } =
      { p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ EstimableD d p 0 } := by
    ext p; simp
  rw [hset, sSup_estimableD_at_q_zero hd]

private lemma pCritD_eq_zero_of_ge_gw {d : ℕ} (hd : 2 ≤ d) {q : ℝ}
    (hq_gw : 1 - 1 / (d : ℝ) ≤ q) (hq1 : q < 1) :
    pCritD d q = 0 := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hinv_le1 : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one hd_pos]; linarith
  have hq0 : 0 ≤ q := by linarith
  unfold pCritD
  have hempty : { p : ℝ | 0 ≤ p ∧ p ≤ 1 - q ∧ EstimableD d p q } = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hp0 hp_le hest
    have hgw : (d : ℝ) * |1 - p - q| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]
      have h1mpq : 1 - p - q ≤ 1 / (d : ℝ) := by linarith
      calc (d : ℝ) * (1 - p - q) ≤ (d : ℝ) * (1 / (d : ℝ)) :=
            mul_le_mul_of_nonneg_left h1mpq hd_pos.le
        _ = 1 := mul_one_div_cancel hd_pos.ne'
    exact not_estimableD_of_gw_le_one hd hp0 (by linarith) hq0 hq1.le hgw hest
  rw [hempty, Real.sSup_empty]

private lemma pCritD_nonneg (d : ℕ) (q : ℝ) : 0 ≤ pCritD d q := by
  by_cases hne : ({ r : ℝ | 0 ≤ r ∧ r ≤ 1 - q ∧ EstimableD d r q }).Nonempty
  · obtain ⟨r, hr⟩ := hne
    have hbdd : BddAbove { r : ℝ | 0 ≤ r ∧ r ≤ 1 - q ∧ EstimableD d r q } :=
      ⟨1 - q, fun _ h => h.2.1⟩
    exact hr.1.trans (le_csSup hbdd hr)
  · unfold pCritD
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

private lemma above_KS_of_gt_pCritD {d : ℕ} (hd : 2 ≤ d) {p q : ℝ}
    (hq0 : 0 < q) (hpq : p + q < 1) (hgt : pCritD d q < p) :
    (d : ℝ) * (1 - p - q) ^ 2 < 1 := by
  by_contra hge
  push Not at hge
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hnonneg : 0 ≤ pCritD d q := pCritD_nonneg d q
  set pm : ℝ := (pCritD d q + p) / 2
  have hpm_pos : 0 < pm := by dsimp [pm]; linarith
  have hpm_gt : pCritD d q < pm := by dsimp [pm]; linarith
  have hpm_lt : pm < p := by dsimp [pm]; linarith
  have hpmq : pm + q < 1 := by linarith
  have hks_gt : 1 < (d : ℝ) * (1 - pm - q) ^ 2 := by
    have hθ1 : 0 < 1 - p - q := by linarith
    have hθ2 : 1 - p - q < 1 - pm - q := by linarith
    have hsq : (1 - p - q) ^ 2 < (1 - pm - q) ^ 2 := by nlinarith
    have hmul : (d : ℝ) * (1 - p - q) ^ 2 < (d : ℝ) * (1 - pm - q) ^ 2 :=
      mul_lt_mul_of_pos_left hsq hd_pos
    linarith
  have hest : EstimableD d pm q := estimableD_of_ks_gt_one hd hpm_pos hq0 hpmq hks_gt
  have hbdd : BddAbove { r : ℝ | 0 ≤ r ∧ r ≤ 1 - q ∧ EstimableD d r q } :=
    ⟨1 - q, fun _ h => h.2.1⟩
  have hle : pm ≤ pCritD d q := le_csSup hbdd ⟨hpm_pos.le, by linarith, hest⟩
  linarith

private lemma not_estimableD_of_gt_pCritD_any {d : ℕ} {p q : ℝ}
    (hp0 : 0 ≤ p) (hpq : p + q ≤ 1) (hgt : pCritD d q < p) :
    ¬ EstimableD d p q := by
  intro hest
  have hbdd : BddAbove { r : ℝ | 0 ≤ r ∧ r ≤ 1 - q ∧ EstimableD d r q } :=
    ⟨1 - q, fun _ h => h.2.1⟩
  have hle : p ≤ pCritD d q := le_csSup hbdd ⟨hp0, by linarith, hest⟩
  linarith

private lemma pCritD_le_of_not_estimableD {d : ℕ} {p q : ℝ}
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hnot : ¬ EstimableD d p q) :
    pCritD d q ≤ p := by
  by_cases hne : ({ r : ℝ | 0 ≤ r ∧ r ≤ 1 - q ∧ EstimableD d r q }).Nonempty
  · refine csSup_le hne fun r ⟨_, hr_le, hr_est⟩ => ?_
    by_contra hgt
    push Not at hgt
    exact hnot (estimableD_mono hp0 hq0 hgt.le le_rfl (by linarith) hr_est)
  · unfold pCritD
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hp0

/-- Computable 2-adic decoder recovering `(a, b)` from `m = 2^a * (2 * b + 1)`. -/
def decodeOddPow : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | m + 1 =>
      if (m + 1) % 2 = 0 then
        let p := decodeOddPow ((m + 1) / 2)
        (p.1 + 1, p.2)
      else
        (0, m / 2)

/-- Computable pairing encoder `ℕ × ℕ → ℕ` (`2^a * (2 * b + 1) - 1`). -/
def pairNat (a b : ℕ) : ℕ := 2 ^ a * (2 * b + 1) - 1

/-- Computable pairing decoder `ℕ → ℕ × ℕ`. -/
def unpairNat (k : ℕ) : ℕ × ℕ := decodeOddPow (k + 1)

private lemma decodeOddPow_pow_mul (a b : ℕ) :
    decodeOddPow (2 ^ a * (2 * b + 1)) = (a, b) := by
  induction a with
  | zero =>
      have hne : (2 * b + 1) % 2 ≠ 0 := by omega
      simp only [pow_zero, one_mul]
      rw [decodeOddPow]
      simp only [hne, ↓reduceIte]
      have hdiv : 2 * b / 2 = b := by omega
      rw [hdiv]
  | succ a ih =>
      have hpos : 0 < 2 ^ a * (2 * b + 1) := by positivity
      have hmul : 2 ^ (a + 1) * (2 * b + 1) = 2 * (2 ^ a * (2 * b + 1)) := by
        rw [pow_succ']; ring
      have heq : 2 ^ (a + 1) * (2 * b + 1) = (2 * (2 ^ a * (2 * b + 1)) - 1) + 1 := by omega
      rw [heq, decodeOddPow]
      have hsucc : (2 * (2 ^ a * (2 * b + 1)) - 1) + 1 = 2 * (2 ^ a * (2 * b + 1)) := by omega
      rw [hsucc]
      have heven : 2 * (2 ^ a * (2 * b + 1)) % 2 = 0 := by omega
      have hhalf : 2 * (2 ^ a * (2 * b + 1)) / 2 = 2 ^ a * (2 * b + 1) := by omega
      simp only [heven, ↓reduceIte, hhalf, ih]

private lemma unpairNat_pairNat (a b : ℕ) : unpairNat (pairNat a b) = (a, b) := by
  unfold unpairNat pairNat
  have hpos : 0 < 2 ^ a * (2 * b + 1) := by positivity
  have hadd : 2 ^ a * (2 * b + 1) - 1 + 1 = 2 ^ a * (2 * b + 1) := by omega
  rw [hadd]
  exact decodeOddPow_pow_mul a b

/-- Computable surjection `ℕ → ℚ_{> 0}` via `unpairNat`. -/
def natToPosRat (k : ℕ) : ℚ :=
  let ab := unpairNat k
  ((ab.1 + 1 : ℕ) : ℚ) / ((ab.2 + 1 : ℕ) : ℚ)

private lemma exists_natToPosRat {r : ℚ} (hr : 0 < r) : ∃ k : ℕ, natToPosRat k = r := by
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr
  have hden_pos : 0 < r.den := r.den_pos
  refine ⟨pairNat (r.num.toNat - 1) (r.den - 1), ?_⟩
  unfold natToPosRat
  rw [unpairNat_pairNat]
  dsimp only
  have h1 : r.num.toNat - 1 + 1 = r.num.toNat := by omega
  have h2 : r.den - 1 + 1 = r.den := by omega
  rw [h1, h2]
  have hcast : ((r.num.toNat : ℕ) : ℤ) = r.num := Int.toNat_of_nonneg hnum_pos.le
  calc ((r.num.toNat : ℕ) : ℚ) / (r.den : ℚ)
      = (r.num : ℚ) / (r.den : ℚ) := by congr 1; exact_mod_cast hcast
    _ = r := Rat.num_div_den r

/-- Computable witness decoder `ℕ → (isZeroBranch, p_lo, p_hi, p', n_lo, n_hi)`. -/
def decodeWitness (code : ℕ) : Bool × ℚ × ℚ × ℚ × ℕ × ℕ :=
  let s := unpairNat code
  let a := unpairNat s.2
  let b := unpairNat a.2
  let c := unpairNat b.2
  let d := unpairNat c.2
  (decide (s.1 = 0), natToPosRat a.1, natToPosRat b.1, natToPosRat c.1, d.1, d.2)

/-- **Computable All-`d` Two-Sided Bracket Checker (`Bool`):**
Verifies that `code` encodes EITHER:
- (`isZeroBranch = false`): a certified rational interval `[p_lo, p_hi]` of width `≤ 2 ε`
  straddling `pCritD d q` (`lowerCertAllD d p_lo q p' n_lo` and `upperCertAllD d p_hi q n_hi`), OR
- (`isZeroBranch = true`): a certified interval `[0, p_hi]` with `p_hi ≤ 2 ε` and
  `upperCertAllD d p_hi q n_hi`. -/
def bracketCertAllD (d : ℕ) (q ε : ℚ) (code : ℕ) : Bool :=
  let w := decodeWitness code
  let isZero := w.1
  let p_lo := w.2.1
  let p_hi := w.2.2.1
  let p' := w.2.2.2.1
  let n_lo := w.2.2.2.2.1
  let n_hi := w.2.2.2.2.2
  if isZero then
    decide (p_hi ≤ 2 * ε) && upperCertAllD d p_hi q n_hi
  else
    decide (p_lo < p_hi ∧ p_hi - p_lo ≤ 2 * ε) &&
      lowerCertAllD d p_lo q p' n_lo &&
      upperCertAllD d p_hi q n_hi

/-- **Guaranteed Finite-Time Halting (`∃ code, bracketCertAllD d q ε code = true`, All `d ≥ 2`):**
For EVERY `d ≥ 2`, EVERY rational `q ∈ (0, 1 - 1 / d)`, and EVERY rational `ε > 0`, the
computable dovetailing search halts in finite time with a certified `2 ε`-bracket. -/
theorem exists_bracketCertAllD {d : ℕ} (hd : 2 ≤ d) {q ε : ℚ}
    (hq0 : 0 < q) (hq_gw : q < 1 - 1 / (d : ℚ)) (hε : 0 < ε) :
    ∃ code : ℕ, bracketCertAllD d q ε code = true := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hinv_pos : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr hd_pos
  have hq0R : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  have hq_gwR : (q : ℝ) < 1 - 1 / (d : ℝ) := by
    have h : ((q : ℚ) : ℝ) < ((1 - 1 / (d : ℚ) : ℚ) : ℝ) := Rat.cast_lt.mpr hq_gw
    push_cast at h
    exact h
  have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hpc_nonneg : 0 ≤ pCritD d (q : ℝ) := pCritD_nonneg d (q : ℝ)
  have hpc_le_gw : pCritD d (q : ℝ) ≤ 1 - 1 / (d : ℝ) - (q : ℝ) :=
    sSup_estimableD_le_gw_line hd hq0R.le hq_gwR.le
  have hpc_lt_1mq : pCritD d (q : ℝ) < 1 - (q : ℝ) := by linarith
  rcases eq_or_lt_of_le hpc_nonneg with hpc_zero | hpc_pos
  · -- Branch `pCritD d q = 0`: any small rational `p_hi ∈ (0, min (1 - q) (2 ε))` works!
    have hhi_gt : (0 : ℝ) < min (1 - (q : ℝ)) (2 * (ε : ℝ)) := lt_min (by linarith) (by linarith)
    obtain ⟨p_hi, hphi_posR, hphi_lt⟩ := exists_rat_btwn hhi_gt
    have hphi_pos : 0 < p_hi := by exact_mod_cast hphi_posR
    have hphi_qR : (p_hi : ℝ) + (q : ℝ) < 1 := by
      have := lt_of_lt_of_le hphi_lt (min_le_left _ _)
      linarith
    have hphi_q : p_hi + q < 1 := by exact_mod_cast hphi_qR
    have hphi_gt_pc : pCritD d (q : ℝ) < (p_hi : ℝ) := by linarith
    have hks_hi : (d : ℝ) * (1 - (p_hi : ℝ) - (q : ℝ)) ^ 2 < 1 :=
      above_KS_of_gt_pCritD hd hq0R hphi_qR hphi_gt_pc
    have hnot_hi : ¬ EstimableD d (p_hi : ℝ) (q : ℝ) :=
      not_estimableD_of_gt_pCritD_any hphi_posR.le hphi_qR.le hphi_gt_pc
    obtain ⟨n_hi, hhi_cert⟩ :=
      (upperCertAllD_complete_iff hd hphi_pos hq0 hphi_q hks_hi).mpr hnot_hi
    have hphi_le2ε : p_hi ≤ 2 * ε := by
      have : (p_hi : ℝ) ≤ 2 * (ε : ℝ) := le_of_lt (lt_of_lt_of_le hphi_lt (min_le_right _ _))
      exact_mod_cast this
    obtain ⟨k_hi, hk_hi⟩ := exists_natToPosRat hphi_pos
    let code : ℕ := pairNat 0 (pairNat 0 (pairNat k_hi (pairNat 0 (pairNat 0 n_hi))))
    refine ⟨code, ?_⟩
    have hdec : decodeWitness code =
        (true, natToPosRat 0, p_hi, natToPosRat 0, 0, n_hi) := by
      simp [decodeWitness, code, unpairNat_pairNat, hk_hi]
    unfold bracketCertAllD
    rw [hdec]
    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hphi_le2ε, hhi_cert⟩
  · -- Branch `0 < pCritD d q`: bracket with `p_lo < pCritD d q < p_hi` of width `≤ 2 ε`.
    have hlo_lt : max 0 (pCritD d (q : ℝ) - (ε : ℝ)) < pCritD d (q : ℝ) :=
      max_lt hpc_pos (by linarith)
    obtain ⟨p_lo, hplo_gt, hplo_lt⟩ := exists_rat_btwn hlo_lt
    have hplo_posR : (0 : ℝ) < (p_lo : ℝ) := lt_of_le_of_lt (le_max_left _ _) hplo_gt
    have hplo_pos : 0 < p_lo := by exact_mod_cast hplo_posR
    have hhi_gt : pCritD d (q : ℝ) < min (1 - (q : ℝ)) (pCritD d (q : ℝ) + (ε : ℝ)) :=
      lt_min hpc_lt_1mq (by linarith)
    obtain ⟨p_hi, hphi_gt, hphi_lt⟩ := exists_rat_btwn hhi_gt
    have hphi_posR : (0 : ℝ) < (p_hi : ℝ) := lt_trans hpc_pos hphi_gt
    have hphi_pos : 0 < p_hi := by exact_mod_cast hphi_posR
    have hphi_qR : (p_hi : ℝ) + (q : ℝ) < 1 := by
      have := lt_of_lt_of_le hphi_lt (min_le_left _ _)
      linarith
    have hphi_q : p_hi + q < 1 := by exact_mod_cast hphi_qR
    have hlo_lt_hi : p_lo < p_hi := by
      have : (p_lo : ℝ) < (p_hi : ℝ) := lt_trans hplo_lt hphi_gt
      exact_mod_cast this
    have hwidth : p_hi - p_lo ≤ 2 * ε := by
      have h1 : pCritD d (q : ℝ) - (ε : ℝ) < (p_lo : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hplo_gt
      have h2 : (p_hi : ℝ) < pCritD d (q : ℝ) + (ε : ℝ) :=
        lt_of_lt_of_le hphi_lt (min_le_right _ _)
      have h3 : (p_hi : ℝ) - (p_lo : ℝ) ≤ 2 * (ε : ℝ) := by linarith
      exact_mod_cast h3
    obtain ⟨p', n_lo, hlo_cert⟩ := lowerCertAllD_complete hd hplo_pos hq0 hplo_lt
    have hks_hi : (d : ℝ) * (1 - (p_hi : ℝ) - (q : ℝ)) ^ 2 < 1 :=
      above_KS_of_gt_pCritD hd hq0R hphi_qR hphi_gt
    have hnot_hi : ¬ EstimableD d (p_hi : ℝ) (q : ℝ) :=
      not_estimableD_of_gt_pCritD_any hphi_posR.le hphi_qR.le hphi_gt
    obtain ⟨n_hi, hhi_cert⟩ :=
      (upperCertAllD_complete_iff hd hphi_pos hq0 hphi_q hks_hi).mpr hnot_hi
    have hp'_pos : 0 < p' := by
      unfold lowerCertAllD at hlo_cert
      split_ifs at hlo_cert with hcond
      exact lt_trans hcond.2.1 hcond.2.2.1
    obtain ⟨k_lo, hk_lo⟩ := exists_natToPosRat hplo_pos
    obtain ⟨k_hi, hk_hi⟩ := exists_natToPosRat hphi_pos
    obtain ⟨k_p', hk_p'⟩ := exists_natToPosRat hp'_pos
    let code : ℕ :=
      pairNat 1 (pairNat k_lo (pairNat k_hi (pairNat k_p' (pairNat n_lo n_hi))))
    refine ⟨code, ?_⟩
    have hdec : decodeWitness code = (false, p_lo, p_hi, p', n_lo, n_hi) := by
      simp [decodeWitness, code, unpairNat_pairNat, hk_lo, hk_hi, hk_p']
    unfold bracketCertAllD
    rw [hdec]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hlo_lt_hi, hwidth⟩, hlo_cert⟩, hhi_cert⟩

/-- **COMPUTABLE TOTAL ALGORITHM `approxPCritAllD` (Zero `noncomputable`, All `d ≥ 2`):**
Given ANY integer branching degree `d ≥ 2`, ANY rational `q ∈ [0, 1)`, and ANY rational
precision `ε > 0`, halts in finite time and outputs a rational approximation within `ε` of
the exact `d`-ary phase boundary `CurvedWingDetachmentAllD.pCritD d q`! -/
def approxPCritAllD (d : ℕ) (hd : 2 ≤ d) (q ε : ℚ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hε : 0 < ε) : ℚ :=
  let _ := hq1
  if hq_zero : q = 0 then
    1 - 1 / (d : ℚ)
  else if hq_gw : q < 1 - 1 / (d : ℚ) then
    let code :=
      Nat.find (exists_bracketCertAllD hd (lt_of_le_of_ne hq0 (Ne.symm hq_zero)) hq_gw hε)
    let w := decodeWitness code
    if w.1 then w.2.2.1 / 2 else (w.2.1 + w.2.2.1) / 2
  else
    0

/-- **MAIN UNIFORM ALL-`d ≥ 2` COMPUTABILITY THEOREM (`approxPCritAllD_spec`):**
For EVERY integer branching degree `d ≥ 2`, EVERY rational `q ∈ [0, 1)`, and EVERY rational
`ε > 0`, the computable Lean function `approxPCritAllD d hd q ε hq0 hq1 hε` approximates
`CurvedWingDetachmentAllD.pCritD d q` to within `ε`:
`|(approxPCritAllD d hd q ε hq0 hq1 hε : ℝ) - pCritD d (q : ℝ)| ≤ (ε : ℝ)`. -/
theorem approxPCritAllD_spec (d : ℕ) (hd : 2 ≤ d) (q ε : ℚ)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hε : 0 < ε) :
    |(approxPCritAllD d hd q ε hq0 hq1 hε : ℝ) - pCritD d (q : ℝ)| ≤ (ε : ℝ) := by
  have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  unfold approxPCritAllD
  by_cases hq_zero : q = 0
  · simp only [hq_zero, ↓reduceDIte]
    push_cast
    rw [pCritD_at_zero hd, sub_self, abs_zero]
    exact hεR.le
  · by_cases hq_gw : q < 1 - 1 / (d : ℚ)
    · simp only [hq_zero, hq_gw, ↓reduceDIte]
      set code :=
        Nat.find (exists_bracketCertAllD hd (lt_of_le_of_ne hq0 (Ne.symm hq_zero)) hq_gw hε)
      have hspec : bracketCertAllD d q ε code = true :=
        Nat.find_spec (exists_bracketCertAllD hd (lt_of_le_of_ne hq0 (Ne.symm hq_zero)) hq_gw hε)
      set w := decodeWitness code
      change |((if w.1 = true then w.2.2.1 / 2 else (w.2.1 + w.2.2.1) / 2 : ℚ) : ℝ) -
        pCritD d (q : ℝ)| ≤ (ε : ℝ)
      unfold bracketCertAllD at hspec
      change (if w.1 = true then decide (w.2.2.1 ≤ 2 * ε) && upperCertAllD d w.2.2.1 q w.2.2.2.2.2
        else decide (w.2.1 < w.2.2.1 ∧ w.2.2.1 - w.2.1 ≤ 2 * ε) &&
          lowerCertAllD d w.2.1 q w.2.2.2.1 w.2.2.2.2.1 &&
          upperCertAllD d w.2.2.1 q w.2.2.2.2.2) = true at hspec
      cases hzero : w.1
      · simp only [hzero, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          decide_eq_true_eq] at hspec ⊢
        rcases hspec with ⟨⟨⟨_, hwidth⟩, hlo_cert⟩, hhi_cert⟩
        obtain ⟨_, hplo_pos, _, hplo_q, hest_lo⟩ := lowerCertAllD_sound hlo_cert
        have hnot_hi : ¬ EstimableD d (w.2.2.1 : ℝ) (q : ℝ) := upperCertAllD_sound hhi_cert
        unfold upperCertAllD at hhi_cert
        rw [decide_eq_true_eq] at hhi_cert
        rcases hhi_cert with ⟨_, hphi_pos, _, _, _, _⟩
        have hbdd : BddAbove { r : ℝ | 0 ≤ r ∧ r ≤ 1 - (q : ℝ) ∧ EstimableD d r (q : ℝ) } :=
          ⟨1 - (q : ℝ), fun _ h => h.2.1⟩
        have hlo_le : (w.2.1 : ℝ) ≤ pCritD d (q : ℝ) := by
          have h1 : (0 : ℝ) ≤ (w.2.1 : ℝ) := by exact_mod_cast hplo_pos.le
          have h2 : (w.2.1 : ℝ) ≤ 1 - (q : ℝ) := by
            have : (w.2.1 : ℝ) + (q : ℝ) < 1 := by exact_mod_cast hplo_q
            linarith
          exact le_csSup hbdd ⟨h1, h2, hest_lo⟩
        have hhi_ge : pCritD d (q : ℝ) ≤ (w.2.2.1 : ℝ) := by
          have h1 : (0 : ℝ) ≤ (w.2.2.1 : ℝ) := by exact_mod_cast hphi_pos.le
          have h2 : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
          exact pCritD_le_of_not_estimableD h1 h2 hnot_hi
        have hwidthR : (w.2.2.1 : ℝ) - (w.2.1 : ℝ) ≤ 2 * (ε : ℝ) := by exact_mod_cast hwidth
        push_cast
        rw [abs_le]
        constructor <;> linarith
      · simp only [hzero, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hspec ⊢
        rcases hspec with ⟨hphi_le2ε, hhi_cert⟩
        have hnot_hi : ¬ EstimableD d (w.2.2.1 : ℝ) (q : ℝ) := upperCertAllD_sound hhi_cert
        unfold upperCertAllD at hhi_cert
        rw [decide_eq_true_eq] at hhi_cert
        rcases hhi_cert with ⟨_, hphi_pos, _, _, _, _⟩
        have hlo_le : (0 : ℝ) ≤ pCritD d (q : ℝ) := pCritD_nonneg d (q : ℝ)
        have hhi_ge : pCritD d (q : ℝ) ≤ (w.2.2.1 : ℝ) := by
          have h1 : (0 : ℝ) ≤ (w.2.2.1 : ℝ) := by exact_mod_cast hphi_pos.le
          have h2 : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
          exact pCritD_le_of_not_estimableD h1 h2 hnot_hi
        have hphi_le2εR : (w.2.2.1 : ℝ) ≤ 2 * (ε : ℝ) := by exact_mod_cast hphi_le2ε
        push_cast
        rw [abs_le]
        constructor <;> linarith
    · simp only [hq_zero, hq_gw, ↓reduceDIte]
      have hq_ge : 1 - 1 / (d : ℝ) ≤ (q : ℝ) := by
        have h : ((1 - 1 / (d : ℚ) : ℚ) : ℝ) ≤ ((q : ℚ) : ℝ) := Rat.cast_le.mpr (not_lt.mp hq_gw)
        push_cast at h
        exact h
      have hq1R : (q : ℝ) < 1 := by exact_mod_cast hq1
      push_cast
      rw [pCritD_eq_zero_of_ge_gw hd hq_ge hq1R, sub_self, abs_zero]
      exact hεR.le

end CataloguedProofsAllD.ComputableBoundaryAllD
