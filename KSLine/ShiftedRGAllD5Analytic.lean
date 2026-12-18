/-
Copyright (c) 2026 Root Bit Estimation Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Root Bit Estimation Contributors
-/
import KSLine.ShiftedRGCommon
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Zero-Gauge Book-Style First-Year-Calculus Proof of Uniform All-`d ≥ 5` KS Non-Estimability

Self-contained Lean 4 formalization proving exact Kesten–Stigum non-estimability
(`¬ EstimableD d p q`) for **every integer branching degree `d ≥ 5`** and **every `(p, q)` on
the closed straight Kesten–Stigum segment** `d * (1 - p - q)^2 = 1`,
`2 - √3 ≤ p / q ≤ 2 + √3` (`p^2 - 4 p q + q^2 ≤ 0`), including the exact tricritical point.

## Why `d ≥ 5` Collapses Structurally Compared to `d ≥ 4`
Treating `d = 4` as a dedicated edge case (alongside `d = 2` and `d = 3`) unlocks two
simultaneous structural simplifications for all `d ≥ 5`:
1. **Zero Pure-Leaf Gauge (`g = 0`, `e = 0`):**
   On the tighter leaf parabola `q₅ : 0 ≤ 1/5 + (t/√5) y - y²` (valid for all `d ≥ 5`) with
   Hölder conjugate `r = 7/2` (`κ_x = 9/7`, `κ_y = 9/2`, `κ_x + κ_y = 81/14`), the raw quartic
   numerator `masterP b₂ b₄ (1/5) t v D` is **globally nonnegative everywhere on `q₁ × q₅`**
   at all four hull vertices `V₀ = (63/10, 1)`, `V₁ = (27/5, 8/7)`, `V₂ = (119/20, 9/7)`,
   `V₃ = (13/2, 9/7)`. Hence `x² · masterP ≥ 0` holds directly with **zero gauge (`g = e = 0`)**,
   **zero `POS` pockets**, **zero `NEG` band subdivisions**, and **zero `(x, y)` quadratic
   elimination (`asymS0` / `OPP` / `NEG` peels)**.
2. **Universal One-Line `v`-Bounds + Unified 4-Piece Master Kernel:**
   For every `(x, y) ∈ q₁ × q₅` (regardless of the signs of `x` and `y`),
   `v + D s₀ = (1/s₀ - x)(1 - y s₀) ≥ 0` and `D/s₀ - v = (s₀ + x)(1 + y/s₀) ≥ 0`.
   Substituting the universal endpoints `v = -D s₀` and `v = D/s₀` collapses `masterP / D³` to
   symmetric polynomials `Φ₋(σ, D)` and `Φ₊(σ, D)` that are **quadratic in `σ = s₀²`** and
   **cubic in `D`**. Combined with a 5-line algebraic proof on `POS (v ≥ 0)`, a 3-line
   `P'(t/2) ≥ 0` single-peak reduction on `v ∈ [t/2, D/s₀]`, and a pure-rational `(w, δ)`
   concavity proof on `POS (D ≥ 3/2, v ≤ 0)`, the entire Master Kernel reduces to **32 univariate
   first-year-calculus leaves** (20 of degree ≤ 3, 12 of degree 7–8 in unexpanded `PExpr` form;
   down from 258 leaves in `ShiftedRGAllD4Analytic.lean`).
3. **Zero-Gauge Uniform Padé Lemma E (`d ≥ 5`, 11 Degree-≤4 Leaves):**
   Because `e₀ = e₁ = 0`, `rgSumWA` disappears completely from `B_rem`, leaving the exact
   identity `B_rem / (d - 1) = (√d + 1 - 81/28) - (81/14) y` and closing all `d ≥ 5` with
   11 degree-≤4 `PNonneg` leaves (zero discriminants, zero `w`-factors, zero `d = 4` branch)
   plus a 1-line exact cubic identity at `d = 5`.

## Verification & Honesty Audit
- Imports only `KSLine.ShiftedRGCommon` plus standard Mathlib calculus/polynomial libraries.
- **Zero `sorry`, zero `admit`, zero `axiom`, zero `decide`, zero `native_decide`**, strictly
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Zero rational-grid subdivisions**, **zero 2D/1D Bernstein expansions**, **zero multiplied-out
  discriminants**.
- **43 total univariate first-year-calculus leaves** (`11` Lemma E of degree ≤ 4 + `32` Master
  Kernel: `4` deg 2, `16` deg 3, `8` deg 7, `4` deg 8).
-/

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedSimpArgs false

namespace CataloguedProofsAllD.ShiftedRGAllD5Analytic

noncomputable section

open scoped BigOperators
open RootBitEstimation RootBitEstimationD Polynomial Set
open CataloguedProofsAllD.ShiftedRGCommon

/-! ### Part 0: First-Year Calculus Engine (`PNonneg`), Exact Order-8 Taylor Jets (`Jet9`), & Unexpanded Polynomial AST (`PExpr`) -/

/-- Exact order-8 Taylor jet `(c₀, c₁, …, c₈)` storing `c_k = p^(k)(a) / k!`, enabling `O(d²)`
unexpanded derivative evaluation with zero `2^n` product-rule blowup and zero expanded big integers. -/
private structure Jet9 where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ
  c5 : ℝ
  c6 : ℝ
  c7 : ℝ
  c8 : ℝ

private def Jet9.const (c : ℝ) : Jet9 := ⟨c, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def Jet9.var (a : ℝ) : Jet9 := ⟨a, 1, 0, 0, 0, 0, 0, 0, 0⟩
private def Jet9.neg (u : Jet9) : Jet9 :=
  ⟨-u.c0, -u.c1, -u.c2, -u.c3, -u.c4, -u.c5, -u.c6, -u.c7, -u.c8⟩
private def Jet9.add (u v : Jet9) : Jet9 :=
  ⟨u.c0 + v.c0, u.c1 + v.c1, u.c2 + v.c2, u.c3 + v.c3, u.c4 + v.c4,
   u.c5 + v.c5, u.c6 + v.c6, u.c7 + v.c7, u.c8 + v.c8⟩
private def Jet9.sub (u v : Jet9) : Jet9 :=
  ⟨u.c0 - v.c0, u.c1 - v.c1, u.c2 - v.c2, u.c3 - v.c3, u.c4 - v.c4,
   u.c5 - v.c5, u.c6 - v.c6, u.c7 - v.c7, u.c8 - v.c8⟩
private def Jet9.smul (c : ℝ) (u : Jet9) : Jet9 :=
  ⟨c * u.c0, c * u.c1, c * u.c2, c * u.c3, c * u.c4,
   c * u.c5, c * u.c6, c * u.c7, c * u.c8⟩
private def Jet9.mul (u v : Jet9) : Jet9 :=
  ⟨u.c0 * v.c0,
   u.c0 * v.c1 + u.c1 * v.c0,
   u.c0 * v.c2 + u.c1 * v.c1 + u.c2 * v.c0,
   u.c0 * v.c3 + u.c1 * v.c2 + u.c2 * v.c1 + u.c3 * v.c0,
   u.c0 * v.c4 + u.c1 * v.c3 + u.c2 * v.c2 + u.c3 * v.c1 + u.c4 * v.c0,
   u.c0 * v.c5 + u.c1 * v.c4 + u.c2 * v.c3 + u.c3 * v.c2 + u.c4 * v.c1 + u.c5 * v.c0,
   u.c0 * v.c6 + u.c1 * v.c5 + u.c2 * v.c4 + u.c3 * v.c3 + u.c4 * v.c2 + u.c5 * v.c1 + u.c6 * v.c0,
   u.c0 * v.c7 + u.c1 * v.c6 + u.c2 * v.c5 + u.c3 * v.c4 + u.c4 * v.c3 + u.c5 * v.c2 + u.c6 * v.c1 + u.c7 * v.c0,
   u.c0 * v.c8 + u.c1 * v.c7 + u.c2 * v.c6 + u.c3 * v.c5 + u.c4 * v.c4 + u.c5 * v.c3 + u.c6 * v.c2 + u.c7 * v.c1 + u.c8 * v.c0⟩
private def Jet9.sq (u : Jet9) : Jet9 := Jet9.mul u u
private def Jet9.cube (u : Jet9) : Jet9 := Jet9.mul (Jet9.mul u u) u
private def Jet9.pow4 (u : Jet9) : Jet9 := Jet9.sq (Jet9.sq u)

private def Jet9.get (j : Jet9) : ℕ → ℝ
  | 0 => j.c0
  | 1 => j.c1
  | 2 => j.c2
  | 3 => j.c3
  | 4 => j.c4
  | 5 => j.c5
  | 6 => j.c6
  | 7 => j.c7
  | _ => j.c8

private lemma Jet9.neg_mk (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℝ) :
    Jet9.neg ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ =
    ⟨-a0, -a1, -a2, -a3, -a4, -a5, -a6, -a7, -a8⟩ := rfl
private lemma Jet9.add_mk (a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : ℝ) :
    Jet9.add ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ =
    ⟨a0 + b0, a1 + b1, a2 + b2, a3 + b3, a4 + b4, a5 + b5, a6 + b6, a7 + b7, a8 + b8⟩ := rfl
private lemma Jet9.sub_mk (a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : ℝ) :
    Jet9.sub ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ =
    ⟨a0 - b0, a1 - b1, a2 - b2, a3 - b3, a4 - b4, a5 - b5, a6 - b6, a7 - b7, a8 - b8⟩ := rfl
private lemma Jet9.smul_mk (c a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℝ) :
    Jet9.smul c ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ =
    ⟨c * a0, c * a1, c * a2, c * a3, c * a4, c * a5, c * a6, c * a7, c * a8⟩ := rfl
private lemma Jet9.mul_mk (a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : ℝ) :
    Jet9.mul ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ =
    ⟨a0 * b0,
     a0 * b1 + a1 * b0,
     a0 * b2 + a1 * b1 + a2 * b0,
     a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0,
     a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0,
     a0 * b5 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + a5 * b0,
     a0 * b6 + a1 * b5 + a2 * b4 + a3 * b3 + a4 * b2 + a5 * b1 + a6 * b0,
     a0 * b7 + a1 * b6 + a2 * b5 + a3 * b4 + a4 * b3 + a5 * b2 + a6 * b1 + a7 * b0,
     a0 * b8 + a1 * b7 + a2 * b6 + a3 * b5 + a4 * b4 + a5 * b3 + a6 * b2 + a7 * b1 + a8 * b0⟩ := rfl
private lemma Jet9.sq_mk (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℝ) :
    Jet9.sq ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ =
    ⟨a0 * a0,
     a0 * a1 + a1 * a0,
     a0 * a2 + a1 * a1 + a2 * a0,
     a0 * a3 + a1 * a2 + a2 * a1 + a3 * a0,
     a0 * a4 + a1 * a3 + a2 * a2 + a3 * a1 + a4 * a0,
     a0 * a5 + a1 * a4 + a2 * a3 + a3 * a2 + a4 * a1 + a5 * a0,
     a0 * a6 + a1 * a5 + a2 * a4 + a3 * a3 + a4 * a2 + a5 * a1 + a6 * a0,
     a0 * a7 + a1 * a6 + a2 * a5 + a3 * a4 + a4 * a3 + a5 * a2 + a6 * a1 + a7 * a0,
     a0 * a8 + a1 * a7 + a2 * a6 + a3 * a5 + a4 * a4 + a5 * a3 + a6 * a2 + a7 * a1 + a8 * a0⟩ := rfl
private lemma Jet9.cube_mk (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℝ) :
    Jet9.cube ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ =
    Jet9.mul (Jet9.sq ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩) ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ := rfl
private lemma Jet9.pow4_mk (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℝ) :
    Jet9.pow4 ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ =
    Jet9.sq (Jet9.sq ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩) := rfl
private lemma Jet9.get_0_mk (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℝ) : (Jet9.mk a0 a1 a2 a3 a4 a5 a6 a7 a8).get 0 = a0 := rfl
private lemma Jet9.get_1_mk (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℝ) : (Jet9.mk a0 a1 a2 a3 a4 a5 a6 a7 a8).get 1 = a1 := rfl
private lemma Jet9.get_2_mk (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℝ) : (Jet9.mk a0 a1 a2 a3 a4 a5 a6 a7 a8).get 2 = a2 := rfl
private lemma Jet9.get_3_mk (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℝ) : (Jet9.mk a0 a1 a2 a3 a4 a5 a6 a7 a8).get 3 = a3 := rfl
private lemma Jet9.get_4_mk (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℝ) : (Jet9.mk a0 a1 a2 a3 a4 a5 a6 a7 a8).get 4 = a4 := rfl
private lemma Jet9.get_5_mk (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℝ) : (Jet9.mk a0 a1 a2 a3 a4 a5 a6 a7 a8).get 5 = a5 := rfl
private lemma Jet9.get_6_mk (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℝ) : (Jet9.mk a0 a1 a2 a3 a4 a5 a6 a7 a8).get 6 = a6 := rfl
private lemma Jet9.get_7_mk (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℝ) : (Jet9.mk a0 a1 a2 a3 a4 a5 a6 a7 a8).get 7 = a7 := rfl
private lemma Jet9.get_8_mk (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℝ) : (Jet9.mk a0 a1 a2 a3 a4 a5 a6 a7 a8).get 8 = a8 := rfl

private def Jet9.Matches (p : Polynomial ℝ) (a : ℝ) (j : Jet9) : Prop :=
  let q := p.comp (X + C a)
  q.coeff 0 = j.c0 ∧ q.coeff 1 = j.c1 ∧ q.coeff 2 = j.c2 ∧ q.coeff 3 = j.c3 ∧
  q.coeff 4 = j.c4 ∧ q.coeff 5 = j.c5 ∧ q.coeff 6 = j.c6 ∧ q.coeff 7 = j.c7 ∧
  q.coeff 8 = j.c8

private lemma Jet9.Matches.const (c a : ℝ) : Jet9.Matches (C c) a (Jet9.const c) := by
  simp [Jet9.Matches, Jet9.const]
private lemma Jet9.Matches.var (a : ℝ) : Jet9.Matches X a (Jet9.var a) := by
  simp [Jet9.Matches, Jet9.var, coeff_X, coeff_C]
private lemma Jet9.Matches.neg {p : Polynomial ℝ} {a : ℝ} {u : Jet9} (hp : Jet9.Matches p a u) :
    Jet9.Matches (-p) a (Jet9.neg u) := by
  rcases hp with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  simp [Jet9.Matches, Jet9.neg, h0, h1, h2, h3, h4, h5, h6, h7, h8]
private lemma Jet9.Matches.add {p q : Polynomial ℝ} {a : ℝ} {u v : Jet9}
    (hp : Jet9.Matches p a u) (hq : Jet9.Matches q a v) :
    Jet9.Matches (p + q) a (Jet9.add u v) := by
  rcases hp with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  rcases hq with ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩
  simp [Jet9.Matches, Jet9.add, h0, h1, h2, h3, h4, h5, h6, h7, h8, g0, g1, g2, g3, g4, g5, g6, g7, g8]
private lemma Jet9.Matches.sub {p q : Polynomial ℝ} {a : ℝ} {u v : Jet9}
    (hp : Jet9.Matches p a u) (hq : Jet9.Matches q a v) :
    Jet9.Matches (p - q) a (Jet9.sub u v) := by
  rcases hp with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  rcases hq with ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩
  simp [Jet9.Matches, Jet9.sub, h0, h1, h2, h3, h4, h5, h6, h7, h8, g0, g1, g2, g3, g4, g5, g6, g7, g8]
private lemma Jet9.Matches.smul {p : Polynomial ℝ} {c a : ℝ} {u : Jet9}
    (hp : Jet9.Matches p a u) :
    Jet9.Matches (C c * p) a (Jet9.smul c u) := by
  rcases hp with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  simp [Jet9.Matches, Jet9.smul, mul_comp, C_comp, coeff_C_mul,
    h0, h1, h2, h3, h4, h5, h6, h7, h8]
private lemma Jet9.Matches.mul {p q : Polynomial ℝ} {a : ℝ} {u v : Jet9}
    (hp : Jet9.Matches p a u) (hq : Jet9.Matches q a v) :
    Jet9.Matches (p * q) a (Jet9.mul u v) := by
  rcases hp with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  rcases hq with ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩
  dsimp [Jet9.Matches, Jet9.mul]
  rw [mul_comp]
  have hmul : ∀ n, ((p.comp (X + C a)) * (q.comp (X + C a))).coeff n =
      ∑ k ∈ Finset.range (n + 1), (p.comp (X + C a)).coeff k * (q.comp (X + C a)).coeff (n - k) := by
    intro n; rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      (p.comp (X + C a)).coeff i * (q.comp (X + C a)).coeff j)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hmul]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
       Nat.sub_zero, Nat.sub_self, h0, h1, h2, h3, h4, h5, h6, h7, h8,
       g0, g1, g2, g3, g4, g5, g6, g7, g8])
private lemma Jet9.Matches.pow2 {p : Polynomial ℝ} {a : ℝ} {u : Jet9} (hp : Jet9.Matches p a u) :
    Jet9.Matches (p ^ 2) a (Jet9.sq u) := by
  have : p ^ 2 = p * p := by ring
  rw [this]; exact hp.mul hp
private lemma Jet9.Matches.pow3 {p : Polynomial ℝ} {a : ℝ} {u : Jet9} (hp : Jet9.Matches p a u) :
    Jet9.Matches (p ^ 3) a (Jet9.cube u) := by
  have : p ^ 3 = (p * p) * p := by ring
  rw [this]; exact (hp.mul hp).mul hp
private lemma Jet9.Matches.pow4 {p : Polynomial ℝ} {a : ℝ} {u : Jet9} (hp : Jet9.Matches p a u) :
    Jet9.Matches (p ^ 4) a (Jet9.pow4 u) := by
  have : p ^ 4 = (p * p) * (p * p) := by ring
  rw [this]; exact (hp.mul hp).mul (hp.mul hp)

private lemma eval_iterate_derivative_eq_factorial_mul_comp_coeff (p : Polynomial ℝ) (a : ℝ) (k : ℕ) :
    (derivative^[k] p).eval a = (k.factorial : ℝ) * (p.comp (X + C a)).coeff k := by
  have h1 : (derivative^[k] p).eval a = (derivative^[k] (p.comp (X + C a))).eval 0 := by
    have hcomp : ∀ n (r : Polynomial ℝ), derivative^[n] (r.comp (X + C a)) = (derivative^[n] r).comp (X + C a) := by
      intro n; induction n with
      | zero => intro r; simp
      | succ n ih =>
        intro r; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, derivative_comp]
        simp [derivative_add, derivative_X, derivative_C]
    rw [hcomp, eval_comp]; simp
  rw [h1, ← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    nsmul_eq_mul]

private lemma Jet9.Matches.eval_deriv_eq {p : Polynomial ℝ} {a : ℝ} {j : Jet9}
    (hm : Jet9.Matches p a j) {k : ℕ} (hk : k ≤ 8) :
    (derivative^[k] p).eval a = (k.factorial : ℝ) * j.get k := by
  rw [eval_iterate_derivative_eq_factorial_mul_comp_coeff]
  rcases hm with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  interval_cases k <;> simp [Jet9.get, *]

private lemma Jet9.Matches.deriv_nonneg {p : Polynomial ℝ} {a : ℝ} {j : Jet9}
    (hm : Jet9.Matches p a j) {k : ℕ} (hk : k ≤ 8) {s : ℝ} (h : 0 ≤ s * j.get k) :
    0 ≤ s * (derivative^[k] p).eval a := by
  rw [hm.eval_deriv_eq hk]
  have hf : (0 : ℝ) ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
  have hid : s * ((k.factorial : ℝ) * j.get k) = (k.factorial : ℝ) * (s * j.get k) := by ring
  rw [hid]; exact mul_nonneg hf h

private lemma Jet9.Matches.deriv_pos {p : Polynomial ℝ} {a : ℝ} {j : Jet9}
    (hm : Jet9.Matches p a j) {k : ℕ} (hk : k ≤ 8) {s : ℝ} (h : 0 < s * j.get k) :
    0 < s * (derivative^[k] p).eval a := by
  rw [hm.eval_deriv_eq hk]
  have hf : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hid : s * ((k.factorial : ℝ) * j.get k) = (k.factorial : ℝ) * (s * j.get k) := by ring
  rw [hid]; exact mul_pos hf h

private lemma Jet9.Matches.deriv_nonpos {p : Polynomial ℝ} {a : ℝ} {j : Jet9}
    (hm : Jet9.Matches p a j) {k : ℕ} (hk : k ≤ 8) {s : ℝ} (h : s * j.get k ≤ 0) :
    s * (derivative^[k] p).eval a ≤ 0 := by
  rw [hm.eval_deriv_eq hk]
  have hf : (0 : ℝ) ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
  have hid : s * ((k.factorial : ℝ) * j.get k) = (k.factorial : ℝ) * (s * j.get k) := by ring
  rw [hid]; exact mul_nonpos_of_nonneg_of_nonpos hf h

private lemma Jet9.Matches.tangent_nonneg {p : Polynomial ℝ} {x0 : ℝ} {j : Jet9}
    (hm : Jet9.Matches p x0 j) {k : ℕ} (hk : k + 1 ≤ 8) {s e : ℝ}
    (h : 0 ≤ s * (j.get k + ((k + 1 : ℕ) : ℝ) * j.get (k + 1) * (e - x0))) :
    0 ≤ s * ((derivative^[k] p).eval x0 + (derivative^[k + 1] p).eval x0 * (e - x0)) := by
  rw [hm.eval_deriv_eq (by omega), hm.eval_deriv_eq hk, Nat.factorial_succ]
  push_cast
  have hf : (0 : ℝ) ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
  have hid : s * ((k.factorial : ℝ) * j.get k +
      (((k : ℝ) + 1) * (k.factorial : ℝ)) * j.get (k + 1) * (e - x0)) =
      (k.factorial : ℝ) * (s * (j.get k + ((k : ℝ) + 1) * j.get (k + 1) * (e - x0))) := by ring
  rw [hid]; exact mul_nonneg hf (by simpa [Nat.cast_add, Nat.cast_one] using h)

private lemma Jet9.Matches.natDegree_le_of_degBound_le_eight {p : Polynomial ℝ} {a : ℝ} {j : Jet9}
    (hm : Jet9.Matches p a j) {d : ℕ} (h8 : p.natDegree ≤ 8)
    (hz : ∀ k, d < k → k ≤ 8 → j.get k = 0) : p.natDegree ≤ d := by
  have hcomp_deg : (p.comp (X + C a)).natDegree = p.natDegree := by
    rw [natDegree_comp]
    have h1 : (X + C a : Polynomial ℝ).natDegree = 1 := natDegree_X_add_C a
    rw [h1, mul_one]
  rw [← hcomp_deg]
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  by_cases hk8 : k ≤ 8
  · rcases hm with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8'⟩
    have hzk := hz k hk hk8
    interval_cases k <;> simp_all [Jet9.get]
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

private lemma Jet9.Matches.quad_disc_le {p : Polynomial ℝ} {a : ℝ} {j : Jet9}
    (hm : Jet9.Matches p a j) {k : ℕ} (hk : k + 2 ≤ 8) {s : ℝ}
    (h : ((k + 1 : ℕ) : ℝ) * (s * j.get (k + 1)) ^ 2 ≤
      2 * ((k + 2 : ℕ) : ℝ) * (s * j.get k) * (s * j.get (k + 2))) :
    (s * (derivative^[k + 1] p).eval a) ^ 2 ≤
      2 * (s * (derivative^[k] p).eval a) * (s * (derivative^[k + 2] p).eval a) := by
  rw [hm.eval_deriv_eq (by omega), hm.eval_deriv_eq (by omega), hm.eval_deriv_eq hk]
  have hf1 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf2 : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [show k + 2 = (k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [hf1, hf2]
  have hf : (0 : ℝ) ≤ (k.factorial : ℝ) ^ 2 * ((k : ℝ) + 1) := by positivity
  have hid : 2 * (s * ((k.factorial : ℝ) * j.get k)) *
      (s * (((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) * j.get (k + 2))) -
      (s * (((k : ℝ) + 1) * (k.factorial : ℝ) * j.get (k + 1))) ^ 2 =
      ((k.factorial : ℝ) ^ 2 * ((k : ℝ) + 1)) *
      (2 * ((k : ℝ) + 2) * (s * j.get k) * (s * j.get (k + 2)) -
        ((k : ℝ) + 1) * (s * j.get (k + 1)) ^ 2) := by ring
  have hdiff : 0 ≤ 2 * ((k : ℝ) + 2) * (s * j.get k) * (s * j.get (k + 2)) -
      ((k : ℝ) + 1) * (s * j.get (k + 1)) ^ 2 := by
    have h' : ((k : ℝ) + 1) * (s * j.get (k + 1)) ^ 2 ≤
        2 * ((k : ℝ) + 2) * (s * j.get k) * (s * j.get (k + 2)) := by
      simpa [Nat.cast_add, Nat.cast_one, show ((2 : ℕ) : ℝ) = 2 by norm_num] using h
    linarith
  have hprod : 0 ≤ ((k.factorial : ℝ) ^ 2 * ((k : ℝ) + 1)) *
      (2 * ((k : ℝ) + 2) * (s * j.get k) * (s * j.get (k + 2)) -
        ((k : ℝ) + 1) * (s * j.get (k + 1)) ^ 2) := mul_nonneg hf hdiff
  linarith

/-- Unexpanded polynomial AST giving automatic `toPoly`, `toJet`, `Matches`, `degBound`, and `eval`. -/
private inductive PExpr where
  | const (c : ℝ)
  | var
  | neg (e : PExpr)
  | add (e1 e2 : PExpr)
  | sub (e1 e2 : PExpr)
  | smul (c : ℝ) (e : PExpr)
  | mul (e1 e2 : PExpr)
  | sq (e : PExpr)
  | cube (e : PExpr)
  | pow4 (e : PExpr)

local instance : Add PExpr := ⟨PExpr.add⟩
local instance : Sub PExpr := ⟨PExpr.sub⟩
local instance : Mul PExpr := ⟨PExpr.mul⟩
local instance : Neg PExpr := ⟨PExpr.neg⟩

private noncomputable def PExpr.toPoly : PExpr → Polynomial ℝ
  | .const c => C c
  | .var => X
  | .neg e => -e.toPoly
  | .add e1 e2 => e1.toPoly + e2.toPoly
  | .sub e1 e2 => e1.toPoly - e2.toPoly
  | .smul c e => C c * e.toPoly
  | .mul e1 e2 => e1.toPoly * e2.toPoly
  | .sq e => e.toPoly ^ 2
  | .cube e => e.toPoly ^ 3
  | .pow4 e => e.toPoly ^ 4

private def PExpr.eval (x : ℝ) : PExpr → ℝ
  | .const c => c
  | .var => x
  | .neg e => -e.eval x
  | .add e1 e2 => e1.eval x + e2.eval x
  | .sub e1 e2 => e1.eval x - e2.eval x
  | .smul c e => c * e.eval x
  | .mul e1 e2 => e1.eval x * e2.eval x
  | .sq e => (e.eval x) ^ 2
  | .cube e => (e.eval x) ^ 3
  | .pow4 e => (e.eval x) ^ 4

private def PExpr.toJet (a : ℝ) : PExpr → Jet9
  | .const c => Jet9.const c
  | .var => Jet9.var a
  | .neg e => (e.toJet a).neg
  | .add e1 e2 => (e1.toJet a).add (e2.toJet a)
  | .sub e1 e2 => (e1.toJet a).sub (e2.toJet a)
  | .smul c e => Jet9.smul c (e.toJet a)
  | .mul e1 e2 => (e1.toJet a).mul (e2.toJet a)
  | .sq e => (e.toJet a).sq
  | .cube e => (e.toJet a).cube
  | .pow4 e => (e.toJet a).pow4

private def PExpr.degBound : PExpr → ℕ
  | .const _ => 0
  | .var => 1
  | .neg e => e.degBound
  | .add e1 e2 => max e1.degBound e2.degBound
  | .sub e1 e2 => max e1.degBound e2.degBound
  | .smul _ e => e.degBound
  | .mul e1 e2 => e1.degBound + e2.degBound
  | .sq e => 2 * e.degBound
  | .cube e => 3 * e.degBound
  | .pow4 e => 4 * e.degBound

@[simp] private lemma PExpr.eval_add (x : ℝ) (e1 e2 : PExpr) : (e1 + e2).eval x = e1.eval x + e2.eval x := rfl
@[simp] private lemma PExpr.eval_sub (x : ℝ) (e1 e2 : PExpr) : (e1 - e2).eval x = e1.eval x - e2.eval x := rfl
@[simp] private lemma PExpr.eval_mul (x : ℝ) (e1 e2 : PExpr) : (e1 * e2).eval x = e1.eval x * e2.eval x := rfl
@[simp] private lemma PExpr.eval_neg (x : ℝ) (e : PExpr) : (-e).eval x = -e.eval x := rfl
@[simp] private lemma PExpr.toJet_add (a : ℝ) (e1 e2 : PExpr) : (e1 + e2).toJet a = (e1.toJet a).add (e2.toJet a) := rfl
@[simp] private lemma PExpr.toJet_sub (a : ℝ) (e1 e2 : PExpr) : (e1 - e2).toJet a = (e1.toJet a).sub (e2.toJet a) := rfl
@[simp] private lemma PExpr.toJet_mul (a : ℝ) (e1 e2 : PExpr) : (e1 * e2).toJet a = (e1.toJet a).mul (e2.toJet a) := rfl
@[simp] private lemma PExpr.toJet_neg (a : ℝ) (e : PExpr) : (-e).toJet a = (e.toJet a).neg := rfl
@[simp] private lemma PExpr.degBound_add (e1 e2 : PExpr) : (e1 + e2).degBound = max e1.degBound e2.degBound := rfl
@[simp] private lemma PExpr.degBound_sub (e1 e2 : PExpr) : (e1 - e2).degBound = max e1.degBound e2.degBound := rfl
@[simp] private lemma PExpr.degBound_mul (e1 e2 : PExpr) : (e1 * e2).degBound = e1.degBound + e2.degBound := rfl
@[simp] private lemma PExpr.degBound_neg (e : PExpr) : (-e).degBound = e.degBound := rfl

private lemma PExpr.eval_eq_toPoly_eval (e : PExpr) (x : ℝ) :
    e.eval x = e.toPoly.eval x := by
  induction e with
  | const c => simp [PExpr.eval, PExpr.toPoly]
  | var => simp [PExpr.eval, PExpr.toPoly]
  | neg _ ih => simp [PExpr.eval, PExpr.toPoly, ih]
  | add _ _ ih1 ih2 => simp [PExpr.eval, PExpr.toPoly, ih1, ih2]
  | sub _ _ ih1 ih2 => simp [PExpr.eval, PExpr.toPoly, ih1, ih2]
  | smul _ _ ih => simp [PExpr.eval, PExpr.toPoly, ih]
  | mul _ _ ih1 ih2 => simp [PExpr.eval, PExpr.toPoly, ih1, ih2]
  | sq _ ih => simp [PExpr.eval, PExpr.toPoly, ih]
  | cube _ ih => simp [PExpr.eval, PExpr.toPoly, ih]
  | pow4 _ ih => simp [PExpr.eval, PExpr.toPoly, ih]

private lemma PExpr.matches_toJet (e : PExpr) (a : ℝ) :
    Jet9.Matches e.toPoly a (e.toJet a) := by
  induction e with
  | const c => exact Jet9.Matches.const c a
  | var => exact Jet9.Matches.var a
  | neg _ ih => exact ih.neg
  | add _ _ ih1 ih2 => exact ih1.add ih2
  | sub _ _ ih1 ih2 => exact ih1.sub ih2
  | smul _ _ ih => exact ih.smul
  | mul _ _ ih1 ih2 => exact ih1.mul ih2
  | sq _ ih => exact ih.pow2
  | cube _ ih => exact ih.pow3
  | pow4 _ ih => exact ih.pow4

private lemma PExpr.natDegree_le (e : PExpr) : e.toPoly.natDegree ≤ e.degBound := by
  induction e with
  | const c => simp [PExpr.toPoly, PExpr.degBound]
  | var => simp [PExpr.toPoly, PExpr.degBound]
  | neg _ ih => simpa [PExpr.toPoly, PExpr.degBound] using ih
  | add e1 e2 ih1 ih2 =>
    dsimp [PExpr.toPoly, PExpr.degBound]
    exact (natDegree_add_le _ _).trans (max_le_max ih1 ih2)
  | sub e1 e2 ih1 ih2 =>
    dsimp [PExpr.toPoly, PExpr.degBound]
    exact (natDegree_sub_le _ _).trans (max_le_max ih1 ih2)
  | smul c e ih =>
    dsimp [PExpr.toPoly, PExpr.degBound]
    exact (natDegree_C_mul_le c e.toPoly).trans ih
  | mul e1 e2 ih1 ih2 =>
    dsimp [PExpr.toPoly, PExpr.degBound]
    exact (natDegree_mul_le).trans (Nat.add_le_add ih1 ih2)
  | sq e ih =>
    dsimp [PExpr.toPoly, PExpr.degBound]
    exact (natDegree_pow_le).trans (Nat.mul_le_mul_left 2 ih)
  | cube e ih =>
    dsimp [PExpr.toPoly, PExpr.degBound]
    exact (natDegree_pow_le).trans (Nat.mul_le_mul_left 3 ih)
  | pow4 e ih =>
    dsimp [PExpr.toPoly, PExpr.degBound]
    exact (natDegree_pow_le).trans (Nat.mul_le_mul_left 4 ih)

/-- First-year calculus predicate: `0 ≤ s * (derivative^[k] p).eval x` for all `x ∈ [a, b]`. -/
private def PNonneg (p : Polynomial ℝ) (k : ℕ) (s a b : ℝ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → 0 ≤ s * (derivative^[k] p).eval x

private lemma PNonneg.const {p : Polynomial ℝ} {k : ℕ} {s a b c : ℝ}
    (hdeg : p.natDegree ≤ k) (hc0 : 0 ≤ s * (derivative^[k] p).eval c) :
    PNonneg p k s a b := by
  intro x _ _
  have hd0 : (derivative^[k] p).natDegree = 0 := by
    have hle : ∀ n (q : Polynomial ℝ), (derivative^[n] q).natDegree ≤ q.natDegree - n := by
      intro n; induction n with
      | zero => intro q; simp
      | succ n ih =>
        intro q; rw [Function.iterate_succ_apply']
        have h1 := natDegree_derivative_le (derivative^[n] q)
        have h2 := ih q
        omega
    have := hle k p; omega
  have hc := eq_C_of_natDegree_eq_zero hd0
  rw [hc, eval_C] at hc0 ⊢; exact hc0

private lemma PNonneg.inc {p : Polynomial ℝ} {k : ℕ} {s a b : ℝ}
    (ha : 0 ≤ s * (derivative^[k] p).eval a) (h' : PNonneg p (k + 1) s a b) :
    PNonneg p k s a b := by
  intro x hax hxb
  set q : Polynomial ℝ := C s * (derivative^[k] p)
  have hmono : MonotoneOn (fun y => q.eval y) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun y _ => (q.differentiableAt (x := y)).continuousAt.continuousWithinAt
    · exact fun y _ => q.differentiableAt.differentiableWithinAt
    · intro y hy
      rw [q.deriv]
      have hqd : q.derivative.eval y = s * (derivative^[k + 1] p).eval y := by
        dsimp [q]; rw [derivative_C_mul, ← Function.iterate_succ_apply' (f := derivative) k p]; simp
      rw [hqd]; exact h' y (interior_subset hy).1 (interior_subset hy).2
  have hstep := hmono ⟨le_rfl, hax.trans hxb⟩ ⟨hax, hxb⟩ hax
  dsimp [q] at hstep; simp only [eval_mul, eval_C] at hstep
  linarith

private lemma PNonneg.dec {p : Polynomial ℝ} {k : ℕ} {s a b : ℝ}
    (hb : 0 ≤ s * (derivative^[k] p).eval b) (h' : PNonneg p (k + 1) (-s) a b) :
    PNonneg p k s a b := by
  intro x hax hxb
  set q : Polynomial ℝ := C s * (derivative^[k] p)
  have hanti : AntitoneOn (fun y => q.eval y) (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact fun y _ => (q.differentiableAt (x := y)).continuousAt.continuousWithinAt
    · exact fun y _ => q.differentiableAt.differentiableWithinAt
    · intro y hy
      rw [q.deriv]
      have hqd : q.derivative.eval y = s * (derivative^[k + 1] p).eval y := by
        dsimp [q]; rw [derivative_C_mul, ← Function.iterate_succ_apply' (f := derivative) k p]; simp
      rw [hqd]
      have := h' y (interior_subset hy).1 (interior_subset hy).2
      linarith
  have hstep := hanti ⟨hax, hxb⟩ ⟨hax.trans hxb, le_rfl⟩ hxb
  dsimp [q] at hstep; simp only [eval_mul, eval_C] at hstep
  linarith

private lemma PNonneg.concave {p : Polynomial ℝ} {k : ℕ} {s a b : ℝ}
    (ha : 0 ≤ s * (derivative^[k] p).eval a) (hb : 0 ≤ s * (derivative^[k] p).eval b)
    (h'' : PNonneg p (k + 2) (-s) a b) : PNonneg p k s a b := by
  intro x hax hxb
  set q : Polynomial ℝ := C s * (derivative^[k] p)
  have hconc : ConcaveOn ℝ (Icc a b) (fun y => q.eval y) := by
    apply concaveOn_of_deriv2_nonpos (convex_Icc a b)
    · exact fun y _ => (q.differentiableAt (x := y)).continuousAt.continuousWithinAt
    · exact fun y _ => q.differentiableAt.differentiableWithinAt
    · exact fun y _ => by
        have h : deriv (fun z => q.eval z) = fun z => q.derivative.eval z := funext fun z => q.deriv
        rw [h]; exact q.derivative.differentiableAt.differentiableWithinAt
    · intro y hy
      have h1 : deriv (fun z => q.eval z) = fun z => q.derivative.eval z := funext fun z => q.deriv
      have h2 : deriv^[2] (fun z => q.eval z) y = q.derivative.derivative.eval y := by
        simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, h1]
        exact q.derivative.deriv
      rw [h2]
      have hqdd : q.derivative.derivative.eval y = s * (derivative^[k + 2] p).eval y := by
        dsimp [q]; rw [derivative_C_mul, derivative_C_mul,
          ← Function.iterate_succ_apply' (f := derivative) k p,
          ← Function.iterate_succ_apply' (f := derivative) (k + 1) p]; simp
      rw [hqdd]
      have := h'' y (interior_subset hy).1 (interior_subset hy).2
      linarith
  rcases eq_or_lt_of_le (hax.trans hxb) with heq | hlt
  · have : x = a := le_antisymm (hxb.trans heq.symm.le) hax
    rwa [this]
  · set θ : ℝ := (x - a) / (b - a)
    have hd : 0 < b - a := sub_pos.mpr hlt
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hax) hd.le
    have hθ1 : 0 ≤ 1 - θ := by rw [sub_nonneg]; exact (div_le_one hd).mpr (sub_le_sub_right hxb a)
    have hcomb : (1 - θ) • a + θ • b = x := by
      simp only [smul_eq_mul]; dsimp [θ]; field_simp [ne_of_gt hd]; ring
    have hc := hconc.2 ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hθ1 hθ0 (by ring)
    rw [hcomb] at hc; simp only [smul_eq_mul, q, eval_mul, eval_C] at hc
    have h0 : 0 ≤ (1 - θ) * (s * (derivative^[k] p).eval a) + θ * (s * (derivative^[k] p).eval b) := by positivity
    linarith

private lemma PNonneg.lin {p : Polynomial ℝ} {k : ℕ} {s a b : ℝ}
    (hdeg : p.natDegree ≤ k + 1)
    (ha : 0 ≤ s * (derivative^[k] p).eval a) (hb : 0 ≤ s * (derivative^[k] p).eval b) :
    PNonneg p k s a b := by
  apply PNonneg.concave ha hb
  intro y _ _
  have h0 : derivative^[k + 2] p = 0 := iterate_derivative_eq_zero (by omega)
  rw [h0, eval_zero, mul_zero]

private lemma PNonneg.convex_tangent {p : Polynomial ℝ} {k : ℕ} {s a b : ℝ} (x0 : ℝ)
    (hx0a : a ≤ x0) (hx0b : x0 ≤ b)
    (hla : 0 ≤ s * ((derivative^[k] p).eval x0 + (derivative^[k + 1] p).eval x0 * (a - x0)))
    (hlb : 0 ≤ s * ((derivative^[k] p).eval x0 + (derivative^[k + 1] p).eval x0 * (b - x0)))
    (h'' : PNonneg p (k + 2) s a b) : PNonneg p k s a b := by
  intro x hax hxb
  set f0 : ℝ := s * (derivative^[k] p).eval x0
  set fp0 : ℝ := s * (derivative^[k + 1] p).eval x0
  have hmono : MonotoneOn (fun y => s * (derivative^[k + 1] p).eval y) (Icc a b) := by
    set qp : Polynomial ℝ := C s * (derivative^[k + 1] p)
    have h : (fun y => s * (derivative^[k + 1] p).eval y) = fun y => qp.eval y := by
      ext y; simp [qp]
    rw [h]
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun y _ => (qp.differentiableAt (x := y)).continuousAt.continuousWithinAt
    · exact fun y _ => qp.differentiableAt.differentiableWithinAt
    · intro y hy
      rw [qp.deriv]
      have hqd : qp.derivative.eval y = s * (derivative^[k + 2] p).eval y := by
        have : qp.derivative = C s * derivative (derivative^[k + 1] p) := by
          dsimp only [qp]; rw [derivative_C_mul]
        rw [this, ← Function.iterate_succ_apply' (f := derivative) (k + 1) p]; simp
      rw [hqd]; exact h'' y (interior_subset hy).1 (interior_subset hy).2
  set g : Polynomial ℝ := C s * (derivative^[k] p) - C f0 - C fp0 * (X - C x0)
  have hg0 : g.eval x0 = 0 := by simp [g, f0]
  have hgd_eq : ∀ y, g.derivative.eval y = s * (derivative^[k + 1] p).eval y - fp0 := by
    intro y
    have : g.derivative = C s * derivative (derivative^[k] p) - C fp0 := by
      dsimp only [g]
      simp only [derivative_sub, derivative_C_mul, derivative_C, derivative_X, sub_zero, mul_one]
    rw [this, ← Function.iterate_succ_apply' (f := derivative) k p]; simp
  have hge : 0 ≤ g.eval x := by
    rcases le_or_gt x0 x with hx | hx
    · have hm : MonotoneOn (fun y => g.eval y) (Icc x0 b) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc x0 b)
        · exact fun y _ => (g.differentiableAt (x := y)).continuousAt.continuousWithinAt
        · exact fun y _ => g.differentiableAt.differentiableWithinAt
        · intro y hy
          rw [g.deriv, hgd_eq y]
          have := hmono ⟨hx0a, hx0b⟩ ⟨hx0a.trans (interior_subset hy).1, (interior_subset hy).2⟩ (interior_subset hy).1
          linarith
      linarith [hm ⟨le_rfl, hx.trans hxb⟩ ⟨hx, hxb⟩ hx, hg0]
    · have ha' : AntitoneOn (fun y => g.eval y) (Icc a x0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc a x0)
        · exact fun y _ => (g.differentiableAt (x := y)).continuousAt.continuousWithinAt
        · exact fun y _ => g.differentiableAt.differentiableWithinAt
        · intro y hy
          rw [g.deriv, hgd_eq y]
          have := hmono ⟨(interior_subset hy).1, (interior_subset hy).2.trans hx0b⟩ ⟨hx0a, hx0b⟩ (interior_subset hy).2
          linarith
      linarith [ha' ⟨hax, hx.le⟩ ⟨hax.trans hx.le, le_rfl⟩ hx.le, hg0]
  have hla' : 0 ≤ f0 + fp0 * (a - x0) := by
    have : f0 + fp0 * (a - x0) = s * ((derivative^[k] p).eval x0 + (derivative^[k + 1] p).eval x0 * (a - x0)) := by
      dsimp only [f0, fp0]; ring
    linarith
  have hlb' : 0 ≤ f0 + fp0 * (b - x0) := by
    have : f0 + fp0 * (b - x0) = s * ((derivative^[k] p).eval x0 + (derivative^[k + 1] p).eval x0 * (b - x0)) := by
      dsimp only [f0, fp0]; ring
    linarith
  have hlin : 0 ≤ f0 + fp0 * (x - x0) := by
    rcases eq_or_lt_of_le (hax.trans hxb) with heq | hlt
    · have : x = a := le_antisymm (hxb.trans heq.symm.le) hax
      rwa [this]
    · have hd : 0 < b - a := sub_pos.mpr hlt
      have hmul : (b - a) * (f0 + fp0 * (x - x0)) =
          (b - x) * (f0 + fp0 * (a - x0)) + (x - a) * (f0 + fp0 * (b - x0)) := by ring
      have hxa : 0 ≤ x - a := sub_nonneg.mpr hax
      have hbx : 0 ≤ b - x := sub_nonneg.mpr hxb
      exact nonneg_of_mul_nonneg_right (by rw [hmul]; positivity) hd
  simp only [g, eval_sub, eval_mul, eval_C, eval_X] at hge
  linarith

private lemma PNonneg.convex_bracket {p : Polynomial ℝ} {k : ℕ} {s a b : ℝ} (x1 x2 : ℝ)
    (hx1a : a ≤ x1) (hx12 : x1 ≤ x2) (hx2b : x2 ≤ b)
    (hfp1 : s * (derivative^[k + 1] p).eval x1 ≤ 0)
    (hfp2 : 0 ≤ s * (derivative^[k + 1] p).eval x2)
    (hmin1 : 0 ≤ s * ((derivative^[k] p).eval x1 + (derivative^[k + 1] p).eval x1 * (x2 - x1)))
    (hfx2 : 0 ≤ s * (derivative^[k] p).eval x2)
    (h'' : PNonneg p (k + 2) s a b) : PNonneg p k s a b := by
  have hmono : MonotoneOn (fun y => s * (derivative^[k + 1] p).eval y) (Icc a b) := by
    set qp : Polynomial ℝ := C s * (derivative^[k + 1] p)
    have h : (fun y => s * (derivative^[k + 1] p).eval y) = fun y => qp.eval y := by
      ext y; simp [qp]
    rw [h]
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun y _ => (qp.differentiableAt (x := y)).continuousAt.continuousWithinAt
    · exact fun y _ => qp.differentiableAt.differentiableWithinAt
    · intro y hy
      rw [qp.deriv]
      have hqd : qp.derivative.eval y = s * (derivative^[k + 2] p).eval y := by
        have : qp.derivative = C s * derivative (derivative^[k + 1] p) := by
          dsimp only [qp]; rw [derivative_C_mul]
        rw [this, ← Function.iterate_succ_apply' (f := derivative) (k + 1) p]; simp
      rw [hqd]; exact h'' y (interior_subset hy).1 (interior_subset hy).2
  intro x hax hxb
  rcases le_or_gt x x1 with hx | hx
  · have hfx1 : 0 ≤ s * (derivative^[k] p).eval x1 := by
      have hid : s * ((derivative^[k] p).eval x1 + (derivative^[k + 1] p).eval x1 * (x2 - x1)) =
          s * (derivative^[k] p).eval x1 + (s * (derivative^[k + 1] p).eval x1) * (x2 - x1) := by ring
      nlinarith
    have hdec : PNonneg p k s a x1 := PNonneg.dec hfx1 (fun y hy1 hy2 => by
      have := hmono ⟨hy1, hy2.trans (hx12.trans hx2b)⟩ ⟨hx1a, hx12.trans hx2b⟩ hy2
      linarith)
    exact hdec x hax hx
  · rcases le_or_gt x x2 with hx' | hx'
    · have hfx1 : 0 ≤ s * ((derivative^[k] p).eval x1 + (derivative^[k + 1] p).eval x1 * (x1 - x1)) := by
        have hid : s * ((derivative^[k] p).eval x1 + (derivative^[k + 1] p).eval x1 * (x2 - x1)) =
            s * (derivative^[k] p).eval x1 + (s * (derivative^[k + 1] p).eval x1) * (x2 - x1) := by ring
        have : s * ((derivative^[k] p).eval x1 + (derivative^[k + 1] p).eval x1 * (x1 - x1)) =
            s * (derivative^[k] p).eval x1 := by ring
        nlinarith
      exact PNonneg.convex_tangent x1 le_rfl hx12 hfx1 hmin1
        (fun y hy1 hy2 => h'' y (hx1a.trans hy1) (hy2.trans hx2b)) x hx.le hx'
    · have hinc : PNonneg p k s x2 b := PNonneg.inc hfx2 (fun y hy1 hy2 => by
        have := hmono ⟨hx1a.trans hx12, hx2b⟩ ⟨hx1a.trans (hx12.trans hy1), hy2⟩ hy1
        linarith)
      exact hinc x hx'.le hxb

private lemma PNonneg.split {p : Polynomial ℝ} {k : ℕ} {s a b : ℝ} (m : ℝ)
    (h1 : PNonneg p k s a m) (h2 : PNonneg p k s m b) : PNonneg p k s a b := by
  intro x hax hxb
  rcases le_or_gt x m with hx | hx
  · exact h1 x hax hx
  · exact h2 x hx.le hxb

private lemma PNonneg.quad_sq {p : Polynomial ℝ} {k : ℕ} {s a b : ℝ}
    (hdeg : p.natDegree ≤ k + 2)
    (hfpp : 0 < s * (derivative^[k + 2] p).eval a)
    (hdisc : (s * (derivative^[k + 1] p).eval a) ^ 2 ≤
      2 * (s * (derivative^[k] p).eval a) * (s * (derivative^[k + 2] p).eval a)) :
    PNonneg p k s a b := by
  intro x _ _
  set q : Polynomial ℝ := C s * (derivative^[k] p)
  have hqd : q.derivative.eval a = s * (derivative^[k + 1] p).eval a := by
    have : q.derivative = C s * derivative (derivative^[k] p) := by dsimp only [q]; rw [derivative_C_mul]
    rw [this, ← Function.iterate_succ_apply' (f := derivative) k p]; simp
  have hqdd : q.derivative.derivative.eval a = s * (derivative^[k + 2] p).eval a := by
    have : q.derivative.derivative = C s * derivative (derivative (derivative^[k] p)) := by
      dsimp only [q]; rw [derivative_C_mul, derivative_C_mul]
    rw [this, ← Function.iterate_succ_apply' (f := derivative) k p,
      ← Function.iterate_succ_apply' (f := derivative) (k + 1) p]; simp
  have hconst : ∀ y, q.derivative.derivative.eval y = q.derivative.derivative.eval a := by
    intro y
    have h0 : derivative^[k + 3] p = 0 := iterate_derivative_eq_zero (by omega)
    have hq3 : ∀ z, q.derivative.derivative.derivative.eval z = 0 := by
      intro z
      have : q.derivative.derivative.derivative = C s * derivative (derivative (derivative (derivative^[k] p))) := by
        dsimp only [q]; rw [derivative_C_mul, derivative_C_mul, derivative_C_mul]
      rw [this, ← Function.iterate_succ_apply' (f := derivative) k p,
        ← Function.iterate_succ_apply' (f := derivative) (k + 1) p,
        ← Function.iterate_succ_apply' (f := derivative) (k + 2) p,
        show (k + 2).succ = k + 3 from rfl, h0]; simp
    exact is_const_of_deriv_eq_zero (fun z => q.derivative.derivative.differentiableAt)
      (fun z => by rw [q.derivative.derivative.deriv]; exact hq3 z) y a
  set r : Polynomial ℝ := q - C (q.eval a) - C (q.derivative.eval a) * (X - C a) -
      C (q.derivative.derivative.eval a / 2) * (X - C a) ^ 2
  have hr0 : r.eval a = 0 := by simp [r]
  have hr1 : r.derivative = q.derivative - C (q.derivative.eval a) -
      C (q.derivative.derivative.eval a) * (X - C a) := by
    dsimp only [r]
    simp only [derivative_sub, derivative_C, derivative_C_mul, derivative_X, derivative_pow,
      sub_zero, mul_one, Nat.cast_ofNat]
    ext n; simp [coeff_C_mul]; ring
  have hrp0 : r.derivative.eval a = 0 := by rw [hr1]; simp
  have hrpp : ∀ y, r.derivative.derivative.eval y = 0 := by
    intro y
    have hr2 : r.derivative.derivative = q.derivative.derivative - C (q.derivative.derivative.eval a) := by
      rw [hr1]; simp only [derivative_sub, derivative_C, derivative_C_mul, derivative_X, sub_zero, mul_one]
    rw [hr2, eval_sub, eval_C, hconst y, sub_self]
  have hrp : ∀ y, r.derivative.eval y = 0 := by
    intro y
    have hc := is_const_of_deriv_eq_zero (fun z => r.derivative.differentiableAt)
      (fun z => by rw [r.derivative.deriv]; exact hrpp z) y a
    linarith [hc, hrp0]
  have hrx : r.eval x = 0 := by
    have hc := is_const_of_deriv_eq_zero (fun z => r.differentiableAt)
      (fun z => by rw [r.deriv]; exact hrp z) x a
    linarith [hc, hr0]
  have hqeq : q.eval x = q.eval a + q.derivative.eval a * (x - a) +
      (q.derivative.derivative.eval a / 2) * (x - a) ^ 2 := by
    simp only [r, eval_sub, eval_mul, eval_pow, eval_C, eval_X] at hrx; linarith
  have hqa : q.eval a = s * (derivative^[k] p).eval a := by simp [q]
  have hqx : q.eval x = s * (derivative^[k] p).eval x := by simp [q]
  rw [← hqx, hqeq]
  have hid : 2 * q.derivative.derivative.eval a *
      (q.eval a + q.derivative.eval a * (x - a) + (q.derivative.derivative.eval a / 2) * (x - a) ^ 2) =
      (q.derivative.derivative.eval a * (x - a) + q.derivative.eval a) ^ 2 +
      (2 * q.eval a * q.derivative.derivative.eval a - (q.derivative.eval a) ^ 2) := by ring
  rw [← hqa] at hdisc; rw [← hqd] at hdisc; rw [← hqdd] at hfpp hdisc
  nlinarith [sq_nonneg (q.derivative.derivative.eval a * (x - a) + q.derivative.eval a)]


/-! ### Part 0-B: Shared Chalkboard Algebra, Unexpanded `PExpr` Builders, and Unified `OPP`/`NEG`/`POS` Peels -/

private lemma PExpr.nonneg_of_pnonneg {e : PExpr} {a b : ℝ}
    (h : PNonneg e.toPoly 0 1 a b) {x : ℝ} (ha : a ≤ x) (hb : x ≤ b) : 0 ≤ e.eval x := by
  rw [e.eval_eq_toPoly_eval]
  simpa using h x ha hb


local syntax "jet_eval" "[" Lean.Parser.Tactic.simpLemma,* "]" ident : tactic
local macro_rules
  | `(tactic| jet_eval [$xs,*] $h) =>
    `(tactic| conv at $h =>
      arg 3
      norm_num [PExpr.toJet, PExpr.toJet_add, PExpr.toJet_sub, PExpr.toJet_mul, PExpr.toJet_neg, $xs,*,
        Jet9.sq_mk, Jet9.cube_mk, Jet9.pow4_mk, Jet9.mul_mk, Jet9.add_mk, Jet9.sub_mk,
        Jet9.neg_mk, Jet9.smul_mk, Jet9.const, Jet9.var])

local syntax "jet_get" : tactic
local macro_rules
  | `(tactic| jet_get) =>
    `(tactic| norm_num [Jet9.get_0_mk, Jet9.get_1_mk, Jet9.get_2_mk, Jet9.get_3_mk,
      Jet9.get_4_mk, Jet9.get_5_mk, Jet9.get_6_mk, Jet9.get_7_mk, Jet9.get_8_mk])

local syntax "deg_norm" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
local macro_rules
  | `(tactic| deg_norm) =>
    `(tactic| norm_num [PExpr.degBound, PExpr.degBound_add, PExpr.degBound_sub,
      PExpr.degBound_mul, PExpr.degBound_neg])
  | `(tactic| deg_norm [$xs,*]) =>
    `(tactic| norm_num [PExpr.degBound, PExpr.degBound_add, PExpr.degBound_sub,
      PExpr.degBound_mul, PExpr.degBound_neg, $xs,*])

/-- One-line concave quadratic nonnegativity on `[a, b]` when `c2 ≤ 0` and endpoints are `≥ 0`. -/
private lemma quad_concave_nonneg {c0 c1 c2 a b x : ℝ}
    (ha : a ≤ x) (hb : x ≤ b) (hc2 : c2 ≤ 0)
    (hfa : 0 ≤ c0 + c1 * a + c2 * a ^ 2) (hfb : 0 ≤ c0 + c1 * b + c2 * b ^ 2) :
    0 ≤ c0 + c1 * x + c2 * x ^ 2 := by
  rcases eq_or_lt_of_le (ha.trans hb) with heq | hlt
  · have hx : x = a := le_antisymm (hb.trans heq.symm.le) ha
    rwa [hx]
  · have hd : 0 < b - a := sub_pos.mpr hlt
    have hmul : (b - a) * (c0 + c1 * x + c2 * x ^ 2) =
        (b - x) * (c0 + c1 * a + c2 * a ^ 2) + (x - a) * (c0 + c1 * b + c2 * b ^ 2) +
        (-c2) * (b - a) * (x - a) * (b - x) := by ring
    have hmc2 : 0 ≤ -c2 := by linarith only [hc2]
    have hxa : 0 ≤ x - a := by linarith only [ha]
    have hbx : 0 ≤ b - x := by linarith only [hb]
    have hrhs : 0 ≤ (b - a) * (c0 + c1 * x + c2 * x ^ 2) := by rw [hmul]; positivity
    exact nonneg_of_mul_nonneg_right hrhs hd

/-- Single-peak quartic nonnegativity on `[v1, v2] ⊆ (-∞, 0]` when `a1 ≤ 0`, `a3 ≥ 0`, `a4 > 0`:
since `F'''(v) = 6 a3 - 24 a4 v ≥ 0` on `(-∞, 0]`, `F'` is convex with `F'(0) = a1 ≤ 0`,
so `F'` can cross `0` at most once from `+` to `-` on `[v1, v2]`, giving `F(v) ≥ min(F(v1), F(v2))`. -/
private lemma quartic_nonpos_single_peak {a0 a1 a2 a3 a4 v1 v2 v : ℝ}
    (ha1 : a1 ≤ 0) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (hv1 : v1 ≤ v) (hv2 : v ≤ v2) (hv20 : v2 ≤ 0)
    (hF1 : 0 ≤ a0 + a1 * v1 + a2 * v1 ^ 2 + a3 * v1 ^ 3 - a4 * v1 ^ 4)
    (hF2 : 0 ≤ a0 + a1 * v2 + a2 * v2 ^ 2 + a3 * v2 ^ 3 - a4 * v2 ^ 4) :
    0 ≤ a0 + a1 * v + a2 * v ^ 2 + a3 * v ^ 3 - a4 * v ^ 4 := by
  let f : ℝ → ℝ := fun z => a0 + a1 * z + a2 * z ^ 2 + a3 * z ^ 3 - a4 * z ^ 4
  let f' : ℝ → ℝ := fun z => a1 + 2 * a2 * z + 3 * a3 * z ^ 2 - 4 * a4 * z ^ 3
  let f'' : ℝ → ℝ := fun z => 2 * a2 + 6 * a3 * z - 12 * a4 * z ^ 2
  have hf_deriv : ∀ z, HasDerivAt f (f' z) z := fun z => by
    have h1 := ((hasDerivAt_const z a0).add ((hasDerivAt_id z).const_mul a1)).add
      ((hasDerivAt_pow 2 z).const_mul a2)
    have h2 := (h1.add ((hasDerivAt_pow 3 z).const_mul a3)).sub ((hasDerivAt_pow 4 z).const_mul a4)
    have hf_eq : ((((fun _ : ℝ => a0) + (fun y : ℝ => a1 * id y)) + (fun y : ℝ => a2 * y ^ 2)) +
        (fun y : ℝ => a3 * y ^ 3)) - (fun y : ℝ => a4 * y ^ 4) = f := by funext y; simp [f]
    have hfp_eq : 0 + a1 * 1 + a2 * ((2 : ℕ) * z ^ (2 - 1)) +
        a3 * ((3 : ℕ) * z ^ (3 - 1)) - a4 * ((4 : ℕ) * z ^ (4 - 1)) = f' z := by
      dsimp [f']; norm_num; ring
    rw [hf_eq, hfp_eq] at h2; exact h2
  have hfp_deriv : ∀ z, HasDerivAt f' (f'' z) z := fun z => by
    have h1 := ((hasDerivAt_const z a1).add ((hasDerivAt_id z).const_mul (2 * a2))).add
      ((hasDerivAt_pow 2 z).const_mul (3 * a3))
    have h2 := h1.sub ((hasDerivAt_pow 3 z).const_mul (4 * a4))
    have hf_eq : (((fun _ : ℝ => a1) + (fun y : ℝ => 2 * a2 * id y)) +
        (fun y : ℝ => 3 * a3 * y ^ 2)) - (fun y : ℝ => 4 * a4 * y ^ 3) = f' := by
      funext y; simp [f']
    have hfp_eq : 0 + 2 * a2 * 1 + 3 * a3 * ((2 : ℕ) * z ^ (2 - 1)) -
        4 * a4 * ((3 : ℕ) * z ^ (3 - 1)) = f'' z := by
      dsimp [f'']; norm_num; ring
    rw [hf_eq, hfp_eq] at h2; exact h2
  have hf''_mono : ∀ {x y : ℝ}, x ≤ y → y ≤ 0 → f'' x ≤ f'' y := fun {x y} hxy hy0 => by
    have hid : f'' y - f'' x = (y - x) * (6 * a3 + 12 * a4 * (-(x + y))) := by dsimp [f'']; ring
    have h1 : 0 ≤ y - x := by linarith
    have h2 : 0 ≤ -(x + y) := by linarith
    have h3 : 0 ≤ f'' y - f'' x := by rw [hid]; positivity
    linarith
  have hfp_convex_nonpos : ∀ {z0 z : ℝ}, z0 ≤ z → z ≤ 0 → f' z0 ≤ 0 → f' z ≤ 0 := by
    intro z0 z hz0 hz0' hfz0
    rcases eq_or_lt_of_le (hz0.trans hz0') with heq | hlt
    · have : z = z0 := le_antisymm (hz0'.trans heq.symm.le) hz0
      rwa [this]
    · by_contra hpos; push Not at hpos
      have hne0 : z < 0 := by
        rcases eq_or_lt_of_le hz0' with rfl | hlt'
        · have : f' 0 = a1 := by dsimp [f']; ring
          linarith
        · exact hlt'
      have hne1 : z0 < z := by
        rcases eq_or_lt_of_le hz0 with rfl | hlt'
        · linarith
        · exact hlt'
      obtain ⟨c1, hc1, hslope1⟩ := exists_hasDerivAt_eq_slope f' f'' hne1
        (fun y _ => (hfp_deriv y).continuousAt.continuousWithinAt)
        (fun y _ => hfp_deriv y)
      obtain ⟨c2, hc2, hslope2⟩ := exists_hasDerivAt_eq_slope f' f'' hne0
        (fun y _ => (hfp_deriv y).continuousAt.continuousWithinAt)
        (fun y _ => hfp_deriv y)
      have h1 : 0 < f'' c1 := by
        rw [hslope1]; exact div_pos (by linarith) (sub_pos.mpr hne1)
      have h2 : f'' c2 < 0 := by
        rw [hslope2]
        have hf0 : f' 0 = a1 := by dsimp [f']; ring
        exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hne0)
      have h12 : f'' c1 ≤ f'' c2 := hf''_mono (hc1.2.le.trans hc2.1.le) hc2.2.le
      linarith
  rcases lt_or_ge 0 (f' v) with hfv | hfv
  · have hfp_all : ∀ z ∈ Icc v1 v, 0 ≤ f' z := fun z hz => by
      by_contra hneg; push Not at hneg
      have := hfp_convex_nonpos hz.2 (hv2.trans hv20) hneg.le
      linarith
    exact nonneg_of_deriv_nonneg (fun z _ => hf_deriv z) hfp_all hF1 v ⟨hv1, le_rfl⟩
  · have hfp_all : ∀ z ∈ Icc v v2, f' z ≤ 0 := fun z hz =>
      hfp_convex_nonpos hz.1 (hz.2.trans hv20) hfv
    exact nonneg_of_deriv_nonpos (fun z _ => hf_deriv z) hfp_all hF2 v ⟨le_rfl, hv2⟩

/-! ### Part I: `q₅` Leaf-Parabola Nesting, 15-Line Lemma A (`r = 7/2`), Leaf Shift & Hull Edges (`d ≥ 5`) -/

/-- Uniform-in-`d` staircase decay rate `c₅(d) = 32/5 - 7/d` (`c₅(5) = 5` exactly). -/
noncomputable def rgC5 (d : ℕ) : ℝ := (32 / 5 : ℝ) - 7 / (d : ℝ)

/-- Uniform-in-`d` shifted-RG linear weight `λ₅(d) = c₅(d) (d - 2) / (3 d) + 1/4`. -/
noncomputable def rgLam5 (d : ℕ) : ℝ := rgC5 d * ((d : ℝ) - 2) / (3 * (d : ℝ)) + 1 / 4

/-- Shifted-RG auxiliary potential `Φ₅(n) = (√d + 1)((63/10) M₂ - 2 √d t M₃ + d M₄) + λ₅(d) d M₂`. -/
noncomputable def rgPhi5 (d : ℕ) (p q : ℝ) (n : ℕ) : ℝ :=
  (Real.sqrt d + 1) * ((63 / 10 : ℝ) * edgeM2 d p q n -
    2 * Real.sqrt d * statT p q * edgeM3 d p q n + (d : ℝ) * edgeM4 d p q n) +
    rgLam5 d * (d : ℝ) * edgeM2 d p q n

/-- Shifted-RG Lyapunov functional `log Ψ₅(n) = log M₂(n) + Φ₅(n)`. -/
noncomputable def rgLogPsi5 (d : ℕ) (p q : ℝ) (n : ℕ) : ℝ :=
  Real.log (edgeM2 d p q n) + rgPhi5 d p q n

/-- Exponential-split staircase sum `P₅(d, s) = ∑_{k=0}^{d-2} (k + 1) (1 - c₅(d) s / d)^{d - 2 - k}`. -/
noncomputable def rgP5 (d : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (d - 1),
    ((k + 1 : ℕ) : ℝ) * (1 - rgC5 d * s / (d : ℝ)) ^ (d - 2 - k)

lemma rgC5_bounds {d : ℕ} (hd : 5 ≤ d) : (5 : ℝ) ≤ rgC5 d ∧ rgC5 d ≤ 32 / 5 := by
  have hd5 : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 7 / (d : ℝ) ≤ 7 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd5
  have h2 : 0 ≤ 7 / (d : ℝ) := by positivity
  unfold rgC5; exact ⟨by linarith, by linarith⟩

lemma rgC5_le_d {d : ℕ} (hd : 5 ≤ d) : rgC5 d ≤ (d : ℝ) := by
  have hd5 : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  unfold rgC5
  have hid : (d : ℝ) - ((32 / 5 : ℝ) - 7 / (d : ℝ)) =
      ((d : ℝ) - 5) * ((d : ℝ) - 7 / 5) / (d : ℝ) := by field_simp [hd_ne]; ring
  have hnn : 0 ≤ ((d : ℝ) - 5) * ((d : ℝ) - 7 / 5) / (d : ℝ) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) hd_pos.le
  linarith only [hid, hnn]

lemma rgLam5_nonneg {d : ℕ} (hd : 5 ≤ d) : 0 ≤ rgLam5 d := by
  have hc := (rgC5_bounds hd).1
  have hd5 : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 0 ≤ (d : ℝ) - 2 := by linarith
  unfold rgLam5; positivity

lemma rgPhi5_nonneg {d : ℕ} (hd : 5 ≤ d) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) (hsliver : p ^ 2 - 4 * p * q + q ^ 2 ≤ 0) (n : ℕ) :
    0 ≤ rgPhi5 d p q n := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hsd_sq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd_pos.le
  have hM2 := edgeM2_nonneg (d := d) hp0 hq0 hpq n
  have hM4 := edgeM4_nonneg (d := d) hp0 hq0 hpq n
  have hCS := edgeM3_sq_le_M2_mul_M4 (d := d) hp0 hq0 hpq n
  have ht2 := statT_sq_le_two hp0 hq0 hsliver
  have hlam := rgLam5_nonneg hd
  set M2 := edgeM2 d p q n; set M3 := edgeM3 d p q n; set M4 := edgeM4 d p q n
  set t := statT p q
  have hcore : 0 ≤ (63 / 10 : ℝ) * M2 - 2 * Real.sqrt d * t * M3 + (d : ℝ) * M4 := by
    rcases eq_or_lt_of_le hM4 with hM4_0 | hM4_pos
    · have hM3_0 : M3 = 0 := by
        have : M3 ^ 2 ≤ 0 := by rw [← hM4_0, mul_zero] at hCS; exact hCS
        exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg M3))
      rw [← hM4_0, hM3_0]; nlinarith
    · have hmul : 0 ≤ M4 * ((63 / 10 : ℝ) * M2 - 2 * Real.sqrt d * t * M3 + (d : ℝ) * M4) := by
        have hid : M4 * ((63 / 10 : ℝ) * M2 - 2 * Real.sqrt d * t * M3 + (d : ℝ) * M4) =
            (Real.sqrt d * M4 - t * M3) ^ 2 + (63 / 10 : ℝ) * M2 * M4 - t ^ 2 * M3 ^ 2 := by
          linear_combination M4 ^ 2 * hsd_sq.symm
        have htM3 : t ^ 2 * M3 ^ 2 ≤ 2 * M2 * M4 := by
          have h1 : t ^ 2 * M3 ^ 2 ≤ 2 * M3 ^ 2 := mul_le_mul_of_nonneg_right ht2 (sq_nonneg M3)
          nlinarith
        nlinarith [hid, sq_nonneg (Real.sqrt d * M4 - t * M3), mul_nonneg hM2 hM4]
      by_contra hlt; push Not at hlt
      nlinarith
  have hsd_nn : 0 ≤ Real.sqrt d + 1 := by positivity
  have h1 : 0 ≤ (Real.sqrt d + 1) * ((63 / 10 : ℝ) * M2 - 2 * Real.sqrt d * t * M3 + (d : ℝ) * M4) :=
    mul_nonneg hsd_nn hcore
  have h2 : 0 ≤ rgLam5 d * (d : ℝ) * M2 := by positivity
  unfold rgPhi5; linarith

/-- **Exact All-`d ≥ 5` Leaf-Parabola Nesting (`q₅` from `q_d`):**
For every `d ≥ 5`, `t ≥ 0`, `0 ≤ 1/d + (t/√d) x - x² → 0 ≤ 1/5 + (t/√5) x - x²`. -/
lemma q5_of_qd {d t x : ℝ} (hd : 5 ≤ d) (ht0 : 0 ≤ t)
    (hx : 0 ≤ 1 / d + t / Real.sqrt d * x - x ^ 2) :
    0 ≤ 1 / 5 + t / Real.sqrt 5 * x - x ^ 2 := by
  have hd_pos : 0 < d := by linarith
  have h5_pos : (0 : ℝ) < 5 := by norm_num
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr h5_pos
  have hsd_ge : Real.sqrt 5 ≤ Real.sqrt d := Real.sqrt_le_sqrt hd
  have hsd_pos : 0 < Real.sqrt d := lt_of_lt_of_le hs5_pos hsd_ge
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt h5_pos.le
  have hsd_sq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd_pos.le
  rcases le_or_gt 0 x with hx0 | hx0
  · have h1 : 1 / d ≤ 1 / 5 := one_div_le_one_div_of_le h5_pos hd
    have h2 : t / Real.sqrt d ≤ t / Real.sqrt 5 := div_le_div_of_nonneg_left ht0 hs5_pos hsd_ge
    have h3 : t / Real.sqrt d * x ≤ t / Real.sqrt 5 * x := mul_le_mul_of_nonneg_right h2 hx0
    linarith
  · have hratio_ge : 1 ≤ Real.sqrt d / Real.sqrt 5 := (one_le_div hs5_pos).mpr hsd_ge
    have hid : 1 / 5 + t / Real.sqrt 5 * x - x ^ 2 =
        (Real.sqrt d / Real.sqrt 5) * (1 / d + t / Real.sqrt d * x - x ^ 2) +
          (1 / 5 - 1 / (Real.sqrt 5 * Real.sqrt d)) +
          (Real.sqrt d / Real.sqrt 5 - 1) * x ^ 2 := by
      have hne5 : Real.sqrt 5 ≠ 0 := ne_of_gt hs5_pos
      have hned : Real.sqrt d ≠ 0 := ne_of_gt hsd_pos
      have hd_ne : d ≠ 0 := ne_of_gt hd_pos
      field_simp [hne5, hned, hd_ne]; nlinarith [hs5_sq, hsd_sq]
    rw [hid]
    have hterm1 : 0 ≤ (Real.sqrt d / Real.sqrt 5) * (1 / d + t / Real.sqrt d * x - x ^ 2) :=
      mul_nonneg (by positivity) hx
    have hterm2 : 0 ≤ 1 / 5 - 1 / (Real.sqrt 5 * Real.sqrt d) := by
      have hmul : 5 ≤ Real.sqrt 5 * Real.sqrt d := by nlinarith [hs5_sq, hsd_ge, hs5_pos]
      have hinv := one_div_le_one_div_of_le h5_pos hmul
      linarith
    have hterm3 : 0 ≤ (Real.sqrt d / Real.sqrt 5 - 1) * x ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg x)
    linarith

/-- Exact `s₀`-box bounds for `q₅`: `-s₀/√5 ≤ y ≤ 1/(√5 s₀)`. -/
lemma q5_bounds_s0 {t y : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hy : 0 ≤ 1 / 5 + t / Real.sqrt 5 * y - y ^ 2) :
    -asymS0 t / Real.sqrt 5 ≤ y ∧ y ≤ 1 / (Real.sqrt 5 * asymS0 t) := by
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hy' : 0 ≤ 1 + t * (Real.sqrt 5 * y) - (Real.sqrt 5 * y) ^ 2 := by
    have hid : 1 + t * (Real.sqrt 5 * y) - (Real.sqrt 5 * y) ^ 2 =
        5 * (1 / 5 + t / Real.sqrt 5 * y - y ^ 2) := by
      have hne : Real.sqrt 5 ≠ 0 := ne_of_gt hs5_pos
      have hdiv : (5 : ℝ) / Real.sqrt 5 = Real.sqrt 5 := by
        rw [div_eq_iff hne]; linarith [hs5_sq]
      calc 1 + t * (Real.sqrt 5 * y) - (Real.sqrt 5 * y) ^ 2
          = 1 + Real.sqrt 5 * t * y - Real.sqrt 5 ^ 2 * y ^ 2 := by ring
        _ = 1 + (5 / Real.sqrt 5) * t * y - 5 * y ^ 2 := by rw [hdiv, hs5_sq]
        _ = 5 * (1 / 5 + t / Real.sqrt 5 * y - y ^ 2) := by ring
    linarith
  have ⟨hlo, hhi⟩ := q1_bounds_s0 ht0 ht2 hy'
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hs5_pos]; linarith
  · rw [le_div_iff₀ (mul_pos hs5_pos (asymS0_props ht0 ht2).2.2.1)]
    have ⟨_, _, hs0_pos, _, _⟩ := asymS0_props ht0 ht2
    have h1 := mul_le_mul_of_nonneg_right hhi hs0_pos.le
    have hsimp : 1 / asymS0 t * asymS0 t = 1 := by field_simp [ne_of_gt hs0_pos]
    linarith [h1, hsimp, show y * (Real.sqrt 5 * asymS0 t) = Real.sqrt 5 * y * asymS0 t by ring]

/-- **Lemma A (`d ≥ 5`, 15-Line Algebraic Hölder-Conjugate Inequality (I) for `r = 7/2`):**
`Q₂(t, x, y) + 2 t (x + y) - (9/7) x² - (9/2) y² ≤ 0` on `q₁ × q₅`. -/
lemma holder_conjugate_ineq_I_q1_q5 {t x y : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 1 + t * x - x ^ 2) (hy5 : 0 ≤ 1 / 5 + t / Real.sqrt 5 * y - y ^ 2) :
    kernQ2 t x y + 2 * t * (x + y) - (9 / 7 : ℝ) * x ^ 2 - (9 / 2 : ℝ) * y ^ 2 ≤ 0 := by
  have hy : 0 ≤ 1 / 4 + (1 / 2 : ℝ) * t * y - y ^ 2 := q4_of_qd (by norm_num : (4 : ℝ) ≤ 5) ht0 hy5
  have ⟨h12xy, hD_half⟩ := mergeD_ge_half_q1_q4 ht0 ht2 hx hy
  have hD_pos : 0 < 1 + x * y := by linarith
  have hD_ne : 1 + x * y ≠ 0 := ne_of_gt hD_pos
  unfold kernQ2
  rw [show (t ^ 2 - 2 * t * x - 2 * t * y + x ^ 2 + y ^ 2 - 2) / (1 + x * y) +
      2 * t * (x + y) - (9 / 7 : ℝ) * x ^ 2 - (9 / 2 : ℝ) * y ^ 2 =
      -((14 * (((9 / 7 : ℝ) * x ^ 2 + (9 / 2 : ℝ) * y ^ 2 - 2 * t * (x + y)) * (1 + x * y) -
        (t ^ 2 - 2 * t * x - 2 * t * y + x ^ 2 + y ^ 2 - 2))) / (14 * (1 + x * y))) by
    field_simp [hD_ne]; ring]
  rw [neg_nonpos]
  refine div_nonneg ?_ (by positivity)
  rcases le_or_gt 0 (x * y) with hxy | hxy
  · have hid : 14 * (((9 / 7 : ℝ) * x ^ 2 + (9 / 2 : ℝ) * y ^ 2 - 2 * t * (x + y)) *
          (1 + x * y) - (t ^ 2 - 2 * t * x - 2 * t * y + x ^ 2 + y ^ 2 - 2)) =
        14 * (2 - t ^ 2) * (1 + x * y) + (1 + x * y) * (2 * x - 7 * y) ^ 2 +
          14 * (x * y) * (t - x - y) ^ 2 := by ring
    rw [hid]
    have h1 : 0 ≤ 14 * (2 - t ^ 2) * (1 + x * y) := by nlinarith
    have h2 : 0 ≤ (1 + x * y) * (2 * x - 7 * y) ^ 2 := mul_nonneg hD_pos.le (sq_nonneg _)
    have h3 : 0 ≤ 14 * (x * y) * (t - x - y) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  · have hid : 14 * (((9 / 7 : ℝ) * x ^ 2 + (9 / 2 : ℝ) * y ^ 2 - 2 * t * (x + y)) *
          (1 + x * y) - (t ^ 2 - 2 * t * x - 2 * t * y + x ^ 2 + y ^ 2 - 2)) =
        14 * (1 + 2 * x * y) * (2 - t ^ 2) + (1 + x * y) * (2 * x + 7 * y) ^ 2 +
          (-14 * (x * y)) * ((1 + t * x - x ^ 2) + (1 / 4 + (1 / 2 : ℝ) * t * y - y ^ 2) +
            (19 / 4 - 2 * t ^ 2 + (t + 2 * y) * x + (3 / 2 : ℝ) * (t * y))) := by ring
    rw [hid]
    have h1 : 0 ≤ 14 * (1 + 2 * x * y) * (2 - t ^ 2) := by nlinarith
    have h2 : 0 ≤ (1 + x * y) * (2 * x + 7 * y) ^ 2 := mul_nonneg hD_pos.le (sq_nonneg _)
    have hcore : 0 ≤ 19 / 4 - 2 * t ^ 2 + (t + 2 * y) * x + (3 / 2 : ℝ) * (t * y) := by
      have ⟨hx_lo, hx_hi, _⟩ := q1_linear_env ht0 ht2 hx
      have hy_2 : 0 ≤ 1 + t * (2 * y) - (2 * y) ^ 2 := by linarith only [hy]
      have ⟨_, hy2_hi, hty2_lo⟩ := q1_linear_env ht0 ht2 hy_2
      have ht_ub : t ≤ 17 / 12 := by nlinarith only [ht0, ht2]
      rcases le_or_gt 0 x with hx0 | hx0
      · have hy0 : y < 0 := by nlinarith only [hxy, hx0]
        have hty_lo : -(3 / 8 : ℝ) ≤ t * y := by
          have := hty2_lo (by linarith only [hy0]); linarith only [this]
        rcases le_or_gt 0 (t + 2 * y) with ht2y | ht2y
        · have hm : 0 ≤ (t + 2 * y) * x := mul_nonneg ht2y hx0
          linarith only [ht2, hm, hty_lo]
        · have hm : (t + 2 * y) * (1 + (2 / 3 : ℝ) * t) ≤ (t + 2 * y) * x :=
            mul_le_mul_of_nonpos_left hx_hi ht2y.le
          have hy_ge : -(1 / 2 : ℝ) ≤ y := by
            have h1 := (q4_bounds_s0 ht0 ht2 hy).1
            have h2 := (asymS0_props ht0 ht2).2.1
            linarith only [h1, h2]
          have hrew : 19 / 4 - 2 * t ^ 2 + (t + 2 * y) * (1 + (2 / 3 : ℝ) * t) +
              (3 / 2 : ℝ) * (t * y) =
              19 / 4 + t - (4 / 3 : ℝ) * t ^ 2 + (2 + (17 / 6 : ℝ) * t) * y := by ring
          have hy_m : (2 + (17 / 6 : ℝ) * t) * (-(1 / 2 : ℝ)) ≤ (2 + (17 / 6 : ℝ) * t) * y :=
            mul_le_mul_of_nonneg_left hy_ge (by linarith only [ht0])
          linarith only [hm, hrew, hy_m, ht2, ht_ub]
      · have hy0 : 0 ≤ y := by nlinarith only [hxy, hx0]
        have hm : (t + 2 * y) * (t / 3 - 1) ≤ (t + 2 * y) * x :=
          mul_le_mul_of_nonneg_left hx_lo (by linarith only [ht0, hy0])
        have hrew : 19 / 4 - 2 * t ^ 2 + (t + 2 * y) * (t / 3 - 1) + (3 / 2 : ℝ) * (t * y) =
            (19 / 4 - t - (5 / 3 : ℝ) * t ^ 2) + ((13 / 6 : ℝ) * t - 2) * y := by ring
        rcases le_or_gt 0 ((13 / 6 : ℝ) * t - 2) with hslope | hslope
        · have hmy : 0 ≤ ((13 / 6 : ℝ) * t - 2) * y := mul_nonneg hslope hy0
          linarith only [hm, hrew, hmy, ht2, ht_ub]
        · have hy_ub : y ≤ 1 / 2 + (1 / 3 : ℝ) * t := by linarith only [hy2_hi]
          have hmy : ((13 / 6 : ℝ) * t - 2) * (1 / 2 + (1 / 3 : ℝ) * t) ≤
              ((13 / 6 : ℝ) * t - 2) * y := mul_le_mul_of_nonpos_left hy_ub hslope.le
          have hpoly : (19 / 4 - t - (5 / 3 : ℝ) * t ^ 2) +
              ((13 / 6 : ℝ) * t - 2) * (1 / 2 + (1 / 3 : ℝ) * t) =
              15 / 4 - (7 / 12 : ℝ) * t - (17 / 18 : ℝ) * t ^ 2 := by ring
          linarith only [hm, hrew, hmy, hpoly, ht2, ht_ub]
    have h3 : 0 ≤ (-14 * (x * y)) * ((1 + t * x - x ^ 2) + (1 / 4 + (1 / 2 : ℝ) * t * y - y ^ 2) +
        (19 / 4 - 2 * t ^ 2 + (t + 2 * y) * x + (3 / 2 : ℝ) * (t * y))) :=
      mul_nonneg (by linarith only [hxy]) (by linarith only [hx, hy, hcore])
    linarith only [h1, h2, h3]

/-- Integrated Lemma A at ladder step `k` (`r = 7/2`, `d ≥ 5`). -/
private lemma ladder_holder_ineq_step_d5 {d : ℕ} (hd : 5 ≤ d) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) (hKS : (d : ℝ) * (1 - p - q) ^ 2 = 1) (hqp : q ≤ p)
    (hsliver : p ^ 2 - 4 * p * q + q ^ 2 ≤ 0) (n k : ℕ) :
    ladderD d p q n k 2 +
      2 * statT p q * (ladderMk d p q n k 3 * edgeM2 d p q n +
        ladderMk d p q n k 2 * edgeM3 d p q n) -
      (9 / 7 : ℝ) * ladderMk d p q n k 4 * edgeM2 d p q n -
      (9 / 2 : ℝ) * ladderMk d p q n k 2 * edgeM4 d p q n ≤ 0 := by
  have hd_pos : 0 < d := by omega
  have ht0 := statT_nonneg hp0 hq0 hqp
  have ht2 := statT_sq_le_two hp0 hq0 hsliver
  have hD2 := ladderD_eq_sum_k2 (d := d) hp0 hq0 hpq n k
  have hsum : ∑ a : LadderState d n k, ∑ b : DTree d n,
      ladderMu d p q n k a * edgeMu d p q n b *
        (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 *
          (kernQ2 (statT p q) (ladderX d p q n k a) (edgeX d p q n b) +
            2 * statT p q * (ladderX d p q n k a + edgeX d p q n b) -
            (9 / 7 : ℝ) * ladderX d p q n k a ^ 2 -
            (9 / 2 : ℝ) * edgeX d p q n b ^ 2)) ≤ 0 := by
    refine Finset.sum_nonpos fun a _ => Finset.sum_nonpos fun b _ => ?_
    have hμ : 0 ≤ ladderMu d p q n k a * edgeMu d p q n b :=
      mul_nonneg (ladderMu_pos (d := d) hp0 hq0 hpq n k a).le (edgeMu_pos (d := d) hp0 hq0 hpq n b).le
    have hxy : 0 ≤ ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 := by positivity
    have hx := ladderX_support_q1 (by omega) hp0 hq0 hpq hKS hqp hsliver n k a
    have hy := q5_of_qd (by exact_mod_cast hd) ht0 (edgeX_support_nonneg hd_pos hp0 hq0 hpq hKS n b)
    exact mul_nonpos_of_nonneg_of_nonpos hμ
      (mul_nonpos_of_nonneg_of_nonpos hxy (holder_conjugate_ineq_I_q1_q5 ht0 ht2 hx hy))
  have hid : ∑ a : LadderState d n k, ∑ b : DTree d n,
      ladderMu d p q n k a * edgeMu d p q n b *
        (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 *
          (kernQ2 (statT p q) (ladderX d p q n k a) (edgeX d p q n b) +
            2 * statT p q * (ladderX d p q n k a + edgeX d p q n b) -
            (9 / 7 : ℝ) * ladderX d p q n k a ^ 2 -
            (9 / 2 : ℝ) * edgeX d p q n b ^ 2)) =
      ladderD d p q n k 2 +
        2 * statT p q * (ladderMk d p q n k 3 * edgeM2 d p q n +
          ladderMk d p q n k 2 * edgeM3 d p q n) -
        (9 / 7 : ℝ) * ladderMk d p q n k 4 * edgeM2 d p q n -
        (9 / 2 : ℝ) * ladderMk d p q n k 2 * edgeM4 d p q n := by
    have hsplit : ∀ a b,
        ladderMu d p q n k a * edgeMu d p q n b *
          (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 *
            (kernQ2 (statT p q) (ladderX d p q n k a) (edgeX d p q n b) +
              2 * statT p q * (ladderX d p q n k a + edgeX d p q n b) -
              (9 / 7 : ℝ) * ladderX d p q n k a ^ 2 -
              (9 / 2 : ℝ) * edgeX d p q n b ^ 2)) =
        ladderMu d p q n k a * edgeMu d p q n b *
          (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 *
            kernQ2 (statT p q) (ladderX d p q n k a) (edgeX d p q n b)) +
        (2 * statT p q) * ((ladderMu d p q n k a * ladderX d p q n k a ^ 3) *
          (edgeMu d p q n b * edgeX d p q n b ^ 2)) +
        (2 * statT p q) * ((ladderMu d p q n k a * ladderX d p q n k a ^ 2) *
          (edgeMu d p q n b * edgeX d p q n b ^ 3)) -
        (9 / 7 : ℝ) * ((ladderMu d p q n k a * ladderX d p q n k a ^ 4) *
          (edgeMu d p q n b * edgeX d p q n b ^ 2)) -
        (9 / 2 : ℝ) * ((ladderMu d p q n k a * ladderX d p q n k a ^ 2) *
          (edgeMu d p q n b * edgeX d p q n b ^ 4)) := fun a b => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← hD2]
    unfold ladderMk edgeM2 edgeM3 edgeM4 edgePhiX; ring
  linarith only [hsum, hid]

/-- **Leaf-Shift `θ_leaf = ((9/2) M₄ - 2 t M₃)/M₂` Exact Bounds (`d ≥ 5`):**
`-4/9 ≤ θ_leaf` and `c₅(d) + θ_leaf ≤ 13/2` (1-line square completion `45 < 47` for `d ≥ 6`). -/
private lemma leaf_shift_bounds_d5 {d : ℕ} (hd : 5 ≤ d) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) (hKS : (d : ℝ) * (1 - p - q) ^ 2 = 1) (hqp : q ≤ p)
    (hsliver : p ^ 2 - 4 * p * q + q ^ 2 ≤ 0) (n : ℕ) (hM2_pos : 0 < edgeM2 d p q n) :
    let θ_leaf := ((9 / 2 : ℝ) * edgeM4 d p q n - 2 * statT p q * edgeM3 d p q n) / edgeM2 d p q n;
    -(4 / 9 : ℝ) ≤ θ_leaf ∧ rgC5 d + θ_leaf ≤ 13 / 2 := by
  intro θ_leaf
  have hd_pos : 0 < d := by omega
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_rpos
  have hsd_sq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd_rpos.le
  have ht0 := statT_nonneg hp0 hq0 hqp
  have ht2 := statT_sq_le_two hp0 hq0 hsliver
  set t := statT p q
  have hpt_lo : ∀ b, -(4 / 9 : ℝ) * edgeX d p q n b ^ 2 ≤
      (9 / 2 : ℝ) * edgeX d p q n b ^ 4 - 2 * t * edgeX d p q n b ^ 3 := fun b => by
    set y := edgeX d p q n b
    have hid : (9 / 2 : ℝ) * y ^ 4 - 2 * t * y ^ 3 + (4 / 9 : ℝ) * y ^ 2 =
        (1 / 18 : ℝ) * y ^ 2 * ((9 * y - 2 * t) ^ 2 + 4 * (2 - t ^ 2)) := by ring
    have hnn : 0 ≤ (1 / 18 : ℝ) * y ^ 2 * ((9 * y - 2 * t) ^ 2 + 4 * (2 - t ^ 2)) := by
      have : 0 ≤ 2 - t ^ 2 := by linarith
      positivity
    linarith only [hid, hnn]
  have hsum_lo : -(4 / 9 : ℝ) * edgeM2 d p q n ≤
      (9 / 2 : ℝ) * edgeM4 d p q n - 2 * t * edgeM3 d p q n := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun b _ =>
      mul_le_mul_of_nonneg_left (hpt_lo b) (edgeMu_pos (d := d) hp0 hq0 hpq n b).le
    have hlhs : ∑ b : DTree d n, edgeMu d p q n b * (-(4 / 9 : ℝ) * edgeX d p q n b ^ 2) =
        -(4 / 9 : ℝ) * edgeM2 d p q n := by
      unfold edgeM2 edgePhiX; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    have hrhs : ∑ b : DTree d n, edgeMu d p q n b *
        ((9 / 2 : ℝ) * edgeX d p q n b ^ 4 - 2 * t * edgeX d p q n b ^ 3) =
        (9 / 2 : ℝ) * edgeM4 d p q n - 2 * t * edgeM3 d p q n := by
      unfold edgeM4 edgeM3 edgePhiX
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> (refine Finset.sum_congr rfl fun b _ => by ring)
    linarith only [h, hlhs, hrhs]
  have hθ_lo : -(4 / 9 : ℝ) ≤ θ_leaf := by
    dsimp [θ_leaf]; rw [le_div_iff₀ hM2_pos]; exact hsum_lo
  have hθ_hi : rgC5 d + θ_leaf ≤ 13 / 2 := by
    have hpt_hi : ∀ b, (9 / 2 : ℝ) * edgeX d p q n b ^ 4 - 2 * t * edgeX d p q n b ^ 3 ≤
        (13 / 2 - rgC5 d) * edgeX d p q n b ^ 2 := fun b => by
      set y := edgeX d p q n b
      have hy := edgeX_support_nonneg hd_pos hp0 hq0 hpq hKS n b
      have hy_ub : (9 / 2 : ℝ) * y ^ 2 - 2 * t * y ≤
          9 / (2 * (d : ℝ)) + ((9 / 2 : ℝ) / Real.sqrt d - 2) * (t * y) := by
        have h1 := mul_le_mul_of_nonneg_left hy (by norm_num : (0 : ℝ) ≤ 9 / 2)
        have hrew : (9 / 2 : ℝ) * (1 / (d : ℝ) + t / Real.sqrt d * y - y ^ 2) =
            (9 / (2 * (d : ℝ)) + ((9 / 2 : ℝ) / Real.sqrt d - 2) * (t * y)) -
              ((9 / 2 : ℝ) * y ^ 2 - 2 * t * y) := by ring
        linarith only [h1, hrew]
      have hy1 : 0 ≤ 1 + t * (Real.sqrt d * y) - (Real.sqrt d * y) ^ 2 := by
        have hid : 1 + t * (Real.sqrt d * y) - (Real.sqrt d * y) ^ 2 =
            (d : ℝ) * (1 / (d : ℝ) + t / Real.sqrt d * y - y ^ 2) := by
          have hne : Real.sqrt d ≠ 0 := ne_of_gt hsd_pos
          have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_rpos
          have hdiv : (d : ℝ) / Real.sqrt d = Real.sqrt d := by
            rw [div_eq_iff hne]; linarith [hsd_sq]
          calc 1 + t * (Real.sqrt d * y) - (Real.sqrt d * y) ^ 2
              = 1 + Real.sqrt d * t * y - Real.sqrt d ^ 2 * y ^ 2 := by ring
            _ = (d : ℝ) * (1 / (d : ℝ)) + ((d : ℝ) / Real.sqrt d) * t * y - (d : ℝ) * y ^ 2 := by
                rw [hdiv, hsd_sq]; field_simp [hd_ne]
            _ = (d : ℝ) * (1 / (d : ℝ) + t / Real.sqrt d * y - y ^ 2) := by ring
        rw [hid]; exact mul_nonneg hd_rpos.le hy
      have ⟨_, hhy1_hi, hty1_lo⟩ := q1_linear_env ht0 ht2 hy1
      have hbound : 9 / (2 * (d : ℝ)) + ((9 / 2 : ℝ) / Real.sqrt d - 2) * (t * y) ≤ 13 / 2 - rgC5 d := by
        by_cases hd5 : d = 5
        · subst hd5
          have hs5_lo : (38 / 17 : ℝ) ≤ Real.sqrt (5 : ℕ) := by
            calc (38 / 17 : ℝ) = Real.sqrt ((38 / 17 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
              _ ≤ Real.sqrt (5 : ℕ) := Real.sqrt_le_sqrt (by norm_num)
          have hcoef_nn : 0 ≤ (9 / 2 : ℝ) / Real.sqrt (5 : ℕ) - 2 := by
            rw [sub_nonneg, le_div_iff₀ hsd_pos]
            have : Real.sqrt (5 : ℕ) ≤ 9 / 4 := by
              calc Real.sqrt (5 : ℕ) ≤ Real.sqrt ((9 / 4 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
                _ = 9 / 4 := Real.sqrt_sq (by norm_num)
            linarith
          have hcoef_ub : (9 / 2 : ℝ) / Real.sqrt (5 : ℕ) - 2 ≤ 1 / 50 := by
            have h1 : (9 / 2 : ℝ) / Real.sqrt (5 : ℕ) ≤ (9 / 2 : ℝ) / (38 / 17 : ℝ) :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs5_lo
            linarith
          have hty_ub : t * y ≤ 3 / Real.sqrt (5 : ℕ) := by
            have ht_ub : t ≤ 17 / 12 := by nlinarith only [ht0, ht2]
            have hm := mul_le_mul_of_nonneg_left hhy1_hi ht0
            have hsy : t * (Real.sqrt (5 : ℕ) * y) ≤ 3 := by
              calc t * (Real.sqrt (5 : ℕ) * y) ≤ t * (1 + 2 / 3 * t) := hm
                _ = t + 2 / 3 * t ^ 2 := by ring
                _ ≤ 17 / 12 + 2 / 3 * 2 := by linarith only [ht_ub, ht2]
                _ ≤ 3 := by norm_num
            rw [le_div_iff₀ hsd_pos]
            have hassoc : t * y * Real.sqrt (5 : ℕ) = t * (Real.sqrt (5 : ℕ) * y) := by ring
            linarith only [hassoc, hsy]
          have hty_ub2 : t * y ≤ 3 / (38 / 17 : ℝ) :=
            hty_ub.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs5_lo)
          have hprod : ((9 / 2 : ℝ) / Real.sqrt (5 : ℕ) - 2) * (t * y) ≤ (1 / 50 : ℝ) * (3 / (38 / 17 : ℝ)) := by
            rcases le_or_gt 0 (t * y) with hty0 | hty0
            · exact mul_le_mul hcoef_ub hty_ub2 hty0 (by norm_num)
            · have : ((9 / 2 : ℝ) / Real.sqrt (5 : ℕ) - 2) * (t * y) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos hcoef_nn hty0.le
              linarith
          have hc5 : rgC5 5 = 5 := by unfold rgC5; norm_num
          rw [hc5]; norm_num at hprod ⊢; linarith
        · have hd6 : (6 : ℝ) ≤ d := by exact_mod_cast (show 6 ≤ d by omega)
          have hsd6 : (9 / 4 : ℝ) ≤ Real.sqrt d := by
            calc (9 / 4 : ℝ) = Real.sqrt ((9 / 4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
              _ ≤ Real.sqrt d := Real.sqrt_le_sqrt (by linarith)
          have hcoef_np : (9 / 2 : ℝ) / Real.sqrt d - 2 ≤ 0 := by
            rw [sub_nonpos, div_le_iff₀ hsd_pos]; linarith
          have hty_ge : -(3 / 4 : ℝ) / Real.sqrt d ≤ t * y := by
            rcases le_or_gt 0 y with hy0 | hy0
            · have : 0 ≤ t * y := mul_nonneg ht0 hy0
              have : -(3 / 4 : ℝ) / Real.sqrt d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hsd_pos.le
              linarith
            · have h1 := hty1_lo (by nlinarith only [hsd_pos, hy0])
              rw [div_le_iff₀ hsd_pos]; linarith only [h1]
          have hprod : ((9 / 2 : ℝ) / Real.sqrt d - 2) * (t * y) ≤
              (2 - (9 / 2 : ℝ) / Real.sqrt d) * ((3 / 4 : ℝ) / Real.sqrt d) := by
            have := mul_le_mul_of_nonpos_left hty_ge hcoef_np
            have hrew : ((9 / 2 : ℝ) / Real.sqrt d - 2) * (-(3 / 4 : ℝ) / Real.sqrt d) =
                (2 - (9 / 2 : ℝ) / Real.sqrt d) * ((3 / 4 : ℝ) / Real.sqrt d) := by ring
            linarith only [this, hrew]
          -- Complete the square in `r = 1 / √d`: `1/10 - (3/2) r + (47/8) r² = (47/8)(r - 6/47)² + 1/235 ≥ 0`!
          set r : ℝ := 1 / Real.sqrt d
          have hr2 : r ^ 2 = 1 / (d : ℝ) := by dsimp [r]; rw [div_pow, one_pow, hsd_sq]
          have hgap : (13 / 2 - rgC5 d) - (9 / (2 * (d : ℝ)) + (2 - (9 / 2 : ℝ) / Real.sqrt d) * ((3 / 4 : ℝ) / Real.sqrt d)) =
              (47 / 8 : ℝ) * (r - 6 / 47) ^ 2 + 1 / 235 := by
            unfold rgC5
            have h1 : (1 : ℝ) / (d : ℝ) = r ^ 2 := hr2.symm
            have h2 : (7 : ℝ) / (d : ℝ) = 7 * r ^ 2 := by rw [← h1]; ring
            have h3 : (9 : ℝ) / (2 * (d : ℝ)) = (9 / 2 : ℝ) * r ^ 2 := by rw [← h1]; ring
            have h4 : (9 / 2 : ℝ) / Real.sqrt d = (9 / 2 : ℝ) * r := by dsimp [r]; ring
            have h5 : (3 / 4 : ℝ) / Real.sqrt d = (3 / 4 : ℝ) * r := by dsimp [r]; ring
            rw [h2, h3, h4, h5]; ring
          have hnn : 0 ≤ (47 / 8 : ℝ) * (r - 6 / 47) ^ 2 + 1 / 235 := by positivity
          linarith only [hprod, hgap, hnn]
      have hmul := mul_le_mul_of_nonneg_right (hy_ub.trans hbound) (sq_nonneg y)
      linarith only [hmul]
    have hsum_hi := Finset.sum_le_sum (s := Finset.univ) fun b _ =>
      mul_le_mul_of_nonneg_left (hpt_hi b) (edgeMu_pos (d := d) hp0 hq0 hpq n b).le
    have hlhs : ∑ b : DTree d n, edgeMu d p q n b *
        ((9 / 2 : ℝ) * edgeX d p q n b ^ 4 - 2 * t * edgeX d p q n b ^ 3) =
        (9 / 2 : ℝ) * edgeM4 d p q n - 2 * t * edgeM3 d p q n := by
      unfold edgeM4 edgeM3 edgePhiX
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> (refine Finset.sum_congr rfl fun b _ => by ring)
    have hrhs : ∑ b : DTree d n, edgeMu d p q n b *
        ((13 / 2 - rgC5 d) * edgeX d p q n b ^ 2) =
        (13 / 2 - rgC5 d) * edgeM2 d p q n := by
      unfold edgeM2 edgePhiX; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    have hdiv : θ_leaf ≤ 13 / 2 - rgC5 d := by
      dsimp [θ_leaf]; rw [div_le_iff₀ hM2_pos]; linarith only [hsum_hi, hlhs, hrhs]
    linarith only [hdiv]
  exact ⟨hθ_lo, hθ_hi⟩

/-- **Hull Bottom-Edge Bounds (`d ≥ 5`):**
`botL` holds in 1 line; `botR` holds vacuously at `d = 5` (`u₀ < 1/2`), directly at `d = 6`,
and via the 1-line cubic sum-of-squares `29 r³ - 111 r² + 280 ≥ 0` for all `d ≥ 7`. -/
lemma hull_bottom_edge_d5 {d : ℕ} (hd : 5 ≤ d) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    let c := rgC5 d
    let lam := rgLam5 d
    let ares := (Real.sqrt d + 1) / (d : ℝ)
    let wA0 := ((1 + lam * s) / (c * s)) * (1 - (1 - c * s / (d : ℝ)) ^ (d - 2))
    let u0 := wA0 / (ares + wA0)
    (∀ u : ℝ, 0 ≤ u → 63 / 10 - (9 / 5 : ℝ) * u ≤ 63 / 10 + (c - 4 / 9 - 63 / 10) * u) ∧
    (1 / 2 ≤ u0 → 27 / 5 + (11 / 10 : ℝ) * (u0 - 1 / 2) ≤ 63 / 10 + (c - 4 / 9 - 63 / 10) * u0) := by
  intro c lam ares wA0 u0
  have hd5 : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hsd_sq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd_pos.le
  have ⟨hc_lo, hc_hi⟩ := rgC5_bounds hd
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hc_le_d : c ≤ (d : ℝ) := rgC5_le_d hd
  have hlam_nn : 0 ≤ lam := rgLam5_nonneg hd
  have hares_pos : 0 < ares := by dsimp [ares]; positivity
  have hbotL : ∀ u : ℝ, 0 ≤ u → 63 / 10 - (9 / 5 : ℝ) * u ≤ 63 / 10 + (c - 4 / 9 - 63 / 10) * u := by
    intro u hu0; nlinarith only [hc_lo, hu0]
  refine ⟨hbotL, ?_⟩
  intro hu0_half
  have hq0 : 0 ≤ 1 - c * s / (d : ℝ) := by
    have : c * s / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr (by nlinarith)
    linarith
  have hq1 : 1 - c * s / (d : ℝ) ≤ 1 := by
    have : 0 ≤ c * s / (d : ℝ) := by positivity
    linarith
  have hwA0_nn : 0 ≤ wA0 := by
    have hpow : (1 - c * s / (d : ℝ)) ^ (d - 2) ≤ 1 := pow_le_one₀ hq0 hq1
    dsimp [wA0]; exact mul_nonneg (by positivity) (by linarith)
  have hden_pos : 0 < ares + wA0 := by linarith
  -- Reduction: `botR` is equivalent to `(7 - d/180) * wA0 ≤ (29/20) * (√d + 1)`.
  suffices hkey : (7 - (d : ℝ) / 180) * wA0 ≤ (29 / 20 : ℝ) * (Real.sqrt d + 1) by
    have hdiv : (7 / (d : ℝ) - 1 / 180) * wA0 ≤ (29 / 20 : ℝ) * ares := by
      have hm := div_le_div_of_nonneg_right hkey hd_pos.le
      have hl : (7 - (d : ℝ) / 180) * wA0 / (d : ℝ) = (7 / (d : ℝ) - 1 / 180) * wA0 := by
        field_simp [hd_ne]
      have hr : (29 / 20 : ℝ) * (Real.sqrt d + 1) / (d : ℝ) = (29 / 20 : ℝ) * ares := by
        dsimp [ares]; field_simp [hd_ne]
      linarith only [hm, hl, hr]
    have hcoeff : 7 / (d : ℝ) - 1 / 180 = 63 / 10 + 4 / 9 + 11 / 10 - 29 / 20 - c := by
      dsimp [c, rgC5]; ring
    have hstep : (63 / 10 + 4 / 9 + 11 / 10 - c) * wA0 ≤ (29 / 20 : ℝ) * (ares + wA0) := by
      rw [hcoeff] at hdiv; linarith only [hdiv]
    have hu_ineq : (63 / 10 + 4 / 9 + 11 / 10 - c) * u0 ≤ 29 / 20 := by
      dsimp [u0]; rw [mul_div_assoc', div_le_iff₀ hden_pos]; linarith only [hstep]
    linarith only [hu_ineq]
  -- Now prove `hkey` in 3 short cases: `d = 5` (vacuous!), `d = 6`, and `d ≥ 7` (uniform cubic!).
  by_cases hd5eq : d = 5
  · subst hd5eq
    -- At `d = 5`, `wA0(s) ≤ 99/160 < 11/17 ≤ ares(5)`, contradicting `u0 ≥ 1/2`!
    exfalso
    have hc5 : c = 5 := by dsimp [c, rgC5]; norm_num
    have hlam5 : lam = 5 / 4 := by dsimp [lam, rgLam5, rgC5]; norm_num
    have hwA0_eq : wA0 = (12 + 3 * s - 11 * s ^ 2 + 5 * s ^ 3) / 20 := by
      dsimp [wA0]; rw [hc5, hlam5]; norm_num; field_simp [ne_of_gt hs0]; ring
    have hwA0_ub : wA0 ≤ 99 / 160 := by
      rw [hwA0_eq]
      have hs3 : s ^ 3 ≤ s ^ 2 := by nlinarith only [hs0, hs1]
      have hsq : 0 ≤ (s - 1 / 4) ^ 2 := sq_nonneg _
      nlinarith only [hs3, hsq]
    have hs5 : (38 / 17 : ℝ) ≤ Real.sqrt (5 : ℕ) := by
      calc (38 / 17 : ℝ) = Real.sqrt ((38 / 17 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (5 : ℕ) := Real.sqrt_le_sqrt (by norm_num)
    have hares_lb : (11 / 17 : ℝ) ≤ ares := by dsimp [ares]; norm_num at hs5 ⊢; linarith
    have hw_ge_a : ares ≤ wA0 := by
      dsimp [u0] at hu0_half; rw [le_div_iff₀ hden_pos] at hu0_half; linarith
    linarith only [hwA0_ub, hares_lb, hw_ge_a]
  · -- For all `d ≥ 6`, use `one_sub_pow_ge_pade` to bound `wA0 ≤ ((d-2)/d) * (1 + lam*s)/(1 + ((d-3)/2)*(c*s/d))`!
    have hpade := one_sub_pow_ge_pade (d - 2) (by omega)
      (by positivity : 0 ≤ c * s / (d : ℝ)) ((div_le_one hd_pos).mpr (by nlinarith))
    have hdm2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := Nat.cast_sub (by omega)
    rw [hdm2] at hpade
    have hden_p : 0 < 1 + (((d : ℝ) - 2 - 1) / 2) * (c * s / (d : ℝ)) := by
      have : (6 : ℝ) ≤ d := by exact_mod_cast (show 6 ≤ d by omega)
      have hsub : 0 ≤ (d : ℝ) - 2 - 1 := by linarith
      positivity
    have hwA0_le_rat : wA0 ≤ (((d : ℝ) - 2) / (d : ℝ)) *
        ((1 + lam * s) / (1 + (((d : ℝ) - 3) / 2) * (c * s / (d : ℝ)))) := by
      have h1 : 1 - (1 - c * s / (d : ℝ)) ^ (d - 2) ≤
          ((d : ℝ) - 2) * (c * s / (d : ℝ)) / (1 + (((d : ℝ) - 3) / 2) * (c * s / (d : ℝ))) := by
        have hsub : (d : ℝ) - 2 - 1 = (d : ℝ) - 3 := by ring
        rw [hsub] at hpade; linarith only [hpade]
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 + lam * s) / (c * s))
      have hrhs : (1 + lam * s) / (c * s) *
          (((d : ℝ) - 2) * (c * s / (d : ℝ)) / (1 + (((d : ℝ) - 3) / 2) * (c * s / (d : ℝ)))) =
          (((d : ℝ) - 2) / (d : ℝ)) *
            ((1 + lam * s) / (1 + (((d : ℝ) - 3) / 2) * (c * s / (d : ℝ)))) := by
        field_simp [ne_of_gt hc_pos, ne_of_gt hs0, hd_ne]
      dsimp [wA0]; linarith only [hm, hrhs]
    by_cases hd6eq : d = 6
    · subst hd6eq
      have hc6 : c = 157 / 30 := by dsimp [c, rgC5]; norm_num
      have hlam6 : lam = 763 / 540 := by dsimp [lam, rgLam5, rgC5]; norm_num
      have hrat_ub : (1 + lam * s) / (1 + (((6 : ℕ) - 3 : ℝ) / 2) * (c * s / (6 : ℕ))) ≤ 21 / 20 := by
        rw [hc6, hlam6, div_le_iff₀ (by norm_num; positivity)]
        norm_num; nlinarith only [hs0, hs1]
      have hwA0_ub : wA0 ≤ (2 / 3 : ℝ) * (21 / 20 : ℝ) := by
        have h1 : (((6 : ℕ) - 2 : ℝ) / (6 : ℕ)) = 2 / 3 := by norm_num
        rw [h1] at hwA0_le_rat
        exact hwA0_le_rat.trans (mul_le_mul_of_nonneg_left hrat_ub (by norm_num))
      have hs6 : (22 / 9 : ℝ) ≤ Real.sqrt (6 : ℕ) := by
        calc (22 / 9 : ℝ) = Real.sqrt ((22 / 9 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt (6 : ℕ) := Real.sqrt_le_sqrt (by norm_num)
      norm_num at hwA0_ub hs6 ⊢; nlinarith only [hwA0_ub, hs6]
    · -- All `d ≥ 7`: `lam ≤ ((d-3)/2)*(c/d)`, so `wA0 ≤ (d - 2)/d`, then `29 r³ - 111 r² + 280 ≥ 0`!
      have hd7 : (7 : ℝ) ≤ d := by exact_mod_cast (show 7 ≤ d by omega)
      have hlam_le : lam ≤ (((d : ℝ) - 3) / 2) * (c / (d : ℝ)) := by
        dsimp [lam, rgLam5, c, rgC5]
        have hid2 : (((d : ℝ) - 3) / 2) * (((32 / 5 : ℝ) - 7 / (d : ℝ)) / (d : ℝ)) -
            (((32 / 5 : ℝ) - 7 / (d : ℝ)) * ((d : ℝ) - 2) / (3 * (d : ℝ)) + 1 / 4) =
            (1 / (60 * (d : ℝ) ^ 2)) * (49 * (d : ℝ) ^ 2 - 390 * (d : ℝ) + 350) := by
          field_simp [hd_ne]; ring
        have hnum : 0 ≤ 49 * (d : ℝ) ^ 2 - 390 * (d : ℝ) + 350 := by
          have : 49 * (d : ℝ) ^ 2 - 390 * (d : ℝ) + 350 =
              ((d : ℝ) - 7) * (49 * (d : ℝ) - 47) + 21 := by ring
          rw [this]; nlinarith only [hd7]
        have hpos : 0 ≤ (1 / (60 * (d : ℝ) ^ 2)) * (49 * (d : ℝ) ^ 2 - 390 * (d : ℝ) + 350) :=
          mul_nonneg (by positivity) hnum
        linarith only [hid2, hpos]
      have hrat_le1 : (1 + lam * s) / (1 + (((d : ℝ) - 3) / 2) * (c * s / (d : ℝ))) ≤ 1 := by
        have h3 : 0 ≤ (d : ℝ) - 3 := by linarith
        rw [div_le_one (by positivity)]
        have : lam * s ≤ (((d : ℝ) - 3) / 2) * (c / (d : ℝ)) * s :=
          mul_le_mul_of_nonneg_right hlam_le hs0.le
        linarith only [this, show (((d : ℝ) - 3) / 2) * (c / (d : ℝ)) * s =
          (((d : ℝ) - 3) / 2) * (c * s / (d : ℝ)) by ring]
      have hwA0_ub : wA0 ≤ ((d : ℝ) - 2) / (d : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hrat_le1
          (div_nonneg (show 0 ≤ (d : ℝ) - 2 by linarith) hd_pos.le)
        rw [mul_one] at h1
        linarith only [hwA0_le_rat, h1]
      have h7_le : (7 - (d : ℝ) / 180) * wA0 ≤ 7 * (((d : ℝ) - 2) / (d : ℝ)) := by
        have h1 : (7 - (d : ℝ) / 180) * wA0 ≤ 7 * wA0 := by nlinarith only [hwA0_nn, hd_pos]
        linarith only [h1, hwA0_ub]
      -- Uniform 1-line cubic sum-of-squares in `r = √d`:
      set r : ℝ := Real.sqrt d
      have hcub : 0 ≤ 29 * r ^ 3 - 111 * r ^ 2 + 280 := by
        have hid : 29 * r ^ 3 - 111 * r ^ 2 + 280 =
            (29 * r + 199 / 5) * (r - 13 / 5) ^ 2 + (273 / 25 : ℝ) * r + 1369 / 125 := by ring
        rw [hid]; positivity
      have hgoal : 7 * (((d : ℝ) - 2) / (d : ℝ)) ≤ (29 / 20 : ℝ) * (r + 1) := by
        have hgap : (29 / 20 : ℝ) * (r + 1) - 7 * (((d : ℝ) - 2) / (d : ℝ)) =
            (29 * r ^ 3 - 111 * r ^ 2 + 280) / (20 * (d : ℝ)) := by
          field_simp [hd_ne]; nlinarith [hsd_sq]
        have hnn : 0 ≤ (29 * r ^ 3 - 111 * r ^ 2 + 280) / (20 * (d : ℝ)) :=
          div_nonneg hcub (by positivity)
        linarith only [hgap, hnn]
      linarith only [h7_le, hgoal]

/-! ### Part II: Zero-Gauge Uniform Padé Lemma E (`d ≥ 5`, 11 Degree-≤4 Leaves) -/

lemma sum_range_succ_cast (n : ℕ) :
    ∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_Ico_pow_rev (q : ℝ) : ∀ {m i : ℕ}, i < m →
    (1 - q) * ∑ j ∈ Finset.Ico (i + 1) m, q ^ (m - 1 - j) = 1 - q ^ (m - 1 - i)
  | 0, _, hi => by omega
  | m + 1, i, hi => by
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · simp
      · have hle : i + 1 ≤ m := by omega
        rw [Finset.sum_Ico_succ_top hle]
        have hstep : ∑ j ∈ Finset.Ico (i + 1) m, q ^ (m + 1 - 1 - j) =
            q * ∑ j ∈ Finset.Ico (i + 1) m, q ^ (m - 1 - j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj_lt : j < m := (Finset.mem_Ico.mp hj).2
          have hexp : m + 1 - 1 - j = (m - 1 - j) + 1 := by omega
          rw [hexp, pow_succ']
        have hih := sum_Ico_pow_rev q hlt
        have hexp_i : m + 1 - 1 - i = (m - 1 - i) + 1 := by omega
        have hlast : m + 1 - 1 - m = 0 := by omega
        rw [hstep, hlast, pow_zero, hexp_i, pow_succ']
        linear_combination q * hih

lemma sum_range_sum_range_swap (m : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range j, f j i =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ico (i + 1) m, f j i := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      simp only [Finset.Ico_self, Finset.sum_empty, add_zero]
      have h1 : ∀ i ∈ Finset.range k,
          ∑ j ∈ Finset.Ico (i + 1) (k + 1), f j i =
            (∑ j ∈ Finset.Ico (i + 1) k, f j i) + f k i := fun i hi => by
        have hi' : i + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
        rw [Finset.sum_Ico_succ_top hi']
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]

private lemma ff_lower_rat {s : ℝ} (hs0 : 0 < s) :
    (1 + s + (2 / 3 : ℝ) * s ^ 2) / (1 + 2 * s + 2 * s ^ 2 + (4 / 3 : ℝ) * s ^ 3) ≤
      (1 - Real.exp (-2 * s)) / (2 * s) := by
  have h2s : 0 ≤ 2 * s := by linarith
  have hsum := Real.sum_le_exp_of_nonneg h2s 4
  have hden_eq : ∑ i ∈ Finset.range 4, (2 * s) ^ i / (i.factorial : ℝ) =
      1 + 2 * s + 2 * s ^ 2 + (4 / 3 : ℝ) * s ^ 3 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num; ring
  rw [hden_eq] at hsum
  have hden_pos : 0 < 1 + 2 * s + 2 * s ^ 2 + (4 / 3 : ℝ) * s ^ 3 := by positivity
  have hexp_inv : Real.exp (-2 * s) ≤ (1 + 2 * s + 2 * s ^ 2 + (4 / 3 : ℝ) * s ^ 3)⁻¹ := by
    rw [show -2 * s = -(2 * s) by ring, Real.exp_neg]
    exact inv_anti₀ hden_pos hsum
  have h1 : (2 * s) * ((1 + s + (2 / 3 : ℝ) * s ^ 2) /
      (1 + 2 * s + 2 * s ^ 2 + (4 / 3 : ℝ) * s ^ 3)) =
      1 - (1 + 2 * s + 2 * s ^ 2 + (4 / 3 : ℝ) * s ^ 3)⁻¹ := by
    field_simp [ne_of_gt hden_pos]; ring
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * s)]
  linarith only [hexp_inv, h1]

private lemma ff_lb_ge_8_div_19 {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (8 / 19 : ℝ) ≤
      (1 + s + (2 / 3 : ℝ) * s ^ 2) / (1 + 2 * s + 2 * s ^ 2 + (4 / 3 : ℝ) * s ^ 3) := by
  have hden : 0 < 1 + 2 * s + 2 * s ^ 2 + (4 / 3 : ℝ) * s ^ 3 := by positivity
  rw [le_div_iff₀ hden]
  have h1s : 0 ≤ 1 - s := by linarith
  have hid : (1 + s + (2 / 3 : ℝ) * s ^ 2) -
      (8 / 19 : ℝ) * (1 + 2 * s + 2 * s ^ 2 + (4 / 3 : ℝ) * s ^ 3) =
      (1 / 19 : ℝ) * (1 - s) * (11 + 14 * s + (32 / 3 : ℝ) * s ^ 2) := by ring
  have hnn : 0 ≤ (1 / 19 : ℝ) * (1 - s) * (11 + 14 * s + (32 / 3 : ℝ) * s ^ 2) := by positivity
  linarith only [hid, hnn]

private lemma ff_lb_ge_5_div_8 {s : ℝ} (hs0 : 0 ≤ s) (hs12 : s ≤ 1 / 2) :
    (5 / 8 : ℝ) ≤
      (1 + s + (2 / 3 : ℝ) * s ^ 2) / (1 + 2 * s + 2 * s ^ 2 + (4 / 3 : ℝ) * s ^ 3) := by
  have hden : 0 < 1 + 2 * s + 2 * s ^ 2 + (4 / 3 : ℝ) * s ^ 3 := by positivity
  rw [le_div_iff₀ hden]
  have h1s : 0 ≤ 1 - 2 * s := by linarith
  have hid : (1 + s + (2 / 3 : ℝ) * s ^ 2) -
      (5 / 8 : ℝ) * (1 + 2 * s + 2 * s ^ 2 + (4 / 3 : ℝ) * s ^ 3) =
      (1 / 24 : ℝ) * (1 - 2 * s) * (10 * s ^ 2 + 12 * s + 9) := by ring
  have hnn : 0 ≤ (1 / 24 : ℝ) * (1 - 2 * s) * (10 * s ^ 2 + 12 * s + 9) := by positivity
  linarith only [hid, hnn]

private lemma ff_lb_ge_3_div_4 {s : ℝ} (hs0 : 0 ≤ s) (hs14 : s ≤ 1 / 4) :
    (3 / 4 : ℝ) ≤
      (1 + s + (2 / 3 : ℝ) * s ^ 2) / (1 + 2 * s + 2 * s ^ 2 + (4 / 3 : ℝ) * s ^ 3) := by
  have hden : 0 < 1 + 2 * s + 2 * s ^ 2 + (4 / 3 : ℝ) * s ^ 3 := by positivity
  rw [le_div_iff₀ hden]
  have hid : (1 + s + (2 / 3 : ℝ) * s ^ 2) -
      (3 / 4 : ℝ) * (1 + 2 * s + 2 * s ^ 2 + (4 / 3 : ℝ) * s ^ 3) =
      (1 / 4 - s) + s * (1 / 2 - (5 / 6 : ℝ) * s - s ^ 2) := by ring
  have h1 : 0 ≤ 1 / 4 - s := by linarith
  have h2 : 0 ≤ 1 / 2 - (5 / 6 : ℝ) * s - s ^ 2 := by nlinarith only [hs0, hs14]
  have h3 : 0 ≤ s * (1 / 2 - (5 / 6 : ℝ) * s - s ^ 2) := mul_nonneg hs0 h2
  linarith only [hid, h1, h3]

private lemma arith_geom_sum_id (q : ℝ) : ∀ m : ℕ,
    (1 - q) ^ 2 * ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) * q ^ (m - 1 - k) =
      (m : ℝ) * (1 - q) - q + q ^ (m + 1)
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ]
      have hsub : m + 1 - 1 - m = 0 := by omega
      have hshift : ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) * q ^ (m + 1 - 1 - k) =
          q * ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) * q ^ (m - 1 - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_lt : k < m := Finset.mem_range.mp hk
        have hexp : m + 1 - 1 - k = (m - 1 - k) + 1 := by omega
        rw [hexp, pow_succ']; ring
      rw [hshift, hsub, pow_zero, mul_one]
      have ih := arith_geom_sum_id q m
      rw [Nat.cast_add, Nat.cast_one, pow_succ']
      linear_combination q * ih

private lemma rgP5_div_closed {d : ℕ} (hd : 5 ≤ d) {s : ℝ} (hs0 : 0 < s) :
    let w := 1 / (d : ℝ)
    let x := rgC5 d * s
    rgP5 d s / ((d : ℝ) * ((d : ℝ) - 1)) = (x - 1 + (1 - w * x) ^ d) / ((1 - w) * x ^ 2) := by
  intro w x
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (5 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hc_pos : (0 : ℝ) < rgC5 d := lt_of_lt_of_le (by norm_num) (rgC5_bounds hd).1
  have hx_pos : 0 < x := mul_pos hc_pos hs0
  have h1w : 0 < 1 - w := by
    dsimp [w]
    have : (1 : ℝ) / (d : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd)
    linarith
  have hq_eq : 1 - (1 - rgC5 d * s / (d : ℝ)) = w * x := by dsimp [w, x]; field_simp [hd_ne]; ring
  have hid := arith_geom_sum_id (1 - rgC5 d * s / (d : ℝ)) (d - 1)
  have hd_m1 : d - 1 + 1 = d := by omega
  have hcast_m1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := Nat.cast_sub (by omega)
  have hexp_sub : ∀ k ∈ Finset.range (d - 1), d - 1 - 1 - k = d - 2 - k := fun k _ => by omega
  have hsum_eq : ∑ k ∈ Finset.range (d - 1),
      ((k + 1 : ℕ) : ℝ) * (1 - rgC5 d * s / (d : ℝ)) ^ (d - 1 - 1 - k) = rgP5 d s := by
    unfold rgP5; refine Finset.sum_congr rfl fun k hk => by rw [hexp_sub k hk]
  rw [hsum_eq, hq_eq, hd_m1, hcast_m1] at hid
  have hwx : rgC5 d * s / (d : ℝ) = w * x := by dsimp [w, x]; ring
  rw [hwx] at hid
  have hrhs : ((d : ℝ) - 1) * (w * x) - (1 - w * x) + (1 - w * x) ^ d =
      x - 1 + (1 - w * x) ^ d := by
    have hdw : (d : ℝ) * w = 1 := by dsimp [w]; field_simp [hd_ne]
    linear_combination x * hdw
  rw [hrhs] at hid
  have hden_eq : (d : ℝ) * ((d : ℝ) - 1) * (w * x) ^ 2 = (1 - w) * x ^ 2 := by
    dsimp [w]; field_simp [hd_ne]
  rw [div_eq_div_iff (ne_of_gt (mul_pos hd_pos hd1_pos)) (ne_of_gt (mul_pos h1w (sq_pos_of_pos hx_pos)))]
  calc rgP5 d s * ((1 - w) * x ^ 2)
      = rgP5 d s * ((d : ℝ) * ((d : ℝ) - 1) * (w * x) ^ 2) := by rw [hden_eq]
    _ = ((w * x) ^ 2 * rgP5 d s) * ((d : ℝ) * ((d : ℝ) - 1)) := by ring
    _ = (x - 1 + (1 - w * x) ^ d) * ((d : ℝ) * ((d : ℝ) - 1)) := by rw [hid]

private lemma one_sub_pow_ge_pade12 : ∀ (d : ℕ), 1 ≤ d → ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 →
    (1 - ((d : ℝ) + 2) / 3 * u) /
      (1 + 2 * ((d : ℝ) - 1) / 3 * u + (d : ℝ) * ((d : ℝ) - 1) / 6 * u ^ 2) ≤ (1 - u) ^ d
  | 0, hd, _, _, _ => by omega
  | 1, _, u, _, _ => by
      have hden : (1 : ℝ) + 2 * ((1 : ℝ) - 1) / 3 * u + (1 : ℝ) * ((1 : ℝ) - 1) / 6 * u ^ 2 = 1 := by ring
      have hnum : (1 : ℝ) - ((1 : ℝ) + 2) / 3 * u = 1 - u := by ring
      norm_num [hden, hnum]
  | d + 2, _, u, hu0, hu1 => by
      have ih := one_sub_pow_ge_pade12 (d + 1) (by omega) hu0 hu1
      have hmul := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - u)
      rw [← pow_succ'] at hmul
      refine le_trans ?_ hmul
      set m : ℝ := ((d + 1 : ℕ) : ℝ)
      have hm1 : 1 ≤ m := by dsimp [m]; exact_mod_cast (show 1 ≤ d + 1 by omega)
      have hcast : ((d + 2 : ℕ) : ℝ) = m + 1 := by dsimp [m]; push_cast; ring
      rw [hcast]
      have hD1 : 0 < 1 + 2 * (m - 1) / 3 * u + m * (m - 1) / 6 * u ^ 2 := by
        have : 0 ≤ m - 1 := by linarith
        positivity
      have hD2 : 0 < 1 + 2 * m / 3 * u + (m + 1) * m / 6 * u ^ 2 := by positivity
      have hm11 : m + 1 - 1 = m := by ring
      rw [hm11]
      have hstep :
          (1 - u) * ((1 - (m + 2) / 3 * u) / (1 + 2 * (m - 1) / 3 * u + m * (m - 1) / 6 * u ^ 2)) -
          (1 - (m + 1 + 2) / 3 * u) / (1 + 2 * m / 3 * u + (m + 1) * m / 6 * u ^ 2) =
          (1 / 18 : ℝ) * m * (m + 1) * (m + 2) * u ^ 4 /
            ((1 + 2 * (m - 1) / 3 * u + m * (m - 1) / 6 * u ^ 2) *
             (1 + 2 * m / 3 * u + (m + 1) * m / 6 * u ^ 2)) := by
        field_simp [ne_of_gt hD1, ne_of_gt hD2]; ring
      have hpos : 0 ≤ (1 / 18 : ℝ) * m * (m + 1) * (m + 2) * u ^ 4 /
          ((1 + 2 * (m - 1) / 3 * u + m * (m - 1) / 6 * u ^ 2) *
           (1 + 2 * m / 3 * u + (m + 1) * m / 6 * u ^ 2)) := by positivity
      linarith only [hstep, hpos]

private lemma one_sub_pow_le_pade22 : ∀ (d : ℕ), 2 ≤ d → ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 →
    (1 - u) ^ d ≤
      (1 - ((d : ℝ) + 2) / 2 * u + ((d : ℝ) + 1) * ((d : ℝ) + 2) / 12 * u ^ 2) /
      (1 + ((d : ℝ) - 2) / 2 * u + ((d : ℝ) - 1) * ((d : ℝ) - 2) / 12 * u ^ 2)
  | 0, hd, _, _, _ => by omega
  | 1, hd, _, _, _ => by omega
  | 2, _, u, _, _ => by
      have hid : (1 - ((2 : ℕ) + 2 : ℝ) / 2 * u + ((2 : ℕ) + 1 : ℝ) * ((2 : ℕ) + 2 : ℝ) / 12 * u ^ 2) /
          (1 + ((2 : ℕ) - 2 : ℝ) / 2 * u + ((2 : ℕ) - 1 : ℝ) * ((2 : ℕ) - 2 : ℝ) / 12 * u ^ 2) =
          (1 - u) ^ 2 := by norm_num; ring
      rw [hid]
  | d + 3, _, u, hu0, hu1 => by
      have ih := one_sub_pow_le_pade22 (d + 2) (by omega) hu0 hu1
      have hmul := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - u)
      rw [← pow_succ'] at hmul
      refine le_trans hmul ?_
      set m : ℝ := ((d + 2 : ℕ) : ℝ)
      have hm2 : 2 ≤ m := by dsimp [m]; exact_mod_cast (show 2 ≤ d + 2 by omega)
      have hcast : ((d + 3 : ℕ) : ℝ) = m + 1 := by dsimp [m]; push_cast; ring
      rw [hcast]
      have hm1 : 0 ≤ m - 1 := by linarith
      have hm0 : 0 ≤ m - 2 := by linarith
      have hD1 : 0 < 1 + (m - 2) / 2 * u + (m - 1) * (m - 2) / 12 * u ^ 2 := by positivity
      have hm12 : m + 1 - 2 = m - 1 := by ring
      have hm11 : m + 1 - 1 = m := by ring
      rw [hm12, hm11]
      have hD2 : 0 < 1 + (m - 1) / 2 * u + m * (m - 1) / 12 * u ^ 2 := by positivity
      have hstep :
          (1 - (m + 1 + 2) / 2 * u + (m + 1 + 1) * (m + 1 + 2) / 12 * u ^ 2) /
            (1 + (m - 1) / 2 * u + m * (m - 1) / 12 * u ^ 2) -
          (1 - u) * ((1 - (m + 2) / 2 * u + (m + 1) * (m + 2) / 12 * u ^ 2) /
            (1 + (m - 2) / 2 * u + (m - 1) * (m - 2) / 12 * u ^ 2)) =
          (1 / 144 : ℝ) * m * (m - 1) * (m + 1) * (m + 2) * u ^ 5 /
            ((1 + (m - 2) / 2 * u + (m - 1) * (m - 2) / 12 * u ^ 2) *
             (1 + (m - 1) / 2 * u + m * (m - 1) / 12 * u ^ 2)) := by
        field_simp [ne_of_gt hD1, ne_of_gt hD2]; ring
      have hpos : 0 ≤ (1 / 144 : ℝ) * m * (m - 1) * (m + 1) * (m + 2) * u ^ 5 /
          ((1 + (m - 2) / 2 * u + (m - 1) * (m - 2) / 12 * u ^ 2) *
           (1 + (m - 1) / 2 * u + m * (m - 1) / 12 * u ^ 2)) := by positivity
      linarith only [hstep, hpos]

private lemma rgP5_div_bounds_pade {d : ℕ} (hd : 5 ≤ d) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    let w := 1 / (d : ℝ)
    let x := rgC5 d * s
    let Pn := rgP5 d s / ((d : ℝ) * ((d : ℝ) - 1))
    (1 / 2 + x / 6) / (1 + 2 * (1 - w) / 3 * x + (1 - w) / 6 * x ^ 2) ≤ Pn ∧
    (x - 1) / ((1 - w) * x ^ 2) ≤ Pn ∧
    Pn ≤ (1 / 2 + (1 - 2 * w) / 12 * x) /
      (1 + (1 - 2 * w) / 2 * x + (1 - w) * (1 - 2 * w) / 12 * x ^ 2) := by
  intro w x Pn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hc_pos : (0 : ℝ) < rgC5 d := lt_of_lt_of_le (by norm_num) (rgC5_bounds hd).1
  have hx_pos : 0 < x := mul_pos hc_pos hs0
  have hw_le : w ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd)
  have h1w : 0 < 1 - w := by linarith
  have h12w : 0 < 1 - 2 * w := by linarith
  have hu0 : 0 ≤ w * x := by dsimp [w]; positivity
  have hu1 : w * x ≤ 1 := by
    have hc_le := rgC5_le_d hd
    have hxs : x ≤ (d : ℝ) := by dsimp [x]; nlinarith
    dsimp [w]; rw [one_div_mul_eq_div]; exact (div_le_one hd_pos).mpr hxs
  have hPn_eq := rgP5_div_closed hd hs0
  have hden_pos : 0 < (1 - w) * x ^ 2 := mul_pos h1w (sq_pos_of_pos hx_pos)
  refine ⟨?_, ?_, ?_⟩
  · have h12 := one_sub_pow_ge_pade12 d (by omega) hu0 hu1
    have hD12 : 0 < 1 + 2 * (1 - w) / 3 * x + (1 - w) / 6 * x ^ 2 := by positivity
    have hrew_den : 1 + 2 * ((d : ℝ) - 1) / 3 * (w * x) +
        (d : ℝ) * ((d : ℝ) - 1) / 6 * (w * x) ^ 2 =
        1 + 2 * (1 - w) / 3 * x + (1 - w) / 6 * x ^ 2 := by dsimp [w]; field_simp [hd_ne]
    have hrew_num : 1 - ((d : ℝ) + 2) / 3 * (w * x) = 1 - (1 + 2 * w) / 3 * x := by
      dsimp [w]; field_simp [hd_ne]
    rw [hrew_den, hrew_num] at h12
    have hcancel : (x - 1 + (1 - (1 + 2 * w) / 3 * x) /
        (1 + 2 * (1 - w) / 3 * x + (1 - w) / 6 * x ^ 2)) / ((1 - w) * x ^ 2) =
        (1 / 2 + x / 6) / (1 + 2 * (1 - w) / 3 * x + (1 - w) / 6 * x ^ 2) := by
      field_simp [ne_of_gt hD12, ne_of_gt h1w, ne_of_gt hx_pos]; ring
    dsimp [Pn]; rw [hPn_eq, ← hcancel]
    exact div_le_div_of_nonneg_right (by linarith only [h12]) hden_pos.le
  · have hpow_nn : 0 ≤ (1 - w * x) ^ d := pow_nonneg (by linarith) d
    dsimp [Pn]; rw [hPn_eq]
    exact div_le_div_of_nonneg_right (by linarith only [hpow_nn]) hden_pos.le
  · have h22 := one_sub_pow_le_pade22 d (by omega) hu0 hu1
    have hD22 : 0 < 1 + (1 - 2 * w) / 2 * x + (1 - w) * (1 - 2 * w) / 12 * x ^ 2 := by positivity
    have hrew_den : 1 + ((d : ℝ) - 2) / 2 * (w * x) +
        ((d : ℝ) - 1) * ((d : ℝ) - 2) / 12 * (w * x) ^ 2 =
        1 + (1 - 2 * w) / 2 * x + (1 - w) * (1 - 2 * w) / 12 * x ^ 2 := by
      dsimp [w]; field_simp [hd_ne]
    have hrew_num : 1 - ((d : ℝ) + 2) / 2 * (w * x) +
        ((d : ℝ) + 1) * ((d : ℝ) + 2) / 12 * (w * x) ^ 2 =
        1 - (1 + 2 * w) / 2 * x + (1 + w) * (1 + 2 * w) / 12 * x ^ 2 := by
      dsimp [w]; field_simp [hd_ne]
    rw [hrew_den, hrew_num] at h22
    have hcancel : (x - 1 + (1 - (1 + 2 * w) / 2 * x + (1 + w) * (1 + 2 * w) / 12 * x ^ 2) /
        (1 + (1 - 2 * w) / 2 * x + (1 - w) * (1 - 2 * w) / 12 * x ^ 2)) / ((1 - w) * x ^ 2) =
        (1 / 2 + (1 - 2 * w) / 12 * x) /
          (1 + (1 - 2 * w) / 2 * x + (1 - w) * (1 - 2 * w) / 12 * x ^ 2) := by
      field_simp [ne_of_gt hD22, ne_of_gt h1w, ne_of_gt hx_pos]; ring
    dsimp [Pn]; rw [hPn_eq, ← hcancel]
    exact div_le_div_of_nonneg_right (by linarith only [h22]) hden_pos.le

private def le5_cw : PExpr := .const (32 / 5) - .smul 7 .var
private def le5_1w : PExpr := .const 1 - .var
private def le5_12w : PExpr := .const 1 - .smul 2 .var
private def le5_lamw : PExpr := .smul (1 / 3) (le5_cw * le5_12w) + .const (1 / 4)
private def le5_Q1_70 : PExpr := .smul (73 / 420) (le5_12w * le5_cw) - .smul (1 / 2) le5_lamw
private def le5_Q2_70 : PExpr := .smul (3 / 70) (le5_1w * le5_12w * le5_cw.sq) - .smul (1 / 12) (le5_lamw * le5_12w * le5_cw)
private def le5_n2_e0 : PExpr := -.const 1 + .smul (1 / 2) (le5_cw - le5_lamw) +
  .smul (1 / 4) (le5_lamw * le5_cw - .smul (1 / 2) (le5_1w * le5_cw.sq)) + .smul (1 / 136) (le5_1w * le5_cw.sq)
private def le5_n2_e1 : PExpr := (le5_cw - le5_lamw) +
  (le5_lamw * le5_cw - .smul (1 / 2) (le5_1w * le5_cw.sq)) + .smul (3 / 68) (le5_1w * le5_cw.sq)
private def le5_n2_e2 : PExpr := (le5_lamw * le5_cw - .smul (1 / 2) (le5_1w * le5_cw.sq)) +
  .smul (3 / 34) (le5_1w * le5_cw.sq)
private def le5_n2_e3 : PExpr := .smul (1 / 17) (le5_1w * le5_cw.sq)

private def le5_s8_c2_pe : PExpr :=
  .smul (1 / 16) (le5_12w * le5_cw) - .smul (1 / 12) (le5_lamw * le5_12w * le5_cw) + .smul (1 / 24) (le5_1w * le5_12w * le5_cw.sq)
private lemma le5_s8_c2_nonneg {w : ℝ} (h0 : (0 : ℝ) ≤ w) (h1 : w ≤ (1 / 5 : ℝ)) :
    0 ≤ (le5_s8_c2_pe).eval w := by
  have j0 := (le5_s8_c2_pe).matches_toJet (0 : ℝ)
  jet_eval [le5_s8_c2_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3] j0
  have j1 := (le5_s8_c2_pe).matches_toJet (1 / 5 : ℝ)
  jet_eval [le5_s8_c2_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3] j1
  have hdeg8 : (le5_s8_c2_pe).toPoly.natDegree ≤ 8 :=
    (le5_s8_c2_pe).natDegree_le.trans (by deg_norm [le5_s8_c2_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3])
  have hdeg : (le5_s8_c2_pe).toPoly.natDegree ≤ 4 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k <;> jet_get)
  have hnn : PNonneg (le5_s8_c2_pe).toPoly 0 1 (0 : ℝ) (1 / 5 : ℝ) :=
    PNonneg.dec (j1.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.dec (j1.deriv_nonneg (k := 1) (by omega) (by jet_get))
        (PNonneg.concave (j0.deriv_nonneg (k := 2) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 2) (by omega) (by jet_get))
          (PNonneg.const (by omega) (j0.deriv_nonneg (k := 4) (by omega) (by jet_get)))))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1

private def le5_70_Q2_ge_pe : PExpr :=
  le5_Q2_70 - .const (1 / 5)
private lemma le5_70_Q2_ge {w : ℝ} (h0 : (0 : ℝ) ≤ w) (h1 : w ≤ (1 / 5 : ℝ)) :
    0 ≤ (le5_70_Q2_ge_pe).eval w := by
  have j0 := (le5_70_Q2_ge_pe).matches_toJet (0 : ℝ)
  jet_eval [le5_70_Q2_ge_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3] j0
  have j1 := (le5_70_Q2_ge_pe).matches_toJet (1 / 5 : ℝ)
  jet_eval [le5_70_Q2_ge_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3] j1
  have hdeg8 : (le5_70_Q2_ge_pe).toPoly.natDegree ≤ 8 :=
    (le5_70_Q2_ge_pe).natDegree_le.trans (by deg_norm [le5_70_Q2_ge_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3])
  have hdeg : (le5_70_Q2_ge_pe).toPoly.natDegree ≤ 4 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k <;> jet_get)
  have hnn : PNonneg (le5_70_Q2_ge_pe).toPoly 0 1 (0 : ℝ) (1 / 5 : ℝ) :=
    PNonneg.dec (j1.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.dec (j1.deriv_nonneg (k := 1) (by omega) (by jet_get))
        (PNonneg.concave (j0.deriv_nonneg (k := 2) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 2) (by omega) (by jet_get))
          (PNonneg.const (by omega) (j0.deriv_nonneg (k := 4) (by omega) (by jet_get)))))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1

private def le5_70_Q1_lo_pe : PExpr :=
  le5_Q1_70 + .const (21 / 200)
private lemma le5_70_Q1_lo {w : ℝ} (h0 : (0 : ℝ) ≤ w) (h1 : w ≤ (1 / 5 : ℝ)) :
    0 ≤ (le5_70_Q1_lo_pe).eval w := by
  have j0 := (le5_70_Q1_lo_pe).matches_toJet (0 : ℝ)
  jet_eval [le5_70_Q1_lo_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3] j0
  have j1 := (le5_70_Q1_lo_pe).matches_toJet (1 / 5 : ℝ)
  jet_eval [le5_70_Q1_lo_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3] j1
  have hdeg8 : (le5_70_Q1_lo_pe).toPoly.natDegree ≤ 8 :=
    (le5_70_Q1_lo_pe).natDegree_le.trans (by deg_norm [le5_70_Q1_lo_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3])
  have hdeg : (le5_70_Q1_lo_pe).toPoly.natDegree ≤ 2 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k <;> jet_get)
  have hnn : PNonneg (le5_70_Q1_lo_pe).toPoly 0 1 (0 : ℝ) (1 / 5 : ℝ) :=
    PNonneg.dec (j1.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.lin (by omega) (j0.deriv_nonneg (k := 1) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 1) (by omega) (by jet_get)))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1

private def le5_70_Q1_hi_pe : PExpr :=
  -le5_Q1_70
private lemma le5_70_Q1_hi {w : ℝ} (h0 : (0 : ℝ) ≤ w) (h1 : w ≤ (1 / 5 : ℝ)) :
    0 ≤ (le5_70_Q1_hi_pe).eval w := by
  have j0 := (le5_70_Q1_hi_pe).matches_toJet (0 : ℝ)
  jet_eval [le5_70_Q1_hi_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3] j0
  have j1 := (le5_70_Q1_hi_pe).matches_toJet (1 / 5 : ℝ)
  jet_eval [le5_70_Q1_hi_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3] j1
  have hdeg8 : (le5_70_Q1_hi_pe).toPoly.natDegree ≤ 8 :=
    (le5_70_Q1_hi_pe).natDegree_le.trans (by deg_norm [le5_70_Q1_hi_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3])
  have hdeg : (le5_70_Q1_hi_pe).toPoly.natDegree ≤ 2 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k <;> jet_get)
  have hnn : PNonneg (le5_70_Q1_hi_pe).toPoly 0 1 (0 : ℝ) (1 / 5 : ℝ) :=
    PNonneg.concave (j0.deriv_nonneg (k := 0) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.const (by omega) (j0.deriv_nonneg (k := 2) (by omega) (by jet_get)))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1

private def le5_C2_c1_pe : PExpr :=
  .smul (1 / 6) le5_lamw + .smul (1 / 24) (le5_1w * le5_cw) - .smul (1 / 12) (le5_12w * le5_cw)
private lemma le5_C2_c1_nonneg {w : ℝ} (h0 : (0 : ℝ) ≤ w) (h1 : w ≤ (1 / 5 : ℝ)) :
    0 ≤ (le5_C2_c1_pe).eval w := by
  have j0 := (le5_C2_c1_pe).matches_toJet (0 : ℝ)
  jet_eval [le5_C2_c1_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3] j0
  have j1 := (le5_C2_c1_pe).matches_toJet (1 / 5 : ℝ)
  jet_eval [le5_C2_c1_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3] j1
  have hdeg8 : (le5_C2_c1_pe).toPoly.natDegree ≤ 8 :=
    (le5_C2_c1_pe).natDegree_le.trans (by deg_norm [le5_C2_c1_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3])
  have hdeg : (le5_C2_c1_pe).toPoly.natDegree ≤ 2 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k <;> jet_get)
  have hnn : PNonneg (le5_C2_c1_pe).toPoly 0 1 (0 : ℝ) (1 / 5 : ℝ) :=
    PNonneg.concave (j0.deriv_nonneg (k := 0) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.const (by omega) (j0.deriv_nonneg (k := 2) (by omega) (by jet_get)))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1

private def le5_C2_c2_pe : PExpr :=
  .smul (1 / 24) (le5_lamw * le5_1w * le5_cw) - .smul (1 / 72) (le5_1w * le5_12w * le5_cw.sq)
private lemma le5_C2_c2_nonneg {w : ℝ} (h0 : (0 : ℝ) ≤ w) (h1 : w ≤ (1 / 5 : ℝ)) :
    0 ≤ (le5_C2_c2_pe).eval w := by
  have j0 := (le5_C2_c2_pe).matches_toJet (0 : ℝ)
  jet_eval [le5_C2_c2_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3] j0
  have j1 := (le5_C2_c2_pe).matches_toJet (1 / 5 : ℝ)
  jet_eval [le5_C2_c2_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3] j1
  have hdeg8 : (le5_C2_c2_pe).toPoly.natDegree ≤ 8 :=
    (le5_C2_c2_pe).natDegree_le.trans (by deg_norm [le5_C2_c2_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3])
  have hdeg : (le5_C2_c2_pe).toPoly.natDegree ≤ 2 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k <;> jet_get)
  have hnn : PNonneg (le5_C2_c2_pe).toPoly 0 1 (0 : ℝ) (1 / 5 : ℝ) :=
    PNonneg.dec (j1.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.lin (by omega) (j0.deriv_nonneg (k := 1) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 1) (by omega) (by jet_get)))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1

private def le5_n1_u0_pe : PExpr :=
  .smul (1 / 2) le5_lamw + .smul (1 / 6) le5_cw - .smul (1 / 3) (le5_1w * le5_cw) + .const (1 / 15) + .smul (1 / 12) (le5_lamw * le5_cw) - .smul (1 / 24) (le5_1w * le5_cw.sq) + .smul (1 / 45) (le5_1w * le5_cw) + .smul (1 / 360) (le5_1w * le5_cw.sq)
private lemma le5_n1_u0_nonneg {w : ℝ} (h0 : (0 : ℝ) ≤ w) (h1 : w ≤ (1 / 5 : ℝ)) :
    0 ≤ (le5_n1_u0_pe).eval w := by
  have j0 := (le5_n1_u0_pe).matches_toJet (0 : ℝ)
  jet_eval [le5_n1_u0_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3] j0
  have j1 := (le5_n1_u0_pe).matches_toJet (1 / 10 : ℝ)
  jet_eval [le5_n1_u0_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3] j1
  have j2 := (le5_n1_u0_pe).matches_toJet (1 / 5 : ℝ)
  jet_eval [le5_n1_u0_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3] j2
  have hdeg8 : (le5_n1_u0_pe).toPoly.natDegree ≤ 8 :=
    (le5_n1_u0_pe).natDegree_le.trans (by deg_norm [le5_n1_u0_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3])
  have hdeg : (le5_n1_u0_pe).toPoly.natDegree ≤ 3 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k <;> jet_get)
  have hnn : PNonneg (le5_n1_u0_pe).toPoly 0 1 (0 : ℝ) (1 / 5 : ℝ) :=
    PNonneg.convex_tangent (1 / 10 : ℝ) (by norm_num) (by norm_num)
      (j1.tangent_nonneg (k := 0) (e := (0 : ℝ)) (by omega) (by jet_get))
      (j1.tangent_nonneg (k := 0) (e := (1 / 5 : ℝ)) (by omega) (by jet_get))
      (PNonneg.lin (by omega) (j0.deriv_nonneg (k := 2) (by omega) (by jet_get)) (j2.deriv_nonneg (k := 2) (by omega) (by jet_get)))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1

private def le5_n1_u1_pe : PExpr :=
  .smul (1 / 12) (le5_1w * le5_cw.sq) - .smul (1 / 6) (le5_lamw * le5_cw) - .smul (2 / 45) (le5_1w * le5_cw) - .smul (1 / 90) (le5_1w * le5_cw.sq)
private lemma le5_n1_u1_nonneg {w : ℝ} (h0 : (0 : ℝ) ≤ w) (h1 : w ≤ (1 / 5 : ℝ)) :
    0 ≤ (le5_n1_u1_pe).eval w := by
  have j0 := (le5_n1_u1_pe).matches_toJet (0 : ℝ)
  jet_eval [le5_n1_u1_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3] j0
  have j1 := (le5_n1_u1_pe).matches_toJet (1 / 5 : ℝ)
  jet_eval [le5_n1_u1_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3] j1
  have hdeg8 : (le5_n1_u1_pe).toPoly.natDegree ≤ 8 :=
    (le5_n1_u1_pe).natDegree_le.trans (by deg_norm [le5_n1_u1_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3])
  have hdeg : (le5_n1_u1_pe).toPoly.natDegree ≤ 3 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k <;> jet_get)
  have hnn : PNonneg (le5_n1_u1_pe).toPoly 0 1 (0 : ℝ) (1 / 5 : ℝ) :=
    PNonneg.inc (j0.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.dec (j1.deriv_nonneg (k := 1) (by omega) (by jet_get))
        (PNonneg.lin (by omega) (j0.deriv_nonneg (k := 2) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 2) (by omega) (by jet_get))))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1

private def le5_n2_e0_pe : PExpr :=
  le5_n2_e0
private lemma le5_n2_e0_nonneg {w : ℝ} (h0 : (0 : ℝ) ≤ w) (h1 : w ≤ (1 / 6 : ℝ)) :
    0 ≤ (le5_n2_e0_pe).eval w := by
  have j0 := (le5_n2_e0_pe).matches_toJet (0 : ℝ)
  jet_eval [le5_n2_e0_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3] j0
  have j1 := (le5_n2_e0_pe).matches_toJet (1 / 6 : ℝ)
  jet_eval [le5_n2_e0_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3] j1
  have hdeg8 : (le5_n2_e0_pe).toPoly.natDegree ≤ 8 :=
    (le5_n2_e0_pe).natDegree_le.trans (by deg_norm [le5_n2_e0_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3])
  have hdeg : (le5_n2_e0_pe).toPoly.natDegree ≤ 3 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k <;> jet_get)
  have hnn : PNonneg (le5_n2_e0_pe).toPoly 0 1 (0 : ℝ) (1 / 6 : ℝ) :=
    PNonneg.inc (j0.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.concave (j0.deriv_nonneg (k := 1) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 1) (by omega) (by jet_get))
        (PNonneg.const (by omega) (j0.deriv_nonneg (k := 3) (by omega) (by jet_get))))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1

private def le5_n2_c0_pe : PExpr :=
  le5_n2_e1 - .smul (4 / 25) le5_n2_e3
private lemma le5_n2_c0_nonneg {w : ℝ} (h0 : (0 : ℝ) ≤ w) (h1 : w ≤ (1 / 6 : ℝ)) :
    0 ≤ (le5_n2_c0_pe).eval w := by
  have j0 := (le5_n2_c0_pe).matches_toJet (0 : ℝ)
  jet_eval [le5_n2_c0_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3] j0
  have j1 := (le5_n2_c0_pe).matches_toJet (1 / 6 : ℝ)
  jet_eval [le5_n2_c0_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3] j1
  have hdeg8 : (le5_n2_c0_pe).toPoly.natDegree ≤ 8 :=
    (le5_n2_c0_pe).natDegree_le.trans (by deg_norm [le5_n2_c0_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3])
  have hdeg : (le5_n2_c0_pe).toPoly.natDegree ≤ 3 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k <;> jet_get)
  have hnn : PNonneg (le5_n2_c0_pe).toPoly 0 1 (0 : ℝ) (1 / 6 : ℝ) :=
    PNonneg.inc (j0.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.concave (j0.deriv_nonneg (k := 1) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 1) (by omega) (by jet_get))
        (PNonneg.const (by omega) (j0.deriv_nonneg (k := 3) (by omega) (by jet_get))))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1

private def le5_n2_c1_pe : PExpr :=
  le5_n2_e1 + .smul (1 / 2) le5_n2_e2 + .smul (6 / 25) le5_n2_e3
private lemma le5_n2_c1_nonneg {w : ℝ} (h0 : (0 : ℝ) ≤ w) (h1 : w ≤ (1 / 6 : ℝ)) :
    0 ≤ (le5_n2_c1_pe).eval w := by
  have j0 := (le5_n2_c1_pe).matches_toJet (0 : ℝ)
  jet_eval [le5_n2_c1_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3] j0
  have j1 := (le5_n2_c1_pe).matches_toJet (1 / 8 : ℝ)
  jet_eval [le5_n2_c1_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3] j1
  have j2 := (le5_n2_c1_pe).matches_toJet (1 / 6 : ℝ)
  jet_eval [le5_n2_c1_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3] j2
  have hdeg8 : (le5_n2_c1_pe).toPoly.natDegree ≤ 8 :=
    (le5_n2_c1_pe).natDegree_le.trans (by deg_norm [le5_n2_c1_pe, le5_cw, le5_1w, le5_12w, le5_lamw, le5_Q1_70, le5_Q2_70, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3])
  have hdeg : (le5_n2_c1_pe).toPoly.natDegree ≤ 3 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k <;> jet_get)
  have hnn : PNonneg (le5_n2_c1_pe).toPoly 0 1 (0 : ℝ) (1 / 6 : ℝ) :=
    PNonneg.convex_tangent (1 / 8 : ℝ) (by norm_num) (by norm_num)
      (j1.tangent_nonneg (k := 0) (e := (0 : ℝ)) (by omega) (by jet_get))
      (j1.tangent_nonneg (k := 0) (e := (1 / 6 : ℝ)) (by omega) (by jet_get))
      (PNonneg.lin (by omega) (j0.deriv_nonneg (k := 2) (by omega) (by jet_get)) (j2.deriv_nonneg (k := 2) (by omega) (by jet_get)))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1

/-- **Exact 1-Line Cubic Lower Bound at `d = 5`:** `-(1/20) s ≤ y(5, s)` for all `s ∈ [0, 1]`. -/
private lemma lemmaE_d5_neg_exact {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    -(1 / 20 : ℝ) * s ≤ ((1 + rgLam5 5 * s) / (5 : ℝ)) * rgP5 5 s / 4 - 1 / 2 := by
  have hc5 : rgC5 5 = 5 := by unfold rgC5; norm_num
  have hlam5 : rgLam5 5 = 5 / 4 := by unfold rgLam5 rgC5; norm_num
  have hP5 : rgP5 5 s = 10 - 10 * s + 5 * s ^ 2 - s ^ 3 := by
    unfold rgP5; rw [hc5]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num; ring
  rw [hlam5, hP5]
  have hid : ((1 + (5 / 4 : ℝ) * s) / 5 * (10 - 10 * s + 5 * s ^ 2 - s ^ 3) / 4 - 1 / 2) +
      (1 / 20 : ℝ) * s =
      s * (1 - s) * (5 * (s - 8 / 5) ^ 2 + 6 / 5) / 80 := by ring
  have h1s : 0 ≤ 1 - s := by linarith
  have hnn : 0 ≤ s * (1 - s) * (5 * (s - 8 / 5) ^ 2 + 6 / 5) / 80 := by positivity
  linarith only [hid, hnn]

set_option maxHeartbeats 800000 in
-- large algebraic assembly across 5 scalar buckets
/-- **Uniform Zero-Gauge Lemma E Closure (`d ≥ 5`, Zero `rgSumWA`, Zero `w`-Factors):**
Proves `B_rem > 0`, `8 dS² (s/d) / B_rem ≤ (19/20) contr`, and `(1/2000) s² ≤ (1/20) contr`. -/
lemma lemma_E_closure_d5 {d : ℕ} (hd : 5 ≤ d) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    let c := rgC5 d
    let lam := rgLam5 d
    let ares := (Real.sqrt d + 1) / (d : ℝ)
    let dS := ((1 + lam * s) / (d : ℝ)) * rgP5 d s - ((d : ℝ) - 1) / 2
    let B_rem := (Real.sqrt d + 1) * ((d : ℝ) - 1) - (81 / 14 : ℝ) * (((d : ℝ) - 1) / 2 + dS)
    let contr := (1 / 5 : ℝ) * ((1 - Real.exp (-2 * s)) / (2 * s)) * (s / (d : ℝ)) ^ 2 *
      (ares * ((d : ℝ) * ((d : ℝ) - 1) / 2) +
        ((1 + lam * s) / (c * s)) * ((d : ℝ) * ((d : ℝ) - 1) / 2 - rgP5 d s))
    0 < B_rem ∧ 8 * dS ^ 2 * (s / (d : ℝ)) / B_rem ≤ (19 / 20 : ℝ) * contr ∧
      (1 / 2000 : ℝ) * s ^ 2 ≤ (1 / 20 : ℝ) * contr := by
  intro c lam ares dS B_rem contr
  have hd5 : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  set w : ℝ := 1 / (d : ℝ)
  have hw0 : 0 ≤ w := by dsimp [w]; positivity
  have hw5 : w ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hd5
  have h1w : 0 < 1 - w := by linarith
  have h12w : 0 < 1 - 2 * w := by linarith
  have hc_eq : c = (32 / 5 : ℝ) - 7 * w := by dsimp [c, w, rgC5]; ring
  have hlam_eq : lam = c * (1 - 2 * w) / 3 + 1 / 4 := by
    dsimp [lam, c, w, rgLam5]; field_simp [hd_ne]
  have hc_pos : 0 < c := by rw [hc_eq]; linarith
  set x : ℝ := c * s
  have hx_pos : 0 < x := mul_pos hc_pos hs0
  have hlam_nn : 0 ≤ 1 + lam * s := by have := rgLam5_nonneg hd; dsimp [lam]; positivity
  set Pn : ℝ := rgP5 d s / ((d : ℝ) * ((d : ℝ) - 1))
  set y : ℝ := dS / ((d : ℝ) - 1)
  set Cd : ℝ := ares / 2 + ((1 + lam * s) / (c * s)) * (1 / 2 - Pn)
  set B0 : ℝ := Real.sqrt d + 1 - 81 / 28
  set Bn : ℝ := B_rem / ((d : ℝ) - 1)
  have hy_eq : y = (1 + lam * s) * Pn - 1 / 2 := by
    dsimp [y, dS, Pn]; field_simp [hd_ne, ne_of_gt hd1_pos]
  have hBn_eq : Bn = B0 - (81 / 14 : ℝ) * y := by
    dsimp [Bn, B_rem, B0, y]; field_simp [ne_of_gt hd1_pos]; ring
  have hcontr_eq : contr = (1 / 5 : ℝ) * ((1 - Real.exp (-2 * s)) / (2 * s)) *
      (s ^ 2 * ((d : ℝ) - 1) / (d : ℝ)) * Cd := by
    dsimp [contr, Cd, Pn]; field_simp [hd_ne, ne_of_gt hd1_pos, ne_of_gt hc_pos, ne_of_gt hs0]
  have ⟨hPn_12, hPn_0, hPn_22⟩ := rgP5_div_bounds_pade hd hs0 hs1
  have hD22_pos : 0 < 1 + (1 - 2 * w) / 2 * x + (1 - w) * (1 - 2 * w) / 12 * x ^ 2 := by positivity
  -- Step 1: Uniform Padé bounds `y ≤ s/8`, `y ≤ 1/70`, `Cd ≥ (√d+1)/(2d) + (1-2w)/6 ≥ 1/6`.
  have hy_le_s8 : y ≤ s / 8 := by
    rw [hy_eq]
    have h1 : (1 + lam * s) * Pn - 1 / 2 ≤
        (1 + lam * s) * ((1 / 2 + (1 - 2 * w) / 12 * x) /
          (1 + (1 - 2 * w) / 2 * x + (1 - w) * (1 - 2 * w) / 12 * x ^ 2)) - 1 / 2 := by
      have hm := mul_le_mul_of_nonneg_left hPn_22 hlam_nn; linarith only [hm]
    refine h1.trans ?_
    have hc2 := le5_s8_c2_nonneg hw0 hw5
    have hc3 : 0 ≤ (1 / 96 : ℝ) * (1 - w) * (1 - 2 * w) * ((32 / 5 : ℝ) - 7 * w) ^ 2 := by positivity
    have halg : s / 8 - ((1 + lam * s) * ((1 / 2 + (1 - 2 * w) / 12 * x) /
        (1 + (1 - 2 * w) / 2 * x + (1 - w) * (1 - 2 * w) / 12 * x ^ 2)) - 1 / 2) =
        (le5_s8_c2_pe.eval w * s ^ 2 +
          ((1 / 96 : ℝ) * (1 - w) * (1 - 2 * w) * ((32 / 5 : ℝ) - 7 * w) ^ 2) * s ^ 3) /
        (1 + (1 - 2 * w) / 2 * x + (1 - w) * (1 - 2 * w) / 12 * x ^ 2) := by
      field_simp [ne_of_gt hD22_pos]
      dsimp [x]; rw [hlam_eq, hc_eq]
      simp only [le5_s8_c2_pe, le5_cw, le5_1w, le5_12w, le5_lamw, PExpr.eval,
        PExpr.eval_add, PExpr.eval_sub, PExpr.eval_mul, PExpr.eval_neg]
      ring
    have hnn : 0 ≤ s / 8 - ((1 + lam * s) * ((1 / 2 + (1 - 2 * w) / 12 * x) /
        (1 + (1 - 2 * w) / 2 * x + (1 - w) * (1 - 2 * w) / 12 * x ^ 2)) - 1 / 2) := by
      rw [halg]; exact div_nonneg (by positivity) hD22_pos.le
    linarith only [hnn]
  have hy_le_70 : y ≤ 1 / 70 := by
    rw [hy_eq]
    have h1 : (1 + lam * s) * Pn - 1 / 2 ≤
        (1 + lam * s) * ((1 / 2 + (1 - 2 * w) / 12 * x) /
          (1 + (1 - 2 * w) / 2 * x + (1 - w) * (1 - 2 * w) / 12 * x ^ 2)) - 1 / 2 := by
      have hm := mul_le_mul_of_nonneg_left hPn_22 hlam_nn; linarith only [hm]
    refine h1.trans ?_
    have hQ2 := le5_70_Q2_ge hw0 hw5
    have hQ1lo := le5_70_Q1_lo hw0 hw5
    have hQ1hi := le5_70_Q1_hi hw0 hw5
    have hQ2_ge : (1 / 5 : ℝ) ≤ le5_Q2_70.eval w := by
      simp only [le5_70_Q2_ge_pe, PExpr.eval, PExpr.eval_sub] at hQ2; linarith
    have hQ1_abs : -(21 / 200 : ℝ) ≤ le5_Q1_70.eval w ∧ le5_Q1_70.eval w ≤ 21 / 200 := by
      simp only [le5_70_Q1_lo_pe, le5_70_Q1_hi_pe, PExpr.eval, PExpr.eval_add, PExpr.eval_neg] at hQ1lo hQ1hi
      exact ⟨by linarith, by linarith⟩
    have hquad : 0 ≤ (1 / 70 : ℝ) + le5_Q1_70.eval w * s + le5_Q2_70.eval w * s ^ 2 := by
      have hdisc : 0 ≤ 4 * (1 / 70 : ℝ) * le5_Q2_70.eval w - (le5_Q1_70.eval w) ^ 2 := by
        nlinarith only [hQ2_ge, hQ1_abs.1, hQ1_abs.2]
      exact quad_all_real_nonneg (by norm_num) (by linarith) hdisc
    have halg : 1 / 70 - ((1 + lam * s) * ((1 / 2 + (1 - 2 * w) / 12 * x) /
        (1 + (1 - 2 * w) / 2 * x + (1 - w) * (1 - 2 * w) / 12 * x ^ 2)) - 1 / 2) =
        ((1 / 70 : ℝ) + le5_Q1_70.eval w * s + le5_Q2_70.eval w * s ^ 2) /
        (1 + (1 - 2 * w) / 2 * x + (1 - w) * (1 - 2 * w) / 12 * x ^ 2) := by
      field_simp [ne_of_gt hD22_pos]
      dsimp [x]; rw [hlam_eq, hc_eq]
      simp only [le5_Q1_70, le5_Q2_70, le5_cw, le5_1w, le5_12w, le5_lamw, PExpr.eval,
        PExpr.eval_add, PExpr.eval_sub, PExpr.eval_mul, PExpr.eval_neg]
      ring
    have hnn : 0 ≤ 1 / 70 - ((1 + lam * s) * ((1 / 2 + (1 - 2 * w) / 12 * x) /
        (1 + (1 - 2 * w) / 2 * x + (1 - w) * (1 - 2 * w) / 12 * x ^ 2)) - 1 / 2) := by
      rw [halg]; exact div_nonneg hquad hD22_pos.le
    linarith only [hnn]
  have hCd_ge : (Real.sqrt d + 1) / (2 * (d : ℝ)) + (1 - 2 * w) / 6 ≤ Cd := by
    have hlam_x_nn : 0 ≤ (1 + lam * s) / x := div_nonneg hlam_nn hx_pos.le
    have h1 : (1 - 2 * w) / 6 ≤ ((1 + lam * s) / x) * (1 / 2 - Pn) := by
      have hstep := mul_le_mul_of_nonneg_left (by linarith only [hPn_22] :
        1 / 2 - (1 / 2 + (1 - 2 * w) / 12 * x) /
          (1 + (1 - 2 * w) / 2 * x + (1 - w) * (1 - 2 * w) / 12 * x ^ 2) ≤ 1 / 2 - Pn) hlam_x_nn
      refine le_trans ?_ hstep
      have hc1 := le5_C2_c1_nonneg hw0 hw5
      have hc2 := le5_C2_c2_nonneg hw0 hw5
      have halg : ((1 + lam * s) / x) * (1 / 2 - (1 / 2 + (1 - 2 * w) / 12 * x) /
          (1 + (1 - 2 * w) / 2 * x + (1 - w) * (1 - 2 * w) / 12 * x ^ 2)) - (1 - 2 * w) / 6 =
          (1 - 2 * w) * (le5_C2_c1_pe.eval w * s + le5_C2_c2_pe.eval w * s ^ 2) /
          (1 + (1 - 2 * w) / 2 * x + (1 - w) * (1 - 2 * w) / 12 * x ^ 2) := by
        field_simp [ne_of_gt hx_pos, ne_of_gt hD22_pos]
        dsimp [x]; rw [hlam_eq, hc_eq]
        simp only [le5_C2_c1_pe, le5_C2_c2_pe, le5_cw, le5_1w, le5_12w, le5_lamw, PExpr.eval,
          PExpr.eval_add, PExpr.eval_sub, PExpr.eval_mul, PExpr.eval_neg]
        ring
      have hnn : 0 ≤ ((1 + lam * s) / x) * (1 / 2 - (1 / 2 + (1 - 2 * w) / 12 * x) /
          (1 + (1 - 2 * w) / 2 * x + (1 - w) * (1 - 2 * w) / 12 * x ^ 2)) - (1 - 2 * w) / 6 := by
        rw [halg]; exact div_nonneg (mul_nonneg h12w.le (by positivity)) hD22_pos.le
      linarith only [hnn]
    have hares : ares / 2 = (Real.sqrt d + 1) / (2 * (d : ℝ)) := by dsimp [ares]; ring
    dsimp [Cd, x] at h1 ⊢; linarith only [h1, hares]
  have hCd_sixth : (1 / 6 : ℝ) ≤ Cd := by
    have hid : (Real.sqrt d + 1) / (2 * (d : ℝ)) + (1 - 2 * w) / 6 =
        1 / 6 + (3 * Real.sqrt d + 1) / (6 * (d : ℝ)) := by dsimp [w]; field_simp [hd_ne]; ring
    have hpos : 0 ≤ (3 * Real.sqrt d + 1) / (6 * (d : ℝ)) := by positivity
    linarith only [hCd_ge, hid, hpos]
  -- Step 2: Uniform lower bounds on `y`: `-(1/15) s ≤ y` on `[0, 1/2]`, `-(1/20) s ≤ y` at `d=5`, `-(1/17) s ≤ y` for `d≥6, s∈[1/2,1]`.
  have hy_lo_half : s ≤ 1 / 2 → -(1 / 15 : ℝ) * s ≤ y := fun hs12 => by
    rw [hy_eq]
    have h1 : (1 + lam * s) * ((1 / 2 + x / 6) /
        (1 + 2 * (1 - w) / 3 * x + (1 - w) / 6 * x ^ 2)) - 1 / 2 ≤ (1 + lam * s) * Pn - 1 / 2 := by
      have hm := mul_le_mul_of_nonneg_left hPn_12 hlam_nn; linarith only [hm]
    refine le_trans ?_ h1
    have hD12_pos : 0 < 1 + 2 * (1 - w) / 3 * x + (1 - w) / 6 * x ^ 2 := by positivity
    have hu0 := le5_n1_u0_nonneg hw0 hw5
    have hu1 := le5_n1_u1_nonneg hw0 hw5
    have hds : 0 ≤ 1 / 2 - s := by linarith
    have hc2 : 0 ≤ (1 / 90 : ℝ) * (1 - w) * ((32 / 5 : ℝ) - 7 * w) ^ 2 := by positivity
    have halg : ((1 + lam * s) * ((1 / 2 + x / 6) /
        (1 + 2 * (1 - w) / 3 * x + (1 - w) / 6 * x ^ 2)) - 1 / 2) + (1 / 15 : ℝ) * s =
        s * (le5_n1_u0_pe.eval w + le5_n1_u1_pe.eval w * (1 / 2 - s) +
          ((1 / 90 : ℝ) * (1 - w) * ((32 / 5 : ℝ) - 7 * w) ^ 2) * (1 / 2 - s) ^ 2) /
        (1 + 2 * (1 - w) / 3 * x + (1 - w) / 6 * x ^ 2) := by
      field_simp [ne_of_gt hD12_pos]
      dsimp [x]; rw [hlam_eq, hc_eq]
      simp only [le5_n1_u0_pe, le5_n1_u1_pe, le5_cw, le5_1w, le5_12w, le5_lamw, PExpr.eval,
        PExpr.eval_add, PExpr.eval_sub, PExpr.eval_mul, PExpr.eval_neg]
      ring
    have hnn : 0 ≤ ((1 + lam * s) * ((1 / 2 + x / 6) /
        (1 + 2 * (1 - w) / 3 * x + (1 - w) / 6 * x ^ 2)) - 1 / 2) + (1 / 15 : ℝ) * s := by
      rw [halg]; exact div_nonneg (mul_nonneg hs0.le (by positivity)) hD12_pos.le
    linarith only [hnn]
  have hy_lo_ge6 : 6 ≤ d → 1 / 2 ≤ s → -(1 / 17 : ℝ) * s ≤ y := fun hd6 hs12 => by
    rw [hy_eq]
    have h1 : (1 + lam * s) * ((x - 1) / ((1 - w) * x ^ 2)) - 1 / 2 ≤ (1 + lam * s) * Pn - 1 / 2 := by
      have hm := mul_le_mul_of_nonneg_left hPn_0 hlam_nn; linarith only [hm]
    refine le_trans ?_ h1
    have hw6 : w ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd6)
    have hden : 0 < (1 - w) * x ^ 2 := mul_pos h1w (sq_pos_of_pos hx_pos)
    have he0 := le5_n2_e0_nonneg hw0 hw6
    have hc0 := le5_n2_c0_nonneg hw0 hw6
    have hc1 := le5_n2_c1_nonneg hw0 hw6
    have he3 : 0 ≤ le5_n2_e3.eval w := by
      simp only [le5_n2_e3, le5_1w, le5_cw, PExpr.eval, PExpr.eval_sub, PExpr.eval_mul]; positivity
    set u : ℝ := s - 1 / 2
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have h12u : 0 ≤ 1 - 2 * u := by dsimp [u]; linarith
    have halg : ((1 + lam * s) * ((x - 1) / ((1 - w) * x ^ 2)) - 1 / 2) + (1 / 17 : ℝ) * s =
        (le5_n2_e0_pe.eval w + u * (le5_n2_e3.eval w * (u - 2 / 5) ^ 2 +
          (1 - 2 * u) * le5_n2_c0_pe.eval w + (2 * u) * le5_n2_c1_pe.eval w)) / ((1 - w) * x ^ 2) := by
      field_simp [ne_of_gt hden]
      dsimp [x, u]; rw [hlam_eq, hc_eq]
      simp only [le5_n2_e0_pe, le5_n2_c0_pe, le5_n2_c1_pe, le5_n2_e0, le5_n2_e1, le5_n2_e2, le5_n2_e3,
        le5_cw, le5_1w, le5_12w, le5_lamw, PExpr.eval, PExpr.eval_add, PExpr.eval_sub, PExpr.eval_mul, PExpr.eval_neg]
      ring
    have hnn : 0 ≤ ((1 + lam * s) * ((x - 1) / ((1 - w) * x ^ 2)) - 1 / 2) + (1 / 17 : ℝ) * s := by
      rw [halg]; exact div_nonneg (by positivity) hden.le
    linarith only [hnn]
  -- Step 3: Scalar lower bounds across 5 clean `d`-buckets (`5`, `6`, `7..8`, `9..15`, `≥ 16`).
  have hB0_pos_and_scalars :
      0 < B0 - (81 / 14 : ℝ) / 70 ∧
      ((1 / 8 : ℝ) * (1 / 70 : ℝ) / (B0 - (81 / 14 : ℝ) / 70) ≤ (19 / 800 : ℝ) * (3 / 4 : ℝ) * Cd) ∧
      ((4 : ℝ) * (1 / 70 : ℝ) ^ 2 / (B0 - (81 / 14 : ℝ) / 70) ≤ (19 / 800 : ℝ) * (5 / 8 : ℝ) * Cd) ∧
      ((2 : ℝ) * (1 / 70 : ℝ) ^ 2 / (B0 - (81 / 14 : ℝ) / 70) ≤ (19 / 800 : ℝ) * (8 / 19 : ℝ) * Cd) ∧
      (((1 / 15 : ℝ) ^ 2 / 2) / (B0 + (81 / 14 : ℝ) * (1 / 30 : ℝ)) ≤ (19 / 800 : ℝ) * (5 / 8 : ℝ) * Cd) ∧
      (d = 5 → (1 / 20 : ℝ) ^ 2 / (B0 + (81 / 14 : ℝ) * (1 / 20 : ℝ)) ≤ (1 / 100 : ℝ) * Cd) ∧
      (6 ≤ d → (1 / 17 : ℝ) ^ 2 / (B0 + (81 / 14 : ℝ) * (1 / 17 : ℝ)) ≤ (1 / 100 : ℝ) * Cd) := by
    -- Helper: once `B0 ≥ b_lo` and `Cd ≥ c_lo`, all 5 rational inequalities close in 1 line of `nlinarith`!
    have hB_close : ∀ (b_lo c_lo : ℝ), b_lo ≤ B0 → c_lo ≤ Cd →
        0 < b_lo - (81 / 14 : ℝ) / 70 → 0 < c_lo →
        (1 / 560 : ℝ) ≤ (19 / 800 : ℝ) * (3 / 4 : ℝ) * c_lo * (b_lo - (81 / 14 : ℝ) / 70) →
        (1 / 1225 : ℝ) ≤ (19 / 800 : ℝ) * (5 / 8 : ℝ) * c_lo * (b_lo - (81 / 14 : ℝ) / 70) →
        (1 / 2450 : ℝ) ≤ (1 / 100 : ℝ) * c_lo * (b_lo - (81 / 14 : ℝ) / 70) →
        (1 / 450 : ℝ) ≤ (19 / 800 : ℝ) * (5 / 8 : ℝ) * c_lo * (b_lo + (81 / 14 : ℝ) * (1 / 30 : ℝ)) →
        0 < B0 - (81 / 14 : ℝ) / 70 ∧
        ((1 / 8 : ℝ) * (1 / 70 : ℝ) / (B0 - (81 / 14 : ℝ) / 70) ≤ (19 / 800 : ℝ) * (3 / 4 : ℝ) * Cd) ∧
        ((4 : ℝ) * (1 / 70 : ℝ) ^ 2 / (B0 - (81 / 14 : ℝ) / 70) ≤ (19 / 800 : ℝ) * (5 / 8 : ℝ) * Cd) ∧
        ((2 : ℝ) * (1 / 70 : ℝ) ^ 2 / (B0 - (81 / 14 : ℝ) / 70) ≤ (19 / 800 : ℝ) * (8 / 19 : ℝ) * Cd) ∧
        (((1 / 15 : ℝ) ^ 2 / 2) / (B0 + (81 / 14 : ℝ) * (1 / 30 : ℝ)) ≤ (19 / 800 : ℝ) * (5 / 8 : ℝ) * Cd) := by
      intro b_lo c_lo hb hc hbpos hcpos h1 h2 h3 h4
      have hBp : 0 < B0 - (81 / 14 : ℝ) / 70 := by linarith
      have hBp2 : 0 < B0 + (81 / 14 : ℝ) * (1 / 30 : ℝ) := by linarith
      refine ⟨hBp, ?_, ?_, ?_, ?_⟩
      · rw [div_le_iff₀ hBp]; nlinarith only [hb, hc, hbpos, hcpos, h1]
      · rw [div_le_iff₀ hBp]; nlinarith only [hb, hc, hbpos, hcpos, h2]
      · rw [div_le_iff₀ hBp]; nlinarith only [hb, hc, hbpos, hcpos, h3]
      · rw [div_le_iff₀ hBp2]; nlinarith only [hb, hc, hbpos, hcpos, h4]
    by_cases hd5eq : d = 5
    · subst hd5eq
      have hsd : (38 / 17 : ℝ) ≤ Real.sqrt (5 : ℕ) := by
        calc (38 / 17 : ℝ) = Real.sqrt ((38 / 17 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt (5 : ℕ) := Real.sqrt_le_sqrt (by norm_num)
      have hb : (163 / 476 : ℝ) ≤ B0 := by dsimp [B0]; linarith
      have hc : (72 / 170 : ℝ) ≤ Cd := by dsimp [w] at hCd_ge; norm_num at hCd_ge hsd ⊢; linarith
      have ⟨h0, h1, h2, h3, h4⟩ := hB_close (163 / 476) (72 / 170) hb hc (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      refine ⟨h0, h1, h2, h3, h4, ?_, fun h => by omega⟩
      intro _
      rw [div_le_iff₀ (by linarith)]; nlinarith only [hb, hc]
    · by_cases hd6eq : d = 6
      · subst hd6eq
        have hsd : (22 / 9 : ℝ) ≤ Real.sqrt (6 : ℕ) := by
          calc (22 / 9 : ℝ) = Real.sqrt ((22 / 9 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
            _ ≤ Real.sqrt (6 : ℕ) := Real.sqrt_le_sqrt (by norm_num)
        have hb : (139 / 252 : ℝ) ≤ B0 := by dsimp [B0]; linarith
        have hc : (43 / 108 : ℝ) ≤ Cd := by dsimp [w] at hCd_ge; norm_num at hCd_ge hsd ⊢; linarith
        have ⟨h0, h1, h2, h3, h4⟩ := hB_close (139 / 252) (43 / 108) hb hc (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        refine ⟨h0, h1, h2, h3, h4, fun h => by omega, ?_⟩
        intro _
        rw [div_le_iff₀ (by linarith)]; nlinarith only [hb, hc]
      · by_cases hd8le : d ≤ 8
        · have hd7 : (7 : ℝ) ≤ d := by exact_mod_cast (show 7 ≤ d by omega)
          have hd8 : (d : ℝ) ≤ 8 := by exact_mod_cast hd8le
          have hsd : (29 / 11 : ℝ) ≤ Real.sqrt d := by
            calc (29 / 11 : ℝ) = Real.sqrt ((29 / 11 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
              _ ≤ Real.sqrt d := Real.sqrt_le_sqrt (by linarith)
          have hw_hi : w ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) hd7
          have hb : (229 / 308 : ℝ) ≤ B0 := by dsimp [B0]; linarith
          have hc : (53 / 154 : ℝ) ≤ Cd := by
            have h1 : (29 / 11 + 1 : ℝ) / 16 ≤ (Real.sqrt d + 1) / (2 * (d : ℝ)) := by
              rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (d : ℝ))]; nlinarith only [hsd, hd8]
            linarith only [hCd_ge, h1, hw_hi]
          have ⟨h0, h1, h2, h3, h4⟩ := hB_close (229 / 308) (53 / 154) hb hc (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          refine ⟨h0, h1, h2, h3, h4, fun h => by omega, ?_⟩
          intro _
          rw [div_le_iff₀ (by linarith)]; nlinarith only [hb, hc]
        · by_cases hd15le : d ≤ 15
          · have hd9 : (9 : ℝ) ≤ d := by exact_mod_cast (show 9 ≤ d by omega)
            have hd15 : (d : ℝ) ≤ 15 := by exact_mod_cast hd15le
            have hsd : (3 : ℝ) ≤ Real.sqrt d := by
              calc (3 : ℝ) = Real.sqrt ((3 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
                _ ≤ Real.sqrt d := Real.sqrt_le_sqrt (by linarith)
            have hw_hi : w ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) hd9
            have hb : (31 / 28 : ℝ) ≤ B0 := by dsimp [B0]; linarith
            have hc : (71 / 270 : ℝ) ≤ Cd := by
              have h1 : (3 + 1 : ℝ) / 30 ≤ (Real.sqrt d + 1) / (2 * (d : ℝ)) := by
                rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (d : ℝ))]; nlinarith only [hsd, hd15]
              linarith only [hCd_ge, h1, hw_hi]
            have ⟨h0, h1, h2, h3, h4⟩ := hB_close (31 / 28) (71 / 270) hb hc (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            refine ⟨h0, h1, h2, h3, h4, fun h => by omega, ?_⟩
            intro _
            rw [div_le_iff₀ (by linarith)]; nlinarith only [hb, hc]
          · have hd16 : (16 : ℝ) ≤ d := by exact_mod_cast (show 16 ≤ d by omega)
            have hsd : (4 : ℝ) ≤ Real.sqrt d := by
              calc (4 : ℝ) = Real.sqrt ((4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
                _ ≤ Real.sqrt d := Real.sqrt_le_sqrt (by linarith)
            have hb : (59 / 28 : ℝ) ≤ B0 := by dsimp [B0]; linarith
            have ⟨h0, h1, h2, h3, h4⟩ := hB_close (59 / 28) (1 / 6) hb hCd_sixth (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            refine ⟨h0, h1, h2, h3, h4, fun h => by omega, ?_⟩
            intro _
            rw [div_le_iff₀ (by linarith)]; nlinarith only [hb, hCd_sixth]
  rcases hB0_pos_and_scalars with ⟨hB0_70, hsc_p1, hsc_p2, hsc_p3, hsc_n1, hsc_n2_5, hsc_n2_6⟩
  have hBn_pos : 0 < Bn := by rw [hBn_eq]; linarith only [hB0_70, hy_le_70]
  have hBrem_pos : 0 < B_rem := by
    have : B_rem = ((d : ℝ) - 1) * Bn := by dsimp [Bn]; field_simp [ne_of_gt hd1_pos]
    rw [this]; exact mul_pos hd1_pos hBn_pos
  have hff_rat := ff_lower_rat hs0
  have hff_819 : (8 / 19 : ℝ) ≤ (1 - Real.exp (-2 * s)) / (2 * s) :=
    (ff_lb_ge_8_div_19 hs0.le hs1).trans hff_rat
  -- Step 4: Contraction floor `(1/2000) s² ≤ (1/20) contr`.
  have hfloor : (1 / 2000 : ℝ) * s ^ 2 ≤ (1 / 20 : ℝ) * contr := by
    rw [hcontr_eq]
    have hd_frac : (4 / 5 : ℝ) ≤ ((d : ℝ) - 1) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]; linarith
    have hprod : (1 / 20 : ℝ) * (1 / 5 : ℝ) * (8 / 19 : ℝ) * (4 / 5 : ℝ) * (1 / 6 : ℝ) ≤
        (1 / 20 : ℝ) * (1 / 5 : ℝ) * ((1 - Real.exp (-2 * s)) / (2 * s)) *
          (((d : ℝ) - 1) / (d : ℝ)) * Cd := by
      have h1 : (8 / 19 : ℝ) * (4 / 5 : ℝ) ≤ ((1 - Real.exp (-2 * s)) / (2 * s)) * (((d : ℝ) - 1) / (d : ℝ)) :=
        mul_le_mul hff_819 hd_frac (by norm_num) (by linarith)
      have h2 := mul_le_mul h1 hCd_sixth (by norm_num) (by linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 8 / 19) (by norm_num : (0 : ℝ) ≤ 4 / 5)])
      nlinarith only [h2]
    have hnum : (1 / 2000 : ℝ) ≤ (1 / 20 : ℝ) * (1 / 5 : ℝ) * (8 / 19 : ℝ) * (4 / 5 : ℝ) * (1 / 6 : ℝ) := by
      norm_num
    have hrew : (1 / 20 : ℝ) * ((1 / 5 : ℝ) * ((1 - Real.exp (-2 * s)) / (2 * s)) *
        (s ^ 2 * ((d : ℝ) - 1) / (d : ℝ)) * Cd) =
        ((1 / 20 : ℝ) * (1 / 5 : ℝ) * ((1 - Real.exp (-2 * s)) / (2 * s)) *
          (((d : ℝ) - 1) / (d : ℝ)) * Cd) * s ^ 2 := by ring
    rw [hrew]; exact mul_le_mul_of_nonneg_right (hnum.trans hprod) (sq_nonneg s)
  -- Step 5: Main ratio `8 dS² (s/d) / B_rem ≤ (19/20) contr` <=> `y² / (s * Bn) ≤ (19/800) * ff * Cd`.
  have hrat : 8 * dS ^ 2 * (s / (d : ℝ)) / B_rem ≤ (19 / 20 : ℝ) * contr := by
    suffices hy_main : y ^ 2 / (s * Bn) ≤ (19 / 800 : ℝ) * ((1 - Real.exp (-2 * s)) / (2 * s)) * Cd by
      rw [hcontr_eq]
      have hfac : 0 ≤ 8 * (s ^ 2 * ((d : ℝ) - 1) / (d : ℝ)) := by positivity
      have hm := mul_le_mul_of_nonneg_left hy_main hfac
      have hlhs : 8 * (s ^ 2 * ((d : ℝ) - 1) / (d : ℝ)) * (y ^ 2 / (s * Bn)) =
          8 * dS ^ 2 * (s / (d : ℝ)) / B_rem := by
        dsimp [y, Bn]; field_simp [ne_of_gt hs0, ne_of_gt hBrem_pos, ne_of_gt hd1_pos, hd_ne]
      have hrhs : 8 * (s ^ 2 * ((d : ℝ) - 1) / (d : ℝ)) *
          ((19 / 800 : ℝ) * ((1 - Real.exp (-2 * s)) / (2 * s)) * Cd) =
          (19 / 20 : ℝ) * ((1 / 5 : ℝ) * ((1 - Real.exp (-2 * s)) / (2 * s)) *
            (s ^ 2 * ((d : ℝ) - 1) / (d : ℝ)) * Cd) := by ring
      linarith only [hm, hlhs, hrhs]
    have hCd_pos : 0 < Cd := by linarith only [hCd_sixth]
    -- Helper for negative `y`: `z ↦ z² / (B0 + K z)` is monotone increasing on `z ≥ 0`!
    have hmono_neg : ∀ {z M : ℝ}, 0 ≤ z → z ≤ M → 0 < B0 →
        z ^ 2 / (B0 + (81 / 14 : ℝ) * z) ≤ M ^ 2 / (B0 + (81 / 14 : ℝ) * M) := by
      intro z M hz hzM hB0p
      have hd1 : 0 < B0 + (81 / 14 : ℝ) * z := by linarith
      have hd2 : 0 < B0 + (81 / 14 : ℝ) * M := by linarith
      rw [div_le_div_iff₀ hd1 hd2]
      have hid : M ^ 2 * (B0 + (81 / 14 : ℝ) * z) - z ^ 2 * (B0 + (81 / 14 : ℝ) * M) =
          (M - z) * (B0 * (M + z) + (81 / 14 : ℝ) * M * z) := by ring
      have hnn : 0 ≤ (M - z) * (B0 * (M + z) + (81 / 14 : ℝ) * M * z) := by
        have : 0 ≤ M - z := by linarith
        have : 0 ≤ M := by linarith
        positivity
      linarith only [hid, hnn]
    have hB0_pos : 0 < B0 := by linarith only [hB0_70]
    rcases le_or_gt 0 y with hy0 | hy0
    · -- Case `y ≥ 0`: `Bn ≥ B0 - (81/14)/70`, split `s ≤ 1/4`, `1/4 ≤ s ≤ 1/2`, `1/2 ≤ s ≤ 1`.
      have hBn_lb : B0 - (81 / 14 : ℝ) / 70 ≤ Bn := by rw [hBn_eq]; linarith only [hy_le_70]
      rcases le_or_gt s (1 / 4) with hs14 | hs14
      · have hff34 : (3 / 4 : ℝ) ≤ (1 - Real.exp (-2 * s)) / (2 * s) :=
          (ff_lb_ge_3_div_4 hs0.le hs14).trans hff_rat
        have hy2 : y ^ 2 / s ≤ (1 / 8 : ℝ) * (1 / 70 : ℝ) := by
          rw [div_le_iff₀ hs0]; nlinarith only [hy0, hy_le_s8, hy_le_70, hs0]
        calc y ^ 2 / (s * Bn) = (y ^ 2 / s) / Bn := by ring
          _ ≤ ((1 / 8 : ℝ) * (1 / 70 : ℝ)) / (B0 - (81 / 14 : ℝ) / 70) :=
            div_le_div₀ (by norm_num) hy2 hB0_70 hBn_lb
          _ ≤ (19 / 800 : ℝ) * (3 / 4 : ℝ) * Cd := hsc_p1
          _ ≤ (19 / 800 : ℝ) * ((1 - Real.exp (-2 * s)) / (2 * s)) * Cd := by nlinarith only [hff34, hCd_pos]
      · rcases le_or_gt s (1 / 2) with hs12 | hs12
        · have hff58 : (5 / 8 : ℝ) ≤ (1 - Real.exp (-2 * s)) / (2 * s) :=
            (ff_lb_ge_5_div_8 hs0.le hs12).trans hff_rat
          have hy2 : y ^ 2 / s ≤ 4 * (1 / 70 : ℝ) ^ 2 := by
            rw [div_le_iff₀ hs0]; nlinarith only [hy0, hy_le_70, hs14]
          calc y ^ 2 / (s * Bn) = (y ^ 2 / s) / Bn := by ring
            _ ≤ (4 * (1 / 70 : ℝ) ^ 2) / (B0 - (81 / 14 : ℝ) / 70) :=
              div_le_div₀ (by norm_num) hy2 hB0_70 hBn_lb
            _ ≤ (19 / 800 : ℝ) * (5 / 8 : ℝ) * Cd := hsc_p2
            _ ≤ (19 / 800 : ℝ) * ((1 - Real.exp (-2 * s)) / (2 * s)) * Cd := by nlinarith only [hff58, hCd_pos]
        · have hy2 : y ^ 2 / s ≤ 2 * (1 / 70 : ℝ) ^ 2 := by
            rw [div_le_iff₀ hs0]; nlinarith only [hy0, hy_le_70, hs12]
          calc y ^ 2 / (s * Bn) = (y ^ 2 / s) / Bn := by ring
            _ ≤ (2 * (1 / 70 : ℝ) ^ 2) / (B0 - (81 / 14 : ℝ) / 70) :=
              div_le_div₀ (by norm_num) hy2 hB0_70 hBn_lb
            _ ≤ (19 / 800 : ℝ) * (8 / 19 : ℝ) * Cd := hsc_p3
            _ ≤ (19 / 800 : ℝ) * ((1 - Real.exp (-2 * s)) / (2 * s)) * Cd := by nlinarith only [hff_819, hCd_pos]
    · -- Case `y < 0`: write `z = -y > 0`, `Bn = B0 + (81/14) z`.
      set z : ℝ := -y
      have hz0 : 0 ≤ z := by dsimp [z]; linarith
      have hBn_z : Bn = B0 + (81 / 14 : ℝ) * z := by dsimp [z]; linarith only [hBn_eq]
      have hy2_z : y ^ 2 = z ^ 2 := by dsimp [z]; ring
      rw [hy2_z, hBn_z]
      rcases le_or_gt s (1 / 2) with hs12 | hs12
      · have hff58 : (5 / 8 : ℝ) ≤ (1 - Real.exp (-2 * s)) / (2 * s) :=
          (ff_lb_ge_5_div_8 hs0.le hs12).trans hff_rat
        have hz_ub : z ≤ (1 / 15 : ℝ) * s := by dsimp [z]; linarith only [hy_lo_half hs12]
        have h1 := hmono_neg hz0 hz_ub hB0_pos
        have h2 : ((1 / 15 : ℝ) * s) ^ 2 / (s * (B0 + (81 / 14 : ℝ) * ((1 / 15 : ℝ) * s))) ≤
            ((1 / 15 : ℝ) ^ 2 / 2) / (B0 + (81 / 14 : ℝ) * (1 / 30 : ℝ)) := by
          have hd1 : 0 < s * (B0 + (81 / 14 : ℝ) * ((1 / 15 : ℝ) * s)) := by positivity
          have hd2 : 0 < B0 + (81 / 14 : ℝ) * (1 / 30 : ℝ) := by positivity
          rw [div_le_div_iff₀ hd1 hd2]
          have hid : ((1 / 15 : ℝ) ^ 2 / 2) * (s * (B0 + (81 / 14 : ℝ) * ((1 / 15 : ℝ) * s))) -
              ((1 / 15 : ℝ) * s) ^ 2 * (B0 + (81 / 14 : ℝ) * (1 / 30 : ℝ)) =
              (1 / 450 : ℝ) * s * (1 - 2 * s) * B0 := by ring
          have h12s : 0 ≤ 1 - 2 * s := by linarith
          have hnn : 0 ≤ (1 / 450 : ℝ) * s * (1 - 2 * s) * B0 := by positivity
          linarith only [hid, hnn]
        calc z ^ 2 / (s * (B0 + (81 / 14 : ℝ) * z))
            = (z ^ 2 / (B0 + (81 / 14 : ℝ) * z)) / s := by rw [div_div, mul_comm]
          _ ≤ (((1 / 15 : ℝ) * s) ^ 2 / (B0 + (81 / 14 : ℝ) * ((1 / 15 : ℝ) * s))) / s :=
            div_le_div_of_nonneg_right h1 hs0.le
          _ = ((1 / 15 : ℝ) * s) ^ 2 / (s * (B0 + (81 / 14 : ℝ) * ((1 / 15 : ℝ) * s))) := by
            rw [div_div]; congr 1; ring
          _ ≤ ((1 / 15 : ℝ) ^ 2 / 2) / (B0 + (81 / 14 : ℝ) * (1 / 30 : ℝ)) := h2
          _ ≤ (19 / 800 : ℝ) * (5 / 8 : ℝ) * Cd := hsc_n1
          _ ≤ (19 / 800 : ℝ) * ((1 - Real.exp (-2 * s)) / (2 * s)) * Cd := by nlinarith only [hff58, hCd_pos]
      · -- `s ∈ (1/2, 1]`: split `d = 5` (`z ≤ s/20`) vs `d ≥ 6` (`z ≤ s/17`).
        have hstep_n2 : ∀ (M : ℝ), 0 < M → z ≤ M * s →
            M ^ 2 / (B0 + (81 / 14 : ℝ) * M) ≤ (1 / 100 : ℝ) * Cd →
            z ^ 2 / (s * (B0 + (81 / 14 : ℝ) * z)) ≤
              (19 / 800 : ℝ) * ((1 - Real.exp (-2 * s)) / (2 * s)) * Cd := by
          intro M hM hz_ub hsc
          have h1 := hmono_neg hz0 hz_ub hB0_pos
          have h2 : (M * s) ^ 2 / (s * (B0 + (81 / 14 : ℝ) * (M * s))) ≤ M ^ 2 / (B0 + (81 / 14 : ℝ) * M) := by
            have hd1 : 0 < s * (B0 + (81 / 14 : ℝ) * (M * s)) := by positivity
            have hd2 : 0 < B0 + (81 / 14 : ℝ) * M := by positivity
            rw [div_le_div_iff₀ hd1 hd2]
            have hid : M ^ 2 * (s * (B0 + (81 / 14 : ℝ) * (M * s))) -
                (M * s) ^ 2 * (B0 + (81 / 14 : ℝ) * M) = M ^ 2 * s * (1 - s) * B0 := by ring
            have h1s : 0 ≤ 1 - s := by linarith
            have hnn : 0 ≤ M ^ 2 * s * (1 - s) * B0 := by positivity
            linarith only [hid, hnn]
          calc z ^ 2 / (s * (B0 + (81 / 14 : ℝ) * z))
              = (z ^ 2 / (B0 + (81 / 14 : ℝ) * z)) / s := by rw [div_div, mul_comm]
            _ ≤ ((M * s) ^ 2 / (B0 + (81 / 14 : ℝ) * (M * s))) / s :=
              div_le_div_of_nonneg_right h1 hs0.le
            _ = (M * s) ^ 2 / (s * (B0 + (81 / 14 : ℝ) * (M * s))) := by rw [div_div]; congr 1; ring
            _ ≤ M ^ 2 / (B0 + (81 / 14 : ℝ) * M) := h2
            _ ≤ (1 / 100 : ℝ) * Cd := hsc
            _ = (19 / 800 : ℝ) * (8 / 19 : ℝ) * Cd := by ring
            _ ≤ (19 / 800 : ℝ) * ((1 - Real.exp (-2 * s)) / (2 * s)) * Cd := by nlinarith only [hff_819, hCd_pos]
        by_cases hd5eq : d = 5
        · subst hd5eq
          have hy5 := lemmaE_d5_neg_exact hs0.le hs1
          have hz_ub : z ≤ (1 / 20 : ℝ) * s := by
            dsimp [z, y, dS, lam]; norm_num at hy5 ⊢; linarith only [hy5]
          exact hstep_n2 (1 / 20) (by norm_num) hz_ub (hsc_n2_5 rfl)
        · have hd6 : 6 ≤ d := by omega
          have hz_ub : z ≤ (1 / 17 : ℝ) * s := by dsimp [z]; linarith only [hy_lo_ge6 hd6 hs12.le]
          exact hstep_n2 (1 / 17) (by norm_num) hz_ub (hsc_n2_6 hd6)
  exact ⟨hBrem_pos, hrat, hfloor⟩

/-! ### Part III: Zero-Gauge Universal Master Kernel (`masterP ≥ 0` on `q₁ × q₅`, 32 Leaves Total) -/

/-- Unexpanded `PExpr` for `Φ₊(σ, D) = σ² · masterP(b₂, b₄, 1/5, t, D/s₀, D) / D³` as a function of `D`. -/
private def pePhiP (b2 b4 : ℝ) (sig : PExpr) : PExpr :=
  .smul (2 * b2 - 1 / 5) sig.sq +
  (.const (4 - 3 * b4) + .smul (2 - b2 - 4 * b4) sig - .smul 6 sig.sq) * .var +
  (.const (6 * b4 - 4) + .smul (4 * (b4 + 1)) sig) * PExpr.sq .var -
  .smul (3 * b4) (PExpr.cube .var)

private lemma pePhiP_eval (b2 b4 : ℝ) (sig : PExpr) (D : ℝ) :
    (pePhiP b2 b4 sig).eval D =
      (2 * b2 - 1 / 5) * (sig.eval D) ^ 2 +
      ((4 - 3 * b4) + (2 - b2 - 4 * b4) * sig.eval D - 6 * (sig.eval D) ^ 2) * D +
      ((6 * b4 - 4) + 4 * (b4 + 1) * sig.eval D) * D ^ 2 - 3 * b4 * D ^ 3 := by
  simp only [pePhiP, PExpr.eval, PExpr.eval_add, PExpr.eval_sub, PExpr.eval_mul, PExpr.eval_neg]

/-- Unexpanded `PExpr` for `Φ₋(σ, D) = masterP(b₂, b₄, 1/5, t, -D s₀, D) / D³` at constant `σ`. -/
private def pePhiM (b2 b4 sig : ℝ) : PExpr :=
  (.const (2 * b2 - 1 / 5) - .smul 6 .var) +
  .smul sig (.var * (.const (2 - b2 - 4 * b4) + .smul (4 * (b4 + 1)) .var)) +
  .smul (sig ^ 2) (.var * (.const 1 - .var) * (.const (4 - 3 * b4) + .smul (3 * b4) .var))

private lemma pePhiM_eval (b2 b4 sig D : ℝ) :
    (pePhiM b2 b4 sig).eval D =
      ((2 * b2 - 1 / 5) - 6 * D) + D * (2 - b2 - 4 * b4 + 4 * (b4 + 1) * D) * sig +
      D * (1 - D) * (4 - 3 * b4 + 3 * b4 * D) * sig ^ 2 := by
  simp only [pePhiM, PExpr.eval, PExpr.eval_add, PExpr.eval_sub, PExpr.eval_mul, PExpr.eval_neg]; ring

/-- Unexpanded `PExpr` for `(D - 1) · Φ₋((9/20)/(D - 1), D)` (degree 2 in `D`!). -/
private def pePhiM_hyp (b2 b4 : ℝ) : PExpr :=
  (.var - .const 1) * (.const (2 * b2 - 1 / 5) - .smul 6 .var) +
  .smul (9 / 20) (.var * (.const (2 - b2 - 4 * b4) + .smul (4 * (b4 + 1)) .var)) -
  .smul (81 / 400) (.var * (.const (4 - 3 * b4) + .smul (3 * b4) .var))

private lemma pePhiM_hyp_eval (b2 b4 D : ℝ) :
    (pePhiM_hyp b2 b4).eval D =
      (D - 1) * ((2 * b2 - 1 / 5) - 6 * D) +
      (9 / 20 : ℝ) * D * (2 - b2 - 4 * b4 + 4 * (b4 + 1) * D) -
      (81 / 400 : ℝ) * D * (4 - 3 * b4 + 3 * b4 * D) := by
  simp only [pePhiM_hyp, PExpr.eval, PExpr.eval_add, PExpr.eval_sub, PExpr.eval_mul, PExpr.eval_neg]; ring

/-- Unexpanded pure-rational `PExpr` builders for `A3`: `P(√2(1 - δ), √2(1 - δ - 2w), 1 + 2w²)`. -/
private def peA3_D : PExpr := .const 1 + .smul 2 (PExpr.sq .var)
private def peA3_sw : PExpr := .const 1 - .smul 2 .var
private def peA3_q0 (b2 b4 : ℝ) : PExpr :=
  .smul (2 * b2 - 1 / 5) peA3_D.cube - .smul (6 * b4) peA3_D.pow4 -
  .smul (24 * (b4 - 1)) (peA3_D.cube * peA3_sw) +
  .smul 2 ((.smul (12 * b4) peA3_D.cube - .smul (b2 + 12 * (b4 - 1)) peA3_D.sq) * peA3_sw.sq) +
  .smul (4 * (4 * b4 - 2)) (peA3_D * (.smul 2 peA3_D + .const 1) * peA3_sw.cube) -
  .smul (4 * b4) ((.smul 3 peA3_D.sq + .smul 2 peA3_D + .const 1) * peA3_sw.pow4)
private def peA3_q1 (b2 b4 : ℝ) : PExpr :=
  .smul (24 * (b4 - 1)) (peA3_D.cube * (.const 1 + peA3_sw)) -
  .smul 4 ((.smul (12 * b4) peA3_D.cube - .smul b2 peA3_D.sq) * peA3_sw) +
  .smul (48 * (b4 - 1)) (peA3_D.sq * peA3_sw * (.const 1 + peA3_sw)) -
  .smul (4 * (4 * b4 - 2)) (peA3_D * (.smul 2 peA3_D + .const 1) * peA3_sw.sq * (peA3_sw + .const 3)) +
  .smul (16 * b4) ((.smul 3 peA3_D.sq + .smul 2 peA3_D + .const 1) * peA3_sw.cube)
private def peA3_q2 (b2 b4 : ℝ) : PExpr :=
  -.smul (24 * (b4 - 1)) peA3_D.cube +
  .smul 2 (.smul (12 * b4) peA3_D.cube - .smul b2 peA3_D.sq) -
  .smul (24 * (b4 - 1)) (peA3_D.sq * (peA3_sw.sq + .smul 4 peA3_sw + .const 1)) +
  .smul (12 * (4 * b4 - 2)) (peA3_D * (.smul 2 peA3_D + .const 1) * peA3_sw * (peA3_sw + .const 1)) -
  .smul (24 * b4) ((.smul 3 peA3_D.sq + .smul 2 peA3_D + .const 1) * peA3_sw.sq)
private def peA3_q3 (b4 : ℝ) : PExpr :=
  -.smul 16 (.var * (.smul (8 - 4 * b4) (PExpr.cube .var) + .smul (6 - 4 * b4) (PExpr.sq .var) +
    .smul 4 .var + .const 3))
private def peA3_qend (b2 b4 : ℝ) : PExpr :=
  peA3_q1 b2 b4 + .smul 2 ((.const 1 - .var) * peA3_q2 b2 b4) +
  .smul 4 (PExpr.sq (.const 1 - .var) * peA3_q3 b4)

private def a3_q0_fn (b2 b4 w : ℝ) : ℝ := (peA3_q0 b2 b4).eval w
private def a3_q1_fn (b2 b4 w : ℝ) : ℝ := (peA3_q1 b2 b4).eval w
private def a3_q2_fn (b2 b4 w : ℝ) : ℝ := (peA3_q2 b2 b4).eval w
private def a3_q3_fn (b4 w : ℝ) : ℝ := (peA3_q3 b4).eval w

private lemma peA3_q0_eval (b2 b4 w : ℝ) : (peA3_q0 b2 b4).eval w = a3_q0_fn b2 b4 w := rfl
private lemma peA3_q1_eval (b2 b4 w : ℝ) : (peA3_q1 b2 b4).eval w = a3_q1_fn b2 b4 w := rfl
private lemma peA3_qend_eval (b2 b4 w : ℝ) :
    (peA3_qend b2 b4).eval w =
      a3_q1_fn b2 b4 w + 2 * (1 - w) * a3_q2_fn b2 b4 w + 4 * (1 - w) ^ 2 * a3_q3_fn b4 w := by
  simp only [peA3_qend, a3_q1_fn, a3_q2_fn, a3_q3_fn, PExpr.eval, PExpr.eval_add, PExpr.eval_sub, PExpr.eval_mul]
  ring

/-- Exact pure-rational expansion of `masterP b2 b4 (1/5) (√2 (1 - δ)) (√2 (1 - δ - 2 w)) (1 + 2 w²)`. -/
private lemma masterP_a3_expand (b2 b4 w δ : ℝ) :
    masterP b2 b4 (1 / 5 : ℝ) (Real.sqrt 2 * (1 - δ)) (Real.sqrt 2 * (1 - δ - 2 * w)) (1 + 2 * w ^ 2) =
      a3_q0_fn b2 b4 w + δ * (a3_q1_fn b2 b4 w + δ * a3_q2_fn b2 b4 w + δ ^ 2 * a3_q3_fn b4 w +
        δ ^ 3 * (16 * w ^ 2 * ((2 - b4) * w ^ 2 + 1))) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h4 : Real.sqrt 2 ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, h2]; norm_num
  unfold masterP a3_q0_fn a3_q1_fn a3_q2_fn a3_q3_fn
  simp only [peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_D, peA3_sw,
    PExpr.eval, PExpr.eval_add, PExpr.eval_sub, PExpr.eval_mul, PExpr.eval_neg]
  ring_nf
  rw [h2, h4]; ring

set_option maxHeartbeats 800000 in
-- unified multi-branch master kernel proof
/-- **Universal Zero-Gauge Master Kernel Theorem on `q₁ × q₅`:**
Unifies ALL 4 vertices (`V₀..V₃`) with ZERO gauge (`g = e = 0`), ZERO `POS` pockets,
ZERO `NEG` bands, and ZERO `(x, y)` quadratic elimination! -/
private lemma masterP_nonneg_q1_q5_of_pieces {b2 b4 t x y : ℝ}
    (hb4_lo : 1 ≤ b4) (hb4_hi : b4 ≤ 4 / 3) (hb2_hi : b2 ≤ 66 / 10)
    (hA2 : 0 ≤ 2 * b2 - 1 / 5 - 9 * b4)
    (hC1_v2 : 0 ≤ (21 / 2 : ℝ) * b4 - b2 - 12 * (b4 - 1))
    (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 1 + t * x - x ^ 2) (hy : 0 ≤ 1 / 5 + t / Real.sqrt 5 * y - y ^ 2)
    (hFsq : ∀ D : ℝ, 11 / 20 ≤ D → D ≤ 29 / 20 →
      0 ≤ 2 * b2 - 1 / 5 - 6 * b4 * D - 3 * (b4 - 1) * (29 / 3 - (20 / 3 : ℝ) * D))
    (hFe0 : ∀ D : ℝ, 11 / 20 ≤ D → D ≤ 29 / 20 → 0 ≤ (2 * b2 - 1 / 5) * D - 6 * b4 * D ^ 2)
    (hFe2 : ∀ D : ℝ, 11 / 20 ≤ D → D ≤ 23 / 20 →
      0 ≤ (2 * b2 - 1 / 5) * D - 6 * b4 * D ^ 2 + (1 / 2 : ℝ) * (12 * (2 - b4) * D - b2 - 12 * (b4 - 1)))
    (hFeB : ∀ D : ℝ, 23 / 20 ≤ D → D ≤ 29 / 20 →
      0 ≤ (2 * b2 - 1 / 5) * D - 6 * b4 * D ^ 2 +
        ((29 - 20 * D) / 12) * (12 * (2 - b4) * D - b2 - 6 * (b4 - 1) * ((29 - 20 * D) / 3)))
    (hPhiP1 : ∀ D : ℝ, 11 / 20 ≤ D → D ≤ 28 / 25 →
      0 ≤ (2 * b2 - 1 / 5) * (4 / 15 : ℝ) ^ 2 +
        ((4 - 3 * b4) + (2 - b2 - 4 * b4) * (4 / 15 : ℝ) - 6 * (4 / 15 : ℝ) ^ 2) * D +
        ((6 * b4 - 4) + 4 * (b4 + 1) * (4 / 15 : ℝ)) * D ^ 2 - 3 * b4 * D ^ 3)
    (hPhiP2 : ∀ D : ℝ, 28 / 25 ≤ D → D ≤ 29 / 20 →
      0 ≤ (2 * b2 - 1 / 5) * ((20 / 9 : ℝ) * (D - 1)) ^ 2 +
        ((4 - 3 * b4) + (2 - b2 - 4 * b4) * ((20 / 9 : ℝ) * (D - 1)) -
          6 * ((20 / 9 : ℝ) * (D - 1)) ^ 2) * D +
        ((6 * b4 - 4) + 4 * (b4 + 1) * ((20 / 9 : ℝ) * (D - 1))) * D ^ 2 - 3 * b4 * D ^ 3)
    (hdPhiP : ∀ D : ℝ, 11 / 20 ≤ D → D ≤ 29 / 20 →
      0 ≤ 2 * ((2 * b2 - 1 / 5) - 6 * D) * (4 / 15 : ℝ) + D * (2 - b2 - 4 * b4 + 4 * (b4 + 1) * D))
    (hPhiM_le1 : ∀ D : ℝ, 11 / 20 ≤ D → D ≤ 1 →
      0 ≤ ((2 * b2 - 1 / 5) - 6 * D) + D * (2 - b2 - 4 * b4 + 4 * (b4 + 1) * D) * (4 / 15 : ℝ) ∧
      0 ≤ ((2 * b2 - 1 / 5) - 6 * D) + D * (2 - b2 - 4 * b4 + 4 * (b4 + 1) * D) * (1 : ℝ))
    (hPhiM1 : ∀ D : ℝ, 1 ≤ D → D ≤ 43 / 16 →
      0 ≤ ((2 * b2 - 1 / 5) - 6 * D) + D * (2 - b2 - 4 * b4 + 4 * (b4 + 1) * D) * (4 / 15 : ℝ) +
        D * (1 - D) * (4 - 3 * b4 + 3 * b4 * D) * (4 / 15 : ℝ) ^ 2)
    (hPhiM2 : ∀ D : ℝ, 1 ≤ D → D ≤ 29 / 20 →
      0 ≤ ((2 * b2 - 1 / 5) - 6 * D) + D * (2 - b2 - 4 * b4 + 4 * (b4 + 1) * D) * (1 : ℝ) +
        D * (1 - D) * (4 - 3 * b4 + 3 * b4 * D) * (1 : ℝ) ^ 2)
    (hPhiM3 : ∀ D : ℝ, 29 / 20 ≤ D → D ≤ 43 / 16 →
      0 ≤ (D - 1) * ((2 * b2 - 1 / 5) - 6 * D) +
        (9 / 20 : ℝ) * D * (2 - b2 - 4 * b4 + 4 * (b4 + 1) * D) -
        (81 / 400 : ℝ) * D * (4 - 3 * b4 + 3 * b4 * D))
    (hA3_q0 : ∀ w : ℝ, 1 / 2 ≤ w → w ≤ 12 / 13 → 0 ≤ a3_q0_fn b2 b4 w)
    (hA3_q1 : ∀ w : ℝ, 1 / 2 ≤ w → w ≤ 12 / 13 → 0 ≤ a3_q1_fn b2 b4 w)
    (hA3_qend : ∀ w : ℝ, 1 / 2 ≤ w → w ≤ 12 / 13 →
      0 ≤ a3_q1_fn b2 b4 w + 2 * (1 - w) * a3_q2_fn b2 b4 w + 4 * (1 - w) ^ 2 * a3_q3_fn b4 w) :
    0 ≤ masterP b2 b4 (1 / 5 : ℝ) t (t - x - y) (1 + x * y) := by
  -- Universal `q₁ × q₅` geometry (no sign split needed!).
  set s0 : ℝ := asymS0 t with hs0_def
  set σ : ℝ := s0 ^ 2
  set D : ℝ := 1 + x * y
  set v : ℝ := t - x - y
  have ⟨hs0_lo, hs0_le1, hs0_pos, hts0_eq, hs0_inv⟩ := asymS0_props ht0 ht2
  rw [← hs0_def] at hs0_lo hs0_le1 hs0_pos hts0_eq hs0_inv
  have hs0_ne : s0 ≠ 0 := ne_of_gt hs0_pos
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hinv5 : 1 / Real.sqrt 5 ≤ 9 / 20 := by
    rw [div_le_iff₀ hs5_pos]
    have : (20 / 9 : ℝ) ≤ Real.sqrt 5 := by
      calc (20 / 9 : ℝ) = Real.sqrt ((20 / 9 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt 5 := Real.sqrt_le_sqrt (by norm_num)
    linarith
  have ⟨hx_lo, hx_hi⟩ := q1_bounds_s0 ht0 ht2 hx
  have ⟨hy_lo, hy_hi⟩ := q5_bounds_s0 ht0 ht2 hy
  rw [← hs0_def] at hx_lo hx_hi hy_lo hy_hi
  have hσ_le1 : σ ≤ 1 := by dsimp [σ]; nlinarith only [hs0_pos, hs0_le1]
  have hσ_lo : (4 / 15 : ℝ) ≤ σ := by
    -- `s0 ≥ 517/1000` ⇒ `s0² ≥ 267289/1000000 > 4/15`!
    dsimp [σ]; nlinarith only [hs0_lo]
  have hσ_pos : 0 < σ := by linarith
  have ht2_sig : t ^ 2 = (1 - σ) ^ 2 / σ := by
    rw [hts0_eq]; dsimp [σ]; field_simp [hs0_ne]
  have hσ_lin : σ ≤ 1 - t ^ 2 / 3 := by
    rw [ht2_sig, div_div, mul_comm σ 3]
    have hid : (1 - (1 - σ) ^ 2 / (3 * σ)) - σ = (1 - σ) * (4 * σ - 1) / (3 * σ) := by
      field_simp [ne_of_gt hσ_pos]; ring
    have hnn : 0 ≤ (1 - σ) * (4 * σ - 1) / (3 * σ) := by
      have : 0 ≤ 1 - σ := by linarith
      have : 0 ≤ 4 * σ - 1 := by linarith
      positivity
    linarith only [hid, hnn]
  -- Universal 1-line `y` bounds `y ≤ 1/s0` and `-s0 ≤ y` (since `√5 > 1`):
  have hs5_ge1 : (1 : ℝ) ≤ Real.sqrt 5 := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt 5 := Real.sqrt_le_sqrt (by norm_num)
  have hy_s0_le : y * s0 ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hy_hi hs0_pos.le
    have h2 : 1 / (Real.sqrt 5 * s0) * s0 = 1 / Real.sqrt 5 := by field_simp [hs0_ne, ne_of_gt hs5_pos]
    linarith only [h1, h2, hinv5]
  have hy_s0_ge : -s0 ≤ y := by
    have h1 : -s0 ≤ -s0 / Real.sqrt 5 := by
      rw [le_div_iff₀ hs5_pos]; nlinarith only [hs0_pos, hs5_ge1]
    linarith only [h1, hy_lo]
  -- Universal 1-line `D` bounds: `11/20 ≤ D ≤ 1 + (9/20)/σ ≤ 43/16`!
  have hD_lo : (11 / 20 : ℝ) ≤ D := by
    have hxy_ge : -(9 / 20 : ℝ) ≤ x * y := by
      rcases le_or_gt 0 x with hx0 | hx0
      · rcases le_or_gt 0 y with hy0 | hy0
        · linarith [mul_nonneg hx0 hy0]
        · have h1 : (1 / s0) * (-s0 / Real.sqrt 5) ≤ x * y := by
            have ha := mul_le_mul_of_nonneg_left hy_lo hx0
            have hb := mul_le_mul_of_nonpos_right hx_hi
              (div_nonpos_of_nonpos_of_nonneg (show -s0 ≤ 0 by linarith) hs5_pos.le)
            linarith only [ha, hb]
          have h2 : (1 / s0) * (-s0 / Real.sqrt 5) = -(1 / Real.sqrt 5) := by
            field_simp [hs0_ne, ne_of_gt hs5_pos]
          linarith only [h1, h2, hinv5]
      · rcases le_or_gt 0 y with hy0 | hy0
        · have h1 : (-s0) * (1 / (Real.sqrt 5 * s0)) ≤ x * y := by
            have ha := mul_le_mul_of_nonneg_right hx_lo hy0
            have hb := mul_le_mul_of_nonpos_left hy_hi (by linarith : -s0 ≤ 0)
            linarith only [ha, hb]
          have h2 : (-s0) * (1 / (Real.sqrt 5 * s0)) = -(1 / Real.sqrt 5) := by
            field_simp [hs0_ne, ne_of_gt hs5_pos]
          linarith only [h1, h2, hinv5]
        · linarith [mul_pos_of_neg_of_neg hx0 hy0]
    dsimp [D]; linarith only [hxy_ge]
  have hD_pos : 0 < D := by linarith only [hD_lo]
  have hD_hi_sig : D ≤ 1 + (9 / 20 : ℝ) / σ := by
    have hxy_le : x * y ≤ (9 / 20 : ℝ) / σ := by
      rcases le_or_gt 0 x with hx0 | hx0
      · rcases le_or_gt 0 y with hy0 | hy0
        · have h1 : x * y ≤ (1 / s0) * (1 / (Real.sqrt 5 * s0)) :=
            mul_le_mul hx_hi hy_hi hy0 (by positivity)
          have h2 : (1 / s0) * (1 / (Real.sqrt 5 * s0)) = (1 / Real.sqrt 5) / σ := by
            dsimp [σ]; field_simp [hs0_ne, ne_of_gt hs5_pos]
          have h3 : (1 / Real.sqrt 5) / σ ≤ (9 / 20 : ℝ) / σ :=
            div_le_div_of_nonneg_right hinv5 hσ_pos.le
          linarith only [h1, h2, h3]
        · have : x * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx0 hy0.le
          have : 0 ≤ (9 / 20 : ℝ) / σ := by positivity
          linarith
      · rcases le_or_gt 0 y with hy0 | hy0
        · have : x * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx0.le hy0
          have : 0 ≤ (9 / 20 : ℝ) / σ := by positivity
          linarith
        · have h1 : x * y ≤ s0 * (s0 / Real.sqrt 5) := by
            have hm := mul_le_mul (show -x ≤ s0 by linarith)
              (show -y ≤ s0 / Real.sqrt 5 by rw [neg_div] at hy_lo; linarith only [hy_lo])
              (by linarith) hs0_pos.le
            linarith only [hm]
          have h2 : s0 * (s0 / Real.sqrt 5) = σ * (1 / Real.sqrt 5) := by dsimp [σ]; ring
          have h3 : σ * (1 / Real.sqrt 5) ≤ (9 / 20 : ℝ) / σ := by
            have hinv_nn : 0 ≤ 1 / Real.sqrt 5 := by positivity
            have hσ2 : σ ^ 2 ≤ 1 := by nlinarith only [hσ_pos, hσ_le1]
            rw [le_div_iff₀ hσ_pos]; nlinarith only [hinv5, hinv_nn, hσ2]
          linarith only [h1, h2, h3]
    dsimp [D]; linarith only [hxy_le]
  have hD_hi_abs : D ≤ 43 / 16 := by
    have h1 : (9 / 20 : ℝ) / σ ≤ (9 / 20 : ℝ) / (4 / 15 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hσ_lo
    linarith only [hD_hi_sig, h1]
  -- Universal 1-line `v` bounds: `-D * s0 ≤ v ≤ D / s0` (holds for ALL signs of `x, y`!!).
  have hv_lo : -D * s0 ≤ v := by
    have hid : v + D * s0 = (1 / s0 - x) * (1 - y * s0) := by
      dsimp [v, D]; rw [hts0_eq]; field_simp [hs0_ne]; ring
    have hnn : 0 ≤ (1 / s0 - x) * (1 - y * s0) := mul_nonneg (by linarith) (by linarith)
    linarith only [hid, hnn]
  have hv_hi : v ≤ D / s0 := by
    have hid : D / s0 - v = (s0 + x) * (1 + y / s0) := by
      dsimp [v, D]; rw [hts0_eq]; field_simp [hs0_ne]; ring
    have h1 : 0 ≤ s0 + x := by linarith only [hx_lo]
    have h2 : 0 ≤ 1 + y / s0 := by
      have : -1 ≤ y / s0 := by rw [le_div_iff₀ hs0_pos]; linarith only [hy_s0_ge]
      linarith
    have hnn : 0 ≤ (s0 + x) * (1 + y / s0) := mul_nonneg h1 h2
    linarith only [hid, hnn]
  -- Now prove `Phi_-(σ, D) ≥ 0` (used for `v = -D s0`) and `Phi_+(σ, D) ≥ 0` (used for `v = D / s0`)!
  have hP_neg_end : 0 ≤ masterP b2 b4 (1 / 5 : ℝ) t (-D * s0) D := by
    have hid : masterP b2 b4 (1 / 5 : ℝ) t (-D * s0) D =
        D ^ 3 * (((2 * b2 - 1 / 5) - 6 * D) + D * (2 - b2 - 4 * b4 + 4 * (b4 + 1) * D) * σ +
          D * (1 - D) * (4 - 3 * b4 + 3 * b4 * D) * σ ^ 2) := by
      unfold masterP; rw [hts0_eq]; dsimp [σ]; field_simp [hs0_ne]; ring
    rw [hid]
    refine mul_nonneg (by positivity) ?_
    rcases le_or_gt D 1 with hD1 | hD1
    · -- `D ∈ [11/20, 1]`: `A_m(D) ≥ 0`, drop `A_m σ² ≥ 0`, linear in `σ ∈ [4/15, 1]`!
      have hAm : 0 ≤ D * (1 - D) * (4 - 3 * b4 + 3 * b4 * D) * σ ^ 2 := by
        have : 0 ≤ 1 - D := by linarith
        have : 0 ≤ 4 - 3 * b4 + 3 * b4 * D := by nlinarith only [hb4_lo, hb4_hi, hD_lo]
        positivity
      have ⟨hlin_lo, hlin_hi⟩ := hPhiM_le1 D hD_lo hD1
      have hlin : 0 ≤ ((2 * b2 - 1 / 5) - 6 * D) + D * (2 - b2 - 4 * b4 + 4 * (b4 + 1) * D) * σ := by
        have h := quad_concave_nonneg (c0 := (2 * b2 - 1 / 5) - 6 * D)
          (c1 := D * (2 - b2 - 4 * b4 + 4 * (b4 + 1) * D)) (c2 := 0)
          hσ_lo hσ_le1 le_rfl (by linarith only [hlin_lo]) (by linarith only [hlin_hi])
        linarith only [h]
      linarith only [hlin, hAm]
    · -- `D ∈ (1, 43/16]`: `A_m(D) ≤ 0`, concave quadratic in `σ ∈ [4/15, min(1, (9/20)/(D-1))]`!
      have hAm_np : D * (1 - D) * (4 - 3 * b4 + 3 * b4 * D) ≤ 0 := by
        have h1 : 1 - D ≤ 0 := by linarith
        have h2 : 0 ≤ 4 - 3 * b4 + 3 * b4 * D := by nlinarith only [hb4_lo, hb4_hi, hD1]
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hD_pos.le h1) h2
      have hfa := hPhiM1 D hD1.le hD_hi_abs
      rcases le_or_gt D (29 / 20) with hDmid | hDmid
      · exact quad_concave_nonneg hσ_lo hσ_le1 hAm_np hfa (hPhiM2 D hD1.le hDmid)
      · have hσ_hyp : σ ≤ (9 / 20 : ℝ) / (D - 1) := by
          rw [le_div_iff₀ (by linarith : 0 < D - 1)]
          have h1 : (D - 1) * σ ≤ (9 / 20 : ℝ) := by
            have := mul_le_mul_of_nonneg_right (by linarith only [hD_hi_sig] : D - 1 ≤ (9 / 20 : ℝ) / σ) hσ_pos.le
            have hsimp : (9 / 20 : ℝ) / σ * σ = 9 / 20 := by field_simp [ne_of_gt hσ_pos]
            linarith only [this, hsimp]
          linarith only [h1]
        have hfb : 0 ≤ ((2 * b2 - 1 / 5) - 6 * D) +
            D * (2 - b2 - 4 * b4 + 4 * (b4 + 1) * D) * ((9 / 20 : ℝ) / (D - 1)) +
            D * (1 - D) * (4 - 3 * b4 + 3 * b4 * D) * ((9 / 20 : ℝ) / (D - 1)) ^ 2 := by
          have h3 := hPhiM3 D hDmid.le hD_hi_abs
          have hDm1 : 0 < D - 1 := by linarith
          have hrew : ((2 * b2 - 1 / 5) - 6 * D) +
              D * (2 - b2 - 4 * b4 + 4 * (b4 + 1) * D) * ((9 / 20 : ℝ) / (D - 1)) +
              D * (1 - D) * (4 - 3 * b4 + 3 * b4 * D) * ((9 / 20 : ℝ) / (D - 1)) ^ 2 =
              ((D - 1) * ((2 * b2 - 1 / 5) - 6 * D) +
                (9 / 20 : ℝ) * D * (2 - b2 - 4 * b4 + 4 * (b4 + 1) * D) -
                (81 / 400 : ℝ) * D * (4 - 3 * b4 + 3 * b4 * D)) / (D - 1) := by
            field_simp [ne_of_gt hDm1]; ring
          rw [hrew]; exact div_nonneg h3 hDm1.le
        exact quad_concave_nonneg hσ_lo hσ_hyp hAm_np hfa hfb
  -- Split by the sign of `v`: `0 ≤ v` vs `v < 0`.
  rcases le_or_gt 0 v with hv0 | hv0
  · -- **Branch `v ≥ 0`:** either `x ≥ 0 ∧ y ≥ 0` (`POS`, 5-line algebra!) or `x ≤ 0 ∨ y ≤ 0` (`D ≤ 1 + (9/20) σ`).
    by_cases hpos_xy : 0 ≤ x ∧ 0 ≤ y
    · -- **Case 1 (`POS`, `v ≥ 0`): 5-LINE PURE ALGEBRA!**
      rcases hpos_xy with ⟨hx0, hy0⟩
      have hD1 : 1 ≤ D := by dsimp [D]; nlinarith only [mul_nonneg hx0 hy0]
      have hv_le_t : v ≤ t := by dsimp [v]; linarith
      have h4D : 4 * (D - 1) ≤ (t - v) ^ 2 := by
        have hid : (t - v) ^ 2 - 4 * (D - 1) = (x - y) ^ 2 := by dsimp [v, D]; ring
        linarith only [hid, sq_nonneg (x - y)]
      have hc34 : 0 ≤ (4 * b4 - 2) * D * (2 * D + 1) * t * v ^ 3 - b4 * (3 * D ^ 2 + 2 * D + 1) * v ^ 4 := by
        have hfac : (4 * b4 - 2) * D * (2 * D + 1) * t - b4 * (3 * D ^ 2 + 2 * D + 1) * v ≥
            t * ((5 * b4 - 4) * (D ^ 2 - 1) + 2 * (b4 - 1) * (D - 1) + 6 * (b4 - 1)) := by
          have h1 : b4 * (3 * D ^ 2 + 2 * D + 1) * v ≤ b4 * (3 * D ^ 2 + 2 * D + 1) * t :=
            mul_le_mul_of_nonneg_left hv_le_t (by positivity)
          have hid : (4 * b4 - 2) * D * (2 * D + 1) * t - b4 * (3 * D ^ 2 + 2 * D + 1) * t =
              t * ((5 * b4 - 4) * (D ^ 2 - 1) + 2 * (b4 - 1) * (D - 1) + 6 * (b4 - 1)) := by ring
          linarith only [h1, hid]
        have hinner : 0 ≤ (5 * b4 - 4) * (D ^ 2 - 1) + 2 * (b4 - 1) * (D - 1) + 6 * (b4 - 1) := by
          have : 0 ≤ D - 1 := by linarith
          have : 0 ≤ D ^ 2 - 1 := by nlinarith only [hD1]
          have : 0 ≤ b4 - 1 := by linarith
          have : 0 ≤ 5 * b4 - 4 := by linarith
          positivity
        have hge : 0 ≤ (4 * b4 - 2) * D * (2 * D + 1) * t - b4 * (3 * D ^ 2 + 2 * D + 1) * v :=
          le_trans (mul_nonneg ht0 hinner) hfac
        have hmul := mul_nonneg (pow_nonneg hv0 3) hge
        linarith only [hmul]
      have hD_sub : -6 * b4 * D ≥ -6 * b4 * (1 + t ^ 2 / 4 - t * v / 2 + v ^ 2 / 4) := by
        nlinarith only [h4D, hb4_lo]
      have hD3_sub : D ^ 3 * ((2 * b2 - 1 / 5) - 6 * b4 * D) ≥
          D ^ 3 * ((2 * b2 - 1 / 5 - 6 * b4 * (1 + t ^ 2 / 4)) + 3 * b4 * t * v - (3 / 2 : ℝ) * b4 * v ^ 2) := by
        have hm := mul_le_mul_of_nonneg_left hD_sub (by positivity : 0 ≤ D ^ 3)
        linarith only [hm]
      have h1 : 0 ≤ 2 * b2 - 1 / 5 - 6 * b4 * (1 + t ^ 2 / 4) := by nlinarith only [hA2, ht2, hb4_lo]
      have h2 : 0 ≤ 3 * (4 - 3 * b4) * D ^ 3 * t * v := by
        have : 0 ≤ 4 - 3 * b4 := by linarith
        positivity
      have h3 : 0 ≤ D ^ 2 * ((21 / 2 : ℝ) * b4 * D - b2 - 6 * (b4 - 1) * t ^ 2) * v ^ 2 := by
        have hc : 0 ≤ (21 / 2 : ℝ) * b4 * D - b2 - 6 * (b4 - 1) * t ^ 2 := by
          nlinarith only [hC1_v2, hD1, ht2, hb4_lo]
        positivity
      have hid : masterP b2 b4 (1 / 5 : ℝ) t v D -
          (D ^ 3 * ((2 * b2 - 1 / 5 - 6 * b4 * (1 + t ^ 2 / 4)) + 3 * b4 * t * v - (3 / 2 : ℝ) * b4 * v ^ 2) -
            12 * (b4 - 1) * D ^ 3 * t * v + (12 * b4 * D ^ 3 - b2 * D ^ 2 - 6 * (b4 - 1) * D ^ 2 * t ^ 2) * v ^ 2 +
            ((4 * b4 - 2) * D * (2 * D + 1) * t * v ^ 3 - b4 * (3 * D ^ 2 + 2 * D + 1) * v ^ 4)) =
          D ^ 3 * ((2 * b2 - 1 / 5) - 6 * b4 * D) -
          D ^ 3 * ((2 * b2 - 1 / 5 - 6 * b4 * (1 + t ^ 2 / 4)) + 3 * b4 * t * v - (3 / 2 : ℝ) * b4 * v ^ 2) := by
        unfold masterP; ring
      have hsum_nn : 0 ≤ D ^ 3 * (2 * b2 - 1 / 5 - 6 * b4 * (1 + t ^ 2 / 4)) +
          3 * (4 - 3 * b4) * D ^ 3 * t * v +
          D ^ 2 * ((21 / 2 : ℝ) * b4 * D - b2 - 6 * (b4 - 1) * t ^ 2) * v ^ 2 := by
        have h1' : 0 ≤ D ^ 3 * (2 * b2 - 1 / 5 - 6 * b4 * (1 + t ^ 2 / 4)) := by positivity
        linarith only [h1', h2, h3]
      have hrew : D ^ 3 * ((2 * b2 - 1 / 5 - 6 * b4 * (1 + t ^ 2 / 4)) + 3 * b4 * t * v - (3 / 2 : ℝ) * b4 * v ^ 2) -
          12 * (b4 - 1) * D ^ 3 * t * v + (12 * b4 * D ^ 3 - b2 * D ^ 2 - 6 * (b4 - 1) * D ^ 2 * t ^ 2) * v ^ 2 =
          D ^ 3 * (2 * b2 - 1 / 5 - 6 * b4 * (1 + t ^ 2 / 4)) +
          3 * (4 - 3 * b4) * D ^ 3 * t * v +
          D ^ 2 * ((21 / 2 : ℝ) * b4 * D - b2 - 6 * (b4 - 1) * t ^ 2) * v ^ 2 := by ring
      linarith only [hid, hD3_sub, hsum_nn, hrew, hc34]
    · -- **Case 2 (`v ≥ 0`, `¬(x ≥ 0 ∧ y ≥ 0)` — covers all `OPP (v ≥ 0)` and all `NEG`!):**
      have hD_low_sig : D ≤ 1 + (9 / 20 : ℝ) * σ := by
        have hxy_le : x * y ≤ (9 / 20 : ℝ) * σ := by
          rcases le_or_gt 0 x with hx0 | hx0
          · have hy0 : y < 0 := by
              by_contra hyge; push Not at hyge; exact hpos_xy ⟨hx0, hyge⟩
            have : x * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx0 hy0.le
            have : 0 ≤ (9 / 20 : ℝ) * σ := by positivity
            linarith
          · rcases le_or_gt 0 y with hy0 | hy0
            · have : x * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx0.le hy0
              have : 0 ≤ (9 / 20 : ℝ) * σ := by positivity
              linarith
            · have h1 : x * y ≤ s0 * (s0 / Real.sqrt 5) := by
                have hm := mul_le_mul (show -x ≤ s0 by linarith)
                  (show -y ≤ s0 / Real.sqrt 5 by rw [neg_div] at hy_lo; linarith only [hy_lo])
                  (by linarith) hs0_pos.le
                linarith only [hm]
              have h2 : s0 * (s0 / Real.sqrt 5) = σ * (1 / Real.sqrt 5) := by dsimp [σ]; ring
              nlinarith only [h1, h2, hinv5, hσ_pos]
        dsimp [D]; linarith only [hxy_le]
      have hD_2920 : D ≤ 29 / 20 := by linarith only [hD_low_sig, hσ_le1]
      have hD_Tlin : D ≤ 29 / 20 - (3 / 20 : ℝ) * t ^ 2 := by linarith only [hD_low_sig, hσ_lin]
      -- Helper: `0 ≤ masterP b2 b4 (1/5) t w D` for ALL `w ∈ [0, t/2]` (zero calculus leaves!).
      have hsmall_v : ∀ w : ℝ, 0 ≤ w → w ≤ t / 2 → 0 ≤ masterP b2 b4 (1 / 5 : ℝ) t w D := by
        intro w hw0 hw_t2
        have hc34 : 0 ≤ (4 * b4 - 2) * D * (2 * D + 1) * t * w ^ 3 - b4 * (3 * D ^ 2 + 2 * D + 1) * w ^ 4 := by
          have h1 : b4 * (3 * D ^ 2 + 2 * D + 1) * w ≤ b4 * (3 * D ^ 2 + 2 * D + 1) * (t / 2) :=
            mul_le_mul_of_nonneg_left hw_t2 (by positivity)
          have h2 : 0 ≤ ((13 / 2 : ℝ) * b4 - 4) * D ^ 2 + (3 * b4 - 2) * D - (1 / 2 : ℝ) * b4 := by
            nlinarith only [hb4_lo, hD_lo]
          have hid : (4 * b4 - 2) * D * (2 * D + 1) * t - b4 * (3 * D ^ 2 + 2 * D + 1) * (t / 2) =
              t * (((13 / 2 : ℝ) * b4 - 4) * D ^ 2 + (3 * b4 - 2) * D - (1 / 2 : ℝ) * b4) := by ring
          have hge : 0 ≤ (4 * b4 - 2) * D * (2 * D + 1) * t - b4 * (3 * D ^ 2 + 2 * D + 1) * w := by
            nlinarith only [h1, h2, hid, ht0]
          have hm := mul_nonneg (pow_nonneg hw0 3) hge
          linarith only [hm]
        set c0 := (2 * b2 - 1 / 5) * D ^ 3 - 6 * b4 * D ^ 4
        set c1 := -12 * (b4 - 1) * D ^ 3 * t
        set c2 := 12 * b4 * D ^ 3 - b2 * D ^ 2 - 6 * (b4 - 1) * D ^ 2 * t ^ 2
        have hP_ge_q : c0 + c1 * w + c2 * w ^ 2 ≤ masterP b2 b4 (1 / 5 : ℝ) t w D := by
          have hid : masterP b2 b4 (1 / 5 : ℝ) t w D - (c0 + c1 * w + c2 * w ^ 2) =
              (4 * b4 - 2) * D * (2 * D + 1) * t * w ^ 3 - b4 * (3 * D ^ 2 + 2 * D + 1) * w ^ 4 := by
            unfold masterP; dsimp [c0, c1, c2]; ring
          linarith only [hid, hc34]
        suffices hq : 0 ≤ c0 + c1 * w + c2 * w ^ 2 by linarith only [hP_ge_q, hq]
        rcases le_or_gt (c1 + c2 * t) 0 with hdec | hinc
        · -- `c1 + c2 * t ≤ 0`: `q(w)` is decreasing on `[0, t/2]`, so `q(w) ≥ q(t/2) = D² · F_end(D, t²) ≥ 0`!
          have hmono : c0 + c1 * (t / 2) + c2 * (t / 2) ^ 2 ≤ c0 + c1 * w + c2 * w ^ 2 := by
            have hid : (c0 + c1 * w + c2 * w ^ 2) - (c0 + c1 * (t / 2) + c2 * (t / 2) ^ 2) =
                (t / 2 - w) * (-c1 - c2 * (t / 2 + w)) := by ring
            have h1 : 0 ≤ t / 2 - w := by linarith
            have h2 : 0 ≤ -c1 - c2 * (t / 2 + w) := by
              rcases le_or_gt 0 c2 with hc2 | hc2
              · nlinarith only [hdec, hc2, hw_t2]
              · have : 0 ≤ -c1 := by
                  dsimp [c1]
                  have hb : 0 ≤ b4 - 1 := by linarith
                  have hpos : 0 ≤ 12 * (b4 - 1) * D ^ 3 * t := by positivity
                  linarith only [hpos]
                nlinarith only [this, hc2, hw0, ht0]
            linarith only [hid, mul_nonneg h1 h2]
          have hqt2_eq : c0 + c1 * (t / 2) + c2 * (t / 2) ^ 2 =
              D ^ 2 * ((2 * b2 - 1 / 5) * D - 6 * b4 * D ^ 2 +
                (t ^ 2 / 4) * (12 * (2 - b4) * D - b2 - 6 * (b4 - 1) * t ^ 2)) := by
            dsimp [c0, c1, c2]; ring
          have hFend : 0 ≤ (2 * b2 - 1 / 5) * D - 6 * b4 * D ^ 2 +
              (t ^ 2 / 4) * (12 * (2 - b4) * D - b2 - 6 * (b4 - 1) * t ^ 2) := by
            have hc2T : -(3 / 2 : ℝ) * (b4 - 1) ≤ 0 := by linarith
            have hT0 : 0 ≤ t ^ 2 := sq_nonneg t
            rcases le_or_gt D (23 / 20) with hD23 | hD23
            · have h := quad_concave_nonneg (c0 := (2 * b2 - 1 / 5) * D - 6 * b4 * D ^ 2)
                (c1 := (12 * (2 - b4) * D - b2) / 4) (c2 := -(3 / 2 : ℝ) * (b4 - 1))
                hT0 ht2 hc2T (by linarith only [hFe0 D hD_lo hD_2920])
                (by have := hFe2 D hD_lo hD23; linarith only [this])
              linarith only [h]
            · have hT_hi : t ^ 2 ≤ (29 - 20 * D) / 3 := by linarith only [hD_Tlin]
              have h := quad_concave_nonneg (c0 := (2 * b2 - 1 / 5) * D - 6 * b4 * D ^ 2)
                (c1 := (12 * (2 - b4) * D - b2) / 4) (c2 := -(3 / 2 : ℝ) * (b4 - 1))
                hT0 hT_hi hc2T (by linarith only [hFe0 D hD_lo hD_2920])
                (by have := hFeB D hD23.le hD_2920; linarith only [this])
              linarith only [h]
          have hqt2 : 0 ≤ c0 + c1 * (t / 2) + c2 * (t / 2) ^ 2 := by
            rw [hqt2_eq]; exact mul_nonneg (sq_nonneg D) hFend
          linarith only [hmono, hqt2]
        · -- `c1 + c2 * t > 0` ⇒ `c2 ≥ 12 (b4 - 1) D³` ⇒ fixed-weight square completion `F_sq ≥ 0`!
          have hc2_ge : 12 * (b4 - 1) * D ^ 3 ≤ c2 := by
            rcases eq_or_lt_of_le ht0 with rfl | ht_pos
            · dsimp [c1] at hinc; linarith
            · have : 12 * (b4 - 1) * D ^ 3 * t < c2 * t := by dsimp [c1] at hinc; linarith
              exact le_of_lt (lt_of_mul_lt_mul_right this ht_pos.le)
          have hT_ub : t ^ 2 ≤ 29 / 3 - (20 / 3 : ℝ) * D := by linarith only [hD_Tlin]
          have hFsq_D : 0 ≤ 2 * b2 - 1 / 5 - 6 * b4 * D - 3 * (b4 - 1) * t ^ 2 := by
            have := hFsq D hD_lo hD_2920
            nlinarith only [this, hT_ub, hb4_lo]
          have hid : c0 + c1 * w + 12 * (b4 - 1) * D ^ 3 * w ^ 2 =
              D ^ 3 * (2 * b2 - 1 / 5 - 6 * b4 * D - 3 * (b4 - 1) * t ^ 2) +
              12 * (b4 - 1) * D ^ 3 * (w - t / 2) ^ 2 := by dsimp [c0, c1]; ring
          have h1 : 0 ≤ D ^ 3 * (2 * b2 - 1 / 5 - 6 * b4 * D - 3 * (b4 - 1) * t ^ 2) := by positivity
          have h2 : 0 ≤ 12 * (b4 - 1) * D ^ 3 * (w - t / 2) ^ 2 := by
            have : 0 ≤ b4 - 1 := by linarith
            positivity
          have h3 : 12 * (b4 - 1) * D ^ 3 * w ^ 2 ≤ c2 * w ^ 2 :=
            mul_le_mul_of_nonneg_right hc2_ge (sq_nonneg w)
          linarith only [hid, h1, h2, h3]
      rcases le_or_gt v (t / 2) with hv_sm | hv_lg
      · exact hsmall_v v hv0 hv_sm
      · -- `v ∈ (t/2, D/s0]`: `P'(t/2) ≥ 0`, `4 c4 (t/2) ≥ c3`, so `quartic_nonneg_concave_deriv` reduces to `P(t/2)` & `P(D/s0)`!
        have hP_pos_end : 0 ≤ masterP b2 b4 (1 / 5 : ℝ) t (D / s0) D := by
          have hid : masterP b2 b4 (1 / 5 : ℝ) t (D / s0) D =
              (D ^ 3 / σ ^ 2) * ((2 * b2 - 1 / 5) * σ ^ 2 +
                ((4 - 3 * b4) + (2 - b2 - 4 * b4) * σ - 6 * σ ^ 2) * D +
                ((6 * b4 - 4) + 4 * (b4 + 1) * σ) * D ^ 2 - 3 * b4 * D ^ 3) := by
            unfold masterP; rw [hts0_eq]; dsimp [σ]; field_simp [hs0_ne]; ring
          rw [hid]
          refine mul_nonneg (by positivity) ?_
          -- `Φ₊(σ, D) = A₊(D) σ² + B₊(D) σ + C₊(D)` is increasing in `σ ≥ σ_lo(D) = max(4/15, (20/9)(D - 1))`!
          set A_p : ℝ := (2 * b2 - 1 / 5) - 6 * D
          set B_p : ℝ := D * (2 - b2 - 4 * b4 + 4 * (b4 + 1) * D)
          set C_p : ℝ := D * (1 - D) * (4 - 3 * b4 + 3 * b4 * D)
          have hAp_nn : 0 ≤ A_p := by dsimp [A_p]; nlinarith only [hA2, hb4_lo, hD_2920]
          have hmono_sig : ∀ sig0 : ℝ, 4 / 15 ≤ sig0 → sig0 ≤ σ →
              0 ≤ A_p * sig0 ^ 2 + B_p * sig0 + C_p →
              0 ≤ A_p * σ ^ 2 + B_p * σ + C_p := by
            intro sig0 hsig0 hle hval
            have hid2 : (A_p * σ ^ 2 + B_p * σ + C_p) - (A_p * sig0 ^ 2 + B_p * sig0 + C_p) =
                (σ - sig0) * ((2 * A_p * sig0 + B_p) + A_p * (σ - sig0)) := by ring
            have hdp0 : 0 ≤ 2 * A_p * (4 / 15 : ℝ) + B_p := hdPhiP D hD_lo hD_2920
            have hdp : 0 ≤ 2 * A_p * sig0 + B_p := by nlinarith only [hdp0, hAp_nn, hsig0]
            have hnn : 0 ≤ (σ - sig0) * ((2 * A_p * sig0 + B_p) + A_p * (σ - sig0)) := by
              have : 0 ≤ σ - sig0 := by linarith
              positivity
            linarith only [hid2, hval, hnn]
          have hrew : (2 * b2 - 1 / 5) * σ ^ 2 +
              ((4 - 3 * b4) + (2 - b2 - 4 * b4) * σ - 6 * σ ^ 2) * D +
              ((6 * b4 - 4) + 4 * (b4 + 1) * σ) * D ^ 2 - 3 * b4 * D ^ 3 =
              A_p * σ ^ 2 + B_p * σ + C_p := by dsimp [A_p, B_p, C_p]; ring
          rw [hrew]
          rcases le_or_gt D (28 / 25) with hD28 | hD28
          · refine hmono_sig (4 / 15) le_rfl hσ_lo ?_
            have h1 := hPhiP1 D hD_lo hD28
            have hr : A_p * (4 / 15 : ℝ) ^ 2 + B_p * (4 / 15 : ℝ) + C_p =
                (2 * b2 - 1 / 5) * (4 / 15 : ℝ) ^ 2 +
                ((4 - 3 * b4) + (2 - b2 - 4 * b4) * (4 / 15 : ℝ) - 6 * (4 / 15 : ℝ) ^ 2) * D +
                ((6 * b4 - 4) + 4 * (b4 + 1) * (4 / 15 : ℝ)) * D ^ 2 - 3 * b4 * D ^ 3 := by
              dsimp [A_p, B_p, C_p]; ring
            linarith only [h1, hr]
          · refine hmono_sig ((20 / 9 : ℝ) * (D - 1)) (by linarith only [hD28]) (by linarith only [hD_low_sig]) ?_
            have h2 := hPhiP2 D hD28.le hD_2920
            have hr : A_p * ((20 / 9 : ℝ) * (D - 1)) ^ 2 + B_p * ((20 / 9 : ℝ) * (D - 1)) + C_p =
                (2 * b2 - 1 / 5) * ((20 / 9 : ℝ) * (D - 1)) ^ 2 +
                ((4 - 3 * b4) + (2 - b2 - 4 * b4) * ((20 / 9 : ℝ) * (D - 1)) -
                  6 * ((20 / 9 : ℝ) * (D - 1)) ^ 2) * D +
                ((6 * b4 - 4) + 4 * (b4 + 1) * ((20 / 9 : ℝ) * (D - 1))) * D ^ 2 - 3 * b4 * D ^ 3 := by
              dsimp [A_p, B_p, C_p]; ring
            linarith only [h2, hr]
        -- Apply `quartic_nonneg_concave_deriv` on `[t/2, D/s0]`!
        have hP_t2 := hsmall_v (t / 2) (by linarith) le_rfl
        have hinf : (4 * b4 - 2) * D * (2 * D + 1) * t ≤
            4 * (b4 * (3 * D ^ 2 + 2 * D + 1)) * (t / 2) := by
          have hid : 4 * (b4 * (3 * D ^ 2 + 2 * D + 1)) * (t / 2) -
              (4 * b4 - 2) * D * (2 * D + 1) * t =
              t * ((4 - 2 * b4) * D ^ 2 + 2 * D + 2 * b4) := by ring
          have hnn : 0 ≤ t * ((4 - 2 * b4) * D ^ 2 + 2 * D + 2 * b4) := by
            have : 0 ≤ 4 - 2 * b4 := by linarith
            positivity
          linarith only [hid, hnn]
        have hPp_t2 : 0 ≤ (-12 * (b4 - 1) * D ^ 3 * t) +
            2 * (12 * b4 * D ^ 3 - b2 * D ^ 2 - 6 * (b4 - 1) * D ^ 2 * t ^ 2) * (t / 2) +
            3 * ((4 * b4 - 2) * D * (2 * D + 1) * t) * (t / 2) ^ 2 -
            4 * (b4 * (3 * D ^ 2 + 2 * D + 1)) * (t / 2) ^ 3 := by
          have hid : (-12 * (b4 - 1) * D ^ 3 * t) +
              2 * (12 * b4 * D ^ 3 - b2 * D ^ 2 - 6 * (b4 - 1) * D ^ 2 * t ^ 2) * (t / 2) +
              3 * ((4 * b4 - 2) * D * (2 * D + 1) * t) * (t / 2) ^ 2 -
              4 * (b4 * (3 * D ^ 2 + 2 * D + 1)) * (t / 2) ^ 3 =
              t * (D ^ 2 * (12 * D - b2) +
                t ^ 2 * ((3 - (3 / 2 : ℝ) * b4) * D ^ 2 + (2 * b4 - 3 / 2) * D - (1 / 2 : ℝ) * b4)) := by ring
          rw [hid]
          have h1 : 0 ≤ D ^ 2 * (12 * D - b2) := by
            have : 0 ≤ 12 * D - b2 := by linarith only [hD_lo, hb2_hi]
            positivity
          have h2 : 0 ≤ (3 - (3 / 2 : ℝ) * b4) * D ^ 2 + (2 * b4 - 3 / 2) * D - (1 / 2 : ℝ) * b4 := by
            nlinarith only [hb4_lo, hb4_hi, hD_lo]
          exact mul_nonneg ht0 (by nlinarith only [h1, h2, sq_nonneg t])
        have hq := quartic_nonneg_concave_deriv
          (a0 := (2 * b2 - 1 / 5) * D ^ 3 - 6 * b4 * D ^ 4)
          (a1 := -12 * (b4 - 1) * D ^ 3 * t)
          (a2 := 12 * b4 * D ^ 3 - b2 * D ^ 2 - 6 * (b4 - 1) * D ^ 2 * t ^ 2)
          (a3 := (4 * b4 - 2) * D * (2 * D + 1) * t)
          (a4 := b4 * (3 * D ^ 2 + 2 * D + 1))
          (u := t / 2) (v := D / s0) (z := v)
          (by positivity) hv_lg.le hv_hi hinf (Or.inl hPp_t2)
          (by unfold masterP at hP_t2; linarith only [hP_t2])
          (by unfold masterP at hP_pos_end; linarith only [hP_pos_end])
        unfold masterP; linarith only [hq]
  · -- **Branch `v < 0`:** single-peak on `(-∞, 0]`, split `D ≤ 3/2` vs `D > 3/2` (`A3`)!
    have ha1 : -12 * (b4 - 1) * D ^ 3 * t ≤ 0 := by
      have : 0 ≤ b4 - 1 := by linarith
      nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ 12 * (b4 - 1) by linarith) (pow_nonneg hD_pos.le 3)) ht0]
    have ha3 : 0 ≤ (4 * b4 - 2) * D * (2 * D + 1) * t := by
      have : 0 ≤ 4 * b4 - 2 := by linarith
      positivity
    have ha4 : 0 ≤ b4 * (3 * D ^ 2 + 2 * D + 1) := by positivity
    rcases le_or_gt D (3 / 2) with hD32 | hD32
    · have hP0 : 0 ≤ (2 * b2 - 1 / 5) * D ^ 3 - 6 * b4 * D ^ 4 := by
        have hlin : 0 ≤ 2 * b2 - 1 / 5 - 6 * b4 * D := by nlinarith only [hA2, hD32, hb4_lo]
        have hm := mul_nonneg (pow_nonneg hD_pos.le 3) hlin
        linarith only [hm]
      have hq := quartic_nonneg_neg_half
        (a0 := (2 * b2 - 1 / 5) * D ^ 3 - 6 * b4 * D ^ 4)
        (a2 := 12 * b4 * D ^ 3 - b2 * D ^ 2 - 6 * (b4 - 1) * D ^ 2 * t ^ 2)
        ha1 ha3 ha4 hv_lo hv0.le
        (by unfold masterP at hP_neg_end; linarith only [hP_neg_end]) hP0
      unfold masterP; linarith only [hq]
    · -- `D > 3/2`: necessarily `x > 0 ∧ y > 0` (since `D > 3/2 > 29/20`), so `v ≤ t - 2 √(xy) < 0`!
      have hxy_pos : 0 < x * y := by dsimp [D] at hD32; linarith
      have hx0 : 0 < x := by
        by_contra hxle; push Not at hxle
        have hy0 : y < 0 := by nlinarith only [hxy_pos, hxle]
        have h1 : x * y ≤ s0 * (s0 / Real.sqrt 5) := by
          have hm := mul_le_mul (show -x ≤ s0 by linarith)
            (show -y ≤ s0 / Real.sqrt 5 by rw [neg_div] at hy_lo; linarith only [hy_lo])
            (by linarith) hs0_pos.le
          linarith only [hm]
        have h2 : s0 * (s0 / Real.sqrt 5) ≤ 9 / 20 := by
          have : s0 * (s0 / Real.sqrt 5) = σ * (1 / Real.sqrt 5) := by dsimp [σ]; ring
          nlinarith only [this, hinv5, hσ_pos, hσ_le1]
        dsimp [D] at hD32; linarith only [h1, h2, hD32]
      have hy0 : 0 < y := by nlinarith only [hxy_pos, hx0]
      set u : ℝ := Real.sqrt (x * y)
      have hu_pos : 0 < u := Real.sqrt_pos.mpr hxy_pos
      have hu_sq : u ^ 2 = x * y := Real.sq_sqrt hxy_pos.le
      have hD_u : D = 1 + u ^ 2 := by dsimp [D]; linarith only [hu_sq]
      have hv_hi_u : v ≤ t - 2 * u := by
        have h2u : 2 * u ≤ x + y := by
          have hsq : 0 ≤ (Real.sqrt x - Real.sqrt y) ^ 2 := sq_nonneg _
          have hmul : Real.sqrt x * Real.sqrt y = u := (Real.sqrt_mul hx0.le y).symm
          have hrx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
          have hry : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy0.le
          nlinarith only [hsq, hmul, hrx, hry]
        dsimp [v]; linarith only [h2u]
      have ht_le_2u : t - 2 * u ≤ 0 := by
        have : 1 / 2 < u ^ 2 := by linarith only [hD_u, hD32]
        nlinarith only [this, ht2, ht0, hu_pos]
      -- Prove `A3: 0 ≤ masterP b2 b4 (1/5) t (t - 2 u) (1 + u²)` in pure rational `(w, δ)`!
      have hP_a3 : 0 ≤ masterP b2 b4 (1 / 5 : ℝ) t (t - 2 * u) D := by
        set w : ℝ := u / Real.sqrt 2
        set δ : ℝ := 1 - t / Real.sqrt 2
        have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hu_w : u = Real.sqrt 2 * w := by dsimp [w]; field_simp [ne_of_gt hs2_pos]
        have ht_d : t = Real.sqrt 2 * (1 - δ) := by dsimp [δ]; field_simp [ne_of_gt hs2_pos]; ring
        have hD_w : D = 1 + 2 * w ^ 2 := by rw [hD_u, hu_w, mul_pow, hs2_sq]
        have hv_w : t - 2 * u = Real.sqrt 2 * (1 - δ - 2 * w) := by rw [ht_d, hu_w]; ring
        have hw_lo : (1 / 2 : ℝ) ≤ w := by
          have hw2 : (1 / 4 : ℝ) ≤ w ^ 2 := by
            have : 1 / 2 < 2 * w ^ 2 := by linarith only [hD_w, hD32]
            linarith
          have hw0 : 0 ≤ w := div_nonneg hu_pos.le hs2_pos.le
          nlinarith only [hw2, hw0]
        have h40wσ : 40 * w ^ 2 * σ ≤ 9 := by
          have h1 : 2 * w ^ 2 ≤ (9 / 20 : ℝ) / σ := by linarith only [hD_w, hD_hi_sig]
          have h2 := mul_le_mul_of_nonneg_right h1 hσ_pos.le
          have h3 : (9 / 20 : ℝ) / σ * σ = 9 / 20 := by field_simp [ne_of_gt hσ_pos]
          linarith only [h2, h3]
        have hw_hi : w ≤ 12 / 13 := by
          have hw2 : w ^ 2 ≤ 27 / 32 := by nlinarith only [h40wσ, hσ_lo]
          have hw0 : 0 ≤ w := by linarith
          nlinarith only [hw2, hw0]
        have hδ0 : 0 ≤ δ := by
          have ht_le : t ≤ Real.sqrt 2 := by nlinarith only [ht2, ht0, hs2_pos, hs2_sq]
          dsimp [δ]; rw [sub_nonneg, div_le_one hs2_pos]; exact ht_le
        have h1mδ : 0 ≤ 1 - δ := by dsimp [δ]; ring_nf; exact div_nonneg ht0 hs2_pos.le
        have hδ_hi : δ ≤ 2 * (1 - w) := by
          -- `σ ≤ 9/(40 w²) < 1` ⇒ `2 (1-δ)² = (1-σ)²/σ ≥ (40 w² - 9)²/(360 w²)` ⇒ `1 - δ ≥ (40 w² - 9)/(27 w)`.
          set σ_u : ℝ := 9 / (40 * w ^ 2)
          have hσu_pos : 0 < σ_u := by dsimp [σ_u]; positivity
          have hσu_le1 : σ_u ≤ 1 := by
            dsimp [σ_u]; rw [div_le_one (by positivity)]; nlinarith only [hw_lo]
          have hσ_le_σu : σ ≤ σ_u := by
            dsimp [σ_u]; rw [le_div_iff₀ (by positivity)]; linarith only [h40wσ]
          have hmono_t2 : (1 - σ_u) ^ 2 / σ_u ≤ (1 - σ) ^ 2 / σ := by
            have hid : (1 - σ) ^ 2 / σ - (1 - σ_u) ^ 2 / σ_u =
                (σ_u - σ) * (1 - σ * σ_u) / (σ * σ_u) := by
              field_simp [ne_of_gt hσ_pos, ne_of_gt hσu_pos]; ring
            have h1 : 0 ≤ σ_u - σ := by linarith
            have h2 : 0 ≤ 1 - σ * σ_u := by nlinarith only [hσ_pos, hσ_le1, hσu_pos, hσu_le1]
            have hnn : 0 ≤ (σ_u - σ) * (1 - σ * σ_u) / (σ * σ_u) := by positivity
            linarith only [hid, hnn]
          have h1mδ_sq : ((40 * w ^ 2 - 9) / (27 * w)) ^ 2 ≤ (1 - δ) ^ 2 := by
            have h2t : 2 * (1 - δ) ^ 2 = (1 - σ) ^ 2 / σ := by
              rw [← ht2_sig, ht_d, mul_pow, hs2_sq]
            have hcalc : (1 - σ_u) ^ 2 / σ_u = (40 * w ^ 2 - 9) ^ 2 / (360 * w ^ 2) := by
              dsimp [σ_u]; have hwne : w ≠ 0 := by linarith
              field_simp [hwne]; ring
            have h1 : (40 * w ^ 2 - 9) ^ 2 / (720 * w ^ 2) ≤ (1 - δ) ^ 2 := by
              have hdiv2 : (40 * w ^ 2 - 9) ^ 2 / (720 * w ^ 2) =
                  ((40 * w ^ 2 - 9) ^ 2 / (360 * w ^ 2)) / 2 := by ring
              linarith only [hmono_t2, h2t, hcalc, hdiv2]
            have h2 : ((40 * w ^ 2 - 9) / (27 * w)) ^ 2 = (40 * w ^ 2 - 9) ^ 2 / (729 * w ^ 2) := by
              have hwne : w ≠ 0 := by linarith
              field_simp [hwne]; ring
            have h3 : (40 * w ^ 2 - 9) ^ 2 / (729 * w ^ 2) ≤ (40 * w ^ 2 - 9) ^ 2 / (720 * w ^ 2) :=
              div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith only [sq_nonneg w])
            linarith only [h1, h2, h3]
          have h1mδ_ge : (40 * w ^ 2 - 9) / (27 * w) ≤ 1 - δ := by
            have hrhs_nn : 0 ≤ (40 * w ^ 2 - 9) / (27 * w) := by
              have : 0 ≤ 40 * w ^ 2 - 9 := by nlinarith only [hw_lo]
              positivity
            nlinarith only [h1mδ_sq, h1mδ, hrhs_nn]
          have hconc : 0 ≤ -9 + 27 * w - 14 * w ^ 2 := by
            have h := quad_concave_nonneg (c0 := -9) (c1 := 27) (c2 := -14)
              hw_lo (by linarith only [hw_hi] : w ≤ 1) (by norm_num) (by norm_num) (by norm_num)
            linarith only [h]
          have hfrac : 1 - (40 * w ^ 2 - 9) / (27 * w) ≤ 2 * (1 - w) := by
            have hwpos : 0 < 27 * w := by linarith
            rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
            have hrew : 1 - 2 * (1 - w) ≤ (40 * w ^ 2 - 9) / (27 * w) := by
              rw [le_div_iff₀ hwpos]; linarith only [hconc]
            linarith only [hrew]
          linarith only [h1mδ_ge, hfrac]
        rw [hD_w, hv_w, ht_d, masterP_a3_expand]
        have hq0 := hA3_q0 w hw_lo hw_hi
        have hq1 := hA3_q1 w hw_lo hw_hi
        have hqend := hA3_qend w hw_lo hw_hi
        have hq3_np : a3_q3_fn b4 w ≤ 0 := by
          unfold a3_q3_fn peA3_q3; simp only [PExpr.eval, PExpr.eval_add, PExpr.eval_mul, PExpr.eval_neg]
          have h1 : 0 ≤ 8 - 4 * b4 := by linarith
          have h2 : 0 ≤ 6 - 4 * b4 := by linarith
          have hw0 : 0 ≤ w := by linarith
          have hinner : 0 ≤ 16 * (w * ((8 - 4 * b4) * w ^ 3 + (6 - 4 * b4) * w ^ 2 + 4 * w + 3)) := by
            positivity
          linarith only [hinner]
        have hq_quad : 0 ≤ a3_q1_fn b2 b4 w + δ * a3_q2_fn b2 b4 w + δ ^ 2 * a3_q3_fn b4 w := by
          have h := quad_concave_nonneg (c0 := a3_q1_fn b2 b4 w) (c1 := a3_q2_fn b2 b4 w)
            (c2 := a3_q3_fn b4 w) hδ0 hδ_hi hq3_np (by linarith only [hq1]) (by linarith only [hqend])
          linarith only [h]
        have hq4_nn : 0 ≤ δ ^ 3 * (16 * w ^ 2 * ((2 - b4) * w ^ 2 + 1)) := by
          have : 0 ≤ 2 - b4 := by linarith
          positivity
        have htail : 0 ≤ δ * (a3_q1_fn b2 b4 w + δ * a3_q2_fn b2 b4 w + δ ^ 2 * a3_q3_fn b4 w +
            δ ^ 3 * (16 * w ^ 2 * ((2 - b4) * w ^ 2 + 1))) :=
          mul_nonneg hδ0 (by linarith only [hq_quad, hq4_nn])
        linarith only [hq0, htail]
      have hq := quartic_nonpos_single_peak
        (a0 := (2 * b2 - 1 / 5) * D ^ 3 - 6 * b4 * D ^ 4)
        (a2 := 12 * b4 * D ^ 3 - b2 * D ^ 2 - 6 * (b4 - 1) * D ^ 2 * t ^ 2)
        ha1 ha3 ha4 hv_lo hv_hi_u ht_le_2u
        (by unfold masterP at hP_neg_end; linarith only [hP_neg_end])
        (by unfold masterP at hP_a3; linarith only [hP_a3])
      unfold masterP; linarith only [hq]

/-! #### Vertex `V0`: `b₂ = 63/10`, `b₄ = 1` (Zero Gauge: `g = 0`, `e = 0`) -/
private def mk_V0_phiP1_pe : PExpr :=
  pePhiP (63 / 10 : ℝ) (1 : ℝ) (.const (4 / 15))
private lemma mk_V0_phiP1 {D : ℝ} (h0 : (11 / 20 : ℝ) ≤ D) (h1 : D ≤ (28 / 25 : ℝ)) :
    0 ≤ (mk_V0_phiP1_pe).eval D := by
  have j0 := (mk_V0_phiP1_pe).matches_toJet (11 / 20 : ℝ)
  jet_eval [mk_V0_phiP1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j0
  have j1 := (mk_V0_phiP1_pe).matches_toJet (28 / 25 : ℝ)
  jet_eval [mk_V0_phiP1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j1
  have hdeg8 : (mk_V0_phiP1_pe).toPoly.natDegree ≤ 8 :=
    (mk_V0_phiP1_pe).natDegree_le.trans (by deg_norm [mk_V0_phiP1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend])
  have hdeg : (mk_V0_phiP1_pe).toPoly.natDegree ≤ 3 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k <;> jet_get)
  have hnn : PNonneg (mk_V0_phiP1_pe).toPoly 0 1 (11 / 20 : ℝ) (28 / 25 : ℝ) :=
    PNonneg.concave (j0.deriv_nonneg (k := 0) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.lin (by omega) (j0.deriv_nonneg (k := 2) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 2) (by omega) (by jet_get)))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1
private def mk_V0_phiP2_pe : PExpr :=
  pePhiP (63 / 10 : ℝ) (1 : ℝ) (.smul (20 / 9) (.var - .const 1))
private lemma mk_V0_phiP2 {D : ℝ} (h0 : (28 / 25 : ℝ) ≤ D) (h1 : D ≤ (29 / 20 : ℝ)) :
    0 ≤ (mk_V0_phiP2_pe).eval D := by
  have j0 := (mk_V0_phiP2_pe).matches_toJet (28 / 25 : ℝ)
  jet_eval [mk_V0_phiP2_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j0
  have j1 := (mk_V0_phiP2_pe).matches_toJet (29 / 20 : ℝ)
  jet_eval [mk_V0_phiP2_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j1
  have hdeg8 : (mk_V0_phiP2_pe).toPoly.natDegree ≤ 8 :=
    (mk_V0_phiP2_pe).natDegree_le.trans (by deg_norm [mk_V0_phiP2_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend])
  have hdeg : (mk_V0_phiP2_pe).toPoly.natDegree ≤ 3 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k <;> jet_get)
  have hnn : PNonneg (mk_V0_phiP2_pe).toPoly 0 1 (28 / 25 : ℝ) (29 / 20 : ℝ) :=
    PNonneg.inc (j0.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.concave (j0.deriv_nonneg (k := 1) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 1) (by omega) (by jet_get))
        (PNonneg.const (by omega) (j0.deriv_nonneg (k := 3) (by omega) (by jet_get))))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1
private def mk_V0_phiM1_pe : PExpr :=
  pePhiM (63 / 10 : ℝ) (1 : ℝ) (4 / 15 : ℝ)
private lemma mk_V0_phiM1 {D : ℝ} (h0 : (1 : ℝ) ≤ D) (h1 : D ≤ (43 / 16 : ℝ)) :
    0 ≤ (mk_V0_phiM1_pe).eval D := by
  have j0 := (mk_V0_phiM1_pe).matches_toJet (1 : ℝ)
  jet_eval [mk_V0_phiM1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j0
  have j1 := (mk_V0_phiM1_pe).matches_toJet (43 / 16 : ℝ)
  jet_eval [mk_V0_phiM1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j1
  have hdeg8 : (mk_V0_phiM1_pe).toPoly.natDegree ≤ 8 :=
    (mk_V0_phiM1_pe).natDegree_le.trans (by deg_norm [mk_V0_phiM1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend])
  have hdeg : (mk_V0_phiM1_pe).toPoly.natDegree ≤ 3 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k <;> jet_get)
  have hnn : PNonneg (mk_V0_phiM1_pe).toPoly 0 1 (1 : ℝ) (43 / 16 : ℝ) :=
    PNonneg.dec (j1.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.dec (j1.deriv_nonneg (k := 1) (by omega) (by jet_get))
        (PNonneg.lin (by omega) (j0.deriv_nonneg (k := 2) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 2) (by omega) (by jet_get))))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1
private def mk_V0_phiM2_pe : PExpr :=
  pePhiM (63 / 10 : ℝ) (1 : ℝ) (1 : ℝ)
private lemma mk_V0_phiM2 {D : ℝ} (h0 : (1 : ℝ) ≤ D) (h1 : D ≤ (29 / 20 : ℝ)) :
    0 ≤ (mk_V0_phiM2_pe).eval D := by
  have j0 := (mk_V0_phiM2_pe).matches_toJet (1 : ℝ)
  jet_eval [mk_V0_phiM2_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j0
  have j1 := (mk_V0_phiM2_pe).matches_toJet (29 / 20 : ℝ)
  jet_eval [mk_V0_phiM2_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j1
  have hdeg8 : (mk_V0_phiM2_pe).toPoly.natDegree ≤ 8 :=
    (mk_V0_phiM2_pe).natDegree_le.trans (by deg_norm [mk_V0_phiM2_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend])
  have hdeg : (mk_V0_phiM2_pe).toPoly.natDegree ≤ 3 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k <;> jet_get)
  have hnn : PNonneg (mk_V0_phiM2_pe).toPoly 0 1 (1 : ℝ) (29 / 20 : ℝ) :=
    PNonneg.dec (j1.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.quad_sq (by omega) (j0.deriv_pos (k := 3) (by omega) (by jet_get)) (j0.quad_disc_le (k := 1) (by omega) (by jet_get)))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1
private def mk_V0_phiM3_pe : PExpr :=
  pePhiM_hyp (63 / 10 : ℝ) (1 : ℝ)
private lemma mk_V0_phiM3 {D : ℝ} (h0 : (29 / 20 : ℝ) ≤ D) (h1 : D ≤ (43 / 16 : ℝ)) :
    0 ≤ (mk_V0_phiM3_pe).eval D := by
  have j0 := (mk_V0_phiM3_pe).matches_toJet (29 / 20 : ℝ)
  jet_eval [mk_V0_phiM3_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j0
  have j1 := (mk_V0_phiM3_pe).matches_toJet (43 / 16 : ℝ)
  jet_eval [mk_V0_phiM3_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j1
  have hdeg8 : (mk_V0_phiM3_pe).toPoly.natDegree ≤ 8 :=
    (mk_V0_phiM3_pe).natDegree_le.trans (by deg_norm [mk_V0_phiM3_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend])
  have hdeg : (mk_V0_phiM3_pe).toPoly.natDegree ≤ 2 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k <;> jet_get)
  have hnn : PNonneg (mk_V0_phiM3_pe).toPoly 0 1 (29 / 20 : ℝ) (43 / 16 : ℝ) :=
    PNonneg.concave (j0.deriv_nonneg (k := 0) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.const (by omega) (j0.deriv_nonneg (k := 2) (by omega) (by jet_get)))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1
private def mk_V0_a3_q0_pe : PExpr :=
  peA3_q0 (63 / 10 : ℝ) (1 : ℝ)
private lemma mk_V0_a3_q0 {w : ℝ} (h0 : (1 / 2 : ℝ) ≤ w) (h1 : w ≤ (12 / 13 : ℝ)) :
    0 ≤ (mk_V0_a3_q0_pe).eval w := by
  have j0 := (mk_V0_a3_q0_pe).matches_toJet (1 / 2 : ℝ)
  jet_eval [mk_V0_a3_q0_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j0
  have j1 := (mk_V0_a3_q0_pe).matches_toJet (3 / 4 : ℝ)
  jet_eval [mk_V0_a3_q0_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j1
  have j2 := (mk_V0_a3_q0_pe).matches_toJet (12 / 13 : ℝ)
  jet_eval [mk_V0_a3_q0_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j2
  have hdeg8 : (mk_V0_a3_q0_pe).toPoly.natDegree ≤ 8 :=
    (mk_V0_a3_q0_pe).natDegree_le.trans (by deg_norm [mk_V0_a3_q0_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend])
  have hdeg : (mk_V0_a3_q0_pe).toPoly.natDegree ≤ 8 := hdeg8
  have hnn : PNonneg (mk_V0_a3_q0_pe).toPoly 0 1 (1 / 2 : ℝ) (12 / 13 : ℝ) :=
    PNonneg.inc (j0.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.inc (j0.deriv_nonneg (k := 1) (by omega) (by jet_get))
        (PNonneg.split (3 / 4 : ℝ)
          (PNonneg.inc (j0.deriv_nonneg (k := 2) (by omega) (by jet_get))
            (PNonneg.inc (j0.deriv_nonneg (k := 3) (by omega) (by jet_get))
              (PNonneg.concave (j0.deriv_nonneg (k := 4) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 4) (by omega) (by jet_get))
                (PNonneg.inc (j0.deriv_nonneg (k := 6) (by omega) (by jet_get))
                  (PNonneg.lin (by omega) (j0.deriv_nonneg (k := 7) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 7) (by omega) (by jet_get)))))))
          (PNonneg.inc (j1.deriv_nonneg (k := 2) (by omega) (by jet_get))
            (PNonneg.concave (j1.deriv_nonneg (k := 3) (by omega) (by jet_get)) (j2.deriv_nonneg (k := 3) (by omega) (by jet_get))
              (PNonneg.inc (j1.deriv_nonneg (k := 5) (by omega) (by jet_get))
                (PNonneg.inc (j1.deriv_nonneg (k := 6) (by omega) (by jet_get))
                  (PNonneg.lin (by omega) (j1.deriv_nonneg (k := 7) (by omega) (by jet_get)) (j2.deriv_nonneg (k := 7) (by omega) (by jet_get)))))))))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1
private def mk_V0_a3_q1_pe : PExpr :=
  peA3_q1 (63 / 10 : ℝ) (1 : ℝ)
private lemma mk_V0_a3_q1 {w : ℝ} (h0 : (1 / 2 : ℝ) ≤ w) (h1 : w ≤ (12 / 13 : ℝ)) :
    0 ≤ (mk_V0_a3_q1_pe).eval w := by
  have j0 := (mk_V0_a3_q1_pe).matches_toJet (1 / 2 : ℝ)
  jet_eval [mk_V0_a3_q1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j0
  have j1 := (mk_V0_a3_q1_pe).matches_toJet (3 / 4 : ℝ)
  jet_eval [mk_V0_a3_q1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j1
  have j2 := (mk_V0_a3_q1_pe).matches_toJet (12 / 13 : ℝ)
  jet_eval [mk_V0_a3_q1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j2
  have hdeg8 : (mk_V0_a3_q1_pe).toPoly.natDegree ≤ 8 :=
    (mk_V0_a3_q1_pe).natDegree_le.trans (by deg_norm [mk_V0_a3_q1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend])
  have hdeg : (mk_V0_a3_q1_pe).toPoly.natDegree ≤ 7 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k; jet_get)
  have hnn : PNonneg (mk_V0_a3_q1_pe).toPoly 0 1 (1 / 2 : ℝ) (12 / 13 : ℝ) :=
    PNonneg.inc (j0.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.split (3 / 4 : ℝ)
        (PNonneg.inc (j0.deriv_nonneg (k := 1) (by omega) (by jet_get))
          (PNonneg.concave (j0.deriv_nonneg (k := 2) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 2) (by omega) (by jet_get))
            (PNonneg.inc (j0.deriv_nonneg (k := 4) (by omega) (by jet_get))
              (PNonneg.inc (j0.deriv_nonneg (k := 5) (by omega) (by jet_get))
                (PNonneg.lin (by omega) (j0.deriv_nonneg (k := 6) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 6) (by omega) (by jet_get)))))))
        (PNonneg.concave (j1.deriv_nonneg (k := 1) (by omega) (by jet_get)) (j2.deriv_nonneg (k := 1) (by omega) (by jet_get))
          (PNonneg.inc (j1.deriv_nonneg (k := 3) (by omega) (by jet_get))
            (PNonneg.inc (j1.deriv_nonneg (k := 4) (by omega) (by jet_get))
              (PNonneg.inc (j1.deriv_nonneg (k := 5) (by omega) (by jet_get))
                (PNonneg.lin (by omega) (j1.deriv_nonneg (k := 6) (by omega) (by jet_get)) (j2.deriv_nonneg (k := 6) (by omega) (by jet_get))))))))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1
private def mk_V0_a3_qend_pe : PExpr :=
  peA3_qend (63 / 10 : ℝ) (1 : ℝ)
private lemma mk_V0_a3_qend {w : ℝ} (h0 : (1 / 2 : ℝ) ≤ w) (h1 : w ≤ (12 / 13 : ℝ)) :
    0 ≤ (mk_V0_a3_qend_pe).eval w := by
  have j0 := (mk_V0_a3_qend_pe).matches_toJet (1 / 2 : ℝ)
  jet_eval [mk_V0_a3_qend_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j0
  have j1 := (mk_V0_a3_qend_pe).matches_toJet (12 / 13 : ℝ)
  jet_eval [mk_V0_a3_qend_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j1
  have hdeg8 : (mk_V0_a3_qend_pe).toPoly.natDegree ≤ 8 :=
    (mk_V0_a3_qend_pe).natDegree_le.trans (by deg_norm [mk_V0_a3_qend_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend])
  have hdeg : (mk_V0_a3_qend_pe).toPoly.natDegree ≤ 7 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k; jet_get)
  have hnn : PNonneg (mk_V0_a3_qend_pe).toPoly 0 1 (1 / 2 : ℝ) (12 / 13 : ℝ) :=
    PNonneg.inc (j0.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.inc (j0.deriv_nonneg (k := 1) (by omega) (by jet_get))
        (PNonneg.inc (j0.deriv_nonneg (k := 2) (by omega) (by jet_get))
          (PNonneg.inc (j0.deriv_nonneg (k := 3) (by omega) (by jet_get))
            (PNonneg.inc (j0.deriv_nonneg (k := 4) (by omega) (by jet_get))
              (PNonneg.inc (j0.deriv_nonneg (k := 5) (by omega) (by jet_get))
                (PNonneg.lin (by omega) (j0.deriv_nonneg (k := 6) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 6) (by omega) (by jet_get))))))))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1

/-- **Zero-Gauge Master Kernel at `V0` (`b₂ = 63/10`, `b₄ = 1`):**
`0 ≤ masterP 63/10 1 (1/5) t (t - x - y) (1 + x y)` on all of `q₁ × q₅`. -/
theorem masterP_V0_nonneg {t x y : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 1 + t * x - x ^ 2) (hy : 0 ≤ 1 / 5 + t / Real.sqrt 5 * y - y ^ 2) :
    0 ≤ masterP (63 / 10 : ℝ) (1 : ℝ) (1 / 5 : ℝ) t (t - x - y) (1 + x * y) := by
  refine masterP_nonneg_q1_q5_of_pieces (b2 := (63 / 10 : ℝ)) (b4 := (1 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ht0 ht2 hx hy
    (fun D h0 h1 => by nlinarith [sq_nonneg (D - 1)])
    (fun D h0 h1 => by
      have h := quad_concave_nonneg (c0 := 0) (c1 := 2 * (63 / 10 : ℝ) - 1 / 5) (c2 := -6 * (1 : ℝ))
        h0 h1 (by norm_num) (by norm_num) (by norm_num)
      linarith only [h])
    (fun D h0 h1 => by
      have h := quad_concave_nonneg (c0 := -(63 / 10 : ℝ) / 2 - 6 * ((1 : ℝ) - 1))
        (c1 := 2 * (63 / 10 : ℝ) - 1 / 5 + 6 * (2 - (1 : ℝ))) (c2 := -6 * (1 : ℝ))
        h0 h1 (by norm_num) (by norm_num) (by norm_num)
      linarith only [h])
    (fun D h0 h1 => by
      have h := quad_concave_nonneg
        (c0 := -(29 / 12 : ℝ) * (63 / 10 : ℝ) - (841 / 6 : ℝ) * ((1 : ℝ) - 1))
        (c1 := 2 * (63 / 10 : ℝ) - 1 / 5 + (5 / 3 : ℝ) * (63 / 10 : ℝ) + 29 * (2 - (1 : ℝ)) + (580 / 3 : ℝ) * ((1 : ℝ) - 1))
        (c2 := -6 * (1 : ℝ) - 20 * (2 - (1 : ℝ)) - (200 / 3 : ℝ) * ((1 : ℝ) - 1))
        h0 h1 (by norm_num) (by norm_num) (by norm_num)
      linarith only [h])
    (fun D h0 h1 => by
      have h := mk_V0_phiP1 h0 h1
      unfold mk_V0_phiP1_pe at h; rw [pePhiP_eval] at h; simpa [PExpr.eval] using h)
    (fun D h0 h1 => by
      have h := mk_V0_phiP2 h0 h1
      unfold mk_V0_phiP2_pe at h; rw [pePhiP_eval] at h; simpa [PExpr.eval] using h)
    (fun D h0 h1 => by
      have h : 0 ≤ (4 * ((1 : ℝ) + 1)) * (D - (((63 / 10 : ℝ) + 4 * (1 : ℝ) - 2 + 16 / 5) / (8 * ((1 : ℝ) + 1)))) ^ 2 := by positivity
      nlinarith only [h])
    (fun D h0 h1 => by
      have h1' : 0 ≤ ((16 / 15 : ℝ) * ((1 : ℝ) + 1)) * (D - (6 - (4 / 15 : ℝ) * (2 - (63 / 10 : ℝ) - 4 * (1 : ℝ))) / ((32 / 15 : ℝ) * ((1 : ℝ) + 1))) ^ 2 := by positivity
      have h2' : 0 ≤ (4 * ((1 : ℝ) + 1)) * (D - (6 - (2 - (63 / 10 : ℝ) - 4 * (1 : ℝ))) / (8 * ((1 : ℝ) + 1))) ^ 2 := by positivity
      exact ⟨by nlinarith only [h1'], by nlinarith only [h2']⟩)
    (fun D h0 h1 => by
      have h := mk_V0_phiM1 h0 h1
      unfold mk_V0_phiM1_pe at h; rw [pePhiM_eval] at h; exact h)
    (fun D h0 h1 => by
      have h := mk_V0_phiM2 h0 h1
      unfold mk_V0_phiM2_pe at h; rw [pePhiM_eval] at h; exact h)
    (fun D h0 h1 => by
      have h := mk_V0_phiM3 h0 h1
      unfold mk_V0_phiM3_pe at h; rw [pePhiM_hyp_eval] at h; exact h)
    (fun w h0 h1 => by
      have h := mk_V0_a3_q0 h0 h1
      unfold mk_V0_a3_q0_pe at h; rw [peA3_q0_eval] at h; exact h)
    (fun w h0 h1 => by
      have h := mk_V0_a3_q1 h0 h1
      unfold mk_V0_a3_q1_pe at h; rw [peA3_q1_eval] at h; exact h)
    (fun w h0 h1 => by
      have h := mk_V0_a3_qend h0 h1
      unfold mk_V0_a3_qend_pe at h; rw [peA3_qend_eval] at h; exact h)


/-! #### Vertex `V1`: `b₂ = 27/5`, `b₄ = 8/7` (Zero Gauge: `g = 0`, `e = 0`) -/
private def mk_V1_phiP1_pe : PExpr :=
  pePhiP (27 / 5 : ℝ) (8 / 7 : ℝ) (.const (4 / 15))
private lemma mk_V1_phiP1 {D : ℝ} (h0 : (11 / 20 : ℝ) ≤ D) (h1 : D ≤ (28 / 25 : ℝ)) :
    0 ≤ (mk_V1_phiP1_pe).eval D := by
  have j0 := (mk_V1_phiP1_pe).matches_toJet (11 / 20 : ℝ)
  jet_eval [mk_V1_phiP1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j0
  have j1 := (mk_V1_phiP1_pe).matches_toJet (28 / 25 : ℝ)
  jet_eval [mk_V1_phiP1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j1
  have hdeg8 : (mk_V1_phiP1_pe).toPoly.natDegree ≤ 8 :=
    (mk_V1_phiP1_pe).natDegree_le.trans (by deg_norm [mk_V1_phiP1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend])
  have hdeg : (mk_V1_phiP1_pe).toPoly.natDegree ≤ 3 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k <;> jet_get)
  have hnn : PNonneg (mk_V1_phiP1_pe).toPoly 0 1 (11 / 20 : ℝ) (28 / 25 : ℝ) :=
    PNonneg.concave (j0.deriv_nonneg (k := 0) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.lin (by omega) (j0.deriv_nonneg (k := 2) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 2) (by omega) (by jet_get)))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1
private def mk_V1_phiP2_pe : PExpr :=
  pePhiP (27 / 5 : ℝ) (8 / 7 : ℝ) (.smul (20 / 9) (.var - .const 1))
private lemma mk_V1_phiP2 {D : ℝ} (h0 : (28 / 25 : ℝ) ≤ D) (h1 : D ≤ (29 / 20 : ℝ)) :
    0 ≤ (mk_V1_phiP2_pe).eval D := by
  have j0 := (mk_V1_phiP2_pe).matches_toJet (28 / 25 : ℝ)
  jet_eval [mk_V1_phiP2_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j0
  have j1 := (mk_V1_phiP2_pe).matches_toJet (29 / 20 : ℝ)
  jet_eval [mk_V1_phiP2_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j1
  have hdeg8 : (mk_V1_phiP2_pe).toPoly.natDegree ≤ 8 :=
    (mk_V1_phiP2_pe).natDegree_le.trans (by deg_norm [mk_V1_phiP2_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend])
  have hdeg : (mk_V1_phiP2_pe).toPoly.natDegree ≤ 3 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k <;> jet_get)
  have hnn : PNonneg (mk_V1_phiP2_pe).toPoly 0 1 (28 / 25 : ℝ) (29 / 20 : ℝ) :=
    PNonneg.inc (j0.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.concave (j0.deriv_nonneg (k := 1) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 1) (by omega) (by jet_get))
        (PNonneg.const (by omega) (j0.deriv_nonneg (k := 3) (by omega) (by jet_get))))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1
private def mk_V1_phiM1_pe : PExpr :=
  pePhiM (27 / 5 : ℝ) (8 / 7 : ℝ) (4 / 15 : ℝ)
private lemma mk_V1_phiM1 {D : ℝ} (h0 : (1 : ℝ) ≤ D) (h1 : D ≤ (43 / 16 : ℝ)) :
    0 ≤ (mk_V1_phiM1_pe).eval D := by
  have j0 := (mk_V1_phiM1_pe).matches_toJet (1 : ℝ)
  jet_eval [mk_V1_phiM1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j0
  have j1 := (mk_V1_phiM1_pe).matches_toJet (5 / 2 : ℝ)
  jet_eval [mk_V1_phiM1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j1
  have j2 := (mk_V1_phiM1_pe).matches_toJet (43 / 16 : ℝ)
  jet_eval [mk_V1_phiM1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j2
  have hdeg8 : (mk_V1_phiM1_pe).toPoly.natDegree ≤ 8 :=
    (mk_V1_phiM1_pe).natDegree_le.trans (by deg_norm [mk_V1_phiM1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend])
  have hdeg : (mk_V1_phiM1_pe).toPoly.natDegree ≤ 3 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k <;> jet_get)
  have hnn : PNonneg (mk_V1_phiM1_pe).toPoly 0 1 (1 : ℝ) (43 / 16 : ℝ) :=
    PNonneg.convex_tangent (5 / 2 : ℝ) (by norm_num) (by norm_num)
      (j1.tangent_nonneg (k := 0) (e := (1 : ℝ)) (by omega) (by jet_get))
      (j1.tangent_nonneg (k := 0) (e := (43 / 16 : ℝ)) (by omega) (by jet_get))
      (PNonneg.lin (by omega) (j0.deriv_nonneg (k := 2) (by omega) (by jet_get)) (j2.deriv_nonneg (k := 2) (by omega) (by jet_get)))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1
private def mk_V1_phiM2_pe : PExpr :=
  pePhiM (27 / 5 : ℝ) (8 / 7 : ℝ) (1 : ℝ)
private lemma mk_V1_phiM2 {D : ℝ} (h0 : (1 : ℝ) ≤ D) (h1 : D ≤ (29 / 20 : ℝ)) :
    0 ≤ (mk_V1_phiM2_pe).eval D := by
  have j0 := (mk_V1_phiM2_pe).matches_toJet (1 : ℝ)
  jet_eval [mk_V1_phiM2_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j0
  have j1 := (mk_V1_phiM2_pe).matches_toJet (29 / 20 : ℝ)
  jet_eval [mk_V1_phiM2_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j1
  have hdeg8 : (mk_V1_phiM2_pe).toPoly.natDegree ≤ 8 :=
    (mk_V1_phiM2_pe).natDegree_le.trans (by deg_norm [mk_V1_phiM2_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend])
  have hdeg : (mk_V1_phiM2_pe).toPoly.natDegree ≤ 3 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k <;> jet_get)
  have hnn : PNonneg (mk_V1_phiM2_pe).toPoly 0 1 (1 : ℝ) (29 / 20 : ℝ) :=
    PNonneg.dec (j1.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.quad_sq (by omega) (j0.deriv_pos (k := 3) (by omega) (by jet_get)) (j0.quad_disc_le (k := 1) (by omega) (by jet_get)))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1
private def mk_V1_phiM3_pe : PExpr :=
  pePhiM_hyp (27 / 5 : ℝ) (8 / 7 : ℝ)
private lemma mk_V1_phiM3 {D : ℝ} (h0 : (29 / 20 : ℝ) ≤ D) (h1 : D ≤ (43 / 16 : ℝ)) :
    0 ≤ (mk_V1_phiM3_pe).eval D := by
  have j0 := (mk_V1_phiM3_pe).matches_toJet (29 / 20 : ℝ)
  jet_eval [mk_V1_phiM3_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j0
  have j1 := (mk_V1_phiM3_pe).matches_toJet (43 / 16 : ℝ)
  jet_eval [mk_V1_phiM3_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j1
  have hdeg8 : (mk_V1_phiM3_pe).toPoly.natDegree ≤ 8 :=
    (mk_V1_phiM3_pe).natDegree_le.trans (by deg_norm [mk_V1_phiM3_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend])
  have hdeg : (mk_V1_phiM3_pe).toPoly.natDegree ≤ 2 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k <;> jet_get)
  have hnn : PNonneg (mk_V1_phiM3_pe).toPoly 0 1 (29 / 20 : ℝ) (43 / 16 : ℝ) :=
    PNonneg.concave (j0.deriv_nonneg (k := 0) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.const (by omega) (j0.deriv_nonneg (k := 2) (by omega) (by jet_get)))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1
private def mk_V1_a3_q0_pe : PExpr :=
  peA3_q0 (27 / 5 : ℝ) (8 / 7 : ℝ)
private lemma mk_V1_a3_q0 {w : ℝ} (h0 : (1 / 2 : ℝ) ≤ w) (h1 : w ≤ (12 / 13 : ℝ)) :
    0 ≤ (mk_V1_a3_q0_pe).eval w := by
  have j0 := (mk_V1_a3_q0_pe).matches_toJet (1 / 2 : ℝ)
  jet_eval [mk_V1_a3_q0_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j0
  have j1 := (mk_V1_a3_q0_pe).matches_toJet (23 / 40 : ℝ)
  jet_eval [mk_V1_a3_q0_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j1
  have j2 := (mk_V1_a3_q0_pe).matches_toJet (3 / 4 : ℝ)
  jet_eval [mk_V1_a3_q0_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j2
  have j3 := (mk_V1_a3_q0_pe).matches_toJet (12 / 13 : ℝ)
  jet_eval [mk_V1_a3_q0_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j3
  have hdeg8 : (mk_V1_a3_q0_pe).toPoly.natDegree ≤ 8 :=
    (mk_V1_a3_q0_pe).natDegree_le.trans (by deg_norm [mk_V1_a3_q0_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend])
  have hdeg : (mk_V1_a3_q0_pe).toPoly.natDegree ≤ 8 := hdeg8
  have hnn : PNonneg (mk_V1_a3_q0_pe).toPoly 0 1 (1 / 2 : ℝ) (12 / 13 : ℝ) :=
    PNonneg.convex_tangent (23 / 40 : ℝ) (by norm_num) (by norm_num)
      (j1.tangent_nonneg (k := 0) (e := (1 / 2 : ℝ)) (by omega) (by jet_get))
      (j1.tangent_nonneg (k := 0) (e := (12 / 13 : ℝ)) (by omega) (by jet_get))
      (PNonneg.inc (j0.deriv_nonneg (k := 2) (by omega) (by jet_get))
        (PNonneg.split (3 / 4 : ℝ)
          (PNonneg.inc (j0.deriv_nonneg (k := 3) (by omega) (by jet_get))
            (PNonneg.concave (j0.deriv_nonneg (k := 4) (by omega) (by jet_get)) (j2.deriv_nonneg (k := 4) (by omega) (by jet_get))
              (PNonneg.inc (j0.deriv_nonneg (k := 6) (by omega) (by jet_get))
                (PNonneg.lin (by omega) (j0.deriv_nonneg (k := 7) (by omega) (by jet_get)) (j2.deriv_nonneg (k := 7) (by omega) (by jet_get))))))
          (PNonneg.concave (j2.deriv_nonneg (k := 3) (by omega) (by jet_get)) (j3.deriv_nonneg (k := 3) (by omega) (by jet_get))
            (PNonneg.inc (j2.deriv_nonneg (k := 5) (by omega) (by jet_get))
              (PNonneg.inc (j2.deriv_nonneg (k := 6) (by omega) (by jet_get))
                (PNonneg.lin (by omega) (j2.deriv_nonneg (k := 7) (by omega) (by jet_get)) (j3.deriv_nonneg (k := 7) (by omega) (by jet_get))))))))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1
private def mk_V1_a3_q1_pe : PExpr :=
  peA3_q1 (27 / 5 : ℝ) (8 / 7 : ℝ)
private lemma mk_V1_a3_q1 {w : ℝ} (h0 : (1 / 2 : ℝ) ≤ w) (h1 : w ≤ (12 / 13 : ℝ)) :
    0 ≤ (mk_V1_a3_q1_pe).eval w := by
  have j0 := (mk_V1_a3_q1_pe).matches_toJet (1 / 2 : ℝ)
  jet_eval [mk_V1_a3_q1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j0
  have j1 := (mk_V1_a3_q1_pe).matches_toJet (3 / 4 : ℝ)
  jet_eval [mk_V1_a3_q1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j1
  have j2 := (mk_V1_a3_q1_pe).matches_toJet (12 / 13 : ℝ)
  jet_eval [mk_V1_a3_q1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j2
  have hdeg8 : (mk_V1_a3_q1_pe).toPoly.natDegree ≤ 8 :=
    (mk_V1_a3_q1_pe).natDegree_le.trans (by deg_norm [mk_V1_a3_q1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend])
  have hdeg : (mk_V1_a3_q1_pe).toPoly.natDegree ≤ 7 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k; jet_get)
  have hnn : PNonneg (mk_V1_a3_q1_pe).toPoly 0 1 (1 / 2 : ℝ) (12 / 13 : ℝ) :=
    PNonneg.inc (j0.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.split (3 / 4 : ℝ)
        (PNonneg.inc (j0.deriv_nonneg (k := 1) (by omega) (by jet_get))
          (PNonneg.concave (j0.deriv_nonneg (k := 2) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 2) (by omega) (by jet_get))
            (PNonneg.inc (j0.deriv_nonneg (k := 4) (by omega) (by jet_get))
              (PNonneg.inc (j0.deriv_nonneg (k := 5) (by omega) (by jet_get))
                (PNonneg.lin (by omega) (j0.deriv_nonneg (k := 6) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 6) (by omega) (by jet_get)))))))
        (PNonneg.concave (j1.deriv_nonneg (k := 1) (by omega) (by jet_get)) (j2.deriv_nonneg (k := 1) (by omega) (by jet_get))
          (PNonneg.inc (j1.deriv_nonneg (k := 3) (by omega) (by jet_get))
            (PNonneg.inc (j1.deriv_nonneg (k := 4) (by omega) (by jet_get))
              (PNonneg.inc (j1.deriv_nonneg (k := 5) (by omega) (by jet_get))
                (PNonneg.lin (by omega) (j1.deriv_nonneg (k := 6) (by omega) (by jet_get)) (j2.deriv_nonneg (k := 6) (by omega) (by jet_get))))))))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1
private def mk_V1_a3_qend_pe : PExpr :=
  peA3_qend (27 / 5 : ℝ) (8 / 7 : ℝ)
private lemma mk_V1_a3_qend {w : ℝ} (h0 : (1 / 2 : ℝ) ≤ w) (h1 : w ≤ (12 / 13 : ℝ)) :
    0 ≤ (mk_V1_a3_qend_pe).eval w := by
  have j0 := (mk_V1_a3_qend_pe).matches_toJet (1 / 2 : ℝ)
  jet_eval [mk_V1_a3_qend_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j0
  have j1 := (mk_V1_a3_qend_pe).matches_toJet (12 / 13 : ℝ)
  jet_eval [mk_V1_a3_qend_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j1
  have hdeg8 : (mk_V1_a3_qend_pe).toPoly.natDegree ≤ 8 :=
    (mk_V1_a3_qend_pe).natDegree_le.trans (by deg_norm [mk_V1_a3_qend_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend])
  have hdeg : (mk_V1_a3_qend_pe).toPoly.natDegree ≤ 7 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k; jet_get)
  have hnn : PNonneg (mk_V1_a3_qend_pe).toPoly 0 1 (1 / 2 : ℝ) (12 / 13 : ℝ) :=
    PNonneg.inc (j0.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.inc (j0.deriv_nonneg (k := 1) (by omega) (by jet_get))
        (PNonneg.inc (j0.deriv_nonneg (k := 2) (by omega) (by jet_get))
          (PNonneg.inc (j0.deriv_nonneg (k := 3) (by omega) (by jet_get))
            (PNonneg.inc (j0.deriv_nonneg (k := 4) (by omega) (by jet_get))
              (PNonneg.inc (j0.deriv_nonneg (k := 5) (by omega) (by jet_get))
                (PNonneg.lin (by omega) (j0.deriv_nonneg (k := 6) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 6) (by omega) (by jet_get))))))))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1

/-- **Zero-Gauge Master Kernel at `V1` (`b₂ = 27/5`, `b₄ = 8/7`):**
`0 ≤ masterP 27/5 8/7 (1/5) t (t - x - y) (1 + x y)` on all of `q₁ × q₅`. -/
theorem masterP_V1_nonneg {t x y : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 1 + t * x - x ^ 2) (hy : 0 ≤ 1 / 5 + t / Real.sqrt 5 * y - y ^ 2) :
    0 ≤ masterP (27 / 5 : ℝ) (8 / 7 : ℝ) (1 / 5 : ℝ) t (t - x - y) (1 + x * y) := by
  refine masterP_nonneg_q1_q5_of_pieces (b2 := (27 / 5 : ℝ)) (b4 := (8 / 7 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ht0 ht2 hx hy
    (fun D h0 h1 => by nlinarith [sq_nonneg (D - 1)])
    (fun D h0 h1 => by
      have h := quad_concave_nonneg (c0 := 0) (c1 := 2 * (27 / 5 : ℝ) - 1 / 5) (c2 := -6 * (8 / 7 : ℝ))
        h0 h1 (by norm_num) (by norm_num) (by norm_num)
      linarith only [h])
    (fun D h0 h1 => by
      have h := quad_concave_nonneg (c0 := -(27 / 5 : ℝ) / 2 - 6 * ((8 / 7 : ℝ) - 1))
        (c1 := 2 * (27 / 5 : ℝ) - 1 / 5 + 6 * (2 - (8 / 7 : ℝ))) (c2 := -6 * (8 / 7 : ℝ))
        h0 h1 (by norm_num) (by norm_num) (by norm_num)
      linarith only [h])
    (fun D h0 h1 => by
      have h := quad_concave_nonneg
        (c0 := -(29 / 12 : ℝ) * (27 / 5 : ℝ) - (841 / 6 : ℝ) * ((8 / 7 : ℝ) - 1))
        (c1 := 2 * (27 / 5 : ℝ) - 1 / 5 + (5 / 3 : ℝ) * (27 / 5 : ℝ) + 29 * (2 - (8 / 7 : ℝ)) + (580 / 3 : ℝ) * ((8 / 7 : ℝ) - 1))
        (c2 := -6 * (8 / 7 : ℝ) - 20 * (2 - (8 / 7 : ℝ)) - (200 / 3 : ℝ) * ((8 / 7 : ℝ) - 1))
        h0 h1 (by norm_num) (by norm_num) (by norm_num)
      linarith only [h])
    (fun D h0 h1 => by
      have h := mk_V1_phiP1 h0 h1
      unfold mk_V1_phiP1_pe at h; rw [pePhiP_eval] at h; simpa [PExpr.eval] using h)
    (fun D h0 h1 => by
      have h := mk_V1_phiP2 h0 h1
      unfold mk_V1_phiP2_pe at h; rw [pePhiP_eval] at h; simpa [PExpr.eval] using h)
    (fun D h0 h1 => by
      have h : 0 ≤ (4 * ((8 / 7 : ℝ) + 1)) * (D - (((27 / 5 : ℝ) + 4 * (8 / 7 : ℝ) - 2 + 16 / 5) / (8 * ((8 / 7 : ℝ) + 1)))) ^ 2 := by positivity
      nlinarith only [h])
    (fun D h0 h1 => by
      have h1' : 0 ≤ ((16 / 15 : ℝ) * ((8 / 7 : ℝ) + 1)) * (D - (6 - (4 / 15 : ℝ) * (2 - (27 / 5 : ℝ) - 4 * (8 / 7 : ℝ))) / ((32 / 15 : ℝ) * ((8 / 7 : ℝ) + 1))) ^ 2 := by positivity
      have h2' : 0 ≤ (4 * ((8 / 7 : ℝ) + 1)) * (D - (6 - (2 - (27 / 5 : ℝ) - 4 * (8 / 7 : ℝ))) / (8 * ((8 / 7 : ℝ) + 1))) ^ 2 := by positivity
      exact ⟨by nlinarith only [h1'], by nlinarith only [h2']⟩)
    (fun D h0 h1 => by
      have h := mk_V1_phiM1 h0 h1
      unfold mk_V1_phiM1_pe at h; rw [pePhiM_eval] at h; exact h)
    (fun D h0 h1 => by
      have h := mk_V1_phiM2 h0 h1
      unfold mk_V1_phiM2_pe at h; rw [pePhiM_eval] at h; exact h)
    (fun D h0 h1 => by
      have h := mk_V1_phiM3 h0 h1
      unfold mk_V1_phiM3_pe at h; rw [pePhiM_hyp_eval] at h; exact h)
    (fun w h0 h1 => by
      have h := mk_V1_a3_q0 h0 h1
      unfold mk_V1_a3_q0_pe at h; rw [peA3_q0_eval] at h; exact h)
    (fun w h0 h1 => by
      have h := mk_V1_a3_q1 h0 h1
      unfold mk_V1_a3_q1_pe at h; rw [peA3_q1_eval] at h; exact h)
    (fun w h0 h1 => by
      have h := mk_V1_a3_qend h0 h1
      unfold mk_V1_a3_qend_pe at h; rw [peA3_qend_eval] at h; exact h)


/-! #### Vertex `V2`: `b₂ = 119/20`, `b₄ = 9/7` (Zero Gauge: `g = 0`, `e = 0`) -/
private def mk_V2_phiP1_pe : PExpr :=
  pePhiP (119 / 20 : ℝ) (9 / 7 : ℝ) (.const (4 / 15))
private lemma mk_V2_phiP1 {D : ℝ} (h0 : (11 / 20 : ℝ) ≤ D) (h1 : D ≤ (28 / 25 : ℝ)) :
    0 ≤ (mk_V2_phiP1_pe).eval D := by
  have j0 := (mk_V2_phiP1_pe).matches_toJet (11 / 20 : ℝ)
  jet_eval [mk_V2_phiP1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j0
  have j1 := (mk_V2_phiP1_pe).matches_toJet (28 / 25 : ℝ)
  jet_eval [mk_V2_phiP1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j1
  have hdeg8 : (mk_V2_phiP1_pe).toPoly.natDegree ≤ 8 :=
    (mk_V2_phiP1_pe).natDegree_le.trans (by deg_norm [mk_V2_phiP1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend])
  have hdeg : (mk_V2_phiP1_pe).toPoly.natDegree ≤ 3 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k <;> jet_get)
  have hnn : PNonneg (mk_V2_phiP1_pe).toPoly 0 1 (11 / 20 : ℝ) (28 / 25 : ℝ) :=
    PNonneg.concave (j0.deriv_nonneg (k := 0) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.lin (by omega) (j0.deriv_nonneg (k := 2) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 2) (by omega) (by jet_get)))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1
private def mk_V2_phiP2_pe : PExpr :=
  pePhiP (119 / 20 : ℝ) (9 / 7 : ℝ) (.smul (20 / 9) (.var - .const 1))
private lemma mk_V2_phiP2 {D : ℝ} (h0 : (28 / 25 : ℝ) ≤ D) (h1 : D ≤ (29 / 20 : ℝ)) :
    0 ≤ (mk_V2_phiP2_pe).eval D := by
  have j0 := (mk_V2_phiP2_pe).matches_toJet (28 / 25 : ℝ)
  jet_eval [mk_V2_phiP2_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j0
  have j1 := (mk_V2_phiP2_pe).matches_toJet (29 / 20 : ℝ)
  jet_eval [mk_V2_phiP2_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j1
  have hdeg8 : (mk_V2_phiP2_pe).toPoly.natDegree ≤ 8 :=
    (mk_V2_phiP2_pe).natDegree_le.trans (by deg_norm [mk_V2_phiP2_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend])
  have hdeg : (mk_V2_phiP2_pe).toPoly.natDegree ≤ 3 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k <;> jet_get)
  have hnn : PNonneg (mk_V2_phiP2_pe).toPoly 0 1 (28 / 25 : ℝ) (29 / 20 : ℝ) :=
    PNonneg.inc (j0.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.concave (j0.deriv_nonneg (k := 1) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 1) (by omega) (by jet_get))
        (PNonneg.const (by omega) (j0.deriv_nonneg (k := 3) (by omega) (by jet_get))))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1
private def mk_V2_phiM1_pe : PExpr :=
  pePhiM (119 / 20 : ℝ) (9 / 7 : ℝ) (4 / 15 : ℝ)
private lemma mk_V2_phiM1 {D : ℝ} (h0 : (1 : ℝ) ≤ D) (h1 : D ≤ (43 / 16 : ℝ)) :
    0 ≤ (mk_V2_phiM1_pe).eval D := by
  have j0 := (mk_V2_phiM1_pe).matches_toJet (1 : ℝ)
  jet_eval [mk_V2_phiM1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j0
  have j1 := (mk_V2_phiM1_pe).matches_toJet (5 / 2 : ℝ)
  jet_eval [mk_V2_phiM1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j1
  have j2 := (mk_V2_phiM1_pe).matches_toJet (43 / 16 : ℝ)
  jet_eval [mk_V2_phiM1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j2
  have hdeg8 : (mk_V2_phiM1_pe).toPoly.natDegree ≤ 8 :=
    (mk_V2_phiM1_pe).natDegree_le.trans (by deg_norm [mk_V2_phiM1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend])
  have hdeg : (mk_V2_phiM1_pe).toPoly.natDegree ≤ 3 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k <;> jet_get)
  have hnn : PNonneg (mk_V2_phiM1_pe).toPoly 0 1 (1 : ℝ) (43 / 16 : ℝ) :=
    PNonneg.convex_tangent (5 / 2 : ℝ) (by norm_num) (by norm_num)
      (j1.tangent_nonneg (k := 0) (e := (1 : ℝ)) (by omega) (by jet_get))
      (j1.tangent_nonneg (k := 0) (e := (43 / 16 : ℝ)) (by omega) (by jet_get))
      (PNonneg.lin (by omega) (j0.deriv_nonneg (k := 2) (by omega) (by jet_get)) (j2.deriv_nonneg (k := 2) (by omega) (by jet_get)))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1
private def mk_V2_phiM2_pe : PExpr :=
  pePhiM (119 / 20 : ℝ) (9 / 7 : ℝ) (1 : ℝ)
private lemma mk_V2_phiM2 {D : ℝ} (h0 : (1 : ℝ) ≤ D) (h1 : D ≤ (29 / 20 : ℝ)) :
    0 ≤ (mk_V2_phiM2_pe).eval D := by
  have j0 := (mk_V2_phiM2_pe).matches_toJet (1 : ℝ)
  jet_eval [mk_V2_phiM2_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j0
  have j1 := (mk_V2_phiM2_pe).matches_toJet (29 / 20 : ℝ)
  jet_eval [mk_V2_phiM2_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j1
  have hdeg8 : (mk_V2_phiM2_pe).toPoly.natDegree ≤ 8 :=
    (mk_V2_phiM2_pe).natDegree_le.trans (by deg_norm [mk_V2_phiM2_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend])
  have hdeg : (mk_V2_phiM2_pe).toPoly.natDegree ≤ 3 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k <;> jet_get)
  have hnn : PNonneg (mk_V2_phiM2_pe).toPoly 0 1 (1 : ℝ) (29 / 20 : ℝ) :=
    PNonneg.dec (j1.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.quad_sq (by omega) (j0.deriv_pos (k := 3) (by omega) (by jet_get)) (j0.quad_disc_le (k := 1) (by omega) (by jet_get)))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1
private def mk_V2_phiM3_pe : PExpr :=
  pePhiM_hyp (119 / 20 : ℝ) (9 / 7 : ℝ)
private lemma mk_V2_phiM3 {D : ℝ} (h0 : (29 / 20 : ℝ) ≤ D) (h1 : D ≤ (43 / 16 : ℝ)) :
    0 ≤ (mk_V2_phiM3_pe).eval D := by
  have j0 := (mk_V2_phiM3_pe).matches_toJet (29 / 20 : ℝ)
  jet_eval [mk_V2_phiM3_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j0
  have j1 := (mk_V2_phiM3_pe).matches_toJet (43 / 16 : ℝ)
  jet_eval [mk_V2_phiM3_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j1
  have hdeg8 : (mk_V2_phiM3_pe).toPoly.natDegree ≤ 8 :=
    (mk_V2_phiM3_pe).natDegree_le.trans (by deg_norm [mk_V2_phiM3_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend])
  have hdeg : (mk_V2_phiM3_pe).toPoly.natDegree ≤ 2 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k <;> jet_get)
  have hnn : PNonneg (mk_V2_phiM3_pe).toPoly 0 1 (29 / 20 : ℝ) (43 / 16 : ℝ) :=
    PNonneg.concave (j0.deriv_nonneg (k := 0) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.const (by omega) (j0.deriv_nonneg (k := 2) (by omega) (by jet_get)))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1
private def mk_V2_a3_q0_pe : PExpr :=
  peA3_q0 (119 / 20 : ℝ) (9 / 7 : ℝ)
private lemma mk_V2_a3_q0 {w : ℝ} (h0 : (1 / 2 : ℝ) ≤ w) (h1 : w ≤ (12 / 13 : ℝ)) :
    0 ≤ (mk_V2_a3_q0_pe).eval w := by
  have j0 := (mk_V2_a3_q0_pe).matches_toJet (1 / 2 : ℝ)
  jet_eval [mk_V2_a3_q0_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j0
  have j1 := (mk_V2_a3_q0_pe).matches_toJet (13 / 25 : ℝ)
  jet_eval [mk_V2_a3_q0_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j1
  have j2 := (mk_V2_a3_q0_pe).matches_toJet (3 / 4 : ℝ)
  jet_eval [mk_V2_a3_q0_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j2
  have j3 := (mk_V2_a3_q0_pe).matches_toJet (12 / 13 : ℝ)
  jet_eval [mk_V2_a3_q0_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j3
  have hdeg8 : (mk_V2_a3_q0_pe).toPoly.natDegree ≤ 8 :=
    (mk_V2_a3_q0_pe).natDegree_le.trans (by deg_norm [mk_V2_a3_q0_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend])
  have hdeg : (mk_V2_a3_q0_pe).toPoly.natDegree ≤ 8 := hdeg8
  have hnn : PNonneg (mk_V2_a3_q0_pe).toPoly 0 1 (1 / 2 : ℝ) (12 / 13 : ℝ) :=
    PNonneg.convex_tangent (13 / 25 : ℝ) (by norm_num) (by norm_num)
      (j1.tangent_nonneg (k := 0) (e := (1 / 2 : ℝ)) (by omega) (by jet_get))
      (j1.tangent_nonneg (k := 0) (e := (12 / 13 : ℝ)) (by omega) (by jet_get))
      (PNonneg.inc (j0.deriv_nonneg (k := 2) (by omega) (by jet_get))
        (PNonneg.split (3 / 4 : ℝ)
          (PNonneg.inc (j0.deriv_nonneg (k := 3) (by omega) (by jet_get))
            (PNonneg.concave (j0.deriv_nonneg (k := 4) (by omega) (by jet_get)) (j2.deriv_nonneg (k := 4) (by omega) (by jet_get))
              (PNonneg.inc (j0.deriv_nonneg (k := 6) (by omega) (by jet_get))
                (PNonneg.lin (by omega) (j0.deriv_nonneg (k := 7) (by omega) (by jet_get)) (j2.deriv_nonneg (k := 7) (by omega) (by jet_get))))))
          (PNonneg.concave (j2.deriv_nonneg (k := 3) (by omega) (by jet_get)) (j3.deriv_nonneg (k := 3) (by omega) (by jet_get))
            (PNonneg.inc (j2.deriv_nonneg (k := 5) (by omega) (by jet_get))
              (PNonneg.inc (j2.deriv_nonneg (k := 6) (by omega) (by jet_get))
                (PNonneg.lin (by omega) (j2.deriv_nonneg (k := 7) (by omega) (by jet_get)) (j3.deriv_nonneg (k := 7) (by omega) (by jet_get))))))))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1
private def mk_V2_a3_q1_pe : PExpr :=
  peA3_q1 (119 / 20 : ℝ) (9 / 7 : ℝ)
private lemma mk_V2_a3_q1 {w : ℝ} (h0 : (1 / 2 : ℝ) ≤ w) (h1 : w ≤ (12 / 13 : ℝ)) :
    0 ≤ (mk_V2_a3_q1_pe).eval w := by
  have j0 := (mk_V2_a3_q1_pe).matches_toJet (1 / 2 : ℝ)
  jet_eval [mk_V2_a3_q1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j0
  have j1 := (mk_V2_a3_q1_pe).matches_toJet (3 / 4 : ℝ)
  jet_eval [mk_V2_a3_q1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j1
  have j2 := (mk_V2_a3_q1_pe).matches_toJet (12 / 13 : ℝ)
  jet_eval [mk_V2_a3_q1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j2
  have hdeg8 : (mk_V2_a3_q1_pe).toPoly.natDegree ≤ 8 :=
    (mk_V2_a3_q1_pe).natDegree_le.trans (by deg_norm [mk_V2_a3_q1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend])
  have hdeg : (mk_V2_a3_q1_pe).toPoly.natDegree ≤ 7 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k; jet_get)
  have hnn : PNonneg (mk_V2_a3_q1_pe).toPoly 0 1 (1 / 2 : ℝ) (12 / 13 : ℝ) :=
    PNonneg.inc (j0.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.split (3 / 4 : ℝ)
        (PNonneg.inc (j0.deriv_nonneg (k := 1) (by omega) (by jet_get))
          (PNonneg.concave (j0.deriv_nonneg (k := 2) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 2) (by omega) (by jet_get))
            (PNonneg.inc (j0.deriv_nonneg (k := 4) (by omega) (by jet_get))
              (PNonneg.inc (j0.deriv_nonneg (k := 5) (by omega) (by jet_get))
                (PNonneg.lin (by omega) (j0.deriv_nonneg (k := 6) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 6) (by omega) (by jet_get)))))))
        (PNonneg.concave (j1.deriv_nonneg (k := 1) (by omega) (by jet_get)) (j2.deriv_nonneg (k := 1) (by omega) (by jet_get))
          (PNonneg.inc (j1.deriv_nonneg (k := 3) (by omega) (by jet_get))
            (PNonneg.inc (j1.deriv_nonneg (k := 4) (by omega) (by jet_get))
              (PNonneg.inc (j1.deriv_nonneg (k := 5) (by omega) (by jet_get))
                (PNonneg.lin (by omega) (j1.deriv_nonneg (k := 6) (by omega) (by jet_get)) (j2.deriv_nonneg (k := 6) (by omega) (by jet_get))))))))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1
private def mk_V2_a3_qend_pe : PExpr :=
  peA3_qend (119 / 20 : ℝ) (9 / 7 : ℝ)
private lemma mk_V2_a3_qend {w : ℝ} (h0 : (1 / 2 : ℝ) ≤ w) (h1 : w ≤ (12 / 13 : ℝ)) :
    0 ≤ (mk_V2_a3_qend_pe).eval w := by
  have j0 := (mk_V2_a3_qend_pe).matches_toJet (1 / 2 : ℝ)
  jet_eval [mk_V2_a3_qend_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j0
  have j1 := (mk_V2_a3_qend_pe).matches_toJet (12 / 13 : ℝ)
  jet_eval [mk_V2_a3_qend_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j1
  have hdeg8 : (mk_V2_a3_qend_pe).toPoly.natDegree ≤ 8 :=
    (mk_V2_a3_qend_pe).natDegree_le.trans (by deg_norm [mk_V2_a3_qend_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend])
  have hdeg : (mk_V2_a3_qend_pe).toPoly.natDegree ≤ 7 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k; jet_get)
  have hnn : PNonneg (mk_V2_a3_qend_pe).toPoly 0 1 (1 / 2 : ℝ) (12 / 13 : ℝ) :=
    PNonneg.inc (j0.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.inc (j0.deriv_nonneg (k := 1) (by omega) (by jet_get))
        (PNonneg.inc (j0.deriv_nonneg (k := 2) (by omega) (by jet_get))
          (PNonneg.inc (j0.deriv_nonneg (k := 3) (by omega) (by jet_get))
            (PNonneg.inc (j0.deriv_nonneg (k := 4) (by omega) (by jet_get))
              (PNonneg.inc (j0.deriv_nonneg (k := 5) (by omega) (by jet_get))
                (PNonneg.lin (by omega) (j0.deriv_nonneg (k := 6) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 6) (by omega) (by jet_get))))))))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1

/-- **Zero-Gauge Master Kernel at `V2` (`b₂ = 119/20`, `b₄ = 9/7`):**
`0 ≤ masterP 119/20 9/7 (1/5) t (t - x - y) (1 + x y)` on all of `q₁ × q₅`. -/
theorem masterP_V2_nonneg {t x y : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 1 + t * x - x ^ 2) (hy : 0 ≤ 1 / 5 + t / Real.sqrt 5 * y - y ^ 2) :
    0 ≤ masterP (119 / 20 : ℝ) (9 / 7 : ℝ) (1 / 5 : ℝ) t (t - x - y) (1 + x * y) := by
  refine masterP_nonneg_q1_q5_of_pieces (b2 := (119 / 20 : ℝ)) (b4 := (9 / 7 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ht0 ht2 hx hy
    (fun D h0 h1 => by nlinarith [sq_nonneg (D - 1)])
    (fun D h0 h1 => by
      have h := quad_concave_nonneg (c0 := 0) (c1 := 2 * (119 / 20 : ℝ) - 1 / 5) (c2 := -6 * (9 / 7 : ℝ))
        h0 h1 (by norm_num) (by norm_num) (by norm_num)
      linarith only [h])
    (fun D h0 h1 => by
      have h := quad_concave_nonneg (c0 := -(119 / 20 : ℝ) / 2 - 6 * ((9 / 7 : ℝ) - 1))
        (c1 := 2 * (119 / 20 : ℝ) - 1 / 5 + 6 * (2 - (9 / 7 : ℝ))) (c2 := -6 * (9 / 7 : ℝ))
        h0 h1 (by norm_num) (by norm_num) (by norm_num)
      linarith only [h])
    (fun D h0 h1 => by
      have h := quad_concave_nonneg
        (c0 := -(29 / 12 : ℝ) * (119 / 20 : ℝ) - (841 / 6 : ℝ) * ((9 / 7 : ℝ) - 1))
        (c1 := 2 * (119 / 20 : ℝ) - 1 / 5 + (5 / 3 : ℝ) * (119 / 20 : ℝ) + 29 * (2 - (9 / 7 : ℝ)) + (580 / 3 : ℝ) * ((9 / 7 : ℝ) - 1))
        (c2 := -6 * (9 / 7 : ℝ) - 20 * (2 - (9 / 7 : ℝ)) - (200 / 3 : ℝ) * ((9 / 7 : ℝ) - 1))
        h0 h1 (by norm_num) (by norm_num) (by norm_num)
      linarith only [h])
    (fun D h0 h1 => by
      have h := mk_V2_phiP1 h0 h1
      unfold mk_V2_phiP1_pe at h; rw [pePhiP_eval] at h; simpa [PExpr.eval] using h)
    (fun D h0 h1 => by
      have h := mk_V2_phiP2 h0 h1
      unfold mk_V2_phiP2_pe at h; rw [pePhiP_eval] at h; simpa [PExpr.eval] using h)
    (fun D h0 h1 => by
      have h : 0 ≤ (4 * ((9 / 7 : ℝ) + 1)) * (D - (((119 / 20 : ℝ) + 4 * (9 / 7 : ℝ) - 2 + 16 / 5) / (8 * ((9 / 7 : ℝ) + 1)))) ^ 2 := by positivity
      nlinarith only [h])
    (fun D h0 h1 => by
      have h1' : 0 ≤ ((16 / 15 : ℝ) * ((9 / 7 : ℝ) + 1)) * (D - (6 - (4 / 15 : ℝ) * (2 - (119 / 20 : ℝ) - 4 * (9 / 7 : ℝ))) / ((32 / 15 : ℝ) * ((9 / 7 : ℝ) + 1))) ^ 2 := by positivity
      have h2' : 0 ≤ (4 * ((9 / 7 : ℝ) + 1)) * (D - (6 - (2 - (119 / 20 : ℝ) - 4 * (9 / 7 : ℝ))) / (8 * ((9 / 7 : ℝ) + 1))) ^ 2 := by positivity
      exact ⟨by nlinarith only [h1'], by nlinarith only [h2']⟩)
    (fun D h0 h1 => by
      have h := mk_V2_phiM1 h0 h1
      unfold mk_V2_phiM1_pe at h; rw [pePhiM_eval] at h; exact h)
    (fun D h0 h1 => by
      have h := mk_V2_phiM2 h0 h1
      unfold mk_V2_phiM2_pe at h; rw [pePhiM_eval] at h; exact h)
    (fun D h0 h1 => by
      have h := mk_V2_phiM3 h0 h1
      unfold mk_V2_phiM3_pe at h; rw [pePhiM_hyp_eval] at h; exact h)
    (fun w h0 h1 => by
      have h := mk_V2_a3_q0 h0 h1
      unfold mk_V2_a3_q0_pe at h; rw [peA3_q0_eval] at h; exact h)
    (fun w h0 h1 => by
      have h := mk_V2_a3_q1 h0 h1
      unfold mk_V2_a3_q1_pe at h; rw [peA3_q1_eval] at h; exact h)
    (fun w h0 h1 => by
      have h := mk_V2_a3_qend h0 h1
      unfold mk_V2_a3_qend_pe at h; rw [peA3_qend_eval] at h; exact h)


/-! #### Vertex `V3`: `b₂ = 13/2`, `b₄ = 9/7` (Zero Gauge: `g = 0`, `e = 0`) -/
private def mk_V3_phiP1_pe : PExpr :=
  pePhiP (13 / 2 : ℝ) (9 / 7 : ℝ) (.const (4 / 15))
private lemma mk_V3_phiP1 {D : ℝ} (h0 : (11 / 20 : ℝ) ≤ D) (h1 : D ≤ (28 / 25 : ℝ)) :
    0 ≤ (mk_V3_phiP1_pe).eval D := by
  have j0 := (mk_V3_phiP1_pe).matches_toJet (11 / 20 : ℝ)
  jet_eval [mk_V3_phiP1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j0
  have j1 := (mk_V3_phiP1_pe).matches_toJet (28 / 25 : ℝ)
  jet_eval [mk_V3_phiP1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j1
  have hdeg8 : (mk_V3_phiP1_pe).toPoly.natDegree ≤ 8 :=
    (mk_V3_phiP1_pe).natDegree_le.trans (by deg_norm [mk_V3_phiP1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend])
  have hdeg : (mk_V3_phiP1_pe).toPoly.natDegree ≤ 3 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k <;> jet_get)
  have hnn : PNonneg (mk_V3_phiP1_pe).toPoly 0 1 (11 / 20 : ℝ) (28 / 25 : ℝ) :=
    PNonneg.concave (j0.deriv_nonneg (k := 0) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.lin (by omega) (j0.deriv_nonneg (k := 2) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 2) (by omega) (by jet_get)))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1
private def mk_V3_phiP2_pe : PExpr :=
  pePhiP (13 / 2 : ℝ) (9 / 7 : ℝ) (.smul (20 / 9) (.var - .const 1))
private lemma mk_V3_phiP2 {D : ℝ} (h0 : (28 / 25 : ℝ) ≤ D) (h1 : D ≤ (29 / 20 : ℝ)) :
    0 ≤ (mk_V3_phiP2_pe).eval D := by
  have j0 := (mk_V3_phiP2_pe).matches_toJet (28 / 25 : ℝ)
  jet_eval [mk_V3_phiP2_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j0
  have j1 := (mk_V3_phiP2_pe).matches_toJet (29 / 20 : ℝ)
  jet_eval [mk_V3_phiP2_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j1
  have hdeg8 : (mk_V3_phiP2_pe).toPoly.natDegree ≤ 8 :=
    (mk_V3_phiP2_pe).natDegree_le.trans (by deg_norm [mk_V3_phiP2_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend])
  have hdeg : (mk_V3_phiP2_pe).toPoly.natDegree ≤ 3 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k <;> jet_get)
  have hnn : PNonneg (mk_V3_phiP2_pe).toPoly 0 1 (28 / 25 : ℝ) (29 / 20 : ℝ) :=
    PNonneg.inc (j0.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.concave (j0.deriv_nonneg (k := 1) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 1) (by omega) (by jet_get))
        (PNonneg.const (by omega) (j0.deriv_nonneg (k := 3) (by omega) (by jet_get))))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1
private def mk_V3_phiM1_pe : PExpr :=
  pePhiM (13 / 2 : ℝ) (9 / 7 : ℝ) (4 / 15 : ℝ)
private lemma mk_V3_phiM1 {D : ℝ} (h0 : (1 : ℝ) ≤ D) (h1 : D ≤ (43 / 16 : ℝ)) :
    0 ≤ (mk_V3_phiM1_pe).eval D := by
  have j0 := (mk_V3_phiM1_pe).matches_toJet (1 : ℝ)
  jet_eval [mk_V3_phiM1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j0
  have j1 := (mk_V3_phiM1_pe).matches_toJet (5 / 2 : ℝ)
  jet_eval [mk_V3_phiM1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j1
  have j2 := (mk_V3_phiM1_pe).matches_toJet (43 / 16 : ℝ)
  jet_eval [mk_V3_phiM1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j2
  have hdeg8 : (mk_V3_phiM1_pe).toPoly.natDegree ≤ 8 :=
    (mk_V3_phiM1_pe).natDegree_le.trans (by deg_norm [mk_V3_phiM1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend])
  have hdeg : (mk_V3_phiM1_pe).toPoly.natDegree ≤ 3 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k <;> jet_get)
  have hnn : PNonneg (mk_V3_phiM1_pe).toPoly 0 1 (1 : ℝ) (43 / 16 : ℝ) :=
    PNonneg.convex_tangent (5 / 2 : ℝ) (by norm_num) (by norm_num)
      (j1.tangent_nonneg (k := 0) (e := (1 : ℝ)) (by omega) (by jet_get))
      (j1.tangent_nonneg (k := 0) (e := (43 / 16 : ℝ)) (by omega) (by jet_get))
      (PNonneg.lin (by omega) (j0.deriv_nonneg (k := 2) (by omega) (by jet_get)) (j2.deriv_nonneg (k := 2) (by omega) (by jet_get)))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1
private def mk_V3_phiM2_pe : PExpr :=
  pePhiM (13 / 2 : ℝ) (9 / 7 : ℝ) (1 : ℝ)
private lemma mk_V3_phiM2 {D : ℝ} (h0 : (1 : ℝ) ≤ D) (h1 : D ≤ (29 / 20 : ℝ)) :
    0 ≤ (mk_V3_phiM2_pe).eval D := by
  have j0 := (mk_V3_phiM2_pe).matches_toJet (1 : ℝ)
  jet_eval [mk_V3_phiM2_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j0
  have j1 := (mk_V3_phiM2_pe).matches_toJet (29 / 20 : ℝ)
  jet_eval [mk_V3_phiM2_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j1
  have hdeg8 : (mk_V3_phiM2_pe).toPoly.natDegree ≤ 8 :=
    (mk_V3_phiM2_pe).natDegree_le.trans (by deg_norm [mk_V3_phiM2_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend])
  have hdeg : (mk_V3_phiM2_pe).toPoly.natDegree ≤ 3 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k <;> jet_get)
  have hnn : PNonneg (mk_V3_phiM2_pe).toPoly 0 1 (1 : ℝ) (29 / 20 : ℝ) :=
    PNonneg.dec (j1.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.quad_sq (by omega) (j0.deriv_pos (k := 3) (by omega) (by jet_get)) (j0.quad_disc_le (k := 1) (by omega) (by jet_get)))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1
private def mk_V3_phiM3_pe : PExpr :=
  pePhiM_hyp (13 / 2 : ℝ) (9 / 7 : ℝ)
private lemma mk_V3_phiM3 {D : ℝ} (h0 : (29 / 20 : ℝ) ≤ D) (h1 : D ≤ (43 / 16 : ℝ)) :
    0 ≤ (mk_V3_phiM3_pe).eval D := by
  have j0 := (mk_V3_phiM3_pe).matches_toJet (29 / 20 : ℝ)
  jet_eval [mk_V3_phiM3_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j0
  have j1 := (mk_V3_phiM3_pe).matches_toJet (43 / 16 : ℝ)
  jet_eval [mk_V3_phiM3_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j1
  have hdeg8 : (mk_V3_phiM3_pe).toPoly.natDegree ≤ 8 :=
    (mk_V3_phiM3_pe).natDegree_le.trans (by deg_norm [mk_V3_phiM3_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend])
  have hdeg : (mk_V3_phiM3_pe).toPoly.natDegree ≤ 2 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k <;> jet_get)
  have hnn : PNonneg (mk_V3_phiM3_pe).toPoly 0 1 (29 / 20 : ℝ) (43 / 16 : ℝ) :=
    PNonneg.concave (j0.deriv_nonneg (k := 0) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.const (by omega) (j0.deriv_nonneg (k := 2) (by omega) (by jet_get)))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1
private def mk_V3_a3_q0_pe : PExpr :=
  peA3_q0 (13 / 2 : ℝ) (9 / 7 : ℝ)
private lemma mk_V3_a3_q0 {w : ℝ} (h0 : (1 / 2 : ℝ) ≤ w) (h1 : w ≤ (12 / 13 : ℝ)) :
    0 ≤ (mk_V3_a3_q0_pe).eval w := by
  have j0 := (mk_V3_a3_q0_pe).matches_toJet (1 / 2 : ℝ)
  jet_eval [mk_V3_a3_q0_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j0
  have j1 := (mk_V3_a3_q0_pe).matches_toJet (3 / 4 : ℝ)
  jet_eval [mk_V3_a3_q0_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j1
  have j2 := (mk_V3_a3_q0_pe).matches_toJet (12 / 13 : ℝ)
  jet_eval [mk_V3_a3_q0_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j2
  have hdeg8 : (mk_V3_a3_q0_pe).toPoly.natDegree ≤ 8 :=
    (mk_V3_a3_q0_pe).natDegree_le.trans (by deg_norm [mk_V3_a3_q0_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend])
  have hdeg : (mk_V3_a3_q0_pe).toPoly.natDegree ≤ 8 := hdeg8
  have hnn : PNonneg (mk_V3_a3_q0_pe).toPoly 0 1 (1 / 2 : ℝ) (12 / 13 : ℝ) :=
    PNonneg.inc (j0.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.inc (j0.deriv_nonneg (k := 1) (by omega) (by jet_get))
        (PNonneg.split (3 / 4 : ℝ)
          (PNonneg.inc (j0.deriv_nonneg (k := 2) (by omega) (by jet_get))
            (PNonneg.inc (j0.deriv_nonneg (k := 3) (by omega) (by jet_get))
              (PNonneg.concave (j0.deriv_nonneg (k := 4) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 4) (by omega) (by jet_get))
                (PNonneg.inc (j0.deriv_nonneg (k := 6) (by omega) (by jet_get))
                  (PNonneg.lin (by omega) (j0.deriv_nonneg (k := 7) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 7) (by omega) (by jet_get)))))))
          (PNonneg.inc (j1.deriv_nonneg (k := 2) (by omega) (by jet_get))
            (PNonneg.concave (j1.deriv_nonneg (k := 3) (by omega) (by jet_get)) (j2.deriv_nonneg (k := 3) (by omega) (by jet_get))
              (PNonneg.inc (j1.deriv_nonneg (k := 5) (by omega) (by jet_get))
                (PNonneg.inc (j1.deriv_nonneg (k := 6) (by omega) (by jet_get))
                  (PNonneg.lin (by omega) (j1.deriv_nonneg (k := 7) (by omega) (by jet_get)) (j2.deriv_nonneg (k := 7) (by omega) (by jet_get)))))))))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1
private def mk_V3_a3_q1_pe : PExpr :=
  peA3_q1 (13 / 2 : ℝ) (9 / 7 : ℝ)
private lemma mk_V3_a3_q1 {w : ℝ} (h0 : (1 / 2 : ℝ) ≤ w) (h1 : w ≤ (12 / 13 : ℝ)) :
    0 ≤ (mk_V3_a3_q1_pe).eval w := by
  have j0 := (mk_V3_a3_q1_pe).matches_toJet (1 / 2 : ℝ)
  jet_eval [mk_V3_a3_q1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j0
  have j1 := (mk_V3_a3_q1_pe).matches_toJet (3 / 4 : ℝ)
  jet_eval [mk_V3_a3_q1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j1
  have j2 := (mk_V3_a3_q1_pe).matches_toJet (12 / 13 : ℝ)
  jet_eval [mk_V3_a3_q1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j2
  have hdeg8 : (mk_V3_a3_q1_pe).toPoly.natDegree ≤ 8 :=
    (mk_V3_a3_q1_pe).natDegree_le.trans (by deg_norm [mk_V3_a3_q1_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend])
  have hdeg : (mk_V3_a3_q1_pe).toPoly.natDegree ≤ 7 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k; jet_get)
  have hnn : PNonneg (mk_V3_a3_q1_pe).toPoly 0 1 (1 / 2 : ℝ) (12 / 13 : ℝ) :=
    PNonneg.inc (j0.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.split (3 / 4 : ℝ)
        (PNonneg.inc (j0.deriv_nonneg (k := 1) (by omega) (by jet_get))
          (PNonneg.concave (j0.deriv_nonneg (k := 2) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 2) (by omega) (by jet_get))
            (PNonneg.inc (j0.deriv_nonneg (k := 4) (by omega) (by jet_get))
              (PNonneg.inc (j0.deriv_nonneg (k := 5) (by omega) (by jet_get))
                (PNonneg.lin (by omega) (j0.deriv_nonneg (k := 6) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 6) (by omega) (by jet_get)))))))
        (PNonneg.concave (j1.deriv_nonneg (k := 1) (by omega) (by jet_get)) (j2.deriv_nonneg (k := 1) (by omega) (by jet_get))
          (PNonneg.inc (j1.deriv_nonneg (k := 3) (by omega) (by jet_get))
            (PNonneg.inc (j1.deriv_nonneg (k := 4) (by omega) (by jet_get))
              (PNonneg.inc (j1.deriv_nonneg (k := 5) (by omega) (by jet_get))
                (PNonneg.lin (by omega) (j1.deriv_nonneg (k := 6) (by omega) (by jet_get)) (j2.deriv_nonneg (k := 6) (by omega) (by jet_get))))))))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1
private def mk_V3_a3_qend_pe : PExpr :=
  peA3_qend (13 / 2 : ℝ) (9 / 7 : ℝ)
private lemma mk_V3_a3_qend {w : ℝ} (h0 : (1 / 2 : ℝ) ≤ w) (h1 : w ≤ (12 / 13 : ℝ)) :
    0 ≤ (mk_V3_a3_qend_pe).eval w := by
  have j0 := (mk_V3_a3_qend_pe).matches_toJet (1 / 2 : ℝ)
  jet_eval [mk_V3_a3_qend_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j0
  have j1 := (mk_V3_a3_qend_pe).matches_toJet (12 / 13 : ℝ)
  jet_eval [mk_V3_a3_qend_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend] j1
  have hdeg8 : (mk_V3_a3_qend_pe).toPoly.natDegree ≤ 8 :=
    (mk_V3_a3_qend_pe).natDegree_le.trans (by deg_norm [mk_V3_a3_qend_pe, pePhiP, pePhiM, pePhiM_hyp, peA3_D, peA3_sw, peA3_q0, peA3_q1, peA3_q2, peA3_q3, peA3_qend])
  have hdeg : (mk_V3_a3_qend_pe).toPoly.natDegree ≤ 7 :=
    j0.natDegree_le_of_degBound_le_eight hdeg8 (by intro k hk1 hk2; interval_cases k; jet_get)
  have hnn : PNonneg (mk_V3_a3_qend_pe).toPoly 0 1 (1 / 2 : ℝ) (12 / 13 : ℝ) :=
    PNonneg.inc (j0.deriv_nonneg (k := 0) (by omega) (by jet_get))
      (PNonneg.inc (j0.deriv_nonneg (k := 1) (by omega) (by jet_get))
        (PNonneg.inc (j0.deriv_nonneg (k := 2) (by omega) (by jet_get))
          (PNonneg.inc (j0.deriv_nonneg (k := 3) (by omega) (by jet_get))
            (PNonneg.inc (j0.deriv_nonneg (k := 4) (by omega) (by jet_get))
              (PNonneg.inc (j0.deriv_nonneg (k := 5) (by omega) (by jet_get))
                (PNonneg.lin (by omega) (j0.deriv_nonneg (k := 6) (by omega) (by jet_get)) (j1.deriv_nonneg (k := 6) (by omega) (by jet_get))))))))
  exact PExpr.nonneg_of_pnonneg hnn h0 h1

/-- **Zero-Gauge Master Kernel at `V3` (`b₂ = 13/2`, `b₄ = 9/7`):**
`0 ≤ masterP 13/2 9/7 (1/5) t (t - x - y) (1 + x y)` on all of `q₁ × q₅`. -/
theorem masterP_V3_nonneg {t x y : ℝ} (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 1 + t * x - x ^ 2) (hy : 0 ≤ 1 / 5 + t / Real.sqrt 5 * y - y ^ 2) :
    0 ≤ masterP (13 / 2 : ℝ) (9 / 7 : ℝ) (1 / 5 : ℝ) t (t - x - y) (1 + x * y) := by
  refine masterP_nonneg_q1_q5_of_pieces (b2 := (13 / 2 : ℝ)) (b4 := (9 / 7 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ht0 ht2 hx hy
    (fun D h0 h1 => by nlinarith [sq_nonneg (D - 1)])
    (fun D h0 h1 => by
      have h := quad_concave_nonneg (c0 := 0) (c1 := 2 * (13 / 2 : ℝ) - 1 / 5) (c2 := -6 * (9 / 7 : ℝ))
        h0 h1 (by norm_num) (by norm_num) (by norm_num)
      linarith only [h])
    (fun D h0 h1 => by
      have h := quad_concave_nonneg (c0 := -(13 / 2 : ℝ) / 2 - 6 * ((9 / 7 : ℝ) - 1))
        (c1 := 2 * (13 / 2 : ℝ) - 1 / 5 + 6 * (2 - (9 / 7 : ℝ))) (c2 := -6 * (9 / 7 : ℝ))
        h0 h1 (by norm_num) (by norm_num) (by norm_num)
      linarith only [h])
    (fun D h0 h1 => by
      have h := quad_concave_nonneg
        (c0 := -(29 / 12 : ℝ) * (13 / 2 : ℝ) - (841 / 6 : ℝ) * ((9 / 7 : ℝ) - 1))
        (c1 := 2 * (13 / 2 : ℝ) - 1 / 5 + (5 / 3 : ℝ) * (13 / 2 : ℝ) + 29 * (2 - (9 / 7 : ℝ)) + (580 / 3 : ℝ) * ((9 / 7 : ℝ) - 1))
        (c2 := -6 * (9 / 7 : ℝ) - 20 * (2 - (9 / 7 : ℝ)) - (200 / 3 : ℝ) * ((9 / 7 : ℝ) - 1))
        h0 h1 (by norm_num) (by norm_num) (by norm_num)
      linarith only [h])
    (fun D h0 h1 => by
      have h := mk_V3_phiP1 h0 h1
      unfold mk_V3_phiP1_pe at h; rw [pePhiP_eval] at h; simpa [PExpr.eval] using h)
    (fun D h0 h1 => by
      have h := mk_V3_phiP2 h0 h1
      unfold mk_V3_phiP2_pe at h; rw [pePhiP_eval] at h; simpa [PExpr.eval] using h)
    (fun D h0 h1 => by
      have h : 0 ≤ (4 * ((9 / 7 : ℝ) + 1)) * (D - (((13 / 2 : ℝ) + 4 * (9 / 7 : ℝ) - 2 + 16 / 5) / (8 * ((9 / 7 : ℝ) + 1)))) ^ 2 := by positivity
      nlinarith only [h])
    (fun D h0 h1 => by
      have h1' : 0 ≤ ((16 / 15 : ℝ) * ((9 / 7 : ℝ) + 1)) * (D - (6 - (4 / 15 : ℝ) * (2 - (13 / 2 : ℝ) - 4 * (9 / 7 : ℝ))) / ((32 / 15 : ℝ) * ((9 / 7 : ℝ) + 1))) ^ 2 := by positivity
      have h2' : 0 ≤ (4 * ((9 / 7 : ℝ) + 1)) * (D - (6 - (2 - (13 / 2 : ℝ) - 4 * (9 / 7 : ℝ))) / (8 * ((9 / 7 : ℝ) + 1))) ^ 2 := by positivity
      exact ⟨by nlinarith only [h1'], by nlinarith only [h2']⟩)
    (fun D h0 h1 => by
      have h := mk_V3_phiM1 h0 h1
      unfold mk_V3_phiM1_pe at h; rw [pePhiM_eval] at h; exact h)
    (fun D h0 h1 => by
      have h := mk_V3_phiM2 h0 h1
      unfold mk_V3_phiM2_pe at h; rw [pePhiM_eval] at h; exact h)
    (fun D h0 h1 => by
      have h := mk_V3_phiM3 h0 h1
      unfold mk_V3_phiM3_pe at h; rw [pePhiM_hyp_eval] at h; exact h)
    (fun w h0 h1 => by
      have h := mk_V3_a3_q0 h0 h1
      unfold mk_V3_a3_q0_pe at h; rw [peA3_q0_eval] at h; exact h)
    (fun w h0 h1 => by
      have h := mk_V3_a3_q1 h0 h1
      unfold mk_V3_a3_q1_pe at h; rw [peA3_q1_eval] at h; exact h)
    (fun w h0 h1 => by
      have h := mk_V3_a3_qend h0 h1
      unfold mk_V3_a3_qend_pe at h; rw [peA3_qend_eval] at h; exact h)

/-! ### Part IV: 4-Vertex Zero-Gauge Convex Hull & Flagship Uniform All-`d ≥ 5` Theorems -/

/-- **Zero-Gauge 4-Vertex Convex Hull Master Kernel (`d ≥ 5`):**
For every `(u, b₂)` in the 4-vertex hull `V₀=(0, 63/10)`, `V₁=(1/2, 27/5)`, `V₂=(1, 119/20)`,
`V₃=(1, 13/2)` with `b₄ = 1 + (2/7) u`, `0 ≤ masterP b₂ b₄ (1/5) t (t - x - y) (1 + x y)` on `q₁ × q₅`. -/
lemma masterP_hull_q1_q5 {u b2 t x y : ℝ}
    (_hu0 : 0 ≤ u) (hu1 : u ≤ 1) (ht0 : 0 ≤ t) (ht2 : t ^ 2 ≤ 2)
    (hx : 0 ≤ 1 + t * x - x ^ 2) (hy : 0 ≤ 1 / 5 + t / Real.sqrt 5 * y - y ^ 2)
    (hb_top : b2 ≤ 63 / 10 + (1 / 5 : ℝ) * u)
    (hb_botL : u ≤ 1 / 2 → 63 / 10 - (9 / 5 : ℝ) * u ≤ b2)
    (hb_botR : 1 / 2 ≤ u → 27 / 5 + (11 / 10 : ℝ) * (u - 1 / 2) ≤ b2) :
    0 ≤ masterP b2 (1 + (2 / 7 : ℝ) * u) (1 / 5 : ℝ) t (t - x - y) (1 + x * y) := by
  have hV0 := masterP_V0_nonneg ht0 ht2 hx hy
  have hV1 := masterP_V1_nonneg ht0 ht2 hx hy
  have hV2 := masterP_V2_nonneg ht0 ht2 hx hy
  have hV3 := masterP_V3_nonneg ht0 ht2 hx hy
  have hlin : ∀ (w0 w1 w2 w3 : ℝ), 0 ≤ w0 → 0 ≤ w1 → 0 ≤ w2 → 0 ≤ w3 →
      w0 + w1 + w2 + w3 = 1 →
      (63 / 10 : ℝ) * w0 + (27 / 5 : ℝ) * w1 + (119 / 20 : ℝ) * w2 + (13 / 2 : ℝ) * w3 = b2 →
      (1 : ℝ) * w0 + (8 / 7 : ℝ) * w1 + (9 / 7 : ℝ) * w2 + (9 / 7 : ℝ) * w3 = 1 + (2 / 7 : ℝ) * u →
      0 ≤ masterP b2 (1 + (2 / 7 : ℝ) * u) (1 / 5 : ℝ) t (t - x - y) (1 + x * y) := by
    intro w0 w1 w2 w3 hw0 hw1 hw2 hw3 hsum hb2 hb4
    have hid : masterP b2 (1 + (2 / 7 : ℝ) * u) (1 / 5 : ℝ) t (t - x - y) (1 + x * y) =
        w0 * masterP (63 / 10 : ℝ) (1 : ℝ) (1 / 5 : ℝ) t (t - x - y) (1 + x * y) +
        w1 * masterP (27 / 5 : ℝ) (8 / 7 : ℝ) (1 / 5 : ℝ) t (t - x - y) (1 + x * y) +
        w2 * masterP (119 / 20 : ℝ) (9 / 7 : ℝ) (1 / 5 : ℝ) t (t - x - y) (1 + x * y) +
        w3 * masterP (13 / 2 : ℝ) (9 / 7 : ℝ) (1 / 5 : ℝ) t (t - x - y) (1 + x * y) := by
      rw [← hb2, ← hb4]
      unfold masterP
      linear_combination -(1 / 5 : ℝ) * (1 + x * y) ^ 3 * hsum.symm +
        12 * (1 + x * y) ^ 3 * t * (t - x - y) * hsum.symm +
        6 * (1 + x * y) ^ 2 * t ^ 2 * (t - x - y) ^ 2 * hsum.symm -
        2 * (1 + x * y) * (2 * (1 + x * y) + 1) * t * (t - x - y) ^ 3 * hsum.symm
    rw [hid]; positivity
  rcases le_or_gt u (1 / 2) with huL | huR
  · -- Triangle `V₀(0, 63/10) - V₁(1/2, 27/5) - V₃(1, 13/2)` (`w2 = 0`):
    have hbot := hb_botL huL
    set w1 : ℝ := (63 / 10 + (1 / 5 : ℝ) * u - b2) / 1
    set w3 : ℝ := u - w1 / 2
    set w0 : ℝ := 1 - w1 - w3
    refine hlin w0 w1 0 w3 ?_ ?_ le_rfl ?_ ?_ ?_ ?_
    · dsimp [w0, w1, w3]; linarith
    · dsimp [w1]; linarith
    · dsimp [w3, w1]; linarith
    · dsimp [w0, w1, w3]; ring
    · dsimp [w0, w1, w3]; ring
    · dsimp [w0, w1, w3]; ring
  · -- Split along the diagonal `V₁-V₃`: `b2 = 27/5 + (11/5)*(u - 1/2)`.
    have hbot := hb_botR huR.le
    rcases le_or_gt b2 (27 / 5 + (11 / 5 : ℝ) * (u - 1 / 2)) with hlo_d | hhi_d
    · -- Below diagonal `V₁-V₃`: triangle `V₁ - V₂ - V₃` (`w0 = 0`)!
      set a1 : ℝ := 2 * (1 - u)
      set a3 : ℝ := (20 / 11 : ℝ) * (b2 - (27 / 5 + (11 / 10 : ℝ) * (u - 1 / 2)))
      set a2 : ℝ := 1 - a1 - a3
      refine hlin 0 a1 a2 a3 le_rfl ?_ ?_ ?_ ?_ ?_ ?_
      · dsimp [a1]; linarith
      · dsimp [a2, a1, a3]; linarith
      · dsimp [a3]; linarith
      · dsimp [a1, a2, a3]; ring
      · dsimp [a1, a2, a3]; ring
      · dsimp [a1, a2, a3]; ring
    · -- Above diagonal `V₁-V₃`: triangle `V₀ - V₁ - V₃` (`w2 = 0`)!
      set c1 : ℝ := 63 / 10 + (1 / 5 : ℝ) * u - b2
      set c3 : ℝ := u - c1 / 2
      set c0 : ℝ := 1 - c1 - c3
      refine hlin c0 c1 0 c3 ?_ ?_ le_rfl ?_ ?_ ?_ ?_
      · dsimp [c0, c1, c3]; linarith
      · dsimp [c1]; linarith
      · dsimp [c3, c1]; linarith
      · dsimp [c0, c1, c3]; ring
      · dsimp [c0, c1, c3]; ring
      · dsimp [c0, c1, c3]; ring

/-- **Zero-Gauge Integrated Master Kernel Step (`d ≥ 5`):**
`b₂ Δ_k M₂ - 2 t Δ_k M₃ + (1 + (2/7) u) Δ_k M₄ + (1/5) M_k^{(2)} M₂ ≤ 0` (ZERO gauge terms!). -/
private lemma ladder_master_kernel_step_d5 {d : ℕ} (hd : 5 ≤ d) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) (hKS : (d : ℝ) * (1 - p - q) ^ 2 = 1) (hqp : q ≤ p)
    (hsliver : p ^ 2 - 4 * p * q + q ^ 2 ≤ 0) (n k : ℕ) {u b2 : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hb_top : b2 ≤ 63 / 10 + (1 / 5 : ℝ) * u)
    (hb_botL : u ≤ 1 / 2 → 63 / 10 - (9 / 5 : ℝ) * u ≤ b2)
    (hb_botR : 1 / 2 ≤ u → 27 / 5 + (11 / 10 : ℝ) * (u - 1 / 2) ≤ b2) :
    b2 * ladderD d p q n k 2 - 2 * statT p q * ladderD d p q n k 3 +
      (1 + (2 / 7 : ℝ) * u) * ladderD d p q n k 4 +
      (1 / 5 : ℝ) * ladderMk d p q n k 2 * edgeM2 d p q n ≤ 0 := by
  have hd_pos : 0 < d := by omega
  have ht0 := statT_nonneg hp0 hq0 hqp
  have ht2 := statT_sq_le_two hp0 hq0 hsliver
  set t := statT p q
  set b4 := 1 + (2 / 7 : ℝ) * u
  have hD2 := ladderD_eq_sum_k2 (d := d) hp0 hq0 hpq n k
  have hD3 := ladderD_eq_sum_k3 (d := d) hp0 hq0 hpq n k
  have hD4 := ladderD_eq_sum_k4 (d := d) hp0 hq0 hpq n k
  have hlhs_eq : b2 * ladderD d p q n k 2 - 2 * t * ladderD d p q n k 3 +
      b4 * ladderD d p q n k 4 + (1 / 5 : ℝ) * ladderMk d p q n k 2 * edgeM2 d p q n =
      ∑ a : LadderState d n k, ∑ b : DTree d n,
        ladderMu d p q n k a * edgeMu d p q n b *
          (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 *
            (b2 * kernQ2 t (ladderX d p q n k a) (edgeX d p q n b) -
              2 * t * kernQ3 t (ladderX d p q n k a) (edgeX d p q n b) +
              b4 * kernQ4 t (ladderX d p q n k a) (edgeX d p q n b) + (1 / 5 : ℝ))) := by
    have hsplit : ∀ a b,
        ladderMu d p q n k a * edgeMu d p q n b *
          (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 *
            (b2 * kernQ2 t (ladderX d p q n k a) (edgeX d p q n b) -
              2 * t * kernQ3 t (ladderX d p q n k a) (edgeX d p q n b) +
              b4 * kernQ4 t (ladderX d p q n k a) (edgeX d p q n b) + (1 / 5 : ℝ))) =
        b2 * (ladderMu d p q n k a * edgeMu d p q n b *
          (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 *
            kernQ2 t (ladderX d p q n k a) (edgeX d p q n b))) -
        (2 * t) * (ladderMu d p q n k a * edgeMu d p q n b *
          (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 *
            kernQ3 t (ladderX d p q n k a) (edgeX d p q n b))) +
        b4 * (ladderMu d p q n k a * edgeMu d p q n b *
          (ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 *
            kernQ4 t (ladderX d p q n k a) (edgeX d p q n b))) +
        (1 / 5 : ℝ) * ((ladderMu d p q n k a * ladderX d p q n k a ^ 2) *
          (edgeMu d p q n b * edgeX d p q n b ^ 2)) := fun a b => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← hD2, ← hD3, ← hD4]
    unfold ladderMk edgeM2 edgePhiX; ring
  rw [hlhs_eq]
  refine Finset.sum_nonpos fun a _ => Finset.sum_nonpos fun b _ => ?_
  have hx := ladderX_support_q1 (by omega) hp0 hq0 hpq hKS hqp hsliver n k a
  have hy := q5_of_qd (by exact_mod_cast hd) ht0 (edgeX_support_nonneg hd_pos hp0 hq0 hpq hKS n b)
  have hP := masterP_hull_q1_q5 hu0 hu1 ht0 ht2 hx hy hb_top hb_botL hb_botR
  have hy4 := q4_of_qd (by norm_num : (4 : ℝ) ≤ 5) ht0 hy
  have hD_pos : 0 < 1 + ladderX d p q n k a * edgeX d p q n b := by
    linarith [(mergeD_ge_half_q1_q4 ht0 ht2 hx hy4).2]
  have hQ_le : b2 * kernQ2 t (ladderX d p q n k a) (edgeX d p q n b) -
      2 * t * kernQ3 t (ladderX d p q n k a) (edgeX d p q n b) +
      b4 * kernQ4 t (ladderX d p q n k a) (edgeX d p q n b) + (1 / 5 : ℝ) ≤ 0 := by
    have hid := masterP_eq_neg_D3_mul b2 b4 (1 / 5 : ℝ) t (ladderX d p q n k a) (edgeX d p q n b)
      (ne_of_gt hD_pos)
    have hD3_pos : 0 < (1 + ladderX d p q n k a * edgeX d p q n b) ^ 3 := pow_pos hD_pos 3
    nlinarith only [hid, hP, hD3_pos]
  have hμ : 0 ≤ ladderMu d p q n k a * edgeMu d p q n b :=
    mul_nonneg (ladderMu_pos (d := d) hp0 hq0 hpq n k a).le (edgeMu_pos (d := d) hp0 hq0 hpq n b).le
  have hxy : 0 ≤ ladderX d p q n k a ^ 2 * edgeX d p q n b ^ 2 := by positivity
  exact mul_nonpos_of_nonneg_of_nonpos hμ (mul_nonpos_of_nonneg_of_nonpos hxy hQ_le)

private lemma quad_residual_le {M2 M3 M4 t dS B : ℝ} (hM2 : 0 < M2) (hM4 : 0 ≤ M4)
    (hB : 0 < B) (ht2 : t ^ 2 ≤ 2) (hCS : M3 ^ 2 ≤ M2 * M4) :
    -4 * dS * (t * M3) - B * M4 ≤ 8 * dS ^ 2 * M2 / B := by
  rw [le_div_iff₀ hB]
  rcases eq_or_lt_of_le hM4 with hM4_0 | hM4_pos
  · have hM3_0 : M3 = 0 := by
      have : M3 ^ 2 ≤ 0 := by rw [← hM4_0, mul_zero] at hCS; exact hCS
      exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg M3))
    rw [← hM4_0, hM3_0]; nlinarith only [sq_nonneg dS, hM2]
  · have htM3_sq : (t * M3) ^ 2 ≤ 2 * M2 * M4 := by
      have h1 : (t * M3) ^ 2 = t ^ 2 * M3 ^ 2 := by ring
      have h2 : t ^ 2 * M3 ^ 2 ≤ 2 * M3 ^ 2 := mul_le_mul_of_nonneg_right ht2 (sq_nonneg M3)
      nlinarith only [h1, h2, hCS]
    have hmul : 0 ≤ M4 * (B ^ 2 * M4 + 4 * B * dS * (t * M3) + 8 * dS ^ 2 * M2) := by
      have hid : M4 * (B ^ 2 * M4 + 4 * B * dS * (t * M3) + 8 * dS ^ 2 * M2) =
          (B * M4 + 2 * dS * (t * M3)) ^ 2 + 4 * dS ^ 2 * (2 * M2 * M4 - (t * M3) ^ 2) := by ring
      rw [hid]
      have h1 : 0 ≤ (B * M4 + 2 * dS * (t * M3)) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ 4 * dS ^ 2 * (2 * M2 * M4 - (t * M3) ^ 2) :=
        mul_nonneg (by positivity) (by linarith only [htM3_sq])
      linarith only [h1, h2]
    have hpos_div : 0 ≤ B ^ 2 * M4 + 4 * B * dS * (t * M3) + 8 * dS ^ 2 * M2 := by
      by_contra hlt; push Not at hlt; nlinarith only [hmul, hlt, hM4_pos]
    nlinarith only [hpos_div]

set_option maxHeartbeats 800000 in
-- full one-step Lyapunov assembly
/-- **One-Step Uniform-in-`d` Zero-Gauge Quadratic Contraction (`d ≥ 5`):**
`log Ψ₅(n + 1) - log Ψ₅(n) ≤ -(1/2000) (d M₂(n))²` whenever `M₂(n) > 0`. -/
private lemma rgLogPsi5_step_le {d : ℕ} (hd : 5 ≤ d) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : p + q < 1) (hKS : (d : ℝ) * (1 - p - q) ^ 2 = 1) (hqp : q ≤ p)
    (hsliver : p ^ 2 - 4 * p * q + q ^ 2 ≤ 0) (n : ℕ) (hM2_pos : 0 < edgeM2 d p q n) :
    rgLogPsi5 d p q (n + 1) - rgLogPsi5 d p q n ≤
      -(1 / 2000 : ℝ) * ((d : ℝ) * edgeM2 d p q n) ^ 2 := by
  have hd_ge : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hdm1_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := Nat.cast_sub (by omega)
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hsd_ne : Real.sqrt d ≠ 0 := ne_of_gt hsd_pos
  have hsd_sq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd_pos.le
  have ht2 := statT_sq_le_two hp0 hq0 hsliver
  set M2 := edgeM2 d p q n; set M3 := edgeM3 d p q n; set M4 := edgeM4 d p q n
  set M2' := edgeM2 d p q (n + 1); set M3' := edgeM3 d p q (n + 1); set M4' := edgeM4 d p q (n + 1)
  set s := (d : ℝ) * M2; set t := statT p q
  have hs0 : 0 < s := mul_pos hd_pos hM2_pos
  have hs1 : s ≤ 1 := by
    have hM2_le := edgeM2_le_inv_d (by omega) hp0 hq0 hpq hKS n
    have := mul_le_mul_of_nonneg_left hM2_le hd_pos.le
    have h1 : (d : ℝ) * (1 / (d : ℝ)) = 1 := by field_simp [hd_ne]
    dsimp [s]; linarith only [this, h1]
  have ⟨hM2'_pos, hM_i2_lb⟩ := ladderM2_lower_exp (by omega) hp0 hq0 hpq hKS hqp hsliver n hM2_pos
  have hS2 : (d : ℝ) * (M2' - M2) = ∑ i ∈ Finset.range (d - 1), ladderD d p q n i 2 := by
    have ht := ladderMk_eq_telescope d p q n 2 (d - 1)
    have h1 := edgeM2_succ_eq_ladder (by omega) hp0 hq0 hpq hKS n
    have hM2_def : edgePhiX d p q (fun x => x ^ 2) n = M2 := rfl
    change (d : ℝ) * (edgeM2 d p q (n + 1) - M2) = _
    rw [h1, ht, hdm1_cast, hM2_def]; field_simp [hd_ne]; ring
  have hM2' : M2' = M2 + (1 / (d : ℝ)) * ∑ i ∈ Finset.range (d - 1), ladderD d p q n i 2 := by
    field_simp [hd_ne] at hS2 ⊢; linarith
  have hM3' : M3' = (1 / Real.sqrt d) * M3 +
      (1 / ((d : ℝ) * Real.sqrt d)) * ∑ i ∈ Finset.range (d - 1), ladderD d p q n i 3 := by
    have ht := ladderMk_eq_telescope d p q n 3 (d - 1)
    have h1 := edgeM3_succ_eq_ladder (by omega) hp0 hq0 hpq hKS n
    change edgeM3 d p q (n + 1) = _
    rw [h1, ht, hdm1_cast]
    change (1 / ((d : ℝ) * Real.sqrt d)) *
        (((d : ℝ) - 1 + 1) * M3 + ∑ i ∈ Finset.range (d - 1), ladderD d p q n i 3) = _
    field_simp [hd_ne, hsd_ne]; ring
  have hM4' : M4' = (1 / (d : ℝ)) * M4 +
      (1 / (d : ℝ) ^ 2) * ∑ i ∈ Finset.range (d - 1), ladderD d p q n i 4 := by
    have ht := ladderMk_eq_telescope d p q n 4 (d - 1)
    have h1 := edgeM4_succ_eq_ladder (by omega) hp0 hq0 hpq hKS n
    change edgeM4 d p q (n + 1) = _
    rw [h1, ht, hdm1_cast]
    change (1 / (d : ℝ) ^ 2) *
        (((d : ℝ) - 1 + 1) * M4 + ∑ i ∈ Finset.range (d - 1), ladderD d p q n i 4) = _
    field_simp [hd_ne]; ring
  have ⟨hE_Brem_pos, hE_rat, hE_floor⟩ := lemma_E_closure_d5 hd hs0 hs1
  set c := rgC5 d; set lam := rgLam5 d; set ares := (Real.sqrt d + 1) / (d : ℝ)
  have ⟨hc_lo, hc_hi⟩ := rgC5_bounds hd
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hc_le_d : c ≤ (d : ℝ) := rgC5_le_d hd
  have hlam_nn : 0 ≤ lam := rgLam5_nonneg hd
  have hares_pos : 0 < ares := by dsimp [ares]; positivity
  set q_rg := 1 - c * s / (d : ℝ)
  set dS := ((1 + lam * s) / (d : ℝ)) * rgP5 d s - ((d : ℝ) - 1) / 2
  set B_rem := (Real.sqrt d + 1) * ((d : ℝ) - 1) - (81 / 14 : ℝ) * (((d : ℝ) - 1) / 2 + dS)
  set contr := (1 / 5 : ℝ) * ((1 - Real.exp (-2 * s)) / (2 * s)) * (s / (d : ℝ)) ^ 2 *
    (ares * ((d : ℝ) * ((d : ℝ) - 1) / 2) +
      ((1 + lam * s) / (c * s)) * ((d : ℝ) * ((d : ℝ) - 1) / 2 - rgP5 d s))
  have hq_nn : 0 ≤ q_rg := by
    dsimp [q_rg]; rw [sub_nonneg, div_le_one hd_pos]; nlinarith only [hc_le_d, hc_pos, hs0, hs1]
  have hq_le1 : q_rg ≤ 1 := by
    dsimp [q_rg]
    have : 0 ≤ c * s / (d : ℝ) := by positivity
    linarith
  let c1 : ℝ := (1 + lam * s) / (d : ℝ)
  let w_μ : ℕ → ℝ := fun i => c1 * q_rg ^ (d - 2 - i)
  let w_A : ℕ → ℝ := fun i => ((1 + lam * s) / (c * s)) * (1 - q_rg ^ (d - 2 - i))
  have hw_μ_nn : ∀ i, 0 ≤ w_μ i := fun i =>
    mul_nonneg (div_nonneg (by nlinarith only [hlam_nn, hs0]) hd_pos.le) (pow_nonneg hq_nn _)
  have hw_Ico : ∀ i ∈ Finset.range (d - 1),
      ∑ j ∈ Finset.Ico (i + 1) (d - 1), w_μ j = w_A i := fun i hi => by
    have hi_lt : i < d - 1 := Finset.mem_range.mp hi
    have hgeo := sum_Ico_pow_rev q_rg hi_lt
    have h1mq : 1 - q_rg = c * s / (d : ℝ) := by dsimp [q_rg]; ring
    have hnat : ∀ j, d - 1 - 1 - j = d - 2 - j := fun j => by omega
    have hsum : ∑ j ∈ Finset.Ico (i + 1) (d - 1), w_μ j =
        c1 * ∑ j ∈ Finset.Ico (i + 1) (d - 1), q_rg ^ (d - 1 - 1 - j) := by
      dsimp [w_μ]; rw [← Finset.mul_sum]; congr 1
    rw [hsum]
    have hdiv : ∑ j ∈ Finset.Ico (i + 1) (d - 1), q_rg ^ (d - 1 - 1 - j) =
        (1 - q_rg ^ (d - 2 - i)) / (c * s / (d : ℝ)) := by
      rw [eq_div_iff (by positivity : c * s / (d : ℝ) ≠ 0), ← h1mq, mul_comm, hgeo, hnat i]
    rw [hdiv]; dsimp [w_A, c1]; field_simp [hd_ne, ne_of_gt hc_pos, ne_of_gt hs0]
  have hw_A_nn : ∀ i ∈ Finset.range (d - 1), 0 ≤ w_A i := fun i hi => by
    rw [← hw_Ico i hi]; exact Finset.sum_nonneg fun j _ => hw_μ_nn j
  have hw_A_le0 : ∀ i ∈ Finset.range (d - 1), w_A i ≤ w_A 0 := fun i hi => by
    have hi_lt : i < d - 1 := Finset.mem_range.mp hi
    have hpow : q_rg ^ (d - 2) ≤ q_rg ^ (d - 2 - i) := pow_le_pow_of_le_one hq_nn hq_le1 (by omega)
    dsimp [w_A]
    exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by nlinarith) (mul_pos hc_pos hs0).le)
  have hw_split : ∀ i, w_μ i / M2 + c * w_A i = 1 / s + lam := fun i => by
    have hM2_eq : M2 = s / (d : ℝ) := by dsimp [s]; field_simp [hd_ne]
    dsimp [w_μ, w_A, c1]; rw [hM2_eq]; field_simp [hd_ne, ne_of_gt hc_pos, ne_of_gt hs0]; ring
  have hS_weight : ∑ j ∈ Finset.range (d - 1), ((j + 1 : ℕ) : ℝ) * w_μ j =
      ((d : ℝ) - 1) / 2 + dS := by
    have h1 : ∑ j ∈ Finset.range (d - 1), ((j + 1 : ℕ) : ℝ) * w_μ j = c1 * rgP5 d s := by
      dsimp [w_μ]; unfold rgP5; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1]; dsimp [c1, dS]; ring
  have hlog_le : Real.log M2' - Real.log M2 ≤
      (1 / s) * ∑ i ∈ Finset.range (d - 1), ladderD d p q n i 2 := by
    rw [← Real.log_div (ne_of_gt hM2'_pos) (ne_of_gt hM2_pos)]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hM2'_pos hM2_pos)
    have h2 : M2' / M2 - 1 = (1 / s) * ∑ i ∈ Finset.range (d - 1), ladderD d p q n i 2 := by
      rw [div_sub_one (ne_of_gt hM2_pos), show M2' - M2 =
        (1 / (d : ℝ)) * ∑ i ∈ Finset.range (d - 1), ladderD d p q n i 2 by linarith [hM2']]
      dsimp [s]; field_simp [hd_ne, ne_of_gt hM2_pos]
    linarith only [h1, h2]
  have hPhi_diff : rgPhi5 d p q (n + 1) - rgPhi5 d p q n =
      ares * ∑ i ∈ Finset.range (d - 1),
        ((63 / 10 : ℝ) * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 + ladderD d p q n i 4) +
      2 * ((d : ℝ) - 1) * (t * M3) - (Real.sqrt d + 1) * ((d : ℝ) - 1) * M4 +
      lam * ∑ i ∈ Finset.range (d - 1), ladderD d p q n i 2 := by
    have hsum_lin : ∑ i ∈ Finset.range (d - 1),
        ((63 / 10 : ℝ) * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 + ladderD d p q n i 4) =
        (63 / 10 : ℝ) * (∑ i ∈ Finset.range (d - 1), ladderD d p q n i 2) -
        2 * t * (∑ i ∈ Finset.range (d - 1), ladderD d p q n i 3) +
        (∑ i ∈ Finset.range (d - 1), ladderD d p q n i 4) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum_lin]; unfold rgPhi5; dsimp [ares, lam]
    change ((Real.sqrt d + 1) * ((63 / 10 : ℝ) * M2' - 2 * Real.sqrt d * t * M3' + (d : ℝ) * M4') +
        rgLam5 d * (d : ℝ) * M2') -
      ((Real.sqrt d + 1) * ((63 / 10 : ℝ) * M2 - 2 * Real.sqrt d * t * M3 + (d : ℝ) * M4) +
        rgLam5 d * (d : ℝ) * M2) = _
    have hdiff_d : (d : ℝ) - 1 = (Real.sqrt d - 1) * (Real.sqrt d + 1) := by nlinarith only [hsd_sq]
    rw [hM2', hM3', hM4', hdiff_d]; field_simp [hd_ne, hsd_ne]; ring_nf
    rw [show Real.sqrt d ^ 3 = Real.sqrt d ^ 2 * Real.sqrt d by ring, hsd_sq]; ring
  set θ_leaf := ((9 / 2 : ℝ) * M4 - 2 * t * M3) / M2
  have ⟨hθ_lo, hθ_top⟩ := leaf_shift_bounds_d5 hd hp0 hq0 hpq hKS hqp hsliver n hM2_pos
  have hHolder_sum :
      ∑ j ∈ Finset.range (d - 1), (w_μ j / M2) * ladderD d p q n j 2 ≤
      -4 * (((d : ℝ) - 1) / 2 + dS) * (t * M3) +
      (81 / 14 : ℝ) * (((d : ℝ) - 1) / 2 + dS) * M4 +
      ∑ i ∈ Finset.range (d - 1), w_A i *
        (θ_leaf * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 +
          (9 / 7 : ℝ) * ladderD d p q n i 4) := by
    have hpt : ∀ j ∈ Finset.range (d - 1),
        (w_μ j / M2) * ladderD d p q n j 2 ≤
        w_μ j * (-2 * t * ladderMk d p q n j 3 + (9 / 7 : ℝ) * ladderMk d p q n j 4 +
          θ_leaf * ladderMk d p q n j 2) := fun j _ => by
      have hA := ladder_holder_ineq_step_d5 hd hp0 hq0 hpq hKS hqp hsliver n j
      have h1 := mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hw_μ_nn j) hM2_pos.le) hA
      have hrew : (w_μ j / M2) * (ladderD d p q n j 2 +
          2 * t * (ladderMk d p q n j 3 * M2 + ladderMk d p q n j 2 * M3) -
          (9 / 7 : ℝ) * ladderMk d p q n j 4 * M2 - (9 / 2 : ℝ) * ladderMk d p q n j 2 * M4) =
          (w_μ j / M2) * ladderD d p q n j 2 -
          w_μ j * (-2 * t * ladderMk d p q n j 3 + (9 / 7 : ℝ) * ladderMk d p q n j 4 +
            θ_leaf * ladderMk d p q n j 2) := by
        dsimp [θ_leaf]; field_simp [ne_of_gt hM2_pos]; ring
      linarith only [h1, hrew]
    have hsum1 := Finset.sum_le_sum hpt
    have htel : ∀ m : ℕ, ∑ j ∈ Finset.range (d - 1), w_μ j * ladderMk d p q n j m =
        (((d : ℝ) - 1) / 2 + dS) * edgePhiX d p q (fun x => x ^ m) n +
        ∑ i ∈ Finset.range (d - 1), w_A i * ladderD d p q n i m := fun m => by
      have hexp : ∑ j ∈ Finset.range (d - 1), w_μ j * ladderMk d p q n j m =
          (∑ j ∈ Finset.range (d - 1), ((j + 1 : ℕ) : ℝ) * w_μ j) *
            edgePhiX d p q (fun x => x ^ m) n +
          ∑ j ∈ Finset.range (d - 1), w_μ j * ∑ i ∈ Finset.range j, ladderD d p q n i m := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ladderMk_eq_telescope d p q n m j]; push_cast; ring
      rw [hexp, hS_weight]
      have hswap : ∑ j ∈ Finset.range (d - 1), w_μ j * ∑ i ∈ Finset.range j, ladderD d p q n i m =
          ∑ i ∈ Finset.range (d - 1), (∑ j ∈ Finset.Ico (i + 1) (d - 1), w_μ j) *
            ladderD d p q n i m := by
        simp_rw [Finset.mul_sum]; rw [sum_range_sum_range_swap]
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
      rw [hswap]; congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [hw_Ico i hi]
    have hθM2 : θ_leaf * M2 = (9 / 2 : ℝ) * M4 - 2 * t * M3 := by
      dsimp [θ_leaf]; field_simp [ne_of_gt hM2_pos]
    have hrhs_eq : ∑ j ∈ Finset.range (d - 1), w_μ j *
        (-2 * t * ladderMk d p q n j 3 + (9 / 7 : ℝ) * ladderMk d p q n j 4 +
          θ_leaf * ladderMk d p q n j 2) =
        -4 * (((d : ℝ) - 1) / 2 + dS) * (t * M3) +
        (81 / 14 : ℝ) * (((d : ℝ) - 1) / 2 + dS) * M4 +
        ∑ i ∈ Finset.range (d - 1), w_A i *
          (θ_leaf * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 +
            (9 / 7 : ℝ) * ladderD d p q n i 4) := by
      have hlin1 : ∑ j ∈ Finset.range (d - 1), w_μ j *
          (-2 * t * ladderMk d p q n j 3 + (9 / 7 : ℝ) * ladderMk d p q n j 4 +
            θ_leaf * ladderMk d p q n j 2) =
          (-2 * t) * (∑ j ∈ Finset.range (d - 1), w_μ j * ladderMk d p q n j 3) +
          (9 / 7 : ℝ) * (∑ j ∈ Finset.range (d - 1), w_μ j * ladderMk d p q n j 4) +
          θ_leaf * (∑ j ∈ Finset.range (d - 1), w_μ j * ladderMk d p q n j 2) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hlin2 : ∑ i ∈ Finset.range (d - 1), w_A i *
          (θ_leaf * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 +
            (9 / 7 : ℝ) * ladderD d p q n i 4) =
          θ_leaf * (∑ i ∈ Finset.range (d - 1), w_A i * ladderD d p q n i 2) -
          2 * t * (∑ i ∈ Finset.range (d - 1), w_A i * ladderD d p q n i 3) +
          (9 / 7 : ℝ) * (∑ i ∈ Finset.range (d - 1), w_A i * ladderD d p q n i 4) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hlin1, hlin2, htel 2, htel 3, htel 4]
      change (-2 * t) * ((((d : ℝ) - 1) / 2 + dS) * M3 + _) +
        (9 / 7 : ℝ) * ((((d : ℝ) - 1) / 2 + dS) * M4 + _) +
        θ_leaf * ((((d : ℝ) - 1) / 2 + dS) * M2 + _) = _
      linear_combination (((d : ℝ) - 1) / 2 + dS) * hθM2
    linarith only [hsum1, hrhs_eq]
  -- Zero-gauge Master Kernel sum: `≤ -contr` directly (ZERO `e₀/e₁` gauge residual!).
  have ⟨hbotL0, hbotR0⟩ := hull_bottom_edge_d5 hd hs0 hs1
  have hShared_sum :
      ∑ i ∈ Finset.range (d - 1),
        (ares * ((63 / 10 : ℝ) * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 + ladderD d p q n i 4) +
          w_A i * ((c + θ_leaf) * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 +
            (9 / 7 : ℝ) * ladderD d p q n i 4)) ≤ -contr := by
    have hpt_i : ∀ i ∈ Finset.range (d - 1),
        ares * ((63 / 10 : ℝ) * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 + ladderD d p q n i 4) +
          w_A i * ((c + θ_leaf) * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 +
            (9 / 7 : ℝ) * ladderD d p q n i 4) ≤
        -((1 / 5 : ℝ) * (ares + w_A i) * ladderMk d p q n i 2 * M2) := fun i hi => by
      set Wi := ares + w_A i
      have hWi_pos : 0 < Wi := by linarith [hw_A_nn i hi]
      set ui := w_A i / Wi
      have hui0 : 0 ≤ ui := div_nonneg (hw_A_nn i hi) hWi_pos.le
      have hui1 : ui ≤ 1 := (div_le_one hWi_pos).mpr (by dsimp [Wi]; linarith)
      set b2i := 63 / 10 + (c + θ_leaf - 63 / 10) * ui
      have hb_top : b2i ≤ 63 / 10 + (1 / 5 : ℝ) * ui := by
        dsimp [b2i]; nlinarith only [hθ_top, hui0]
      have hb_botL : ui ≤ 1 / 2 → 63 / 10 - (9 / 5 : ℝ) * ui ≤ b2i := fun _ => by
        dsimp [b2i]; have := hbotL0 ui hui0; nlinarith only [this, hθ_lo, hui0]
      have hb_botR : 1 / 2 ≤ ui → 27 / 5 + (11 / 10 : ℝ) * (ui - 1 / 2) ≤ b2i := fun huiR => by
        set u0 := w_A 0 / (ares + w_A 0)
        have hu_le : ui ≤ u0 := by
          dsimp [ui, u0, Wi]
          rw [div_le_div_iff₀ hWi_pos (by linarith [hw_A_nn 0 (Finset.mem_range.mpr (by omega))])]
          nlinarith only [hw_A_le0 i hi, hares_pos]
        have hu0_ge : (1 / 2 : ℝ) ≤ u0 := huiR.trans hu_le
        have h0_ok : 27 / 5 + (11 / 10 : ℝ) * (u0 - 1 / 2) ≤ 63 / 10 + (c - 4 / 9 - 63 / 10) * u0 := by
          have hrew_wA0 : w_A 0 =
              ((1 + lam * s) / (c * s)) * (1 - (1 - c * s / (d : ℝ)) ^ (d - 2)) := rfl
          rw [← hrew_wA0] at hbotR0
          exact hbotR0 hu0_ge
        have hslope_neg : c - 4 / 9 - 63 / 10 - 11 / 10 ≤ 0 := by linarith only [hc_hi]
        have hdec : 27 / 5 + (11 / 10 : ℝ) * (ui - 1 / 2) ≤ 63 / 10 + (c - 4 / 9 - 63 / 10) * ui := by
          nlinarith only [h0_ok, hu_le, hslope_neg]
        have hθ_m : 63 / 10 + (c - 4 / 9 - 63 / 10) * ui ≤ b2i := by
          dsimp [b2i]; nlinarith only [hθ_lo, hui0]
        linarith only [hdec, hθ_m]
      have hM := ladder_master_kernel_step_d5 hd hp0 hq0 hpq hKS hqp hsliver n i
        hui0 hui1 hb_top hb_botL hb_botR
      have hmul := mul_nonpos_of_nonneg_of_nonpos hWi_pos.le hM
      have hWi_ne : ares + w_A i ≠ 0 := ne_of_gt hWi_pos
      have hrewL : Wi * (b2i * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 +
          (1 + (2 / 7 : ℝ) * ui) * ladderD d p q n i 4 +
          (1 / 5 : ℝ) * ladderMk d p q n i 2 * M2) =
          ares * ((63 / 10 : ℝ) * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 + ladderD d p q n i 4) +
          w_A i * ((c + θ_leaf) * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 +
            (9 / 7 : ℝ) * ladderD d p q n i 4) +
          (1 / 5 : ℝ) * (ares + w_A i) * ladderMk d p q n i 2 * M2 := by
        dsimp [b2i, Wi, ui]; field_simp [hWi_ne]; ring
      linarith only [hmul, hrewL]
    have hsum_pt := Finset.sum_le_sum hpt_i
    rw [Finset.sum_neg_distrib] at hsum_pt
    have hContr_lb : contr ≤ ∑ i ∈ Finset.range (d - 1),
        (1 / 5 : ℝ) * (ares + w_A i) * ladderMk d p q n i 2 * M2 := by
      have h1 : ∑ i ∈ Finset.range (d - 1),
          (1 / 5 : ℝ) * ((1 - Real.exp (-2 * s)) / (2 * s)) * M2 ^ 2 *
            ((i + 1 : ℕ) : ℝ) * (ares + w_A i) ≤
          ∑ i ∈ Finset.range (d - 1),
            (1 / 5 : ℝ) * (ares + w_A i) * ladderMk d p q n i 2 * M2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hMi := hM_i2_lb i hi
        have hcoeff : 0 ≤ (1 / 5 : ℝ) * (ares + w_A i) := by linarith [hares_pos, hw_A_nn i hi]
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMi hcoeff) hM2_pos.le
        have hrew : (1 / 5 : ℝ) * (ares + w_A i) *
            (((1 - Real.exp (-2 * s)) / (2 * s)) * ((i + 1 : ℕ) : ℝ) * M2) * M2 =
            (1 / 5 : ℝ) * ((1 - Real.exp (-2 * s)) / (2 * s)) * M2 ^ 2 *
              ((i + 1 : ℕ) : ℝ) * (ares + w_A i) := by ring
        linarith only [hm, hrew]
      have hsum_id : ∑ i ∈ Finset.range (d - 1), ((i + 1 : ℕ) : ℝ) * (ares + w_A i) =
          ares * ((d : ℝ) * ((d : ℝ) - 1) / 2) +
            ((1 + lam * s) / (c * s)) * ((d : ℝ) * ((d : ℝ) - 1) / 2 - rgP5 d s) := by
        have h1_idx : ∑ i ∈ Finset.range (d - 1), ((i + 1 : ℕ) : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
          rw [sum_range_succ_cast, hdm1_cast]; ring
        have hsplit : ∑ i ∈ Finset.range (d - 1), ((i + 1 : ℕ) : ℝ) * (ares + w_A i) =
            ares * (∑ i ∈ Finset.range (d - 1), ((i + 1 : ℕ) : ℝ)) +
            ((1 + lam * s) / (c * s)) *
              (∑ i ∈ Finset.range (d - 1), ((i + 1 : ℕ) : ℝ) * (1 - q_rg ^ (d - 2 - i))) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by dsimp [w_A]; ring
        have hsub : ∑ i ∈ Finset.range (d - 1), ((i + 1 : ℕ) : ℝ) * (1 - q_rg ^ (d - 2 - i)) =
            (d : ℝ) * ((d : ℝ) - 1) / 2 - rgP5 d s := by
          unfold rgP5; rw [← h1_idx, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by dsimp [q_rg]; ring
        rw [hsplit, h1_idx, hsub]
      have hfact : ∑ i ∈ Finset.range (d - 1),
          (1 / 5 : ℝ) * ((1 - Real.exp (-2 * s)) / (2 * s)) * M2 ^ 2 *
            ((i + 1 : ℕ) : ℝ) * (ares + w_A i) = contr := by
        have hrew : ∑ i ∈ Finset.range (d - 1),
            (1 / 5 : ℝ) * ((1 - Real.exp (-2 * s)) / (2 * s)) * M2 ^ 2 *
              ((i + 1 : ℕ) : ℝ) * (ares + w_A i) =
            ((1 / 5 : ℝ) * ((1 - Real.exp (-2 * s)) / (2 * s)) * M2 ^ 2) *
              ∑ i ∈ Finset.range (d - 1), ((i + 1 : ℕ) : ℝ) * (ares + w_A i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hrew, hsum_id]
        have hM2_eq : M2 = s / (d : ℝ) := by dsimp [s]; field_simp [hd_ne]
        dsimp [contr]; rw [hM2_eq]
      linarith only [h1, hfact]
    linarith only [hsum_pt, hContr_lb]
  have hStep_quad : rgLogPsi5 d p q (n + 1) - rgLogPsi5 d p q n ≤
      -4 * dS * (t * M3) - B_rem * M4 - contr := by
    have hlogPsi_def : rgLogPsi5 d p q (n + 1) - rgLogPsi5 d p q n =
        (Real.log M2' - Real.log M2) + (rgPhi5 d p q (n + 1) - rgPhi5 d p q n) := by
      unfold rgLogPsi5; ring
    have hD2_split : (1 / s + lam) * ∑ i ∈ Finset.range (d - 1), ladderD d p q n i 2 =
        (∑ j ∈ Finset.range (d - 1), (w_μ j / M2) * ladderD d p q n j 2) +
        c * (∑ i ∈ Finset.range (d - 1), w_A i * ladderD d p q n i 2) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs1 := hw_split i
      have hs3 : (1 / s + lam) * ladderD d p q n i 2 =
          (w_μ i / M2 + c * w_A i) * ladderD d p q n i 2 := by rw [hs1]
      linarith only [hs3]
    have hShared_expand :
        ∑ i ∈ Finset.range (d - 1),
          (ares * ((63 / 10 : ℝ) * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 + ladderD d p q n i 4) +
            w_A i * ((c + θ_leaf) * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 +
              (9 / 7 : ℝ) * ladderD d p q n i 4)) =
        ares * (∑ i ∈ Finset.range (d - 1),
          ((63 / 10 : ℝ) * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 + ladderD d p q n i 4)) +
        c * (∑ i ∈ Finset.range (d - 1), w_A i * ladderD d p q n i 2) +
        ∑ i ∈ Finset.range (d - 1), w_A i *
          (θ_leaf * ladderD d p q n i 2 - 2 * t * ladderD d p q n i 3 +
            (9 / 7 : ℝ) * ladderD d p q n i 4) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hcomb1 : (1 / s) * (∑ i ∈ Finset.range (d - 1), ladderD d p q n i 2) +
        lam * (∑ i ∈ Finset.range (d - 1), ladderD d p q n i 2) =
        (1 / s + lam) * (∑ i ∈ Finset.range (d - 1), ladderD d p q n i 2) := by ring
    have hB_alg : 2 * ((d : ℝ) - 1) * (t * M3) - (Real.sqrt d + 1) * ((d : ℝ) - 1) * M4 +
        (-4 * (((d : ℝ) - 1) / 2 + dS) * (t * M3) +
          (81 / 14 : ℝ) * (((d : ℝ) - 1) / 2 + dS) * M4) =
        -4 * dS * (t * M3) - B_rem * M4 := by dsimp [B_rem]; ring
    rw [hlogPsi_def, hPhi_diff]
    linarith only [hlog_le, hcomb1, hD2_split, hHolder_sum, hShared_expand, hShared_sum, hB_alg]
  have hQuad_le : -4 * dS * (t * M3) - B_rem * M4 ≤ 8 * dS ^ 2 * (s / (d : ℝ)) / B_rem := by
    have hM2_eq : s / (d : ℝ) = M2 := by dsimp [s]; field_simp [hd_ne]
    rw [hM2_eq]
    exact quad_residual_le hM2_pos (edgeM4_nonneg hp0 hq0 hpq n) hE_Brem_pos ht2
      (edgeM3_sq_le_M2_mul_M4 hp0 hq0 hpq n)
  linarith only [hStep_quad, hQuad_le, hE_rat, hE_floor]

private lemma not_estimableD_ks_closed_segment_ge_q_d5 {d : ℕ} (hd : 5 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hKS : (d : ℝ) * (1 - p - q) ^ 2 = 1)
    (hqp : q ≤ p) (hsliver : p ^ 2 - 4 * p * q + q ^ 2 ≤ 0) : ¬ EstimableD d p q := by
  intro ⟨δ, hδ_pos, hδ_le⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hu_pos : 0 < statU p q := statU_pos hp0 hq0
  set s_lb := 4 * δ ^ 2 / statU p q
  have hs_lb_pos : 0 < s_lb := div_pos (by positivity) hu_pos
  have hs_ge_lb : ∀ n : ℕ, s_lb ≤ (d : ℝ) * edgeM2 d p q n := fun n => by
    have hCS := four_div_d_tvDistD_sq_le_edgeM2 (by omega) hp0 hq0 hpq hKS n
    have hδ_sq : δ ^ 2 ≤ tvDistD d p q n ^ 2 := pow_le_pow_left₀ hδ_pos.le (hδ_le n) 2
    have h1 : (4 / (d : ℝ)) * δ ^ 2 ≤ statU p q * edgeM2 d p q n := by
      have := mul_le_mul_of_nonneg_left hδ_sq (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hd_pos.le)
      linarith only [this, hCS]
    have h2 : 4 * δ ^ 2 ≤ statU p q * ((d : ℝ) * edgeM2 d p q n) := by
      have := mul_le_mul_of_nonneg_left h1 hd_pos.le
      have hl : (d : ℝ) * ((4 / (d : ℝ)) * δ ^ 2) = 4 * δ ^ 2 := by field_simp [hd_ne]
      have hr : (d : ℝ) * (statU p q * edgeM2 d p q n) =
          statU p q * ((d : ℝ) * edgeM2 d p q n) := by ring
      linarith only [this, hl, hr]
    dsimp [s_lb]; rw [div_le_iff₀ hu_pos]; linarith only [h2]
  have hM2_pos : ∀ n : ℕ, 0 < edgeM2 d p q n := fun n => by
    have := hs_ge_lb n; nlinarith only [this, hs_lb_pos, hd_pos]
  set γ := (1 / 2000 : ℝ) * s_lb ^ 2
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hstep : ∀ n : ℕ, rgLogPsi5 d p q (n + 1) ≤ rgLogPsi5 d p q n - γ := fun n => by
    have h1 := rgLogPsi5_step_le hd hp0 hq0 hpq hKS hqp hsliver n (hM2_pos n)
    have h2 : γ ≤ (1 / 2000 : ℝ) * ((d : ℝ) * edgeM2 d p q n) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs_lb_pos.le (hs_ge_lb n) 2) (by norm_num)
    linarith only [h1, h2]
  have hiter : ∀ n : ℕ, rgLogPsi5 d p q n ≤ rgLogPsi5 d p q 0 - (n : ℝ) * γ := fun n => by
    induction n with
    | zero => simp
    | succ k ih => have hk := hstep k; push_cast; linarith only [ih, hk]
  have hlb : ∀ n : ℕ, Real.log (s_lb / (d : ℝ)) ≤ rgLogPsi5 d p q n := fun n => by
    have hPhi := rgPhi5_nonneg hd hp0 hq0 hpq hsliver n
    have hM2_lb : s_lb / (d : ℝ) ≤ edgeM2 d p q n := by
      rw [div_le_iff₀ hd_pos, mul_comm]; exact hs_ge_lb n
    have hlog := Real.log_le_log (div_pos hs_lb_pos hd_pos) hM2_lb
    unfold rgLogPsi5; linarith only [hPhi, hlog]
  obtain ⟨N, hN⟩ := exists_nat_gt ((rgLogPsi5 d p q 0 - Real.log (s_lb / (d : ℝ))) / γ)
  have hN' : rgLogPsi5 d p q 0 - Real.log (s_lb / (d : ℝ)) < (N : ℝ) * γ := by
    rwa [div_lt_iff₀ hγ_pos] at hN
  linarith only [hiter N, hlb N, hN']

/-- **Flagship Uniform-in-`d` Theorem (Closed Straight Kesten–Stigum Segment, `d ≥ 5`):**
For EVERY integer branching degree `d ≥ 5` and EVERY `(p, q)` on the closed straight
Kesten–Stigum segment `d (1 - p - q)² = 1`, `p² - 4 p q + q² ≤ 0` (including the exact
tricritical point `p / q = 2 + √3` and its dual `p / q = 2 - √3`), the root bit is NOT
estimable (`¬ EstimableD d p q`). -/
theorem not_estimableD_ks_closed_segment_all_d_ge_5 {d : ℕ} (hd : 5 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hKS : (d : ℝ) * (1 - p - q) ^ 2 = 1)
    (hsliver : p ^ 2 - 4 * p * q + q ^ 2 ≤ 0) : ¬ EstimableD d p q := by
  rcases le_or_gt q p with hqp | hpq_lt
  · exact not_estimableD_ks_closed_segment_ge_q_d5 hd hp0 hq0 hpq hKS hqp hsliver
  · rw [← estimableD_swap d p q]
    exact not_estimableD_ks_closed_segment_ge_q_d5 hd hq0 hp0 (by linarith)
      (by convert hKS using 2; ring) hpq_lt.le (by linarith)

/-- **Ratio Form of the Flagship Uniform-in-`d` Theorem (`2 - √3 ≤ p / q ≤ 2 + √3`, `d ≥ 5`):**
For EVERY `d ≥ 5` and EVERY `(p, q)` on the KS line `d (1 - p - q)² = 1` with
`2 - √3 ≤ p / q ≤ 2 + √3` (including exact equality at the tricritical point `2 + √3`),
`¬ EstimableD d p q`. -/
theorem not_estimableD_ks_of_ratio_le_tricritical_all_d_ge_5 {d : ℕ} (hd : 5 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q < 1) (hKS : (d : ℝ) * (1 - p - q) ^ 2 = 1)
    (hlo : 2 - Real.sqrt 3 ≤ p / q) (hhi : p / q ≤ 2 + Real.sqrt 3) : ¬ EstimableD d p q := by
  have h1 : (2 - Real.sqrt 3) * q ≤ p := (le_div_iff₀ hq0).mp hlo
  have h2 : p ≤ (2 + Real.sqrt 3) * q := (div_le_iff₀ hq0).mp hhi
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsliver : p ^ 2 - 4 * p * q + q ^ 2 ≤ 0 := by
    have hdiff : (p - 2 * q) ^ 2 ≤ (Real.sqrt 3 * q) ^ 2 := by
      have ha : -(Real.sqrt 3 * q) ≤ p - 2 * q := by linarith
      have hb : p - 2 * q ≤ Real.sqrt 3 * q := by linarith
      nlinarith only [ha, hb]
    have hr : (Real.sqrt 3 * q) ^ 2 = 3 * q ^ 2 := by rw [mul_pow, hsq3]
    nlinarith only [hdiff, hr]
  exact not_estimableD_ks_closed_segment_all_d_ge_5 hd hp0 hq0 hpq hKS hsliver

end

end CataloguedProofsAllD.ShiftedRGAllD5Analytic
