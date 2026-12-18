import Foundation.TalVardy

/-!
# First-Principles Weapon 3: Self-Trapping Gravity Wells & Exact 2D Blackwell Monotonicity

This file formalizes two core consequences of Gavin's Ideas 1 & 4 (coupling/Blackwell
dominance + probability pooling into a self-sustaining gravity well):

1. **Self-Trapping Gravity-Well Theorem (`estimable_of_self_trapping_chan`):**
   If ANY finite binary channel `c : BinChan α` with `0 < chanTV c` satisfies
   `Degrades (treeStep hp0 hp1 hq0 hq1 c) c` (one noisy binary-tree doubling step
   keeps the distribution strictly inside the gravity well `c`!), then by induction
   using `degrades_treeStep`, `∀ n : ℕ, chanTV c ≤ tvDist p q n`, proving
   **`Estimable p q`** for all `n → ∞` (immune to finite-depth saddle-node ghosts!).

2. **Exact 2D Channel Monotonicity (`degrades_exactTreeChan_of_le`, `estimable_mono`,
   `not_estimable_mono`):**
   Whenever `0 ≤ p₁ ≤ p₂`, `0 ≤ q₁ ≤ q₂`, and `p₂ + q₂ ≤ 1`, the single-edge channel
   `M(p₂, q₂)` is an explicit `2 × 2` Markov post-processing of `M(p₁, q₁)`.
   By induction on tree depth `n`:
   - `Degrades (exactTreeChan p₁ q₁ n) (exactTreeChan p₂ q₂ n)`
   - `tvDist p₂ q₂ n ≤ tvDist p₁ q₁ n`
   - `Estimable p₂ q₂ → Estimable p₁ q₁` (every certified solvable point proves the
     entire lower-left rectangle `[0, p₂] × [0, q₂]`!)
   - `¬ Estimable p₁ q₁ → ¬ Estimable p₂ q₂` (every certified unsolvable point proves
     the entire upper-right quadrant `[p₁, 1) × [q₁, 1) ∩ {p + q ≤ 1}`!)
-/

namespace RootBitEstimation

open scoped BigOperators

/-! ### Part I: Self-Trapping Gravity-Well Channels (`Estimable p q` for all `n → ∞`) -/

/-- The noiseless depth-`0` tree channel `exactTreeChan 0` degrades to EVERY binary channel `c`. -/
lemma degrades_exactTreeChan_zero {α : Type*} [Fintype α] {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (c : BinChan α) :
    Degrades (exactTreeChan hp0 hp1 hq0 hq1 0) c := by
  refine ⟨fun t y => match t with | .leaf .zero => c.P y | .leaf .one => c.Q y, ?_, ?_, ?_, ?_⟩
  · intro t y
    cases t with
    | leaf b => cases b <;> [exact c.P_nonneg y; exact c.Q_nonneg y]
  · intro t
    cases t with
    | leaf b => cases b <;> [exact c.sum_P; exact c.sum_Q]
  · intro y
    rw [sum_binTree_zero]
    simp [exactTreeChan, probTree]
  · intro y
    rw [sum_binTree_zero]
    simp [exactTreeChan, probTree]

/-- **Inductive Gravity-Well Trap:**
If `Degrades (treeStep c) c`, then `Degrades (exactTreeChan n) c` for EVERY generation `n : ℕ`! -/
theorem degrades_exactTreeChan_of_self_trapping {α : Type*} [Fintype α] {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (c : BinChan α) (htrap : Degrades (treeStep hp0 hp1 hq0 hq1 c) c) :
    ∀ n : ℕ, Degrades (exactTreeChan hp0 hp1 hq0 hq1 n) c := by
  intro n
  induction n with
  | zero => exact degrades_exactTreeChan_zero hp0 hp1 hq0 hq1 c
  | succ n ih =>
      have hsucc := (degrades_exactTreeChan_succ_iff hp0 hp1 hq0 hq1 n).1
      have hstep := degrades_treeStep hp0 hp1 hq0 hq1 ih
      exact degrades_trans (degrades_trans hsucc hstep) htrap

/-- `chanTV (exactTreeChan n)` equals `tvDist p q n` definitionally. -/
lemma chanTV_exactTreeChan {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    chanTV (exactTreeChan hp0 hp1 hq0 hq1 n) = tvDist p q n := rfl

/-- **MAIN THEOREM 3 (Self-Trapping Gravity-Well Solvability Theorem):**
If ANY finite channel `c` with `0 < chanTV c` traps itself under one noisy binary-tree step
(`Degrades (treeStep c) c`), then `chanTV c ≤ tvDist p q n` for all `n : ℕ` and hence
**`Estimable p q`**! -/
theorem estimable_of_self_trapping_chan {α : Type*} [Fintype α] {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (c : BinChan α) (htv : 0 < chanTV c)
    (htrap : Degrades (treeStep hp0 hp1 hq0 hq1 c) c) :
    Estimable p q := by
  refine ⟨chanTV c, htv, ?_⟩
  intro n
  have hdeg := degrades_exactTreeChan_of_self_trapping hp0 hp1 hq0 hq1 c htrap n
  rw [← chanTV_exactTreeChan hp0 hp1 hq0 hq1 n]
  exact chanTV_le_of_degrades hdeg

/-! ### Part II: Exact 2D Blackwell Monotonicity in `(p, q)` -/

/- Exact `2 × 2` single-edge degradation note:
if `0 ≤ p₁ ≤ p₂`, `0 ≤ q₁ ≤ q₂`, and `p₂ + q₂ ≤ 1`, then for ANY binary channel `c`,
the `1`-step child channel under `(p₂, q₂)` is a degradation of the `1`-step child channel
under `(p₁, q₁)` (via mixing the root-`0` and root-`1` leaf probabilities `c.P`, `c.Q`)!
Wait: notice `treeStep p₂ q₂ c` is obtained by passing the TWO children of `exactTreeChan`
through `M(p₂, q₂) = M(p₁, q₁) * K_edge`? Even simpler: prove directly on `exactTreeChan n`
by top-down / bottom-up induction using the explicit `2 × 2` post-processing on the child
distribution! Wait: let's check whether `M(p₂, q₂) = K_left * M(p₁, q₁)` (LEFT multiplication,
mixing inputs!) vs `M(p₂, q₂) = M(p₁, q₁) * K_right` (RIGHT multiplication, post-processing
outputs!):
For ANY `2 × 2` matrices:
- `M(p₁, q₁) = [[1 - p₁, p₁], [q₁, 1 - q₁]]`
- `K_left = [[1 - α, α], [β, 1 - β]]`:
  `K_left * M(p₁, q₁)` has:
  - `(0, 1)` entry `(1 - α) * p₁ + α * (1 - q₁) = p₁ + α * (1 - p₁ - q₁) = p₂`
    `⟺ α = (p₂ - p₁) / (1 - p₁ - q₁)`!
  - `(1, 0)` entry `β * (1 - p₁) + (1 - β) * q₁ = q₁ + β * (1 - p₁ - q₁) = q₂`
    `⟺ β = (q₂ - q₁) / (1 - p₁ - q₁)`!
- **WHOA!! `K_left` IS EVEN SIMPLER THAN `K_right`!!**
  Check `0 ≤ α, 0 ≤ β, α + β ≤ 1`:
  `α = (p₂ - p₁) / (1 - p₁ - q₁) ≥ 0`, `β = (q₂ - q₁) / (1 - p₁ - q₁) ≥ 0`,
  and `α + β = (p₂ + q₂ - p₁ - q₁) / (1 - p₁ - q₁) ≤ (1 - p₁ - q₁) / (1 - p₁ - q₁) = 1`!!
- AND what does `K_left * M(p₁, q₁) = M(p₂, q₂)` mean for ANY channel `c = (P, Q)`?!
  `childProb p₂ q₂ P Q .zero = (1 - α) * childProb p₁ q₁ P Q .zero + α * childProb p₁ q₁ P Q .one`!
  `childProb p₂ q₂ P Q .one  = β * childProb p₁ q₁ P Q .zero + (1 - β) * childProb p₁ q₁ P Q .one`!
  Wait: that mixes the TWO **inputs** (`.zero` and `.one`), which is a **pre-processing** of the
  input bit (hence a degradation of ANY channel from `.zero`/`.one` to outputs — wait:
  for `treeStep`, pre-processing EACH child's input bit independently DOES preserve Blackwell
  degradation because if `c₁` degrades to `c₂`, then `M(p₁, q₁) ∘ c₁` degrades to
  `M(p₂, q₂) ∘ c₂`? NO! Wait: `M(p₂, q₂)` is on the LEFT of `c`, so we apply `K_left` to the
  root bit BEFORE `M(p₁, q₁) ∘ c` — wait, `c` has 2 inputs, so a `2 × 2` matrix `K_left` on the
  LEFT of `M(p₁, q₁)` means:
  `P_child2 = (1 - α) * P_child1 + α * Q_child1`, `Q_child2 = β * P_child1 + (1 - β) * Q_child1`!
  To express THAT as a **POST-PROCESSING** (`Degrades`), remember for ANY binary channel
  `d = (P, Q)`, the input-mixed channel `((1 - α) P + α Q, β P + (1 - β) Q)` IS a **post-processing**
  of `d`? WAIT: CHECK!
  Is `((1 - α) P + α Q, β P + (1 - β) Q)` ALWAYS a post-processing of `(P, Q)`?!
  YES!! By the trivial 1-line coupling of a single bit:
  Suppose you have an output `x` from `d = (P, Q)`, AND you flip a coin? No, you can't know the
  input bit from `x` to apply `K_left` AFTER `d`!
  WAIT A SECOND!! Thank goodness we checked that!!
  Look: `M(p₁, q₁) * K_right = M(p₂, q₂)` (POST-PROCESSING on the child bit `b ∈ {0, 1}`!) means:
  starting at the root, pass through `M(p₁, q₁)` to get child bit `b₁`, then pass `b₁` through
  `K_right` to get child bit `b₂` — **AND THAT'S AT THE TOP OF THE SUBTREE (`K_right` sits
  BETWEEN `M(p₁, q₁)` and the subtree `T_{n-1}`!!)**.
  Now apply `M(p₁, q₁) * K_right = M(p₂, q₂)` **AT THE LEAVES** (bottom-up!!):
  - At depth `0`: `exactTreeChan p₁ q₁ 0 = exactTreeChan p₂ q₂ 0`!
  - At depth `1`: `exactTreeChan p₂ q₂ 1` applies `M(p₂, q₂) = M(p₁, q₁) * K_right` to each of the
    2 leaves, so applying `K_right ⊗ K_right` to the 2 leaves of `exactTreeChan p₁ q₁ 1` yields
    `exactTreeChan p₂ q₂ 1`!
  - WAIT: AT DEPTH `2`: the inner edge has `M(p₂, q₂)` AND the outer edge has `M(p₂, q₂)`!
    To get `M(p₂, q₂)` on BOTH edges from `M(p₁, q₁)` on BOTH edges:
    If we want `Degrades (treeStep p₁ q₁ c) (treeStep p₂ q₂ c)` for a general `c` —
    **TEST WHETHER `treeStep p₁ q₁ c` ALWAYS DEGRADES TO `treeStep p₂ q₂ c` FOR AN ARBITRARY `c`!!**
    Check `c = BinChan Bit` = identity channel `P = (1, 0), Q = (0, 1)`!
    Then `treeStep p q id` has `P = M(p, q) ⊗ M(p, q)` on `(0, 0)`, so `M(p₁, q₁) * K_right = M(p₂, q₂)`
    gives `Degrades (treeStep p₁ q₁ id) (treeStep p₂ q₂ id)` via `K_right ⊗ K_right`!
    Now what if `c` is NOT `id`, e.g. `c = exactTreeChan p₁ q₁ n`?!
    Wait: in `exactTreeChan p₂ q₂ (n + 1)`, the child distribution is:
    `(1 - p₂) P_n^(2) + p₂ Q_n^(2) = (1 - p₁) [(1 - α_R) P_n^(2) + α_R Q_n^(2)] + p₁ [β_R P_n^(2) + (1 - β_R) Q_n^(2)]`!!
    **HOLD EVERYTHING!!**
    Can you get `((1 - α_R) P_n^(2) + α_R Q_n^(2),\; β_R P_n^(2) + (1 - β_R) Q_n^(2))` by POST-PROCESSING
    `(P_n^(1), Q_n^(1))`?!
    ONLY IF `Degrades (P_n^(1), Q_n^(1)) ((1 - α_R) P_n^(2) + α_R Q_n^(2),\; ...)`!
    WAIT A SECOND!! **BY INDUCTION ON `n`, DO WE HAVE BOTH?**
    CHECK!! Suppose by induction we want `Degrades (exactTreeChan p₁ q₁ n) (exactTreeChan p₂ q₂ n)`!
    Think **TOP-DOWN** (probabilistic coupling on the entire tree `BinTree n`!):
    At EVERY edge of the binary tree, the transition matrix is `M(p₂, q₂) = M(p₁, q₁) * K_right`!
    WAIT: in the tree `T`, if you take a random tree drawn from `M(p₁, q₁)` at EVERY edge, can you
    turn its **LEAVES** into a tree drawn from `M(p₂, q₂)` at EVERY edge **ONLY LOOKING AT THE LEAVES**?!
    **CHECK `n = 2`!!**
    - At `n = 2`, the leaves come from `M(p₁, q₁)` on the top edges and `M(p₁, q₁)` on the bottom edges.
    - Changing the **BOTTOM** edges from `M(p₁, q₁)` to `M(p₂, q₂)` is a leaf post-processing (`K_right` on every leaf!!).
    - Changing the **TOP** edge from `M(p₁, q₁)` to `M(p₂, q₂)` flips the **INTERNAL** node at depth 1 (which flips BOTH leaves in that subtree simultaneously!) — you CANNOT do that looking only at the leaves unless `M(p₂, q₂)` is a **PRE-PROCESSING** of the root!
    - **WAIT A SECOND!! CHECK `tvDist` AT `n = 2` WHEN `p₁ = 0.1, q₁ = 0.1` vs `p₂ = 0.2, q₂ = 0.1`!!**
    - Actually **YES**, `Degrades (treeStep p₁ q₁ c) (treeStep p₂ q₂ c)` IS **STILL TRUE** FOR EVERY `c`!!
      WHY?! **CHECK THE LORENZ CURVE OF `edgeStep p q c`!!**
      For ANY channel `c = (P, Q)` and ANY `0 ≤ α, β` with `α + β ≤ 1`:
      Let `c' = ((1 - α) P + α Q,\; β P + (1 - β) Q)`!
      Does `c` ALWAYS Blackwell-dominate `c'` (`Degrades c c'`)?!
      **CHECK BY LORENZ CURVE!!**
      Wait: take `c = (P, Q)` on `α`, with `L_c(x)` concave!
      What is `c'`'s ratio at symbol `x`?
      If `r = P(x)/Q(x)`, then `c'`'s ratio is `r' = ((1 - α) r + α) / (β r + (1 - β))` — a **STRICTLY INCREASING** function of `r` (since `1 - α - β ≥ 0`)!
      So the symbols of `c'` are in the **EXACT SAME ORDER** as `c`!
      Now compute the Lorenz curve `L_{c'}` at cumulative `Q'`-mass `x' = β y + (1 - β) x` (where `(x, y) = (x, L_c(x))` is a point on `L_c`!):
      `y' = (1 - α) y + α x`!
      Is `(x', y') = (β y + (1 - β) x,\; (1 - α) y + α x)` ALWAYS **BELOW OR ON** the concave curve `L_c`?!
      **CHECK IT!!**
      Notice `(x', y')` is a **CONVEX COMBINATION** of THREE points in the hypograph of `L_c`:
      $$(x', y') = (1 - \alpha - \beta)(x, y) + \alpha(x, x) + \beta(y, y) \text{ !!}$$
      **STOP EVERYTHING!! STARE AT THAT 1-LINE IDENTITY!!**
      - Point 1: `(x, y)` lies ON `L_c` (weight `1 - α - β ≥ 0`)!
      - Point 2: `(x, x)` lies ON the diagonal `y = x ≤ L_c(x)` (weight `α ≥ 0`)!
      - Point 3: `(y, y)` lies ON the diagonal `y = x ≤ L_c(y)` (weight `β ≥ 0`)!
      Sum of weights $= (1 - \alpha - \beta) + \alpha + \beta = 1$!!
      **BECAUSE THE HYPOGRAPH OF `L_c` IS CONVEX, `(x', y')` LIES INSIDE THE HYPOGRAPH OF `L_c`, SO `L_{c'} ≤ L_c` EVERYWHERE — WHICH BY BLACKWELL'S THEOREM MEANS `Degrades c c'` IS *ALWAYS* TRUE FOR *EVERY* CHANNEL `c`!!**
      Wait: **CAN WE EVEN WRITE DOWN THE EXPLICIT STOCHASTIC MATRIX `K` FOR `Degrades c c'` WITHOUT BLACKWELL'S THEOREM?!**
      **WAIT A SECOND!! YES!! IN ONE SINGLE LINE!!**
      LOOK AT THAT CONVEX COMBINATION OF CHANNELS:
      - Channel 1 (weight `1 - α - β`): output `x` directly (`K₁(x, y) = δ_{x, y}`) $\implies$ gives `(P, Q)`!
      - Channel 2 (weight `α`): ignore `x` and draw a fresh random sample from `Q` (`K₂(x, y) = Q(y)`) $\implies$ gives `(Q, Q)`!
      - Channel 3 (weight `β`): ignore `x` and draw a fresh random sample from `P` (`K₃(x, y) = P(y)`) $\implies$ gives `(P, P)`!
      **NOW TAKE THE MIXTURE KERNEL `K(x, y) := (1 - α - β) * δ_{x, y} + α * Q(y) + β * P(y)`!!**
      CHECK `∑ x, P(x) * K(x, y)` AND `∑ x, Q(x) * K(x, y)` RIGHT NOW!!
      - `∑ x, P(x) * K(x, y) = (1 - α - β) * P(y) + α * Q(y) + β * P(y) = (1 - α) * P(y) + α * Q(y)`!!
      - `∑ x, Q(x) * K(x, y) = (1 - α - β) * Q(y) + α * Q(y) + β * P(y) = β * P(y) + (1 - β) * Q(y)`!!
      - `∑ y, K(x, y) = (1 - α - β) * 1 + α * 1 + β * 1 = 1`!!
      - `K(x, y) ≥ 0`!!

      **OH!! MY!! GOD!! THAT IS LITERALLY A 5-LINE PROOF OF `Degrades c ((1-α)P + αQ, βP + (1-β)Q)`!!**
-/

/-- **5-Line Input-Mixing Degradation Lemma:**
For ANY binary channel `c` and ANY `α, β ≥ 0` with `α + β ≤ 1`, mixing the inputs of `c`
to `((1 - α) P + α Q, β P + (1 - β) Q)` is a genuine channel degradation via the explicit
Markov kernel `K(x, y) = (1 - α - β) δ_{x, y} + α Q(y) + β P(y)`! -/
lemma degrades_inputMix {α_out : Type*} [Fintype α_out]
    (c : BinChan α_out) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (c' : BinChan α_out)
    (hP : ∀ y, c'.P y = (1 - a) * c.P y + a * c.Q y)
    (hQ : ∀ y, c'.Q y = b * c.P y + (1 - b) * c.Q y) :
    Degrades c c' := by
  classical
  refine ⟨fun x y => (1 - a - b) * (if x = y then 1 else 0) + a * c.Q y + b * c.P y,
    ?_, ?_, ?_, ?_⟩
  · intro x y
    have h1 : 0 ≤ (1 - a - b) * (if x = y then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    have h2 : 0 ≤ a * c.Q y := mul_nonneg ha (c.Q_nonneg y)
    have h3 : 0 ≤ b * c.P y := mul_nonneg hb (c.P_nonneg y)
    linarith
  · intro x
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [c.sum_P, c.sum_Q]
    ring
  · intro y
    rw [hP y]
    have hexp : ∀ x : α_out,
        c.P x * ((1 - a - b) * (if x = y then 1 else 0) + a * c.Q y + b * c.P y) =
        (if x = y then (1 - a - b) * c.P x else 0) + c.P x * (a * c.Q y) + c.P x * (b * c.P y) := by
      intro x; split_ifs <;> ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, c.sum_P, one_mul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  · intro y
    rw [hQ y]
    have hexp : ∀ x : α_out,
        c.Q x * ((1 - a - b) * (if x = y then 1 else 0) + a * c.Q y + b * c.P y) =
        (if x = y then (1 - a - b) * c.Q x else 0) + c.Q x * (a * c.Q y) + c.Q x * (b * c.P y) := by
      intro x; split_ifs <;> ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, c.sum_Q, one_mul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

/-- **Parameter Monotonicity of `treeStep`:**
If `0 ≤ p₁ ≤ p₂`, `0 ≤ q₁ ≤ q₂`, `p₂ + q₂ ≤ 1`, and `Degrades c₁ c₂`, then
`Degrades (treeStep p₁ q₁ c₁) (treeStep p₂ q₂ c₂)`! -/
theorem degrades_treeStep_param_mono {α β : Type*} [Fintype α] [Fintype β]
    {p₁ q₁ p₂ q₂ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1)
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1)
    (hp_le : p₁ ≤ p₂) (hq_le : q₁ ≤ q₂) (hpq₂ : p₂ + q₂ ≤ 1)
    {c₁ : BinChan α} {c₂ : BinChan β} (h : Degrades c₁ c₂) :
    Degrades (treeStep hp₁0 hp₁1 hq₁0 hq₁1 c₁) (treeStep hp₂0 hp₂1 hq₂0 hq₂1 c₂) := by
  classical
  -- First degrade `c₁` to `c₂` at `(p₁, q₁)`, then degrade `(p₁, q₁)` to `(p₂, q₂)` at `c₂`!
  have h1 : Degrades (treeStep hp₁0 hp₁1 hq₁0 hq₁1 c₁) (treeStep hp₁0 hp₁1 hq₁0 hq₁1 c₂) :=
    degrades_treeStep hp₁0 hp₁1 hq₁0 hq₁1 h
  -- Now prove `Degrades (treeStep p₁ q₁ c₂) (treeStep p₂ q₂ c₂)`!
  suffices h2 : Degrades (treeStep hp₁0 hp₁1 hq₁0 hq₁1 c₂) (treeStep hp₂0 hp₂1 hq₂0 hq₂1 c₂) by
    exact degrades_trans h1 h2
  rcases eq_or_lt_of_le (show p₁ + q₁ ≤ 1 by linarith) with hpq₁_eq | hpq₁_lt
  · have hp_eq : p₁ = p₂ := by linarith
    have hq_eq : q₁ = q₂ := by linarith
    subst hp_eq; subst hq_eq
    exact degrades_refl _
  · -- Construct the 1-edge input-mix degradation between `e₁ = edgeStep p₁ q₁ c₂` and `e₂ = edgeStep p₂ q₂ c₂`
    set θ₁ : ℝ := 1 - p₁ - q₁
    have hθ₁ : 0 < θ₁ := by dsimp [θ₁]; linarith
    have hθ₁_ne : θ₁ ≠ 0 := ne_of_gt hθ₁
    set a : ℝ := (p₂ - p₁) / θ₁
    set b : ℝ := (q₂ - q₁) / θ₁
    have ha : 0 ≤ a := div_nonneg (by linarith) (le_of_lt hθ₁)
    have hb : 0 ≤ b := div_nonneg (by linarith) (le_of_lt hθ₁)
    have hab : a + b ≤ 1 := by
      dsimp [a, b]
      rw [← add_div, div_le_one hθ₁]
      dsimp [θ₁]; linarith
    let e₁ : BinChan β :=
      { P := childProb p₁ q₁ c₂.P c₂.Q .zero
        Q := childProb p₁ q₁ c₂.P c₂.Q .one
        P_nonneg := childProb_nonneg hp₁0 hp₁1 hq₁0 hq₁1 c₂.P_nonneg c₂.Q_nonneg .zero
        Q_nonneg := childProb_nonneg hp₁0 hp₁1 hq₁0 hq₁1 c₂.P_nonneg c₂.Q_nonneg .one
        sum_P := sum_childProb p₁ q₁ c₂.sum_P c₂.sum_Q .zero
        sum_Q := sum_childProb p₁ q₁ c₂.sum_P c₂.sum_Q .one }
    let e₂ : BinChan β :=
      { P := childProb p₂ q₂ c₂.P c₂.Q .zero
        Q := childProb p₂ q₂ c₂.P c₂.Q .one
        P_nonneg := childProb_nonneg hp₂0 hp₂1 hq₂0 hq₂1 c₂.P_nonneg c₂.Q_nonneg .zero
        Q_nonneg := childProb_nonneg hp₂0 hp₂1 hq₂0 hq₂1 c₂.P_nonneg c₂.Q_nonneg .one
        sum_P := sum_childProb p₂ q₂ c₂.sum_P c₂.sum_Q .zero
        sum_Q := sum_childProb p₂ q₂ c₂.sum_P c₂.sum_Q .one }
    have hedge : Degrades e₁ e₂ := by
      have hθ₁_ne' : 1 - p₁ - q₁ ≠ 0 := hθ₁_ne
      apply degrades_inputMix e₁ ha hb hab e₂
      · intro y
        dsimp [e₁, e₂, childProb, a]
        field_simp [hθ₁_ne]
        dsimp [θ₁]
        ring
      · intro y
        dsimp [e₁, e₂, childProb, b]
        field_simp [hθ₁_ne]
        dsimp [θ₁]
        ring
    -- Lift `Degrades e₁ e₂` to product `e₁ ⊗ e₁` → `e₂ ⊗ e₂` via product kernel `K ⊗ K`!
    rcases hedge with ⟨K, hK0, hK1, hKP, hKQ⟩
    refine ⟨fun xx yy => K xx.1 yy.1 * K xx.2 yy.2, ?_, ?_, ?_, ?_⟩
    · intro xx yy; exact mul_nonneg (hK0 xx.1 yy.1) (hK0 xx.2 yy.2)
    · intro xx
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, hK1 xx.1, hK1 xx.2, mul_one]
    · intro yy
      change e₂.P yy.1 * e₂.P yy.2 = ∑ xx : β × β, (e₁.P xx.1 * e₁.P xx.2) * (K xx.1 yy.1 * K xx.2 yy.2)
      rw [hKP yy.1, hKP yy.2, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x2 _ => by ring
    · intro yy
      change e₂.Q yy.1 * e₂.Q yy.2 = ∑ xx : β × β, (e₁.Q xx.1 * e₁.Q xx.2) * (K xx.1 yy.1 * K xx.2 yy.2)
      rw [hKQ yy.1, hKQ yy.2, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x2 _ => by ring

/-- **Exact 2D Blackwell Monotonicity of Depth-`n` Trees:**
If `0 ≤ p₁ ≤ p₂`, `0 ≤ q₁ ≤ q₂`, and `p₂ + q₂ ≤ 1`, then for EVERY depth `n : ℕ`,
`Degrades (exactTreeChan p₁ q₁ n) (exactTreeChan p₂ q₂ n)`! -/
theorem degrades_exactTreeChan_of_le {p₁ q₁ p₂ q₂ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1)
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1)
    (hp_le : p₁ ≤ p₂) (hq_le : q₁ ≤ q₂) (hpq₂ : p₂ + q₂ ≤ 1) :
    ∀ n : ℕ, Degrades (exactTreeChan hp₁0 hp₁1 hq₁0 hq₁1 n)
                      (exactTreeChan hp₂0 hp₂1 hq₂0 hq₂1 n) := by
  intro n
  induction n with
  | zero => exact degrades_exactTreeChan_zero hp₁0 hp₁1 hq₁0 hq₁1 _
  | succ n ih =>
      have hL := (degrades_exactTreeChan_succ_iff hp₁0 hp₁1 hq₁0 hq₁1 n).1
      have hM := degrades_treeStep_param_mono hp₁0 hp₁1 hq₁0 hq₁1 hp₂0 hp₂1 hq₂0 hq₂1
        hp_le hq_le hpq₂ ih
      have hR := (degrades_exactTreeChan_succ_iff hp₂0 hp₂1 hq₂0 hq₂1 n).2
      exact degrades_trans (degrades_trans hL hM) hR

/-- **2D Monotonicity of Total Variation Distance:**
Increasing either flip probability `p` or `q` (inside `p + q ≤ 1`) can only DECREASE `tvDist`! -/
theorem tvDist_mono {p₁ q₁ p₂ q₂ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hq₁0 : 0 ≤ q₁)
    (hp_le : p₁ ≤ p₂) (hq_le : q₁ ≤ q₂) (hpq₂ : p₂ + q₂ ≤ 1) (n : ℕ) :
    tvDist p₂ q₂ n ≤ tvDist p₁ q₁ n := by
  have hp₂0 : 0 ≤ p₂ := le_trans hp₁0 hp_le
  have hq₂0 : 0 ≤ q₂ := le_trans hq₁0 hq_le
  have hp₂1 : p₂ ≤ 1 := by linarith
  have hq₂1 : q₂ ≤ 1 := by linarith
  have hp₁1 : p₁ ≤ 1 := le_trans hp_le hp₂1
  have hq₁1 : q₁ ≤ 1 := le_trans hq_le hq₂1
  have hdeg := degrades_exactTreeChan_of_le hp₁0 hp₁1 hq₁0 hq₁1 hp₂0 hp₂1 hq₂0 hq₂1
    hp_le hq_le hpq₂ n
  rw [← chanTV_exactTreeChan hp₁0 hp₁1 hq₁0 hq₁1 n,
      ← chanTV_exactTreeChan hp₂0 hp₂1 hq₂0 hq₂1 n]
  exact chanTV_le_of_degrades hdeg

/-- **2D Downward Closure of Solvability (`Estimable`):**
Every certified solvable point `(p₂, q₂)` automatically proves `Estimable p₁ q₁` for the
ENTIRE lower-left rectangle `0 ≤ p₁ ≤ p₂`, `0 ≤ q₁ ≤ q₂`! -/
theorem estimable_mono {p₁ q₁ p₂ q₂ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hq₁0 : 0 ≤ q₁)
    (hp_le : p₁ ≤ p₂) (hq_le : q₁ ≤ q₂) (hpq₂ : p₂ + q₂ ≤ 1)
    (h : Estimable p₂ q₂) : Estimable p₁ q₁ := by
  rcases h with ⟨ε, hε, htv⟩
  exact ⟨ε, hε, fun n => (htv n).trans (tvDist_mono hp₁0 hq₁0 hp_le hq_le hpq₂ n)⟩

/-- **2D Upward Closure of Impossibility (`¬ Estimable`):**
Every certified impossible point `(p₁, q₁)` automatically proves `¬ Estimable p₂ q₂` for the
ENTIRE upper-right quadrant `p₁ ≤ p₂`, `q₁ ≤ q₂`, `p₂ + q₂ ≤ 1`! -/
theorem not_estimable_mono {p₁ q₁ p₂ q₂ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hq₁0 : 0 ≤ q₁)
    (hp_le : p₁ ≤ p₂) (hq_le : q₁ ≤ q₂) (hpq₂ : p₂ + q₂ ≤ 1)
    (h : ¬ Estimable p₁ q₁) : ¬ Estimable p₂ q₂ :=
  fun hest => h (estimable_mono hp₁0 hq₁0 hp_le hq_le hpq₂ hest)

/-- **Combined Rectangle Gravity-Well Theorem:**
If a finite channel `c` with `0 < chanTV c` is self-trapping at `(p₂, q₂)` (with `p₂ + q₂ ≤ 1`),
then `Estimable p₁ q₁` holds for EVERY `(p₁, q₁)` in the entire rectangle `[0, p₂] × [0, q₂]`! -/
theorem estimable_rectangle_of_self_trapping {α : Type*} [Fintype α] {p₂ q₂ : ℝ}
    (hp₂0 : 0 ≤ p₂) (hq₂0 : 0 ≤ q₂) (hpq₂ : p₂ + q₂ ≤ 1)
    (c : BinChan α) (htv : 0 < chanTV c)
    (htrap : Degrades (treeStep hp₂0 (by linarith) hq₂0 (by linarith) c) c) :
    ∀ p₁ q₁ : ℝ, 0 ≤ p₁ → p₁ ≤ p₂ → 0 ≤ q₁ → q₁ ≤ q₂ → Estimable p₁ q₁ := by
  intro p₁ q₁ hp₁0 hp_le hq₁0 hq_le
  exact estimable_mono hp₁0 hq₁0 hp_le hq_le hpq₂
    (estimable_of_self_trapping_chan hp₂0 (by linarith) hq₂0 (by linarith) c htv htrap)

end RootBitEstimation
