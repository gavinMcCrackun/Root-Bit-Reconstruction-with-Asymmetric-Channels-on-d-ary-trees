# Root-Bit Reconstruction with Asymmetric Channels on d-ary Trees

[![Lean 4 Full Verification](https://github.com/gavinMcCrackun/Root-Bit-Reconstruction-with-Asymmetric-Channels-on-d-ary-Trees/actions/workflows/lean_build.yml/badge.svg)](https://github.com/gavinMcCrackun/Root-Bit-Reconstruction-with-Asymmetric-Channels-on-d-ary-Trees/actions/workflows/lean_build.yml)

Abstract: Binary root bit (asymmetric channel) reconstruction on d-ary trees for d>=2 and all asymmetric flip probabilities (p,q): a bit flips from 0->1 with Bernoulli p & flips from 1->0 with Bernoulli q, p + q < 1.! In physics, known as the Ising model with external magnetic field on the Bethe lattice. All proofs Lean 4 built.

## How to cite this work

A draft paper synced with this README is available at **[`paper_draft/paper_draft.pdf`](paper_draft/paper_draft.pdf)** ([LaTeX source](paper_draft/paper_draft.tex)). If you cite this work or the Lean 4 formalization, please use:

> McCracken, G. (2026). *Root-bit reconstruction with asymmetric channels on d-ary trees* [Draft paper & Lean 4 formalization]. GitHub. https://github.com/gavinMcCrackun/Root-Bit-Reconstruction-with-Asymmetric-Channels-on-d-ary-Trees

```bibtex
@misc{mccracken2026rootbit,
  author       = {Gavin McCracken},
  title        = {Root-Bit Reconstruction with Asymmetric Channels on $d$-ary Trees},
  year         = {2026},
  howpublished = {Draft paper and Lean 4 formalization, \url{https://github.com/gavinMcCrackun/Root-Bit-Reconstruction-with-Asymmetric-Channels-on-d-ary-Trees}},
  note         = {See \texttt{paper\_draft/paper\_draft.pdf}}
}
```

## Root bit reconstruction: solved at last!

People who have been around me for the past few years know how often I attribute my current intuitions and problem-solving skills to my work on this problem (as well as one other ;) ). I've talked about it for years now, and convinced many friends (thanks especially to Etienne Pierre-Doray) to work on various parts of it with me during our ski vacations together. This result culminates $`\gt`$ 18 months of obsession where I worked almost every waking hour on this problem in Luc Devroye's lab, primarily in the late pandemic (2022-2023). This problem pushed me to the edge of mathematics and back again many times as I searched for *any tool* that could get a handle on it since everything kept hitting walls. Ultimately, I started teaching myself how physicists use the renormalization group (thanks to Mary Letey for helping me get into this) and these ideas ultimately inspired what worked. Since then, I've carried this problem around in my back pocket, and any time I've learned new math or heard of a new technique, returned to the problem to see if it would help. Ultimately, it turned out I'd been sitting on the solution for awhile, but I was too lazy to handle evaluating a 31 term polynomial with many degree terms on a few intervals via calculus. Recently, upon showing this to an LLM, it suggested a simple change of coordinates, cancelling out 27 terms and making it trivial to complete the proof. Since seeing it, I've redone the KS-line proofs by hand with those coordinates, opening up a simpler proof to the main result than I previously expected.

## Ultimately, I wanted to go public about this solution via arXiv, but times have changed:

**I am posting this Lean 4 confirmation to flag-plant that I've solved this problem because** OpenAI recently posted the solution to the 4-state Potts model: since the binary d-ary root bit reconstruction problem (the 2-state Ising model with an external field) is a sister to the 4-state Potts model (they're in the exact same tree reconstruction literature); it's clearly in their line of fire and they're trying to solve these types of problems and putting frontier AI compute behind their efforts! Thus, I have decided to release AI-written Lean files that I've verified stay true to my original ideas (but with the much more efficient change of coordinates), since yes, I would like my "dark ~2 years" where it appeared I did nothing, but actually worked obsessively over this problem, to be officially linked to this result. 

I promise that a human-written arXiv is coming, likely within a week, though I may extend that deadline for myself to "before 2026 ends". This document serves as my human-written summaries for the main and secondary proofs.

Overall, I can't thank my co-supervisor Luc Devroye enough for giving me this problem. One day, he just drew the p x-axis, q y-axis grid and asked where (p,q) is estimable and started coloring it. Since then, I have wanted to fully color the plot. I truly believe this obsession boosted my capabilities and intuitions for real-life problem solving as well because it constantly required new ideas to be generated and tried. I have over 30 different upper bound proofs that aren't even mentioned (because they weren't good/tight enough). I have an idea for something I'll do with those, but that will be in the future.

What eventually gave me the breakthrough I needed for the problem was learning about the concept of homotopy type theory from my friend Jonathan Love, which conceptually, is the idea that proofs fall into homotopy classes. After learning this, I started seeking to classify exactly why each upper bound hit the wall that it hit, which eventually led to me realize that almost the entire game was going to be about controlling the kurtosis. 

And a final large thank you to: Ndiame Ndiaye, who at the start of my work on this played around on the chalkboard in the McConnell Engineering office with me, Lena Simine for listening to my ramblings about gravity wells and pointing me to the bistability literature, Gabriela Moisescu-Pareja, for wildly-theorizing about relevant mathematics that could be powerful enough to work (almost all of it came up), Colin Daniels, for helping write fast simulations in Rust of various probability distributions and Arthur Ayestas-Hilgert for early work in McConnell attempting various coupling upper bounds.

## Equivalent problem definitions

My favourite definition of the root-bit reconstruction problem is the first one I was presented by Luc Devroye:

> If I flip a fair coin to label the root of a complete $d$-ary tree with `0` or `1`, then broadcast that bit independently down each edge with probability $p$ `0` flips to `1` and with probability $q$ `1` flips to `0`, and then I show you only the $`d^n`$ leaf labels and their positions in the tree at generation $n$ (for $n$ arbitrarily large), for what values of $`(p, q)`$ can you strictly beat randomly guessing (50/50) the initial bit at the root? In other words, can you reconstruct the root bit?

Since the optimal strategy for reconstructing (estimating) the root bit from leaves at generation $n$ has success probability $`\tfrac{1}{2} + \tfrac{1}{2} \mathrm{TV}(P_n, Q_n)`$, where $`P_n`$, $`Q_n`$ are probability distributions for leaves at generation $n$ given a 0 or 1 root-bit respectively, the root bit reconstruction problem asks whether the total variation (TV) distance between the generation $n$ leaf distribution starting from a `0` root versus a `1` root stays bounded above $0$ as $`n \to \infty`$ (reconstruction is possible), or converges to $0$ (reconstruction is impossible).

The lean file `Foundation/DTreeModel.lean` proves that this total variation definition is equivalent to beating 50/50 random guessing when the original root was labeled via a fair-coin (see Mossel 2001, 2004), and the lean file also proves the standard stationary-prior definitions from Borgs–Chayes–Mossel–Roch 2006 are equivalent.

## Abstract (summary of results)

We characterize the full region where root bit reconstruction is possible vs not possible for all $d$-ary trees $`d\ge 2`$ with asymmetric binary channels with probability $`p, 0\rightarrow 1`$ and $`q, 1\rightarrow 0`$, and all $`(p,q)`$ below $p+q = 1$ including on the measure 0 boundary. By $`p \leftrightarrow q`$ symmetry, From $`1 \le \frac{p}{q} \le 2 + \sqrt{3}`$ the boundary is tight to the Kesten-Stigum (KS) line, meaning that on and above this range of $`(p,q)`$ values, the root bit is not reconstructible. This changes for $`\frac{p}{q} \gt 2 + \sqrt{3}`$, where the boundary detaches quadratically from the KS line, and we prove points on this curved boundary have root bits that are reconstructible. Furthermore, in the extreme asymmetry region where $`p\gt q`$ below the tricritical point, we prove the curved boundary has no algebraic or D-finite closed form equation, but it is Turing computable. We also provide asymptotically exact lower and upper bounds for the curved boundary, and prove that it is continuous. To our knowledge, this is the first boundary that has been proven to have no algebraic or D-finite closed-form equation in the tree broadcasting and reconstruction literature.

## And on that note, let's answer the question Luc asked me with Figure 1 below.


![Figure 1. The exact reconstruction boundary for root bit estimation on the binary tree, completely solved! Lean 4 proofs are overlayed.](figures/phase_boundary_atlas.png)

**Figure 1:** Plot of the KS line and curved boundary with overlayed Lean 4 proof map for $d = 2$ (unified for all $`d \ge 2`$ in `MainTheorems.lean`): **(a)** full $`(p, q)`$ territory showing KS tightness, Blackwell monotonicity above the straight segment, estimability right on and below the curved boundary, and non-estimability above it; **(b)** zoom at the tricritical point $`(p^{\ast}, q^{\ast})`$ showing the asymptotically exact upper and lower quadratic detachment bounds; **(c)** zoom at $`(\tfrac{1}{2}, 0)`$ showing the asymptotically exact two-sided Bessel $`J_0`$ bounds alongside the simpler Forward-KL upper bound and elementary $K$-state lower bound.

## Related work: 50 years of incremental progress visualized!

<table width="100%">
<tr>
<td width="50%" valign="top">

First, in 1966, Kesten and Stigum proved asymptotic limit theorems for Galton-Watson trees, and one of those results was that, by simply counting the number of zeros and counting the number of ones, the root can be estimated with a probability that beats randomly guessing (50/50) below the Kesten Stigum KS line, see Figure 2. <br><br>

Next came the physicists studying statistical mechanics with the classical Ising model, but with an external magnetic field (the asymmetric part) on the Bethe lattice, which is an infinite d-ary tree (see Figure 3). Spitzer (1975), Higuchi (1977), and Georgii (1988) proved "Gibbs Uniqueness", which means not reconstructible when $`\sqrt{p} + \sqrt{q} \ge 1`$. Higuchi also rederived the KS reconstructible region under the Ising model setting, resulting in a conjecture being open, for over two decades, that the KS line was tight, even for symmetric channels where p=q. The symmetric case was then settled by Bleher, Ruiz, and Zagrebnov (1995) and Ioffe (1996), who proved that when p=q, the first point that can't be reconstructed is the point on the KS line. Next, the probabilists and information theorists took a shot. Evans and Schulman (1999) introduced information processing inequalities that boosted the size of the not reconstructible region significantly beyond the Gibbs Uniqueness result $`2\bigl(\sqrt{(1 - p)(1 - q)} - \sqrt{pq}\bigr)^2 \le 1`$. Then, Evans, Kenyon, Peres, and Schulman (2000) popularized the name "broadcasting on trees" by proving the KS line was tight for p=q and extending this result to d-ary trees via the tree's branching number (see Figure 3). <br><br>

Then in the early 2000s, Mossel (2001) closed the conjecture that the KS line would be tight by proving a tiny region, with extreme asymmetry $`(p\gt q)`$, allowed for reconstruction of the root bit (see Figure 4). Afterward, Mossel and Peres (2003) proved that simple leaf-counting isn't a strategy that can achieve reconstructible root bits when $`(p,q)`$ are above the KS line, and they also proved when $`\frac{2(1 - p - q)^2}{1 - |p - q|} \le 1`$ the root can't be reconstructed. Martin (2003) as did Martinelli, Sinclair & Weitz (2004, CMP 250 / FOCS 2003) now proved independently and with different methods, according to Mossels 2004 survey, "essentially the same" bound on trees, which was tighter than Mossel and Peres (2003). Next came the first proof that the KS line was tight for minorly asymmetric $`(p,q)`$ for all d-ary trees $`d \ge 2`$ (Borgs, Chayes, Mossel, and Roch (2006)). In the case of d=2, this bound only proved 9.6% of the KS line, leaving over 90% of the boundary between reconstructible and not reconstructible open. Ending the decade, Formentin and Külske (2009) introduced a symmetrized-KL bound for the d=2 case, which was the tightest yet bound for the region where $`(p,q)`$ are not reconstructible, see Figure 4. <br><br> 

After 2010, researchers changed strategies, and results primarily came from studying stochastic block models, or large degree d asymptotics and the d=2 case came to be suspected as the hardest possible case as none of these papers gave further information about the precise location of the boundary function when d=2, i.e. over 90% of the boundary remained unknown. Studying the related problem of sparse stochastic block models (SBMs) with two communities, Neeman and Netrapalli (2014) showed that sufficiently unbalanced SBMs beat the KS reconstruction threshold and Caltagirone, Lelarge, and Miolane (2016) showed in SBMs with a non-rigorous method, and thus made the conjecture that high degree $d$ reconstruction is tight to the KS line from $`1\le \frac{p}{q} \le 2 +\sqrt{3}`$. Liu and Ning (2017, 2019) gave the first rigorous proof, again in the high degree $d$ regime, that reconstruction is tight to the KS line between $`1\le \frac{p}{q} \lt 2 +\sqrt{3}`$, however, they also proved that after the point $`\frac{p}{q} \gt 2 +\sqrt{3}`$ for $`d\ge 2`$, the KS line is not tight, but didn't give bounds as to how far above the KS line the phase transition is; they proved existence of points slightly above the KS line. Furthermore, Ricci-Tersenghi, Semerjian, and Zdeborová (2019) used a non-rigorous third-order physics argument to predict the curved boundary detaches smoothly and quadratically at $`\frac{p}{q} = 2 + \sqrt{3}`$. On the upper bound side of things, Polyanskiy and Wu (2017) unified tree-reconstruction converses under a general SDPI framework and then Gu and Polyanskiy (2020/2023) presented the tightest yet upper bound (outside Borgs, Chayes, Mossel, and Roch (2006)'s narrow wedge for where the boundary could be, but the bound was only tight when p=q. Finally, the broadcasting and root estimation community continued to expand to new graph geometries, e.g. Briend, Devroye, and Lugosi (2025) recently extended root-bit broadcasting beyond $d$-ary trees to random recursive $k$-DAGs.

</td>
<td width="50%" valign="top">

![Binary-tree phase diagram — 1966 (Kesten & Stigum)](figures/timeline_1_ks1966.png)

**Figure 2:** Kesten–Stigum's count-reconstructible bound (1966).

![Binary-tree phase diagram — 1975–2000 (Statistical physics)](figures/timeline_2_statmech_pre2000.png)

**Figure 3:** Papers published mostly in the statistical mechanics literature between 1975–1999 start to try to find the boundary via upper bounds on an equivalent problem to asymmetric binary channel broadcasting in trees (root bit reconstruction): the Ising model with external magnetic field. Additionally, the point $`p = q = \frac{1}{2} - \frac{1}{2\sqrt{2}}`$ is proven to be tight to the KS line.

![Binary-tree phase diagram — 2000–2010](figures/timeline_3_2000_2010.png)

**Figure 4:** From 2000–2010, quite a bit of progress is made. For starters, the conjecture that the KS line would be the boundary line is proven false by Mossel (2003). Furthermore, upper and lower bounds on where the boundary between reconstructability and not continues to close, and the boundary specifically gains an upper bound that matches the KS line for 9.6% of the total boundary distance around the point $p = q$.

![Binary-tree phase diagram — 2010–2026](figures/timeline_4_2010_2026.png)

**Figure 5:** From 2010–2026, a lot of progress is made in different regimes, but nothing is proven about the boundary in $d = 2$ other than strong evidence that the tricritical point is $`\frac{p}{q} = 2 + \sqrt{3}`$, and, not about the boundary, but Liu and Ning show more points can be above the KS line below the tricritical point (in the very asymmetric $p, q$ region).

</td>
</tr>
</table>

## Breaking down the problem into two regions

To keep this README simple, let's focus on the binary tree ($d = 2$), which is the hardest case to study probabilistically and is also the foundation that all of the proofs generalizing to arbitrary $d$-ary trees are built on. It gets significantly easier as d is increased due to the higher moments becoming easier to handle. 

By $`0 \leftrightarrow 1`$ symmetry ($`p \leftrightarrow q`$), we can restrict our view (without loss of generality) to $`p \ge q`$ (with $`p + q \lt 1`$) and split the boundary separating values of $`(p, q)`$ where root-bit reconstruction is possible from those where it is impossible into two parts:

1. **A line segment**, called the **Kesten–Stigum (KS) line** starting at the point ($`p+q=1 - \tfrac{1}{\sqrt{2}}`$ for $d=2$, or $`d(1 - p - q)^2 = 1`$ in general) and going down to the **tricritical point** $`p/q = 2 + \sqrt{3}`$ (the slope between the two points is -1). Its name comes from the 1966 paper by Kesten and Stigum with the first result relevant to the field of reconstructing root bits, coming from a proof that leaf counting beats randomly guessing, later termed "count-solvable".
2. **A curved boundary** emerging from the tricritical point ($`p/q \gt 2 + \sqrt{3}`$) and curving upward so that it is always above the KS line. The curved boundary has its other endpoint at $`p=1 - \tfrac{1}{2}`$ in d=2 and  $`p=1 - \tfrac{1}{d}`$ for d-ary trees. In this curved region, the root bit remains reconstructible strictly *above* the KS line due to the extreme asymmetry between $p$ and $q$ (i.e. $`\frac{p}{q}`$ is large).

### The KS line is tight (not reconstructible) from $`p = q = \tfrac{1}{2} - \tfrac{1}{2\sqrt{2}}`$ down to and including the tricritical point $`p/q = 2 + \sqrt{3}`$

While I drew inspiration for the proof from renormalization group (RG) theory and used the idea of zero-mean gauges to handle the higher moments (skewness and kurtosis) that prevent variance arguments from working, the math is all from first principles and can be followed line by line by mostly any grad student and even many undergrads. From McGill, the courses to be able to follow this proof are probability, calculus 1, a discrete structures class, and (optionally, but ideally) probabilistic analysis of algorithms.

The main idea is coming up with a sufficient statistic for scoring children in the tree, changing coordinates to prevent 31+ term polynomials showing up and creating an overwhelming amount of work, and using zero-mean gauges to compute a tilted variance. This is done via the independence of two child subtrees (conditioned on their parent's bit), giving an exact two-variable Bayes update rule that captures the full tree structure (and thus beats leaf-count bounds). Furthermore, this 2-child subtree merge operation becomes the backbone of solving higher d-ary trees. This is because the binary tree is the hardest case probabilistically, and the higher d-cases just need a way to handle the algebra while merging the extra child subtrees. All together, the proof quickly leaves behind talking about trees, and boils down to needing to prove two inequalities true. 

For $d = 2$ below (which is the blueprint for all $`d \ge 2`$):

- **Sufficient statistic & 2-child merge:** We begin by summarizing each leaf configuration by a single bounded, mean-zero sufficient statistic $`X_n`$ measuring how strongly leaves at depth $n$ favor root bit $0$ over root bit $1$ (let the $k$-th moment $`M_k(n) := \mathbb{E}[X_n^k]`$). Then driving the variance $`M_2(n)`$ of the sufficient statistic to zero will force the total-variation distance between the leaf distributions at depth $n$ conditioned on a $0$ or $1$ root bit to zero. Importantly, it's the case that merging two independent depth $n$ child subtrees with statistics $`X_1`$ and $`X_2`$ underneath a parent in the tree updates the $`X_{n+1}`$ statistic via a two-variable Bayes formula depending only on the channel asymmetry $`t := \frac{p - q}{\sqrt{pq}}`$ (making the tricritical point $`\frac{p}{q} = 2 + \sqrt{3}`$ is $`t^2 = 2`$). Together this allows trees to be removed from the proof entirely.
- **Zero-mean gauges:** Because the statistic is mean zero, both children have $`\mathbb{E}[X_1] = \mathbb{E}[X_2] = 0`$, and by independence, for any function $g$ the cross-terms average to 0: $`\mathbb{E}[X_1 g(X_2)] = \mathbb{E}[X_1]\,\mathbb{E}[g(X_2)] = 0,\ \mathbb{E}[g(X_1) X_2] = \mathbb{E}[g(X_1)]\,\mathbb{E}[X_2] = 0.`$ Thus, inspired by zero mean gauge subtraction, we choose cross-terms to subtract to leave the global expectation unchanged while clearing away all lower-order terms along the coordinate axes $`X_1=0`$ and $`X_2 = 0`$, allowing the nonnegative factor $`X_1^2 X_2^2`$ to be factored. Why is this important? Because the variance $`\mathrm{Var}(X_n) = \mathbb{E}[X_n^2] - (\mathbb{E}[X_n])^2 = \mathbb{E}[X_n^2] + 0 = M_2`$. Thus, the squared variance is $`E[X_1^2 X_2^2] = M_2^2`$, and we will be able to factor it out. Applying this to the second, third, and fourth moments writes each one-generation moment change $`M_k(n+1) - M_k(n),\ k \in \{2,3,4\}`$ as a linear decay term plus the expectation of $`X_1^2 X_2^2`$ times an explicit two-variable kernel $`Q_k(t, X_1, X_2)`$. Assembling those kernels inside the tilted variance cancels the skewness and kurtosis.
- **Tilted variance:** We form a *tilted variance* by multiplying the variance by an exponential weight built from the second, third and fourth moments. Since the third and fourth moments decay linearly from generation to generation, choosing their weightings correctly zeros out the skewness and kurtosis terms that can push the variance higher. This cancellation is exact in every generation and thus, no asymptotic or small-signal approximations are required, which are the methods prior work relied on.
- **The two pointwise inequalities & 4-term coordinate collapse:** The entire proof then reduces to proving, for $`t^2 \le 2`$, **(I)** $`Q_2(t,x,y) \le -2t(x+y) + 2(x^2+y^2)`$ and **(II)** $`3Q_2 - tQ_3 + \tfrac{1}{2}Q_4 \le -\tfrac{1}{108}`$ where the coordinate change $`(v, D) := (t - (x+y),\, 1 + xy)`$ reduces the numerator of $`3Q_2 - tQ_3 + \tfrac{1}{2}Q_4`$ to 4 terms: $`-\frac{6D^3(2-D) + 6D^2(2D-1)v^2 + 2D(2D+1)tv^3 - (3D^2+2D+1)v^4}{2D^3}`$.

Solving the 2-ary tree almost solves the entire thing (d=3 and d=4 explained in the next paragraphs). This is because the same two-child merge and tilted variance idea generalizes to being usable for all $`d \ge 5`$. The merge simply becomes a repeated, merge 2 children, then merge the next, then the next, etc until all $d$ subtrees below a parent are merged. As $d$ grows, staying on the KS line ($`d(1 - p - q)^2 = 1`$) results in each edge transition in the tree becoming noisier, and thus the range of possible scores for a single child shrinks like $`\frac{1}{\sqrt{d}}`$, opening up a $d$-independent bound: specifically every possible child score for d=6,7,8,... automatically lies within the d=5 interval ($`\frac{1}{\sqrt{d+1}} \lt \frac{1}{\sqrt{d}}`$). Combined with the fact that sequentially merging any number of children via Bayes' rule can never push a probability outside $`[0, 1]`$ (which keeps the running partial merge inside one fixed interval as well), every merge step for every $`d \ge 5`$ lives inside a single $d$-independent rectangle. Thus checking the two aforementioned inequalities once, with a bound that the merge weights don't blow up as $`d\rightarrow\infty`$, proves all $`d \ge 5`$ simultaneously.

While this same merging idea works for d=3, it does not work with the bound described above. Thus, we only found a generalizing solution for this proof strategy in the case of d>=5 (technically d>=4, but will explain below). The case of d=3 requires handling as an edge case (similar to d=2), by repeating the exact same proof strategy for d=2 again on d=3 and manually handling the children via the same merges as in the binary case. The reason is that the general bound we rely on needs the product of the two shrinkage factors $`(1 \cdot \frac{1}{\sqrt{d}})`$ to stay $`\le \frac{1}{2}`$, and with d=3 it would be above $`\frac{1}{2}`$ since $`(1 \cdot \frac{1}{\sqrt{3}}) \gt \frac{1}{2}`$. Once d>=4 however, that general $d$-independent bound is sufficient, but we start the general proof at d>=5.

Technically, this general bound *can* be for $`d \ge 4`$ (since $`1 \cdot \frac{1}{\sqrt{4}} = \frac{1}{2}`$), and we did prove it that way originally. The problem is that there's almost no slack left, which makes the inequalities require pages and pages of algebraic gymnastics and calculus to verify by hand. Treating $d = 4$ separately, then pursuing the general proof for d>=5 makes things nicer as follows. Primarily, for proving d=4: 4 children can be merged symmetrically as two pairs of 2, and then merging those two resulting pairs (a balanced $`2 \times 2`$ tree instead of a one-by-one chain). This keeps the $d = 4$ proof short and easy by avoiding the need to bound terms to ensure a sum telescopes. Secondarily, moving the start of the general $d$ proof to $`d \ge 5`$ creates enough slack via ($`\frac{1}{\sqrt{5}} \lt \frac{1}{2}`$) that a zero-mean gauge on the leaves isn't needed. This saves a massive amount of clean-up work. For the sequential merging one-at-a-time proof in d>=5, the telescoping weight sum is handled by using a lower and an upper Padé approximant, each approximant proved by induction on $d$, then when substituted into the sum, they cancel out the ugly factors leaving the rest to low-degree polynomial checks and arithmetic to finish the proof. Thus, despite having three edge cases that each need handled independently (d=2,3,4), the $`d \ge 5`$ proof becomes much cleaner and is the closest to a "book proof" that we have at this time. We are unsure if there is a clean proof for all d>=2 in one shot without the edge cases. Given that the drop from d>=5 to d>=4 adds a substantial number of pages worth of algebraic gymnastics, it's likely that trying to generalize this proof strategy to all d>=2 hits a wall requiring too many pages of work for it to be considered a "nice" proof.

Finally, since these proofs above prove that reconstruction of the root bit when $`(p,q)`$ are on the KS-line is impossible, a simple proof proving the root bit can't be reconstructed above the KS-line follows from a Blackwell monotonicity argument. When increasing $p$ and/or increasing $q$ (while staying below $p + q = 1$), each edge can be decomposed into a less noisy edge with extra random noise (coming from the increased $p$ and/or $q$ values) and thus, by an induction on tree depth, the total variation distance can only shrink. Therefore, all noisier pairs $`(p, q)`$ sitting at above and to the right of the KS-line have roots that are not reconstructible (notice this stops at the tricritical point's value of $q$, which is why it never rules out the curved boundary below it, where $q$ *decreases* as $p$ increases). 

Finishing the proof from here is trivial. Technically you can just cite the KS line paper from 1966, proving reconstruction is always possible strictly below the KS line ($`d(1 - p - q)^2 \gt 1`$). Alternatively, a direct lower bound on the posterior variance works. Therefore, we have completely settled tightness of the straight KS segment for every $d \ge 2$!

MainTheorems.lean wraps these four cases, d=2,3,4 and d>=5 into the final d>=2 theorem: the KS-line is tight for $`p\ge q\gt 0,\ p+q \lt 1,`$ from and including the point $`p=q=\frac{1}{2}-\frac{1}{2\sqrt{d}}`$ to and including the point $`\frac{p}{q} = 2 + \sqrt{3}`$.

## The curved boundary

The 2-child merge and zero-mean gauge used for the KS line case above remain critical in many parts of this section and are the ideas mostly everything else is built upon. Some math does however, get slightly more advanced, but it's still very accessible to a McGill graduate student.

Now we move past the tricritical point on the KS line ($`p/q = 2 + \sqrt{3}`$ and into the curved boundary $`0 \lt q \lt q^{\ast}`$). The curved boundary is where the KS line is no longer tight: for every $`d \ge 2`$, the boundary $`p_{\mathrm{crit}}^{(d)}(q)`$ is strictly *above* the KS line. The core idea is that the sequential merge operation described above has its quadratic variance term flip from negative to positive at exactly this point; using the same zero-mean gauge ideas from above to control the kurtosis, this newly positive term keeps the variance bounded $`\gt 0`$ strictly above the KS line. 

Furthermore, by Blackwell monotonicity, every point strictly below the curved boundary ($`p \lt p_{\mathrm{crit}}^{(d)}(q)`$) is reconstructible and every point strictly above it ($`p \gt p_{\mathrm{crit}}^{(d)}(q)`$) is not. Additionally, we prove the boundary curve is continuous and strictly decreasing in $q$: we degrade each edge with added one-sided noise, giving a drop in $q$ for a rise in $p$ (and vice versa) and use this to trap the boundary between two slopes at every point. 

This leads us to the main result, which becomes pretty awesome once you read the later surprise-section: 

Unlike how points on the KS line are *not* reconstructible, along the curved boundary, **points right on it** $`(p_{\mathrm{crit}}^{(d)}(q), q)`$ **are reconstructible!**. This is proven from the same 2-child merge and zero-mean gauge used in the KS-line proof above. It bounds the one-step update of the depth $n$ posterior variance $`V_n`$ by 

```math
V_{n+1} \le d(1 - p - q)^2 V_n + C_d(p, q) V_n^2 = \bigl(d(1 - p - q)^2 + C_d(p, q) V_n\bigr) V_n,
```

where $`C_d(p, q)\gt 0`$ is a positive and continuous function of $`(p,q)`$. Now we're about to show any reconstructible $`(p,q)`$ above the KS line must have a posterior variance that stays above a strictly positive floor value, otherwise, the point wouldn't be reconstructible. 

Above the KS line ($`d(1 - p - q)^2 \lt 1`$), rearranging, we have $`1 - d(1 - p - q)^2 \gt 0`$. From the $`V_{n+1}`$ bound above, we ask when the variance will exponentially decay to 0, which is when $`d(1 - p - q)^2 + C_d(p, q)\, V_n \lt 1`$. Thus, if the variance falls below this positive floor $`V_n \lt \frac{1 - d(1 - p - q)^2}{C_d(p, q)}`$ at any depth $n$, it decays exponentially to $0$. This means every reconstructible $`(p,q)`$ point above the KS line must stay above this variance floor at every depth $n$. Since the floor and $`V_n`$ are continuous in $`(p, q)`$, approaching the curved boundary from inside the reconstructible region (taking a limit) gives that this positive floor carries reconstructability right onto the boundary, ultimately meaning points **on the boundary are reconstructible**. To contrast, recall that for the straight KS line, the boundary was not reconstructible!

## Giving bounds around the curved boundary (because of the surprise that the last section holds)

### At the tricritical point

At the tricritical point ($`q \uparrow q^{\ast}`$), the curved boundary detaches smoothly, quadratically, and tangentially from the KS line proved from above and below for every $`d \ge 2`$:

```math
\lim_{q \uparrow q^{\ast}} \frac{p_{\mathrm{crit}}^{(d)}(q) - p_{\mathrm{KS}}^{(d)}(q)}{(q^{\ast} - q)^2} = \frac{9\sqrt{d}(\sqrt{d} + 1)}{2(\sqrt{d} - 1)(d + 1 + 4\sqrt{d})}
```

(which equals $`\tfrac{54}{23} + \tfrac{63\sqrt{2}}{46} \approx 4.2847`$ for the binary tree $d = 2$). The lower bound comes from expanding the 2-child merge near the tricritical point into a cubic variance recursion, where factoring out variance and completing the square gives a peak at the aforementioned constant in front of $`(q^{\ast} - q)^2`$. A matching upper bound requires the proofs for d=2,3,4 and d>=5 above because we will approach the tricritical point from the KS line and step slightly off it. The idea is to step (perturb) past the tricritical point, lowering the variance from $`\mathcal{O}(1)`$ to $`\mathcal{O}(q^{\ast} - q)`$ using the previously proved KS line inequalities. Subsequently, a degree 6 zero-mean gauge has to be used (for moments up to 6), with Cauchy-Schwarz to drive the variance to 0, matching the aforementioned constant. This proof is essentially the same idea as the KS line proofs, pushed harder (higher moments). 

### At the extreme asymmetry end where ($`q \to 0^+`$)

For an upper bound, a simple 1-edge Forward-KL ($`D_{\mathrm{KL}}(P_n \| Q_n)`$) gives a strong enough $`1/\ln(1/q)`$ scaling for the distance below $`1 - \tfrac{1}{d}`$ as you approach the limiting point $`(p= 1- \frac{1}{d}, q=0)`$, but it has a looser constant than the exact Bessel constant we will derive below. For the lower bound, Mossel (2001) gave a diluted unicolored subtree Galton–Watson argument, and we could just use that for the next section since it already achieves the required $`\mathcal{O}(1/\ln(1/q))`$ scaling for the distance below $`1 - \tfrac{1}{d}`$, which is critical for the upcoming ultimate result. However, since we want to draw a pretty plot with bounds as tight to the curved boundary function as possible, we tighten both bounds to get the exact asymptotic constant. The point is that means the math for Bessel functions and Volterra equations isn't fully necessary for the main result.

To do that, we extend and tighten Mossel's argument. We discretize each node's log-likelihood ratio in steps of $`\ln d`$ to make the proof easier by replacing the intractable belief propagation with a bottom-up discrete $K$-state counter ($`K \sim \tfrac{\ln(1/q)}{\ln d}`$: each parent sums its children's scores, subtracts $1$ for the edge above, the result is $`\{0, \dots, K - 1\}`$ and its $`K \to \infty`$ limit solves a Volterra integral equation in terms of $`J_0`$ and $`J_1`$, peaking at $`j_{0,1}`$. The matching upper bound uses the same Volterra equation, but bounds the root-to-leaves channel from above by a higher TV (more informative) channel along a 4-stage Blackwell chain, then uses a Rényi-divergence contraction to show that the more informative chain still has TV decay to $0$, getting the desired matching constant.

Thus, at the opposite end from the tricritical point, in the extreme-asymmetry region where $`q \to 0^+`$ the curved boundary rises to $`p = 1 - \tfrac{1}{d}`$ at a logarithmic rate governed by the first zero $`j_{0,1} \approx 2.4048`$ of the **Bessel function** $`J_0`$, proved from above and below for every $`d \ge 2`$:

```math
\lim_{q \to 0^+} \left(1 - \frac{1}{d} - p_{\mathrm{crit}}^{(d)}(q)\right)\ln\frac{1}{q} = \frac{j_{0,1}\ln d}{2d\sqrt{m^{\ast}(1 - m^{\ast})}} \approx 2.5417\frac{\ln d}{d},
```

with $`m^{\ast}`$ being a $d$-independent constant fixed by $`j_{0,1}`$.


## The curved phase boundary is not algebraic and is also not D-finite: it has no "nice" closed form!

Due to the matching $`1/\ln(\frac{1}{q})`$ Bessel upper and lower bounds above, it can easily be shown the curved phase boundary $`p_{\mathrm{crit}}^{(d)}(q)`$ is **not algebraic and is not D-finite** for any $`d \ge 2`$. This means no closed-form algebraic equation can describe the whole curve, giving what we believe is the first result in the tree reconstruction literature that a phase transition boundary has no algebraic or D-finite closed form. Despite this, (for d>=2) it's computable (can be approximated to arbitrary accuracy within any $`\lt \epsilon`$).

Let $`y(q) := \left(1 - \tfrac{1}{d}\right) - p_{\mathrm{crit}}^{(d)}(q)`$ be the distance below $`p = 1 - \tfrac{1}{d}`$. Note that shifting by a constant preserves both algebraicity and D-finiteness, so $`y(q)`$ is a sufficient proxy to test these definitions on, using the Bessel bounds from the previous section, or Mossel's bound or the Forward-KL bound. 

Thus, we bound $`y(q)`$ between $`\tfrac{c_1}{\ln(\tfrac{1}{q})}`$ and $`\tfrac{c_2}{\ln(\tfrac{1}{q})}`$ for small $`q \gt 0`$.

First a fact: Algebraic functions near $0$ can only vanish like a power $`q^\alpha`$ (e.g. consider $`\sqrt{q}`$ or $`q^{1/3}`$, etc): they can never vanish as slowly as $`1/\ln(1/q)`$, which shrinks slower than every positive power $`q^\alpha`$, ($`\alpha \gt 0`$). This idea sets up an easy proof by contradiction, and a very similar template will be used again to prove not D-finite below. 

Proving not algebraic:

Suppose $`y(q)`$ is algebraic, then it satisfies a nontrivial polynomial equation $`\sum_{j, k} a_{j, k}\, q^j y(q)^k = 0`$ for small $`q \gt 0`$.
1. Take the smallest $q$-exponent $`j_0`$ in this polynomial, and among any ties, take the smallest $y$-exponent $`k_0`$ (so $`a_{j_0, k_0} \neq 0`$).
2. Divide $`\sum_{j, k} a_{j, k}\, q^j y(q)^k = 0`$ by $`q^{j_0} y(q)^{k_0}`$:
   - Now let the chosen term in the sum be $`a_{j_0, k_0} \neq 0`$.
   - All other terms with the same $`j = j_0`$ have $`k \gt k_0`$, leaving $`y(q)^{k -k_0} \le \left(\frac{c_2}{\ln(1/q)}\right)^{k -k_0} \to 0`$.
   - Every term with $`j \gt j_0`$ has at least one extra factor of $q$: even if $`k \lt k_0`$ puts $`y(q)`$ in the denominator, the lower bound $`y(q) \ge \frac{c_1}{\ln(1/q)}`$ gives $`q^{j - j_0} y(q)^{k - k_0} \le q^{j- j_0}\left(\frac{\ln(1/q)}{c_1}\right)^{k_0 - k}`$, and $q$ shrinks faster than any power of $`\ln(1/q)`$ can grow, so those terms also $`\to 0`$.
3. Taking $`q \to 0^+`$ sends all terms in the sum except $`a_{j_0, k_0}`$ to 0 by the upper and lower bounds, but the sum is also 0, forcing $`a_{j_0, k_0} = 0`$, yet it was chosen to be non-zero, giving the desired contradiction.

Thus, the curved boundary is not algebraic.

### Secondly: not D-finite

This proof is very similar in template to the previous proof, with some more set-up.

**D-finite** means satisfying a nontrivial linear ODE $`\sum_{j=0}^r P_j(q) f^{(j)}(q) = 0`$ with polynomial coefficients.  It is the class covering functions most are familiar with: all algebraic functions, $`\exp`$, $`\sin/\cos`$, Bessel, hypergeometric, Airy functions, etc.

First the intuition: under the substitution $`q = e^{-x}`$ (so $`q \to 0^+`$ becomes $`x \to +\infty`$ and $`\ln(1/q) = x`$), a polynomial-coefficient ODE in $q$ turns into a constant-coefficient ODE in $x$ up to exponentially tiny $`O(e^{-x})`$ terms. Constant-coefficient ODEs in $x$ have solutions like $`x^k`$ and $`e^{\lambda x}`$ (which in $q$ are $`q^{-\lambda}(\ln(\frac{1}{q}))^k`$ with *positive* powers of $`\ln(\frac{1}{q})`$), **never** $`\frac{1}{x}`$, because the derivatives of $`\frac{1}{x}`$ are $`(-1)^i i! / x^{i+1}`$ (different powers of $`\frac{1}{x}`$), so the lowest-order non-zero term always dominates all higher derivatives and can't cancel to $0$.

To rigorize this without any information about $y$'s derivatives, we prove it by contradiction. Suppose $`p_{\mathrm{crit}}^{(d)}(q)`$ is D-finite; then $`y(q)`$ is D-finite, so it satisfies a nontrivial linear ODE $`\sum_{j=0}^r P_j(q)\, y^{(j)}(q) = 0`$ for small $`q \gt 0`$.

1. **Substitute** $`q = e^{-x}`$ (so $`\ln(\frac{1}{q}) = x`$) and set $`u(x) := y(e^{-x})`$, so $`u(x)`$ is bounded above and below by the previously seen bounds ($`1/\ln(\frac{1}{q})`$) like $`\frac{1}{x}`$:

   ```math
   \frac{c_1}{x} \le u(x) \le \frac{c_2}{x}.
   ```

   Multiplying $y$'s ODE by $`q^r`$ and rewriting each $`q^j y^{(j)}(q)`$ in terms of $`u^{(i)}(x)`$ (since $`q\tfrac{d}{dq} = -\tfrac{d}{dx}`$), and factoring out the smallest power $`e^{-k_{\min} x}`$ gives a **constant-coefficient ODE in** $x$ with extra $`O(e^{-x})`$ terms:

   ```math
   \sum_{i=0}^r \bigl(a_i + O(e^{-x})\bigr) u^{(i)}(x) = 0,
   ```

   where at least one constant $`a_i \neq 0`$. Similar to the proof for not algebraic, pick the **smallest** index $m$ with $`a_m \neq 0`$.

2. **Multiply the ODE by a bump function and integrate by parts.** Take bump function $`\psi_0`$ on $`[1, L],\ L \gt 1`$, scaled horizontally by large $`X \gt 0`$ to $`\psi(x) := \psi_0(\frac{x}{X})`$ on $`[X, LX]`$. Now multiply the ODE by $`\psi(x)`$, that horizontal scaling makes $x$ large so $q$ is arbitrarily close to 0 and each successive derivative shrinks by an extra factor of $`\frac{1}{X}`$ flattening them by the chain rule. For each $i$-th derivative term ($`0 \le i \le r`$), integrating by parts $i$ times transfers every derivative from $u$ to $`\psi(x)`$, so we only ever need the $`\frac{1}{x}`$ bounds on $u$ (thus we have used no information about $u$'s derivatives). Since $`\psi`$ is smooth and $0$ outside $`[X, L X]`$, $`\psi`$ and all derivatives $`\psi^{(i)}`$ go to 0 at the ends $X$ and $LX$, killing the boundary term $`\bigl[u^{(i-k)}(x)\,\psi^{(k-1)}(x)\bigr]_X^{LX} = 0`$ at each step ($`1\le k\le i`$) and leaving $i$ minus signs:

   ```math
   \int_X^{LX} u^{(i)}(x)\psi(x)dx = (-1)^i \int_X^{LX} u(x)\psi^{(i)}(x)dx = (-1)^i X^{-i} \int_X^{LX} u(x)\psi_0^{(i)}(x / X)dx.
   ```

   - Now: $`\int_X^{LX} u(x)\,\psi_0^{(i)}(x / X)\,dx`$ stays $`O(1)`$ since $`u(x) \le c_2 / x \le c_2 / X`$ over an interval of length $`(L - 1) X`$, so the $i$-th term scales like $`X^{-i}`$.
   - Importantly: The lowest-order term $`a_m`$ scales like $`X^{-m}`$ and stays bounded away from $0$ after multiplying by $`X^m`$ (by choice of $`\psi_0`$ repeatedly integrating a positive bump $m$ times over a wide moving window guaranteeing $`\int u(x)\,\psi_0^{(m)}(x / X)\,dx`$ can't cancel, maintaining a value above 0!).
   - Note: Every higher order term ($`i \gt m`$) scales like $`X^{-i}`$ and every $`O(e^{-x})`$ term decays exponentially.
3. **Finally take the limit:** Multiply the integrated equation by $`X^m`$ and take $`X \to \infty`$. Every $`i \gt m`$ term and every $`O(e^{-x})`$ term goes to $0$, while the integrated sum is $0$, forcing the $`a_m`$ term to 0, contradicting its strictly positive lower bound.

Thus, the curved boundary is not D-finite, eliminating functions like $`\sin,\ \cos,\ \exp,`$ Bessel, etc.


### Proof of Turing-computability

At this point proving computability is trivial because of our proofs above. 

Computing the boundary $`p_{\mathrm{crit}}^{(d)}(q)`$ to any accuracy $`\epsilon \gt 0`$ requires finite-time checks from above and below the boundary.

Above the boundary, the finite-depth variance $`V_n`$ eventually drops below the positive variance floor $`\frac{1 - d(1 - p - q)^2}{C_d(p, q)}`$ we derived while proving "points on the curved boundary are reconstructible".

Below the boundary, the idea that some distributions of leaves at depth $n$ will make "self-similar" generations at $n+1$ is all you need. A finite-depth leaf distribution with $`p \lt p' \lt p_{\mathrm{crit}}^{(d)}(q)`$ and positive TV eventually starts making "self-similar" next generations that are as informative about the root as the previous generation. After one more tree generation at $`(p, q)`$, you can still degrade it back to the original distribution by adding extra random noise (so the $`(p,q)`$ tree's TV can never drop below the TV of that finite distribution at any depth). By Blackwell's theorem (1953), this degradation is equivalent to Lorenz-curve dominance at finitely many likelihood-ratio vertices, which is checkable in finite time.
Thus, the boundary is Turing computable within $`\epsilon`$ in finite time.



## Lean files (generated by AI to certify the proofs above as correct)

`MainTheorems.lean` is the single-entry index that wraps the $d = 2, 3, 4$ edge cases and the uniform $`d \ge 5`$ proof into unified `∀ d ≥ 2` flagship theorems across Rows 1–7 (alongside the five top-level library import files `Foundation.lean`, `KSLine.lean`, `CurvedPhaseBoundary.lean`, `WeakerBounds.lean`, and `Computable.lean`).

| Row | Result & What It Means | Lean Files |
| :--- | :--- | :--- |
| **0** | **Foundation & Core Definitions:** Defines the $d$-ary tree broadcast model (`DTree`, `tvDistD`, `EstimableD`), proves equivalence between TV distance, fair-coin 50/50 guessing, and the stationary-prior definitions, and builds the shared Bayes-merge, Blackwell/Lorenz, gravity-well, and Galton–Watson percolation machinery. | `Foundation/Model.lean`, `Foundation/DTreeModel.lean`, `Foundation/PostEdgeLadderAllD.lean`, `Foundation/TalVardy.lean`, `Foundation/BlackwellLorenzCore.lean`, `Foundation/GravityWellTrap.lean`, `Foundation/GWTreePercolationAllD.lean` |
| **1** | **KS-Line Tightness** (all $`d \ge 2`$): Proves root-bit reconstruction is impossible on the closed KS line $`d(1-p-q)^2 = 1`$, $`2 - \sqrt{3} \le p/q \le 2 + \sqrt{3}`$, splitting into three low-degree edge cases ($d = 2, 3, 4$) and the zero-gauge $`d \ge 5`$ book proof. | `KSLine/ShiftedRGCommon.lean`, `KSLine/ShiftedRGD3Kernels.lean`, `KSLine/ShiftedRGD4Chalkboard.lean`, `KSLine/ShiftedRGAllD5Analytic.lean` (with $d = 2, 3$ KS tightness also exported from `TricriticalUpperCurvatureD2/D3.lean`) |
| **2** | **Blackwell Monotonicity & Curved Boundary Continuity:** Proves the total variation distance and reconstructibility are monotonically non-increasing as edge noise $`(p, q)`$ increases; uses this to prove that the curved boundary $`p_{\mathrm{crit}}^{(d)}(q)`$ is continuous, strictly decreasing in $q$, and equal to the KS line on $`[q^{\ast}, p^{\ast}]`$. | `CurvedPhaseBoundary/BlackwellContinuityAllD.lean` |
| **3** | **Curved Boundary On-Boundary Estimability:** Proves that unlike the KS line (where points on the boundary are not reconstructible), every point right *on* the curved boundary $`(p_{\mathrm{crit}}^{(d)}(q), q)`$ for $`0 \lt q \lt q^{\ast}`$ is reconstructible. | `CurvedPhaseBoundary/CurvedWingOnBoundaryEstimable.lean` |
| **4** | **Strict Detachment Past Tricriticality:** Proves that for every $`d \ge 2`$ and every $`0 \lt q \lt q^{\ast}`$ (past $`p/q = 2 + \sqrt{3}`$), the true phase boundary $`p_{\mathrm{crit}}^{(d)}(q)`$ rises strictly above the KS line $`p_{\mathrm{KS}}^{(d)}(q)`$, showing the KS bound is no longer tight in the high-asymmetry regime. | `CurvedPhaseBoundary/CurvedWingDetachmentAllD.lean` |
| **5** | **Exact Bessel** $`J_0`$ **Cusp Asymptotics:** Matching upper and lower bounds for the curved boundary near the extreme-asymmetry cusp $`q \to 0^+`$ ($`p \to 1 - \tfrac{1}{d}`$), pinning down its exact $`1/\ln(1/q)`$ rate in terms of the first zero of $`J_0`$ (plus simpler closed-form Forward-KL upper and $K$-state lower bounds). | `CurvedPhaseBoundary/BesselCusp.lean`, `CurvedPhaseBoundary/CuspBesselLowerAllD.lean`, `CurvedPhaseBoundary/CuspUpperBesselAllD.lean`, `CurvedPhaseBoundary/CuspUpperBesselAllD/{Core,AnalyticCore,Volterra}.lean`; simpler bounds in `CurvedPhaseBoundary/ForwardKLCuspUpper.lean`, `CurvedPhaseBoundary/ForwardKLCuspUpperAllD.lean`, `WeakerBounds/ExplicitCuspLowerAllD.lean` |
| **6** | **Exact Tricritical Quadratic Curvature:** Matching upper and lower bounds for the curved boundary near the tricritical point $`(p^{\ast}, q^{\ast})`$, proving it detaches smoothly and tangentially from the KS line with an exact quadratic curvature coefficient for every $`d \ge 2`$. | `CurvedPhaseBoundary/TricriticalCurvatureAllD.lean`, `CurvedPhaseBoundary/TricriticalPhase2AllD.lean`, `CurvedPhaseBoundary/TricriticalPhase1TrapAllD.lean`, `CurvedPhaseBoundary/TricriticalUpperCurvature{D2,D3,D4,AllD5}.lean` |
| **7** | **Non-Algebraicity & Non-D-Finiteness:** Uses the two-sided $`1/\ln(1/q)`$ cusp bounds to prove that $`p_{\mathrm{crit}}^{(d)}(q)`$ is neither algebraic nor D-finite for any $`d \ge 2`$, ruling out algebraic equations and linear polynomial-coefficient ODEs for the boundary. | `CurvedPhaseBoundary/NonAlgebraicAndNonDFinite.lean`, `CurvedPhaseBoundary/RootBitTranscendenceAllD.lean` |
| **8** | **Computability of the Phase Boundary** (all $`d \ge 2`$): Constructs a 100% computable rational algorithm (`approxPCritAllD`) approximating the $d$-ary phase boundary $`p_{\mathrm{crit}}^{(d)}(q)`$ to any rational accuracy $`\varepsilon \gt 0`$ uniformly for every $`d \ge 2`$ using all $d$ self-trapping gravity wells, Lorenz-curve dominance, and finite-depth variance traps. | `Computable/GravityWellCompletenessAllD.lean`, `Computable/ComputableBoundaryAllD.lean` |

## References

Blackwell, D. (1953). Equivalent comparisons of experiments. *The Annals of Mathematical Statistics*, *24*(2), 265–272. https://doi.org/10.1214/aoms/1177729032

Bleher, P. M., Ruiz, J., & Zagrebnov, V. A. (1995). On the purity of the limiting Gibbs state for the Ising model on the Bethe lattice. *Journal of Statistical Physics*, *79*(1–2), 473–482. https://doi.org/10.1007/BF02179399

Borgs, C., Chayes, J., Mossel, E., & Roch, S. (2006). The Kesten–Stigum reconstruction bound is tight for roughly symmetric binary channels. In *2006 47th Annual IEEE Symposium on Foundations of Computer Science (FOCS'06)* (pp. 518–530). IEEE. https://doi.org/10.1109/FOCS.2006.76

Briend, S., Devroye, L., & Lugosi, G. (2025). Broadcasting in random recursive dags. *ESAIM: Probability and Statistics*, *29*, 184–203. https://doi.org/10.1051/ps/2025002

Caltagirone, F., Lelarge, M., & Miolane, L. (2018). Recovering asymmetric communities in the stochastic block model. *IEEE Transactions on Network Science and Engineering*, *5*(3), 237–246. https://doi.org/10.1109/TNSE.2017.2758201

Evans, W., Kenyon, C., Peres, Y., & Schulman, L. J. (2000). Broadcasting on trees and the Ising model. *The Annals of Applied Probability*, *10*(2), 410–433. https://doi.org/10.1214/aoap/1019487349

Evans, W. S., & Schulman, L. J. (1999). Signal propagation and noisy circuits. *IEEE Transactions on Information Theory*, *45*(7), 2367–2373. https://doi.org/10.1109/18.796377

Formentin, M., & Külske, C. (2009). A symmetric entropy bound on the non-reconstruction regime of Markov chains on Galton–Watson trees. *Electronic Communications in Probability*, *14*, 587–596. https://doi.org/10.1214/ECP.v14-1516

Georgii, H.-O. (1988). *Gibbs measures and phase transitions*. De Gruyter. https://doi.org/10.1515/9783110850147

Gu, Y., & Polyanskiy, Y. (2023). Non-linear log-Sobolev inequalities for the Potts semigroup and applications to reconstruction problems. *Communications in Mathematical Physics*, *404*(2), 769–831. https://doi.org/10.1007/s00220-023-04851-1

Higuchi, Y. (1977). Remarks on the limiting Gibbs states on a (*d* + 1)-tree. *Publications of the Research Institute for Mathematical Sciences*, *13*(2), 335–348. https://doi.org/10.2977/prims/1195189812

Ioffe, D. (1996). On the extremality of the disordered state for the Ising model on the Bethe lattice. *Letters in Mathematical Physics*, *37*(2), 137–143. https://doi.org/10.1007/BF00416016

Janson, S., & Mossel, E. (2004). Robust reconstruction on trees is determined by the second eigenvalue. *The Annals of Probability*, *32*(3B), 2630–2649. https://doi.org/10.1214/009117904000000153

Kesten, H., & Stigum, B. P. (1966). Additional limit theorems for indecomposable multidimensional Galton–Watson processes. *The Annals of Mathematical Statistics*, *37*(6), 1463–1481. https://doi.org/10.1214/aoms/1177699139

Liu, W., & Ning, N. (2017). *Reconstruction for the asymmetric Ising model on regular trees*. arXiv. https://doi.org/10.48550/arXiv.1712.00395

Liu, W., & Ning, N. (2019). Large degree asymptotics and the reconstruction threshold of the asymmetric binary channels. *Journal of Statistical Physics*, *174*(6), 1161–1188. https://doi.org/10.1007/s10955-019-02228-0

Martin, J. B. (2003). Reconstruction thresholds on regular trees. In C. Banderier & C. Krattenthaler (Eds.), *Discrete random walks (DRW'03)* (DMTCS Proceedings, Vol. AC, pp. 191–204). Discrete Mathematics & Theoretical Computer Science. https://doi.org/10.46298/dmtcs.3325

Martinelli, F., Sinclair, A., & Weitz, D. (2003). The Ising model on trees: Boundary conditions and mixing time. In *44th Annual IEEE Symposium on Foundations of Computer Science, 2003. Proceedings.* (pp. 628–639). IEEE Computer Society. https://doi.org/10.1109/SFCS.2003.1238235

Martinelli, F., Sinclair, A., & Weitz, D. (2004). Glauber dynamics on trees: Boundary conditions and mixing time. *Communications in Mathematical Physics*, *250*(2), 301–334. https://doi.org/10.1007/s00220-004-1147-y

Mossel, E. (2001). Reconstruction on trees: Beating the second eigenvalue. *The Annals of Applied Probability*, *11*(1), 285–300. https://doi.org/10.1214/aoap/998926994

Mossel, E. (2004). Survey: Information flow on trees. In J. Nešetřil & P. Winkler (Eds.), *Graphs, morphisms and statistical physics* (DIMACS Series in Discrete Mathematics and Theoretical Computer Science, Vol. 63, pp. 155–170). American Mathematical Society. https://doi.org/10.1090/dimacs/063/12

Mossel, E., & Peres, Y. (2003). Information flow on trees. *The Annals of Applied Probability*, *13*(3), 817–844. https://doi.org/10.1214/aoap/1060202828

Neeman, J., & Netrapalli, P. (2014). *Non-reconstructability in the stochastic block model*. arXiv. https://doi.org/10.48550/arXiv.1404.6304

Polyanskiy, Y., & Wu, Y. (2017). Strong data-processing inequalities for channels and Bayesian networks. In E. Carlen, M. Madiman, & E. M. Werner (Eds.), *Convexity and concentration* (The IMA Volumes in Mathematics and its Applications, Vol. 161, pp. 211–249). Springer. https://doi.org/10.1007/978-1-4939-7005-6_7

Ricci-Tersenghi, F., Semerjian, G., & Zdeborová, L. (2019). Typology of phase transitions in Bayesian inference problems. *Physical Review E*, *99*(4), Article 042109. https://doi.org/10.1103/PhysRevE.99.042109

Spitzer, F. (1975). Markov random fields on an infinite tree. *The Annals of Probability*, *3*(3), 387–398. https://doi.org/10.1214/aop/1176996347