# Project Brief 1: Cracking the Parallel-Flip Happy Edge Conjecture for Planar Triangulations (SoCG 2026)

## 1. Origin, Context & Strategic Purpose
This project originates from a targeted search for an open mathematical problem at the intersection of **geoinformatics (GIS meshes / Triangulated Irregular Networks)** and **computational geometry** that meets four strict criteria:
1. **Niche and uncrowded:** Recently posed or quietly overlooked—not a decades-old trophy actively contested by dozens of well-funded labs.
2. **True binary resolution (Yes/No):** Solves a named conjecture outright rather than merely nudging a continuous numerical bound by a fraction of a percent.
3. **High susceptibility to the 2026 "AI Search + Lean 4 Verification" playbook:** Inspired by recent late-2026 breakthroughs where independent researchers and students defeated newly published conjectures (such as the May 2026 Caiolo–Ferroni–Hoster matroid conjecture, and the November 2026 AI-assisted disproof of the Happy Edge Conjecture for plane spanning trees) by combining fast algorithmic search, SAT solvers, and AI-assisted optimization to find a **finite exact witness**, then certifying that witness in **Lean 4** with zero `sorry`s.
4. **Publishable artifact:** Designed so that an independent researcher can crack the problem on commodity hardware and publish a clean, indisputable, machine-verified paper (arXiv `cs.CG` preprint + EuroCG 2027 or CCCG 2027) without requiring institutional prestige to be taken seriously.

## 2. Geoinformatics & Geometric Motivation
Planar triangulations of finite 2D point sets are the core mathematical backbone of GIS **Triangulated Irregular Networks (TINs)**, terrain morphing, adaptive spatial mesh updates, and dynamic geographic databases. When a spatial mesh must be reconfigured from an initial triangulation $T$ to a target triangulation $T'$, performing edge flips **in parallel** models synchronous GPU/distributed mesh updates. A fundamental algorithmic question—used directly to prune exponential search spaces in exact spatial mesh solvers—is whether edges that are *already* in their desired final state ("happy edges") ever need to be temporarily broken to reach the target mesh in the minimum number of parallel rounds.

## 3. Formal Mathematical Definition & Exact Conjecture
Let $S \subset \mathbb{R}^2$ be a finite set of $n$ points in general position (no three points collinear).
- A **triangulation** $T$ of $S$ is a maximal planar straight-line graph on vertex set $S$.
- A **unit flip** removes an interior edge $uv \in T$ that is the diagonal of an empty convex quadrilateral $(u, u_2, v, v_2)$ formed by two adjacent triangles of $T$, and replaces it with the opposite diagonal $u_2 v_2$.
- A **parallel flip** transforms $T$ into $T_{\text{next}}$ by simultaneously executing a set $F$ of valid unit flips in $T$ (allowing the no-op step $F = \emptyset$) such that no two flipped edges share a triangle (equivalently, the convex quadrilaterals of all flips in $F$ have pairwise disjoint interiors, forming an independent set in the flip-conflict graph).
- A **parallel flip path** of length $\ell$ from $T$ to $T'$ is a sequence of triangulations $T = T_0, T_1, \dots, T_\ell = T'$ where each $T_{i+1}$ is obtained from $T_i$ via a single parallel flip. The **parallel flip distance** $d_p(T, T')$ is the minimum such $\ell$.
- An edge $e \in T \cap T'$ present in both the initial and target triangulations is called a **happy edge**.

> **Conjecture 3 — The Parallel-Flip Happy Edge Conjecture (da Fonseca, Feschet, & Gerard, SoCG 2026):**
> For any pair of planar triangulations $T, T'$ of a common finite point set $S \subset \mathbb{R}^2$, does there always exist a shortest parallel flip path $T = T_0, T_1, \dots, T_\ell = T'$ such that every happy edge $e \in T \cap T'$ appears in every intermediate triangulation $T_i$ ($0 \le i \le \ell$)?

*(Note: The conjecture can be attacked in both **general position** and **convex position**. General position is significantly more likely to admit a small counterexample.)*

## 4. Literature Context & Late-2026 State of the Art
- **Origin of the Conjecture:** Explicitly stated as **Conjecture 3 (Section 3.1 in the SoCG proceedings; Section 2.5 in the arXiv version)** by Team Shadoks (Guilherme D. da Fonseca, Fabien Feschet, and Yan Gerard) in their winning CG:SHOP 2026 Challenge paper, *"Shadoks Approach to Parallel Reconfiguration of Triangulations"* (arXiv:2603.21293, March 2026; published in *LIPIcs SoCG 2026*, Vol. 367, DOI `10.4230/LIPIcs.SoCG.2026.107`). Their complete solver codebase is open source at `https://github.com/gfonsecabr/shadoks-CGSHOP2026`. The CG:SHOP 2026 organizers' overview paper (Aichholzer et al., arXiv:2603.18812) independently notes that it remains open whether the happy edge property holds for parallel flips in triangulations of general point sets.
- **Current Empirical Evidence:** Team Shadoks won 1st place out of 28 participating teams (finding provably optimal solutions on 189 of 250 benchmark instances) and observed that locking happy edges in their exact SAT solver yielded identical optimal values to the unconstrained solver on all solved CG:SHOP 2026 benchmark instances. However, they left the general mathematical truth of Conjecture 3 open.
- **Why a Small Counterexample Is Highly Plausible Right Now:**
  1. For **sequential (single) flips** of triangulations, the happy edge property holds for points in *convex position* (Sleator, Tarjan, & Thurston), **but fails** for triangulations of *general point sets* and simple polygons (Hernando, Hurtado, et al.).
  2. Just weeks ago (November 3, 2026), Oswin Aichholzer, Joseph Dorfer, Peter Kramer, Christian Rieck, and Birgit Vogtenhuber published *"Counterexamples to the Happy Edge Conjecture in Plane Spanning Trees"* (arXiv:2611.05300), disproving the Happy Edge Conjecture for plane spanning trees using just **16 points in general position** (12 flips breaking a happy edge vs. 13 when preserving it) and **30 points in convex position** (19 vs. 20 flips)—and explicitly reported discovering both counterexamples using an AI model (Claude Opus 5.5).
  3. Because parallel flips require flipped quadrilaterals to be triangle-disjoint, a happy edge acting as a geometric wall in a non-convex point set can force sequential bottlenecks across neighboring faces; temporarily breaking that happy edge can open two disjoint parallel corridors at once, reducing total rounds from $\ell + 1$ to $\ell$.

## 5. End-to-End Pipeline Architecture (Rust/Python + SAT + AI Search + Lean 4)

### Stage 1: Exact Differential SAT Oracle (Directly from Team Shadoks' Formulation)
Build a fast SAT generator in Rust (using `rustsat-cadical` or invoking `CaDiCaL` / `Kissat`, with a Python prototype via PySAT or adapted from `shadoks-CGSHOP2026`) encoding parallel reconfiguration of length $\ell$ between $(T_0, T_\ell)$ on point set $S$:
- **Variables:**
  - Edge variables $e(u, v, i)$ for $u \neq v \in S$ and step $i \in \{0, \dots, \ell\}$, indicating $uv \in T_i$.
  - Flip variables $f(u, v, u_2, v_2, i)$ for each valid empty convex quadrilateral $(u, u_2, v, v_2)$ and step $i \in \{0, \dots, \ell - 1\}$, indicating diagonal $uv$ flips to $u_2 v_2$ between $T_i$ and $T_{i+1}$.
- **Core CNF Clauses:**
  1. *Initial & target states:* Fix $e(u, v, 0)$ to match $T_0$ and $e(u, v, \ell)$ to match $T_\ell$.
  2. *Flips require existing quadrilateral edges:*
     $$f(u, v, u_2, v_2, i) \implies e(u, v, i) \land e(u, v_2, i) \land e(u, u_2, i) \land e(v, v_2, i) \land e(v, u_2, i)$$
  3. *Flips preserve boundary and add the new diagonal:*
     $$f(u, v, u_2, v_2, i) \implies e(u_2, v_2, i+1) \land e(u, v_2, i+1) \land e(u, u_2, i+1) \land e(v, v_2, i+1) \land e(v, u_2, i+1)$$
  4. *Flips remove the old diagonal:*
     $$f(u, v, u_2, v_2, i) \implies \neg e(u, v, i+1)$$
  5. *Edge changes require flips:* Whenever $e(u, v, i) \neq e(u, v, i+1)$, at least one flip variable creating or destroying $uv$ at step $i$ must be true.
  6. *Parallel validity:* Any two flip variables whose quadrilaterals share a triangle at step $i$ are mutually exclusive (already strongly constrained by keeping boundary edges at $i+1$, and explicitly reinforced by pairwise binary exclusion clauses on conflicting flips in the search CNF).
  7. *Crossing-number pruning (Search CNF only — Theorem 1 of da Fonseca et al.):* If a segment $s$ crosses $\chi$ edges of $T$, after one parallel flip it crosses at least $\lfloor \chi / 2 \rfloor$ edges. Therefore, during Stage 2 search, only instantiate $e(u, v, i)$ if $uv$ crosses strictly fewer than $2^i$ edges of $T_0$ and strictly fewer than $2^{\ell - i}$ edges of $T_\ell$. *(Omitted in the Stage 3 certification CNF so Theorem 1 does not need to be formalized in Lean 4.)*
- **Differential Disproof Test:** For any candidate $(S, T_0, T_\ell)$:
  1. Compute exact unconstrained parallel flip distance $\ell^* = d_p^{\text{free}}(T_0, T_\ell)$ via iterative SAT (`SAT_free`).
  2. Build `SAT_happy` at depth $\ell^*$ by adding unit clauses $e(u, v, i) = \text{True}$ for every $uv \in T_0 \cap T_\ell$ and all $0 \le i \le \ell^*$.
  3. **Counterexample Trigger:** `SAT_free(l*)` is **SAT** AND `SAT_happy(l*)` is **UNSAT**.

### Stage 2: High-Leverage Search & AI-Guided Candidate Generation
*Pre-search pruning:* Conjecture 3 holds provably for $\ell \le 2$ (if a happy edge $h \in T_0 \cap T_2$ flips in round 1, its quadrilateral boundary stays intact in both rounds and its flipped diagonal must flip straight back to $h$ in round 2, so deleting both flips gives a valid happy-preserving path of length 2). Filter all search tiers immediately to $\ell^* \ge 3$, and analyze $\ell = 3$ on paper before launching large sweeps.

Blind random point sets rarely trigger subtle happy-edge failures; structure the search across four escalating tiers:
1. **Tier A — Structural Seeds (Known Single-Flip Counterexamples):** Reconstruct known Hernando–Hurtado single-flip counterexamples on general point sets, then test them directly and systematically perturb vertex coordinates or glue twin copies across a central happy diagonal. Because independent pockets execute concurrently under parallel flips (neutralizing purely sequential savings), bias mutations toward **makespan serialization**—forcing a single critical path to take $\ell + 1$ rounds when the happy edge is locked, versus $\ell$ rounds when it opens.
2. **Tier B — Exhaustive Small Order-Type Sweeps:** Iterate over small non-convex point sets ($n = 8$ to $14$ points) and triangulation pairs $(T_0, T_\ell)$ with $\ell^* \ge 3$ containing 1 to 3 interior happy diagonals that split the point set into tightly coupled pockets.
3. **Tier C — Evolutionary & LLM-Guided Construction (AlphaEvolve / Claude-style Loop):**
   - Ask an LLM to synthesize parametric families of non-convex gadgets ("bottleneck corridors," "pinched hourglasses," "double-shells with crossing flip waves") where removing a happy diagonal at round 1 lets two independent flip chains execute in parallel at rounds 2–3 before restoring the diagonal at round 4.
   - Run evolutionary mutation in Rust on integer point sets ($n = 12$ to $25$) and triangulation pairs, prioritizing instances where unconstrained SAT finds a shorter path that *uses* a happy-edge flip (even if a happy-preserving path of equal length still exists—then mutate the geometry to block the alternative happy-preserving path!).
4. **Tier D — Minimal Witness Reduction:** Once a counterexample $(S, T_0, T_\ell, \ell^*)$ is found, greedily prune points and snap coordinates to the smallest possible integers preserving all orientation signs (`orient2d`), producing a crystal-clear, human-inspectable counterexample.

### Stage 3: Bulletproof Lean 4 Formal Certification
To make the result indisputable and mirror the 2026 AI + Lean standard, construct a self-contained Lean 4 project requiring almost zero `mathlib`:
1. **Exact Integer Geometry Layer (~150 lines of Lean 4):**
   - Represent points as `Int × Int`.
   - Define exact `orient2d (a b c : Point) : Int` via $2 \times 2$ determinant.
   - Define strict general position (no collinear triples), proper segment crossing, empty convex quadrilateral check (4 CCW boundary orientations + no other point of $S$ inside or on either triangle), valid triangulation check, and `ValidParallelFlip S T T'` (permitting no-op steps $F = \emptyset$).
2. **Formal Proof of the Upper Bound ($d_p^{\text{free}}(T_0, T_\ell) \le \ell^*$):**
   - Extract the satisfying assignment from `SAT_free(l*)` as an explicit list of triangulations $[T_0, T_1, \dots, T_{\ell^*}]$ and flip sets $[F_0, \dots, F_{\ell^*-1}]$.
   - Prove `IsValidParallelFlipPath S [T_0, ..., T_{l*}]` via kernel-checked boolean reflection (`decide`, avoiding `native_decide` so zero unverified compiler axioms enter the trust base).
3. **Formal Proof of the Lower Bound ($d_p^{\text{happy}}(T_0, T_\ell) > \ell^*$):**
   - Generate a **minimal certification CNF** `CNF_happy_cert(S, T_0, T_l, l*)` containing only Clauses 1–5, unit clauses fixing every happy edge `True` at all steps, and unit clauses forbidding any edge that strictly crosses a happy edge (a 2-line planarity lemma). Omit Clause 7 (Theorem 1 pruning) and redundant Clause 6 exclusions so the one-way soundness proof stays short and self-contained.
   - Prove the one-way soundness theorem in Lean 4: *If a valid happy-preserving parallel flip path of length $k \le \ell^*$ exists between $T_0$ and $T_\ell$ (padded to length $\ell^*$ via no-op steps), then `CNF_happy_cert(S, T_0, T_l, l*)` is satisfiable.*
   - Export an **LRAT UNSAT proof certificate** from `CaDiCaL` (passing `--no-factor` on CaDiCaL 3.x so no extension variables are introduced) for `CNF_happy_cert`, and import it into Lean 4 using **`lrat-catcher` (`leansolving/lrat-catcher`) in `+kernel` mode**, which checks the certificate inside Lean's kernel via Lean core's verified LRAT checker with zero `ofReduceBool` or `trustCompiler` axioms. *(If a very large witness requires native reflection mode instead, document `Lean.ofReduceBool` / `Lean.trustCompiler` transparently in the paper.)*
4. **Final Theorem Statement:**
   ```lean
   theorem parallel_happy_edge_conjecture_false :
     ∃ (S : PointSet) (T₀ T₁ : Triangulation S) (ℓ : Nat),
       ValidParallelPath S T₀ T₁ ℓ ∧
       ∀ k ≤ ℓ, ¬ ∃ p, HappyPreservingParallelPath S T₀ T₁ k p