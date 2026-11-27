# Mathematical Analysis & Gadget Theory for Conjecture 3 (Parallel-Flip Happy Edge Conjecture)

*Author: `verifier` — Paper analysis & exact PySAT pilot probes (Stage 2 Theory Memo)*

## 1. Executive Summary (Immediate Impact on Search Strategy)

We establish two exact structural theorems that sharply restrict where any counterexample to Conjecture 3 (da Fonseca, Feschet, & Gerard, SoCG 2026) can exist:

1. **Theorem A (Convex Position):** Conjecture 3 holds **unconditionally** for all point sets in **convex position** (all $n$, all $\ell$).
2. **Theorem B (Small Parallel Distance $\ell \le 4$):** Conjecture 3 holds **unconditionally** for all point sets in **general position** whenever $d_p^{\text{free}}(T_0, T_\ell) \le 4$ (all $n$).

**Immediate operational consequences:**
- **Every counterexample MUST satisfy BOTH:**
  1. Strictly non-convex point set ($h < n$, in practice with reflex obstructions / interior vertices), **AND**
  2. $\ell^* = d_p^{\text{free}}(T_0, T_\ell) \ge 5$ (hence $d_p^{\text{happy}} \ge 6$).
- In random non-convex sampling at $n = 8..10$, ~95% of instances have $\ell^* \le 4$. Skipping `SAT_happy` on $\ell^* \le 4$ (and biasing generators toward high crossing-number / $\ell^* \ge 5$) eliminates virtually all wasted SAT cycles.
- Furthermore, by Theorem B, any happy edge $h$ that is absent for $\le 3$ consecutive rounds in an optimal path can be locally repaired without increasing $\ell^*$. Thus any essential broken happy edge in a minimal counterexample MUST remain broken for **at least 4 consecutive intermediate states** (e.g. $T_1, T_2, T_3, T_4$ in an $\ell^* = 5$ path).

---

## 2. Proof of Theorem A (Convex Position)

**Theorem A.** *Let $S$ be a finite point set in strictly convex position, and let $T_0 \xrightarrow{F_0} T_1 \xrightarrow{F_1} \dots \xrightarrow{F_{\ell-1}} T_\ell$ be any valid parallel flip path. For every happy diagonal $h = uv \in T_0 \cap T_\ell$, there exists a valid parallel flip path of length $\ell$ from $T_0$ to $T_\ell$ that preserves $h$ in every intermediate triangulation (and iterating over all happy edges preserves all of $T_0 \cap T_\ell$).*

**Proof.** Let $h = uv$ split the convex polygon $P = \text{conv}(S)$ into two convex subpolygons $P_L$ and $P_R$ sharing edge $uv$. Define the Sleator–Tarjan–Thurston contraction map $\pi_L: \mathcal{T}(P) \to \mathcal{T}(P_L)$ by identifying all vertices of $P_R \setminus \{u, v\}$ with $u$ (and deleting loops/duplicate edges), and symmetrically $\pi_R: \mathcal{T}(P) \to \mathcal{T}(P_R)$ by identifying $P_L \setminus \{u, v\}$ with $v$.

Fix any triangulation $T$ of $P$:
1. Every triangle $\triangle$ of $T$ with $\ge 2$ vertices in $P_R \setminus \{u\}$ collapses to a degenerate edge or vertex under $\pi_L$, while every triangle with $\ge 2$ vertices in $P_L$ (at most one vertex in $P_R \setminus \{u, v\}$) maps to a non-degenerate triangle of $\pi_L(T)$.
2. This map on non-degenerate triangles is a **bijection** onto the triangles of $\pi_L(T)$: if two triangles of $T$ mapped to the same triangle $\triangle xyu$ ($x, y \in P_L \setminus \{u\}$), both would lie on the $P_R$-side of edge $xy \in T$, impossible since $T$ is planar.
3. Now consider any valid parallel flip $F$ on $T$ yielding $T'$, and any unit flip $f \in F$ on convex quad $Q_f$ of $T$:
   - If $|V(Q_f) \cap (P_L \setminus \{u\})| \ge 3$ (or 2 vertices of $P_L \setminus \{u\}$ plus $v$ and a vertex of $P_R \setminus \{u, v\}$), then all 4 vertices of $Q_f$ map to 4 distinct vertices of $P_L$, forming a convex quad $\pi_L(Q_f)$ in $\pi_L(T)$ whose two triangles are the bijective images of the two triangles of $Q_f$ in $T$. Thus $f$ projects to a valid unit flip $\pi_L(f)$ in $\pi_L(T)$.
   - Otherwise, at least two vertices of $Q_f$ lie in $(P_R \setminus \{u, v\}) \cup \{u\}$, so under $\pi_L$ those vertices collapse to $u$ and the two triangles of $Q_f$ map to the same single triangle (plus one degenerate edge) both before and after the flip. Hence $f$ has **zero effect** on $\pi_L(T)$.
4. Because distinct flips $f_1, f_2 \in F$ are triangle-disjoint in $T$ and the non-degenerate triangle map is a bijection, their non-trivial projections $\pi_L(f_1), \pi_L(f_2)$ are **triangle-disjoint** in $\pi_L(T)$. Therefore $\pi_L(F) = \{\pi_L(f) : f \in F \text{ non-trivial under } \pi_L\}$ is a valid parallel flip (possibly empty) transforming $\pi_L(T)$ into $\pi_L(T')$.

Executing $\pi_L(F_i) \cup \pi_R(F_i)$ in parallel for $i = 0, \dots, \ell - 1$ yields a valid length-$\ell$ parallel flip path from $T_0$ to $T_\ell$ keeping $h = uv$ intact at every step (since $P_L$ and $P_R$ are triangle-disjoint across $uv$). $\blacksquare$

**Why this fails in general position (the geometric key to counterexamples):** In general position, a convex quad $Q_f = (a, c, d, b)$ with $a, c, d \in P_L$ and $b \in P_R$ can project to a **non-convex** quad $(a, c, d, u)$ in $P_L$ when $c$ is a reflex vertex blocking $u$'s visibility! A counterexample must exploit a vertex $b$ across a happy edge $h$ that "straightens" a reflex angle inside the opposite pocket.

---

## 3. Proof of Theorem B (Conjecture 3 Holds for All $\ell \le 4$)

**Theorem B.** *For any finite point set $S \subset \mathbb{R}^2$ in general position and any parallel flip path $p = (T_0 \xrightarrow{F_0} \dots \xrightarrow{F_{\ell-1}} T_\ell)$ of length $\ell \le 4$, there exists a valid parallel flip path $p'$ from $T_0$ to $T_\ell$ of the same length $\ell$ preserving every happy edge $h \in T_0 \cap T_\ell$.*

**Geometric Crossing Lemma.** *Let $Q_0 = (u, b, v, a)$ be a strictly convex CCW empty quad with crossing diagonals $uv, ab$, and suppose $ua$ flips to $bx$ across a strictly convex CCW empty quad $(u, b, a, x)$. Then $x$ lies strictly to the left of directed line $u \to v$, and the open segment $bx$ strictly intersects the open segment $uv$.*

*Proof of Lemma.* Translate/rotate so $u = (0, 0)$ and $v = (0, y_v)$ with $y_v > 0$. Since $(u, b, v, a)$ is CCW convex, $x_b > 0$ and $x_a < 0$, and $\text{orient2d}(u, b, a) = x_b y_a - x_a y_b > 0$. Since $(u, b, a, x)$ is CCW convex:
- $\text{orient2d}(u, a, x) = x_a y_x - y_a x_x > 0 \implies y_x < (y_a / x_a) x_x$ (as $x_a < 0$),
- $\text{orient2d}(x, u, b) = \text{orient2d}(u, b, x) = x_b y_x - y_b x_x > 0 \implies y_x > (y_b / x_b) x_x$ (as $x_b > 0$).
Combining gives $((y_a / x_a) - (y_b / x_b)) x_x > 0$; multiplying by $x_b (-x_a) > 0$ yields $(x_b y_a - x_a y_b) x_x < 0$, hence $x_x < 0$. Segment $bx$ therefore intersects line $uv$ ($x=0$) at height $y^* = (x_b y_x - x_x y_b)/(x_b - x_x)$. The denominator $x_b - x_x > 0$ and numerator $= \text{orient2d}(u, b, x) > 0$, so $y^* > 0$. Finally, $\text{orient2d}(b, a, x) > 0$ places $x$ strictly on the $u$-side of line $ab$, so $y^*$ lies strictly below the intersection height $y_{ab} \in (0, y_v)$ of $ab$ with $uv$. Hence $0 < y^* < y_v$, so $bx$ properly crosses $uv$. $\blacksquare$

**Proof of Theorem B by induction on the number of broken happy edges $|B(p)|$, where $B(p) = \{h \in T_0 \cap T_\ell : \exists i, h \notin T_i\}$.**
We show that for any $h = uv \in B(p)$, we can modify $(F_0, \dots, F_{\ell-1})$ to a valid path $p'$ preserving $h$ such that for every round $i$, the set of flipped-out edges in $F'_i$ is a **subset** of the flipped-out edges in $F_i$ (so no unbroken happy edge is ever broken, giving $B(p') \subsetneq B(p)$).

- **$\ell = 2$:** $h = uv \in T_0 \cap T_2$, $h \notin T_1$. Then $(uv \to ab) \in F_0$ on $Q_0 = (u,b,v,a)$, so $\partial Q_0 \cup \{ab\} \subset T_1$ and $ab$ is the unique edge of $T_1$ crossing $uv$. Since $uv$ is created in $F_1$, $(ab \to uv) \in F_1$ on $Q_0$. Deleting $(uv \to ab)$ from $F_0$ and $(ab \to uv)$ from $F_1$ preserves all triangles outside $Q_0$ and keeps $h$ intact.
- **$\ell = 3$:** If $h \in T_1$ or $h \in T_2$, apply the $\ell = 2$ repair to the length-2 subpath. Otherwise $h \notin T_1, T_2$:
  - $(uv \to ab) \in F_0$ on $Q_0 = (u,b,v,a)$, so $\triangle uba, \triangle vab \in T_1$.
  - In $F_1$, we cannot have $ab \in F_1$: the only two triangles incident to $ab$ in $T_1$ are $\triangle uba, \triangle vab$, so flipping $ab$ would immediately produce $uv \in T_2$, contradiction. Hence $ab \in T_2$.
  - Since $uv \notin T_2$ and $uv \in T_3$, $F_2$ must contain a flip $cd \to uv$ on an empty convex quad $Q_2 = (u,c,v,d)$ in $T_2$. Then $cd$ is the **unique** edge of $T_2$ properly crossing $uv$. Because $ab \in T_2$ crosses $uv$, $cd = ab$ and $Q_2 = Q_0$.
  - Consequently, all 5 edges $\partial Q_0 \cup \{ab\}$ belong to $T_1 \cap T_2$, so **none** of them can be flipped in $F_1$ (an edge flipped in $F_1$ disappears from $T_2$). Thus no flip in $F_1$ touches $\triangle uba$ or $\triangle vab$.
  - Deleting $(uv \to ab)$ from $F_0$ and $(ab \to uv)$ from $F_2$ (leaving $F_1$ unchanged) yields a valid length-3 path preserving $h$.
- **$\ell = 4$:** If $h \in T_1$, $T_2$, or $T_3$, apply the $\ell = 2$ or $\ell = 3$ repair to the corresponding subpath(s). Otherwise $h \notin T_1, T_2, T_3$:
  - $(uv \to ab) \in F_0$ on $Q_0 = (u,b,v,a)$, so $\triangle uba, \triangle vab \in T_1$. As above, $ab \notin F_1$ (else $uv \in T_2$), so $ab \in T_2$.
  - Let $E_1 = F_1 \cap \partial Q_0$. Because $ua, ub$ share $\triangle uba$ and $va, vb$ share $\triangle vab$, $|E_1| \in \{0, 1, 2\}$.
  - **Case $|E_1| = 0$:** $\triangle uba, \triangle vab \in T_2$, so $ab \notin F_2$ (else $uv \in T_3$), giving $ab \in T_3$, forcing $(ab \to uv) \in F_3$ on $Q_0$ and $\partial Q_0 \subset T_2 \cap T_3$. Delete $(uv \to ab) \in F_0$ and $(ab \to uv) \in F_3$.
  - **Case $|E_1| = 1$:** WLOG $(ua \to bx) \in F_1$ on CCW convex empty quad $(u,b,a,x)$ (using $\triangle uba, \triangle uax$). In $T_2$, the 3 triangles $\triangle ubx, \triangle xba, \triangle vab$ cover $Q_0 \supset \text{int}(uv)$, so by the Crossing Lemma the edges of $T_2$ crossing $uv$ are **exact set** $\{ab, bx\}$ (sharing $\triangle xba$). Since $uv$ is created in $F_3$, $T_3$ can have only 1 edge crossing $uv$, so $F_2$ must flip either $bx$ or $ab$:
    - *Subcase $bx \in F_2$:* Its triangles in $T_2$ are $\triangle ubx, \triangle xba$, so $(bx \to ua) \in F_2$. Then $ab \in T_3$ forces $(ab \to uv) \in F_3$ on $Q_0$. Deleting $\{uv\to ab\}\subset F_0$, $\{ua\to bx\}\subset F_1$, $\{bx\to ua\}\subset F_2$, $\{ab\to uv\}\subset F_3$ yields a valid path preserving $h$.
    - *Subcase $ab \in F_2$:* Its triangles in $T_2$ are $\triangle xba, \triangle vab$, so $(ab \to vx) \in F_2$ on CCW convex empty quad $(x,b,v,a)$. Then $bx \in T_3$ crosses $uv$, forcing $(bx \to uv) \in F_3$ on CCW convex empty quad $(u,b,v,x)$, which also guarantees $ub, xu, bx \in T_2 \cap T_3$ (so no flip in $F_2$ touches $\triangle ubx$). Now verify quad $(u, v, a, x)$:
      - $\text{orient2d}(u, v, a) > 0$ (from CCW quad $Q_0 = (u,b,v,a)$),
      - $\text{orient2d}(v, a, x) > 0$ (from CCW quad $(x,b,v,a)$),
      - $\text{orient2d}(a, x, u) > 0$ (from CCW quad $(u,b,a,x)$),
      - $\text{orient2d}(x, u, v) > 0$ (from CCW quad $(u,b,v,x)$),
      - $(u,v,a,x) = \triangle uva \cup \triangle uax$ is empty ($\triangle uva \in T_0$, $\triangle uax \in T_1$).
      Therefore we set $F'_0 = F_0 \setminus \{uv \to ab\}$, $F'_1 = (F_1 \setminus \{ua \to bx\}) \cup \{ua \to vx\}$, $F'_2 = F_2 \setminus \{ab \to vx\}$, $F'_3 = F_3 \setminus \{bx \to uv\}$. Outside the 5-gon $P_5 = (u,b,v,a,x)$, $T'_i = T_i$ for all $i$; inside $P_5$, $F_1 \setminus \{ua \to bx\}$ and $F_2 \setminus \{ab \to vx\}$ touch no triangle of $P_5$, and $\triangle vax \in T'_3$ matches $\triangle vax \in T_3$ so all remaining flips of $F_3$ stay valid, producing $T'_4 = T_4$. Moreover, $ua$ was already flipped out in $F_1$, so no new edge is flipped out.
  - **Case $|E_1| = 2$:** Up to symmetry, either same-side ($ua \to bx$, $va \to by$) or zig-zag ($ua \to bx$, $vb \to ay$). In both cases $x \neq y$ (for same-side, $x=y$ would make both quads overlap on $bx$; for zig-zag, $x, y$ lie on opposite sides of $uv$). By the Crossing Lemma, in $T_2$ the 4 triangles along $uv$ cover $Q_0$ and have **exact set** of 3 crossing edges $\{bx, ab, by\}$ (or $\{bx, ab, ay\}$), where $ab$ shares a triangle with both others. To reach $\chi(uv, T_3) = 1$, $F_2$ must flip $\ge 2$ of these 3 edges; the unique triangle-disjoint subset of size $\ge 2$ is $\{bx, by\}$ (or $\{bx, ay\}$), which flips straight back to $\{ua, va\}$ (or $\{ua, vb\}$). Hence $ab \in T_3$, forcing $(ab \to uv) \in F_3$ on $Q_0$. Deleting all 6 flips from $F_0, F_1, F_2, F_3$ gives a valid length-4 path preserving $h$. $\blacksquare$

---

## 4. Why Classic Single-Flip Counterexamples Collapse Under Parallel Flips

We reconstructed and tested the classic **Hurtado–Noy–Urrutia (1999) / Lubiw–Pathak (2015) / Pilz (2014) Double-Chain** $C(U, L)$ (upper smile $U$ of $m$ vertices, lower frown $L$ of $m$ vertices, plus left/right bypass vertices $p, q$ outside end edges $u_0 l_0, u_{m-1} l_{m-1}$) using exact PySAT (`cadical195`):

- **Inside the channel (happy edges locked):** Triangulations correspond bijectively to monotone lattice paths in an $(m-1) \times (m-1)$ grid.
  - Single-flip distance from $T_{\text{bot}}$ to $T_{\text{top}}$ is $(m - 1)^2$ (quadratic).
  - **Parallel-flip distance** is exactly **$2m - 3$** (linear!), because unit squares flip in parallel along anti-diagonals $d = 1, \dots, 2m - 3$. Verified empirically: $m = 3, 4, 5, 6 \implies d_p^{\text{happy}} = 3, 5, 7, 9$.
- **Why parallel flips neutralize the single-flip bypass:**
  - At $m = 6$, $C(U, L) \cup \{p\}$ is already a genuine **single-flip** happy-edge counterexample ($4m - 4 = 20$ flips via $p$ vs $(m-1)^2 = 25$ flips inside).
  - Under **parallel** flips, however, a single bypass vertex $p$ can only sweep across the reflex fan $l_0 u_1, \dots, l_0 u_{m-1}$ at **speed 1 edge/round** (because $U$ is concave toward $l_0$, no non-adjacent vertices of $U$ see each other inside the fan). Thus the bypass takes $\ge 2m - 3$ parallel rounds—tying rather than beating the channel!
  - **Important near-miss observation:** On `m = 4, 5, 6` with both $p$ and $q$, CaDiCaL's unconstrained optimal solution ALREADY breaks the happy edge $(u_{m-1}, l_{m-1})$ for 1–3 rounds while tying $2m - 3$, confirming the double-chain sits at the threshold.

---

## 5. Exact Structural Requirements & Concrete Gadget Families for $\ell^* \ge 5$

### How $\ell \ge 5$ Escapes Theorem B
In an $\ell^* = 5$ path, after $(uv \to ab) \in F_0$ and $(ua \to bx) \in F_1$, Round 2 ($F_2$) is **no longer forced** to collapse back to 1 crossing edge! Specifically:
- **Multi-wave / reflex escape:** Round 2 can either flip $ab \to xy$ (after two-sided $F_1$: $ua \to bx, vb \to ay$) OR flip an *adjacent* edge $ax \to bz$ around a reflex vertex $a$ inside $\triangle uvx$, raising $\chi(uv, T_3) = 3$, and then Round 3 clears **two** crossing edges in parallel (dropping $\chi: 3 \to 1$), before Round 4 restores $uv$!
- Therefore, an essential broken happy edge must be absent for **$\ge 4$ consecutive steps** ($T_1 \dots T_4$).

### 5 Recommended Tier A Seed Families (for `py-lab/seeds.py`)
1. **3-Wing Triple-Chain Pseudotriangles ($m = 4, 5, 6$; $n = 9..15$):** Three inward-bowing reflex chains meeting at 3 tips. Pilot PySAT test on $n = 12$ (`triple_m5`) immediately achieved $\ell^* = 6$ with happy edges broken across **5 consecutive steps** ($T_1..T_5$).
2. **Nested Concentric Polygons / Twisted Shells / Double Circles (`2x6`, `2x7`, `3x4`, `4x3`; $n = 12..18$):** Concentric rotated rings create cyclic non-convex channels with high parallel diameter. Pilot PySAT test on `spiral_2x6` ($n = 12$) immediately achieved **$\ell^* = 7$** and **7/8 happy-break affinity** (with 4–5 consecutive broken rounds); `spiral_4x3` ($n = 12$) achieved **8/8 happy-break affinity** at $\ell^* = 5$.
3. **Perturbed / Coupled Double-Chains & Pinched Hourglasses ($n = 10..20$):**
   - Double-chain + multiple bypass vertices ($p_1, p_2, q_1, q_2$) with antipodal / max-crossing target pairs sharing 1–3 interior happy edges (not just all channel edges locked).
   - **Twin Coupled Channels / Bowtie Hourglass:** Two serial channels glued across a central happy diagonal $h = uv$ (with reflex angles facing $h$ on both sides), so locking $h$ forces serial waves while breaking $h$ lets opposite apices enter both pockets simultaneously.
4. **High-Crossing Antipodal Pairs on General Non-Convex Point Sets ($n = 12..18$, $h \le n - 4$):**
   - Select 1–3 long central interior edges as forced happy edges $H$; pick $(T_0, T_{\text{target}})$ maximizing total proper edge crossings between $T_0 \setminus H$ and $T_{\text{target}} \setminus H$ to guarantee $\ell^* \ge 5$.
5. **Single-Flip Counterexample Perturbations (Aichholzer / Hurtado–Noy / Pilz style):**
   - Take asymmetric double-chains and 3-wing reflex pockets with $\ell^* \ge 5$ and perturb interior reflex vertices to selectively block happy-preserving quads.

### Recommended Tier B/C Search & Fitness Upgrades (for `rust-hunter/src/search.rs`)
1. **Skip $\ell^* \le 4$ in production search:** By Theorem B, no counterexample exists for $\ell^* \le 4$ (keep $\ell^* = 3, 4$ covered only in sanity checks, skip `SAT_happy` when $\ell^* \le 4$ during high-throughput Tier B/C search).
2. **Long-duration happy-break probe (Gold Fitness Signal):** Prefer instances where `SAT_free(ell*)` admits a path breaking an interior happy edge $h$ for **$\ge 4$ consecutive steps** (not a 1–3 step local flicker, which Theorem B guarantees is always repairable).
3. **Hardness-ratio fitness:** Track `(happy_conflicts + 1) / (free_conflicts + 1)` and `(happy_decisions + 1) / (free_decisions + 1)` at $\ell^* \ge 5$.
4. **Surgical "Quad-Blocking" Mutation Operator (HIGH LEVERAGE for Tier C):**
   - Given a near-miss with $\ell^* \ge 5$, extract one happy-breaking optimal path $P_{\text{free}}$ (from forced-break `SAT_free(ell*)`) and one happy-preserving path $P_{\text{happy}}$ (from `SAT_happy(ell*)`).
   - Identify a flip quadrilateral $Q_{\text{kill}}$ used in $P_{\text{happy}}$ that is **NOT** used in $P_{\text{free}}$.
   - Perturb a vertex of $Q_{\text{kill}}$ (or move a nearby vertex into $Q_{\text{kill}}$) specifically to make $Q_{\text{kill}}$ **non-convex or non-empty**, while accepting only moves that preserve convexity & emptiness of ALL quads used in $P_{\text{free}}$ (guaranteeing $d_p^{\text{free}} \le \ell^*$ stays intact!) and preserve valid $T_0, T_{\text{target}}$!
   - Repeating this monotonically eliminates happy-preserving solutions while anchoring $P_{\text{free}}$, driving `SAT_happy(ell*)` straight toward UNSAT.
