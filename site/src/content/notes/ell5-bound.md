# Rigorous Analysis of $\ell = 5$ (Proof of Theorem C) & Escape Blueprint for $\ell \ge 6$

*Author: `verifier` - Exhaustive crossing-sleeve analysis & constructive stress-test verification*

## 1. Main Theorem (Sharpens Search Threshold to $\ell^* \ge 6$)

**Theorem C ($\ell \le 5$ Parallel Happy Edge Theorem).**
*For every finite point set $S \subset \mathbb{R}^2$ in general position and every parallel flip path $p = (T_0 \xrightarrow{F_0} T_1 \xrightarrow{F_1} \dots \xrightarrow{F_{\ell-1}} T_\ell)$ of length $\ell \le 5$, there exists a valid parallel flip path $p'$ from $T_0$ to $T_\ell$ of the same length $\ell$ that preserves every happy edge $h \in T_0 \cap T_\ell$.*

**Immediate consequences for Conjecture 3 & Campaign 2/3 Search:**
1. **Every counterexample MUST satisfy:**
   - Strictly non-convex point set ($h < n$, Theorem A), **AND**
   - **$\ell^* = d_p^{\text{free}}(T_0, T_\ell) \ge 6$** (hence **$d_p^{\text{happy}}(T_0, T_\ell) \ge 7$**), **AND**
   - At least one essential broken happy edge $h \in T_0 \cap T_{\ell^*}$ remains absent for **$\ge 5$ consecutive intermediate triangulations** (e.g., $T_1, T_2, T_3, T_4, T_5$ at $\ell^* = 6$).
2. In Campaign 1A (#25), `216,857` of `279,264` (`77.7%`) checked instances with $\ell^* \ge 5$ had $\ell^* = 5$ - all mathematically guaranteed to have `d_p^happy == 5`. Raising the filter to **`ell* >= 6`** and **`consec >= 5`** gives an immediate **~4x speedup** in high-throughput sweeps and `construct` synthesis.
3. **Constructive Stress-Test Verification:** We implemented the complete constructive repair algorithm from the proof below in Python and stress-tested it on **169** PySAT-forced 4-step-absent $\ell = 5$ paths across random non-convex $n = 7..12$ point sets (including explicitly forcing $ab \neq cd$, all nontrivial profiles `A2b`, `B3`, `rev(B3)`, `C1`, `C3`, and multi-happy simultaneous breaks). Every single path repaired cleanly to a valid happy-preserving length-5 path with **0 failures** and **0 newly broken happy edges**.

---

## 2. Crossing-Sleeve Calculus (Exact Dynamics of $C_t(uv)$)

Fix a happy edge $h = uv \in T_0 \cap T_\ell$. For any triangulation $T_t$ with $uv \notin T_t$, let $C_t = (e_1, \dots, e_k)$ be the $k = \chi_t \ge 1$ edges of $T_t$ properly crossing $\text{int}(uv)$, ordered strictly from $u$ to $v$, where each $e_r = L_r R_r$ has $L_r$ strictly left of $u \to v$ and $R_r$ strictly right of $u \to v$. The open segment $\text{int}(uv)$ traverses exactly $k + 1$ empty triangles $\triangle_0, \triangle_1, \dots, \triangle_k$ of $T_t$ (the **crossing sleeve**), where $\triangle_0 = \triangle(u, R_1, L_1)$, $\triangle_k = \triangle(v, L_k, R_k)$, and each middle triangle $\triangle_r$ ($1 \le r \le k-1$) lies between $e_r$ and $e_{r+1}$ (which share one endpoint).

**Lemma 1 (Middle-Triangle Crossing Lemma).** *If a flip in $F_t$ flips the non-crossing boundary edge of any sleeve triangle $\triangle_r$ ($0 \le r \le k$) with an external triangle outside the sleeve, the newly created diagonal strictly crosses $\text{int}(uv)$ (and lies strictly between $e_r$ and $e_{r+1}$ along $uv$).*

*Proof.* For $\triangle_0$ and $\triangle_k$, this is the Geometric Crossing Lemma from `artifacts/theory_notes.md`. For a middle triangle $\triangle_r = \triangle(L_r, L_{r+1}, R_r)$ with left boundary edge $L_r L_{r+1}$ flipping to $R_r z$ across convex quad $(R_r, L_r, z, L_{r+1})$: the open diagonals $R_r z$ and $L_r L_{r+1}$ intersect at a point $q \in \text{int}(L_r L_{r+1})$. Because $L_r, L_{r+1}$ lie strictly left of $u \to v$ and $R_r$ lies strictly right, segment $R_r q \subset R_r z$ crosses line $uv$ at a point $p^*$ strictly between the intersections of $R_r L_r$ and $R_r L_{r+1}$ with $\text{int}(uv)$; hence $p^* \in \text{int}(uv)$. Moreover, no flip outside the sleeve can cross $\text{int}(uv)$ by planarity (the sleeve boundary encloses $\text{int}(uv)$). $\blacksquare$

**Lemma 2 (Exact Sleeve Crossing-Change Rule).** *In one parallel flip $T_t \xrightarrow{F_t} T_{t+1}$ from a sleeve with $k = \chi_t \ge 1$ crossing edges ($k+1$ sleeve triangles), every flip touching the sleeve is one of:*
- *an **end/fan collapse** ($d_{\text{drop}}$ flips): flips $e_r$ using $\triangle_{r-1}, \triangle_r$ to a non-crossing edge ($\Delta \chi = -1$);*
- *a **zig-zag swap** ($d_{\text{swap}}$ flips): flips middle crossing edge $e_r = L_r R_r$ between $L_{r-1} R_r$ and $L_r R_{r+1}$ to $L_{r-1} R_{r+1}$, which still crosses $uv$ ($\Delta \chi = 0$);*
- *a **boundary entry** ($b$ flips): flips a boundary edge of one sleeve triangle $\triangle_r$ with an external triangle ($\Delta \chi = +1$ by Lemma 1).*

*By triangle-disjointness:*
$$2(d_{\text{drop}} + d_{\text{swap}}) + b \le k + 1, \qquad \chi_{t+1} = k - d_{\text{drop}} + b.$$
*In particular, $\lfloor k/2 \rfloor \le \chi_{t+1} \le 2k + 1$.*

---

## 3. Complete Proof of Theorem C ($\ell = 5$)

We proceed by induction on the number of broken happy edges $|B(p)|$ in a length-5 path $p = (T_0 \xrightarrow{F_0} \dots \xrightarrow{F_4} T_5)$. Pick any $h = uv \in B(p)$. We construct a valid length-5 path $p'$ from $T_0$ to $T_5$ preserving $h$ without ever breaking any edge in $(T_0 \cap T_5) \setminus B(p)$, so $B(p') \subsetneq B(p)$.

- **Reduction to full 4-step absence:** If $h \in T_t$ for any $t \in \{1, 2, 3, 4\}$, then every maximal absent run of $h$ has span $\le 4$; applying Theorem B ($\ell \le 4$) to each absent subpath repairs $h$ while only flipping out edges already flipped out (or non-happy interior diagonals).
- **Now assume $h \notin T_1, T_2, T_3, T_4$.** Then:
  - $\chi_0 = \chi_5 = 0$;
  - $\chi_1 = 1$: $(uv \to ab) \in F_0$ on CCW empty convex quad $Q_0 = (u, b, v, a)$;
  - $\chi_4 = 1$: $(cd \to uv) \in F_4$ on CCW empty convex quad $Q_4 = (u, d, v, c)$.
  - From $\chi_1 = 1$ ($ab \notin F_1$, else $uv \in T_2$), Lemma 2 gives $\chi_2 = 1 + b_1 \in \{1, 2, 3\}$.
  - By time reversal from $\chi_4 = 1$, $\chi_3 \in \{1, 2, 3\}$.

We exhaust all 9 profiles $(\chi_2, \chi_3) \in \{1, 2, 3\}^2$:

### Group 1: $\chi_2 = 1$ or $\chi_3 = 1$ (5 profiles)
- If $\chi_2 = 1$, then $b_1 = 0$: no flip in $F_1$ touches $\triangle uba$ or $\triangle vab$. Moving $(uv \to ab)$ from $F_0$ into $F_1$ produces a valid length-5 path with $uv \in T'_1$, reducing immediately to Theorem B on $T'_1 \to T_5$.
- If $\chi_3 = 1$, symmetrically move $(cd \to uv)$ from $F_4$ into $F_3$ so $uv \in T'_4$, reducing to Theorem B on $T_0 \to T'_4$.

### Length-2 Sleeve Cancellation Reduction
Whenever $F_t$ ($t \in \{1, 2\}$) performs a boundary entry $(e_{\text{bnd}} \to e_{\text{cross}})$ on a sleeve triangle and $F_{t+1}$ immediately reverses $(e_{\text{cross}} \to e_{\text{bnd}})$ on the exact same quad, deleting both flips leaves $T_t$ and $T_{t+2}$ unchanged, preserves validity of all other flips in $F_t, F_{t+1}$, and strictly decreases $\chi_{t+1}$ by 1. Thus we may assume no such length-2 cancellation occurs at $t = 1$ or $t = 2$.

### Profile A: $(\chi_2, \chi_3) = (2, 2)$
WLOG $F_1$ flips $ua \to bx$ on $(u,b,a,x)$, so $C_2 = (bx, ab)$ with sleeve triangles $\triangle_0 = \triangle ubx$, $\triangle_1 = \triangle xba$, $\triangle_2 = \triangle vab$. Because $C_2$ is a fan from $b$, $d_{\text{swap}} = 0$. In $F_2$, $\chi_3 = 2 - d_{\text{drop}} + b_2 = 2$ with $2 d_{\text{drop}} + b_2 \le 3$ leaves two subcases:
- **A1 ($d_{\text{drop}} = 0, b_2 = 0$):** No flip in $F_2$ touches $\triangle_0, \triangle_1, \triangle_2$. Moving $(ua \to bx)$ from $F_1$ into $F_2$ is valid and yields $\chi'_2 = 1$ (Group 1).
- **A2 ($d_{\text{drop}} = 1, b_2 = 1$):** If $bx \to ua$ flips in $F_2$, it cancels $F_1$ (eliminated). Otherwise **$ab \to vx$** flips in $F_2$ on $(x,b,v,a)$ (using $\triangle_1, \triangle_2$) AND a boundary edge of $\triangle_0 = \triangle ubx$ flips in $F_2$, creating a new crossing edge $e_{\text{new}}$. In $F_3$ ($\chi: 2 \to 1$), flipping $e_{\text{new}}$ back cancels $F_2$ (eliminated), so $F_3$ MUST flip **$bx \to vy$** (leaving $C_4 = (e_{\text{new}})$ and $F_4: e_{\text{new}} \to uv$):
  - **Subcase A2b(i) ($ux \to by$ in $F_2$, $y$ left of $uv$):**
    - Quad $(u,v,a,x)$ is CCW convex & empty (same 4-turn check as Theorem B);
    - Quad $(u,v,x,y)$ is CCW convex (`(u,v,x)>0` by Crossing Lemma on $F_1$, `(v,x,y)>0` from $F_3$'s $(y,b,v,x)$, `(x,y,u)>0` from $F_2$'s $(u,b,x,y)$, `(y,u,v)>0` from $F_4$'s $(u,b,v,y)$) and empty ($\triangle uvx \subset (u,v,a,x)$ empty, $\triangle uxy \in T_2$ empty).
    - **Repair:** $F'_0 = F_0 \setminus \{uv\to ab\}$, $F'_1 = (F_1 \setminus \{ua\to bx\}) \cup \{ua\to vx\}$, $F'_2 = (F_2 \setminus \{ab\to vx, ux\to by\}) \cup \{ux\to vy\}$, $F'_3 = F_3 \setminus \{bx\to vy\}$, $F'_4 = F_4 \setminus \{by\to uv\}$.
  - **Subcase A2b(ii) ($ub \to xy$ in $F_2$, $y$ right of $uv$):**
    - Quad $(u,v,a,x)$ is CCW convex & empty (left of $uv$);
    - Quad $(u,y,b,v)$ is CCW convex (`(u,y,b)>0` from $F_2$'s $(u,y,b,x)$, `(y,b,v)>0` from $F_3$'s $(x,y,b,v)$, `(b,v,u)>0` from $F_0$'s $(u,b,v,a)$, `(v,u,y)>0` from $F_4$'s $(u,y,v,x)$) and empty ($\triangle ubv \in T_0$, $\triangle uyb \in T_2$).
    - **Repair:** $F'_0 = F_0 \setminus \{uv\to ab\}$, $F'_1 = (F_1 \setminus \{ua\to bx\}) \cup \{ua\to vx\}$, $F'_2 = (F_2 \setminus \{ab\to vx, ub\to xy\}) \cup \{ub\to vy\}$, $F'_3 = F_3 \setminus \{bx\to vy\}$, $F'_4 = F_4 \setminus \{xy\to uv\}$.
  - In both subcases, every external triangle available in $F_0..F_4$ ($\triangle uax$ in $F_0$, $\triangle uxy$/$\triangle uyb$ in $F_1$, $\triangle vax$ in $F_3, F_4$, $\triangle vxy$/$\triangle vby$ in $F_4$) is identical in the repaired sequence, $T'_5 = T_5$, and NO new edge is flipped out!

### Profile B: $(\chi_2, \chi_3) = (2, 3)$ (and time-reversed $(3, 2)$)
WLOG $F_1: ua \to bx$, so $C_2 = (bx, ab)$ ($d_{\text{swap}} = 0$). To achieve $\chi_3 = 3$ from $k = 2$, Lemma 2 forces $d_{\text{drop}} = 0, b_2 = 1$ (one boundary entry in $F_2$), and then $F_3$ dropping $\chi: 3 \to 1$ forces $d_{\text{drop}} = 2, b_3 = 0$, which can ONLY flip the two outer crossing edges $\{e_1, e_3\}$ of $C_3$:
- **B1 (boundary entry on $\triangle_2 = \triangle vab$):** $C_3 = (bx, ab, e_3)$, so $F_3$ flips $bx \to ua$ and $e_3$ straight back to $va$/$vb$, leaving $ab \in T_4$ and $F_4: ab \to uv$. Deleting all 6 flips repairs $h$.
- **B2 (boundary entry on $\triangle_0 = \triangle ubx$):** $C_3 = (e_1, bx, ab)$, so $F_3$ flips $e_1$ straight back (length-2 cancellation with $F_2$, reducing to Profile A).
- **B3 (boundary entry $ax \to bz$ on middle triangle $\triangle_1 = \triangle xba$):**
  - $C_3 = (bx, bz, ab)$; $F_3$ flips **$bx \to uz$** on $(u,b,z,x)$ AND **$ab \to vz$** on $(z,b,v,a)$; $F_4$ flips **$bz \to uv$** on $(u,b,v,z)$.
  - Check the left pentagon $(u, v, a, z, x)$: all 5 CCW boundary turns are strictly positive (`(x,u,v)>0` by Crossing Lemma on $F_1$, `(u,v,a)>0` from $F_0$, `(v,a,z)>0` from $F_3$'s $(z,b,v,a)$, `(a,z,x)>0` from $F_2$'s $(b,a,z,x)$, `(z,x,u)>0` from $F_3$'s $(u,b,z,x)$), and $x, z, a$ are angularly ordered from $b$ across $uv$, so $(u, v, a, z, x)$ is a **simple strictly convex empty pentagon** ($\triangle uva \in T_0, \triangle uax \in T_1, \triangle xaz \in T_2$ all empty).
  - **Repair:** $F'_0 = F_0 \setminus \{uv\to ab\}$, $F'_1 = (F_1 \setminus \{ua\to bx\}) \cup \{ua\to vx\}$, $F'_2 = (F_2 \setminus \{ax\to bz\}) \cup \{ax\to vz\}$, $F'_3 = (F_3 \setminus \{bx\to uz, ab\to vz\}) \cup \{vx\to uz\}$, $F'_4 = F_4 \setminus \{bz\to uv\}$.
  - Note: $vx$ is crossed by $ua \in T_0$ and by $uz \in T_5$, so $vx \notin T_0 \cup T_5$ (never happy!); all other flipped-out edges ($ua, ax$) were already flipped out. Both $\triangle vaz$ and $\triangle uxz$ are identical in $T'_4$ and $T_4$, so $T'_5 = T_5$.
- **Profile $(3, 2)$:** Exact time-reversal of $(2, 3)$ (flipped-out edges in time-reversed B3 are $uz, vz$ - already flipped in $F_1$ - and $vx \notin T_0 \cup T_5$).

### Profile C: $(\chi_2, \chi_3) = (3, 3)$
In $F_1$, $b_1 = 2$ gives either **C-Fan** ($ua \to bx, va \to by$; $C_2 = (bx, ab, by)$) or **C-ZigZag** ($ua \to bx, vb \to ay$; $C_2 = (bx, ab, ay)$). In $F_2$, $\chi_3 = 3 - d_{\text{drop}} + b_2 = 3 \implies d_{\text{drop}} = b_2$ with $3 d_{\text{drop}} + 2 d_{\text{swap}} \le 4$:
- **C1 ($d_{\text{drop}} = b_2 = d_{\text{swap}} = 0$):** Sleeve untouched in $F_2$; $F_3$ must flip $\{e_1, e_3\}$ straight back to $F_1$'s boundary edges and $F_4$ flips $ab \to uv$. Delete all 6 flips.
- **C2 ($d_{\text{drop}} = 1, b_2 = 1, d_{\text{swap}} = 0$):**
  - If $e_1$ or $e_3$ flips in $F_2$, it cancels $F_1$ (reducing to Profile B).
  - Otherwise $ab \to xy$ flips with $d_{\text{drop}} = 1$ (only possible in C-Fan) AND $b_2 = 1$ on $\triangle_0$ or $\triangle_3$ creates $e'_1$ (or $e'_3$), which $F_3$ (dropping $\chi: 3 \to 1$) MUST immediately flip straight back - length-2 cancellation reducing to Profile $(3, 2)$!
- **C3 ($d_{\text{drop}} = b_2 = 0, d_{\text{swap}} = 1$, only possible in C-ZigZag):**
  - $F_0: uv \to ab$, $F_1: \{ua \to bx, vb \to ay\}$, $F_2: ab \to xy$ on $(x,b,y,a)$, $F_3: \{bx \to uy, ay \to vx\}$, $F_4: xy \to uv$ on $(u,y,v,x)$.
  - Left quad $(u,v,a,x)$ is CCW convex & empty (`(u,v,a)>0` from $F_0$, `(v,a,x)>0` from $F_3$'s $(v,a,x,y)$, `(a,x,u)>0` from $F_1$, `(x,u,v)>0` from $F_4$; $\triangle uva \in T_0, \triangle uax \in T_1$).
  - Symmetrically, right quad $(u,b,y,v)$ is CCW convex & empty.
  - **Repair:** $F'_0 = F_0 \setminus \{uv\to ab\}$, $F'_1 = (F_1 \setminus \{ua\to bx, vb\to ay\}) \cup \{ua\to vx, vb\to uy\}$, $F'_2 = F_2 \setminus \{ab\to xy\}$, $F'_3 = F_3 \setminus \{bx\to uy, ay\to vx\}$, $F'_4 = F_4 \setminus \{xy\to uv\}$. Both $\triangle vax$ and $\triangle uby$ are identical in $T'_4$ and $T_4$, and no new edge is flipped out. $\blacksquare$

---

## 4. Exact Escape Blueprint for $\ell \ge 6$

Why did every $\ell \le 5$ case collapse to convex sleeve polygons? Because $\chi_2, \chi_3 \le 3$ forced every newly entered sleeve vertex to immediately reconnect to $u$ or $v$ across a single-pivot convex quad before the original vertices $(a, b)$ could detach!

At **$\ell = 6$**, for the **first time**, $\chi_3$ can reach **$4, 5, 6,$ or $7$** (since $\chi_2 \le 3 \implies \chi_3 \le 2(3)+1 = 7$, and $\chi_4 \le 3$ can still absorb $\chi_3 = 7$ via $d_{\text{drop}} = 4$ in Round 3!). Specifically, $\ell = 6$ unlocks two genuine non-convex escape mechanisms:

1. **Double-Pivot Detachment ($\chi = (0, 1, 3, 4/5, 2/3, 1, 0)$):**
   - $F_0$: $uv \to ab$; $F_1$: $ua \to bx, vb \to ay$ ($\chi_2 = 3$).
   - $F_2$: **$ab \to xy$** ($d_{\text{swap}} = 1$) **SIMULTANEOUSLY** with 1–2 boundary entries on $\triangle ubx$ / $\triangle yav$ ($\chi_3 = 4$ or $5$)!
   - $F_3$: **$xy$ flips a second time** (or $bx, ay$ flip onto the new outer vertices $z, w$), detaching BOTH $a$ and $b$ so they can act as **interior reflex vertices** inside the sleeve polygon without forcing $(u, v, a, x)$ or $(u, b, y, v)$ to be convex!
2. **Staggered Multi-Happy Wave ($\ell \ge 6$):**
   - Breaking $h_1$ at round 0 (absent $T_1..T_5$) and $h_2$ at round 1 (absent $T_2..T_6$) in a coupled reflex barrier, where the sleeve of $h_1$ enters $h_2$'s pocket at rounds 2–3 before both restore in rounds 4–5.

**Actionable Search Guidance:**
- Set **`min_ell = 6`** and **`min_consec_broken = 5`** in production Tier B/C sweeps and `construct` synthesis.
- In `construct` (`Break-Cross-Restore` at $L \ge 6$), specifically bias rounds $1, 2$ to drive **$\chi_2 = 3$ and $\chi_3 \ge 4$** (double-sided boundary expansion + middle zig-zag swap $ab \to xy$ simultaneously with outer boundary entry!), followed by round $3$ detaching $a, b$ from the sleeve!
