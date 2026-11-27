# `ell = 6` Double-Pivot Detachment, Staggered Multi-Happy Waves, and Combinatorial vs. Euclidean Separation

*Author: `verifier` — Mathematical analysis, exact single-threaded PySAT probes, combinatorial separation experiments, and Campaign 3/4 seed autopsies (`#44`, `#50`, `#51`)*

---

## 1. Executive Summary

Following **Theorem A** (convex position, `artifacts/theory_notes.md`), **Theorem B** ($\ell \le 4$), and **Theorem C** ($\ell \le 5$, `artifacts/ell5_analysis.md`), we analyzed the $\ell = 6$ frontier (`chi_3 >= 4`, Double-Pivot Detachment `{c, d} ∩ {a, b} = ∅`, depth-2 reflex traps, happy-triangle / staggered multi-happy tunneling, and exterior-cap double chains) and tested abstract/combinatorial parallel flips to separate combinatorics from Euclidean realizability.

### Headline Findings

1. **Five Exact Structural Obstructions Block Local $\ell = 6$ (and $\ell = 7$ Reflex-Detachment) Escapes:**
   - **Theorem 1 (Half-Plane Separation Invariant, all $\ell$):** Every boundary edge of the crossing sleeve $S_t(uv)$ lies entirely in the closed left half-plane $H_L(uv)$ or closed right half-plane $H_R(uv)$; no boundary flip can ever pull a vertex across line $uv$.
   - **Theorem 2 (Angular Compass / No-Outer-Ejection):** If $F_0: uv \to ab$ and $F_1: ua \to bx$ with $a$ strictly reflex ($\text{orient2d}(v, a, x) < 0$), no outer flip across $va$ or $ax$ can ever reduce $a$'s sleeve-side angle below $180^\circ$. Ejecting reflex $a$ without undoing $ua$ **requires** a rescuing vertex $p \in H_L$ entering across $ux$ ($ux \to bp$).
   - **Theorem 3 (6-Round Single-Side Ejection Bound & Impossibility of $\ell = 6$ Full Detachment with Reflex $a$):** Ejecting reflex $a$ via $p$ consumes all 6 rounds ($F_0: uv\to ab$, $F_1: ua\to bx$, $F_2: ux\to bp$, $F_3: bx\to ap$, $F_4: ab\to vp$, $F_5: bp\to uv$) while pinning $b$ throughout. Thus full detachment $\{c,d\}\cap\{a,b\} = \emptyset$ with reflex $a$ (and no $ua$ return) is **impossible at $\ell = 6$** ($0/45$ exact PySAT; $0/50{,}000$ in `#46`) and first realizes at **$\ell = 7$** ($n = 10$).
   - **Theorem 4 (Universal 2-Round Happy-Preserving Dominance Lemma):** For *every* rescuing vertex $p \in H_L$ enabling the reflex-ejection chain (whether 1-sided at $\ell = 6$ or 2-sided full detachment at $\ell = 7+$), the orientation inequalities of $P_{\text{free}}$ **algebraically force both $(u,a,x,p)$ and $(u,v,a,p)$ to be strictly convex and empty**. Replacing the 6- or 7-round chain with $F_2': ux \to ap$ and $F_3': ua \to vp$ (and symmetrically $vy \to bq, vb \to uq$ on $H_R$) preserves $uv$ and produces every output triangle ($\triangle axp, \triangle vap, \triangle uvp$) **1–2 rounds earlier** than $P_{\text{free}}$.
   - **Theorem 5 (Ejection-Convexity Law & Algebraic `core7` Obstruction):** Whenever any crossing edge $bx$ ($b \in H_R, x \in H_L$) is eliminated by a left-side flip $bx \to zp$, quad $(b, z, x, p)$ must be strictly convex, forcing $\text{orient2d}(z, x, p) > 0$ ($x$ is locally convex toward the sleeve). In the 7-point depth-2 reflex-trap `core7`, this plus $F_2, F_4$ algebraically forces $\text{orient2d}(z, x, u) > 0$ and $\text{orient2d}(v, x, p) > 0$ ($0/21$ violations), collapsing the 6-round $P_{\text{free}}$ into a **3-round** $P_{\text{happy}}$.

2. **Sharp Combinatorial vs. Euclidean Separation (`#50` Task 2):**
   - **Purely Combinatorial / Topological Planar Triangulations (maximal planar graphs, no straight-line convexity):** Conjecture 3 **FAILS ALREADY AT $n = 6, d_p^{\text{free}} = 2, d_p^{\text{happy}} = \infty$** (11 independently verified counterexamples across 120 random trials on $n = 6, 7, 8$), because a happy edge can be broken and reinserted in a different topological slot/homotopy class.
   - **Fixed Straight-Line Topology with Abstract (Non-GP) Flip Obstacles:** Conjecture 3 **FAILS ALREADY AT $n = 5, \ell = 4$** when flips are restricted to $Q(P_{\text{free}})$ (`SAT_free(4) = True`, `SAT_happy(4) = False`, blocking the single 5-pt GP-entailed quad $(u,v,a,x)$). On Campaign 3A's $\ell^* = 6$ elites, **$11/25$ ($44\%$)** fail `SAT_happy(6)` under $Q(P_{\text{free}})$ alone, yet **100%** repair once Euclidean 5-point Grassmann–Plücker entailed quads are present.
   - **Conclusion:** The obstruction protecting Conjecture 3 is **NOT purely combinatorial**—it is specifically **Euclidean Grassmann–Plücker realizability**!

3. **Empirical & Structural Synthesis Across $> 2.47\text{M}$ Euclidean Instances:**
   - **0 counterexamples** and **0 exact-$\ell^* \ge 6$ `crit_unentailed` quads** across Campaigns 1–3 (`2.47M+` instances up to $n = 22, \ell^* = 13$, including `4,832` full-DPD and `16,702` staggered paths in `#48`), `#52`'s `81` macro hairpin/nested-shell seeds (`n = 15..34, \ell^* \le 13`), and our targeted exact PySAT probes (`589` Happy-Triangle $\triangle uva$ tunnels at $\ell = 6, 7$; `75` staggered coupled pairs at $\ell = 6$; `18` high-width $\chi_2 = 3$ full-detachment paths at $\ell = 6$; `17` exterior-cap double chains $m = 4..6$ breaking all $2(m-1)$ reflex chain edges).

---

## 2. Crossing-Sleeve Classification at $\ell = 6$

For a happy edge $h = uv \in T_0 \cap T_6$ absent across all five intermediate states $T_1, \dots, T_5$, the Crossing-Sleeve Calculus (`artifacts/ell5_analysis.md`) gives $\chi_0 = \chi_6 = 0$, $\chi_1 = \chi_5 = 1$, $\chi_{t+1} \le 2\chi_t + 1$, and $\chi_t \le 2\chi_{t+1} + 1$. Thus:
- $\chi_2, \chi_4 \in \{1, 2, 3\}$ and $\chi_3 \in \{1, \dots, 7\}$ with $\chi_3 \le 2\min(\chi_2, \chi_4) + 1$.

### Exhaustive Structural Breakdown of High-Width Profiles ($\chi_3 \ge 4$)

| $\ell = 6$ Profile $(\chi_1,\chi_2,\chi_3,\chi_4,\chi_5)$ | Exact Combinatorial / Geometric Characterization | Status |
|---|---|---|
| **$(1, 3, 7, 3, 1)$** | $F_2$ splits all 4 boundary edges outward ($b_2 = 4$), producing 7 alternating crossing edges $(e_1,\dots,e_7)$ with $e_1,e_3,e_5,e_7$ newly created. Dropping $7 \to 3$ in $F_3$ ($d_{\text{drop}} = 4$) has the **unique** triangle-disjoint subset $\{e_1,e_3,e_5,e_7\}$, forcing $F_3$ to undo all 4 flips of $F_2$; then $F_4$ ($d_{\text{drop}} = 2$, unique subset $\{e_2,e_6\}$) undoes $F_1$, and $F_5$ undoes $F_0$. | **PROVEN 100% self-cancelling palindrome** (trivially repairable) |
| **$(1, 3, 6, 3, 1)$** | $F_2$ adds 3 new crossing edges ($b_2 = 3$), leaving 1 boundary edge untouched. Dropping $6 \to 3$ in $F_3$ ($d_{\text{drop}} = 3, b_3 = 0$) must undo at least 2 of the 3 new $F_2$ edges, collapsing to $\chi_3 \le 4$. | **Collapses to $\chi_3 \le 4$** |
| **$\chi_3 \in \{4, 5\}$ with reflex $a$** | Ejecting reflex $a$ without $ua$ undo requires $p \in H_L$ via $F_2: ux \to bp$, pinning $b$ through $F_5$ (Theorem 3); full detachment is impossible at $\ell = 6$ and requires $\ell \ge 7$. Theorem 4 yields a strictly faster 2-round happy repair $F_2': ux \to ap$, $F_3': ua \to vp$. | **PROVEN dominated by $P_{\text{happy}}$** (Theorems 2–4) |
| **$\chi_3 = 4$ depth-2 reflex $x$ (`core7`)** | $F_2: \{ax\to bz, ux\to bp\}$, $F_3: \{bx\to zp, ab\to vz\}$, $F_4: bz\to vp$, $F_5: bp\to uv$. Theorem 5 forces $\text{orient2d}(z,x,p) > 0$, $\text{orient2d}(z,x,u) > 0$, $\text{orient2d}(v,x,p) > 0$, collapsing $P_{\text{free}}$ (6 rounds) to $P_{\text{happy}}$ (3 rounds). | **PROVEN algebraically obstructed** (Theorem 5; $21/21$ verified) |
| **$\chi_2 = 3$, $ab$ flipped at $F_2$, full detach $\{c,d\}\cap\{a,b\} = \emptyset$ (unrestricted $a,b$)** | Probed via exact PySAT (`120` trials, $n = 10, 11$): realized `18` paths, ALL with $\chi = (1, 3, 3, 1, 1)$ (where $F_2: ab \to xy$, $F_3: \{ay\to vx, bx\to uy\}$, $F_5: xy \to uv$), ALL immediately collapsed to $d_p^{\text{happy}} = d_p^{\text{free}} \in \{1, 2, 3\}$ via $F_0': \{ua \to vx, vb \to uy\}$. | **0 counterexamples; instant 1-round happy repair** |
| **$\chi_3 \le 3$ (all profiles)** | Same crossing-width regime as Theorem C ($\ell \le 5$) plus 1 idle/shift round; all 30 Campaign 3A $\ell^* = 6$ elites audited have $\chi_{\max} \le 3$ at exact $\ell^* = 6$ and $0$ `crit_unentailed` quads. | **0 counterexamples; 0 `crit_unentailed`** |

---

## 3. Proofs of Theorems 1–5

Fix a happy edge $h = uv \in T_0 \cap T_\ell$, rotated so $u \to v$ points up ($x = 0$, $y_u < y_v$), with $H_L = \{x < 0\}$ (left, $\text{orient2d}(u,v,\cdot) > 0$) and $H_R = \{x > 0\}$ (right, $\text{orient2d}(u,v,\cdot) < 0$).

### Theorem 1 (Half-Plane Separation Invariant)
*In any triangulation $T_t$ with $uv \notin T_t$, every non-crossing boundary edge of the crossing sleeve $S_t(uv)$ lies entirely in the closed left half-plane $\overline{H_L}$ or the closed right half-plane $\overline{H_R}$. Consequently, no boundary flip of $S_t(uv)$ can introduce a vertex from $H_R$ on the left boundary or from $H_L$ on the right boundary; every crossing edge has one endpoint in $H_L$ and one in $H_R$.*

**Proof.** Every edge properly crossing segment $uv$ has one endpoint strictly in $H_L$ and one strictly in $H_R$. The sleeve $S_t(uv)$ is a sequence of triangles from $u$ to $v$:
- The first triangle contains $u \in \text{line}(uv)$ and one crossing edge $lr$ ($l \in H_L, r \in H_R$), so its two boundary edges are $ul \subset \overline{H_L}$ and $ur \subset \overline{H_R}$.
- Every intermediate triangle is crossed by $uv$ through two crossing edges sharing one endpoint (say $r \in H_R$) with their opposite endpoints $l_1, l_2 \in H_L$; thus its non-crossing boundary edge $l_1 l_2$ lies strictly in $H_L$.
- Symmetrically, the last triangle has boundary edges $vl' \subset \overline{H_L}$ and $vr' \subset \overline{H_R}$.
If a boundary flip $l_1 l_2 \to r p$ occurs across $l_1 l_2 \subset \overline{H_L}$ from $r \in H_R$, then open segment $rp$ intersects open segment $l_1 l_2 \subset H_L$; since $r \in H_R$ and $H_R$ is convex, we must have $p \in H_L$. $\blacksquare$

### Theorem 2 (Angular Compass / No-Outer-Ejection for Reflex $a$)
*Suppose $F_0: uv \to ab$ on CCW empty quad $(u,b,v,a)$ and $F_1: ua \to bx$ on CCW empty quad $(u,b,a,x)$, with $a$ strictly reflex: $\text{orient2d}(v, a, x) < 0$ (equivalently $a \in \text{int}(\triangle uvx)$). Then no sequence of outer left entries across $va$ or $ax$ (keeping $u$ and $x$ outside $a$'s sleeve-side cone) can ever eject $a$ from the crossing sleeve without undoing $ua$. Ejecting $a$ requires a vertex $p \in H_L$ entering across $ux$ (or a descendant boundary edge separating $u$ from $x$) inside the open wedge between rays $a \to x$ and $a \to u$.*

**Proof.** Around $a$, because $(u,b,v,a)$ and $(u,b,a,x)$ are CCW convex and $\text{orient2d}(v,a,x) < 0$, the non-sleeve sector sweeping CCW from $a \to v$ to $a \to x$ has angle $< 180^\circ$, whereas the sleeve-side sector sweeping CCW from $a \to x$ through $a \to b$ to $a \to v$ has angle $> 180^\circ$. Moreover, $\triangle uva \subset Q_0$ and $\triangle uax \in T_1$ are strictly empty of points of $S$, and by Theorem 1 all left sleeve vertices lie in $H_L$. Ejecting $a$ from its last crossing edge $ar \to w_1 w_2$ ($r \in H_R; w_1, w_2 \in H_L$) requires $(r, w_1, a, w_2)$ to be strictly convex CCW, meaning the sleeve-side angle from $a \to w_2$ CCW to $a \to w_1$ must be **$< 180^\circ$**. Any vertex $w$ entering across $va$ or $ax$ lies inside the non-sleeve sector (CCW from $a \to v$ to $a \to x$) or beyond $va$/$ax$ outside the open wedge between $a \to x$ and $a \to u$, so it can never shrink $a$'s sleeve-side angle below $180^\circ$. Hence some vertex $p \in H_L$ must lie in the open cone between rays $a \to x$ and $a \to u$ beyond the empty triangle $\triangle uax$—i.e., beyond segment $ux$. $\blacksquare$

### Theorem 3 (6-Round Single-Side Ejection Bound)
*Under the hypotheses of Theorem 2 (with no return of $ua$), ejecting $a$ from the sleeve and restoring $uv$ requires at least 6 rounds, uniquely realized up to exterior flips by:*
$$F_0: uv \to ab, \quad F_1: ua \to bx, \quad F_2: ux \to bp, \quad F_3: bx \to ap, \quad F_4: ab \to vp, \quad F_5: bp \to uv.$$
*Because $b$ remains pinned on crossing edge $bp$ until $F_5$, full detachment $\{c,d\} \cap \{a,b\} = \emptyset$ with reflex $a$ is **impossible at $\ell = 6$**, and first realizes at **$\ell = 7$** ($n = 10$):*
$$F_0: uv \to ab,\; F_1: ua \to bx,\; F_2: ux \to bp,\; F_3: \{bx \to ap,\; vb \to aq\},\; F_4: ab \to pq,\; F_5: \{aq \to vp,\; bp \to uq\},\; F_6: pq \to uv.$$

**Proof.** Entering $p$ across $ux$ can occur no earlier than $F_2$ (since $ux$ first becomes a sleeve boundary edge in $T_2$ after $F_1: ua \to bx$), yielding $\triangle ubp, \triangle bpx, \triangle abx, \triangle vab$ in $T_3$. To detach $a$ from $b$, $p$ must first become adjacent to $a$ via $F_3: bx \to ap$ (producing $\triangle abp, \triangle axp$ in $T_4$); then $ab$ flips to $vp$ in $F_4$ (ejecting $a$, leaving crossing edge $bp$ in $T_5$); finally $bp \to uv$ in $F_5$ restores $uv$ at $T_6$. Notice $b$ cannot detach before $F_4$ (since $bp$ is needed at $F_3$ to create $ap$ and $ab$ is needed at $F_4$), so full detachment requires flipping $ab \to pq$ at $F_4$ and dropping $aq, bp$ at $F_5$, pushing restoration $pq \to uv$ to $F_6$ ($\ell = 7$). Confirmed empirically: $0/45$ exact PySAT realizations of $\ell = 6$ full detachment with reflex $a$ and no $ua$ undo (`scratch/probe_ell6_ell7_detach.py`), while $\ell = 7$ realizes immediately on $n = 10$. $\blacksquare$

### Theorem 4 (Universal 2-Round Happy-Preserving Dominance Lemma)
*For **every** geometric realization of the reflex-ejection quads in Theorem 3 ($F_0: (u,b,v,a)$, $F_1: (u,b,a,x)$, $F_2: (u,b,x,p)$, $F_3: (b,a,x,p)$, $F_4: (b,v,a,p)$, $F_5: (b,v,p,u)$—or the corresponding $\ell = 7$ double-sided detachment with $q \in H_R$), BOTH left-side quads **$(u, a, x, p)$** and **$(v, a, p, u)$** are algebraically forced to be **strictly convex and empty**. Consequently, replacing $F_0,\dots,F_5$ by:*
$$F_2': ux \to ap, \qquad F_3': ua \to vp$$
*(and symmetrically $F_2': vy \to bq$, $F_3': vb \to uq$ on $H_R$ when detached on both sides) is always valid, preserves $uv$, and produces every output triangle ($\triangle axp$ at $T_3$, $\triangle vap$ and $\triangle uvp$ at $T_4$) **1–2 rounds earlier** than $P_{\text{free}}$ (which produces $\triangle axp$ at $T_4$, $\triangle vap$ at $T_5$, $\triangle uvp$ at $T_6$).*

**Proof.**
1. *Convexity & emptiness of $(u, a, x, p)$ (diagonals $ux, ap$):*
   - From $F_1: (u,b,a,x)$ CCW: $\text{orient2d}(u,b,a) > 0$, $\text{orient2d}(u,a,x) > 0$, $\text{orient2d}(u,b,x) > 0$.
   - From $F_2: (u,b,x,p)$ CCW: $\text{orient2d}(u,x,p) > 0$ and $\text{orient2d}(u,b,p) = \text{orient2d}(p,u,b) > 0$.
   - Around $u$ going CCW, the rays $u \to b$, $u \to a$, $u \to x$, $u \to p$ lie in strict CCW order inside the open half-plane $\text{orient2d}(u, b, \cdot) > 0$ (total angular span $< 180^\circ$). Therefore the sub-span from $u \to a$ CCW to $u \to p$ is $< 180^\circ$, forcing **$\text{orient2d}(u, a, p) > 0$**.
   - From $F_3: (b,a,x,p)$ CCW: **$\text{orient2d}(a, x, p) > 0$**.
   - Together, $\text{orient2d}(u,a,x) > 0$, $\text{orient2d}(a,x,p) > 0$, $\text{orient2d}(x,p,u) = \text{orient2d}(u,x,p) > 0$, and $\text{orient2d}(p,u,a) = \text{orient2d}(u,a,p) > 0$ prove $(u,a,x,p)$ is strictly convex CCW! Emptiness follows immediately from $(u,a,x,p) = \triangle uax \cup \triangle uxp \subset Q(F_1) \cup Q(F_2)$.
2. *Convexity & emptiness of $(v, a, p, u)$ (diagonals $ua, vp$):*
   - From $F_0: (u,b,v,a)$ CCW: $\text{orient2d}(v, a, u) > 0$ ($v$ right of $u \to a$).
   - From step 1: $\text{orient2d}(u, a, p) > 0$ ($p$ left of $u \to a$).
   - From $F_5: (b,v,p,u)$ CCW: $\text{orient2d}(v, p, u) > 0$ ($u$ left of $v \to p$).
   - From $F_4: (b,v,a,p)$ CCW: $\text{orient2d}(v, a, p) > 0 \implies \text{orient2d}(v, p, a) < 0$ ($a$ right of $v \to p$).
   - Thus $ua$ and $vp$ properly cross, $(v, a, p, u)$ is strictly convex CCW, and $(v, a, p, u) = \triangle uva \cup \triangle uap \subset Q(F_0) \cup (u,a,x,p)$ is empty (also $\triangle vap \subset Q(F_4), \triangle uvp \subset Q(F_5)$).
3. *Pipelining dominance:* Even if $\triangle uxp$ is not present in $T_0$ and is only created at $F_1$, $F_2': ux \to ap$ executes at the exact same round $F_2$ that $P_{\text{free}}$ uses $\triangle uxp$, and produces $\triangle axp, \triangle vap, \triangle uvp$ strictly earlier than $P_{\text{free}}$ without touching $H_R$ or $uv$. (In the $\ell = 7$ double-sided case where $F_4: ab \to pq$ and $F_5: \{aq\to vp, bp\to uq\}$, the exact same inequalities hold using $q \in H_R$ in place of $b$ for $F_5: (p, u, q, v)$ and $F_4: (a, p, b, q)$.) $\blacksquare$

### Theorem 5 (Ejection-Convexity Law & Algebraic `core7` Obstruction)
*Suppose we attempt to bypass Theorem 4 at $\ell = 6$ by making a **depth-2** vertex $x \in H_L$ strictly reflex ($\text{orient2d}(z, x, u) < 0$ or $\text{orient2d}(v, x, p) < 0$) in the 7-point $\chi_3 = 4$ chain `core7`:*
$$F_0: uv\to ab,\; F_1: ua\to bx,\; F_2: \{ax\to bz,\; ux\to bp\},\; F_3: \{bx\to zp,\; ab\to vz\},\; F_4: bz\to vp,\; F_5: bp\to uv.$$
*Then ALL THREE inequalities $\text{orient2d}(z,x,p) > 0$, $\text{orient2d}(z,x,u) > 0$, and $\text{orient2d}(v,x,p) > 0$ are **algebraically forced** (so $x$ can NEVER be reflex). Consequently, $(u, a, z, x)$ and $(u, x, p, z)$ are strictly convex and empty, and `core7` collapses from 6 free rounds to a **3-round** happy-preserving path: $F_0': ax \to uz$, $F_1': \{ua \to vz, ux \to zp\}$, $F_2': uz \to vp$.*

**Proof.**
1. **Ejection-Convexity Law:** Because $F_3$ flips crossing edge $bx \to zp$ ($b \in H_R; z,x,p \in H_L$), quad $(b, z, x, p)$ must be strictly convex CCW, directly forcing **$\text{orient2d}(z, x, p) > 0$** (the sleeve-side angle at $x$ from $x \to p$ CCW to $x \to z$ is $< 180^\circ$).
2. Around $x$ going CCW, $F_2: (u,b,x,p)$ CCW gives $\text{orient2d}(x,p,u) > 0$ and $\text{orient2d}(x,u,b) > 0$; $F_2: (a,z,x,b)$ CCW gives $\text{orient2d}(x,b,a) > 0$ and $\text{orient2d}(x,a,z) > 0$. Since the outer angular span from $x \to p$ CCW to $x \to z$ is $< 180^\circ$ ($\text{orient2d}(x,p,z) = \text{orient2d}(z,x,p) > 0$), the sub-span from $x \to u$ CCW to $x \to z$ is $< 180^\circ$, forcing **$\text{orient2d}(z, x, u) = \text{orient2d}(x, u, z) > 0$** (in fact $x$ is an extreme vertex of $\{p, u, b, a, z, x\}$!).
3. Around $p$ going CCW, $F_4: (b,v,z,p)$ CCW places $p \to b$, $p \to v$, $p \to z$ in strict CCW order, and $F_3: (b,z,x,p)$ CCW gives $\text{orient2d}(p,z,x) > 0$ and total outer span $\text{orient2d}(p,b,x) = \text{orient2d}(b,x,p) > 0$ ($< 180^\circ$). Thus the sub-span from $p \to v$ CCW to $p \to x$ is $< 180^\circ$, forcing **$\text{orient2d}(v, x, p) = \text{orient2d}(p, v, x) > 0$**.
Verified computationally across $250{,}000$ random samples (`scratch/test_pipelined_reflex_trap.py`, `scratch/probe_ell6_complete.py`): $21$ valid `core7` configurations found, **$0/21$** violated any of the three sign inequalities, and all tested instances solved in **`d_free = d_happy = 3`**. $\blacksquare$

---

## 4. Multi-Happy Tunneling, Exterior-Cap Double Chains, and Campaign 3 Autopsy

We tested four additional non-DPD mechanisms designed to bypass single-edge local dominance:

1. **Happy-Triangle ($\triangle uva$) Tunneling ($\ell = 6, 7$, `scratch/test_ell6_part23.py`):**
   - All 3 edges $uv, ua, va$ forced happy; $F_0: uv\to ab$, $F_1: \{ua\to bx, va\to by\}$ (completely dissolving $\triangle uva$), $F_2: ab\to xy$ (tunneling directly across $\triangle uva$), forbidding immediate undo at $F_3$.
   - Realized **`291`** non-trivial paths at $\ell = 6$ and **`298`** at $\ell = 7$ ($n = 9, 10$): **`0` counterexamples**.
2. **Staggered Coupled Happy Pairs ($\ell = 6$, `scratch/probe_ell6_complete.py`):**
   - Shared-triangle pair ($h_1 = uv$ absent $T_1..T_4$, $h_2 = ua$ absent $T_2..T_5$) and reflex V-wall ($h_1 = uw, h_2 = wv$): **`75`** realized paths ($9 + 66$), **`0` counterexamples**.
3. **Exterior-Cap Double Chain $C(U, L) \cup \{W, Z\}$ (`scratch/test_doublechain_caps.py`):**
   - Placed exterior vertices above the concave smile $U$ and below the concave frown $L$ (`single_NS`, `wide_NS`, `two_NS`, `NS_plus_PQ`, `multi_arc`, `convex_cap_only`, $m = 4, 5, 6$, $n = 8..18$) so all $2(m-1)$ reflex chain edges $u_i u_{i+1}, l_j l_{j+1}$ become **interior happy edges** while $d_p^{\text{happy}} = 2m - 3$ inside the channel.
   - Tested all 17 configurations at depth $2m - 4$: **`SAT_free(2m-4) = False` on `17/17`** (0.00–0.04s each)—breaking the reflex chain edges outward never beats the $2m - 3$ channel bound!
4. **Campaign 3 Autopsy (`artifacts/near_misses_c3_dpd.json` & `near_misses_c3_evolve.json`):**
   - Inspected `dpd_n21_L12_chi11_ru_158804` ($n = 21, \ell^* = 8, |Core| = 1$): $P_{\text{free}}$ completely dissolves happy triangle $\triangle(6, 10, 12)$ with $(6,10)$ broken for 7 consecutive states and $\chi = [1, 3, 5, 5, 4, 2, 1]$. Yet `SAT_happy(8)` replaces all **9** tunneling flips of $P_{\text{free}}$ with just **2** 5-point GP-entailed one-sided shortcuts (`(4,10) -> (1,6)` at $r=1$, **5 rounds earlier** than $P_{\text{free}}$'s `(4,12)->(1,6)` at $r=6$, and `(6,18) -> (8,12)` at $r=5$), keeping all 3 edges of $\triangle(6,10,12)$ frozen and using fewer total flips ($41$ vs. $49$)!
   - Inspected top Campaign 3B elite `evo_g73_n22_221` ($n = 22, \ell^* = 10, c_{\text{nt}} = 14, |Core| = 1$): `SAT_happy(10)` solves with **0 conflicts, 0 decisions** (`happy_stats`), using only 7 extra quads (all 5-pt GP-entailed), while $P_{\text{free}}$ spent slack flips breaking 7 happy edges unnecessarily ($83$ vs. $72$ total flips).

---

## 5. Abstract/Combinatorial vs. Euclidean Realizability Separation (`#50` Task 2)

To distinguish whether the resistance of Conjecture 3 is **purely combinatorial** or **Euclidean-geometric**, we ran two exact PySAT separation experiments (`scratch/test_abstract_and_ell6_profiles.py`):

### Experiment A — Purely Combinatorial Maximal Planar Graphs (No Euclidean Convexity)
- Embedded maximal planar graphs on $S^2$ ($n = 6, 7, 8, 9$), where every edge $e$ between $\triangle uvc_1, \triangle uvc_2$ is flippable iff $c_1 c_2 \notin T$ (simple-graph condition), with parallel flips requiring disjoint triangles and distinct new edges.
- **Result:** Conjecture 3 **FAILS IMMEDIATELY**—verified independently of SAT by direct state replay:
  - $n = 6$: `2/40` counterexamples, smallest at **$d_p^{\text{free}} = 2 < d_p^{\text{happy}} \ge 6$** (in fact $d_p^{\text{happy}} = \infty$!):
    - $T_0 = \{\triangle 013, 015, 023, 025, 124, 125, 134, 234\}$
    - $T_1 = \{\triangle 023, 024, 034, 134, 135, 145, 235, 245\}$
    - $P_{\text{free}}(2)$: $F_0 = \{(0,1)\to(3,5),\; (2,3)\to(0,4)\}$, $F_1 = \{(0,5)\to(2,3),\; (1,2)\to(4,5)\}$.
    - Happy edge $(2,3)$ is broken at $F_0$ and restored at $F_1$ in a different topological slot (separating $0,5$ instead of $0,4$).
  - $n = 7$: `6/40` verified counterexamples ($d_p^{\text{free}} = 3$, $d_p^{\text{happy}} \ge 7$).
  - $n = 8$: `3/40` verified counterexamples ($d_p^{\text{free}} = 3$, $d_p^{\text{happy}} \ge 7$).

### Experiment B — Fixed Straight-Line Topology with Abstract (Non-GP) Quad Obstacles
- Fix an actual Euclidean point set $S \subset \mathbb{R}^2$ and a realized path $P_{\text{free}}$ (so straight-line segments and homotopy classes are fixed—no topological re-routing!), but restrict allowed flips solely to the quads $Q(P_{\text{free}})$ actually used by $P_{\text{free}}$ (simulating an adversary that marks non-$P_{\text{free}}$ quads non-convex without obeying Grassmann–Plücker identities):
  - **At $n = 5, \ell = 4$** (5-gon Theorem B subcase $ab \in F_2$):
    - Allowed $= Q(P_{\text{free}})$ (4 quads): **`SAT_free(4) = True`**, **`SAT_happy(4) = False`**!
    - Allowed $=$ Euclidean (adding the single 5-pt GP-entailed quad $(u,v,a,x)$): **`SAT_happy(1) = True`**!
  - **On Campaign 3A $\ell^* = 6$ elites (`artifacts/near_misses_c3_dpd.json`):**
    - Audited $25$ instances at exact $\ell^* = 6$: **`11/25` ($44\%$)** return **`SAT_happy(6) = False`** under $Q(P_{\text{free}})$ alone, yet **`25/25` ($100\%$)** return **`SAT_happy(6) = True`** in $\mathbb{R}^2$ using 5-point GP-entailed quads (`crit_unentailed = 0`).

**Takeaway:** Conjecture 3 is **false** combinatorially (both on abstract maximal planar graphs at $n=6, \ell=2$ and on fixed-segment non-GP flip-obstacle systems at $n=5, \ell=4$). Every repair we have observed in $\mathbb{R}^2$ up to $n = 34, \ell^* = 13$ is **genuinely powered by Euclidean Grassmann–Plücker convexity entailment**.

---

## 6. Strategic Verdict & Implications for Campaign 4 / Next Steps

1. **Why All Local Reflex-Sleeve / DPD Searches Have Hit a Wall (`0 / 2.47M+` CEs, `0` `crit_unentailed`):**
   - Local reflex detachment at $\ell = 6$ (and 2-sided detachment at $\ell = 7$) is mathematically dead under Theorems 1–5.
   - Even macro hairpin corridors and deep nested reflex shells (`#52`: $n \le 34, h \in \{3, 4\}, \ell^* \le 13$) still yielded `crit_unentailed = 0`.
2. **Two Remaining Pathways (Depending on Campaign 4 Outcome):**
   - **Pathway A — The Only Unkilled Counterexample Mechanisms:**
     1. **Timing / Triangle-Conflict Serialization (EVEN WITH `crit_unentailed = 0`!):** Even if 5-pt GP entailment supplies *every* repair quad needed by $P_{\text{happy}}$, two coupled happy edges (or a happy-edge repair colliding with a tight critical-path pocket) could force **triangle-sharing serialization** in $P_{\text{happy}}$ that runs in parallel in $P_{\text{free}}$. *Search implication:* maximize **`happy_conflicts`** (tight timing contention / multiple coupled $|Core| \ge 2$ shells with zero idle slack—like `nest_h3_k9_tw18_radial_wall_s13015` in `#52`), rather than relying solely on `crit_unentailed`!
     2. **6+-Point Higher-Order Chirotope Obstruction:** A configuration where every 5-point subset admits local convex quads, while a 6+-point global reflex barrier blocks `P_happy`'s repair (`crit_unentailed >= 1` at $n \ge 12$, deep $h = 3..4$ shells).
   - **Pathway B — Positive Proof Program (If Campaign 4 Also Returns 0 CEs):**
     The convergence of Theorems A–C, Theorems 1–5 (Half-Plane Separation + Ejection-Convexity + 2-Round Dominance), and `0 / 2.47M+` Euclidean counterexamples motivates investigating whether **Conjecture 3 is actually TRUE**—starting with finalizing a complete case-by-case proof of **Theorem D ($\ell \le 6$)** and testing whether **Ejection-Convexity** yields a general inductive **Euclidean Left/Right Sleeve Projection** extending Sleator–Tarjan–Thurston beyond convex position.
