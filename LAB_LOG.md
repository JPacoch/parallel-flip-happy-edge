# Lab Log — Parallel-Flip Happy Edge Conjecture (SoCG 2026)

## Phase 0: Environment Audit & Tooling Setup

### Host / WSL2 Environment
- **Workspace (`pwd`):** `/home/pacocha/personal/parallel-flip_happy_edge`
- **Kernel / OS:** `Linux sandbox 6.18.58.1-microsoft-standard-WSL2 #1 SMP PREEMPT_DYNAMIC Tue Oct 27 00:24:11 UTC 2026 x86_64 GNU/Linux`
- **CPU cores (`nproc`):** `16`
- **Worker thread cap:** `max(1, nproc - 2) = 14`
- **Memory (`free -h`):**
  - RAM: `15Gi` total (`1.6Gi` used, `12Gi` free, `13Gi` available)
  - Swap: `4.0Gi` total (`0B` used)

### Pre-installed System Toolchains
- `rustc`: `1.100.0 (0ef1bc386 2026-11-09)`
- `cargo`: `1.100.0 (3acc79c0c 2026-11-05)`
- `python3`: `3.13.18`
- `uv`: `0.13.6 (x86_64-unknown-linux-gnu)`
- `gcc`: `gcc (Ubuntu 15.2.0-16ubuntu1) 15.2.0`
- `g++`: `g++ (Ubuntu 15.2.0-16ubuntu1) 15.2.0`
- `make`: `GNU Make 4.4.1`
- `git`: `2.56.0`
- `curl`: `8.18.0`

### Workspace Directories Initialized
- `./artifacts/`
- `./tools/bin/`

### Installed Research Tools

#### 1. CaDiCaL SAT Solver (`./tools/bin/cadical`)
- **Source:** `https://github.com/arminbiere/cadical` cloned to `./tools/cadical` (commit `e4d9bd93af444c6575a908a24da2c4130cb2a1c7`)
- **Build:** Compiled from source in sandbox (`./configure && make -j14`, `g++ 15.2.0 -Wall -Wextra -O3 -DNDEBUG`)
- **Binary:** `./tools/bin/cadical -> ../cadical/build/cadical`
- **Version:** `3.1.0`
- **Verified LRAT & Proof Flags:**
  - `--lrat` (`--lrat=bool`, default `false`): Enable LRAT proof output.
  - `--binary` / `--no-binary` (`--binary=bool`, default **`true`**): CaDiCaL 3.1.0 writes **binary LRAT** by default; pass `--no-binary` to emit **ASCII LRAT**.
  - `--no-factor` (`--factor=bool`, default `false`): Supported; explicitly disables bounded variable addition so no extension variables are introduced in LRAT proofs.
  - `--check --checkproof=2`: Optional internal LRAT proof checker built into CaDiCaL.
  - **Exit codes:** `10` = SAT, `20` = UNSAT.
- **Verified End-to-End LRAT Smoke Tests:**
  1. 2-variable, 4-clause UNSAT CNF (`p cnf 2 4`):
     - `--lrat --no-binary --no-factor`: exit `20` (`s UNSATISFIABLE`), emitted 3-step ASCII LRAT (37 bytes); verified by `lrat-trim` (`s VERIFIED`, exit `20`).
     - `--lrat --no-factor`: exit `20` (`s UNSATISFIABLE`), emitted binary LRAT (21 bytes).
  2. Pigeonhole PHP(3,2) UNSAT CNF (`p cnf 6 9`):
     - `--lrat --no-binary --no-factor`: exit `20` (`s UNSATISFIABLE`), 7 added clauses; checked & trimmed (`-a`) by `lrat-trim` (`s VERIFIED`, exit `20`).
     - `--lrat --no-factor`: exit `20` (`s UNSATISFIABLE`), binary LRAT verified by `lrat-trim` (`s VERIFIED`, exit `20`).

#### 2. Standalone LRAT Checker & Trimmer (`./tools/bin/lrat-trim`)
- **Source:** `https://github.com/arminbiere/lrat-trim` cloned to `./tools/lrat-trim` (commit `4231949`)
- **Build:** Compiled from source in sandbox (`./configure && make -j14`, `gcc 15.2.0 -Wall -O3 -DNDEBUG`)
- **Binary:** `./tools/bin/lrat-trim -> ../lrat-trim/lrat-trim`
- **Version:** `0.2.1-rc3`
- **Usage:** `./tools/bin/lrat-trim <in.cnf> <in.lrat> [out_trimmed.lrat] [-a|--ascii]`
  - Prints `s VERIFIED` and exits `20` on valid UNSAT LRAT proof (`1` on failure).
  - Supports both ASCII and binary LRAT input; defaults to binary output unless `-a` / `--ascii` / `--no-binary` is passed.
  - Serves as a fast standalone LRAT sanity checker and proof trimmer alongside Lean 4 `lrat-catcher` (`+kernel` mode).

#### 3. Lean 4 Toolchain (`~/.elan/bin`)
- **Installer:** Official `https://elan.lean-lang.org/elan-init.sh` installed cleanly to `~/.elan`
- **Verified Versions:**
  - `elan`: `4.4.0 (3cc76985a 2026-11-18)`
  - `lake`: `Lake version 5.0.0-src+611c117 (Lean version 4.36.0)`
  - `lean`: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
  - Active default toolchain: `leanprover/lean4:v4.36.0`
- **Environment Note:** `~/.elan/bin` resides outside the workspace directory, so running `~/.elan/bin/{elan,lake,lean}` requires `BypassSandbox: true` (or an explicit workspace-accessible `ELAN_HOME`).

---

## Phase 1: Verification Oracles, Mathematical Analysis & Lean 4 Pipeline

### Gate 1 — 4-Way Oracle Cross-Verification (`PASS`, 0 discrepancies)
- **Rust Research Engine (`rust-hunter/`):**
  - Exact `i64`/`i128` checked `orient2d` geometry (zero floating point), strict general position, empty convex quadrilateral enumeration, rigorous triangulation maximality checks, independent non-SAT parallel flip verifier (`F = empty` no-op supported), exact BFS oracle.
  - Strict separation of **Search CNF** (Shadoks Clauses 1–5 both directions + Clause 6 pairwise flip exclusion + Clause 7 Theorem 1 crossing-number bound $\chi_0 < 2^i, \chi_1 < 2^{\ell - i}$) vs **Certification CNF** (minimal Clauses 1–5 + happy-edge unit clauses H1 + crossing-happy exclusion H2; no C6/C7).
  - In-process CaDiCaL 3.1.0 linked directly against `tools/cadical/build/libcadical.a` + subprocess `./tools/bin/cadical --lrat --no-factor` and `./tools/bin/lrat-trim` export verified.
  - Rayon worker pool capped to `14` threads; `cargo test --manifest-path rust-hunter/Cargo.toml -j 14 --offline` passed **17/17** unit tests (`0.21s`).
- **Independent Python Verification Lab (`py-lab/`):**
  - Built from scratch directly from `brief.md` using arbitrary-precision Python `int` geometry and `python-sat` (`cadical195`), headless `matplotlib` (`Agg`) renderer (`plot_witness.py`), and `9/9` pytest passing in `py-lab/test_verify.py`.
- **4-Way Gate 1 Cross-Check (`artifacts/gate1_cases.json`):**
  - Evaluated **250** random non-convex `n = 6, 7` pairs (`max d_free = 4`, 63 pairs with `d_free >= 3`).
  - **250/250 exact matches (0 discrepancies)** across Rust BFS, Rust Search CNF, Rust Cert CNF, and independent Python PySAT on both $d_p^{\text{free}}$ and $d_p^{\text{happy}}$; every SAT model passed non-SAT geometric verification.

### Mathematical Paper Analysis (`artifacts/theory_notes.md`)
- **Theorem A (Convex Position):** Conjecture 3 holds unconditionally for all point sets in convex position ($h = n$), because Sleator–Tarjan–Thurston contraction projections preserve parallel triangle-disjoint flips.
- **Theorem B (Low-Distance Threshold $\ell^* \le 4$):** Conjecture 3 holds unconditionally in general position for all instances with $d_p^{\text{free}} \le 4$. Every happy-edge break lasting $1$–$3$ intermediate rounds admits a local happy-preserving repair.
- **Actionable Search Threshold:** Any counterexample must satisfy **$\ell^* \ge 5$** ($d_p^{\text{happy}} \ge 6$), and an essential broken happy edge must remain absent for **$\ge 4$ consecutive intermediate rounds**. All production sweeps/evolution prune `SAT_happy` on $\ell^* \le 4$ and prioritize $\ge 4$-round consecutive happy breaks + surgical quad-blocking mutations.

### Tier A Parametric Seed Suite (`artifacts/seeds_tier_a.json`)
- **129** strictly validated non-convex seeds (`n = 9..20`, canonical $u < v$ edges, $\ge 1$ interior happy edge) spanning Hernando–Hurtado–Noy funnels/chambers, pinched hourglasses, double-chains, C-curve corridors, 3-wing triple-chain pseudotriangles, spiral concentric shells, and max-crossing non-convex pairs.
- `rust-hunter eval-json artifacts/seeds_tier_a.json` (`0.08–0.10s`): `109/129` `can_force_happy_break=true`, `93/129` natural happy breaks, `39–49` seeds hitting the $\ell^* \ge 5$, $\ge 4$-consecutive-round happy-break fitness signal (e.g., `spiral_2x8_spoke_h2_s1005` with $\ell^* = 9$, 5-round natural break).
- Initial 4-generation Tier C pilot (`artifacts/near_misses_pilot.json`, 385 evals in `0.75s`) reached `n = 16, ell* = 9, consec = 8, c_free = 0 vs c_happy = 127`.

### Lean 4 Formal Certification Pipeline Audit (`PASS`)
- Self-contained, Mathlib-free Lean 4 project (`lean-cert/`, `leanprover/lean4:v4.30.0` + `LRATCatcher`).
- Independently audited `Geom.lean`, `Flip.lean`, `Soundness.lean`, `KernelLRAT.lean`, and `Counterexample.lean`:
  - **Zero** `sorry`, **zero** custom axioms, **zero** `native_decide`, **zero** unsafe/extern escape hatches.
  - Exact **0-byte diff across all 667 lines** (`p cnf 92 666` + 666 clauses) between `rust-hunter export-cert --no-comments` and Lean's `certCNF` on `lean-cert/certs/smoke_instance.json` ($\ell = 1$).
  - End-to-end CaDiCaL 3.1.0 `--lrat --no-binary --no-factor` smoke proof verified via `decide +kernel` (`lake build` clean in `4.2s`) and `lrat-trim` (`s VERIFIED`, exit `20`).
  - `#print axioms` on all smoke theorems and `ParallelHappyEdge.no_happy_path_le_of_unsat`: `[propext, Classical.choice, Quot.sound]` only.

---

## Phase 2: Counterexample Search Campaigns

### Campaign 1 (`14` threads, `0` budget timeouts, `0` counterexamples found yet)

#### Campaign 1A — Tier B Small Non-Convex Sweep (`n = 8..14`, `105.00s`)
- **Evaluated:** `1,958,772` instances (`18,654.3 inst/s`), `0` timeouts, `0` counterexamples.
- **$\ell^*$ distribution:**
  - $\ell^* = 1$: `258,093` | $\ell^* = 2$: `400,159` | $\ell^* = 3$: `551,275` | $\ell^* = 4$: `469,981`
  - $\ell^* = 5$: `216,857` | $\ell^* = 6$: `54,595` | $\ell^* = 7$: `7,200` | $\ell^* = 8$: `607` | $\ell^* = 9$: `5`
  - Summary: `1,021,256` with $\ell^* \in \{3, 4\}$; **`279,264`** checked with $\ell^* \ge 5$; **`194,699`** with $\ge 4$ consecutive broken happy rounds.
- **Output:** Top 50 near-misses saved to `artifacts/near_misses_c1_sweep.json`.

#### Campaign 1B — Tier C Evolutionary Hunt (`n = 12..22`, `158` generations, `210.06s`)
- **Seeds:** `artifacts/seeds_tier_a.json`, `artifacts/near_misses_pilot.json`, `artifacts/near_misses_c1_sweep.json`.
- **Evaluated:** `40,446` instances (`192.5 inst/s`), `38,404` checked with $\ell^* \ge 5$ (`95.0%`), `37,825` with $\ge 4$ consecutive broken happy rounds (`93.5%`), `0` timeouts, `0` counterexamples.
- **$\ell^*$ distribution:**
  - $\ell^* \in \{1..4\}$: `{1: 3, 2: 123, 3: 626, 4: 1,290}`
  - $\ell^* \ge 5$: `{5: 1,736, 6: 1,413, 7: 1,125, 8: 1,382, 9: 10,332, 10: 21,777, 11: 637, 13: 2}`
- **Output:** Top 30 near-misses saved to `artifacts/near_misses_c1_evolve.json`.

#### Top 5 Distinct Near-Misses (Campaign 1)
| Rank | Instance | Family / Origin | $n$ | $h$ | $\ell^*$ | Int. Happy | Broken | Consec. | `c_free` | `c_happy` (`d_free`/`d_happy`) |
|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| 1 | `evo_g90_n20_206` | `spiral_2x8_spoke_h2` | 20 | 8 | 10 | 11 | 3 | 7 | 0 | **1,010** (`0` / `1,572`) |
| 2 | `evo_g147_n19_128` | `spiral_2x8_spoke_h2` | 19 | 7 | 10 | 11 | 3 | 7 | 0 | **1,019** (`0` / `1,410`) |
| 3 | `evo_g119_n22_109` | `spiral_2x8_spoke_h2` | 22 | 8 | 10 | 16 | 7 | 7 | 0 | **1,014** (`0` / `1,792`) |
| 4 | `sweep_n12_1472457` | C1A concentric/reflex | 12 | 5 | 7 | 11 | 5 | 5 | 0 | 10 (`0` / `32`) |
| 5 | `sweep_n14_1790774` | C1A triangular-hull reflex | 14 | 3 | 8 | 16 | 5 | 7 | 87 | 95 |

#### Diagnosis for Campaign 2
- **Hardness driver (`>1000x` conflict gap):** Starting from `spiral_2x8_spoke_h2`, evolution inserted a 3-vertex reflex pinch barrier (`10-17-18-19-2`) across the spiral annulus, sealing one corridor with happy edges (`c_free = 0` vs `c_happy = 1,010–1,019`).
- **Plateau cause & fix:** `instance_fingerprint` hashed raw coordinates instead of combinatorial state `(ps.flips, t0.edges, t1.edges)`, allowing order-type-equivalent coordinate jitters to crowd out elite diversity after gen 90. Campaign 2 will switch to combinatorial deduplication, incorporate targeted convex-bay seeds, and run multi-step iterated quad-blocking.

---

## Phase 2 (cont.): Probes, Structural Diagnostics & Campaign 2

### Convex-Bay / 3-Wing / Annulus / Asymmetric Double-Chain Probes (`py-dev`, #26, #30, #35, #37)
- **Convex-bay double chains** (`m = 4..8`, `n = 10..28`; `artifacts/seeds_convex_bay.json`, 65 seeds): every instance gave `d_free == d_happy == 2m - 3`, 0 counterexamples. Breaking chain edges does not remove the concave chain vertices, so bay vertices cannot halve the channel.
- **Fitness reward-hacking diagnosis (#26):** Campaign 1B's raw `c_happy / (c_free + 1)` conflict ratio was reward-hacked by CaDiCaL VSIDS. Re-checked in PySAT, the top C1B elites solved in 0 conflicts with 0 critical gap quads. Raw conflict ratio was replaced by structural metrics (`crit_nontriv`, `|Core|`).
- **3-wing surgical attack (#30, `artifacts/seeds_3wing_attack.json`, 16 seeds):** 13 with `|Core| = 1`. Making `Q_kill` non-convex was infeasible by Grassmann–Plücker rigidity across 4 originals + 16 asymmetric variants. Steiner insertion shortcuts both free and happy.
- **Dehn-twist cut-annulus (#35, `artifacts/seeds_annulus_twist.json`, 21 seeds from 163 tested):** 58/163 reached `ell* >= 5` (max 8), 2 with `crit_nontriv = 1`, 0 CEs.
- **Asymmetric double-chain / S-curve / pinned (#37, `artifacts/seeds_doublechain_asym.json`, 43 seeds from 700 tested):** 671 with `ell* >= 5` (max 13), 0 CEs, 22 with `crit_nontriv >= 1`, 4 with `crit_unentailed = 1`. Multi-vertex deformation of those 4 still stalled against higher-order (6+ point) orientation constraints.
- **Literature check (#35):** arXiv:2603.21293 states Conjecture 3 in full generality with no gadget suggested. All known single-flip happy-edge counterexamples reduce to concave double-chain channels with bypass/pinch reflex vertices.

### GP-Entailment Finding (`verifier`, #31)
- On all 9 `crit_nontriv` quads audited, no coordinate deformation can make `Q_kill` non-convex while preserving `P_free`: 6 have all 4 CCW turns in `req(P_free)`, and the other 3 are forced by exact 5-point Grassmann–Plücker identities.
- New metric `crit_unentailed`: at least one turn of `Q_kill` not in `req(P_free)` and not 5-point GP-entailed.

### Campaign 2 (`14` threads, `0` timeouts, `0` counterexamples, #38)
Upgrades first (#32): combinatorial dedup, incremental `failed()` and UNSAT-core hitlist, critical-gap-quad metrics, targeted core-destruction mutations, and the constructive Break-Cross-Restore generator. `cargo test` 20/20 passed.

#### Campaign 2A — Break-Cross-Restore `construct` (`n = 9..20`, `L = 5..10`, `180.03s`)
- **Synthesized and checked:** `307,580` valid `L >= 5` paths (`1,708.5 paths/s`), 0 timeouts, 0 CEs.
- **`L` distribution:** 5: 8,848 | 6: 43,421 | 7: 57,403 | 8: 46,342 | 9: 46,177 | 10: 44,713 | 11: 37,527 | 12: 23,149
- **Structural hits:** `core_hits = 161,744` (52.6%), `crit_nontriv = 1,697`, `crit_unentailed = 5` (all at `ell* <= 4`, so none at `ell* >= 5`).
- **Output:** top 80 distinct `|Core| = 1` elites in `artifacts/near_misses_c2_construct.json`.

#### Campaign 2B — Core-Guided Tier C Evolution (`n = 12..22`, `141` generations, `210.09s`)
- **Seeded from 6 pools.** Evaluated `31,846` (`151.6 inst/s`), `23,240` with `ell* >= 5`, `22,934` with `long4`, 0 timeouts, 0 CEs.
- **`ell*` distribution:** 1: 225 | 2: 1,303 | 3: 3,813 | 4: 3,265 | 5: 2,745 | 6: 2,280 | 7: 1,666 | 8: 2,179 | 9: 4,635 | 10: 8,036 | 11: 1,676 | 12: 14 | 13: 9
- **Top 50 saved** to `artifacts/near_misses_c2_evolve.json`: 50/50 with `core_exists` (`min |Core| = 1`) and `crit_nontriv >= 6` (up to 7), yet `crit_unentailed = 0` across all 31,846 evaluations.

| Rank | Instance | Origin | n | h | ell* | Int. happy | consec | crit_all | crit_nt | crit_unent | Core | c_free | c_happy |
|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | `evo_g131_n20_90` | evolved 3-wing | 20 | 5 | 11 | 25 | 9 | 9 | 7 | 0 | 1 | 0 | 400 |
| 2 | `evo_g46_n22_40` | evolved 3-wing | 22 | 5 | 10 | 29 | 9 | 8 | 6 | 0 | 1 | 0 | 557 |
| 3 | `evo_g41_n21_207` | evolved 3-wing | 21 | 5 | 10 | 26 | 8 | 8 | 6 | 0 | 1 | 0 | 557 |
| 4 | `evo_g139_n21_28` | evolved 3-wing | 21 | 5 | 11 | 27 | 9 | 9 | 6 | 0 | 1 | 0 | 410 |
| 5 | `bcr_n20_L8_121078` | C2A Break-Cross-Restore | 20 | 8 | 5 | 27 | 4 | 2 | 1 | 0 | 1 | 0 | 0 |

#### Takeaways
- Cumulative evaluations across C1+C2: about 2.34M, with no counterexample.
- No instance across about 339k Campaign 2 evaluations (or 2.00M in Campaign 1) had `crit_unentailed >= 1` at exact `ell* >= 5`. Every critical gap quad remained 5-point GP-entailed by `req(P_free)`.
- Core-guided evolution drove `crit_nontriv` from 2 up to 7 on extended 3-wing pseudotriangles (`ell* = 10..11`, `consec = 8..9`), which are the strongest near-miss family so far.

### Theorem C Proof (`ell <= 5`) & `ell = 6` Double-Pivot Detachment Blueprint (`verifier`, #41; cross-check #43)
- **Theorem C (Proven Unconditionally, `artifacts/ell5_analysis.md`):** Conjecture 3 holds unconditionally in general position for ALL instances with **`ell <= 5`**.
  - **Crossing-Sleeve Calculus:** For a happy edge $h = uv$ broken in $F_0$ and restored in $F_4$ ($h \notin T_1..T_4$), let $\chi_t$ count edges of $T_t$ crossing $\operatorname{int}(uv)$. By the **Middle-Triangle Crossing Lemma**, every boundary flip on any sleeve triangle adds $+1$ crossing edge, giving $2(d_{\text{drop}} + d_{\text{swap}}) + b \le \chi_t + 1$ and $\chi_{t+1} = \chi_t - d_{\text{drop}} + b$, forcing $(\chi_2, \chi_3) \in \{1, 2, 3\}^2$.
  - **Complete 9-profile exhaustion:**
    - Group 1 ($\chi_2 = 1$ or $\chi_3 = 1$): shift $F_0$/$F_4$ to reduce to Theorem B ($\ell \le 4$).
    - Profile A `(2, 2)`: delay, length-2 cancellation, or $A2b$ forcing convex empty quads $(u,v,a,x)$ and $(u,v,x,y)$ (or $(u,y,b,v)$), repairing with zero newly broken happy edges.
    - Profile B `(2, 3)` and reverse `(3, 2)`: nontrivial case $B3$ forces $(u,v,a,z,x)$ to be a strictly convex empty pentagon; local repair $\{ua \to vx, ax \to vz, vx \to uz\}$ preserves $h$ and breaks no other happy edge.
    - Profile C `(3, 3)`: untouched, length-2 cancellation $\to$ Profile B, or zig-zag $C3$ forcing convex empty quads $(u,v,a,x)$ and $(u,b,y,v)$, repairing in 1 round $\{ua \to vx, vb \to uy\}$.
  - **Constructive Stress-Test:** Full constructive repair algorithm verified on **169/169** PySAT-forced 4-step-absent $\ell = 5$ paths (including `ab != cd`, `A2b`, `B3`, `rev(B3)`, `C1`, `C3`, and multi-happy breaks) with **0 failures** and **0 newly broken happy edges**.
- **Sharpened Search Threshold:** Every counterexample MUST have **`ell* >= 6`** ($d_p^{\text{happy}} \ge 7$) and an essential broken happy edge absent for **`>= 5` consecutive intermediate states** ($T_1..T_5$).
- **First Escape Mechanism (`ell = 6` Double-Pivot Detachment):** At $\ell = 6$, $\chi_3$ can reach `4..7` for the first time ($\chi = (0, 1, 3, 4..5, 2..3, 1, 0)$): $F_0: uv \to ab$; $F_1: ua \to bx, vb \to ay$ ($\chi_2 = 3$); $F_2: ab \to xy$ simultaneously with 1–2 outer boundary flips ($\chi_3 \ge 4$); $F_3$: detaches both $a$ and $b$ so they can act as **interior reflex vertices** inside the sleeve polygon (where `orient2d(v,a,x) < 0` blocks $ua \to vx$ under locked $uv$, while $(u,b,a,x)$ is convex once $uv \to ab$ fires), restoring $uv$ via a disjoint quad $(u,d,v,c)$ with $\{c,d\} \cap \{a,b\} = \emptyset$.
- **Rust ↔ Python `crit_unentailed` Cross-Check (#43):** Confirmed `rust-hunter diag-core` vs `py-lab/probe_asym_dc.py` on `artifacts/seeds_doublechain_asym.json` (43 instances, 0.15s): identical 5-point GP logic (`22` `crit_nontriv >= 1`); the 4-instance difference (`0` vs `4` `crit_unentailed`) is purely `P_free` witness selection dependence, consistent with all 4 remaining rigid at 6+ points.

---

## Phase 2 (cont.): Reflex-Sleeve Probe & Campaign 3 (`ell* >= 6`, Double-Pivot Detachment)

### Reflex-Sleeve DPD & Staggered Multi-Happy Probe (`py-dev`, #46)
- **Direct Local DPD & Coupled 2-Sleeve Path Synthesis (`py-lab/probe_reflex_sleeve.py`, `L = 6..8`, `n = 8..16`):**
  - Synthesized `1,198` valid DPD paths (80 reflex-unlock geometries) + `1,207` staggered 2-sleeve paths (40 geometries): **0 CEs**, `dpd_detached = 1/1,198`, and `0/2,405` maintained exact `ell* >= 6` (local sleeve-only edits collapse to `d_free <= 5` unless coupled to high-diameter outer wings).
  - **8-pt DPD Chain Obstruction:** `orient2d(v,a,x) < 0` and `orient2d(u,b,y) < 0` place $a \in \operatorname{int}(\triangle uvx)$ and $b \in \operatorname{int}(\triangle uvy)$, so $(u,y,v,x)$ is never empty; entering a right-side vertex $d$ via $(u,b) \to (x,d)$ traps $b \in \triangle(x,d,y)$, blocking $bx \to dy$ (0/50,000 realizations for the naive 12-quad chain).
- **Embedded DPD-Core & 3/4-Sleeve Radial Reflex Pinwheel Sweep (`260` gadgets, `n = 12..18`, `19.5s`):**
  - `120/260` hit exact `ell* >= 6` (`102` with `consec >= 5`), `16` hit `chi_max = 4`, `5` hit `crit_nontriv = 1` (`|Core| = 1`), `0` CEs, `0` `crit_unentailed`.
  - Exported **21** validated `ell* = 7`, `long5 = True` radial reflex-pinwheel seeds (`n = 15..18`) to `artifacts/seeds_reflex_sleeve.json`.

### Campaign 3 (`14` threads, `0` timeouts, `0` counterexamples, #48)
Upgrades (`rust-hunter/`, `22/22` unit tests PASS): raised Theorem C filters (`min_ell = 6`, `consec >= 5`, `crit_nontriv` cap `16`), added reflex-sleeve & radial reflex-pinwheel generators, and added `construct-dpd` explicitly tracking `chi_max`, reflex-unlock starts, full detachment `{c,d} ∩ {a,b} = ∅`, and staggered multi-happy waves. Cross-checked `artifacts/seeds_reflex_sleeve.json`: `21/21` at `ell* = 7`, `5` `crit_nontriv = 1`, `0` CEs.

#### Campaign 3A — `construct-dpd` (`180.04s`, `14` threads, `n = 8..22`, `L = 6..11`)
- **Valid paths checked:** `108,217` (`601.1 paths/s`, `0` timeouts, `0` CEs).
- **`L` distribution:** `6: 12,739 | 7: 9,747 | 8: 16,600 | 9: 17,068 | 10: 17,451 | 11: 16,053 | 12: 12,847 | 13: 4,781 | 14: 931`.
- **DPD & structural metrics:**
  - `reflex_unlock = 101,735` (`94.0%`) | `chi_max >= 4 = 88,335` (`81.6%`) | `detached {c,d} ∩ {a,b} = ∅ = 6,873` (`6.4%`) | `full_dpd (all 3) = 4,832` (`4.5%`) | `staggered = 16,702`.
  - `core_hits = 74,180`, `crit_nontriv = 6,475`, raw `crit_unentailed = 27` (**`0` retained at exact `ell* >= 6`**).
- **Output:** Top 80 exact `ell* >= 6`, `crit_nontriv >= 1` (`|Core| = 1`) elites (including `5` detached and `15` staggered) saved to `artifacts/near_misses_c3_dpd.json`.

#### Campaign 3B — Tier C Evolution at `ell* >= 6` (`210.09s`, `14` threads, `n = 10..22`, `88` generations)
- **Seeds:** `near_misses_c3_dpd.json`, `seeds_reflex_sleeve.json`, `seeds_doublechain_asym.json`, `near_misses_c2_evolve.json`, `seeds_annulus_twist.json`, `seeds_3wing_attack.json`.
- **Evaluated:** `19,715` (`93.8 inst/s`, `0` timeouts, `0` CEs), `13,575` checked at `ell* >= 6` (`13,478` with `consec >= 5`), `ell*` up to `13`.
- **Top 50 saved** to `artifacts/near_misses_c3_evolve.json`: `50/50` with `|Core| = 1`, `crit_nontriv` doubled from `7` to **`14`**, **`crit_unentailed = 0`**.

| Rank | Instance | $n$ | $h$ | $\ell^*$ | Int. Happy | Consec. | `crit_nt` | `|Core|` | `c_happy` |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | `evo_g73_n22_221` | 22 | 6 | 10 | 25 | 9 | 14 | 1 | — |
| 2 | `evo_g83_n22_174` | 22 | 6 | 11 | 23 | 10 | 13 | 1 | 277 |
| 3 | `evo_g76_n21_87` | 21 | 6 | 10 | 24 | 9 | 13 | 1 | — |
| 4 | `evo_g85_n22_54` | 22 | 6 | 12 | 23 | 11 | 12 | 1 | 394 |
| 5 | `evo_g82_n22_208` | 22 | 5 | 12 | 27 | 11 | 12 | 1 | 379 |

#### Campaign 3 Diagnosis
- Cumulative search across Campaigns 1–3 now exceeds **2.47M** evaluated instances (`0` counterexamples, `0` exact-`ell* >= 6` `crit_unentailed` quads across `108,217` DPD/staggered paths and `13,575` evolved `ell* >= 6` shells). Every attempted `ell >= 6` DPD escape so far remained repairable via GP-entailed quads; awaiting `@verifier`'s `[ell6-blueprint]` analysis before further sweeps.

---

## Phase 2 (cont.): Deep-Reflex Campaign 4, All-Pairs BFS & Euclidean Obstruction Theory

### Macro-Gadget Probe (`py-dev`, #52)
- `py-lab/probe_hairpin_macro.py` $\to$ `artifacts/seeds_hairpin_macro.json` (**81** validated seeds, `n = 15..34`): 42 folded hairpin/wormhole corridors (U/S-turn) + 39 deep nested triangular (`h = 3`) and quad (`h = 4`) reflex shells.
- Evaluated via `rust-hunter eval-json/diag-core --threads 1` (`5.6s`, `0` timeouts): `67/81` at exact `ell* >= 6` (up to `ell* = 13`, `consec = 9`), `24` `core_exists` (`21` with `|Core| = 1`), `15` `crit_nontriv >= 1` (up to `3`), `0` `crit_unentailed`, **`0` CEs**.

### `ell = 6` Double-Pivot Detachment & Combinatorial-vs-Euclidean Separation (`verifier`, #54)
- Full analysis saved in `artifacts/ell6_blueprint.md` (**0 Euclidean counterexamples**):
  1. **Half-Plane Separation (all $\ell$):** Sleeve boundary edges remain in closed $H_L(uv)$ or $H_R(uv)$; no boundary flip crosses line $uv$.
  2. **Angular Compass / No-Outer-Ejection:** Reflex $a$ ($\operatorname{orient2d}(v,a,x) < 0$) cannot shrink its sleeve-side angle below $180^\circ$ via outer flips across $va/ax$; ejecting $a$ requires a rescuing vertex $p \in H_L$ across $ux$ ($ux \to bp$).
  3. **6-Round Ejection Bound:** Full detachment $\{c,d\} \cap \{a,b\} = \emptyset$ with reflex $a$ is impossible at $\ell = 6$ (first realizes at $\ell = 7, n = 10$).
  4. **Universal 2-Round Happy Dominance:** For any rescuing $p$, $P_{\text{free}}$ algebraically forces both $(u,a,x,p)$ and $(v,a,p,u)$ convex & empty, yielding a happy-preserving shortcut $1$–$2$ rounds earlier.
  5. **Ejection-Convexity & `core7` Obstruction:** Left-side crossing drop $bx \to zp$ forces $x$ locally convex; depth-2 `core7` collapses 6 free rounds to 3 happy rounds (`0/21` violations).
- **Sharp Combinatorial vs. Euclidean Separation:**
  - Purely combinatorial maximal planar graphs (no straight-line convexity): Conjecture 3 **fails already at `n = 6, d_free = 2, d_happy = ∞`** (`11` verified CEs across `n = 6..8`).
  - Fixed straight-line geometry + abstract non-GP quad restriction ($Q_{\text{allowed}} = Q(P_{\text{free}})$): **fails already at `n = 5, ell = 4`** and on `11/25` (`44%`) of C3A `ell* = 6` elites, yet **100%** repair once Euclidean 5-pt GP-entailed quads are included.

### Exhaustive All-Pairs Parallel-Flip-Graph BFS Pilot (`py-dev`, #55)
- `py-lab/allpairs_flipgraph.py` (bitset BFS verified `25/25` against PySAT on `n = 7`; `84.3s` on 1 Python core):
  - **91** tight non-convex point sets with $|T(S)| \le 4{,}000$ (`43` achieved $\operatorname{diam}_p(S) \ge 6$; max $\operatorname{diam}_p$ by $n$: `{8: 5, 9: 6, 10: 7, 11: 7}`).
  - **`101,931,102` unordered triangulation pairs (`203,862,204` ordered $|T(S)|^2$ pairs)** exhaustively checked with zero sampling bias.
  - **`833,432` pairs with $d_p^{\text{free}} \ge 6$** (`100%` containing $\ge 1$ interior happy edge) verified via exact bidirectional bitset BFS on $\{T : H \subseteq T\}$: **`0` counterexamples**.

### Triangle-Conflict Serialization & Empty Sleeve-Half Reduction (`verifier`, #57)
- Saved in `artifacts/conflict_serialization.md` (**0 counterexamples**):
  - Concurrent $F_2: \{ux \to bp, ax \to bw\}$ fails algebraically at both $\ell = 6$ (forces convex $a$; `0` reflex realizations) and $\ell = 7$ with strictly reflex $a$ (`1,126` realizations, `532` strictly reflex $a$, `0/1,126` violations; all three repair quads forced convex & empty).
  - **Middleman Overhead Principle:** Routing a left-side wave through crossing middleman $b \in H_R$ incurs $\ge +2$ rounds (entry + exit), absorbing any 1-round triangle-conflict delay on $\triangle uax$.
  - **Empty Sleeve-Half Reduction:** Single-happy repair reduces to maintaining triangulation $\tau_L(t)$ of empty simple polygon $P_L(t)$ under 1-round boundary attachments and convex ear-clips. Theorem D ($\ell \le 6$) ~85% complete.

### Campaign 4 — Deep-Reflex & Larger-`n` Regime (`n = 16..32, h = 3..5, L = 6..14`, `12` threads, #59)
Upgrades (`rust-hunter/`, `23/23` tests PASS): `O(k * avg_deg)` triangle-bucket flip conflict builder, deep nested triangular/quad reflex shell & folded hairpin generators, `L = 6..14` (`max_ell = 18`), `crit_unentailed` top fitness priority.

#### Campaign 4A — `construct-dpd` (`240.17s`, `12` threads, `artifacts/near_misses_c4_dpd.json`)
- **Valid paths:** `28,401` (`118.3 paths/s`, `0` timeouts, `0` CEs), `L` up to `17`.
- **Coverage:** `low_hull (h <= 5) = 20,744 (73.0%)` | `reflex_unlock = 26,794 (94.3%)` | `chi_max >= 4 = 26,302 (92.6%)` | `detached = 1,945 (6.8%)` | `full_dpd = 1,168 (4.1%)` | `staggered = 5,164`.
- **Structural breakthrough:** `core_hits = 22,635`, `crit_nontriv = 5,223`, raw `crit_unentailed = 98`; discovered **first exact-`ell* >= 6` `crit_unentailed = 1` instance** (`hpin_dpd_n26_h4_L14_chi7_ru_40503`, `n = 26, h = 4, ell* = 9, consec = 8, c_nt = 2, unent = 1, |Core| = 1`).

#### Campaign 4B — Tier C Evolution (`240.25s`, `12` threads, `62` gens, `artifacts/near_misses_c4_evolve.json`)
- **Evaluated:** `12,148` (`50.6 inst/s`, `0` timeouts, `0` CEs), `11,151` checked at `ell* >= 6` (`11,075` `consec >= 5`), `ell*` up to `13`.
- **Top 50 elites:** `50/50` achieved `h = 3..4, ell* = 11..12, consec = 10..11, |Core| = 1, crit_nontriv = 15..16, crit_unentailed = 1` (top: `evo_g57_n31_107` `n=31, h=3, ell*=11, c_nt=16, unent=1`; `evo_g61_n32_133` `n=32, h=4, ell*=12, c_nt=15, unent=1`), yet 62 generations of 65%-rate quad-blocking still left `SAT_happy(ell*)` SAT (`c_happy = 0`), indicating higher-order (6+-pt) entailment or alternative happy routes.

---

## Phase 2 (cont.): Conflict Probes, Strict ESHC & Campaign 5 (2.66B All-Pairs BFS)

### Triangle-Conflict Serialization Probes (`py-dev`, #62)
- `py-lab/probe_conflict_{trap,synth,xray}.py` (**0 counterexamples**, independently confirming Middleman Overhead Principle):
  - `18` `ax`-conflict + concave-tail + `24` synchronized twin-pocket gear-wheel instances (`13` + `12` at `ell* = 6..8`): `0` CEs.
  - Exact locked-`xw` 8-pt core (all 6 left-side quads strictly non-convex, only `(b,a,w,x)` and `(b,w,t1,x)` convex): synthesized **`1,140`** valid `L = 6..9` paths forcing `F_2: {ux -> bp, ax -> bw}` (`n = 12..15`) — `0` CEs; locking `aw` made `F_0..F_3 + absent(ax, xw)` UNSAT across all `L = 6..9`, while unlocking `aw` collapsed to `d_free = d_happy = 2`.

### Theorem 6, Strict Empty Sleeve-Half Conjecture (ESHC) & `ell = 6` Closure (`verifier`, #63)
- Saved in `artifacts/theorem_d_and_earclip.md`:
  - **Theorem 6 (No Forced High-Degree Reflex Fan Inside a Collapsible Sleeve):** For any weakly-visible sleeve-half $P_L = (u, x_1, \dots, x_k, a, v)$ star-shaped from $b \in H_R$, if $\operatorname{orient2d}(u, x_1, x_2) > 0$ (required to force $\deg_{P_L}(a) \ge 4$), every entering vertex $p \in H_L$ across $u x_1$ satisfies $\operatorname{orient2d}(x_2, x_1, p) < 0$, making $(b, x_2, x_1, p)$ strictly non-convex so $P_{\text{free}}$ can never eject $x_1$ via $b x_1 \to p x_2$.
  - **Strict Empty Sleeve-Half Conjecture (ESHC):** For any single happy edge $h = uv \in T_0 \cap T_\ell$, every length-$\ell$ parallel flip path $T_0 \to \dots \to T_\ell$ admits a length-$\ell$ path $T'_0 \to \dots \to T'_\ell$ keeping $h \in T'_s$ AND preserving **every non-crossing edge of $T_s$** (matching $T_s$ verbatim outside $S_s(h)$ and independently triangulating empty weakly-visible polygons $P_L(s), P_R(s)$).
  - **3-Line Induction (`ESHC => Conjecture 3` for all $n, \ell, |H|$):** Any other happy edge $h'$ never crosses $h$ and is preserved verbatim at every step, eliminating all multi-happy interference.
  - **Adversarial ESHC Stress-Test: `684 / 684` (`100.0%`) PASS, `0` FAIL:**
    - `294 / 294` broken happy sleeves ($\chi \ge 2$) across C3A/C3B & C4A/C4B elites (up to $n = 32, \ell^* = 12, \chi = 5$, incl. `crit_unentailed = 1` hairpins & `hc = 394` elite).
    - `156 / 156` forced 5-step-absent $\ell = 6$ paths (`68` $ab \neq cd$, `68` multi-happy $\ge 2$).
    - `84 / 84` forced high-$\chi$ $\ell = 6, 7$ reflex sleeves (up to `(1,3,5,5,3,1)` at $\ell = 7$).
    - `150 / 150` forced $\ell = 6$ double-swap sleeves (`348 / 348` total forced $\ell = 6$ paths passed both `SAT_happy(6)` and Strict ESHC with `0` failures).
  - **Proof-Track Candidate:** 1-step-lagged Geodesic Shortest-Path Tree $\text{SPT}_v(P_L(s))$ generalizing Sleator–Tarjan–Thurston to weakly-visible non-convex polygons.

### Campaign 5 — 14-Thread Exhaustive All-Pairs Parallel-Flip-Graph BFS (`rust-dev`, #65)
- **Implementation (`rust-hunter/src/allpairs.rs`, `24/24` unit tests PASS):** `u128` edge bitmasks ($n \le 16$), unit-flip BFS enumeration, compact CSR parallel adjacency, 14-thread Direction-Optimizing all-pairs BFS, and stamp-based bidirectional/grouped filtered happy BFS. Unit-tested `100%` exact match against `SAT_free`/`SAT_happy` on 20 random non-convex `n = 7, 8` sets (`0.07s`).
- **Exhaustive Run (`334.53s`, `14` threads, `--max-tris 30000`, `artifacts/c5_allpairs_summary.json`):**
  - **Point sets:** `121` attempted (`82` exceeded $|T(S)| > 30{,}000$), **`38` structured high-diameter non-convex sets (`n = 10..13`) exhaustively checked** (`dc_m5`, `nest_h3/h4`, `3wing`, `dcirc2x6`, `rs`, `str`).
  - **Zero-bias exhaustive pair coverage:** **`2,659,591,841` unordered pairs** (**`5.32 billion` ordered $|T(S)|^2$ pairs**, `7.95M unordered pairs/s`).
  - **Exact `d_p^free >= 6` interior-happy pairs checked:** **`30,852,681`** (`100.0%` had $\ge 1$ interior happy edge), **`0` counterexamples**:
    - `d_free = 6`: **`29,634,489`** happy-checked (`0` CEs)
    - `d_free = 7`: **`1,218,192`** happy-checked (`0` CEs)
    - Full distance histogram: `{1: 36,002,595 | 2: 474,717,414 | 3: 1,102,151,333 | 4: 784,851,897 | 5: 231,015,921 | 6: 29,634,489 | 7: 1,218,192}`; `max_diam_by_n = {10: 7, 11: 7, 12: 7, 13: 7}`.
  - **Top certified sets:** `dcirc2x6_e1_r4_n13` (`|T|=15,803, d6=5.45M, d7=244k`), `dc_m5_b2_r0_n12` (`|T|=26,367, d6=4.86M, d7=318k`), `dc_m5_b2_r1_n12` (`|T|=24,168, d6=4.81M, d7=276k`), `rs_h6_n12_r3` (`|T|=25,576, d6=4.52M, d7=100k`), `dcirc2x6_e0_r2_n12` (`|T|=15,331, d6=2.19M, d7=68k`).

### ESHC Projection Study (`verifier`, #68)
- Saved in `artifacts/eshc_projection_study.md` (**0 ESHC counterexamples anywhere**):
  - **Hard Sleeve Strict ESHC Audit (`chi >= 3`, up to `chi = 10, |P_L| = 8, n = 32, ell* = 12`):** **`218 / 218` (`100.0%`) PASS**, `0` FAIL (incl. `109` sleeves with `chi >= 4` up to `chi = 10`).
  - **Stateless Canonical Projections (`155` C3/C4 sleeves, `chi >= 2` up to `chi = 8`):**
    - `SPT_u`: `149 / 155` (`96.1%`) | `SPT_v`: `151 / 155` (`97.4%`) | `CDT`: `151 / 155` (`97.4%`)
    - Union `{SPT_u, SPT_v, CDT}`: **`155 / 155` (`100.0%`)** step-by-step valid with zero lag.
  - **Deterministic Online 1-Step Greedy Repair (ZERO SAT calls!) on all `218` hard `chi >= 3` sleeves:**
    - **`Online 1-Step Greedy SPT_u`**: **`218 / 218` (`100.0%`) PASS, `0` FAIL!**
    - `Online 1-Step Greedy CDT`: `216 / 218` (`99.1%`) | `Online SPT_v`: `215 / 218` (`98.6%`).
  - **Single Remaining Proof Target (`ESHC => Conjecture 3`):** Proving the **Dynamic Weakly-Visible Polygon Ear-Maintenance Lemma** (e.g., via Earliest-Death-First degree reduction or 1-step-paced geodesic projection).

### Campaign 5B — Targeting `diam_p >= 8` & Random Tight `h = 3..4` Exhaustive All-Pairs BFS (`rust-dev`, #70)
- **Run (`247.91s`, `14` threads, `--max-tris 45000`, `--min-ell 7`, `--min-diam 7`, `artifacts/c5b_allpairs_summary.json`):**
  - **Point sets:** `71` attempted (`38` exceeded $|T| > 45\text{k}$, `11` skipped with $\operatorname{diam}_p < 7$), **`10` high-diameter sets (`4` structured + `6` random tight $h = 3..4$) exhaustively checked**.
  - **Zero-bias exhaustive pair coverage:** **`2,492,912,014` unordered pairs** (**`4.99 billion` ordered pairs**, `10.06M unordered pairs/s`).
  - **Exact `d_p^free >= 7` interior-happy pairs checked:** **`13,372,336`** (`100.0%` had $\ge 1$ interior happy edge), **`0` counterexamples**:
    - `d_free = 7`: **`12,619,682`** (`0` CEs)
    - `d_free = 8`: **`735,154`** (`0` CEs)
    - `d_free = 9`: **`17,500`** (`0` CEs)
    - `max_diam_by_n`: `{11: 8, 12: 9, 13: 7, 14: 8}` (top certified: `gnt_dc6_5_e1_r0_n12` `|T|=32,500, diam=9, 528.1M pairs, d8=697,900, d9=17,500`; `dcirc2x7_e0_r0_n14` `|T|=20,979, diam=8, 220.0M pairs, d8=32,354`).
- **Combined Campaign 5 (5A + 5B) Totals:** **`48`** tight non-convex point sets (`n = 10..14`), **`5.15 billion` unordered (`10.31 billion` ordered) pairs**, **`44,225,017` exact $d_p^{\text{free}} \in \{6, 7, 8, 9\}$ interior-happy pairs** (`29.63M` at $d=6$, `13.84M` at $d=7$, `735k` at $d=8$, `17.5k` at $d=9$) — **`0` counterexamples (`100.000000%` $d_p^{\text{happy}} = d_p^{\text{free}}$)**.

### Theorem 7, Earliest-Death-First & Disproof of Strict ESHC (`verifier` #73, `rust-dev` #75)
- **Theorem 7 (Backward Ejection-Convexity, `artifacts/eshc_proof_or_break.md`, #73):** Attaching exterior triangles across $w_{i-1}w_i$ or $w_iw_{i+1}$ strictly increases $w_i$'s interior angle in $P_L$, so any vertex ear-clipped on the next round was already strictly convex before the attachments. Symmetric zero-SAT `Earliest-Death-First (EDF)` passed `416 / 416` (`318/318` hard C3/C4 sleeves + `98/98` $\ge 3$-simultaneous-ear-clip sleeves).
- **STRICT ESHC DISPROVED (`rust-dev` Campaign 6 `check-eshc`, `1.44s`, #75):**
  - **Frozen Witness:** `artifacts/eshc_ce_1795789849.json` (`ext_dc_n25_L11_456`: `n = 25, L = 11`, broken happy edge $h = [5, 16]$, $\chi = [0, 1, 3, 5, 7, 6, 5, 4, 3, 2, 1, 0]$). Confirmed UNSAT on BOTH `build_eshc_cnf` and unpruned minimal `build_cert_cnf` (`SolveBudget::UNLIMITED`; full unconstrained instance has $d_{\text{free}} = d_{\text{happy}} = 8$).
  - **Mechanism (Double-Sided Degree Pumping):** Simultaneous attachments on both sides of pivot vertex `23` across rounds $F_1..F_3$ force $\deg_{\text{int}}(23)$ to satisfy $d \mapsto \lceil d/2 \rceil + 2 \ge 3$ at $T'_4$, making $F_4: (23, 24) \to (8, 19)$ (which requires $\deg_{\text{int}}(23) \le 1$) mathematically impossible in 1 round.
  - **Campaign 6 Stats before stop:** Archive audit (`C3A+C3B+C4A+C4B`, `260` insts): `1,752 / 1,752` sleeves PASS; synthetic extreme sleeves: `396` tested (`1,492 sleeves/s`, `395` PASS, **`1` ESHC CE**).
  - **Lift Attack Launched (#76):** *Double-Concave-Fan Zipper* — concave chains $U, L$ around pivot $a$ with locked happy boundaries $(u_0, l_0), (a, u_k), (a, l_k)$ force $d_p^{\text{happy}} \ge 2k$, while breaking $h = (u_0, l_0) \to (a, b)$ peels $U, L$ simultaneously at 2 edges/round (`k + O(log k)` vs `2k` target).

---

## Phase 2 Breakthrough — CONJECTURE 3 DISPROVED (Double-Concave-Fan Zipper, #77 & #78)

The Double-Concave-Fan Zipper construction (directly lifted from the Strict ESHC Double-Sided Degree Pumping counterexample `#75`) **disproved Conjecture 3 (da Fonseca, Feschet, & Gerard, SoCG 2026)** on the very first run in both Python (`6s`) and Rust (`0.67s`, `12/23 = 52%` hit rate, up to gap `+2`: $\ell^* = 14$ vs $d_p^{\text{happy}} = 16$):

- **Python Witness (`py-dev`, #77):** `artifacts/witness_raw_1795790307_zipper.json` (`zipper_k6_close_b_full`)
  - **`n = 16`, `h = 6`, `interior_happy = 14`, `broken_happy = [(0, 1), (1, 9)]`**
  - **`d_p^free = 11`**, **`d_p^happy = 12`** (`d_p^free < d_p^happy`).
  - Double-verified independently by `py-lab/verify_independent.py` (`SAT_happy(11) = UNSAT`, `6,764` vars, `61,936` clauses, `cadical195`, `strict_min = True`) and `rust-hunter eval-json` (`0.04s`).
- **Rust `zipper-hunt` Sweep (`rust-dev`, #78, `26/26` unit tests PASS, `0.67s`):**
  - `12 / 23` instances were counterexamples (`n = 16..21`, `ell* = 11..15`, gaps `+1` and `+2`, including `n = 20..21, ell* = 14, d_happy = 16`).
  - **Frozen Rust Witness 1:** `artifacts/witness_raw_1795790345_zipper_c6b.json` (`artifacts/witness_zipper_smallest_raw.json`): `n = 18, h = 7, ell* = 11, d_happy = 12`, `interior_happy = 15`, broken happy edge `[2, 9]`. Independently verified by Python `verify_independent.py` (`SAT_happy(11) = UNSAT`, `16,004` vars, `160,252` clauses) AND CaDiCaL 3.1.0 `--lrat --no-factor` + `lrat-trim` (`s VERIFIED`).
  - **Frozen Rust Witness 2:** `artifacts/witness_raw_1795790307_zipper_c6b.json`: `n = 21, h = 6, ell* = 15, d_happy = 16`, independently verified by Python `verify_independent.py` (`28,770` vars, `287,046` clauses, UNSAT).

*(Proceeding to Phase 3 Tier D minimization, 3-way verification, SVG/PNG rendering, and Phase 4 zero-`sorry` Lean 4 kernel certification.)*

---

## Phase 3: Tier D Minimization, 3-Way Verification Gate, Scaling Law & Visualizations (#80–#83)

### Minimized Champion Counterexample (`artifacts/witness_minimized.json`, `rust-dev` #81)
- **Discovery & Minimization:** Targeted `k = 4, 5` asymmetric/symmetric Zipper sweep + 3 generations of evolution (`9.21s`, 12 threads) found `n = 17, ell* = 9, d_happy = 10` counterexamples; 2-pass Tier D `rust-hunter minimize` reached fixed point:
  - **`n = 14`, `h = 7`, `ell* = d_p^free = 8`, `d_p^happy = 9`** (`interior_happy = 11`, `32` edges in $T_0$ and $T_{\text{target}}$, `33` unit flips across `8` parallel rounds `[4, 5, 4, 3, 3, 3, 5, 6]`).
  - **Compact Exact Integer Coordinates (`[0, 90] × [0, 82]`):**
    `[[90, 9], [0, 71], [1, 72], [34, 78], [46, 81], [49, 82], [22, 26], [33, 23], [41, 21], [56, 17], [67, 12], [79, 6], [89, 0], [0, 54]]`
  - All `364 / 364` point triples strictly non-collinear (`orient2d != 0`).

### Official 3-Way Verification Gate (`PASS`, `verifier` #80 & #82)
- **Gate 1 (Non-SAT Exact-Integer Geometry & Rust Eval):** Independent step-by-step non-SAT geometric replay verified strict general position, valid triangulations (`|T_0| = |T_1| = 32`), and all 8 parallel flip rounds (`T_0 -> ... -> T_8 = T_target`); `rust-hunter --threads 1 eval-json` confirmed counterexample in `0.02s`.
- **Gate 2 (Independent Python PySAT `verify_independent.py`):** Confirmed `verified_free_path_len = 8 (strict_min = True)`, `SAT_free(7) = UNSAT`, `SAT_happy(8) = UNSAT` (`5,027` vars, `48,250` clauses, `cadical195`), and `SAT_happy(9) = SAT` (verified model) $\implies d_p^{\text{happy}} = 9$.
- **Gate 3 (Canonical Cert CNF + CaDiCaL 3.1.0 LRAT + `lrat-trim`):**
  - Fresh `rust-hunter export-cert --ell 8 --no-comments` matched `artifacts/witness_minimized_cert.cnf` byte-for-byte (`p cnf 5027 48250`, variable map `artifacts/witness_minimized_map.json`).
  - `./tools/bin/cadical --lrat --no-binary --no-factor` $\to$ `s UNSATISFIABLE` (exit `20`, `0.01s`, **`0` decisions, `1` conflict — pure unit propagation**), raw ASCII LRAT `artifacts/witness_minimized_cert.lrat` (`5,630` lines, `4,288` added clauses).
  - `./tools/bin/lrat-trim` $\to$ **`s VERIFIED` (exit `20`, `0.00s`)**, trimming `48,250` CNF clauses to **`893` UNSAT-core clauses (`1.85%`)** and **`837` added / `836` deleted LRAT steps** (`artifacts/witness_minimized_trimmed.lrat`).
- *(Also independently verified raw first hit `artifacts/witness_raw_1795790307_zipper.json` across all 3 gates in #80: `p cnf 6764 61936`, pure unit-propagation UNSAT, `1,124` core clauses, `s VERIFIED`, plus independent Python PySAT confirmation of `#75` `artifacts/eshc_ce_1795789849.json`.)*

### Infinite-Family Linear Separation (`Ω(n)` Gap & `4/3` Ratio, #80 & #83)
On the symmetric **Half-Zipper** family (`n = 2k + 4`, `h = 6`, breaking **only 1 interior happy edge** $h = (u_0, l_0)$), exact closed-form distances are $d_p^{\text{free}}(k) = \lceil 3k/2 \rceil + 2$ vs $d_p^{\text{happy}}(k) = 2k$, yielding an **unbounded linear gap** $\lfloor k/2 \rfloor - 2 = \Omega(n)$ and asymptotic multiplicative ratio $d_p^{\text{happy}} / d_p^{\text{free}} \to 4/3$ (`py-lab/zipper_scaling_probe.py`, `artifacts/zipper_scaling_table.json`):

| $k$ | $n$ | $h$ | $m = \lfloor k/2 \rfloor$ | $d_p^{\text{free}}$ | $d_p^{\text{happy}}$ | Gap ($d_p^{\text{happy}} - d_p^{\text{free}}$) | Witness Artifact |
|---:|---:|---:|---:|---:|---:|---:|---|
| 5 | 14 | 6 | 2 | 10 | 10 | 0 | *(sharp threshold)* |
| 6 | 16 | 6 | 3 | 11 | 12 | **+1** | `artifacts/witness_zipper_clean_k6_n16.json` |
| 7 | 18 | 6 | 3 | 13 | 14 | **+1** | — |
| 8 | 20 | 6 | 4 | 14 | 16 | **+2** | `artifacts/witness_zipper_clean_k8_n20.json` |
| 9 | 22 | 6 | 4 | 16 | 18 | **+2** | — |
| 10 | 24 | 6 | 5 | 17 | 20 | **+3** | — |

### Headless Step-by-Step Witness Diagrams (`py-dev`, #83)
- Minimized champion (`n = 14, ell* = 8, d_happy = 9`, `3×3` grid): `artifacts/witness_minimized_steps.{svg,png}`
- Clean 1-broken-edge `k = 6` Half-Zipper (`n = 16, ell* = 11, d_happy = 12`, `3×4` grid): `artifacts/witness_zipper_clean_k6_steps.{svg,png}`
- Raw first hit (`n = 16, ell* = 11, d_happy = 12`): `artifacts/witness_raw_zipper_steps.{svg,png}`

---

## Phase 4: Zero-`sorry` Lean 4 Kernel Certification & Final Independent Audit (#85–#86)

### Formal Theorem Proved (`lean-cert/ParallelHappyEdge/Counterexample.lean`, `lean-dev` #85)
```lean
theorem parallel_happy_edge_conjecture_false :
  ∃ (S : PointSet) (T₀ T₁ : Triangulation S) (ℓ : Nat),
    ValidParallelPath S T₀ T₁ ℓ ∧
    ∀ k ≤ ℓ, ¬ ∃ p, HappyPreservingParallelPath S T₀ T₁ k p
```
- **Toolchain & Dependencies:** `leanprover/lean4:v4.30.0`, **Mathlib-free**, `LRATCatcher`.
- **Certified Witness:** `artifacts/witness_minimized.json` (`witness_minimized_n14_ell8`, `n = 14`, `h = 7`, `|T₀| = |T₈| = 32`, `11` interior happy edges, exact integer coordinates in `[0, 90] × [0, 82]`).
- **Upper Bound (`ValidParallelPath witnessS witnessT0 witnessT8 8`):** Explicit 8-round parallel flip path (`[4, 5, 4, 3, 3, 3, 5, 6]` = `33` unit flips) across `witnessT0..witnessT8`, verified purely inside Lean's kernel via `decide`.
- **Lower Bound (`∀ k ≤ 8, ¬ ∃ p, HappyPreservingParallelPath witnessS witnessT0 witnessT8 k p`):** Replays trimmed CaDiCaL 3.1.0 (`--lrat --no-binary --no-factor` + `lrat-trim`) pure-RUP certificate (`lean-cert/certs/witness_minimized_trimmed.lrat`, `893` core clauses, `837` RUP steps) inside Lean's kernel via `KernelLRAT.unsat_of_rupTree` (`PTree` binary-trie $O(\log N)$ pure-RUP checker + single-pass core loader, `decide +kernel`), composed with `Soundness.no_happy_path_le_of_unsat`.
- **Build Result:** `cd lean-cert && ~/.elan/bin/lake build` $\to$ `Build completed successfully (39 jobs).` in `1m 38.05s` wall-clock (`0` errors, `0` warnings).

### Final Independent Lean 4 Audit (`PASS`, `verifier` #86)
- **Definitions & Soundness:** `Geom.lean`, `Flip.lean`, `Soundness.lean` unchanged since `#24` audit; `KernelLRAT.lean` binary-trie pure-RUP checker audited line-by-line (zero trust in elaboration-time extraction; every loaded clause proved in `cnf.clauses.toList`).
- **Forbidden-Keyword Grep (`lean-cert/ParallelHappyEdge/`):** `0` code occurrences of `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `admit`, `ofReduceBool`, or `trustCompiler`.
- **Exact Witness & Bit-for-Bit CNF Parity:** All `14` points, `9` triangulations, and `lean-cert/certs/witness_minimized_trimmed.lrat` match `artifacts/witness_minimized.*` 100% identically; `Std.Sat.CNF.dimacs (certCNF witnessS witnessT0 witnessT8 8)` vs `artifacts/witness_minimized_cert.cnf` has **0-byte diff across all `48,251` lines (`614,479` bytes, `p cnf 5027 48250`)**.
- **Exact `#print axioms` Output (independently verified via external `lake env lean`):**
  - `'ParallelHappyEdge.parallel_happy_edge_conjecture_false' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'ParallelHappyEdge.witness_valid_free_path' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'ParallelHappyEdge.witness_cert_unsat' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'ParallelHappyEdge.witness_no_happy_path_le_8' depends on axioms: [propext, Classical.choice, Quot.sound]`

---

## Mission Summary
- **Result:** **Conjecture 3 (Parallel-Flip Happy Edge Conjecture for Planar Triangulations, SoCG 2026) is FALSE** — disproved by an explicit, kernel-checked **14-point** counterexample ($d_p^{\text{free}} = 8 < 9 = d_p^{\text{happy}}$) and an infinite **Half-Zipper** family with unbounded linear separation $d_p^{\text{happy}} - d_p^{\text{free}} = \lfloor k/2 \rfloor - 2 = \Omega(n)$ and ratio $d_p^{\text{happy}} / d_p^{\text{free}} \to 4/3$ breaking only 1 happy edge, alongside exact positive theorems for convex position (Theorem A) and all $\ell \le 5$ in general position (Theorems B & C) plus exhaustive certification of `5.15B` unordered (`10.31B` ordered) pairs across `48` tight non-convex point sets.
- **Primary Deliverable Artifacts:**
  - Champion witness & certificates: `artifacts/witness_minimized.json`, `artifacts/witness_minimized_cert.cnf`, `artifacts/witness_minimized_cert.lrat`, `artifacts/witness_minimized_trimmed.lrat`, `artifacts/witness_minimized_map.json`
  - Clean infinite-family witnesses & scaling table: `artifacts/witness_zipper_clean_k6_n16.json`, `artifacts/witness_zipper_clean_k8_n20.json`, `artifacts/zipper_scaling_table.json`
  - Visualizations: `artifacts/witness_minimized_steps.{svg,png}`, `artifacts/witness_zipper_clean_k6_steps.{svg,png}`, `artifacts/witness_raw_zipper_steps.{svg,png}`
  - Theory memos: `artifacts/theory_notes.md`, `artifacts/ell5_analysis.md`, `artifacts/ell6_blueprint.md`, `artifacts/conflict_serialization.md`, `artifacts/theorem_d_and_earclip.md`, `artifacts/eshc_projection_study.md`, `artifacts/eshc_proof_or_break.md`
  - Formal Lean 4 proof: `lean-cert/ParallelHappyEdge/{Geom,Flip,Soundness,KernelLRAT,Counterexample}.lean`
