use clap::{Parser, Subcommand};
use rand::rngs::StdRng;
use rand::SeedableRng;
use rayon::prelude::*;
use rust_hunter::allpairs::{run_allpairs_campaign, AllPairsConfig};
use rust_hunter::cnf::{build_cert_cnf, CnfKind};
use rust_hunter::eshc::{run_eshc_campaign, EshcConfig};
use rust_hunter::flip::bfs_parallel_distance;
use rust_hunter::geom::{random_point_set, random_triangulation, InstanceJson};
use rust_hunter::minimize::{
    compress_coordinates_preserving_order_type, minimize_counterexample,
};
use rust_hunter::search::{
    compute_fitness, run_construct, run_construct_dpd, run_evolve, run_sweep, run_zipper_campaign,
    ConstructConfig, DpdConfig, EvolveConfig, ScoredCandidate, SweepConfig, ZipperCampaignConfig,
};
use rust_hunter::solver::{
    evaluate_instance, exact_sat_distance, run_cadical_lrat, EvalOptions, EvalReport, SolveBudget,
};
use serde::{Deserialize, Serialize};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

/// Respect WSL resource limits: cap Rayon thread pool to max(1, nproc - 2).
fn configure_rayon_pool(requested_threads: Option<usize>) {
    let available = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4);
    let max_safe = available.saturating_sub(2).max(1);
    let threads = requested_threads
        .map(|t| t.clamp(1, max_safe))
        .unwrap_or(max_safe);
    let _ = rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .build_global();
}

#[derive(Parser)]
#[command(
    name = "rust-hunter",
    about = "Exact-geometry SAT & evolutionary engine for the Parallel-Flip Happy Edge Conjecture (SoCG 2026)"
)]
struct Cli {
    /// Maximum worker threads (capped to max(1, nproc - 2))
    #[arg(long, global = true)]
    threads: Option<usize>,

    #[command(subcommand)]
    command: Commands,
}

#[derive(Subcommand)]
enum Commands {
    /// Gate 1 verification: compare brute-force BFS against Search CNF & Cert CNF across random non-convex n=6,7 pairs
    VerifyBfs {
        /// Number of random non-convex pairs to test
        #[arg(long, default_value_t = 220)]
        count: usize,
        /// PRNG seed
        #[arg(long, default_value_t = 20261125)]
        seed: u64,
        /// Optional path to dump verified test cases (with expected_d_free / expected_d_happy) for py-lab cross-check
        #[arg(long)]
        dump_cases: Option<PathBuf>,
    },

    /// Evaluate one or more JSON instances (single object or array of objects, or directory of JSON files)
    EvalJson {
        /// Path to JSON file or directory of JSON files
        path: PathBuf,
        /// Do NOT skip instances with ell* <= 2
        #[arg(long)]
        no_skip_trivial: bool,
        /// Include full witness flip sequences in output
        #[arg(long)]
        include_witness: bool,
        /// Conflict limit per SAT call (0 = unlimited)
        #[arg(long, default_value_t = 200_000)]
        conflict_limit: u32,
        /// Time limit in ms per SAT call (0 = unlimited)
        #[arg(long, default_value_t = 10_000)]
        time_limit_ms: u64,
        /// Optional output path to write JSON evaluation report
        #[arg(long)]
        out: Option<PathBuf>,
    },

    /// Tier A + Tier B multi-threaded non-convex sweep (with optional Tier A seed file + perturbations)
    Sweep {
        /// Minimum number of points
        #[arg(long, default_value_t = 10)]
        n_min: usize,
        /// Maximum number of points
        #[arg(long, default_value_t = 16)]
        n_max: usize,
        /// Minimum ell* to run SAT_happy (Theorem C proves Conjecture 3 for ell* <= 5; default 6)
        #[arg(long, default_value_t = 6)]
        min_ell: usize,
        /// Number of structured Tier B sweep trials
        #[arg(long, default_value_t = 5_000)]
        trials: usize,
        /// Optional wall-clock time-box in seconds
        #[arg(long)]
        max_secs: Option<u64>,
        /// PRNG seed
        #[arg(long, default_value_t = 20260321)]
        seed: u64,
        /// Optional Tier A seed JSON file(s) (repeatable)
        #[arg(long)]
        seeds: Vec<PathBuf>,
        /// Number of perturbations per Tier A seed
        #[arg(long, default_value_t = 64)]
        perturbations: usize,
        /// Artifacts directory for freezing counterexamples
        #[arg(long, default_value = "artifacts")]
        artifacts_dir: PathBuf,
        /// Optional path to save top near-miss candidates JSON
        #[arg(long)]
        near_miss_out: Option<PathBuf>,
        /// How many top near-misses to retain
        #[arg(long, default_value_t = 50)]
        top_k: usize,
        /// Keep searching even after finding a counterexample
        #[arg(long)]
        keep_going: bool,
        /// Per-SAT-call conflict budget
        #[arg(long, default_value_t = 50_000)]
        conflict_limit: u32,
        /// Per-SAT-call wall-clock timeout in ms
        #[arg(long, default_value_t = 2_000)]
        time_limit_ms: u64,
    },

    /// Tier C evolutionary mutation loop optimizing long-duration happy-break affinity, quad-blocking & conflict ratio
    Evolve {
        /// Minimum number of points
        #[arg(long, default_value_t = 12)]
        n_min: usize,
        /// Maximum number of points
        #[arg(long, default_value_t = 20)]
        n_max: usize,
        /// Minimum ell* to run SAT_happy (Theorem C proves Conjecture 3 for ell* <= 5; default 6)
        #[arg(long, default_value_t = 6)]
        min_ell: usize,
        /// Optional wall-clock time-box in seconds
        #[arg(long)]
        max_secs: Option<u64>,
        /// Number of evolutionary generations
        #[arg(long, default_value_t = 40)]
        generations: usize,
        /// Elite population size
        #[arg(long, default_value_t = 48)]
        pop_size: usize,
        /// Offspring evaluated per generation
        #[arg(long, default_value_t = 192)]
        children: usize,
        /// PRNG seed
        #[arg(long, default_value_t = 20261103)]
        seed: u64,
        /// Optional initial seed / near-miss JSON file(s) (repeatable)
        #[arg(long)]
        seeds: Vec<PathBuf>,
        /// Artifacts directory for freezing counterexamples
        #[arg(long, default_value = "artifacts")]
        artifacts_dir: PathBuf,
        /// Optional path to save final elite near-miss JSON
        #[arg(long)]
        near_miss_out: Option<PathBuf>,
        /// How many top near-misses to save to near-miss-out
        #[arg(long, default_value_t = 30)]
        top_k_save: usize,
        /// Keep evolving even after finding a counterexample
        #[arg(long)]
        keep_going: bool,
        /// Per-SAT-call conflict budget
        #[arg(long, default_value_t = 60_000)]
        conflict_limit: u32,
        /// Per-SAT-call wall-clock timeout in ms
        #[arg(long, default_value_t = 2_500)]
        time_limit_ms: u64,
    },

    /// Constructive "Break-Cross-Restore" path generator (synthesizes ell >= 5 happy-breaking paths & checks SAT_happy + |Core|)
    Construct {
        /// Minimum number of points
        #[arg(long, default_value_t = 10)]
        n_min: usize,
        /// Maximum number of points
        #[arg(long, default_value_t = 20)]
        n_max: usize,
        /// Minimum target path length L
        #[arg(long, default_value_t = 5)]
        ell_min: usize,
        /// Maximum target path length L
        #[arg(long, default_value_t = 10)]
        ell_max: usize,
        /// Maximum trials
        #[arg(long, default_value_t = 50_000)]
        trials: usize,
        /// Optional wall-clock time-box in seconds
        #[arg(long)]
        max_secs: Option<u64>,
        /// PRNG seed
        #[arg(long, default_value_t = 2026112599)]
        seed: u64,
        /// Artifacts directory for freezing counterexamples
        #[arg(long, default_value = "artifacts")]
        artifacts_dir: PathBuf,
        /// Optional path to save top Core/Crit candidates JSON
        #[arg(long)]
        near_miss_out: Option<PathBuf>,
        /// How many top candidates to retain
        #[arg(long, default_value_t = 50)]
        top_k: usize,
        /// Keep going even after finding a counterexample
        #[arg(long)]
        keep_going: bool,
        /// Per-SAT-call conflict budget
        #[arg(long, default_value_t = 60_000)]
        conflict_limit: u32,
        /// Per-SAT-call wall-clock timeout in ms
        #[arg(long, default_value_t = 2_000)]
        time_limit_ms: u64,
    },

    /// Campaign 3 Double-Pivot Detachment & Staggered-Wave constructor (L >= 6, consec >= 5, chi_max >= 4, {c,d}∩{a,b}=∅)
    ConstructDpd {
        /// Minimum number of points
        #[arg(long, default_value_t = 8)]
        n_min: usize,
        /// Maximum number of points
        #[arg(long, default_value_t = 22)]
        n_max: usize,
        /// Minimum target path length L (Theorem C requires L >= 6)
        #[arg(long, default_value_t = 6)]
        ell_min: usize,
        /// Maximum target path length L
        #[arg(long, default_value_t = 11)]
        ell_max: usize,
        /// Maximum trials
        #[arg(long, default_value_t = 2_000_000)]
        trials: usize,
        /// Optional wall-clock time-box in seconds
        #[arg(long)]
        max_secs: Option<u64>,
        /// PRNG seed
        #[arg(long, default_value_t = 2026112601)]
        seed: u64,
        /// Artifacts directory for freezing counterexamples
        #[arg(long, default_value = "artifacts")]
        artifacts_dir: PathBuf,
        /// Optional path to save top ell* >= 6 DPD elites JSON
        #[arg(long)]
        near_miss_out: Option<PathBuf>,
        /// How many top elites to retain
        #[arg(long, default_value_t = 80)]
        top_k: usize,
        /// Keep going even after finding a counterexample
        #[arg(long)]
        keep_going: bool,
        /// Per-SAT-call conflict budget
        #[arg(long, default_value_t = 60_000)]
        conflict_limit: u32,
        /// Per-SAT-call wall-clock timeout in ms
        #[arg(long, default_value_t = 2_000)]
        time_limit_ms: u64,
    },

    /// Campaign 5: 14-thread Exhaustive All-Pairs Parallel-Flip-Graph BFS (`u128` bitmasks + CSR, n <= 16)
    AllpairsBfs {
        /// Minimum number of points
        #[arg(long, default_value_t = 11)]
        n_min: usize,
        /// Maximum number of points (must be <= 16)
        #[arg(long, default_value_t = 15)]
        n_max: usize,
        /// Minimum d_p^free to run exact filtered happy BFS (Theorem C default: 6; pass 7 for C5B)
        #[arg(long, default_value_t = 6)]
        min_ell: u8,
        /// Minimum fast-screen diameter lower bound required to run full all-pairs BFS (defaults to min_ell)
        #[arg(long)]
        min_diam: Option<u8>,
        /// Maximum triangulation count |T(S)| per point set
        #[arg(long, default_value_t = 45_000)]
        max_tris: usize,
        /// Maximum directed CSR parallel edges per point set (RAM cap)
        #[arg(long, default_value_t = 120_000_000)]
        max_edges: usize,
        /// Optional wall-clock time-box in seconds
        #[arg(long, default_value_t = 240)]
        max_secs: u64,
        /// Optional wall-clock budget for Phase A structured sets before transitioning to Phase B random h=3..4 sets
        #[arg(long)]
        phase_a_max_secs: Option<u64>,
        /// Witness filename tag
        #[arg(long, default_value = "c5b")]
        tag: String,
        /// PRNG seed
        #[arg(long, default_value_t = 2026112705)]
        seed: u64,
        /// Artifacts directory for freezing counterexamples
        #[arg(long, default_value = "artifacts")]
        artifacts_dir: PathBuf,
        /// Optional path to save JSON campaign summary
        #[arg(long)]
        summary_out: Option<PathBuf>,
        /// Keep going even after finding a counterexample
        #[arg(long)]
        keep_going: bool,
    },

    /// Campaign 6: High-Throughput Adversarial Strict ESHC Hunter (`SAT_eshc(S, P, h, L)`)
    CheckEshc {
        /// Minimum number of points
        #[arg(long, default_value_t = 12)]
        n_min: usize,
        /// Maximum number of points
        #[arg(long, default_value_t = 32)]
        n_max: usize,
        /// Minimum path length L
        #[arg(long, default_value_t = 6)]
        ell_min: usize,
        /// Maximum path length L
        #[arg(long, default_value_t = 18)]
        ell_max: usize,
        /// Maximum synthetic trials
        #[arg(long, default_value_t = 2_000_000)]
        trials: usize,
        /// Optional wall-clock time-box in seconds
        #[arg(long, default_value_t = 180)]
        max_secs: u64,
        /// PRNG seed
        #[arg(long, default_value_t = 2026112706)]
        seed: u64,
        /// Archive JSON files (ScoredCandidate arrays, repeatable) to audit first
        #[arg(long)]
        archives: Vec<PathBuf>,
        /// Artifacts directory for freezing any ESHC counterexample
        #[arg(long, default_value = "artifacts")]
        artifacts_dir: PathBuf,
        /// Optional path to save JSON summary
        #[arg(long)]
        summary_out: Option<PathBuf>,
        /// Keep going even after finding an ESHC counterexample
        #[arg(long)]
        keep_going: bool,
        /// Per-SAT-call conflict budget
        #[arg(long, default_value_t = 60_000)]
        conflict_limit: u32,
        /// Per-SAT-call wall-clock timeout in ms
        #[arg(long, default_value_t = 2_000)]
        time_limit_ms: u64,
    },

    /// Campaign 6B: Double-Concave-Fan Zipper parametric sweep + core-guided evolution (`#76`)
    ZipperHunt {
        /// Minimum zipper chain half-length k
        #[arg(long, default_value_t = 3)]
        k_min: usize,
        /// Maximum zipper chain half-length k
        #[arg(long, default_value_t = 9)]
        k_max: usize,
        /// Maximum Stage 1 parametric sweep trials
        #[arg(long, default_value_t = 6_000)]
        sweep_trials: usize,
        /// Total wall-clock time-box in seconds (split ~50/50 between Stage 1 sweep and Stage 2 evolution)
        #[arg(long, default_value_t = 120)]
        max_secs: u64,
        /// PRNG seed
        #[arg(long, default_value_t = 2026112766)]
        seed: u64,
        /// Extra seed JSONs (e.g. artifacts/eshc_ce_1795789849.json)
        #[arg(long)]
        seeds: Vec<PathBuf>,
        /// Artifacts directory
        #[arg(long, default_value = "artifacts")]
        artifacts_dir: PathBuf,
        /// Optional path to save final near-miss elites JSON
        #[arg(long)]
        near_miss_out: Option<PathBuf>,
        /// Per-SAT-call conflict budget
        #[arg(long, default_value_t = 60_000)]
        conflict_limit: u32,
        /// Per-SAT-call wall-clock timeout in ms
        #[arg(long, default_value_t = 2_500)]
        time_limit_ms: u64,
    },

    /// Exact structural diagnostic: compute crit_nontriv, crit_all, happy_backbone, and UNSAT-core hitlist |Core| on JSON batch(es)
    DiagCore {
        /// One or more JSON files (accepts InstanceJson or ScoredCandidate arrays)
        paths: Vec<PathBuf>,
        /// Minimum ell* to probe (Theorem C default: 6)
        #[arg(long, default_value_t = 6)]
        min_ell: usize,
        /// Conflict limit per SAT call (0 = unlimited)
        #[arg(long, default_value_t = 200_000)]
        conflict_limit: u32,
        /// Time limit in ms per SAT call (0 = unlimited)
        #[arg(long, default_value_t = 10_000)]
        time_limit_ms: u64,
        /// Show top N ranked instances
        #[arg(long, default_value_t = 20)]
        top: usize,
    },

    /// Tier D witness minimizer (shorten flips, greedily drop points, snap coordinates preserving orient2d signs)
    Minimize {
        /// Input counterexample JSON file
        input: PathBuf,
        /// Output minimized counterexample JSON file
        #[arg(long)]
        out: PathBuf,
        /// Only snap integer coordinates (works on any InstanceJson, even non-counterexamples)
        #[arg(long)]
        snap_only: bool,
        /// PRNG seed
        #[arg(long, default_value_t = 42)]
        seed: u64,
    },

    /// Export minimal Certification CNF (DIMACS + variable map JSON) and optionally run CaDiCaL LRAT + lrat-trim
    ExportCert {
        /// Input instance JSON file (single InstanceJson object)
        input: PathBuf,
        /// Target path length ell to encode
        #[arg(long)]
        ell: usize,
        /// Lock happy edges (default: true; pass --no-lock-happy for unconstrained cert CNF)
        #[arg(long, default_value_t = false)]
        no_lock_happy: bool,
        /// Output DIMACS CNF path
        #[arg(long)]
        cnf_out: PathBuf,
        /// Optional output sidecar variable map JSON path
        #[arg(long)]
        map_out: Option<PathBuf>,
        /// Omit DIMACS comment header lines
        #[arg(long)]
        no_comments: bool,
        /// Optional output path to run ./tools/bin/cadical --lrat --no-factor and emit LRAT proof
        #[arg(long)]
        lrat_out: Option<PathBuf>,
        /// Emit ASCII LRAT (--no-binary) instead of binary LRAT
        #[arg(long)]
        ascii_lrat: bool,
    },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct Gate1CaseDump {
    name: String,
    points: Vec<[i64; 2]>,
    t0: Vec<[usize; 2]>,
    t_target: Vec<[usize; 2]>,
    expected_d_free: usize,
    expected_d_happy: usize,
    rust_search_d_free: usize,
    rust_search_d_happy: usize,
    rust_cert_d_free: usize,
    rust_cert_d_happy: usize,
    interior_happy_count: usize,
}

fn cmd_verify_bfs(count: usize, seed: u64, dump_cases: Option<PathBuf>) -> Result<(), String> {
    let start = Instant::now();
    let mut rng = StdRng::seed_from_u64(seed);
    let mut instances = Vec::with_capacity(count);
    for idx in 0..count {
        let n = if idx % 2 == 0 { 6 } else { 7 };
        let ps = random_point_set(n, 200, true, &mut rng);
        let t0 = random_triangulation(&ps, &mut rng);
        let t_target = random_triangulation(&ps, &mut rng);
        instances.push((idx, n, ps, t0, t_target));
    }

    let results: Result<Vec<Gate1CaseDump>, String> = instances
        .into_par_iter()
        .map(|(idx, n, ps, t0, t_target)| {
            let bfs_free = bfs_parallel_distance(&ps, &t0, &t_target, false)
                .ok_or_else(|| format!("case {} BFS free disconnected!", idx))?;
            let bfs_happy = bfs_parallel_distance(&ps, &t0, &t_target, true)
                .ok_or_else(|| format!("case {} BFS happy disconnected!", idx))?;

            let s_free = exact_sat_distance(
                &ps,
                &t0,
                &t_target,
                false,
                CnfKind::Search,
                12,
                SolveBudget::UNLIMITED,
            )?
            .ok_or_else(|| format!("case {} Search CNF free failed", idx))?
            .0;

            let s_happy = exact_sat_distance(
                &ps,
                &t0,
                &t_target,
                true,
                CnfKind::Search,
                12,
                SolveBudget::UNLIMITED,
            )?
            .ok_or_else(|| format!("case {} Search CNF happy failed", idx))?
            .0;

            let c_free = exact_sat_distance(
                &ps,
                &t0,
                &t_target,
                false,
                CnfKind::Cert,
                12,
                SolveBudget::UNLIMITED,
            )?
            .ok_or_else(|| format!("case {} Cert CNF free failed", idx))?
            .0;

            let c_happy = exact_sat_distance(
                &ps,
                &t0,
                &t_target,
                true,
                CnfKind::Cert,
                12,
                SolveBudget::UNLIMITED,
            )?
            .ok_or_else(|| format!("case {} Cert CNF happy failed", idx))?
            .0;

            if bfs_free.distance != s_free || bfs_free.distance != c_free {
                return Err(format!(
                    "DISCREPANCY on case {} (n={}) FREE: bfs={} search={} cert={}",
                    idx, n, bfs_free.distance, s_free, c_free
                ));
            }
            if bfs_happy.distance != s_happy || bfs_happy.distance != c_happy {
                return Err(format!(
                    "DISCREPANCY on case {} (n={}) HAPPY: bfs={} search={} cert={}",
                    idx, n, bfs_happy.distance, s_happy, c_happy
                ));
            }

            let int_happy = t0.interior_happy_edges(&t_target, &ps).len();
            Ok(Gate1CaseDump {
                name: format!("gate1_n{}_{:04}", n, idx),
                points: ps.points.iter().map(|p| p.to_arr()).collect(),
                t0: t0.to_raw_edges(&ps),
                t_target: t_target.to_raw_edges(&ps),
                expected_d_free: bfs_free.distance,
                expected_d_happy: bfs_happy.distance,
                rust_search_d_free: s_free,
                rust_search_d_happy: s_happy,
                rust_cert_d_free: c_free,
                rust_cert_d_happy: c_happy,
                interior_happy_count: int_happy,
            })
        })
        .collect();

    let dumps = results?;
    let max_d_free = dumps.iter().map(|d| d.expected_d_free).max().unwrap_or(0);
    let ge3 = dumps.iter().filter(|d| d.expected_d_free >= 3).count();
    let with_happy = dumps.iter().filter(|d| d.interior_happy_count > 0).count();
    let gaps = dumps
        .iter()
        .filter(|d| d.expected_d_happy > d.expected_d_free)
        .count();

    if let Some(path) = dump_cases {
        if let Some(parent) = path.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).map_err(|e| e.to_string())?;
            }
        }
        let json = serde_json::to_string_pretty(&dumps).map_err(|e| e.to_string())?;
        fs::write(&path, json).map_err(|e| e.to_string())?;
        println!("Dumped {} verified cases to {}", dumps.len(), path.display());
    }

    println!(
        "PASS verify-bfs: {} non-convex n=6,7 pairs | 0 discrepancies across BFS, Search CNF, Cert CNF | max_d_free={} | d_free>=3: {} | interior_happy>0: {} | gaps_found={} | {:.2}s",
        dumps.len(),
        max_d_free,
        ge3,
        with_happy,
        gaps,
        start.elapsed().as_secs_f64()
    );
    Ok(())
}

fn load_instances_from_path(path: &Path) -> Result<Vec<InstanceJson>, String> {
    if path.is_dir() {
        let mut all = Vec::new();
        let mut entries: Vec<PathBuf> = fs::read_dir(path)
            .map_err(|e| e.to_string())?
            .filter_map(|e| e.ok().map(|x| x.path()))
            .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("json"))
            .collect();
        entries.sort();
        for p in entries {
            all.extend(load_instances_from_path(&p)?);
        }
        return Ok(all);
    }

    let raw = fs::read_to_string(path).map_err(|e| format!("Read {}: {}", path.display(), e))?;
    let val: serde_json::Value =
        serde_json::from_str(&raw).map_err(|e| format!("Parse {}: {}", path.display(), e))?;
    if val.is_array() {
        serde_json::from_value::<Vec<InstanceJson>>(val)
            .map_err(|e| format!("Decode array {}: {}", path.display(), e))
    } else {
        let single = serde_json::from_value::<InstanceJson>(val)
            .map_err(|e| format!("Decode object {}: {}", path.display(), e))?;
        Ok(vec![single])
    }
}

#[derive(Debug, Clone, Serialize)]
struct NamedEvalReport {
    name: String,
    report: EvalReport,
}

fn cmd_eval_json(
    path: PathBuf,
    no_skip_trivial: bool,
    include_witness: bool,
    conflict_limit: u32,
    time_limit_ms: u64,
    out: Option<PathBuf>,
) -> Result<(), String> {
    let start = Instant::now();
    let instances = load_instances_from_path(&path)?;
    let opts = EvalOptions {
        max_ell: 18,
        min_ell_for_happy_check: if no_skip_trivial { 0 } else { 6 },
        probe_happy_affinity: true,
        probe_core_and_crit: true,
        include_witness,
        budget: SolveBudget {
            conflict_limit: if conflict_limit == 0 {
                None
            } else {
                Some(conflict_limit)
            },
            time_limit_ms: if time_limit_ms == 0 {
                None
            } else {
                Some(time_limit_ms)
            },
        },
    };

    let reports: Result<Vec<NamedEvalReport>, String> = instances
        .into_par_iter()
        .map(|inst| {
            let (ps, t0, t_target) = inst
                .parse()
                .map_err(|e| format!("Instance '{}' invalid: {}", inst.name, e))?;
            let report = evaluate_instance(&ps, &t0, &t_target, opts)
                .map_err(|e| format!("Instance '{}' eval failed: {}", inst.name, e))?;
            Ok(NamedEvalReport {
                name: inst.name,
                report,
            })
        })
        .collect();

    let reports = reports?;
    let mut cex_count = 0usize;
    let mut affinity_count = 0usize;
    let mut long_affinity_count = 0usize;
    let mut nat_break_count = 0usize;
    let mut budget_hits = 0usize;

    for r in &reports {
        if r.report.is_counterexample {
            cex_count += 1;
            println!(
                "!!! COUNTEREXAMPLE FOUND: {} (n={}, ell*={}, int_happy={}) !!!",
                r.name,
                r.report.n,
                r.report.ell_free.unwrap_or(0),
                r.report.interior_happy_count
            );
        }
        if r.report.can_force_happy_break {
            affinity_count += 1;
        }
        if r.report.can_force_long_happy_break {
            long_affinity_count += 1;
        }
        if r.report.natural_breaks_happy {
            nat_break_count += 1;
        }
        if r.report.budget_exceeded {
            budget_hits += 1;
        }
    }

    println!(
        "Evaluated {} instances in {:.2}s | counterexamples={} | natural_breaks_happy={} | can_force_happy_break={} | can_force_long_happy_break(>=4)={} | budget_exceeded={}",
        reports.len(),
        start.elapsed().as_secs_f64(),
        cex_count,
        nat_break_count,
        affinity_count,
        long_affinity_count,
        budget_hits
    );

    if let Some(out_path) = out {
        if let Some(parent) = out_path.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).map_err(|e| e.to_string())?;
            }
        }
        let json = serde_json::to_string_pretty(&reports).map_err(|e| e.to_string())?;
        fs::write(&out_path, json).map_err(|e| e.to_string())?;
        println!("Wrote evaluation report to {}", out_path.display());
    }
    Ok(())
}

fn load_instances_flexible(path: &Path) -> Result<Vec<InstanceJson>, String> {
    let raw = fs::read_to_string(path).map_err(|e| format!("Read {}: {}", path.display(), e))?;
    let val: serde_json::Value =
        serde_json::from_str(&raw).map_err(|e| format!("Parse {}: {}", path.display(), e))?;
    if let Ok(scored) = serde_json::from_value::<Vec<ScoredCandidate>>(val.clone()) {
        return Ok(scored.into_iter().map(|s| s.instance).collect());
    }
    if val.is_array() {
        serde_json::from_value::<Vec<InstanceJson>>(val)
            .map_err(|e| format!("Decode array {}: {}", path.display(), e))
    } else {
        let single = serde_json::from_value::<InstanceJson>(val)
            .map_err(|e| format!("Decode object {}: {}", path.display(), e))?;
        Ok(vec![single])
    }
}

fn cmd_diag_core(
    paths: Vec<PathBuf>,
    min_ell: usize,
    conflict_limit: u32,
    time_limit_ms: u64,
    top: usize,
) -> Result<(), String> {
    let opts = EvalOptions {
        max_ell: 18,
        min_ell_for_happy_check: min_ell,
        probe_happy_affinity: true,
        probe_core_and_crit: true,
        include_witness: false,
        budget: SolveBudget {
            conflict_limit: if conflict_limit == 0 {
                None
            } else {
                Some(conflict_limit)
            },
            time_limit_ms: if time_limit_ms == 0 {
                None
            } else {
                Some(time_limit_ms)
            },
        },
    };

    for path in paths {
        let start = Instant::now();
        let instances = load_instances_flexible(&path)?;
        let rows: Result<Vec<(String, f64, EvalReport)>, String> = instances
            .into_par_iter()
            .map(|inst| {
                let (ps, t0, t1) = inst
                    .parse()
                    .map_err(|e| format!("Invalid '{}': {}", inst.name, e))?;
                let rep = evaluate_instance(&ps, &t0, &t1, opts)?;
                let fit = compute_fitness(&rep);
                Ok((inst.name, fit, rep))
            })
            .collect();
        let mut rows = rows?;
        rows.sort_by(|a, b| b.1.total_cmp(&a.1));

        let total = rows.len();
        let ge_min = rows
            .iter()
            .filter(|(_, _, r)| !r.skipped_trivial && r.ell_free.unwrap_or(0) >= min_ell)
            .count();
        let core_cnt = rows.iter().filter(|(_, _, r)| r.core_exists).count();
        let crit_nt_cnt = rows.iter().filter(|(_, _, r)| r.crit_nontriv > 0).count();
        let crit_unent_cnt = rows.iter().filter(|(_, _, r)| r.crit_unentailed > 0).count();
        let cex_cnt = rows.iter().filter(|(_, _, r)| r.is_counterexample).count();
        let min_core = rows
            .iter()
            .filter_map(|(_, _, r)| r.core_size)
            .min();

        println!(
            "\n=== diag-core: {} ({} instances in {:.2}s) ===",
            path.display(),
            total,
            start.elapsed().as_secs_f64()
        );
        println!(
            "  checked(ell>={})={} | core_exists={} | crit_nontriv>0={} | crit_unentailed>0={} | min_|Core|={:?} | cex={}",
            min_ell, ge_min, core_cnt, crit_nt_cnt, crit_unent_cnt, min_core, cex_cnt
        );
        for (i, (name, fit, r)) in rows.iter().take(top).enumerate() {
            println!(
                "  #{:>2} {:32} fit={:6.1} n={:2} h={:2} ell={:>2} ih={:2} consec={} bb={:2} c_all={:2} c_nt={:2} c_unent={:2} core={:>4} c_f={:3} c_h={:4}",
                i + 1,
                name,
                fit,
                r.n,
                r.hull_size,
                r.ell_free.map(|x| x.to_string()).unwrap_or_else(|| "-".into()),
                r.interior_happy_count,
                r.natural_max_consec_broken,
                r.happy_backbone_count,
                r.crit_all,
                r.crit_nontriv,
                r.crit_unentailed,
                r.core_size.map(|x| x.to_string()).unwrap_or_else(|| "none".into()),
                r.free_stats.conflicts,
                r.happy_stats.conflicts,
            );
        }
    }
    Ok(())
}

fn cmd_minimize(
    input: PathBuf,
    out: PathBuf,
    snap_only: bool,
    seed: u64,
) -> Result<(), String> {
    let raw = fs::read_to_string(&input).map_err(|e| e.to_string())?;
    let inst: InstanceJson = serde_json::from_str(&raw).map_err(|e| e.to_string())?;
    let (ps, t0, t1) = inst.parse()?;
    let orig_n = ps.n;

    if let Some(parent) = out.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).map_err(|e| e.to_string())?;
        }
    }

    if snap_only {
        let snapped = compress_coordinates_preserving_order_type(&ps.points);
        let snapped_inst = InstanceJson {
            name: format!("{}_snapped", inst.name),
            points: snapped.iter().map(|p| p.to_arr()).collect(),
            t0: inst.t0,
            t_target: inst.t_target,
        };
        // Validate
        let _ = snapped_inst.parse()?;
        let json = serde_json::to_string_pretty(&snapped_inst).map_err(|e| e.to_string())?;
        fs::write(&out, json).map_err(|e| e.to_string())?;
        println!("Snapped coordinates (exact orient2d order type preserved) to {}", out.display());
        return Ok(());
    }

    let mut report = minimize_counterexample(&inst.name, ps, t0, t1, seed)?;
    report.original_n = orig_n;
    report.points_dropped = orig_n.saturating_sub(report.final_n);

    let json = serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?;
    fs::write(&out, json).map_err(|e| e.to_string())?;
    println!(
        "Minimized witness: n {} -> {} (-{}), ell* {} -> {}, max_coord {} -> {} | written to {}",
        report.original_n,
        report.final_n,
        report.points_dropped,
        report.original_ell,
        report.final_ell,
        report.original_max_coord,
        report.final_max_coord,
        out.display()
    );
    Ok(())
}

fn cmd_export_cert(
    input: PathBuf,
    ell: usize,
    no_lock_happy: bool,
    cnf_out: PathBuf,
    map_out: Option<PathBuf>,
    no_comments: bool,
    lrat_out: Option<PathBuf>,
    ascii_lrat: bool,
) -> Result<(), String> {
    let raw = fs::read_to_string(&input).map_err(|e| e.to_string())?;
    let inst: InstanceJson = serde_json::from_str(&raw).map_err(|e| e.to_string())?;
    let (ps, t0, t_target) = inst.parse()?;
    let lock_happy = !no_lock_happy;
    let cnf = build_cert_cnf(&ps, &t0, &t_target, ell, lock_happy);

    if let Some(parent) = cnf_out.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).map_err(|e| e.to_string())?;
        }
    }
    let dimacs = cnf.to_dimacs(&ps, !no_comments);
    fs::write(&cnf_out, dimacs).map_err(|e| e.to_string())?;
    println!(
        "Exported Certification CNF ({} vars, {} clauses, lock_happy={}, ell={}) to {}",
        cnf.num_vars,
        cnf.clauses.len(),
        lock_happy,
        ell,
        cnf_out.display()
    );

    if let Some(mp) = map_out {
        if let Some(parent) = mp.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).map_err(|e| e.to_string())?;
            }
        }
        let vmap = cnf.to_var_map_json(&ps);
        let json = serde_json::to_string_pretty(&vmap).map_err(|e| e.to_string())?;
        fs::write(&mp, json).map_err(|e| e.to_string())?;
        println!("Exported variable map JSON to {}", mp.display());
    }

    if let Some(lp) = lrat_out {
        if let Some(parent) = lp.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).map_err(|e| e.to_string())?;
            }
        }
        let res = run_cadical_lrat(&cnf_out, &lp, ascii_lrat, None, true)?;
        println!(
            "CaDiCaL LRAT result: {} (exit={}) | lrat={} | lrat_trim_verified={:?}",
            res.status, res.exit_code, res.lrat_path, res.lrat_trim_verified
        );
    }

    Ok(())
}

fn main() {
    let cli = Cli::parse();
    configure_rayon_pool(cli.threads);

    let result = match cli.command {
        Commands::VerifyBfs {
            count,
            seed,
            dump_cases,
        } => cmd_verify_bfs(count, seed, dump_cases),
        Commands::EvalJson {
            path,
            no_skip_trivial,
            include_witness,
            conflict_limit,
            time_limit_ms,
            out,
        } => cmd_eval_json(
            path,
            no_skip_trivial,
            include_witness,
            conflict_limit,
            time_limit_ms,
            out,
        ),
        Commands::Sweep {
            n_min,
            n_max,
            min_ell,
            trials,
            max_secs,
            seed,
            seeds,
            perturbations,
            artifacts_dir,
            near_miss_out,
            top_k,
            keep_going,
            conflict_limit,
            time_limit_ms,
        } => {
            let cfg = SweepConfig {
                n_min,
                n_max,
                min_ell,
                trials,
                max_secs,
                seed,
                seeds_input: seeds,
                perturbations_per_seed: perturbations,
                artifacts_dir,
                near_miss_out,
                top_k,
                stop_on_first: !keep_going,
                budget: SolveBudget {
                    conflict_limit: if conflict_limit == 0 {
                        None
                    } else {
                        Some(conflict_limit)
                    },
                    time_limit_ms: if time_limit_ms == 0 {
                        None
                    } else {
                        Some(time_limit_ms)
                    },
                },
            };
            run_sweep(&cfg).map(|s| {
                let hist_str: Vec<String> = s
                    .ell_hist
                    .iter()
                    .enumerate()
                    .filter(|&(_, &c)| c > 0)
                    .map(|(k, &c)| if k == 16 { format!(">=16:{}", c) } else { format!("{}:{}", k, c) })
                    .collect();
                println!(
                    "Sweep done in {:.2}s ({:.1} inst/s) | eval={} checked(ell>={})={} long4={} force={} nat={} budget={} cex={} top_fit={:.1}",
                    s.elapsed_secs,
                    (s.evaluated as f64) / s.elapsed_secs.max(0.001),
                    s.evaluated,
                    min_ell,
                    s.nontrivial_checked,
                    s.can_force_long_happy_break,
                    s.can_force_happy_break,
                    s.natural_breaks_happy,
                    s.budget_exceeded,
                    s.counterexamples_found,
                    s.top_fitness
                );
                println!("  ell* distribution: {{{}}}", hist_str.join(", "));
                if !s.witness_paths.is_empty() {
                    println!("  WITNESSES FROZEN: {:?}", s.witness_paths);
                }
            })
        }
        Commands::Evolve {
            n_min,
            n_max,
            min_ell,
            max_secs,
            generations,
            pop_size,
            children,
            seed,
            seeds,
            artifacts_dir,
            near_miss_out,
            top_k_save,
            keep_going,
            conflict_limit,
            time_limit_ms,
        } => {
            let cfg = EvolveConfig {
                n_min,
                n_max,
                min_ell,
                max_secs,
                generations,
                pop_size,
                children_per_gen: children,
                seed,
                seeds_input: seeds,
                artifacts_dir,
                near_miss_out,
                top_k_save,
                stop_on_first: !keep_going,
                budget: SolveBudget {
                    conflict_limit: if conflict_limit == 0 {
                        None
                    } else {
                        Some(conflict_limit)
                    },
                    time_limit_ms: if time_limit_ms == 0 {
                        None
                    } else {
                        Some(time_limit_ms)
                    },
                },
            };
            run_evolve(&cfg).map(|s| {
                let last_b = s.ell_hist.len().saturating_sub(1);
                let hist_str: Vec<String> = s
                    .ell_hist
                    .iter()
                    .enumerate()
                    .filter(|&(_, &c)| c > 0)
                    .map(|(k, &c)| if k == last_b { format!(">={}:{}", last_b, c) } else { format!("{}:{}", k, c) })
                    .collect();
                println!(
                    "Evolve done in {:.2}s ({:.1} inst/s) | eval={} checked(ell>={})={} long4={} force={} nat={} budget={} cex={} top_fit={:.1}",
                    s.elapsed_secs,
                    (s.evaluated as f64) / s.elapsed_secs.max(0.001),
                    s.evaluated,
                    min_ell,
                    s.nontrivial_checked,
                    s.can_force_long_happy_break,
                    s.can_force_happy_break,
                    s.natural_breaks_happy,
                    s.budget_exceeded,
                    s.counterexamples_found,
                    s.top_fitness
                );
                println!("  ell* distribution: {{{}}}", hist_str.join(", "));
                if !s.witness_paths.is_empty() {
                    println!("  WITNESSES FROZEN: {:?}", s.witness_paths);
                }
            })
        }
        Commands::Construct {
            n_min,
            n_max,
            ell_min,
            ell_max,
            trials,
            max_secs,
            seed,
            artifacts_dir,
            near_miss_out,
            top_k,
            keep_going,
            conflict_limit,
            time_limit_ms,
        } => {
            let cfg = ConstructConfig {
                n_min,
                n_max,
                ell_min,
                ell_max,
                trials,
                max_secs,
                seed,
                artifacts_dir,
                near_miss_out,
                top_k,
                stop_on_first: !keep_going,
                budget: SolveBudget {
                    conflict_limit: if conflict_limit == 0 {
                        None
                    } else {
                        Some(conflict_limit)
                    },
                    time_limit_ms: if time_limit_ms == 0 {
                        None
                    } else {
                        Some(time_limit_ms)
                    },
                },
            };
            run_construct(&cfg).map(|s| {
                let hist_str: Vec<String> = s
                    .ell_hist
                    .iter()
                    .enumerate()
                    .filter(|&(_, &c)| c > 0)
                    .map(|(k, &c)| {
                        if k == 16 {
                            format!(">=16:{}", c)
                        } else {
                            format!("{}:{}", k, c)
                        }
                    })
                    .collect();
                println!(
                    "Construct done in {:.2}s ({:.1} paths/s) | valid_paths={} core_hits={} crit_nontriv_hits={} budget={} cex={} top_fit={:.1}",
                    s.elapsed_secs,
                    (s.evaluated as f64) / s.elapsed_secs.max(0.001),
                    s.evaluated,
                    s.can_force_happy_break,
                    s.can_force_long_happy_break,
                    s.budget_exceeded,
                    s.counterexamples_found,
                    s.top_fitness
                );
                println!("  L distribution: {{{}}}", hist_str.join(", "));
            })
        }
        Commands::ConstructDpd {
            n_min,
            n_max,
            ell_min,
            ell_max,
            trials,
            max_secs,
            seed,
            artifacts_dir,
            near_miss_out,
            top_k,
            keep_going,
            conflict_limit,
            time_limit_ms,
        } => {
            let cfg = DpdConfig {
                n_min,
                n_max,
                ell_min,
                ell_max,
                trials,
                max_secs,
                seed,
                artifacts_dir,
                near_miss_out,
                top_k,
                stop_on_first: !keep_going,
                budget: SolveBudget {
                    conflict_limit: if conflict_limit == 0 {
                        None
                    } else {
                        Some(conflict_limit)
                    },
                    time_limit_ms: if time_limit_ms == 0 {
                        None
                    } else {
                        Some(time_limit_ms)
                    },
                },
            };
            run_construct_dpd(&cfg).map(|s| {
                let last_b = s.ell_hist.len().saturating_sub(1);
                let hist_str: Vec<String> = s
                    .ell_hist
                    .iter()
                    .enumerate()
                    .filter(|&(_, &c)| c > 0)
                    .map(|(k, &c)| {
                        if k == last_b {
                            format!(">={}:{}", last_b, c)
                        } else {
                            format!("{}:{}", k, c)
                        }
                    })
                    .collect();
                let vp = s.valid_paths.max(1) as f64;
                println!(
                    "ConstructDpd done in {:.2}s ({:.1} paths/s) | valid_paths={} | low_hull(h<=5)={} ({:.1}%) | reflex_unlock={} ({:.1}%) | chi_max>=4={} ({:.1}%) | detached={} ({:.1}%) | full_dpd={} ({:.1}%) | staggered={} | core_hits={} | crit_nontriv={} | crit_unentailed={} | budget={} | cex={} | top_fit={:.1}",
                    s.elapsed_secs,
                    (s.valid_paths as f64) / s.elapsed_secs.max(0.001),
                    s.valid_paths,
                    s.low_hull_count,
                    100.0 * (s.low_hull_count as f64) / vp,
                    s.reflex_unlock_count,
                    100.0 * (s.reflex_unlock_count as f64) / vp,
                    s.chi_ge4_count,
                    100.0 * (s.chi_ge4_count as f64) / vp,
                    s.fully_detached_count,
                    100.0 * (s.fully_detached_count as f64) / vp,
                    s.dpd_full_count,
                    100.0 * (s.dpd_full_count as f64) / vp,
                    s.staggered_count,
                    s.core_hits,
                    s.crit_nontriv_hits,
                    s.crit_unentailed_hits,
                    s.budget_exceeded,
                    s.counterexamples_found,
                    s.top_fitness
                );
                println!("  L distribution: {{{}}}", hist_str.join(", "));
                if !s.witness_paths.is_empty() {
                    println!("  WITNESSES FROZEN: {:?}", s.witness_paths);
                }
            })
        }
        Commands::AllpairsBfs {
            n_min,
            n_max,
            min_ell,
            min_diam,
            max_tris,
            max_edges,
            max_secs,
            phase_a_max_secs,
            tag,
            seed,
            artifacts_dir,
            summary_out,
            keep_going,
        } => {
            let cfg = AllPairsConfig {
                n_min,
                n_max,
                min_ell,
                min_diam: min_diam.unwrap_or(min_ell),
                max_tris,
                max_edges,
                max_secs: if max_secs == 0 { None } else { Some(max_secs) },
                phase_a_max_secs,
                seed,
                witness_tag: tag,
                artifacts_dir,
                summary_out,
                stop_on_first: !keep_going,
            };
            run_allpairs_campaign(&cfg).map(|s| {
                let mut diam_pairs: Vec<(usize, u8)> = s.max_diam_by_n.into_iter().collect();
                diam_pairs.sort_by_key(|x| x.0);
                let free_str: Vec<String> = s
                    .free_dist_hist
                    .iter()
                    .enumerate()
                    .filter(|&(_, &c)| c > 0)
                    .map(|(k, &c)| if k == 12 { format!(">=12:{}", c) } else { format!("{}:{}", k, c) })
                    .collect();
                let happy_str: Vec<String> = s
                    .happy_checked_hist
                    .iter()
                    .enumerate()
                    .filter(|&(_, &c)| c > 0)
                    .map(|(k, &c)| if k == 12 { format!(">=12:{}", c) } else { format!("{}:{}", k, c) })
                    .collect();
                println!(
                    "\nAllpairsBfs done in {:.2}s | attempted={} | exceeded_cap={} | low_diam_skipped={} | checked_sets={} | unordered_pairs={} ({:.2}M/s) | ge{}_happy_checked={} | cex={}",
                    s.elapsed_secs,
                    s.point_sets_attempted,
                    s.point_sets_exceeded_cap,
                    s.point_sets_low_diam_skipped,
                    s.point_sets_exhaustively_checked,
                    s.total_unordered_pairs,
                    (s.total_unordered_pairs as f64) / (1e6 * s.elapsed_secs.max(0.001)),
                    min_ell,
                    s.total_ge_min_ell_happy_checked,
                    s.counterexamples_found
                );
                println!("  max_diam_by_n: {:?}", diam_pairs);
                println!("  free_dist_hist:  {{{}}}", free_str.join(", "));
                println!("  happy_ge{}_hist: {{{}}}", min_ell, happy_str.join(", "));
                if !s.witness_paths.is_empty() {
                    println!("  WITNESSES FROZEN: {:?}", s.witness_paths);
                }
            })
        }
        Commands::CheckEshc {
            n_min,
            n_max,
            ell_min,
            ell_max,
            trials,
            max_secs,
            seed,
            archives,
            artifacts_dir,
            summary_out,
            keep_going,
            conflict_limit,
            time_limit_ms,
        } => {
            let cfg = EshcConfig {
                n_min,
                n_max,
                ell_min,
                ell_max,
                trials,
                max_secs: if max_secs == 0 { None } else { Some(max_secs) },
                seed,
                archive_inputs: archives,
                artifacts_dir,
                summary_out,
                stop_on_first: !keep_going,
                budget: SolveBudget {
                    conflict_limit: if conflict_limit == 0 {
                        None
                    } else {
                        Some(conflict_limit)
                    },
                    time_limit_ms: if time_limit_ms == 0 {
                        None
                    } else {
                        Some(time_limit_ms)
                    },
                },
            };
            run_eshc_campaign(&cfg).map(|s| {
                let chi_str: Vec<String> = s
                    .chi_max_hist
                    .iter()
                    .enumerate()
                    .filter(|&(_, &c)| c > 0)
                    .map(|(k, &c)| if k == 20 { format!(">=20:{}", c) } else { format!("{}:{}", k, c) })
                    .collect();
                let drop_str: Vec<String> = s
                    .max_drop_hist
                    .iter()
                    .enumerate()
                    .filter(|&(_, &c)| c > 0)
                    .map(|(k, &c)| if k == 12 { format!(">=12:{}", c) } else { format!("{}:{}", k, c) })
                    .collect();
                let rate = 100.0 * (s.total_passed as f64) / (s.total_sleeves_tested.max(1) as f64);
                println!(
                    "\nCheckEshc done in {:.2}s ({:.1} sleeves/s) | total={} (arch={}, synth={}) | passed={} ({:.3}%) | budget={} | ESHC_CE={}",
                    s.elapsed_secs,
                    (s.total_sleeves_tested as f64) / s.elapsed_secs.max(0.001),
                    s.total_sleeves_tested,
                    s.archive_sleeves_tested,
                    s.synth_sleeves_tested,
                    s.total_passed,
                    rate,
                    s.total_budget_exceeded,
                    s.eshc_counterexamples
                );
                println!(
                    "  chi>=6={} chi>=8={} chi>=10={} chi>=12={} max_chi={} | drop>=3={} max_drop={} | consec>=5={} max_consec={} max_ell={}",
                    s.chi_ge6_count,
                    s.chi_ge8_count,
                    s.chi_ge10_count,
                    s.chi_ge12_count,
                    s.max_chi_seen,
                    s.sharp_drop_ge3_count,
                    s.max_drop_seen,
                    s.consec_ge5_count,
                    s.max_consec_seen,
                    s.max_ell_seen
                );
                println!("  chi_max_hist:  {{{}}}", chi_str.join(", "));
                println!("  max_drop_hist: {{{}}}", drop_str.join(", "));
                if !s.ce_paths.is_empty() {
                    println!("  ESHC COUNTEREXAMPLES FROZEN: {:?}", s.ce_paths);
                }
            })
        }
        Commands::ZipperHunt {
            k_min,
            k_max,
            sweep_trials,
            max_secs,
            seed,
            seeds,
            artifacts_dir,
            near_miss_out,
            conflict_limit,
            time_limit_ms,
        } => {
            let cfg = ZipperCampaignConfig {
                k_min,
                k_max,
                sweep_trials,
                max_secs,
                seed,
                extra_seeds: seeds,
                artifacts_dir,
                near_miss_out,
                budget: SolveBudget {
                    conflict_limit: if conflict_limit == 0 {
                        None
                    } else {
                        Some(conflict_limit)
                    },
                    time_limit_ms: if time_limit_ms == 0 {
                        None
                    } else {
                        Some(time_limit_ms)
                    },
                },
            };
            run_zipper_campaign(&cfg).map(|s| {
                let last_b = s.ell_hist.len().saturating_sub(1);
                let hist_str: Vec<String> = s
                    .ell_hist
                    .iter()
                    .enumerate()
                    .filter(|&(_, &c)| c > 0)
                    .map(|(k, &c)| if k == last_b { format!(">={}:{}", last_b, c) } else { format!("{}:{}", k, c) })
                    .collect();
                println!(
                    "ZipperHunt done in {:.2}s | eval={} checked(ell>=6)={} long5={} budget={} cex={} top_fit={:.1}",
                    s.elapsed_secs,
                    s.evaluated,
                    s.nontrivial_checked,
                    s.can_force_long_happy_break,
                    s.budget_exceeded,
                    s.counterexamples_found,
                    s.top_fitness
                );
                println!("  ell* distribution: {{{}}}", hist_str.join(", "));
                if !s.witness_paths.is_empty() {
                    println!("  WITNESSES FROZEN: {:?}", s.witness_paths);
                }
            })
        }
        Commands::DiagCore {
            paths,
            min_ell,
            conflict_limit,
            time_limit_ms,
            top,
        } => cmd_diag_core(paths, min_ell, conflict_limit, time_limit_ms, top),
        Commands::Minimize {
            input,
            out,
            snap_only,
            seed,
        } => cmd_minimize(input, out, snap_only, seed),
        Commands::ExportCert {
            input,
            ell,
            no_lock_happy,
            cnf_out,
            map_out,
            no_comments,
            lrat_out,
            ascii_lrat,
        } => cmd_export_cert(
            input,
            ell,
            no_lock_happy,
            cnf_out,
            map_out,
            no_comments,
            lrat_out,
            ascii_lrat,
        ),
    };

    if let Err(err) = result {
        eprintln!("ERROR: {}", err);
        std::process::exit(1);
    }
}
