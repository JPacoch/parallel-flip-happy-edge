#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT_DIR"

FAST_MODE=0
BUILD_TOOLS=0

usage() {
  cat <<'EOF'
Usage: ./reproduce.sh [OPTIONS]

Runs all verification pillars for the Disproof of Conjecture 3 (SoCG 2026):
  Pillar 1: Rust unit tests, witness check, bit-identical Cert CNF export,
            CaDiCaL 3.1.0 (--lrat --no-binary --no-factor) + lrat-trim verification.
  Pillar 2: Independent Python exact-int pytest + witness verification on the
            minimized 14-point champion and clean k=6 Half-Zipper witness.
  Pillar 3: Lean 4 (v4.30.0, Mathlib-free) forbidden-keyword audit, `lake build`,
            and exact `#print axioms` check on `parallel_happy_edge_conjecture_false`.

Options:
  --fast          Skip Pillar 3 (Lean 4 `lake build` and axiom check).
  --build-tools   Clone and compile CaDiCaL 3.1.0 and lrat-trim into ./tools/ if missing.
  -h, --help      Show this help message.
EOF
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --fast)        FAST_MODE=1; shift ;;
    --build-tools) BUILD_TOOLS=1; shift ;;
    -h|--help)     usage; exit 0 ;;
    *)             echo "Unknown option: $1" >&2; usage >&2; exit 2 ;;
  esac
done

NPROC="$(nproc 2>/dev/null || echo 4)"
THREADS=$(( NPROC > 2 ? NPROC - 2 : 1 ))

TMPDIR_WORK="$(mktemp -d "${TMPDIR:-/tmp}/reproduce_happy_edge.XXXXXX")"
trap 'rm -rf "$TMPDIR_WORK"' EXIT

banner() {
  echo
  echo "======================================================================"
  echo " $1"
  echo "======================================================================"
}

# ----------------------------------------------------------------------
# Optional: Build pinned CaDiCaL 3.1.0 & lrat-trim into ./tools/
# ----------------------------------------------------------------------
CADICAL_COMMIT="e4d9bd93af444c6575a908a24da2c4130cb2a1c7"
LRAT_TRIM_COMMIT="423194927df747528d5b7364806b5b77b2660c12"

clone_pinned() {
  local repo_url="$1" dest="$2" commit="$3"
  if [[ ! -d "$dest/.git" ]]; then
    mkdir -p "$dest"
    git -C "$dest" init -q
    git -C "$dest" remote add origin "$repo_url"
  fi
  if [[ "$(git -C "$dest" rev-parse HEAD 2>/dev/null || true)" != "$commit" ]]; then
    git -C "$dest" fetch --depth 1 origin "$commit"
    git -C "$dest" checkout -q --detach "$commit"
  fi
}

if [[ "$BUILD_TOOLS" -eq 1 ]]; then
  banner "Setup: Building pinned CaDiCaL & lrat-trim into ./tools/ (-j${THREADS})"
  mkdir -p tools/bin
  if [[ ! -f tools/cadical/build/libcadical.a || ! -x tools/cadical/build/cadical ]]; then
    clone_pinned "https://github.com/arminbiere/cadical.git" "tools/cadical" "$CADICAL_COMMIT"
    (cd tools/cadical && ./configure && make -j"$THREADS")
  fi
  ln -sf ../cadical/build/cadical tools/bin/cadical

  if [[ ! -x tools/lrat-trim/lrat-trim ]]; then
    clone_pinned "https://github.com/arminbiere/lrat-trim.git" "tools/lrat-trim" "$LRAT_TRIM_COMMIT"
    (cd tools/lrat-trim && ./configure && make -j"$THREADS")
  fi
  ln -sf ../lrat-trim/lrat-trim tools/bin/lrat-trim

  echo "CaDiCaL:   $(./tools/bin/cadical --version) ($(git -C tools/cadical rev-parse --short HEAD))"
  echo "lrat-trim: $(./tools/bin/lrat-trim --version) ($(git -C tools/lrat-trim rev-parse --short HEAD))"
fi

# ----------------------------------------------------------------------
# Pillar 1: Rust Engine, Fresh Cert CNF Parity, CaDiCaL LRAT & lrat-trim
# ----------------------------------------------------------------------
banner "Pillar 1: Rust Engine + Cert CNF Parity + CaDiCaL LRAT + lrat-trim"

if [[ ! -f tools/cadical/build/libcadical.a || ! -x tools/bin/cadical || ! -x tools/bin/lrat-trim ]]; then
  echo "ERROR: Missing ./tools/ binaries (CaDiCaL / lrat-trim)." >&2
  echo "Re-run with: ./reproduce.sh --build-tools" >&2
  exit 1
fi

cargo test --manifest-path rust-hunter/Cargo.toml -j "$THREADS" --quiet
echo "[OK] Rust unit tests passed."

cargo build --release --manifest-path rust-hunter/Cargo.toml -j "$THREADS" --quiet
RUST_BIN="./rust-hunter/target/release/rust-hunter"

EVAL_OUT="$($RUST_BIN eval-json --threads 1 artifacts/witness_minimized.json)"
echo "$EVAL_OUT"
if ! grep -q "COUNTEREXAMPLE FOUND" <<<"$EVAL_OUT"; then
  echo "ERROR: rust-hunter eval-json did not confirm counterexample!" >&2
  exit 1
fi
echo "[OK] Rust differential SAT oracle confirmed n=14, ell*=8 counterexample."

FRESH_CNF="$TMPDIR_WORK/witness_minimized_cert.cnf"
FRESH_LRAT="$TMPDIR_WORK/witness_minimized_cert.lrat"
FRESH_TRIM="$TMPDIR_WORK/witness_minimized_trimmed.lrat"

"$RUST_BIN" export-cert --ell 8 --no-comments --cnf-out "$FRESH_CNF" artifacts/witness_minimized.json >/dev/null
cmp -s "$FRESH_CNF" artifacts/witness_minimized_cert.cnf
echo "[OK] Fresh export-cert CNF matches artifacts/witness_minimized_cert.cnf byte-for-byte."

set +e
./tools/bin/cadical -q --lrat --no-binary --no-factor "$FRESH_CNF" "$FRESH_LRAT" >"$TMPDIR_WORK/cadical.out" 2>&1
CADICAL_RC=$?
set -e
if [[ "$CADICAL_RC" -ne 20 ]]; then
  cat "$TMPDIR_WORK/cadical.out" >&2
  echo "ERROR: CaDiCaL expected exit code 20 (UNSAT), got $CADICAL_RC" >&2
  exit 1
fi
echo "[OK] CaDiCaL $(./tools/bin/cadical --version) proved UNSAT (exit 20) with --lrat --no-binary --no-factor."

set +e
./tools/bin/lrat-trim "$FRESH_CNF" "$FRESH_LRAT" "$FRESH_TRIM" -a >"$TMPDIR_WORK/lrat_trim_fresh.out" 2>&1
TRIM_RC=$?
set -e
if [[ "$TRIM_RC" -ne 20 ]] || ! grep -q "^s VERIFIED" "$TMPDIR_WORK/lrat_trim_fresh.out"; then
  cat "$TMPDIR_WORK/lrat_trim_fresh.out" >&2
  echo "ERROR: lrat-trim failed on freshly generated LRAT (exit $TRIM_RC)" >&2
  exit 1
fi
echo "[OK] lrat-trim verified freshly generated & trimmed LRAT proof (s VERIFIED, exit 20)."

set +e
./tools/bin/lrat-trim artifacts/witness_minimized_cert.cnf lean-cert/certs/witness_minimized_trimmed.lrat >"$TMPDIR_WORK/lrat_trim_lean.out" 2>&1
LEAN_TRIM_RC=$?
set -e
if [[ "$LEAN_TRIM_RC" -ne 20 ]] || ! grep -q "^s VERIFIED" "$TMPDIR_WORK/lrat_trim_lean.out"; then
  cat "$TMPDIR_WORK/lrat_trim_lean.out" >&2
  echo "ERROR: lrat-trim failed on lean-cert/certs/witness_minimized_trimmed.lrat (exit $LEAN_TRIM_RC)" >&2
  exit 1
fi
echo "[OK] lrat-trim verified lean-cert/certs/witness_minimized_trimmed.lrat (s VERIFIED, exit 20)."

# ----------------------------------------------------------------------
# Pillar 2: Independent Python Exact-Integer Verification Lab
# ----------------------------------------------------------------------
banner "Pillar 2: Independent Python Exact-Integer Verification (PySAT)"

if [[ ! -x py-lab/.venv/bin/python ]]; then
  if command -v uv >/dev/null 2>&1; then
    (cd py-lab && uv sync)
  else
    echo "ERROR: py-lab/.venv missing and 'uv' not found in PATH." >&2
    exit 1
  fi
fi

py-lab/.venv/bin/pytest -q py-lab/test_verify.py
echo "[OK] Independent Python pytest suite passed."

MPLBACKEND=Agg py-lab/.venv/bin/python py-lab/verify_independent.py \
  --verify-witness artifacts/witness_minimized.json --find-d-happy
echo "[OK] Minimized n=14, ell*=8 < 9 champion verified independently in Python."

MPLBACKEND=Agg py-lab/.venv/bin/python py-lab/verify_independent.py \
  --verify-witness artifacts/witness_zipper_clean_k6_n16.json --find-d-happy
echo "[OK] Clean single-broken-edge k=6 Half-Zipper (n=16, ell*=11 < 12) verified independently in Python."

# ----------------------------------------------------------------------
# Pillar 3: Zero-Sorry Lean 4 Kernel Certification & Axiom Audit
# ----------------------------------------------------------------------
if [[ "$FAST_MODE" -eq 1 ]]; then
  banner "Pillar 3: Lean 4 Kernel Certification [SKIPPED via --fast]"
else
  banner "Pillar 3: Lean 4 (v4.30.0) Kernel Build, Keyword Audit & Axiom Check"

  LAKE_BIN=""
  if command -v lake >/dev/null 2>&1; then
    LAKE_BIN="$(command -v lake)"
  elif [[ -x "${HOME}/.elan/bin/lake" ]]; then
    LAKE_BIN="${HOME}/.elan/bin/lake"
    export PATH="${HOME}/.elan/bin:${PATH}"
  else
    echo "ERROR: 'lake' not found in PATH or ~/.elan/bin/lake." >&2
    exit 1
  fi

  # Strip Lean line/block comments and verify zero forbidden keywords in code
  python3 - <<'PY'
import re
from pathlib import Path

forbidden = re.compile(r'\b(sorry|axiom|native_decide|unsafe|implemented_by|extern|admit|ofReduceBool|trustCompiler)\b')

def strip_lean_comments(src: str) -> str:
    out, i, n, depth = [], 0, len(src), 0
    in_str = False
    while i < n:
        if depth == 0 and not in_str and src[i:i+2] == '--':
            while i < n and src[i] != '\n':
                i += 1
            continue
        if not in_str and src[i:i+2] == '/-':
            depth += 1
            i += 2
            continue
        if depth > 0 and src[i:i+2] == '-/':
            depth -= 1
            i += 2
            continue
        if depth == 0:
            ch = src[i]
            if ch == '"' and (i == 0 or src[i-1] != '\\'):
                in_str = not in_str
            out.append(ch)
        i += 1
    return ''.join(out)

hits = []
for p in sorted(Path('lean-cert/ParallelHappyEdge').glob('*.lean')):
    clean = strip_lean_comments(p.read_text(encoding='utf-8'))
    for lineno, line in enumerate(clean.splitlines(), 1):
        m = forbidden.search(line)
        if m:
            hits.append(f"{p}:{lineno}: {m.group(0)}: {line.strip()}")

if hits:
    raise SystemExit("Forbidden Lean keywords found in code:\n" + "\n".join(hits))
print("[OK] Lean code audit: 0 occurrences of sorry/axiom/native_decide/unsafe/extern/admit.")
PY

  (cd lean-cert && "$LAKE_BIN" build)
  echo "[OK] Lean 4 lake build succeeded."

  AXIOM_FILE="$TMPDIR_WORK/check_axioms.lean"
  cat >"$AXIOM_FILE" <<'EOF'
import ParallelHappyEdge.Counterexample
#print axioms ParallelHappyEdge.parallel_happy_edge_conjecture_false
EOF

  AXIOM_OUT="$(cd lean-cert && "$LAKE_BIN" env lean "$AXIOM_FILE")"
  echo "$AXIOM_OUT"
  EXPECTED_AXIOMS="'ParallelHappyEdge.parallel_happy_edge_conjecture_false' depends on axioms: [propext, Classical.choice, Quot.sound]"
  if ! grep -Fxq "$EXPECTED_AXIOMS" <<<"$AXIOM_OUT"; then
    echo "ERROR: Unexpected axiom list!" >&2
    echo "Expected: $EXPECTED_AXIOMS" >&2
    exit 1
  fi
  echo "[OK] Exact standard Lean axioms verified: [propext, Classical.choice, Quot.sound]."
fi

# ----------------------------------------------------------------------
# Pillar 4: Final Summary Banner
# ----------------------------------------------------------------------
banner "ALL VERIFICATION PILLARS PASSED"
echo "  Pillar 1 (Rust + Cert CNF + CaDiCaL 3.1.0 LRAT + lrat-trim): PASS"
echo "  Pillar 2 (Independent Python Exact-Int + PySAT Verifier):    PASS"
if [[ "$FAST_MODE" -eq 1 ]]; then
  echo "  Pillar 3 (Lean 4 Kernel Proof + Axiom Check):                SKIPPED (--fast)"
else
  echo "  Pillar 3 (Lean 4 Kernel Proof + Axiom Check):                PASS"
fi
echo "======================================================================"
