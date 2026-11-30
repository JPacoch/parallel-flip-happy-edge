import { existsSync, mkdirSync, copyFileSync, writeFileSync } from 'node:fs';
import { resolve, dirname } from 'node:path';
import { execSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const siteRoot = fileURLToPath(new URL('..', import.meta.url));
const repoRoot = resolve(siteRoot, '..');

interface CopyEntry {
  from: string;
  to: string;
  label: string;
}

const copies: CopyEntry[] = [
  {
    from: resolve(repoRoot, 'artifacts/witness_minimized.json'),
    to: resolve(siteRoot, 'src/data/witness.json'),
    label: 'witness JSON',
  },
  {
    from: resolve(repoRoot, 'artifacts/zipper_scaling_table.json'),
    to: resolve(siteRoot, 'src/data/scaling.json'),
    label: 'Half-Zipper scaling table',
  },
  {
    from: resolve(repoRoot, 'artifacts/witness_minimized_steps.svg'),
    to: resolve(siteRoot, 'public/figures/witness_minimized_steps.svg'),
    label: '14-point overview SVG',
  },
  {
    from: resolve(repoRoot, 'artifacts/witness_zipper_clean_k6_steps.svg'),
    to: resolve(siteRoot, 'public/figures/witness_zipper_clean_k6_steps.svg'),
    label: 'Half-Zipper k=6 SVG',
  },
  {
    from: resolve(repoRoot, 'paper/main.pdf'),
    to: resolve(siteRoot, 'public/paper.pdf'),
    label: 'manuscript PDF',
  },
  {
    from: resolve(repoRoot, 'artifacts/theory_notes.md'),
    to: resolve(siteRoot, 'src/content/notes/convex-position.md'),
    label: 'note: convex-position',
  },
  {
    from: resolve(repoRoot, 'artifacts/ell5_analysis.md'),
    to: resolve(siteRoot, 'src/content/notes/ell5-bound.md'),
    label: 'note: ell5-bound',
  },
  {
    from: resolve(repoRoot, 'artifacts/ell6_blueprint.md'),
    to: resolve(siteRoot, 'src/content/notes/ell6-rigidity.md'),
    label: 'note: ell6-rigidity',
  },
  {
    from: resolve(repoRoot, 'artifacts/conflict_serialization.md'),
    to: resolve(siteRoot, 'src/content/notes/conflict-serialization.md'),
    label: 'note: conflict-serialization',
  },
  {
    from: resolve(repoRoot, 'artifacts/eshc_proof_or_break.md'),
    to: resolve(siteRoot, 'src/content/notes/eshc-degree-pumping.md'),
    label: 'note: eshc-degree-pumping',
  },
  {
    from: resolve(repoRoot, 'LAB_LOG.md'),
    to: resolve(siteRoot, 'src/content/notes/lab-log.md'),
    label: 'note: lab-log',
  },
];

let synced = 0;
let preserved = 0;

for (const entry of copies) {
  mkdirSync(dirname(entry.to), { recursive: true });
  if (existsSync(entry.from)) {
    copyFileSync(entry.from, entry.to);
    synced++;
  } else if (existsSync(entry.to)) {
    preserved++;
  } else {
    console.warn(`[sync-assets] warning: neither source nor fallback exists for ${entry.label}`);
  }
}

// Record git metadata fallback only when running inside a git checkout (and never
// overwrite with stale git state if CI provides a newer VERCEL_GIT_COMMIT_SHA / COMMIT_REF).
const gitMetaPath = resolve(siteRoot, 'src/data/git-meta.json');
const envSha =
  process.env.VERCEL_GIT_COMMIT_SHA?.trim() ||
  process.env.COMMIT_REF?.trim() ||
  process.env.GITHUB_SHA?.trim() ||
  '';

if (!envSha) {
  try {
    const sha = execSync('git rev-parse HEAD', { cwd: siteRoot, stdio: ['ignore', 'pipe', 'ignore'] })
      .toString()
      .trim();
    const isoDate = execSync('git log -1 --format=%cI', { cwd: siteRoot, stdio: ['ignore', 'pipe', 'ignore'] })
      .toString()
      .trim();
    const shortDate = isoDate.slice(0, 10);
    if (/^[0-9a-f]{40}$/i.test(sha)) {
      mkdirSync(dirname(gitMetaPath), { recursive: true });
      writeFileSync(
        gitMetaPath,
        JSON.stringify({ sha, shortSha: sha.slice(0, 7), isoDate, shortDate }, null, 2) + '\n',
        'utf-8',
      );
    }
  } catch {
    // Outside git (e.g., isolated build container): keep committed git-meta.json
  }
}

console.log(`[sync-assets] synced ${synced} files from repo root (${preserved} kept from site/ snapshot).`);
