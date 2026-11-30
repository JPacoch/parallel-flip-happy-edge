import { execSync } from 'node:child_process';
import gitMetaFallback from '../data/git-meta.json';

export const REPO_OWNER = 'JPacoch';
export const REPO_NAME = 'parallel-flip-happy-edge';
export const REPO_URL = `https://github.com/${REPO_OWNER}/${REPO_NAME}`;

export const SITE_URL = (process.env.SITE_URL || 'https://happy-edge.jakubpacocha.com').replace(/\/+$/, '');
export const ZENODO_DOI = '10.5281/zenodo.24599174';
export const ZENODO_URL = `https://doi.org/${ZENODO_DOI}`;

export const BIBTEX = `@misc{pacocha2026parallelhappyedge,
  author       = {Jakub Pacocha},
  title        = {Disproof of the Parallel-Flip Happy Edge Conjecture for Planar Triangulations},
  year         = {2026},
  howpublished = {Preprint and Lean 4 formalization},
  doi          = {${ZENODO_DOI}},
  url          = {${ZENODO_URL}}
}`;

export const AUTHOR = {
  name: 'Jakub Pacocha',
  affiliation: 'Independent Researcher',
  email: 'pacochp@gmail.com',
  website: 'https://www.jakubpacocha.com/',
  orcid: '0000-0003-2514-2139',
  orcidUrl: 'https://orcid.org/0000-0003-2514-2139',
  arxivAuthor: 'JPacocha',
};

export interface GitProvenance {
  sha: string;
  shortSha: string;
  isoDate: string;
  shortDate: string;
  isPinnedSha: boolean;
  commitUrl: string;
}

function tryGit(cmd: string): string {
  try {
    return execSync(cmd, { stdio: ['ignore', 'pipe', 'ignore'] })
      .toString()
      .trim();
  } catch {
    return '';
  }
}

function resolveGitProvenance(): GitProvenance {
  // 1. Always prefer live CI/hosting commit SHA (Vercel, Netlify, GitHub Actions)
  const envSha =
    process.env.VERCEL_GIT_COMMIT_SHA?.trim() ||
    process.env.COMMIT_REF?.trim() ||
    process.env.GITHUB_SHA?.trim() ||
    '';

  // 2. Otherwise query live local git HEAD (updates automatically on every commit)
  const localHeadSha = tryGit('git rev-parse HEAD');

  const sha = envSha || localHeadSha || gitMetaFallback.sha || 'main';
  const isPinnedSha = /^[0-9a-f]{7,40}$/i.test(sha);
  const shortSha = isPinnedSha ? sha.slice(0, 7) : sha;

  // Resolve commit date strictly for THIS exact SHA (never show a stale fallback date!)
  let isoDate = '';
  if (isPinnedSha) {
    // Query exact commit timestamp if available in local .git history
    isoDate = tryGit(`git show -s --format=%cI ${sha}`);
  }
  if (!isoDate && isPinnedSha && gitMetaFallback.sha && sha.toLowerCase() === gitMetaFallback.sha.toLowerCase()) {
    isoDate = gitMetaFallback.isoDate || '';
  }

  const shortDate = /^\d{4}-\d{2}-\d{2}/.test(isoDate) ? isoDate.slice(0, 10) : '';
  const commitUrl = isPinnedSha ? `${REPO_URL}/commit/${sha}` : `${REPO_URL}/commits/main`;

  return {
    sha,
    shortSha,
    isoDate,
    shortDate,
    isPinnedSha,
    commitUrl,
  };
}

export const GIT: GitProvenance = resolveGitProvenance();

/**
 * Link to a file in the GitHub repository pinned to the build-time git commit SHA.
 */
export function ghBlob(relPath: string, lineAnchor?: string): string {
  const clean = relPath.replace(/^\/+/, '');
  const ref = GIT.isPinnedSha ? GIT.sha : 'main';
  const suffix = lineAnchor ? `#${lineAnchor}` : '';
  return `${REPO_URL}/blob/${ref}/${clean}${suffix}`;
}

export function ghTree(relPath: string): string {
  const clean = relPath.replace(/^\/+/, '');
  const ref = GIT.isPinnedSha ? GIT.sha : 'main';
  return `${REPO_URL}/tree/${ref}/${clean}`;
}
