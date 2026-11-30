import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { unified } from 'unified';
import remarkParse from 'remark-parse';
import remarkGfm from 'remark-gfm';
import remarkMath from 'remark-math';
import remarkRehype from 'remark-rehype';
import rehypeSlug from 'rehype-slug';
import rehypeKatex from 'rehype-katex';
import rehypeStringify from 'rehype-stringify';

export interface NoteMeta {
  slug: string;
  navTitle: string;
  pageTitle: string;
  subtitle: string;
  sourcePath: string;
  localFile: string;
  category: string;
}

export const NOTES: NoteMeta[] = [
  {
    slug: 'convex-position',
    navTitle: 'Convex position (Thm. 1)',
    pageTitle: 'Convex Position & Small-Distance Gadget Theory',
    subtitle:
      'Complete proof of Theorem 1 (unconditional happy-edge preservation in strictly convex position via Sleator–Tarjan–Thurston contraction), Theorem B (ℓ ≤ 4), and initial search geometry analysis.',
    sourcePath: 'artifacts/theory_notes.md',
    localFile: 'convex-position.md',
    category: 'Theory Memo',
  },
  {
    slug: 'ell5-bound',
    navTitle: 'Short distances ℓ ≤ 5 (Thm. 2)',
    pageTitle: 'Short Parallel Distances ℓ ≤ 5 (Crossing-Sleeve Calculus)',
    subtitle:
      'Exhaustive Crossing-Sleeve Calculus proof of Theorem 2 (Conjecture 3 holds unconditionally whenever d_p^free ≤ 5) and constructive 169/169 stress-test verification.',
    sourcePath: 'artifacts/ell5_analysis.md',
    localFile: 'ell5-bound.md',
    category: 'Theory Memo',
  },
  {
    slug: 'ell6-rigidity',
    navTitle: 'ℓ = 6 sleeve & GP rigidity',
    pageTitle: 'ℓ = 6 Sleeve Escape Blueprint & General-Position Rigidity',
    subtitle:
      'Exact sleeve profile analysis at ℓ = 6, why simple escape blueprints collapse under general-position rigidity, and the first formulation of the Empty Sleeve-Half Reduction.',
    sourcePath: 'artifacts/ell6_blueprint.md',
    localFile: 'ell6-rigidity.md',
    category: 'Theory Memo',
  },
  {
    slug: 'conflict-serialization',
    navTitle: 'Triangle-conflict serialization',
    pageTitle: 'Triangle-Conflict Serialization & Dynamic Ear-Clipping',
    subtitle:
      'Structural analysis of triangle-disjointness bottlenecks inside crossing sleeves and how serialization conflicts map to dynamic simple-polygon ear-clipping.',
    sourcePath: 'artifacts/conflict_serialization.md',
    localFile: 'conflict-serialization.md',
    category: 'Theory Memo',
  },
  {
    slug: 'eshc-degree-pumping',
    navTitle: 'Strict ESHC & degree pumping',
    pageTitle: 'Strict ESHC, Backward Ejection-Convexity & Degree Pumping',
    subtitle:
      'Theorem 7 (No-Reflex-Pinching Law), 416/416 Earliest-Death-First verification, and the exact remaining Ear-Readiness gap whose attack via Double-Sided Degree Pumping broke Conjecture 3.',
    sourcePath: 'artifacts/eshc_proof_or_break.md',
    localFile: 'eshc-degree-pumping.md',
    category: 'Breakthrough Memo',
  },
  {
    slug: 'lab-log',
    navTitle: 'Full experimental lab log',
    pageTitle: 'Full Experimental Lab Log',
    subtitle:
      'Chronological engineering and research record across Phases 0–6: CaDiCaL & Lean 4 setup, Campaigns 1–5 (5.15B exhaustive pairs), the ESHC breakthrough, minimization to n = 14, and kernel certification.',
    sourcePath: 'LAB_LOG.md',
    localFile: 'lab-log.md',
    category: 'Research Log',
  },
];

export interface TocHeading {
  id: string;
  text: string;
  level: 2 | 3;
}

export interface RenderedNote {
  meta: NoteMeta;
  html: string;
  headings: TocHeading[];
}

function stripLeadingH1(markdown: string): string {
  // Remove the very first top-level `# ...` heading so the monograph Hero H1 isn't duplicated
  return markdown.replace(/^\s*#\s+[^\n]+\n+/, '');
}

function extractHeadingsFromHtml(html: string): TocHeading[] {
  const headings: TocHeading[] = [];
  const regex = /<h([23])\s+id="([^"]+)"[^>]*>([\s\S]*?)<\/h\1>/g;
  let match: RegExpExecArray | null;
  while ((match = regex.exec(html)) !== null) {
    const level = Number(match[1]) as 2 | 3;
    const id = match[2];
    const rawInner = match[3]
      .replace(/<annotation[\s\S]*?<\/annotation>/g, '')
      .replace(/<[^>]+>/g, '')
      .replace(/&amp;/g, '&')
      .replace(/&lt;/g, '<')
      .replace(/&gt;/g, '>')
      .replace(/&quot;/g, '"')
      .replace(/&#39;/g, "'")
      .replace(/\s+/g, ' ')
      .trim();
    if (rawInner) {
      headings.push({ id, text: rawInner, level });
    }
  }
  return headings;
}

const processor = unified()
  .use(remarkParse)
  .use(remarkGfm)
  .use(remarkMath)
  .use(remarkRehype, { allowDangerousHtml: false })
  .use(rehypeSlug)
  .use(rehypeKatex, { strict: false, throwOnError: false })
  .use(rehypeStringify);

export async function renderNoteBySlug(slug: string): Promise<RenderedNote> {
  const meta = NOTES.find((n) => n.slug === slug);
  if (!meta) {
    throw new Error(`Unknown note slug: ${slug}`);
  }
  const filePath = resolve(process.cwd(), 'src/content/notes', meta.localFile);
  const rawMd = readFileSync(filePath, 'utf-8');
  const bodyMd = stripLeadingH1(rawMd);
  const vfile = await processor.process(bodyMd);
  const html = String(vfile);
  const headings = extractHeadingsFromHtml(html).filter((h) => h.level === 2);
  return { meta, html, headings };
}
