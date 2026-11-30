import katex from 'katex';

/**
 * Render LaTeX inline math to HTML via KaTeX.
 */
export function m(tex: string): string {
  return katex.renderToString(tex, {
    displayMode: false,
    throwOnError: false,
    strict: false,
  });
}

/**
 * Render LaTeX display math to HTML via KaTeX.
 */
export function dm(tex: string): string {
  return katex.renderToString(tex, {
    displayMode: true,
    throwOnError: false,
    strict: false,
  });
}
