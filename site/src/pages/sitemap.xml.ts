import type { APIRoute } from 'astro';
import { NOTES } from '../lib/notes';
import { GIT, SITE_URL } from '../lib/repo';

export const GET: APIRoute = ({ site }) => {
  const origin = (site ? site.toString() : SITE_URL).replace(/\/+$/, '');
  const lastmod = GIT.shortDate || '2026-11-27';

  const routes: { path: string; priority: string }[] = [
    { path: '/', priority: '1.0' },
    { path: '/proof', priority: '0.9' },
    { path: '/witness', priority: '0.9' },
    { path: '/lean', priority: '0.9' },
    { path: '/verification', priority: '0.8' },
    { path: '/history', priority: '0.8' },
    ...NOTES.map((note) => ({ path: `/notes/${note.slug}`, priority: '0.7' })),
  ];

  const urlsXml = routes
    .map(({ path, priority }) => {
      const loc = path === '/' ? `${origin}/` : `${origin}${path}`;
      return [
        '  <url>',
        `    <loc>${loc}</loc>`,
        `    <lastmod>${lastmod}</lastmod>`,
        `    <priority>${priority}</priority>`,
        '  </url>',
      ].join('\n');
    })
    .join('\n');

  const xml = `<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n${urlsXml}\n</urlset>\n`;

  return new Response(xml, {
    headers: {
      'Content-Type': 'application/xml; charset=utf-8',
    },
  });
};
