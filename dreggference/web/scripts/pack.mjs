// SPDX-License-Identifier: AGPL-3.0-or-later
// `<name>.br` beside each file of the built app that packs. `solana-squared front` gives it to browsers that take Brotli: the provers are a third smaller so than under gzip.
//   node scripts/pack.mjs [DIR]      by default dist
import { readFile, readdir, writeFile } from "node:fs/promises";
import { promisify } from "node:util";
import { brotliCompress, constants } from "node:zlib";

const dir = process.argv[2] ?? "dist", brotli = promisify(brotliCompress);
let from = 0, to = 0;
await Promise.all((await readdir(dir, { recursive: true })).filter(n => /\.(wasm|js|css|svg|json|bin|slbc|slrn)$/.test(n)).map(async n => {
  const b = await readFile(`${dir}/${n}`);
  const p = await brotli(b, { params: { [constants.BROTLI_PARAM_LGWIN]: constants.BROTLI_MAX_WINDOW_BITS, [constants.BROTLI_PARAM_SIZE_HINT]: b.length } });
  if (p.length >= b.length) return;
  await writeFile(`${dir}/${n}.br`, p);
  from += b.length; to += p.length;
}));
console.log(`${from} bytes are ${to} under Brotli`);
