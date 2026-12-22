// Build the unpacked extension: node wallet-ext/build.mjs [OUT_DIR], by default wallet-ext/dist.
import { copyFile, mkdir } from "node:fs/promises";
import { fileURLToPath } from "node:url";
import { build } from "esbuild";

const here = fileURLToPath(new URL(".", import.meta.url));
export async function buildExtension(out = here + "dist") {
  await mkdir(out, { recursive: true });
  await build({ entryPoints: ["background", "content", "inpage", "popup"].map(n => here + "src/" + n + ".ts"), outdir: out,
    bundle: true, format: "iife", target: "chrome116", legalComments: "none", logLevel: "warning" });
  for (const file of ["manifest.json", "popup.html", "popup.css"]) await copyFile(here + file, out + "/" + file);
  return out;
}
if (process.argv[1] === fileURLToPath(import.meta.url)) console.log(await buildExtension(process.argv[2]));
