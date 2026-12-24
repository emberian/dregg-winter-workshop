// Build the extension from source: `node wallet-ext/build.mjs [OUT_DIR]` writes OUT_DIR/chrome and OUT_DIR/firefox, by default
// under wallet-ext/dist. The WebAssembly modules are built by wallet-wasm/build.sh and module.sh (Rust, the Lean toolchain
// of dsig-v2/lean, and Binaryen), or taken from `--wasm DIR`.
import { execFileSync } from "node:child_process";
import { copyFile, mkdir, rm } from "node:fs/promises";
import { fileURLToPath } from "node:url";
import { build } from "esbuild";

const here = fileURLToPath(new URL(".", import.meta.url));
const FILES = ["style.css", "popup.html", "confirm-intent.html", "origin-permission.html", "disclosure-picker.html", "unlock.html", "confirm-network.html"];

export async function buildExtension(out = here + "dist", wasm) {
  await mkdir(out, { recursive: true });
  if (!wasm) {
    execFileSync(here + "wallet-wasm/build.sh", [out], { stdio: "inherit" });
    for (const module of ["prover", "names", "art"]) execFileSync(here + "module.sh", [module, out], { stdio: "inherit" });
    wasm = out;
  }
  const dirs = {};
  for (const [name, manifest, target] of [["chrome", "manifest.json", "chrome120"], ["firefox", "manifest-firefox.json", "firefox140"]]) {
    const dir = dirs[name] = out + "/" + name;
    await rm(dir, { recursive: true, force: true });
    await mkdir(dir, { recursive: true });
    await build({ entryPoints: ["background", "content", "inpage", "popup", "window"].map(n => here + "src/" + n + ".ts"), outdir: dir,
      bundle: true, format: "iife", target, sourcemap: false, legalComments: "none", logLevel: "warning" });
    for (const f of FILES) await copyFile(here + f, dir + "/" + f);
    await copyFile(here + manifest, dir + "/manifest.json");
    for (const module of ["wallet", "prover", "names", "art"]) await copyFile(`${wasm}/${module}.wasm`, `${dir}/${module}.wasm`);
  }
  return dirs;
}
if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const args = process.argv.slice(2), at = args.indexOf("--wasm"), wasm = at < 0 ? undefined : args.splice(at, 2)[1];
  console.log(await buildExtension(args[0], wasm));
}
