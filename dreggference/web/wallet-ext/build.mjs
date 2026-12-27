// Build the extension from source: `node wallet-ext/build.mjs [OUT_DIR]` writes OUT_DIR/chrome and OUT_DIR/firefox, by default
// under wallet-ext/dist. The WebAssembly modules are built by wallet-wasm/build.sh and module.sh (Rust, the Lean toolchain
// of dsig-v2/lean, and Binaryen), or taken from `--wasm DIR`.
import { execFileSync } from "node:child_process";
import { access, copyFile, mkdir, rm } from "node:fs/promises";
import { resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { build } from "esbuild";

const here = fileURLToPath(new URL(".", import.meta.url));
const FILES = ["offscreen.html", "style.css", "popup.html", "confirm-intent.html", "origin-permission.html", "disclosure-picker.html", "unlock.html", "confirm-network.html"];

export async function buildExtension(out = here + "dist", wasm, passkey = here + "../../../panzk/docs/panzk_passkey.wasm") {
  await mkdir(out, { recursive: true });
  if (!wasm) {
    execFileSync(here + "wallet-wasm/build.sh", [out], { stdio: "inherit" });
    for (const module of ["prover", "credentials", "names", "art"]) execFileSync(here + "module.sh", [module, out], { stdio: "inherit" });
    passkey = resolve(out, "panzk_passkey.wasm");
    execFileSync(here + "../../../panzk/scripts/build_passkey_wasm.sh", [passkey], { stdio: "inherit" });
    wasm = out;
  }
  const dirs = {};
  for (const [name, manifest, target] of [["chrome", "manifest.json", "chrome120"], ["firefox", "manifest-firefox.json", "firefox140"]]) {
    const dir = dirs[name] = out + "/" + name;
    await rm(dir, { recursive: true, force: true });
    await mkdir(dir, { recursive: true });
    await build({ entryPoints: ["offscreen", "proof-worker", "cipherclerk", "background", "content", "inpage", "popup", "window"].map(n => here + "src/" + n + ".ts"), outdir: dir,
      bundle: true, format: "iife", target, sourcemap: false, legalComments: "none", logLevel: "warning" });
    // Helper workers for multi-thread WASM + WebGPU when the extension context is cross-origin isolated.
    await build({
      entryPoints: {
        "gpu-device": resolve(here, "../webgpu-prover/device.js"),
        "thread-worker": resolve(here, "../webgpu-prover/thread.worker.ts"),
      },
      outdir: dir, bundle: true, format: "esm", target, sourcemap: false, legalComments: "none", loader: { ".wgsl": "text" }, logLevel: "warning",
    });
    for (const f of FILES) await copyFile(here + f, dir + "/" + f);
    await copyFile(here + manifest, dir + "/manifest.json");
    await copyFile(passkey, dir + "/panzk_passkey.wasm");
    for (const ext of ["slbc", "slrn"]) {
      const file = "guest.words." + ext;
      await copyFile(resolve(here, "../../../panzk/crates/panzk-zkvm/artifacts/rvlift_art/gen_art_move", file),
        resolve(dir, "move.words." + ext));
    }
    for (const module of ["wallet", "prover", "prover.credentials", "names", "art"]) await copyFile(`${wasm}/${module}.wasm`, `${dir}/${module}.wasm`);
    for (const module of ["prover", "prover.credentials", "names", "art"]) {
      const src = `${wasm}/${module}.threads.wasm`;
      if (await access(src).then(() => true, () => false)) await copyFile(src, `${dir}/${module}.threads.wasm`);
    }
  }
  return dirs;
}
if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const args = process.argv.slice(2), at = args.indexOf("--wasm"), wasm = at < 0 ? undefined : args.splice(at, 2)[1];
  const atPasskey = args.indexOf("--passkey"), passkey = atPasskey < 0 ? undefined : args.splice(atPasskey, 2)[1];
  console.log(await buildExtension(args[0], wasm, passkey));
}
