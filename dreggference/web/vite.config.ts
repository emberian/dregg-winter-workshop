import { type Plugin, defineConfig } from "vite";
import solid from "vite-plugin-solid";

/** The GPU's shaders, as text (`webgpu-prover/device.js`). */
const shaders = (): Plugin => ({ name: "wgsl", transform: (code, id) => id.endsWith(".wgsl") ? { code: "export default " + JSON.stringify(code), map: null } : undefined });
/** As `solana-squared front` serves the page. With these a worker may wait for the GPU. */
const headers = { "Cross-Origin-Opener-Policy": "same-origin", "Cross-Origin-Embedder-Policy": "require-corp" };

export default defineConfig({
  // The front has one page for each network, at its network's place. The page asks for its files beside itself, wherever that is.
  base: "./",
  plugins: [shaders(), solid({ hot: false })],
  // The documentation is `docs/guide`, and the Build page shows a function of the caller program: both are above this directory.
  server: { host: "127.0.0.1", port: 5173, strictPort: true, headers, fs: { allow: [".", "../../panzk/docs/panzk_passkey.wasm", "../../docs/guide", "../../dsig-v2/crates/solana-squared-caller-sbf/src", "../../panzk/crates/panzk-zkvm/artifacts/rvlift_art"] } },
  preview: { host: "127.0.0.1", port: 4173, strictPort: true, headers },
  // The WebAssembly modules get the hash of their bytes in their names.
  build: { target: "es2022", sourcemap: false, assetsInlineLimit: 0 },
  worker: { format: "es", plugins: () => [shaders()] },
});
