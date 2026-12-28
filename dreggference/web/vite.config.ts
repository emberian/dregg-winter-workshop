import { type Plugin, defineConfig, loadEnv } from "vite";
import solid from "vite-plugin-solid";

/** The GPU's shaders, as text (`webgpu-prover/device.js`). */
const shaders = (): Plugin => ({ name: "wgsl", transform: (code, id) => id.endsWith(".wgsl") ? { code: "export default " + JSON.stringify(code), map: null } : undefined });
/** As `solana-squared front` serves the page. With these a worker may wait for the GPU. */
const headers = { "Cross-Origin-Opener-Policy": "same-origin", "Cross-Origin-Embedder-Policy": "require-corp" };

/** Refuse a production page build with no `VITE_SOLANA2_NODE` so a bare `npm run build` cannot ship a hosted page baked to `http://127.0.0.1:18902`. */
const requireBuildNode = (mode: string): Plugin => ({
  name: "require-build-node",
  apply: "build",
  configResolved(config) {
    const input = config.build.rollupOptions?.input;
    // Stand-alone benchmark harnesses (such as `scripts/spend-phases.mjs`) do not bundle the site.
    if (typeof input === "string" && input.includes("spend-phases")) return;
    const env = loadEnv(mode, config.envDir || config.root, "VITE_");
    const node = (env.VITE_SOLANA2_NODE ?? "").trim();
    if (!node) {
      throw new Error(
        "Refusing to build without VITE_SOLANA2_NODE (a bare build would ship http://127.0.0.1:18902). " +
        "Set VITE_SOLANA2_NODE=node for a hosted page behind `solana-squared front`, or VITE_SOLANA2_NODE=http://127.0.0.1:18902 for localnet.",
      );
    }
  },
});

export default defineConfig(({ mode }) => ({
  // The front has one page for each network, at its network's place. The page asks for its files beside itself, wherever that is.
  base: "./",
  plugins: [requireBuildNode(mode), shaders(), solid({ hot: false })],
  // The documentation is `docs/guide`, and the Build page shows a function of the caller program: both are above this directory.
  server: { host: "127.0.0.1", port: 5173, strictPort: true, headers, fs: { allow: [".", "../../panzk/docs/panzk_passkey.wasm", "../../docs/guide", "../../dsig-v2/crates/solana-squared-caller-sbf/src", "../../panzk/crates/panzk-zkvm/artifacts/rvlift_art", "../../panzk/crates/panzk-zkvm/artifacts/studio_move"] } },
  preview: { host: "127.0.0.1", port: 4173, strictPort: true, headers },
  // The WebAssembly modules get the hash of their bytes in their names.
  build: { target: "es2022", sourcemap: false, assetsInlineLimit: 0 },
  worker: { format: "es", plugins: () => [shaders()] },
}));
