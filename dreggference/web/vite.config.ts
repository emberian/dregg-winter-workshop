import { defineConfig, loadEnv, type Plugin } from "vite";
import solid from "vite-plugin-solid";
import { SITE_MODULE, descriptionPath, siteModule } from "./scripts/site-deployment.ts";

// `VITE_DREGG_NETWORK` names the network description the site talks to
// (default devnet); see scripts/site-deployment.ts.
function siteDeployment(): Plugin {
  let root = ".", publicDir = "public", source = "devnet";
  return {
    name: "dregg-site",
    configResolved(config) {
      root = config.root;
      if (!config.publicDir) throw new Error("The site build needs a public directory");
      publicDir = config.publicDir;
      const env = loadEnv(config.mode, typeof config.envDir === "string" ? config.envDir : root, "VITE_DREGG_");
      source = env.VITE_DREGG_NETWORK || "devnet";
    },
    resolveId: name => name === SITE_MODULE ? "\0" + SITE_MODULE : undefined,
    load(name) {
      if (name !== "\0" + SITE_MODULE) return;
      // Watch what exists: the dev server resolves every watched file, and captures are optional.
      return siteModule(descriptionPath(root, source), publicDir, root + "/src/flows", async path => {
        const bytes = await this.fs.readFile(path);
        this.addWatchFile(path);
        return bytes;
      });
    },
  };
}

// Cross-origin isolation: `SharedArrayBuffer`, and with it the threaded prover, exists only in a
// page served with both headers. Production sets the same pair at the edge.
const crossOriginIsolation = {
  "Cross-Origin-Opener-Policy": "same-origin",
  "Cross-Origin-Embedder-Policy": "require-corp",
};

let vaultPublicDir = "public";
export default defineConfig({
  plugins: [solid({ hot: false }), siteDeployment(), {
    name: "pin-vault-modules",
    apply: "build",
    configResolved(config) {
      if (!config.publicDir) throw new Error("The wallet build needs a public directory");
      vaultPublicDir = config.publicDir;
    },
    async load(id) {
      if (!id.endsWith("/src/vault-urls.ts")) return;
      // Older open tabs still need the public filenames. Load new modules
      // by content hash so a rollout cannot pair new JS with cached WASM.
      const bindings = [];
      for (const [key, name] of [["inlineVault", "dreggfi_vault.wasm"], ["threadedVault", "dreggfi_vault_mt.wasm"], ["walletModule", "solana2/wallet.wasm"], ["proverModule", "solana2/prover.wasm"]] as const) {
        const path = vaultPublicDir + "/" + name;
        this.addWatchFile(path);
        const source = await this.fs.readFile(path);
        const ref = this.emitFile({ type: "asset", name: name.replace("/", "-"), source });
        bindings.push(`export const ${key} = import.meta.ROLLUP_FILE_URL_${ref};`);
      }
      return bindings.join("\n");
    },
  }],
  server: {
    host: "127.0.0.1",
    port: 5173,
    strictPort: true,
    // The workbench names the PDF outside the web root. Share only the
    // published book in addition to the web project during development.
    fs: { allow: [".", "../../docs/manual/dregg-manual.pdf"] },
    headers: crossOriginIsolation,
  },
  preview: {
    host: "127.0.0.1",
    port: 4173,
    strictPort: true,
    headers: crossOriginIsolation,
  },
  build: {
    target: "es2022",
    rollupOptions: { input: ["index.html", "flows/index.html", "explorer/index.html", "explorer/evm/index.html"] },
    sourcemap: false,
    assetsInlineLimit: 0,
  },
  // The vault worker starts its own thread workers, which needs ES-module workers.
  worker: {
    format: "es",
  },
});
