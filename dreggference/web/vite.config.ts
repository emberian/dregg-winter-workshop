import { defineConfig } from "vite";
import solid from "vite-plugin-solid";

export default defineConfig({
  plugins: [solid({ hot: false })],
  // The documentation is `docs/guide`, above this directory.
  server: { host: "127.0.0.1", port: 5173, strictPort: true, fs: { allow: [".", "../../docs/guide"] } },
  preview: { host: "127.0.0.1", port: 4173, strictPort: true },
  // The WebAssembly modules get the hash of their bytes in their names.
  build: { target: "es2022", sourcemap: false, assetsInlineLimit: 0 },
  worker: { format: "es" },
});
