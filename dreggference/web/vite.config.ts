import { defineConfig } from "vite";

// Cross-origin isolation: `SharedArrayBuffer`, and with it the threaded prover, exists only in a
// page served with both headers. Production sets the same pair at the edge.
const crossOriginIsolation = {
  "Cross-Origin-Opener-Policy": "same-origin",
  "Cross-Origin-Embedder-Policy": "require-corp",
};

export default defineConfig({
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
