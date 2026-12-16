// Chrome resolves the pinned site directly to a loopback-only TLS server.
// This covers nested Web Workers too, which can bypass Playwright routes.
// The certificate exists only in memory for this test invocation.
import { execFileSync } from "node:child_process";
import { createHash, X509Certificate } from "node:crypto";

export function buyerTestOrigin() {
  const pem = execFileSync("openssl", [
    "req", "-x509", "-newkey", "rsa:2048", "-nodes", "-days", "1", "-subj", "/CN=fi-demo.dregg.pro",
    "-keyout", "/dev/stdout",
  ], { stdio: ["ignore", "pipe", "ignore"] }).toString();
  const cert = pem.slice(pem.indexOf("-----BEGIN CERTIFICATE"));
  const key = pem.slice(0, pem.indexOf("-----BEGIN CERTIFICATE"));
  const spki = new X509Certificate(cert).publicKey.export({ type: "spki", format: "der" });
  const pin = createHash("sha256").update(spki).digest("base64");
  return { cert, key, pin };
}

export function buyerTestArgs(pin, port) {
  return [
    "--host-resolver-rules=MAP fi-demo.dregg.pro 127.0.0.1:" + port + ", MAP * ~NOTFOUND",
    "--ignore-certificate-errors-spki-list=" + pin, "--no-proxy-server",
  ];
}
