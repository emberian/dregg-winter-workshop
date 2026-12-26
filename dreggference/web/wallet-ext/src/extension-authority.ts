// SPDX-License-Identifier: AGPL-3.0-or-later
import { ClerkRpc } from "./clerk-rpc.ts";
import { registerAuthority, signAssertion } from "./passkey.ts";
import type { Delegation } from "./passkey-proofs.ts";
import { button, el, field } from "./ui.ts";
import { hex, unhex } from "./wire.ts";

let rpc: ClerkRpc | undefined;
function workerPort(): ClerkRpc {
  if (rpc) return rpc;
  const worker = new Worker(chrome.runtime.getURL("cipherclerk.js")), channel = new MessageChannel();
  const port = new ClerkRpc(channel.port1, async (method, [key, data]) => {
    if (method === "assert") return signAssertion(key as Uint8Array<ArrayBuffer>, data as Uint8Array<ArrayBuffer>);
    if (typeof key !== "string" || !/^authority\/[0-9a-f]{64}$/.test(key)) throw new Error("Unknown authority slot.");
    if (method === "get") return (await chrome.storage.local.get(key))[key];
    if (method === "set") return chrome.storage.local.set({ [key]: data });
    throw new Error("Unknown authority callback.");
  });
  worker.onerror = worker.onmessageerror = () => { port.close(); worker.terminate(); if (rpc === port) rpc = undefined; };
  worker.postMessage({ authority: channel.port2 }, [channel.port2]);
  return rpc = port;
}

/** Only for an extension page that has already reviewed the WalletAuthority turn or channel scope. */
export const authority = {
  enroll: async () => workerPort().call<Uint8Array>("enroll", [await registerAuthority()]),
  turn: (commitment: Uint8Array, digest: Uint8Array) => workerPort().call<Uint8Array>("approve", [commitment, digest]),
  delegate: (commitment: Uint8Array, channel: Delegation) => workerPort().call<Uint8Array>("approve", [commitment, channel]),
};

export function authorityPanel(): HTMLElement {
  const [label, commitment] = field("Authority commitment", "text", "authority-commitment");
  const [pkLabel, pk] = field("Channel public key (hex)", "text", "channel-public-key");
  const [idLabel, id] = field("Channel ID (hex)", "text", "channel-id");
  const [epochLabel, epoch] = field("Starting epoch", "text", "epoch");
  const [capLabel, cap] = field("Maximum spend", "text", "spend-cap");
  const [endLabel, end] = field("Expiry epoch", "text", "expiry");
  const status = el("p", "outcome"), output = document.createElement("a");
  status.setAttribute("role", "status"); output.download = "delegation.drgdel"; output.hidden = true;
  output.textContent = "Save delegation bundle";
  const submit = async (f: () => Promise<string>) => {
    if (output.href) { URL.revokeObjectURL(output.href); output.removeAttribute("href"); }
    output.hidden = true; status.textContent = "Waiting for the passkey…";
    enroll.disabled = delegate.disabled = true;
    try { status.textContent = await f(); }
    catch (e) { status.textContent = e instanceof Error ? e.message : String(e); }
    finally { enroll.disabled = delegate.disabled = false; }
  };
  const enroll = button("Enroll a passkey", "", () => submit(async () => {
    commitment.value = hex(await authority.enroll());
    return "Save this commitment with the wallet or guardian policy that will accept approvals.";
  }));
  const delegate = button("Approve channel delegation", "", () => submit(async () => {
    const n = (s: string) => { if (!/^(0|[1-9][0-9]*)$/.test(s)) throw new Error("Enter whole numbers for the epochs and maximum spend."); return BigInt(s); };
    const bytes = await authority.delegate(unhex(commitment.value), { publicKey: unhex(pk.value), channel: unhex(id.value),
      epoch: n(epoch.value), spendCap: n(cap.value), expiry: n(end.value) });
    output.href = URL.createObjectURL(new Blob([new Uint8Array(bytes)], { type: "application/octet-stream" })); output.hidden = false;
    return "Verified delegation bundle";
  }));
  return el("details", "act", el("summary", "", "Passkey authority"), el("p", "quiet", "An ES256 passkey can authorize a recovery policy or a bounded channel delegation, including on devices without PRF support."),
    label, enroll, pkLabel, idLabel, epochLabel, capLabel, endLabel, delegate, status, output);
}
