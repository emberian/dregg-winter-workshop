// SPDX-License-Identifier: AGPL-3.0-or-later
import { ClerkRpc } from "./clerk-rpc.ts";
import { PasskeyProofs, type Delegation } from "./passkey-proofs.ts";
import type { AuthorityRegistration, SignedAssertion } from "./passkey.ts";
import { serveClerk, type StartClerk } from "./clerk-host.ts";

self.onmessage = ({ data }: MessageEvent<StartClerk | { authority: MessagePort }>) => {
  self.onmessage = null;
  if ("authority" in data) {
    const p = new PasskeyProofs("panzk_passkey.wasm", {
      get: key => rpc.call("get", [key]), set: (key, value) => rpc.call("set", [key, value]),
    }, (id, challenge) => rpc.call<SignedAssertion>("assert", [id, challenge]));
    const rpc: ClerkRpc = new ClerkRpc(data.authority, async (method, [key, arg]) => {
      if (method === "enroll") return p.enroll(key as AuthorityRegistration);
      if (method === "approve") return p.approve(key as Uint8Array, arg as Uint8Array | Delegation);
      throw new Error("Unknown authority operation.");
    });
  } else { serveClerk(data); }
};
