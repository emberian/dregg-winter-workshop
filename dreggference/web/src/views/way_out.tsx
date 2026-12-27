// SPDX-License-Identifier: AGPL-3.0-or-later
import { createResource } from "solid-js";
import { type Into, wayOut } from "../lib/way_out";
import type { Session } from "../session";

/** Said beside a form that takes money into the visitor's own wallet, before it takes it. The extension does not tell a page how its wallet was made. */
export function WayOut(p: { session: Session; into: Into }) {
  const [passkey] = createResource(() => !p.session.hasExtension() && p.session.me()?.address, () => p.session.ofPasskey());
  const keys = () => !p.session.me() || p.session.hasExtension() || passkey.loading || passkey() === undefined ? undefined : passkey() ? "passkey" : "code";
  return <p class="fine" data-way-out={p.into}>{wayOut(p.into, keys())} <a href="#/docs/architecture/what-you-keep-when-everybody-is-gone">What leaves, and how</a></p>;
}
