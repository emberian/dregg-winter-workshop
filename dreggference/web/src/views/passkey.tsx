// SPDX-License-Identifier: AGPL-3.0-or-later
// A wallet whose keys a passkey makes: opening one, and opening again one that has locked.
import { Show } from "solid-js";
import { NEW_PASSKEY } from "../lib/way_out";
import type { Session } from "../session";
import { Go, Outcome, doing } from "../ui";

/** A new account of a passkey, or that of one that the user has. `then` opens the wallet by either and goes on from there. */
export function ByPasskey(p: { session: Session; name: string; busy?: string; quiet?: boolean; disabled?: boolean; then: (from: "passkey" | "my passkey") => Promise<void> }) {
  const go = doing(() => p.then("passkey")), mine = doing(() => p.then("my passkey"));
  return <><Show when={!p.session.waits()}><p class="fine">{NEW_PASSKEY}</p></Show><Go of={go} name={p.name} busy={p.busy ?? "Waiting for your passkey…"} quiet={p.quiet ?? false} disabled={p.disabled || mine.state().is === "busy"} />
    <p class="fine"><button type="button" class="text" disabled={p.disabled || go.state().is === "busy" || mine.state().is === "busy"} onClick={() => void mine.start()}>{mine.state().is === "busy" ? p.busy ?? "Waiting for your passkey…" : p.session.waits() ? "Use another passkey" : "I have a passkey here"}</button></p><Outcome of={mine} />
    <Show when={p.session.passkeys() === "perhaps"}><p class="fine">This browser may ask you for a phone or a security key. With one that can only sign, this browser stores the wallet and you save a recovery code.</p></Show></>;
}

/** The wallet has locked while its page was open. What the page shows is from before. */
export function Locked(p: { session: Session }) {
  const go = doing(() => p.session.start("passkey"));
  return <Show when={p.session.waits() && p.session.me()}><div class="banner news" role="status"><p class="told">Your account is locked, and what you see is from before.</p><Go of={go} name="Open it with your passkey" busy="Waiting for your passkey…" /></div></Show>;
}
