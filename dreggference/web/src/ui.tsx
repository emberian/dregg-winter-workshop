// SPDX-License-Identifier: AGPL-3.0-or-later
// What the pages are made of: panels, readouts, forms, the blocks that the Verify and Wire lenses add, and the specimen whose bytes can be flipped.
import { type Accessor, For, type JSX, Show, createEffect, createMemo, createSignal, mergeProps, on } from "solid-js";
import { encode } from "uqr";
import { eitherWay } from "../wallet-ext/src/wire";
import { said, short } from "./format";
import {
  type ProofSpecimenKind,
  buildCanonicalSpecimen,
  regionsOfSpecimen,
  verifyAndRefuteBytes,
} from "./quoting";

export const good = <T,>(x: T | { error: string } | undefined): T | undefined =>
  x !== null && typeof x === "object" && "error" in x ? undefined : (x as T | undefined);
export const bad = (x: unknown): string | undefined =>
  x !== null && typeof x === "object" && "error" in x ? String((x as { error: unknown }).error) : undefined;

export function Panel(p: { title: string; note?: JSX.Element; side?: JSX.Element; class?: string; children: JSX.Element }) {
  return (
    <section class={"panel " + (p.class ?? "")} aria-label={p.title}>
      <header>
        <h2>{p.title}</h2>
        {p.side}
      </header>
      <Show when={p.note}>
        <p class="note">{p.note}</p>
      </Show>
      {p.children}
    </section>
  );
}

/** Keyed list preserving per-row signal/action state across batch refreshes. */
export const Rows = <T extends object>(p: { each: readonly T[]; by: (x: T) => string; children: (x: T) => JSX.Element }) => {
  const indexed = createMemo(() => {
    const map = new Map<string, T>();
    for (const x of p.each) {
      const key = p.by(x);
      if (!map.has(key)) map.set(key, x);
    }
    return map;
  });
  return <For each={Array.from(indexed().keys())}>
    {name => {
      const now = createMemo<T>(had => indexed().get(name) ?? had!);
      return p.children(mergeProps(now) as T);
    }}
  </For>;
};

export type Fact = [name: string, value: JSX.Element, tone?: "good" | "bad" | "quiet"];
export const Facts = (p: { of: readonly Fact[] }) => (
  <dl class="facts">
    <For each={p.of}>
      {([name, value, tone]) => (
        <>
          <dt>{name}</dt>
          <dd data-tone={tone}>{value}</dd>
        </>
      )}
    </For>
  </dl>
);

/** Related readings with optional context below each value. */
export function Plates(p: { children: JSX.Element; label?: string }) {
  return (
    <div class="bn-plates" role="region" aria-label={p.label ?? "Summary"}>
      {p.children}
    </div>
  );
}

export function Plate(p: { label: string; value: string; sub?: JSX.Element; state?: "ok" | "wait" | "down" }) {
  return (
    <div class="bn-plate" data-state={p.state}>
      <span>{p.label}</span>
      <strong>{p.value}</strong>
      <Show when={p.sub !== undefined}>
        <small>{p.sub}</small>
      </Show>
    </div>
  );
}

export function Badge(p: { kind?: "live" | "ok" | "local" | "wait" | "browser" | "down" | "bad"; children: JSX.Element }) {
  return (
    <span class="bn-badge" data-kind={p.kind ?? "live"}>
      {p.children}
    </span>
  );
}

/** CSP-safe SVG budget/reserve meter (`0..1` fill + optional floor tick). */
export function Meter(p: { label: string; reading: string; fill: number; floor?: number; tone?: "ok" | "wait" | "bad" }) {
  const pct = () => Math.max(0, Math.min(100, p.fill * 100));
  const color = () => (p.tone === "bad" ? "var(--bad)" : p.tone === "wait" ? "var(--wait)" : "var(--good)");
  return (
    <div class="bn-meter">
      <span>{p.label}</span>
      <span>{p.reading}</span>
      <svg viewBox="0 0 100 9" preserveAspectRatio="none" aria-hidden="true">
        <rect x="0" y="0" width="100" height="9" fill="var(--line)" />
        <rect x="0" y="0" width={pct()} height="9" fill={color()} rx="2" />
        <Show when={p.floor !== undefined}>
          <rect x={Math.max(0, Math.min(99, (p.floor ?? 0) * 100))} y="0" width="1.4" height="9" fill="var(--ink)" />
        </Show>
      </svg>
    </div>
  );
}

const REPO_BLOB = "https://github.com/emberian/dregg-winter-workshop/blob/main/";
export function TheoremChip(p: { name: string; path: string; kind?: "Mechanized" | "Kernel" }) {
  return (
    <a class="theorem-chip" href={REPO_BLOB + p.path} target="_blank" rel="noopener" title={p.path}>
      <i>{p.kind ?? "Mechanized"}</i>
      <span>{p.name}</span>
    </a>
  );
}

/** A framed specimen (`quoting.ts`) whose bytes can be flipped, and what its verifier says of them. It is laid out as a proof's head is, and it is not a proof. */
export function ByteFlipperVerifier(p: {
  initialKind?: ProofSpecimenKind;
  compact?: boolean;
  liveHex?: string | undefined;
}) {
  const [kind, setKind] = createSignal<ProofSpecimenKind>(p.initialKind ?? "mosaic_gbf2");
  const reference = createMemo(() => {
    if (p.liveHex && p.liveHex.length >= 160 && kind() === "alpenglow_seal") {
      const out = new Uint8Array(80);
      for (let i = 0; i < 80; i++) out[i] = parseInt(p.liveHex.slice(2 * i, 2 * i + 2), 16) || 0;
      return out;
    }
    return buildCanonicalSpecimen(kind(), 0);
  });
  const [mutated, setMutated] = createSignal<Uint8Array>(buildCanonicalSpecimen(p.initialKind ?? "mosaic_gbf2", 0));
  const [selectedByte, setSelectedByte] = createSignal<number>(26);

  createEffect(
    on(reference, ref => {
      setMutated(new Uint8Array(ref));
    }),
  );

  const verdict = createMemo(() => verifyAndRefuteBytes(kind(), reference(), mutated()));
  const shownBytes = () => (p.compact ? 32 : reference().length);

  const flipBit = (byteIdx: number, bitIdx: number) => {
    const next = new Uint8Array(mutated());
    next[byteIdx] = (next[byteIdx] ?? 0) ^ (1 << bitIdx);
    setSelectedByte(byteIdx);
    setMutated(next);
  };

  const flipRandom = () => {
    const limit = shownBytes();
    const byteIdx = 8 + Math.floor(Math.random() * Math.max(1, limit - 8));
    const bitIdx = Math.floor(Math.random() * 8);
    flipBit(byteIdx, bitIdx);
  };

  const resetClean = () => setMutated(new Uint8Array(reference()));
  const hex2 = (b: number) => b.toString(16).padStart(2, "0");

  return (
    <div class="viz-box" data-testid="byte-flipper">
      <div class="lens-head">
        <div class="bn-seg" role="group" aria-label="Proof specimen">
          <button type="button" aria-pressed={kind() === "mosaic_gbf2"} onClick={() => setKind("mosaic_gbf2")}>
            MosaicPCS frame
          </button>
          <button type="button" aria-pressed={kind() === "zolean_ratchet"} onClick={() => setKind("zolean_ratchet")}>
            .zolean frame
          </button>
          <button type="button" aria-pressed={kind() === "alpenglow_seal"} onClick={() => setKind("alpenglow_seal")}>
            Seal frame
          </button>
        </div>
        <div class="actions">
          <button type="button" onClick={flipRandom}>
            Flip 1 Bit
          </button>
          <button type="button" onClick={resetClean} disabled={verdict().valid}>
            Reset
          </button>
        </div>
      </div>

      <div class="byte-grid" role="group" aria-label="Proof bytes">
        <For each={Array.from({ length: shownBytes() }, (_, i) => i)}>
          {idx => {
            const val = () => mutated()[idx] ?? 0;
            const flipped = () => val() !== (reference()[idx] ?? 0);
            return (
              <button
                type="button"
                class="byte-cell"
                data-selected={selectedByte() === idx || undefined}
                data-flipped={flipped() || undefined}
                title={`Byte ${idx}: press to flip its lowest bit`}
                onClick={() => {
                  if (selectedByte() === idx) flipBit(idx, 0);
                  else {
                    setSelectedByte(idx);
                    flipBit(idx, 0);
                  }
                }}
              >
                {hex2(val())}
              </button>
            );
          }}
        </For>
      </div>

      <div class="bit-toggles">
        <small class="mono">Byte [{selectedByte()}] bits:</small>
        <For each={[7, 6, 5, 4, 3, 2, 1, 0]}>
          {bit => {
            const curBit = () => ((mutated()[selectedByte()] ?? 0) >> bit) & 1;
            const refBit = () => ((reference()[selectedByte()] ?? 0) >> bit) & 1;
            return (
              <button
                type="button"
                class="bit-btn"
                data-on={curBit() !== refBit() || undefined}
                onClick={() => flipBit(selectedByte(), bit)}
              >
                b{bit}:{curBit()}
              </button>
            );
          }}
        </For>
        <small class="mono">
          ({regionsOfSpecimen(kind()).find(r => selectedByte() >= r.from && selectedByte() < r.to)?.phase})
        </small>
      </div>

      <Show
        when={verdict().valid}
        fallback={
          <div class="bn-refusal" role="alert">
            <strong>
              Refused in {verdict().verifyMs.toFixed(3)} ms at byte {verdict().firstFailure!.byteOffset} ({verdict().firstFailure!.region.phase}) by the check of the{" "}
              {verdict().firstFailure!.check}
            </strong>
            <span class="mono">{verdict().firstFailure!.refutationEquation}</span>
            <small>
              {verdict().corruptedOffsets.length} byte{verdict().corruptedOffsets.length === 1 ? "" : "s"} changed. The frame is a specimen: its checks are of its length, magic, version, rounds and tag.
            </small>
          </div>
        }
      >
        <div class="bn-accept" role="status">
          <strong>
            The frame verifies in {verdict().verifyMs.toFixed(3)} ms: length, magic, version, rounds and tag over {reference().length} bytes
          </strong>
          <small>Press a byte, or “Flip 1 Bit”, to change one bit and see which check refuses it, and where.</small>
        </div>
      </Show>
    </div>
  );
}

/** Side-by-side "Your View vs Public Wire View" privacy shutter for Wire / Agent lens. */
export function PrivacyShutter(p: {
  yourTitle?: string;
  wireTitle?: string;
  yourFacts: readonly Fact[];
  wireFacts: readonly Fact[];
  wireHexPreview?: string;
}) {
  return (
    <div class="shutter-grid" role="region" aria-label="Your View versus Public Wire View">
      <div class="shutter-pane" data-side="yours">
        <div class="lens-head">
          <strong>{p.yourTitle ?? "Your Private View (Device Only)"}</strong>
          <Badge kind="browser">Zero-Leak Local</Badge>
        </div>
        <Facts of={p.yourFacts} />
      </div>
      <div class="shutter-pane" data-side="wire">
        <div class="lens-head">
          <strong>{p.wireTitle ?? "Public Wire View (Observers & Validators)"}</strong>
        </div>
        <Facts of={p.wireFacts} />
        <Show when={p.wireHexPreview}>
          {hexStr => <pre>{hexStr()}</pre>}
        </Show>
      </div>
    </div>
  );
}

/** Deterministic `data-intent` JSON-schema DOM hook + copyable CLI & TypeScript SDK calls for AI agents and operators. */
export function AgentIntentHook(p: {
  intent: string;
  schema: Record<string, unknown>;
  cli: string;
  sdk: string;
}) {
  const schemaJson = () => JSON.stringify(p.schema);
  return (
    <div class="lens-ribbon" data-intent={p.intent} data-intent-schema={schemaJson()}>
      <div class="lens-head">
        <strong>Wire / Agent Automation · {p.intent}</strong>
        <div class="actions">
          <CopyButton text={p.cli} name="Copy CLI" />
          <CopyButton text={p.sdk} name="Copy TS SDK" />
          <CopyButton text={schemaJson()} name="Copy JSON Schema" />
        </div>
      </div>
      <div class="pair">
        <div>
          <small>CLI invocation</small>
          <pre>{p.cli}</pre>
        </div>
        <div>
          <small>TypeScript SDK</small>
          <pre>{p.sdk}</pre>
        </div>
      </div>
    </div>
  );
}

const done = async (text: string) => navigator.clipboard.writeText(text);
/** Bytes or an address, cut to fit. A press copies all of it. */
export function Copy(p: { text: string; head?: number; tail?: number; what: string }) {
  const [feedback, set] = createSignal("");
  return (
    <button
      type="button"
      class="copy"
      title={p.text.length > 200 ? "Copy " + p.what : p.text}
      aria-label={`Copy ${p.what}: ${short(p.text, 40, 0)}`}
      onClick={() =>
        void done(p.text).then(
          () => {
            set("Copied");
            setTimeout(() => set(""), 1200);
          },
          () => { set("Copy failed"); setTimeout(() => set(""), 1800); },
        )
      }
    >
      <span aria-live="polite">{feedback() || short(p.text, p.head ?? 6, p.tail ?? 4)}</span>
      <svg aria-hidden="true" width="14" height="14" viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.3">
        <rect x="5" y="5" width="9" height="9" rx="1.5" /><path d="M3 11H2V2h9v1" />
      </svg>
    </button>
  );
}

/** A button that copies `text`, and says so. */
export function CopyButton(p: { text: string; name: string; primary?: boolean }) {
  const [is, set] = createSignal<"" | "Copied" | "Not copied">("");
  return (
    <button
      type="button"
      classList={{ primary: p.primary }}
      onClick={() =>
        void done(p.text)
          .then(
            () => set("Copied"),
            () => set("Not copied"),
          )
          .then(() => setTimeout(() => set(""), 1500))
      }
    >
      {is() || p.name}
    </button>
  );
}

export function Choice<T extends string>(p: { name: string; of: readonly (readonly [T, string])[]; value: T; set: (v: T) => void }) {
  return (
    <div class="choice" role="group" aria-label={p.name}>
      <For each={p.of}>
        {([v, text]) => (
          <button type="button" aria-pressed={p.value === v} onClick={() => p.set(v)}>
            {text}
          </button>
        )}
      </For>
    </div>
  );
}

export function Field(p: {
  name: string;
  unit?: string;
  value: string;
  set: (v: string) => void;
  numeric?: boolean;
  placeholder?: string;
  help?: JSX.Element;
  area?: boolean;
}) {
  return (
    <label class="field">
      <span>{p.name}</span>
      <span class="box">
        <Show
          when={p.area}
          fallback={
            <input
              type="text"
              value={p.value}
              placeholder={p.placeholder ?? ""}
              inputmode={p.numeric ? "decimal" : "text"}
              autocomplete="off"
              autocapitalize="off"
              spellcheck={false}
              onInput={e => p.set(e.currentTarget.value)}
            />
          }
        >
          <textarea
            rows={2}
            value={p.value}
            placeholder={p.placeholder ?? ""}
            autocomplete="off"
            autocapitalize="off"
            spellcheck={false}
            onInput={e => p.set(e.currentTarget.value)}
          />
        </Show>
        <Show when={p.unit}>
          <em>{p.unit}</em>
        </Show>
      </span>
      <Show when={p.numeric && eitherWay(p.value)} fallback={<Show when={p.help}><small>{p.help}</small></Show>}>
        {why => <small role="alert">{why()}</small>}
      </Show>
    </label>
  );
}

const Sign = (p: { of: string }) => (
  <Show
    when={p.of === "SOL"}
    fallback={
      <svg viewBox="0 0 20 20" width="20" height="20" aria-hidden="true">
        <circle cx="10" cy="10" r="10" fill="#1e6f54" />
        <path
          d="M10 4.5v11M13 7.2c-.5-1-1.6-1.5-3-1.5-1.7 0-3 .8-3 2.1 0 2.9 6.1 1.3 6.1 4.2 0 1.4-1.4 2.2-3.1 2.2-1.6 0-2.8-.6-3.2-1.7"
          fill="none"
          stroke="#fff"
          stroke-width="1.3"
        />
      </svg>
    }
  >
    <svg viewBox="0 0 20 20" width="20" height="20" aria-hidden="true">
      <circle cx="10" cy="10" r="10" fill="#14101f" />
      <path d="M6.8 6h8l-1.7 1.9h-8zM5.1 9.1h8l1.7 1.9h-8zM6.8 12.2h8l-1.7 1.9h-8z" fill="#c9b6ff" />
    </svg>
  </Show>
);

export const Token = (p: { of: string }) => (
  <span class="token">
    <Sign of={p.of} />
    {p.of}
  </span>
);

export function Sum(p: {
  name: string;
  of: string;
  value: string;
  set?: (v: string) => void;
  most?: bigint | undefined;
  places?: number;
  has?: JSX.Element;
  coming?: boolean;
  label?: string;
}) {
  const part = (n: bigint) => {
    const d = 10n ** BigInt(p.places ?? 9);
    const whole = n / d;
    const rest = (n % d).toString().padStart(p.places ?? 9, "0").replace(/0+$/, "");
    p.set?.(whole + (rest && "." + rest));
  };
  return (
    <div class="sum" classList={{ answers: !p.set }}>
      <div class="sum-top">
        <span>{p.name}</span>
        <Show when={p.has !== undefined}>
          <small>{p.has}</small>
        </Show>
        <Show when={p.set && p.most !== undefined && p.most > 0n}>
          <button type="button" class="mini" onClick={() => part(p.most! / 2n)}>
            Half
          </button>
          <button type="button" class="mini" onClick={() => part(p.most!)}>
            Max
          </button>
        </Show>
      </div>
      <div class="sum-row">
        <Show
          when={p.set}
          fallback={
            <output aria-label={p.label ?? p.name}>
              <Show when={!p.coming} fallback={<span class="skeleton" aria-label="Quoting locally" />}>
                {p.value || "–"}
              </Show>
            </output>
          }
        >
          <input
            type="text"
            aria-label={p.label ?? p.name}
            value={p.value}
            placeholder="0"
            inputmode="decimal"
            autocomplete="off"
            spellcheck={false}
            onInput={e => p.set!(e.currentTarget.value)}
          />
        </Show>
        <Token of={p.of} />
      </div>
      <Show when={p.set && eitherWay(p.value)}>
        {why => (
          <p class="outcome" role="alert" data-is="failed">
            {why()}
          </p>
        )}
      </Show>
    </div>
  );
}

export const Turn = (p: { turn: () => void }) => (
  <button type="button" class="turn" aria-label="Turn it around" onClick={() => p.turn()}>
    <svg viewBox="0 0 20 20" width="16" height="16" aria-hidden="true">
      <path
        d="M7 4v12M7 16l-3-3M7 16l3-3M13 16V4M13 4l-3 3M13 4l3 3"
        fill="none"
        stroke="currentColor"
        stroke-width="1.6"
        stroke-linecap="round"
        stroke-linejoin="round"
      />
    </svg>
  </button>
);

export const Bar = (p: { of: number; tone?: "good" | "bad" }) => (
  <svg class="bar" data-tone={p.tone} viewBox="0 0 100 6" preserveAspectRatio="none" aria-hidden="true">
    <rect width={Math.max(1, Math.min(100, p.of * 100))} height="6" />
  </svg>
);

export const Lines = (p: { of: readonly (Fact | undefined | false)[] }) => (
  <dl class="lines">
    <For each={p.of.filter(x => !!x) as Fact[]}>
      {([name, value, tone]) => (
        <div>
          <dt>{name}</dt>
          <dd data-tone={tone}>{value}</dd>
        </div>
      )}
    </For>
  </dl>
);

export function Sheet(p: { title: string; open: boolean; close: () => void; children: JSX.Element }) {
  let at!: HTMLDialogElement;
  createEffect(() => {
    if (p.open && !at.open) at.showModal();
    else if (!p.open && at.open) at.close();
  });
  return (
    <dialog
      ref={at}
      class="sheet"
      aria-label={p.title}
      onClose={() => p.close()}
      onPointerDown={e => {
        if (e.target === at) at.close();
      }}
    >
      <Show when={p.open}>
        <div>
          <header>
            <h2>{p.title}</h2>
            <button type="button" class="close" aria-label="Close" onClick={() => at.close()}>
              ×
            </button>
          </header>
          {p.children}
        </div>
      </Show>
    </dialog>
  );
}

export function Tabs<T extends string>(p: { name: string; of: readonly (readonly [T, string])[]; value: T; set: (v: T) => void }) {
  return (
    <div class="switch" role="group" aria-label={p.name}>
      <For each={p.of}>
        {([v, text]) => (
          <button type="button" aria-pressed={p.value === v} onClick={() => p.set(v)}>
            {text}
          </button>
        )}
      </For>
    </div>
  );
}

export function doing(run: () => Promise<string | void>) {
  const [state, setState] = createSignal<{ is: "idle" | "busy" } | { is: "done" | "failed"; text: string }>({ is: "idle" });
  const start = async () => {
    if (state().is === "busy") return;
    setState({ is: "busy" });
    try {
      const text = await run();
      setState(text ? { is: "done", text } : { is: "idle" });
    } catch (e) {
      setState({ is: "failed", text: said(e) });
    }
  };
  return {
    state,
    start,
    clear: () => {
      if (state().is !== "busy") setState({ is: "idle" });
    },
  };
}
export type Doing = ReturnType<typeof doing>;
export const Outcome = (p: { of: Doing }) => {
  const text: Accessor<string> = () => {
    const s = p.of.state();
    return "text" in s ? s.text : "";
  };
  return (
    <p class="outcome" role={p.of.state().is === "failed" ? "alert" : "status"} data-is={p.of.state().is}>
      {text()}
    </p>
  );
};
export function Go(p: { of: Doing; name: string; busy?: string | undefined; quiet?: boolean; disabled?: boolean }) {
  return (
    <div class="go">
      <button
        type="button"
        classList={{ primary: !p.quiet }}
        disabled={p.disabled || p.of.state().is === "busy"}
        aria-busy={p.of.state().is === "busy"}
        onClick={() => void p.of.start()}
      >
        {p.of.state().is === "busy" ? (p.busy ?? "Working…") : p.name}
      </button>
      <Outcome of={p.of} />
    </div>
  );
}

export function Code2D(p: { text: string; what: string }) {
  const made = () => encode(p.text, { ecc: "M", border: 3 });
  const dark = () =>
    made()
      .data.flatMap((row, y) => row.flatMap((on, x) => (on ? [`M${x} ${y}h1v1h-1z`] : [])))
      .join("");
  return (
    <svg class="qr" role="img" aria-label={p.what} viewBox={`0 0 ${made().size} ${made().size}`} shape-rendering="crispEdges">
      <rect width="100%" height="100%" fill="#fff" />
      <path d={dark()} fill="#000" />
    </svg>
  );
}
