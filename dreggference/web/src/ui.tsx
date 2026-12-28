// SPDX-License-Identifier: AGPL-3.0-or-later
// What the pages are made of: panels, readouts, forms, and the three lenses of a panel with the blocks that Verify and Wire add.
import { type Accessor, For, type JSX, Show, createEffect, createMemo, createSignal, mergeProps } from "solid-js";
import { encode } from "uqr";
import { unconfirmed } from "../wallet-ext/src/node";
import { eitherWay } from "../wallet-ext/src/wire";
import { said, short } from "./format";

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

const LENSES = [["use", "Use"], ["verify", "Verify / Math"], ["wire", "Wire / Agent"]] as const;
/** One panel under three lenses. The form under Use stays mounted, with what was typed in it, while another lens is read. */
export function Lenses(p: { children: JSX.Element; verify: JSX.Element; wire: JSX.Element }) {
  const [lens, select] = createSignal<typeof LENSES[number][0]>("use");
  return (
    <div class="lenses">
      <Tabs name="Lens" of={LENSES} value={lens()} set={select} />
      <div class="lens" hidden={lens() !== "use"}>{p.children}</div>
      <Show when={lens() !== "use"}>
        <div class="lens">{lens() === "verify" ? p.verify : p.wire}</div>
      </Show>
    </div>
  );
}

/** Side-by-side "Your View vs Public Wire View" privacy shutter for Wire / Agent lens. */
export function PrivacyShutter(p: {
  yourTitle?: string;
  wireTitle?: string;
  /** With whom, where what is sent has the terms themselves. */
  shared?: string | undefined;
  yourFacts: readonly Fact[];
  wireFacts: readonly Fact[];
  wireHexPreview?: string;
}) {
  return (
    <div class="shutter-grid" role="region" aria-label="Your View versus Public Wire View">
      <div class="shutter-pane" data-side="yours">
        <div class="lens-head">
          <strong>{p.yourTitle ?? "Your Private View (Device Only)"}</strong>
          <Badge kind="browser">{p.shared ?? "On this device"}</Badge>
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
  const [state, setState] = createSignal<{ is: "idle" | "busy" } | { is: "done" | "failed" | "unconfirmed"; text: string }>({ is: "idle" });
  const start = async () => {
    if (state().is === "busy") return;
    setState({ is: "busy" });
    try {
      const text = await run();
      setState(text ? { is: "done", text } : { is: "idle" });
    } catch (e) {
      setState({ is: unconfirmed(e) ? "unconfirmed" : "failed", text: said(e) });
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
/** Whether `open` has held since this was shown. After each batch nothing counts as ready for a moment, until the light client has the batch too. A form that stood under that condition was
 * made anew then, and lost what was typed in it or what came of it. It stays by this one, and asks for the condition itself before it does anything.
 * `shut` is a refusal that is no matter of a moment: it closes the form, until `open` holds again. */
export const onceOpen = (open: () => boolean, shut: () => boolean = () => false) => createMemo<boolean>(was => !shut() && (was || open()), false);

export function Go(p: { of: Doing; name: string; busy?: string | undefined; quiet?: boolean; disabled?: boolean; children?: JSX.Element }) {
  // Solid reads `of={doing(...)}` anew at every use: each would be another action, and what this one says would be in none of them.
  const of = createMemo(() => p.of);
  return (
    <div class="go">
      <button
        type="button"
        classList={{ primary: !p.quiet }}
        disabled={p.disabled || of().state().is === "busy"}
        aria-busy={of().state().is === "busy"}
        onClick={() => void of().start()}
      >
        {of().state().is === "busy" ? (p.busy ?? "Working…") : p.name}
      </button>
      {p.children ?? <Outcome of={of()} />}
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

/** Related readings share a surface. Each child owns its link and updates in place. */
export function MetricStrip(p: { label: string; children: JSX.Element }) {
  return <dl class="metric-strip" aria-label={p.label}>{p.children}</dl>;
}

export function Metric(p: { label: string; value: JSX.Element; note?: JSX.Element }) {
  return <div><dt>{p.label}</dt><dd>{p.value}</dd>
    <Show when={p.note != null}><dd class="metric-note">{p.note}</dd></Show>
  </div>;
}

/** Compare quantities in the same units. A missing or zero limit has no proportion. */
export function DepthBar(p: { label: string; value: bigint; limit: bigint; reading: string }) {
  const fill = () => p.limit > 0n ? Number(p.value * 10000n / p.limit) / 10000 : 0;
  return <div class="depth-bar">
    <Show when={p.limit > 0n} fallback={<span>{p.label} {p.reading}</span>}>
      <Meter label={p.label} reading={p.reading} fill={fill()} tone={p.value > p.limit ? "bad" : "ok"} />
    </Show>
  </div>;
}

/** Equally spaced samples, oldest first. Keep zero on the scale for duration series. */
export function SparklineSvg(p: { label: string; values: readonly number[] }) {
  const points = createMemo(() => {
    const values = p.values;
    if (values.length < 2 || !values.every(n => Number.isFinite(n) && n >= 0)) return;
    const max = Math.max(...values) || 1;
    return values.map((v, i) => (i * 120 / (values.length - 1)) + "," + (26 - v * 24 / max)).join(" ");
  });
  return <Show when={points()}>{line =>
    <svg class="sparkline" viewBox="0 0 120 28" preserveAspectRatio="none" role="img" aria-label={p.label}>
      <title>{p.label}</title>
      <polygon points={"0,28 " + line() + " 120,28"} fill="currentColor" fill-opacity=".12" />
      <polyline points={line()} stroke="currentColor" stroke-width="1.6" stroke-linejoin="round" vector-effect="non-scaling-stroke" fill="none" />
    </svg>
  }</Show>;
}

export function StageStepper(p: { label: string; stages: readonly { name: string; done: boolean; detail: JSX.Element }[] }) {
  return <ol class="stage-stepper" aria-label={p.label}>
    <For each={p.stages}>{step => <li data-done={step.done}>
      <strong><span aria-hidden="true">{step.done ? "✓" : "○"}</span> {step.name}</strong>
      <small>{step.detail}</small>
    </li>}</For>
  </ol>;
}

/** Read-only reproduction is always available separately from any signed action. */
export function ProvenanceFooter(p: { paths: readonly string[]; children: JSX.Element; action?: JSX.Element }) {
  const read = () => p.paths.map(path => 'curl -fsS "$NODE' + path + '"').join("\n");
  return <section class="provenance" aria-label="Evidence and commands">
    <details class="chapter"><summary>What is proved</summary>{p.children}</details>
    <details class="chapter"><summary>Read via API</summary>
      <p class="note">Set <code>NODE</code> to your node URL. <a href="#/docs/http-api">Node API reference</a></p>
      <div class="snippet"><pre>{read()}</pre><CopyButton text={read()} name="Copy read commands" /></div>
    </details>
    {p.action}
  </section>;
}
