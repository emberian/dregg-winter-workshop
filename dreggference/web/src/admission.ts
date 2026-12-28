// SPDX-License-Identifier: AGPL-3.0-or-later
// What is in an admission, byte for byte (`solana_squared::credentials::Admission::to_bytes`, `UniformBlindVcPresentation::to_wire_bytes`): all that a venue
// gets of whoever comes to it. The page reads the bytes that were handed in, and not what the wallet says of them.
import { Reader } from "./format.ts";

export type Part = { name: string; bytes: number; value?: string; what: string };
const text = (r: Reader, n: number) => new TextDecoder().decode(r.take(n));

/** Every part of `admission`, in order. The parts have all its bytes, or this throws. */
export function partsOf(admission: string): { shown: { mask: bigint; attributes: bigint[]; range: [bigint, bigint]; scope: string; tag: string }; parts: Part[]; total: number } {
  const r = new Reader(admission), parts: Part[] = [], total = admission.length / 2;
  const add = (name: string, what: string, from: number, value?: string) => { parts.push({ name, what, bytes: r.at - from, ...(value !== undefined && { value }) }); };
  const hash = (name: string, what: string) => { const from = r.at, h = r.hex(32); add(name, what, from, h); return h; };
  const number = (name: string, what: string) => { const from = r.at, n = r.u64(); add(name, what, from, String(n)); return n; };
  const blob = (name: string, what: string) => { const from = r.at; r.take(r.u32()); add(name, what, from); };
  if (text(r, 5) !== "SQAD2") throw new Error("Not an admission.");
  if (r.u8() !== 0) throw new Error("This one shows a credential of another kind than the network's own issuer gives.");
  r.u32();
  if (text(r, 4) !== "UVP1") throw new Error("Not a presentation of a credential.");
  r.u8();
  add("Form", "Which kind of message this is, its length, and the proof's parameters", 0);
  hash("Issuer's list", "The root of the list that the credential is in");
  hash("Issuer", "The digest of the issuer's key");
  number("Kind of credential", "The schema's number");
  number("Era", "The day of the issuer's list");
  const mask = number("Which are shown", "One bit for each attribute that is shown");
  const from = r.at, attributes = Array.from({ length: 6 }, () => r.u64());
  add("Attributes", "Those that are shown. Every other one is a zero here", from, attributes.join(", "));
  const range: [bigint, bigint] = [number("At least", "The lower bound that the first attribute is proved to be above"), number("At most", "The upper bound")];
  const scope = hash("Scope", "What the tag is for"), tag = hash("Tag", "The credential's name in this scope alone");
  const door = r.at;
  r.take(32 * 3 + 8 * 4);
  add("The venue's door", "A key and its rights that everybody at this venue has", door);
  hash("Port", "Ties the note's proof to this credential. Zeros where there is no note");
  const keys = r.at;
  r.take(2 * (1312 + 2420));
  add("Two keys and signatures", "The issuer's under its list, and the door's under this message", keys);
  blob("Proof of the credential", "It says that all of this is so, and nothing else");
  const kind = r.at, note = r.u8();
  add("With a note", "Whether a proof about a note follows", kind, note ? "yes" : "no");
  if (note === 1) {
    const own = r.at;
    r.take(32 * 10 + 16);
    add("The note's statement", "The names the note is spent under, and commitments that hide it", own);
    blob("Proof of ownership", "The note is the spender's");
    for (const n of ["The note", "The empty second note"]) {
      const roots = r.at;
      r.take(64);
      add("The venue's sets", "The roots of the clean set and of the bad one", roots);
      blob("Proof that it is clean", n + " is in the clean set and not in the bad one");
    }
  } else if (note !== 0) throw new Error("Not an admission.");
  if (r.left !== 0) throw new Error("The admission has more in it than its parts.");
  return { shown: { mask, attributes, range, scope, tag }, parts, total };
}
