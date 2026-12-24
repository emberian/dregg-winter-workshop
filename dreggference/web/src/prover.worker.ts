// SPDX-License-Identifier: AGPL-3.0-or-later
// The wallet's prover beside this page, one worker a proof.
import { fetched, prover, serveProver } from "../wallet-ext/src/prover";
import artModule from "./wasm/art.wasm?url";
import namesModule from "./wasm/names.wasm?url";
import proverModule from "./wasm/prover.wasm?url";

serveProver(prover(() => fetched(proverModule), () => fetched(namesModule), () => fetched(artModule)));
