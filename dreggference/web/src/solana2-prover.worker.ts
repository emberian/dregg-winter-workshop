// SPDX-License-Identifier: AGPL-3.0-or-later
// The wallet's prover beside the Solana² page, one worker a proof.
import { fetched, prover, serveProver } from "../wallet-ext/src/prover";
import { proverModule } from "./vault-urls";

serveProver(prover(() => fetched(proverModule)));
