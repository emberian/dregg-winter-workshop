// Development, local SDK checks and the portable bundle use the canonical
// names. The production build emits immutable URLs for this exact ABI.
export const inlineVault = "/dreggfi_vault.wasm";
export const threadedVault = "/dreggfi_vault_mt.wasm";
// The Solana² wallet's module and its prover (`npm run build:wallet`).
export const walletModule = "/solana2/wallet.wasm";
export const proverModule = "/solana2/prover.wasm";
