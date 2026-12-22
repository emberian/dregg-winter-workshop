// The offline Pool5 deployment the Solana harnesses replay; the shipped Devnet description names none.
// Vite, esbuildSite and siteSolana read the same variable, so import this before starting a server.
process.env.VITE_DREGG_NETWORK ??= "../fixtures/network/pool5-devnet.json";
