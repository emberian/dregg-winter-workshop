-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.StakersCertifyKept
import SolanaLift.Vault.StakersUnbondKept
import SolanaLift.Vault.StakersReleaseKept
import SolanaLift.Vault.StakersSlashKept
import SolanaLift.Vault.StakersShareKept
import SolanaLift.Vault.StakersBondKept

/-! The six instructions of the stakers, each with its theorem that the vault's port and all its records are as they were (`StakersAside.aside_kept`). -/
