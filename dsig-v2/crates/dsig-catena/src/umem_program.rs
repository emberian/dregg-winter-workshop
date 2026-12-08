//! Catena kernels as `Umem` programs.
//!
//! [`catena_umem_program`] takes a definition upstream catena-lang compiled, lowers it to a
//! region ([`catena_to_region`]), fixes its input widths, and binds its inputs and outputs to
//! `Umem` pages through a [`PortMap`] ([`dsig_hypergraph::umem_ports`]): ROM cells for weights
//! and the sensory inbox, owned RAM cells for recurrent state, one-shot RAM cells for values the
//! kernel may use once. The port map is checked against the region by the `Usage × WidthGrade`
//! coeffect checker before the program exists, so a kernel that copies a one-shot value, or a
//! map that names one RAM cell twice, never reaches the prover.

use dsig_hypergraph::kernel_receipt::RegionKernel;
use dsig_hypergraph::pancake_catena_weld::ProofSpec;
use dsig_hypergraph::umem_ports::{PortError, PortMap, UmemProgram};

use crate::{CatenaError, CatenaProgram, catena_to_region};

#[derive(Debug)]
pub enum CatenaUmemError {
    /// Upstream compilation or the lowering refused the definition.
    Catena(CatenaError),
    /// The port map does not type against the lowered region (or the region has no circuit at
    /// these widths).
    Port(PortError),
}

impl core::fmt::Display for CatenaUmemError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Catena(e) => write!(f, "{e}"),
            Self::Port(e) => write!(f, "{e}"),
        }
    }
}

impl std::error::Error for CatenaUmemError {}

impl From<CatenaError> for CatenaUmemError {
    fn from(e: CatenaError) -> Self {
        Self::Catena(e)
    }
}

impl From<PortError> for CatenaUmemError {
    fn from(e: PortError) -> Self {
        Self::Port(e)
    }
}

/// The `Umem` program of the compiled definition `def` at `input_bits`, bound by `ports`.
pub fn catena_umem_program(
    prog: &CatenaProgram,
    def: &str,
    input_bits: Vec<u32>,
    ports: PortMap,
) -> Result<UmemProgram, CatenaUmemError> {
    if !prog.lowered_by_codegen(def) {
        return Err(CatenaError::Definition(format!("`{def}` was not lowered from an entry point")).into());
    }
    let region = catena_to_region(prog, def)?;
    let kernel = RegionKernel::new(region, ProofSpec { input_bits }).map_err(PortError::Receipt)?;
    Ok(UmemProgram::new(kernel, ports)?)
}

#[cfg(test)]
mod tests {
    use catena_lang::codegen::GpuDialect;
    use dsig_hypergraph::kernel_receipt::pinned;
    use dsig_hypergraph::umem_ports::{Cell, InPort, group_delta};

    use super::*;
    use crate::sources;

    const DEF: &str = "stdlib.qwen35.quantized.group-project-delta";

    #[test]
    fn the_compiled_group_delta_kernel_is_the_pinned_umem_program() {
        let prog = CatenaProgram::compile(
            sources::with_core_stdlib(&[sources::MEMORY_HEX, sources::NUMERIC_HEX, sources::QWEN35_QUANTIZED_GROUP_DELTA_HEX]),
            &[DEF],
            GpuDialect::Hip,
        )
        .unwrap();
        let bits = vec![pinned::CATENA_GROUP_DELTA_INPUT_BITS; pinned::CATENA_GROUP_DELTA_INPUTS];
        let compiled = catena_umem_program(&prog, DEF, bits.clone(), group_delta::ports()).unwrap();
        let from_pins = UmemProgram::new(pinned::catena_group_delta().unwrap(), group_delta::ports()).unwrap();
        assert_eq!(compiled.digest(), from_pins.digest());

        // The compiled kernel's state is read twice: it cannot be a one-shot port.
        let mut ports = group_delta::ports();
        ports.inputs[11] = InPort::RamOnce(Cell::new(group_delta::STATE, 1));
        assert!(matches!(
            catena_umem_program(&prog, DEF, bits, ports),
            Err(CatenaUmemError::Port(PortError::Fanout { input: 11, uses: 2 }))
        ));
    }
}
