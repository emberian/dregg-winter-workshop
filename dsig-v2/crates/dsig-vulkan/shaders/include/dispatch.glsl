// src/ffi.rs dispatch_grid sends a logical one-dimensional dispatch as rows.
// The ninth push word (byte 32) counts real groups, excluding padding at the
// end of the last row. The early return in main is uniform across a workgroup,
// including kernels with shared memory barriers or subgroup operations.
uint dsigGroupID() {
    return gl_WorkGroupID.y * gl_NumWorkGroups.x + gl_WorkGroupID.x;
}

// For kernels with one-dimensional local sizes. Kernels with 2D local sizes
// map dsigGroupID() to a tile and retain both local coordinates.
uint dsigGlobalX() {
    return dsigGroupID() * gl_WorkGroupSize.x + gl_LocalInvocationID.x;
}
