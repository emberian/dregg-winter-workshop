//! Minimal zero-dependency Linux/macOS 64-bit Vulkan 1.2+ dynamic loader (`dlopen`)
//! and RAII compute engine for SPIR-V devices with `shaderInt64`.
//!
//! All `unsafe` FFI calls in `qsag-accel` are strictly isolated inside this single module.
//!
//! # Job data residue and the host wipe
//!
//! Every job writes its inputs to the host-mapped staging buffer, and its command buffer copies
//! them to VRAM, computes, copies the result back to staging and zero-fills the VRAM it used.
//! Inputs and outputs may be secret. Each `exec_*` entry point runs under `RawVulkanEngine::run_job`,
//! which settles the staging buffer on every exit (success, `?` return, or unwind):
//!
//! * The host wipes staging only while the engine is `Ready`, meaning every submission it ever
//!   made has been proven complete by its fence or by a `vkDeviceWaitIdle` that returned
//!   `VK_SUCCESS`. The device reads and writes staging by DMA while a submission is live, so a
//!   wipe issued earlier could run before the job's copy-back and leave the output behind.
//! * A job that fails before `vkQueueSubmit` never reached the device and is wiped at once.
//! * A job whose submit or fence wait fails without device loss leaves the engine
//!   `InFlightQuarantined`. One `vkDeviceWaitIdle` is attempted on the way out; if it succeeds the
//!   residue is wiped, otherwise the byte count is kept and the wipe happens at the next
//!   successful idle (the next job's `ensure_ready`, or teardown). No job runs in between.
//!
//! Limit: after `VK_ERROR_DEVICE_LOST` nothing in Vulkan proves that the device has stopped
//! touching the buffers, and the VRAM zero-fill is part of the lost command buffer. The engine
//! then refuses every later job and does not wipe while it is live. Teardown wipes and frees only
//! if `vkDeviceWaitIdle` returns `VK_SUCCESS`; otherwise it detaches every handle, and the
//! staging mapping and the VRAM allocations keep the failed job's data until the process exits
//! and the driver reclaims them. A host that sends secrets to this backend must treat a
//! device-lost error as a reason to end the process.
//!
//! A host mapping that a job displaces is cleared before it is freed by a volatile zero fill of
//! its whole capacity (`destroy_gpu_buffer`). No buffer is allocated, replaced or freed, no
//! descriptor set is written and no command pool is reset unless the engine is `Ready`; `run_job`
//! establishes that first.

use core::ffi::{c_char, c_void};
use core::mem::{MaybeUninit, size_of};
use core::ptr::{null, null_mut};

use crate::KernelSlot;
use crate::goldilocks::{gl_inv_or_zero, gl_neg, gl_reduce_u64, goldilocks_primitive_root};
use crate::spirv_kernels::spirv_kernel_words;
use crate::vulkan::{VulkanDeviceInfo, VulkanError};

const RTLD_NOW: i32 = 2;
const RTLD_LOCAL: i32 = 0;

#[cfg_attr(target_os = "linux", link(name = "dl"))]
unsafe extern "C" {
    fn dlopen(filename: *const c_char, flags: i32) -> *mut c_void;
    fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
    fn dlclose(handle: *mut c_void) -> i32;
}

const VK_SUCCESS: i32 = 0;
const VK_TRUE: u32 = 1;
const VK_WHOLE_SIZE: u64 = u64::MAX;

const fn vk_make_api_version(variant: u32, major: u32, minor: u32, patch: u32) -> u32 {
    (variant << 29) | (major << 22) | (minor << 12) | patch
}

const VK_API_VERSION_1_2: u32 = vk_make_api_version(0, 1, 2, 0);
const VK_API_VERSION_1_3: u32 = vk_make_api_version(0, 1, 3, 0);

const VK_STRUCTURE_TYPE_APPLICATION_INFO: u32 = 0;
const VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO: u32 = 1;
const VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO: u32 = 2;
const VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO: u32 = 3;
const VK_STRUCTURE_TYPE_SUBMIT_INFO: u32 = 4;
const VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO: u32 = 5;
const VK_STRUCTURE_TYPE_FENCE_CREATE_INFO: u32 = 8;
const VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO: u32 = 12;
const VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO: u32 = 16;
const VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO: u32 = 18;
const VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO: u32 = 29;
const VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO: u32 = 30;
const VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO: u32 = 32;
const VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO: u32 = 33;
const VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO: u32 = 34;
const VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET: u32 = 35;
const VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO: u32 = 39;
const VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO: u32 = 40;
const VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO: u32 = 42;
const VK_STRUCTURE_TYPE_MEMORY_BARRIER: u32 = 46;

const VK_PHYSICAL_DEVICE_TYPE_INTEGRATED_GPU: u32 = 1;
const VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU: u32 = 2;
const VK_PHYSICAL_DEVICE_TYPE_VIRTUAL_GPU: u32 = 3;
const VK_PHYSICAL_DEVICE_TYPE_CPU: u32 = 4;

const VK_INSTANCE_CREATE_ENUMERATE_PORTABILITY_BIT_KHR: u32 = 0x0000_0001;
const VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SUBGROUP_PROPERTIES: u32 = 1_000_094_000;

/// Canonical runtime search order for the Vulkan loader / MoltenVK ICD on macOS Apple Silicon.
#[cfg_attr(not(target_os = "macos"), allow(dead_code))]
pub(crate) const MACOS_VULKAN_LIB_CANDIDATES: [&core::ffi::CStr; 2] = [
    c"/opt/homebrew/lib/libvulkan.1.dylib",
    c"/opt/homebrew/lib/libMoltenVK.dylib",
];

const VK_QUEUE_GRAPHICS_BIT: u32 = 1;
const VK_QUEUE_COMPUTE_BIT: u32 = 2;
const VK_QUEUE_TRANSFER_BIT: u32 = 4;

const VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT: u32 = 1;
const VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT: u32 = 2;
const VK_MEMORY_PROPERTY_HOST_COHERENT_BIT: u32 = 4;
const VK_MEMORY_PROPERTY_HOST_CACHED_BIT: u32 = 8;
const VK_MEMORY_PROPERTY_DEVICE_UNCACHED_BIT_AMD: u32 = 128;

const VK_BUFFER_USAGE_TRANSFER_SRC_BIT: u32 = 1;
const VK_BUFFER_USAGE_TRANSFER_DST_BIT: u32 = 2;
const VK_BUFFER_USAGE_STORAGE_BUFFER_BIT: u32 = 32;
const VK_SHARING_MODE_EXCLUSIVE: u32 = 0;

const VK_SHADER_STAGE_COMPUTE_BIT: u32 = 32;
const VK_DESCRIPTOR_TYPE_STORAGE_BUFFER: u32 = 7;
const VK_PIPELINE_BIND_POINT_COMPUTE: u32 = 1;

const VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT: u32 = 2;
const VK_COMMAND_BUFFER_LEVEL_PRIMARY: u32 = 0;
const VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT: u32 = 1;

const VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT: u32 = 2048;
const VK_PIPELINE_STAGE_TRANSFER_BIT: u32 = 4096;
const VK_PIPELINE_STAGE_HOST_BIT: u32 = 16384;

const VK_ACCESS_SHADER_READ_BIT: u32 = 32;
const VK_ACCESS_SHADER_WRITE_BIT: u32 = 64;
const VK_ACCESS_TRANSFER_READ_BIT: u32 = 2048;
const VK_ACCESS_TRANSFER_WRITE_BIT: u32 = 4096;
const VK_ACCESS_HOST_READ_BIT: u32 = 8192;

const FEATURE_SHADER_INT64_INDEX: usize = 40;
const MIN_BUFFER_ALLOC_BYTES: u64 = 4096;

type VkInstance = *mut c_void;
type VkPhysicalDevice = *mut c_void;
type VkDevice = *mut c_void;
type VkQueue = *mut c_void;
type VkCommandBuffer = *mut c_void;

type VkBuffer = u64;
type VkDeviceMemory = u64;
type VkShaderModule = u64;
type VkDescriptorSetLayout = u64;
type VkPipelineLayout = u64;
type VkPipeline = u64;
type VkDescriptorPool = u64;
type VkDescriptorSet = u64;
type VkCommandPool = u64;
type VkFence = u64;

#[repr(C)]
struct VkApplicationInfo {
    s_type: u32,
    p_next: *const c_void,
    p_application_name: *const c_char,
    application_version: u32,
    p_engine_name: *const c_char,
    engine_version: u32,
    api_version: u32,
}
const _: () = assert!(size_of::<VkApplicationInfo>() == 48);

#[repr(C)]
struct VkInstanceCreateInfo {
    s_type: u32,
    p_next: *const c_void,
    flags: u32,
    p_application_info: *const VkApplicationInfo,
    enabled_layer_count: u32,
    pp_enabled_layer_names: *const *const c_char,
    enabled_extension_count: u32,
    pp_enabled_extension_names: *const *const c_char,
}
const _: () = assert!(size_of::<VkInstanceCreateInfo>() == 64);

#[repr(C, align(8))]
struct VkPhysicalDevicePropertiesRaw {
    api_version: u32,
    driver_version: u32,
    vendor_id: u32,
    device_id: u32,
    device_type: u32,
    device_name: [u8; 256],
    pipeline_cache_uuid: [u8; 16],
    _pad_limits: u32,
    limits_and_sparse: [u8; 528],
}
const _: () = assert!(size_of::<VkPhysicalDevicePropertiesRaw>() == 824);

impl VkPhysicalDevicePropertiesRaw {
    fn read_limits_u32(&self, rel_offset: usize) -> u32 {
        let mut b = [0u8; 4];
        b.copy_from_slice(&self.limits_and_sparse[rel_offset..rel_offset + 4]);
        u32::from_ne_bytes(b)
    }

    fn max_storage_buffer_range(&self) -> u32 {
        self.read_limits_u32(324 - 296)
    }

    fn max_push_constants_size(&self) -> u32 {
        self.read_limits_u32(328 - 296)
    }

    fn max_compute_work_group_count_x(&self) -> u32 {
        self.read_limits_u32(516 - 296)
    }

    fn max_compute_work_group_invocations(&self) -> u32 {
        self.read_limits_u32(528 - 296)
    }
}

#[repr(C)]
#[derive(Clone, Copy)]
struct VkPhysicalDeviceFeatures {
    flags: [u32; 55],
}
const _: () = assert!(size_of::<VkPhysicalDeviceFeatures>() == 220);

#[repr(C)]
#[derive(Clone, Copy)]
struct VkMemoryType {
    property_flags: u32,
    heap_index: u32,
}
const _: () = assert!(size_of::<VkMemoryType>() == 8);

#[repr(C)]
#[derive(Clone, Copy)]
struct VkMemoryHeap {
    size: u64,
    flags: u32,
    _pad: u32,
}
const _: () = assert!(size_of::<VkMemoryHeap>() == 16);

#[repr(C)]
#[derive(Clone, Copy)]
struct VkPhysicalDeviceMemoryProperties {
    memory_type_count: u32,
    memory_types: [VkMemoryType; 32],
    memory_heap_count: u32,
    memory_heaps: [VkMemoryHeap; 16],
}
const _: () = assert!(size_of::<VkPhysicalDeviceMemoryProperties>() == 520);

#[repr(C)]
#[derive(Clone, Copy)]
struct VkQueueFamilyProperties {
    queue_flags: u32,
    queue_count: u32,
    timestamp_valid_bits: u32,
    min_image_transfer_granularity: [u32; 3],
}
const _: () = assert!(size_of::<VkQueueFamilyProperties>() == 24);

#[repr(C)]
struct VkDeviceQueueCreateInfo {
    s_type: u32,
    p_next: *const c_void,
    flags: u32,
    queue_family_index: u32,
    queue_count: u32,
    p_queue_priorities: *const f32,
}
const _: () = assert!(size_of::<VkDeviceQueueCreateInfo>() == 40);

#[repr(C)]
struct VkDeviceCreateInfo {
    s_type: u32,
    p_next: *const c_void,
    flags: u32,
    queue_create_info_count: u32,
    p_queue_create_infos: *const VkDeviceQueueCreateInfo,
    enabled_layer_count: u32,
    pp_enabled_layer_names: *const *const c_char,
    enabled_extension_count: u32,
    pp_enabled_extension_names: *const *const c_char,
    p_enabled_features: *const VkPhysicalDeviceFeatures,
}
const _: () = assert!(size_of::<VkDeviceCreateInfo>() == 72);

#[repr(C)]
struct VkBufferCreateInfo {
    s_type: u32,
    p_next: *const c_void,
    flags: u32,
    size: u64,
    usage: u32,
    sharing_mode: u32,
    queue_family_index_count: u32,
    p_queue_family_indices: *const u32,
}
const _: () = assert!(size_of::<VkBufferCreateInfo>() == 56);

#[repr(C)]
#[derive(Clone, Copy)]
struct VkMemoryRequirements {
    size: u64,
    alignment: u64,
    memory_type_bits: u32,
    _pad: u32,
}
const _: () = assert!(size_of::<VkMemoryRequirements>() == 24);

#[repr(C)]
struct VkMemoryAllocateInfo {
    s_type: u32,
    p_next: *const c_void,
    allocation_size: u64,
    memory_type_index: u32,
}
const _: () = assert!(size_of::<VkMemoryAllocateInfo>() == 32);

#[repr(C)]
struct VkShaderModuleCreateInfo {
    s_type: u32,
    p_next: *const c_void,
    flags: u32,
    code_size: usize,
    p_code: *const u32,
}
const _: () = assert!(size_of::<VkShaderModuleCreateInfo>() == 40);

#[repr(C)]
#[derive(Clone, Copy)]
struct VkDescriptorSetLayoutBinding {
    binding: u32,
    descriptor_type: u32,
    descriptor_count: u32,
    stage_flags: u32,
    p_immutable_samplers: *const c_void,
}
const _: () = assert!(size_of::<VkDescriptorSetLayoutBinding>() == 24);

#[repr(C)]
struct VkDescriptorSetLayoutCreateInfo {
    s_type: u32,
    p_next: *const c_void,
    flags: u32,
    binding_count: u32,
    p_bindings: *const VkDescriptorSetLayoutBinding,
}
const _: () = assert!(size_of::<VkDescriptorSetLayoutCreateInfo>() == 32);

#[repr(C)]
struct VkPushConstantRange {
    stage_flags: u32,
    offset: u32,
    size: u32,
}
const _: () = assert!(size_of::<VkPushConstantRange>() == 12);

#[repr(C)]
struct VkPipelineLayoutCreateInfo {
    s_type: u32,
    p_next: *const c_void,
    flags: u32,
    set_layout_count: u32,
    p_set_layouts: *const VkDescriptorSetLayout,
    push_constant_range_count: u32,
    p_push_constant_ranges: *const VkPushConstantRange,
}
const _: () = assert!(size_of::<VkPipelineLayoutCreateInfo>() == 48);

#[repr(C)]
#[derive(Clone, Copy)]
struct VkPipelineShaderStageCreateInfo {
    s_type: u32,
    p_next: *const c_void,
    flags: u32,
    stage: u32,
    module: VkShaderModule,
    p_name: *const c_char,
    p_specialization_info: *const c_void,
}
const _: () = assert!(size_of::<VkPipelineShaderStageCreateInfo>() == 48);

#[repr(C)]
struct VkComputePipelineCreateInfo {
    s_type: u32,
    p_next: *const c_void,
    flags: u32,
    stage: VkPipelineShaderStageCreateInfo,
    layout: VkPipelineLayout,
    base_pipeline_handle: VkPipeline,
    base_pipeline_index: i32,
}
const _: () = assert!(size_of::<VkComputePipelineCreateInfo>() == 96);

#[repr(C)]
struct VkDescriptorPoolSize {
    ty: u32,
    descriptor_count: u32,
}
const _: () = assert!(size_of::<VkDescriptorPoolSize>() == 8);

#[repr(C)]
struct VkDescriptorPoolCreateInfo {
    s_type: u32,
    p_next: *const c_void,
    flags: u32,
    max_sets: u32,
    pool_size_count: u32,
    p_pool_sizes: *const VkDescriptorPoolSize,
}
const _: () = assert!(size_of::<VkDescriptorPoolCreateInfo>() == 40);

#[repr(C)]
struct VkDescriptorSetAllocateInfo {
    s_type: u32,
    p_next: *const c_void,
    descriptor_pool: VkDescriptorPool,
    descriptor_set_count: u32,
    p_set_layouts: *const VkDescriptorSetLayout,
}
const _: () = assert!(size_of::<VkDescriptorSetAllocateInfo>() == 40);

#[repr(C)]
#[derive(Clone, Copy)]
struct VkDescriptorBufferInfo {
    buffer: VkBuffer,
    offset: u64,
    range: u64,
}
const _: () = assert!(size_of::<VkDescriptorBufferInfo>() == 24);

#[repr(C)]
#[derive(Clone, Copy)]
struct VkWriteDescriptorSet {
    s_type: u32,
    p_next: *const c_void,
    dst_set: VkDescriptorSet,
    dst_binding: u32,
    dst_array_element: u32,
    descriptor_count: u32,
    descriptor_type: u32,
    p_image_info: *const c_void,
    p_buffer_info: *const VkDescriptorBufferInfo,
    p_texel_buffer_view: *const c_void,
}
const _: () = assert!(size_of::<VkWriteDescriptorSet>() == 64);

#[repr(C)]
struct VkCommandPoolCreateInfo {
    s_type: u32,
    p_next: *const c_void,
    flags: u32,
    queue_family_index: u32,
}
const _: () = assert!(size_of::<VkCommandPoolCreateInfo>() == 24);

#[repr(C)]
struct VkCommandBufferAllocateInfo {
    s_type: u32,
    p_next: *const c_void,
    command_pool: VkCommandPool,
    level: u32,
    command_buffer_count: u32,
}
const _: () = assert!(size_of::<VkCommandBufferAllocateInfo>() == 32);

#[repr(C)]
struct VkCommandBufferBeginInfo {
    s_type: u32,
    p_next: *const c_void,
    flags: u32,
    p_inheritance_info: *const c_void,
}
const _: () = assert!(size_of::<VkCommandBufferBeginInfo>() == 32);

#[repr(C)]
struct VkBufferCopy {
    src_offset: u64,
    dst_offset: u64,
    size: u64,
}
const _: () = assert!(size_of::<VkBufferCopy>() == 24);

#[repr(C)]
struct VkMemoryBarrier {
    s_type: u32,
    p_next: *const c_void,
    src_access_mask: u32,
    dst_access_mask: u32,
}
const _: () = assert!(size_of::<VkMemoryBarrier>() == 24);

#[repr(C)]
struct VkFenceCreateInfo {
    s_type: u32,
    p_next: *const c_void,
    flags: u32,
}
const _: () = assert!(size_of::<VkFenceCreateInfo>() == 24);

#[repr(C)]
struct VkSubmitInfo {
    s_type: u32,
    p_next: *const c_void,
    wait_semaphore_count: u32,
    p_wait_semaphores: *const u64,
    p_wait_dst_stage_mask: *const u32,
    command_buffer_count: u32,
    p_command_buffers: *const VkCommandBuffer,
    signal_semaphore_count: u32,
    p_signal_semaphores: *const u64,
}
const _: () = assert!(size_of::<VkSubmitInfo>() == 72);

// Push constant layouts matching `shaders/*.comp` byte-for-byte.
#[repr(C)]
struct BatchStatesPushConsts {
    num_states: u32,
    base_state: u32,
    _pad0: u32,
    _pad1: u32,
}
const _: () = assert!(size_of::<BatchStatesPushConsts>() == 16);

#[repr(C)]
struct NttPushConsts {
    w_step: u64,
    n: u32,
    log2_n: u32,
    stage: u32,
    mode: u32,
    base_wg: u32,
    _pad: u32,
}
const _: () = assert!(size_of::<NttPushConsts>() == 32);

#[repr(C)]
struct MerklePushConsts {
    s0: u64,
    s1: u64,
    s2: u64,
    s3: u64,
    start_parent_idx: u64,
    num_parents: u64,
    in_offset_u64: u64,
    out_offset_u64: u64,
    domain_tag: u64,
    tree_idx: u64,
    layer: u32,
    base_parent: u32,
    level: u32,
    mode: u32,
}
const _: () = assert!(size_of::<MerklePushConsts>() == 96);

#[repr(C)]
struct BdozDotPushConsts {
    num_elements: u32,
    num_groups: u32,
    mode: u32,
    _pad: u32,
}
const _: () = assert!(size_of::<BdozDotPushConsts>() == 16);

#[cfg(not(target_os = "macos"))]
type PfnVkIcdNegotiateVersion = unsafe extern "C" fn(*mut u32) -> i32;

type PfnVoid = Option<unsafe extern "C" fn()>;
type PfnVkGetInstanceProcAddr = unsafe extern "C" fn(VkInstance, *const c_char) -> PfnVoid;
type PfnVkEnumerateInstanceVersion = unsafe extern "C" fn(*mut u32) -> i32;
type PfnVkCreateInstance =
    unsafe extern "C" fn(*const VkInstanceCreateInfo, *const c_void, *mut VkInstance) -> i32;
type PfnVkDestroyInstance = unsafe extern "C" fn(VkInstance, *const c_void);
type PfnVkEnumeratePhysicalDevices =
    unsafe extern "C" fn(VkInstance, *mut u32, *mut VkPhysicalDevice) -> i32;
type PfnVkGetPhysicalDeviceProperties =
    unsafe extern "C" fn(VkPhysicalDevice, *mut VkPhysicalDevicePropertiesRaw);
type PfnVkGetPhysicalDeviceFeatures =
    unsafe extern "C" fn(VkPhysicalDevice, *mut VkPhysicalDeviceFeatures);
type PfnVkGetPhysicalDeviceMemoryProperties =
    unsafe extern "C" fn(VkPhysicalDevice, *mut VkPhysicalDeviceMemoryProperties);
type PfnVkGetPhysicalDeviceQueueFamilyProperties =
    unsafe extern "C" fn(VkPhysicalDevice, *mut u32, *mut VkQueueFamilyProperties);
type PfnVkCreateDevice = unsafe extern "C" fn(
    VkPhysicalDevice,
    *const VkDeviceCreateInfo,
    *const c_void,
    *mut VkDevice,
) -> i32;
type PfnVkGetDeviceProcAddr = unsafe extern "C" fn(VkDevice, *const c_char) -> PfnVoid;

// Extension ABI mirrors vulkan_core.h. All output buffers are initialized, bounded,
// and remain alive through their synchronous Vulkan calls.
#[repr(C)]
#[derive(Clone, Copy)]
struct ExtensionProperties {
    name: [u8; 256],
    version: u32,
}
#[repr(C)]
struct FeatureChain {
    s_type: u32,
    p_next: *mut c_void,
    enabled: u32,
    extra: u32,
}
#[repr(C)]
struct Features2 {
    s_type: u32,
    p_next: *mut c_void,
    features: VkPhysicalDeviceFeatures,
}
#[repr(C)]
struct Properties2 {
    s_type: u32,
    p_next: *mut c_void,
    properties: VkPhysicalDevicePropertiesRaw,
}
#[repr(C)]
struct SubgroupProperties {
    s_type: u32,
    p_next: *mut c_void,
    min: u32,
    max: u32,
    max_compute_subgroups: u32,
    required_stages: u32,
}
#[repr(C)]
struct CoreSubgroupProperties {
    s_type: u32,
    p_next: *mut c_void,
    subgroup_size: u32,
    supported_stages: u32,
    supported_operations: u32,
    quad_operations_in_all_stages: u32,
}
const _: () = assert!(size_of::<CoreSubgroupProperties>() == 32);
#[repr(C)]
struct RequiredSubgroup {
    s_type: u32,
    p_next: *const c_void,
    size: u32,
}
#[repr(C)]
struct PipelineInfo {
    s_type: u32,
    p_next: *const c_void,
    pipeline: VkPipeline,
}
#[repr(C)]
struct ExecutableInfo {
    s_type: u32,
    p_next: *const c_void,
    pipeline: VkPipeline,
    index: u32,
}
#[repr(C)]
#[derive(Clone, Copy)]
struct ExecutableProperties {
    s_type: u32,
    p_next: *mut c_void,
    stages: u32,
    name: [u8; 256],
    description: [u8; 256],
    subgroup_size: u32,
}
#[repr(C)]
#[derive(Clone, Copy)]
struct ExecutableStatistic {
    s_type: u32,
    p_next: *mut c_void,
    name: [u8; 256],
    description: [u8; 256],
    format: u32,
    value: u64,
}
const _: () = assert!(size_of::<ExecutableProperties>() == 536);
const _: () = assert!(size_of::<ExecutableStatistic>() == 544);
type GetExecutables =
    unsafe extern "C" fn(VkDevice, *const PipelineInfo, *mut u32, *mut ExecutableProperties) -> i32;
type GetStatistics = unsafe extern "C" fn(
    VkDevice,
    *const ExecutableInfo,
    *mut u32,
    *mut ExecutableStatistic,
) -> i32;

struct DeviceFns {
    destroy_device: unsafe extern "C" fn(VkDevice, *const c_void),
    get_device_queue: unsafe extern "C" fn(VkDevice, u32, u32, *mut VkQueue),
    create_buffer: unsafe extern "C" fn(
        VkDevice,
        *const VkBufferCreateInfo,
        *const c_void,
        *mut VkBuffer,
    ) -> i32,
    destroy_buffer: unsafe extern "C" fn(VkDevice, VkBuffer, *const c_void),
    get_buffer_memory_requirements:
        unsafe extern "C" fn(VkDevice, VkBuffer, *mut VkMemoryRequirements),
    allocate_memory: unsafe extern "C" fn(
        VkDevice,
        *const VkMemoryAllocateInfo,
        *const c_void,
        *mut VkDeviceMemory,
    ) -> i32,
    free_memory: unsafe extern "C" fn(VkDevice, VkDeviceMemory, *const c_void),
    map_memory:
        unsafe extern "C" fn(VkDevice, VkDeviceMemory, u64, u64, u32, *mut *mut c_void) -> i32,
    unmap_memory: unsafe extern "C" fn(VkDevice, VkDeviceMemory),
    bind_buffer_memory: unsafe extern "C" fn(VkDevice, VkBuffer, VkDeviceMemory, u64) -> i32,
    create_shader_module: unsafe extern "C" fn(
        VkDevice,
        *const VkShaderModuleCreateInfo,
        *const c_void,
        *mut VkShaderModule,
    ) -> i32,
    destroy_shader_module: unsafe extern "C" fn(VkDevice, VkShaderModule, *const c_void),
    create_descriptor_set_layout: unsafe extern "C" fn(
        VkDevice,
        *const VkDescriptorSetLayoutCreateInfo,
        *const c_void,
        *mut VkDescriptorSetLayout,
    ) -> i32,
    destroy_descriptor_set_layout:
        unsafe extern "C" fn(VkDevice, VkDescriptorSetLayout, *const c_void),
    create_pipeline_layout: unsafe extern "C" fn(
        VkDevice,
        *const VkPipelineLayoutCreateInfo,
        *const c_void,
        *mut VkPipelineLayout,
    ) -> i32,
    destroy_pipeline_layout: unsafe extern "C" fn(VkDevice, VkPipelineLayout, *const c_void),
    create_compute_pipelines: unsafe extern "C" fn(
        VkDevice,
        u64,
        u32,
        *const VkComputePipelineCreateInfo,
        *const c_void,
        *mut VkPipeline,
    ) -> i32,
    destroy_pipeline: unsafe extern "C" fn(VkDevice, VkPipeline, *const c_void),
    create_descriptor_pool: unsafe extern "C" fn(
        VkDevice,
        *const VkDescriptorPoolCreateInfo,
        *const c_void,
        *mut VkDescriptorPool,
    ) -> i32,
    destroy_descriptor_pool: unsafe extern "C" fn(VkDevice, VkDescriptorPool, *const c_void),
    allocate_descriptor_sets: unsafe extern "C" fn(
        VkDevice,
        *const VkDescriptorSetAllocateInfo,
        *mut VkDescriptorSet,
    ) -> i32,
    update_descriptor_sets:
        unsafe extern "C" fn(VkDevice, u32, *const VkWriteDescriptorSet, u32, *const c_void),
    create_command_pool: unsafe extern "C" fn(
        VkDevice,
        *const VkCommandPoolCreateInfo,
        *const c_void,
        *mut VkCommandPool,
    ) -> i32,
    destroy_command_pool: unsafe extern "C" fn(VkDevice, VkCommandPool, *const c_void),
    reset_command_pool: unsafe extern "C" fn(VkDevice, VkCommandPool, u32) -> i32,
    allocate_command_buffers: unsafe extern "C" fn(
        VkDevice,
        *const VkCommandBufferAllocateInfo,
        *mut VkCommandBuffer,
    ) -> i32,
    begin_command_buffer:
        unsafe extern "C" fn(VkCommandBuffer, *const VkCommandBufferBeginInfo) -> i32,
    end_command_buffer: unsafe extern "C" fn(VkCommandBuffer) -> i32,
    cmd_copy_buffer:
        unsafe extern "C" fn(VkCommandBuffer, VkBuffer, VkBuffer, u32, *const VkBufferCopy),
    cmd_fill_buffer: unsafe extern "C" fn(VkCommandBuffer, VkBuffer, u64, u64, u32),
    cmd_bind_pipeline: unsafe extern "C" fn(VkCommandBuffer, u32, VkPipeline),
    cmd_bind_descriptor_sets: unsafe extern "C" fn(
        VkCommandBuffer,
        u32,
        VkPipelineLayout,
        u32,
        u32,
        *const VkDescriptorSet,
        u32,
        *const u32,
    ),
    cmd_push_constants:
        unsafe extern "C" fn(VkCommandBuffer, VkPipelineLayout, u32, u32, u32, *const c_void),
    cmd_dispatch: unsafe extern "C" fn(VkCommandBuffer, u32, u32, u32),
    cmd_pipeline_barrier: unsafe extern "C" fn(
        VkCommandBuffer,
        u32,
        u32,
        u32,
        u32,
        *const VkMemoryBarrier,
        u32,
        *const c_void,
        u32,
        *const c_void,
    ),
    create_fence: unsafe extern "C" fn(
        VkDevice,
        *const VkFenceCreateInfo,
        *const c_void,
        *mut VkFence,
    ) -> i32,
    destroy_fence: unsafe extern "C" fn(VkDevice, VkFence, *const c_void),
    reset_fences: unsafe extern "C" fn(VkDevice, u32, *const VkFence) -> i32,
    wait_for_fences: unsafe extern "C" fn(VkDevice, u32, *const VkFence, u32, u64) -> i32,
    queue_submit: unsafe extern "C" fn(VkQueue, u32, *const VkSubmitInfo, VkFence) -> i32,
    device_wait_idle: unsafe extern "C" fn(VkDevice) -> i32,
}

#[derive(Clone, Copy)]
struct KernelPipeline {
    shader_module: VkShaderModule,
    pipeline_layout: VkPipelineLayout,
    pipeline: VkPipeline,
}

struct GpuBuffer {
    buffer: VkBuffer,
    memory: VkDeviceMemory,
    capacity: u64,
    mapped: *mut u8,
}

impl Default for GpuBuffer {
    fn default() -> Self {
        Self {
            buffer: 0,
            memory: 0,
            capacity: 0,
            mapped: null_mut(),
        }
    }
}

const WORD_BYTES: u64 = 8;

fn length_overflow() -> VulkanError {
    VulkanError::Accel(crate::AccelError::LengthOverflow)
}

fn out_of_range(what: &'static str, available: u64, requested: u64) -> VulkanError {
    let clamp = |v: u64| usize::try_from(v).unwrap_or(usize::MAX);
    VulkanError::Accel(crate::AccelError::LengthMismatch {
        what,
        expected: clamp(available),
        actual: clamp(requested),
    })
}

fn cmul(a: u64, b: u64) -> Result<u64, VulkanError> {
    a.checked_mul(b).ok_or_else(length_overflow)
}

fn to_u32<T: TryInto<u32>>(value: T) -> Result<u32, VulkanError> {
    value.try_into().map_err(|_| length_overflow())
}

fn to_u64(value: usize) -> u64 {
    value as u64
}

/// Driver calls whose result code a test can replace (see `RawVulkanEngine::injected_rc`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FaultPoint {
    /// `begin_cmd` fails before any command is recorded.
    BeginCmd = 0,
    /// `vkQueueSubmit` is not called; the injected code is reported instead.
    QueueSubmit = 1,
    /// The submission is real; the injected code is reported instead of waiting on its fence.
    FenceWait = 2,
    /// `vkDeviceWaitIdle` is not called; the injected code is reported instead.
    DeviceWaitIdle = 3,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum EngineExecState {
    Ready,
    /// A queue submission was issued (or returned an indeterminate error / failed fence wait)
    /// and full device completion has not yet been established.
    InFlightQuarantined,
    /// Unrecoverable `VK_ERROR_DEVICE_LOST` (`-4`).
    DeviceLostQuarantined,
}

pub(crate) struct RawVulkanEngine {
    lib_handle: *mut c_void,
    radv_lib_handle: *mut c_void,
    destroy_instance: PfnVkDestroyInstance,
    instance: VkInstance,
    device: VkDevice,
    fns: DeviceFns,
    queue: VkQueue,
    mem_props: VkPhysicalDeviceMemoryProperties,
    wave32: bool,
    require_exec_telemetry: bool,
    executable_fns: Option<(GetExecutables, GetStatistics)>,
    telemetry: [crate::vulkan::PipelineTelemetry; KernelSlot::COUNT],
    fence_timeout_ns: u64,
    max_wg_x: u32,
    max_storage_range: u64,
    exec_state: EngineExecState,
    /// Leading bytes of the staging mapping that may hold job data and have not been wiped.
    /// Nonzero while a job runs, and afterwards only while idle could not be established.
    staging_residue_bytes: u64,
    #[cfg(test)]
    fail_alloc_countdown: core::cell::Cell<Option<u32>>,
    #[cfg(test)]
    injected_rcs: core::cell::Cell<[Option<i32>; 4]>,
    /// Test observation: `alloc_gpu_buffer` call count.
    #[cfg(test)]
    mutation_counters: core::cell::Cell<u64>,
    /// Test observation of the last host mapping released: `(bytes, all bytes were zero)`.
    #[cfg(test)]
    last_unmapped: core::cell::Cell<Option<(u64, bool)>>,
    dsl_1buf: VkDescriptorSetLayout,
    dsl_2buf: VkDescriptorSetLayout,
    dsl_3buf: VkDescriptorSetLayout,
    pipelines: [KernelPipeline; KernelSlot::COUNT],
    desc_pool: VkDescriptorPool,
    ds_1buf_a: VkDescriptorSet,
    ds_2buf_ab: VkDescriptorSet,
    ds_2buf_ba: VkDescriptorSet,
    ds_2buf_aa: VkDescriptorSet,
    ds_3buf_abc: VkDescriptorSet,
    cmd_pool: VkCommandPool,
    cmd_buf: VkCommandBuffer,
    fence: VkFence,
    staging: GpuBuffer,
    vram_a: GpuBuffer,
    vram_b: GpuBuffer,
    vram_c: GpuBuffer,
}

// SAFETY: Every `RawVulkanEngine` instance owns an independent `VkDevice` / `VkCommandPool` /
// `VkQueue` synchronization scope and is exclusively accessed behind a `std::sync::Mutex`.
unsafe impl Send for RawVulkanEngine {}

fn check_vk(op: &'static str, code: i32) -> Result<(), VulkanError> {
    if code == VK_SUCCESS {
        Ok(())
    } else {
        Err(VulkanError::VkResult { op, code })
    }
}

unsafe fn load_inst_fn<F: Copy>(
    gipa: PfnVkGetInstanceProcAddr,
    instance: VkInstance,
    cname: &'static core::ffi::CStr,
    label: &'static str,
) -> Result<F, VulkanError> {
    let sym = unsafe { gipa(instance, cname.as_ptr()) };
    match sym {
        Some(ptr) => {
            assert_eq!(size_of::<F>(), size_of::<unsafe extern "C" fn()>());
            Ok(unsafe { core::mem::transmute_copy(&ptr) })
        }
        None => Err(VulkanError::SymbolMissing(label)),
    }
}

unsafe fn load_dev_fn<F: Copy>(
    gdpa: PfnVkGetDeviceProcAddr,
    device: VkDevice,
    cname: &'static core::ffi::CStr,
    label: &'static str,
) -> Result<F, VulkanError> {
    let sym = unsafe { gdpa(device, cname.as_ptr()) };
    match sym {
        Some(ptr) => {
            assert_eq!(size_of::<F>(), size_of::<unsafe extern "C" fn()>());
            Ok(unsafe { core::mem::transmute_copy(&ptr) })
        }
        None => Err(VulkanError::SymbolMissing(label)),
    }
}

fn find_memory_type(
    mem_props: &VkPhysicalDeviceMemoryProperties,
    type_bits: u32,
    required: u32,
    preferred: u32,
    forbidden: u32,
) -> Option<u32> {
    let count = (mem_props.memory_type_count as usize).min(mem_props.memory_types.len());
    for (idx, mt) in mem_props.memory_types.iter().enumerate().take(count) {
        let bit = 1u32 << idx;
        if (type_bits & bit) != 0
            && (mt.property_flags & required) == required
            && (mt.property_flags & preferred) == preferred
            && (mt.property_flags & forbidden) == 0
        {
            return Some(idx as u32);
        }
    }
    for (idx, mt) in mem_props.memory_types.iter().enumerate().take(count) {
        let bit = 1u32 << idx;
        if (type_bits & bit) != 0
            && (mt.property_flags & required) == required
            && (mt.property_flags & forbidden) == 0
        {
            return Some(idx as u32);
        }
    }
    for (idx, mt) in mem_props.memory_types.iter().enumerate().take(count) {
        let bit = 1u32 << idx;
        if (type_bits & bit) != 0
            && (mt.property_flags & required) == required
            && (mt.property_flags & VK_MEMORY_PROPERTY_DEVICE_UNCACHED_BIT_AMD) == 0
        {
            return Some(idx as u32);
        }
    }
    for (idx, mt) in mem_props.memory_types.iter().enumerate().take(count) {
        let bit = 1u32 << idx;
        if (type_bits & bit) != 0 && (mt.property_flags & required) == required {
            return Some(idx as u32);
        }
    }
    None
}

fn contains_ascii_subslice(haystack: &[u8], needle: &[u8]) -> bool {
    let end = haystack
        .iter()
        .position(|&b| b == 0)
        .unwrap_or(haystack.len());
    haystack[..end].windows(needle.len()).any(|w| w == needle)
}

fn has_extension_named(exts: &[ExtensionProperties], target: &core::ffi::CStr) -> bool {
    exts.iter()
        .any(|e| e.name.starts_with(target.to_bytes_with_nul()))
}

pub(crate) const fn is_accepted_gpu_device_type(
    device_type: u32,
    allow_portability_virtual_gpu: bool,
) -> bool {
    device_type == VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU
        || device_type == VK_PHYSICAL_DEVICE_TYPE_INTEGRATED_GPU
        || (allow_portability_virtual_gpu && device_type == VK_PHYSICAL_DEVICE_TYPE_VIRTUAL_GPU)
}

unsafe fn loader_supports_portability_enumeration(gipa: PfnVkGetInstanceProcAddr) -> bool {
    type PfnEnumInstExts =
        unsafe extern "C" fn(*const c_char, *mut u32, *mut ExtensionProperties) -> i32;
    let Ok(enum_inst_exts) = (unsafe {
        load_inst_fn::<PfnEnumInstExts>(
            gipa,
            null_mut(),
            c"vkEnumerateInstanceExtensionProperties",
            "vkEnumerateInstanceExtensionProperties",
        )
    }) else {
        return false;
    };
    let mut count = 0u32;
    if unsafe { enum_inst_exts(null(), &mut count, null_mut()) } != VK_SUCCESS || count == 0 {
        return false;
    }
    let mut exts =
        std::vec![ExtensionProperties { name: [0; 256], version: 0 }; count.min(512) as usize];
    count = exts.len() as u32;
    let rc = unsafe { enum_inst_exts(null(), &mut count, exts.as_mut_ptr()) };
    if rc != VK_SUCCESS && rc != 5 {
        return false;
    }
    exts.truncate(count as usize);
    has_extension_named(&exts, c"VK_KHR_portability_enumeration")
}

impl RawVulkanEngine {
    pub(crate) fn try_new() -> Result<(Self, VulkanDeviceInfo), VulkanError> {
        Self::try_new_with_policy(true)
    }

    pub(crate) fn try_new_portability() -> Result<(Self, VulkanDeviceInfo), VulkanError> {
        Self::try_new_with_policy(false)
    }

    fn try_new_with_policy(
        require_exec_telemetry: bool,
    ) -> Result<(Self, VulkanDeviceInfo), VulkanError> {
        let selector = std::env::var_os("QSAG_VK_DEVICE")
            .map(|s| {
                s.to_str()
                    .and_then(|s| s.parse::<usize>().ok())
                    .ok_or(VulkanError::InvalidDeviceIndex)
            })
            .transpose()?;
        #[cfg(not(target_os = "macos"))]
        let radv_err = {
            // Determine whether an explicit Vulkan ICD environment override is active.
            // On dual-ICD Linux AMD hosts (`amdvlk64.so` + Mesa `libvulkan_radeon.so`), AMDVLK's
            // `/etc/vulkan/implicit_layer.d/amd_icd64.json` (`VK_LAYER_AMD_switchable_graphics_64`)
            // intercepts `libvulkan.so.1` and hides Mesa RADV Wave32 devices unless negotiated
            // directly via the Khronos ICD v5 ABI (`vk_icdNegotiateLoaderICDInterfaceVersion`).
            let icd_override = std::env::var_os("VK_ICD_FILENAMES")
                .or_else(|| std::env::var_os("VK_DRIVER_FILES"))
                .or_else(|| std::env::var_os("VK_ADD_DRIVER_FILES"));
            let allow_direct_radv = match &icd_override {
                None => true,
                Some(v) => v.to_string_lossy().contains("radeon_icd"),
            };
            let mut radv_err: Option<VulkanError> = None;
            if selector.is_none() && allow_direct_radv {
                match unsafe { Self::try_new_with_radv_icd(require_exec_telemetry) } {
                    Some(Ok((eng, info))) => return Ok((eng, info)),
                    Some(Err(VulkanError::NoDiscreteGpuFound)) | None => {}
                    Some(Err(e)) => radv_err = Some(e),
                }
            }

            radv_err
        };
        let result = Self::with_system_instance(|lib, gipa, instance, destroy| unsafe {
            Self::init_with_instance(
                lib,
                &mut null_mut(),
                gipa,
                instance,
                destroy,
                require_exec_telemetry,
                selector,
            )
        });
        #[cfg(not(target_os = "macos"))]
        if result.is_err()
            && let Some(err) = radv_err
        {
            return Err(err);
        }
        result
    }

    pub(crate) fn list_gpus() -> Result<std::vec::Vec<std::string::String>, VulkanError> {
        Self::with_system_instance(|_, gipa, instance, _| unsafe {
            let instance = *instance;
            let devices = Self::physical_devices(gipa, instance)?;
            let get: PfnVkGetPhysicalDeviceProperties = load_inst_fn(
                gipa,
                instance,
                c"vkGetPhysicalDeviceProperties",
                "vkGetPhysicalDeviceProperties",
            )?;
            Ok(devices
                .into_iter()
                .map(|device| {
                    let mut props: VkPhysicalDevicePropertiesRaw = core::mem::zeroed();
                    get(device, &mut props);
                    let name = props
                        .device_name
                        .split(|&b| b == 0)
                        .next()
                        .unwrap_or_default();
                    std::format!(
                        "{} ({:04x}:{:04x}, type {})",
                        std::string::String::from_utf8_lossy(name),
                        props.vendor_id,
                        props.device_id,
                        props.device_type
                    )
                })
                .collect())
        })
    }

    fn with_system_instance<T>(
        run: impl Fn(
            &mut *mut c_void,
            PfnVkGetInstanceProcAddr,
            &mut VkInstance,
            PfnVkDestroyInstance,
        ) -> Result<T, VulkanError>,
    ) -> Result<T, VulkanError> {
        if cfg!(target_endian = "big") {
            return Err(VulkanError::UnsupportedPlatform);
        }

        #[cfg(target_os = "macos")]
        {
            // Homebrew prefixes are user-writable; loading code from them requires opt-in.
            if std::env::var_os("QSAG_ALLOW_USER_VULKAN_LOADER").is_none() {
                return Err(VulkanError::LibraryLoadFailed);
            }
            // A loader with no usable ICD falls through to the next candidate; the error
            // reported is that of the last library that loaded at all.
            let mut last_err = VulkanError::LibraryLoadFailed;
            let sdk = std::env::var_os("VULKAN_SDK")
                .map(std::path::PathBuf::from)
                .filter(|p| p.is_absolute())
                .and_then(|p| {
                    std::ffi::CString::new(
                        p.join("lib/libvulkan.1.dylib")
                            .as_os_str()
                            .as_encoded_bytes(),
                    )
                    .ok()
                });
            for cand in sdk
                .as_deref()
                .into_iter()
                .chain(MACOS_VULKAN_LIB_CANDIDATES)
            {
                let lib_handle = unsafe { dlopen(cand.as_ptr(), RTLD_NOW | RTLD_LOCAL) };
                if lib_handle.is_null() {
                    continue;
                }
                match unsafe { Self::with_loaded_lib(lib_handle, true, &run) } {
                    Ok(ok) => return Ok(ok),
                    Err(e @ (VulkanError::LibraryLoadFailed | VulkanError::NoDiscreteGpuFound)) => {
                        last_err = e
                    }
                    Err(e) => return Err(e),
                }
            }
            Err(last_err)
        }

        #[cfg(not(target_os = "macos"))]
        {
            let linux_loader_paths = [
                c"/usr/lib/x86_64-linux-gnu/libvulkan.so.1",
                c"/usr/lib/aarch64-linux-gnu/libvulkan.so.1",
                c"/usr/lib64/libvulkan.so.1",
                c"/usr/lib/libvulkan.so.1",
            ];
            let mut lib_handle: *mut c_void = null_mut();
            for cand in linux_loader_paths {
                let h = unsafe { dlopen(cand.as_ptr(), RTLD_NOW | RTLD_LOCAL) };
                if !h.is_null() {
                    lib_handle = h;
                    break;
                }
            }
            if lib_handle.is_null()
                && std::env::var_os("QSAG_ALLOW_RELATIVE_VULKAN_LOADER").is_some()
            {
                lib_handle = unsafe { dlopen(c"libvulkan.so.1".as_ptr(), RTLD_NOW | RTLD_LOCAL) };
            }
            if lib_handle.is_null() {
                return Err(VulkanError::LibraryLoadFailed);
            }
            unsafe { Self::with_loaded_lib(lib_handle, false, run) }
        }
    }

    /// The callback may transfer the library and instance into the engine by taking
    /// their handles. Enumeration leaves both here for destruction.
    unsafe fn with_loaded_lib<T>(
        mut lib_handle: *mut c_void,
        enable_portability: bool,
        run: impl Fn(
            &mut *mut c_void,
            PfnVkGetInstanceProcAddr,
            &mut VkInstance,
            PfnVkDestroyInstance,
        ) -> Result<T, VulkanError>,
    ) -> Result<T, VulkanError> {
        let gipa_raw = unsafe { dlsym(lib_handle, c"vkGetInstanceProcAddr".as_ptr()) };
        if gipa_raw.is_null() {
            unsafe {
                let _ = dlclose(lib_handle);
            }
            return Err(VulkanError::SymbolMissing("vkGetInstanceProcAddr"));
        }
        let gipa: PfnVkGetInstanceProcAddr = unsafe { core::mem::transmute(gipa_raw) };

        let create_instance: PfnVkCreateInstance = match unsafe {
            load_inst_fn(gipa, null_mut(), c"vkCreateInstance", "vkCreateInstance")
        } {
            Ok(f) => f,
            Err(e) => {
                unsafe {
                    let _ = dlclose(lib_handle);
                }
                return Err(e);
            }
        };

        let mut loader_api = VK_API_VERSION_1_2;
        if let Ok(enum_ver) = unsafe {
            load_inst_fn::<PfnVkEnumerateInstanceVersion>(
                gipa,
                null_mut(),
                c"vkEnumerateInstanceVersion",
                "vkEnumerateInstanceVersion",
            )
        } {
            let mut v = 0u32;
            if unsafe { enum_ver(&mut v) } == VK_SUCCESS && v >= VK_API_VERSION_1_3 {
                loader_api = VK_API_VERSION_1_3;
            }
        }

        let use_portability_enum =
            enable_portability && unsafe { loader_supports_portability_enumeration(gipa) };
        let port_ext_name: *const c_char = c"VK_KHR_portability_enumeration".as_ptr();
        let app_info = VkApplicationInfo {
            s_type: VK_STRUCTURE_TYPE_APPLICATION_INFO,
            p_next: null(),
            p_application_name: c"qsag-accel".as_ptr(),
            application_version: 1,
            p_engine_name: c"qsag-spirv".as_ptr(),
            engine_version: 1,
            api_version: loader_api,
        };
        let inst_info = VkInstanceCreateInfo {
            s_type: VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO,
            p_next: null(),
            flags: if use_portability_enum {
                VK_INSTANCE_CREATE_ENUMERATE_PORTABILITY_BIT_KHR
            } else {
                0
            },
            p_application_info: &app_info,
            enabled_layer_count: 0,
            pp_enabled_layer_names: null(),
            enabled_extension_count: u32::from(use_portability_enum),
            pp_enabled_extension_names: if use_portability_enum {
                &port_ext_name
            } else {
                null()
            },
        };
        let mut instance: VkInstance = null_mut();
        let rc = unsafe { create_instance(&inst_info, null(), &mut instance) };
        let default_res = if rc == VK_SUCCESS {
            // Without `vkDestroyInstance` the live instance cannot be destroyed, so the `?`
            // leaves its library loaded.
            let destroy_instance: PfnVkDestroyInstance =
                unsafe { load_inst_fn(gipa, instance, c"vkDestroyInstance", "vkDestroyInstance") }?;
            let res = run(&mut lib_handle, gipa, &mut instance, destroy_instance);
            unsafe {
                if !instance.is_null() {
                    destroy_instance(instance, null());
                }
            }
            res
        } else if rc == -3 || rc == -9 {
            Err(VulkanError::NoDiscreteGpuFound)
        } else {
            Err(VulkanError::VkResult {
                op: "vkCreateInstance",
                code: rc,
            })
        };

        if !lib_handle.is_null() {
            unsafe {
                let _ = dlclose(lib_handle);
            }
        }
        default_res
    }

    #[cfg(not(target_os = "macos"))]
    unsafe fn try_new_with_radv_icd(
        require_exec_telemetry: bool,
    ) -> Option<Result<(Self, VulkanDeviceInfo), VulkanError>> {
        let radv_paths = [
            c"/usr/lib/x86_64-linux-gnu/libvulkan_radeon.so",
            c"/usr/lib/aarch64-linux-gnu/libvulkan_radeon.so",
            c"/usr/lib64/libvulkan_radeon.so",
            c"/usr/lib/libvulkan_radeon.so",
        ];
        let mut radv_lib: *mut c_void = null_mut();
        for path in radv_paths {
            let h = unsafe { dlopen(path.as_ptr(), RTLD_NOW | RTLD_LOCAL) };
            if !h.is_null() {
                radv_lib = h;
                break;
            }
        }
        if radv_lib.is_null() && std::env::var_os("QSAG_ALLOW_RELATIVE_VULKAN_LOADER").is_some() {
            radv_lib = unsafe { dlopen(c"libvulkan_radeon.so".as_ptr(), RTLD_NOW | RTLD_LOCAL) };
        }
        if radv_lib.is_null() {
            return None;
        }

        let negotiate_raw = unsafe {
            dlsym(
                radv_lib,
                c"vk_icdNegotiateLoaderICDInterfaceVersion".as_ptr(),
            )
        };
        let icd_gipa_raw = unsafe { dlsym(radv_lib, c"vk_icdGetInstanceProcAddr".as_ptr()) };
        if negotiate_raw.is_null() || icd_gipa_raw.is_null() {
            unsafe {
                let _ = dlclose(radv_lib);
            }
            return None;
        }
        let negotiate: PfnVkIcdNegotiateVersion = unsafe { core::mem::transmute(negotiate_raw) };
        let mut icd_ver = 5u32;
        if unsafe { negotiate(&mut icd_ver) } != VK_SUCCESS || icd_ver < 5 {
            unsafe {
                let _ = dlclose(radv_lib);
            }
            return None;
        }
        let icd_gipa: PfnVkGetInstanceProcAddr = unsafe { core::mem::transmute(icd_gipa_raw) };

        let Ok(create_instance) = (unsafe {
            load_inst_fn::<PfnVkCreateInstance>(
                icd_gipa,
                null_mut(),
                c"vkCreateInstance",
                "vkCreateInstance",
            )
        }) else {
            unsafe {
                let _ = dlclose(radv_lib);
            }
            return None;
        };

        let mut icd_api = VK_API_VERSION_1_2;
        if let Ok(enum_ver) = unsafe {
            load_inst_fn::<PfnVkEnumerateInstanceVersion>(
                icd_gipa,
                null_mut(),
                c"vkEnumerateInstanceVersion",
                "vkEnumerateInstanceVersion",
            )
        } {
            let mut v = 0u32;
            if unsafe { enum_ver(&mut v) } == VK_SUCCESS && v >= VK_API_VERSION_1_3 {
                icd_api = VK_API_VERSION_1_3;
            }
        }

        let app_info = VkApplicationInfo {
            s_type: VK_STRUCTURE_TYPE_APPLICATION_INFO,
            p_next: null(),
            p_application_name: c"qsag-accel".as_ptr(),
            application_version: 1,
            p_engine_name: c"qsag-spirv".as_ptr(),
            engine_version: 1,
            api_version: icd_api,
        };
        let inst_info = VkInstanceCreateInfo {
            s_type: VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO,
            p_next: null(),
            flags: 0,
            p_application_info: &app_info,
            enabled_layer_count: 0,
            pp_enabled_layer_names: null(),
            enabled_extension_count: 0,
            pp_enabled_extension_names: null(),
        };
        let mut instance: VkInstance = null_mut();
        if unsafe { create_instance(&inst_info, null(), &mut instance) } != VK_SUCCESS {
            unsafe {
                let _ = dlclose(radv_lib);
            }
            return None;
        }
        let Ok(destroy_instance) = (unsafe {
            load_inst_fn::<PfnVkDestroyInstance>(
                icd_gipa,
                instance,
                c"vkDestroyInstance",
                "vkDestroyInstance",
            )
        }) else {
            // The live instance cannot be destroyed, so its library stays loaded.
            return None;
        };

        let mut lib_slot: *mut c_void = null_mut();
        let mut radv_slot: *mut c_void = radv_lib;
        match unsafe {
            Self::init_with_instance(
                &mut lib_slot,
                &mut radv_slot,
                icd_gipa,
                &mut instance,
                destroy_instance,
                require_exec_telemetry,
                None,
            )
        } {
            Ok((mut eng, info)) => {
                eng.radv_lib_handle = radv_lib;
                Some(Ok((eng, info)))
            }
            Err(e) => {
                unsafe {
                    if !instance.is_null() {
                        destroy_instance(instance, null());
                    }
                    if !radv_slot.is_null() {
                        let _ = dlclose(radv_slot);
                    }
                }
                Some(Err(e))
            }
        }
    }

    unsafe fn physical_devices(
        gipa: PfnVkGetInstanceProcAddr,
        instance: VkInstance,
    ) -> Result<std::vec::Vec<VkPhysicalDevice>, VulkanError> {
        let enum_devs: PfnVkEnumeratePhysicalDevices = unsafe {
            load_inst_fn(
                gipa,
                instance,
                c"vkEnumeratePhysicalDevices",
                "vkEnumeratePhysicalDevices",
            )?
        };
        const VK_INCOMPLETE: i32 = 5;
        let mut phys_devs = std::vec::Vec::new();
        let mut enumerated = false;
        for _ in 0..4 {
            let mut dev_count = 0u32;
            let enum_rc = unsafe { enum_devs(instance, &mut dev_count, null_mut()) };
            if enum_rc == -3 || enum_rc == -9 {
                return Err(VulkanError::NoDiscreteGpuFound);
            }
            check_vk("vkEnumeratePhysicalDevices(count)", enum_rc)?;
            if dev_count == 0 {
                return Err(VulkanError::NoDiscreteGpuFound);
            }
            phys_devs.clear();
            phys_devs.resize(dev_count as usize, null_mut());
            let list_rc = unsafe { enum_devs(instance, &mut dev_count, phys_devs.as_mut_ptr()) };
            if list_rc == VK_INCOMPLETE {
                continue;
            }
            check_vk("vkEnumeratePhysicalDevices(list)", list_rc)?;
            phys_devs.truncate(dev_count as usize);
            enumerated = true;
            break;
        }
        if !enumerated || phys_devs.is_empty() {
            return Err(VulkanError::NoDiscreteGpuFound);
        }

        Ok(phys_devs)
    }

    unsafe fn init_with_instance(
        lib_handle: &mut *mut c_void,
        radv_lib_handle: &mut *mut c_void,
        gipa: PfnVkGetInstanceProcAddr,
        instance_slot: &mut VkInstance,
        destroy_instance: PfnVkDestroyInstance,
        require_exec_telemetry: bool,
        selector: Option<usize>,
    ) -> Result<(Self, VulkanDeviceInfo), VulkanError> {
        let instance = *instance_slot;
        let phys_devs = unsafe { Self::physical_devices(gipa, instance)? };
        if selector.is_some_and(|i| i >= phys_devs.len()) {
            return Err(VulkanError::InvalidDeviceIndex);
        }
        let get_props: PfnVkGetPhysicalDeviceProperties = unsafe {
            load_inst_fn(
                gipa,
                instance,
                c"vkGetPhysicalDeviceProperties",
                "vkGetPhysicalDeviceProperties",
            )?
        };
        let get_feats: PfnVkGetPhysicalDeviceFeatures = unsafe {
            load_inst_fn(
                gipa,
                instance,
                c"vkGetPhysicalDeviceFeatures",
                "vkGetPhysicalDeviceFeatures",
            )?
        };
        let get_mem_props: PfnVkGetPhysicalDeviceMemoryProperties = unsafe {
            load_inst_fn(
                gipa,
                instance,
                c"vkGetPhysicalDeviceMemoryProperties",
                "vkGetPhysicalDeviceMemoryProperties",
            )?
        };
        let get_q_props: PfnVkGetPhysicalDeviceQueueFamilyProperties = unsafe {
            load_inst_fn(
                gipa,
                instance,
                c"vkGetPhysicalDeviceQueueFamilyProperties",
                "vkGetPhysicalDeviceQueueFamilyProperties",
            )?
        };
        let create_device: PfnVkCreateDevice =
            unsafe { load_inst_fn(gipa, instance, c"vkCreateDevice", "vkCreateDevice")? };
        let gdpa: PfnVkGetDeviceProcAddr = unsafe {
            load_inst_fn(
                gipa,
                instance,
                c"vkGetDeviceProcAddr",
                "vkGetDeviceProcAddr",
            )?
        };

        let enumerate_extensions: unsafe extern "C" fn(
            VkPhysicalDevice,
            *const c_char,
            *mut u32,
            *mut ExtensionProperties,
        ) -> i32 = unsafe {
            load_inst_fn(
                gipa,
                instance,
                c"vkEnumerateDeviceExtensionProperties",
                "vkEnumerateDeviceExtensionProperties",
            )?
        };
        let get_features2_opt: Option<unsafe extern "C" fn(VkPhysicalDevice, *mut Features2)> = unsafe {
            load_inst_fn(
                gipa,
                instance,
                c"vkGetPhysicalDeviceFeatures2",
                "vkGetPhysicalDeviceFeatures2",
            )
            .ok()
        };
        let get_properties2_opt: Option<unsafe extern "C" fn(VkPhysicalDevice, *mut Properties2)> = unsafe {
            load_inst_fn(
                gipa,
                instance,
                c"vkGetPhysicalDeviceProperties2",
                "vkGetPhysicalDeviceProperties2",
            )
            .ok()
        };

        // Prefer devices with audit support, then discrete GPUs. CPU ICDs require
        // an explicit selection and software opt-in on the public constructor.
        type DevRank = (bool, bool, bool, bool, u32);
        let mut chosen: Option<(
            VkPhysicalDevice,
            VkPhysicalDevicePropertiesRaw,
            VkPhysicalDeviceFeatures,
            DevRank,
        )> = None;
        let mut saw_hw_gpu_without_int64 = false;
        let allow_cpu = !require_exec_telemetry
            && selector.is_some()
            && std::env::var_os("QSAG_VK_ALLOW_SOFTWARE").as_deref()
                == Some(std::ffi::OsStr::new("1"));
        for (index, &pd) in phys_devs.iter().enumerate() {
            if selector.is_some_and(|i| i != index) {
                continue;
            }
            if pd.is_null() {
                continue;
            }
            let mut props =
                unsafe { MaybeUninit::<VkPhysicalDevicePropertiesRaw>::zeroed().assume_init() };
            let mut feats =
                unsafe { MaybeUninit::<VkPhysicalDeviceFeatures>::zeroed().assume_init() };
            unsafe {
                get_props(pd, &mut props);
                get_feats(pd, &mut feats);
            }
            let is_hw_gpu =
                is_accepted_gpu_device_type(props.device_type, cfg!(target_os = "macos"));
            if is_hw_gpu || (allow_cpu && props.device_type == VK_PHYSICAL_DEVICE_TYPE_CPU) {
                if feats.flags[FEATURE_SHADER_INT64_INDEX] == 0 {
                    saw_hw_gpu_without_int64 = true;
                    continue;
                }
                let mut can_audit = false;
                if let (Some(gf2), Some(gp2)) = (get_features2_opt, get_properties2_opt) {
                    let mut ec = 0u32;
                    if unsafe { enumerate_extensions(pd, null(), &mut ec, null_mut()) }
                        == VK_SUCCESS
                        && ec > 0
                    {
                        let mut dev_exts = std::vec![
                            ExtensionProperties { name: [0; 256], version: 0 };
                            ec as usize
                        ];
                        if unsafe {
                            enumerate_extensions(pd, null(), &mut ec, dev_exts.as_mut_ptr())
                        } == VK_SUCCESS
                        {
                            dev_exts.truncate(ec as usize);
                            let has_e = dev_exts.iter().any(|e| {
                                e.name.starts_with(
                                    c"VK_KHR_pipeline_executable_properties".to_bytes_with_nul(),
                                )
                            });
                            let has_s = dev_exts.iter().any(|e| {
                                e.name.starts_with(
                                    c"VK_EXT_subgroup_size_control".to_bytes_with_nul(),
                                )
                            });
                            if has_e && has_s {
                                let mut exec_f = FeatureChain {
                                    s_type: 1000269000,
                                    p_next: null_mut(),
                                    enabled: 0,
                                    extra: 0,
                                };
                                let mut sg_f = FeatureChain {
                                    s_type: 1000225002,
                                    p_next: (&mut exec_f as *mut FeatureChain).cast(),
                                    enabled: 0,
                                    extra: 0,
                                };
                                let mut f2 = Features2 {
                                    s_type: 1000059000,
                                    p_next: (&mut sg_f as *mut FeatureChain).cast(),
                                    features: VkPhysicalDeviceFeatures { flags: [0; 55] },
                                };
                                unsafe {
                                    gf2(pd, &mut f2);
                                }
                                let mut sgp = SubgroupProperties {
                                    s_type: 1000225000,
                                    p_next: null_mut(),
                                    min: 0,
                                    max: 0,
                                    max_compute_subgroups: 0,
                                    required_stages: 0,
                                };
                                let mut p2 = Properties2 {
                                    s_type: 1000059001,
                                    p_next: (&mut sgp as *mut SubgroupProperties).cast(),
                                    properties: unsafe { core::mem::zeroed() },
                                };
                                unsafe {
                                    gp2(pd, &mut p2);
                                }
                                can_audit = exec_f.enabled != 0
                                    && sg_f.enabled != 0
                                    && sgp.min <= 32
                                    && sgp.max >= 32
                                    && (sgp.required_stages & VK_SHADER_STAGE_COMPUTE_BIT) != 0
                                    && sgp.max_compute_subgroups >= 8;
                            }
                        }
                    }
                }
                let rank: DevRank = (
                    can_audit,
                    props.device_type == VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU,
                    props.vendor_id == 0x1002,
                    contains_ascii_subslice(&props.device_name, b"RADV"),
                    props.read_limits_u32(512 - 296),
                );
                let replace = match &chosen {
                    None => true,
                    Some((_, _, _, prev_rank)) => rank > *prev_rank,
                };
                if replace {
                    chosen = Some((pd, props, feats, rank));
                }
            }
        }

        let (phys_dev, props, _, _) = match chosen {
            Some(c) => c,
            None if saw_hw_gpu_without_int64 => return Err(VulkanError::MissingShaderInt64),
            None => return Err(VulkanError::NoDiscreteGpuFound),
        };

        // SPIR-V modules target Vulkan 1.2. Check all fixed shader resource limits
        // before creating any device objects (not merely before dispatch).
        if props.api_version < VK_API_VERSION_1_2
            || props.max_compute_work_group_invocations() < 256
            || props.read_limits_u32(532 - 296) < 256
            || props.max_push_constants_size() < 128
            || props.read_limits_u32(512 - 296) < 16384
            || props.max_compute_work_group_count_x() == 0
        {
            return Err(VulkanError::UnsupportedDeviceLimits);
        }
        let mut count = 0;
        check_vk("vkEnumerateDeviceExtensionProperties", unsafe {
            enumerate_extensions(phys_dev, null(), &mut count, null_mut())
        })?;
        let mut extensions =
            std::vec![ExtensionProperties { name: [0; 256], version: 0 }; count as usize];
        check_vk("vkEnumerateDeviceExtensionProperties", unsafe {
            enumerate_extensions(phys_dev, null(), &mut count, extensions.as_mut_ptr())
        })?;
        extensions.truncate(count as usize);
        let has = |name: &core::ffi::CStr| {
            extensions
                .iter()
                .any(|e| e.name.starts_with(name.to_bytes_with_nul()))
        };
        let has_exec = has(c"VK_KHR_pipeline_executable_properties");
        let has_subgroup = has(c"VK_EXT_subgroup_size_control");
        let has_portability_subset = has(c"VK_KHR_portability_subset");
        let mut executable = FeatureChain {
            s_type: 1000269000,
            p_next: null_mut(),
            enabled: 0,
            extra: 0,
        };
        let mut subgroup = FeatureChain {
            s_type: 1000225002,
            p_next: null_mut(),
            enabled: 0,
            extra: 0,
        };
        let mut features2 = Features2 {
            s_type: 1000059000,
            p_next: null_mut(),
            features: VkPhysicalDeviceFeatures { flags: [0; 55] },
        };
        if has_exec {
            features2.p_next = (&mut executable as *mut FeatureChain).cast();
        }
        if has_subgroup {
            subgroup.p_next = features2.p_next;
            features2.p_next = (&mut subgroup as *mut FeatureChain).cast();
        }
        let get_features2: unsafe extern "C" fn(VkPhysicalDevice, *mut Features2) = unsafe {
            load_inst_fn(
                gipa,
                instance,
                c"vkGetPhysicalDeviceFeatures2",
                "vkGetPhysicalDeviceFeatures2",
            )?
        };
        unsafe {
            get_features2(phys_dev, &mut features2);
        }
        let mut core_sg = CoreSubgroupProperties {
            s_type: VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SUBGROUP_PROPERTIES,
            p_next: null_mut(),
            subgroup_size: 0,
            supported_stages: 0,
            supported_operations: 0,
            quad_operations_in_all_stages: 0,
        };
        let mut sg_props = SubgroupProperties {
            s_type: 1000225000,
            p_next: (&mut core_sg as *mut CoreSubgroupProperties).cast(),
            min: 0,
            max: 0,
            max_compute_subgroups: 0,
            required_stages: 0,
        };
        let get_properties2: unsafe extern "C" fn(VkPhysicalDevice, *mut Properties2) = unsafe {
            load_inst_fn(
                gipa,
                instance,
                c"vkGetPhysicalDeviceProperties2",
                "vkGetPhysicalDeviceProperties2",
            )?
        };
        {
            let mut p2 = Properties2 {
                s_type: 1000059001,
                p_next: if has_subgroup {
                    (&mut sg_props as *mut SubgroupProperties).cast()
                } else {
                    (&mut core_sg as *mut CoreSubgroupProperties).cast()
                },
                properties: unsafe { core::mem::zeroed() },
            };
            unsafe {
                get_properties2(phys_dev, &mut p2);
            }
        }
        let core_subgroup_size = (core_sg.subgroup_size > 0
            && (core_sg.supported_stages & VK_SHADER_STAGE_COMPUTE_BIT) != 0)
            .then_some(core_sg.subgroup_size);
        // Public jobs retain the native width on Wave64/SIMD16 drivers. Audited
        // jobs must explicitly require Wave32 even when it is the device default.
        let wave32 = (require_exec_telemetry || core_subgroup_size == Some(32))
            && has_subgroup
            && subgroup.enabled != 0
            && sg_props.min <= 32
            && sg_props.max >= 32
            && sg_props.required_stages & VK_SHADER_STAGE_COMPUTE_BIT != 0
            && sg_props.max_compute_subgroups >= 8;
        let capture = has_exec && executable.enabled != 0;
        // Enable only queried features we actually use, preserving the pNext lifetimes.
        subgroup.enabled = u32::from(wave32);
        subgroup.extra = 0;
        subgroup.p_next = null_mut();
        executable.p_next = null_mut();
        let mut enabled_extensions = std::vec::Vec::new();
        let mut device_chain: *mut c_void = null_mut();
        if has_portability_subset {
            enabled_extensions.push(c"VK_KHR_portability_subset".as_ptr());
        }
        if capture {
            enabled_extensions.push(c"VK_KHR_pipeline_executable_properties".as_ptr());
            device_chain = (&mut executable as *mut FeatureChain).cast();
        }
        if wave32 {
            enabled_extensions.push(c"VK_EXT_subgroup_size_control".as_ptr());
            subgroup.p_next = device_chain;
            device_chain = (&mut subgroup as *mut FeatureChain).cast();
        }
        let mut mem_props =
            unsafe { MaybeUninit::<VkPhysicalDeviceMemoryProperties>::zeroed().assume_init() };
        unsafe {
            get_mem_props(phys_dev, &mut mem_props);
        }

        let mut qf_count = 0u32;
        unsafe {
            get_q_props(phys_dev, &mut qf_count, null_mut());
        }
        if qf_count == 0 {
            return Err(VulkanError::NoComputeQueueFamily);
        }
        let mut qf_props = std::vec![
            VkQueueFamilyProperties {
                queue_flags: 0,
                queue_count: 0,
                timestamp_valid_bits: 0,
                min_image_transfer_granularity: [0; 3],
            };
            qf_count as usize
        ];
        unsafe {
            get_q_props(phys_dev, &mut qf_count, qf_props.as_mut_ptr());
        }

        qf_props.truncate(qf_count as usize);

        // Prefer dedicated async compute + transfer queue family (`!GRAPHICS`), fallback to any compute queue.
        let mut queue_family_index: Option<u32> = None;
        for (idx, qf) in qf_props.iter().enumerate() {
            if qf.queue_count > 0
                && (qf.queue_flags & (VK_QUEUE_COMPUTE_BIT | VK_QUEUE_TRANSFER_BIT))
                    == (VK_QUEUE_COMPUTE_BIT | VK_QUEUE_TRANSFER_BIT)
                && (qf.queue_flags & VK_QUEUE_GRAPHICS_BIT) == 0
            {
                queue_family_index = Some(idx as u32);
                break;
            }
        }
        if queue_family_index.is_none() {
            for (idx, qf) in qf_props.iter().enumerate() {
                if qf.queue_count > 0 && (qf.queue_flags & VK_QUEUE_COMPUTE_BIT) != 0 {
                    queue_family_index = Some(idx as u32);
                    break;
                }
            }
        }
        let qf_idx = queue_family_index.ok_or(VulkanError::NoComputeQueueFamily)?;

        let priority: f32 = 1.0;
        let q_info = VkDeviceQueueCreateInfo {
            s_type: VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO,
            p_next: null(),
            flags: 0,
            queue_family_index: qf_idx,
            queue_count: 1,
            p_queue_priorities: &priority,
        };
        let mut enabled_features = VkPhysicalDeviceFeatures { flags: [0u32; 55] };
        enabled_features.flags[FEATURE_SHADER_INT64_INDEX] = VK_TRUE;

        let dev_info_create = VkDeviceCreateInfo {
            s_type: VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO,
            p_next: device_chain,
            flags: 0,
            queue_create_info_count: 1,
            p_queue_create_infos: &q_info,
            enabled_layer_count: 0,
            pp_enabled_layer_names: null(),
            enabled_extension_count: enabled_extensions.len() as u32,
            pp_enabled_extension_names: enabled_extensions.as_ptr(),
            p_enabled_features: &enabled_features,
        };
        let mut device: VkDevice = null_mut();
        check_vk("vkCreateDevice", unsafe {
            create_device(phys_dev, &dev_info_create, null(), &mut device)
        })?;

        let fns = match unsafe { Self::load_device_fns(gdpa, device) } {
            Ok(f) => f,
            Err(e) => {
                if let Ok(destroy_dev) = unsafe {
                    load_dev_fn::<unsafe extern "C" fn(VkDevice, *const c_void)>(
                        gdpa,
                        device,
                        c"vkDestroyDevice",
                        "vkDestroyDevice",
                    )
                } {
                    unsafe {
                        destroy_dev(device, null());
                    }
                }
                return Err(e);
            }
        };

        let mut queue: VkQueue = null_mut();
        unsafe {
            (fns.get_device_queue)(device, qf_idx, 0, &mut queue);
        }

        let name_len = props
            .device_name
            .iter()
            .position(|&b| b == 0)
            .unwrap_or(props.device_name.len());
        let (name_bytes, copy_len) =
            VulkanDeviceInfo::sanitize_device_name(&props.device_name[..name_len]);
        let mut dev_info = VulkanDeviceInfo {
            max_compute_shared_memory_size: props.read_limits_u32(512 - 296),
            default_compute_subgroup_size: core_subgroup_size,
            wave32_required: wave32,
            pipelines: [crate::vulkan::PipelineTelemetry::default(); KernelSlot::COUNT],
            name_bytes,
            name_len: copy_len,
            vendor_id: props.vendor_id,
            device_id: props.device_id,
            driver_version: props.driver_version,
            api_version: props.api_version,
            device_type: props.device_type,
            max_push_constants_size: props.max_push_constants_size(),
            max_storage_buffer_range: props.max_storage_buffer_range(),
            max_compute_work_group_invocations: props.max_compute_work_group_invocations(),
        };

        let mut engine = Self {
            lib_handle: core::mem::replace(lib_handle, null_mut()),
            radv_lib_handle: core::mem::replace(radv_lib_handle, null_mut()),
            destroy_instance,
            instance: core::mem::replace(instance_slot, null_mut()),
            device,
            fns,
            queue,
            mem_props,
            wave32,
            require_exec_telemetry,
            executable_fns: None,
            telemetry: [crate::vulkan::PipelineTelemetry::default(); KernelSlot::COUNT],
            // Software ICDs can JIT a compute kernel on its first submission.
            fence_timeout_ns: if props.device_type == VK_PHYSICAL_DEVICE_TYPE_CPU {
                60_000_000_000
            } else {
                5_000_000_000
            },
            max_wg_x: props.max_compute_work_group_count_x(),
            max_storage_range: props.max_storage_buffer_range() as u64,
            exec_state: EngineExecState::Ready,
            staging_residue_bytes: 0,
            #[cfg(test)]
            fail_alloc_countdown: core::cell::Cell::new(None),
            #[cfg(test)]
            injected_rcs: core::cell::Cell::new([None; 4]),
            #[cfg(test)]
            mutation_counters: core::cell::Cell::new(0),
            #[cfg(test)]
            last_unmapped: core::cell::Cell::new(None),
            dsl_1buf: 0,
            dsl_2buf: 0,
            dsl_3buf: 0,
            pipelines: [KernelPipeline {
                shader_module: 0,
                pipeline_layout: 0,
                pipeline: 0,
            }; KernelSlot::COUNT],
            desc_pool: 0,
            ds_1buf_a: 0,
            ds_2buf_ab: 0,
            ds_2buf_ba: 0,
            ds_2buf_aa: 0,
            ds_3buf_abc: 0,
            cmd_pool: 0,
            cmd_buf: null_mut(),
            fence: 0,
            staging: GpuBuffer::default(),
            vram_a: GpuBuffer::default(),
            vram_b: GpuBuffer::default(),
            vram_c: GpuBuffer::default(),
        };

        unsafe {
            if capture {
                engine.executable_fns = Some((
                    load_dev_fn(
                        gdpa,
                        device,
                        c"vkGetPipelineExecutablePropertiesKHR",
                        "vkGetPipelineExecutablePropertiesKHR",
                    )?,
                    load_dev_fn(
                        gdpa,
                        device,
                        c"vkGetPipelineExecutableStatisticsKHR",
                        "vkGetPipelineExecutableStatisticsKHR",
                    )?,
                ));
            }
            engine.build_pipelines_and_pools(qf_idx)?;
        }

        dev_info.pipelines = engine.telemetry;
        Ok((engine, dev_info))
    }

    unsafe fn load_device_fns(
        gdpa: PfnVkGetDeviceProcAddr,
        device: VkDevice,
    ) -> Result<DeviceFns, VulkanError> {
        unsafe {
            Ok(DeviceFns {
                destroy_device: load_dev_fn(gdpa, device, c"vkDestroyDevice", "vkDestroyDevice")?,
                get_device_queue: load_dev_fn(
                    gdpa,
                    device,
                    c"vkGetDeviceQueue",
                    "vkGetDeviceQueue",
                )?,
                create_buffer: load_dev_fn(gdpa, device, c"vkCreateBuffer", "vkCreateBuffer")?,
                destroy_buffer: load_dev_fn(gdpa, device, c"vkDestroyBuffer", "vkDestroyBuffer")?,
                get_buffer_memory_requirements: load_dev_fn(
                    gdpa,
                    device,
                    c"vkGetBufferMemoryRequirements",
                    "vkGetBufferMemoryRequirements",
                )?,
                allocate_memory: load_dev_fn(
                    gdpa,
                    device,
                    c"vkAllocateMemory",
                    "vkAllocateMemory",
                )?,
                free_memory: load_dev_fn(gdpa, device, c"vkFreeMemory", "vkFreeMemory")?,
                map_memory: load_dev_fn(gdpa, device, c"vkMapMemory", "vkMapMemory")?,
                unmap_memory: load_dev_fn(gdpa, device, c"vkUnmapMemory", "vkUnmapMemory")?,
                bind_buffer_memory: load_dev_fn(
                    gdpa,
                    device,
                    c"vkBindBufferMemory",
                    "vkBindBufferMemory",
                )?,
                create_shader_module: load_dev_fn(
                    gdpa,
                    device,
                    c"vkCreateShaderModule",
                    "vkCreateShaderModule",
                )?,
                destroy_shader_module: load_dev_fn(
                    gdpa,
                    device,
                    c"vkDestroyShaderModule",
                    "vkDestroyShaderModule",
                )?,
                create_descriptor_set_layout: load_dev_fn(
                    gdpa,
                    device,
                    c"vkCreateDescriptorSetLayout",
                    "vkCreateDescriptorSetLayout",
                )?,
                destroy_descriptor_set_layout: load_dev_fn(
                    gdpa,
                    device,
                    c"vkDestroyDescriptorSetLayout",
                    "vkDestroyDescriptorSetLayout",
                )?,
                create_pipeline_layout: load_dev_fn(
                    gdpa,
                    device,
                    c"vkCreatePipelineLayout",
                    "vkCreatePipelineLayout",
                )?,
                destroy_pipeline_layout: load_dev_fn(
                    gdpa,
                    device,
                    c"vkDestroyPipelineLayout",
                    "vkDestroyPipelineLayout",
                )?,
                create_compute_pipelines: load_dev_fn(
                    gdpa,
                    device,
                    c"vkCreateComputePipelines",
                    "vkCreateComputePipelines",
                )?,
                destroy_pipeline: load_dev_fn(
                    gdpa,
                    device,
                    c"vkDestroyPipeline",
                    "vkDestroyPipeline",
                )?,
                create_descriptor_pool: load_dev_fn(
                    gdpa,
                    device,
                    c"vkCreateDescriptorPool",
                    "vkCreateDescriptorPool",
                )?,
                destroy_descriptor_pool: load_dev_fn(
                    gdpa,
                    device,
                    c"vkDestroyDescriptorPool",
                    "vkDestroyDescriptorPool",
                )?,
                allocate_descriptor_sets: load_dev_fn(
                    gdpa,
                    device,
                    c"vkAllocateDescriptorSets",
                    "vkAllocateDescriptorSets",
                )?,
                update_descriptor_sets: load_dev_fn(
                    gdpa,
                    device,
                    c"vkUpdateDescriptorSets",
                    "vkUpdateDescriptorSets",
                )?,
                create_command_pool: load_dev_fn(
                    gdpa,
                    device,
                    c"vkCreateCommandPool",
                    "vkCreateCommandPool",
                )?,
                destroy_command_pool: load_dev_fn(
                    gdpa,
                    device,
                    c"vkDestroyCommandPool",
                    "vkDestroyCommandPool",
                )?,
                reset_command_pool: load_dev_fn(
                    gdpa,
                    device,
                    c"vkResetCommandPool",
                    "vkResetCommandPool",
                )?,
                allocate_command_buffers: load_dev_fn(
                    gdpa,
                    device,
                    c"vkAllocateCommandBuffers",
                    "vkAllocateCommandBuffers",
                )?,
                begin_command_buffer: load_dev_fn(
                    gdpa,
                    device,
                    c"vkBeginCommandBuffer",
                    "vkBeginCommandBuffer",
                )?,
                end_command_buffer: load_dev_fn(
                    gdpa,
                    device,
                    c"vkEndCommandBuffer",
                    "vkEndCommandBuffer",
                )?,
                cmd_copy_buffer: load_dev_fn(gdpa, device, c"vkCmdCopyBuffer", "vkCmdCopyBuffer")?,
                cmd_fill_buffer: load_dev_fn(gdpa, device, c"vkCmdFillBuffer", "vkCmdFillBuffer")?,
                cmd_bind_pipeline: load_dev_fn(
                    gdpa,
                    device,
                    c"vkCmdBindPipeline",
                    "vkCmdBindPipeline",
                )?,
                cmd_bind_descriptor_sets: load_dev_fn(
                    gdpa,
                    device,
                    c"vkCmdBindDescriptorSets",
                    "vkCmdBindDescriptorSets",
                )?,
                cmd_push_constants: load_dev_fn(
                    gdpa,
                    device,
                    c"vkCmdPushConstants",
                    "vkCmdPushConstants",
                )?,
                cmd_dispatch: load_dev_fn(gdpa, device, c"vkCmdDispatch", "vkCmdDispatch")?,
                cmd_pipeline_barrier: load_dev_fn(
                    gdpa,
                    device,
                    c"vkCmdPipelineBarrier",
                    "vkCmdPipelineBarrier",
                )?,
                create_fence: load_dev_fn(gdpa, device, c"vkCreateFence", "vkCreateFence")?,
                destroy_fence: load_dev_fn(gdpa, device, c"vkDestroyFence", "vkDestroyFence")?,
                reset_fences: load_dev_fn(gdpa, device, c"vkResetFences", "vkResetFences")?,
                wait_for_fences: load_dev_fn(gdpa, device, c"vkWaitForFences", "vkWaitForFences")?,
                queue_submit: load_dev_fn(gdpa, device, c"vkQueueSubmit", "vkQueueSubmit")?,
                device_wait_idle: load_dev_fn(
                    gdpa,
                    device,
                    c"vkDeviceWaitIdle",
                    "vkDeviceWaitIdle",
                )?,
            })
        }
    }

    unsafe fn query_pipeline_telemetry(
        &self,
        pipeline: VkPipeline,
    ) -> Result<crate::vulkan::PipelineTelemetry, VulkanError> {
        let Some((get_properties, get_statistics)) = self.executable_fns else {
            return Err(VulkanError::PipelineAuditFailed(
                "executable telemetry unavailable",
            ));
        };
        let info = PipelineInfo {
            s_type: 1000269001,
            p_next: null(),
            pipeline,
        };
        let mut count = 0;
        check_vk("vkGetPipelineExecutablePropertiesKHR(count)", unsafe {
            get_properties(self.device, &info, &mut count, null_mut())
        })?;
        let mut properties = std::vec![ExecutableProperties { s_type: 1000269002, p_next: null_mut(), stages: 0, name: [0; 256], description: [0; 256], subgroup_size: 0 }; count as usize];
        check_vk("vkGetPipelineExecutablePropertiesKHR", unsafe {
            get_properties(self.device, &info, &mut count, properties.as_mut_ptr())
        })?;
        properties.truncate(count as usize);
        if properties.len() != 1 {
            return Err(VulkanError::PipelineAuditFailed(
                "expected one compute executable",
            ));
        }
        let subgroup_size = properties[0].subgroup_size;
        let info = ExecutableInfo {
            s_type: 1000269003,
            p_next: null(),
            pipeline,
            index: 0,
        };
        let mut count = 0;
        check_vk("vkGetPipelineExecutableStatisticsKHR(count)", unsafe {
            get_statistics(self.device, &info, &mut count, null_mut())
        })?;
        let mut stats = std::vec![ExecutableStatistic { s_type: 1000269004, p_next: null_mut(), name: [0; 256], description: [0; 256], format: 0, value: 0 }; count as usize];
        check_vk("vkGetPipelineExecutableStatisticsKHR", unsafe {
            get_statistics(self.device, &info, &mut count, stats.as_mut_ptr())
        })?;
        stats.truncate(count as usize);
        let mut scratch = None;
        let mut vgprs = None;
        let mut sgprs = None;
        let mut lds = None;
        let mut spilled_vgprs = None;
        let mut spilled_sgprs = None;
        for stat in stats {
            let end = stat.name.iter().position(|b| *b == 0).unwrap_or(256);
            let name = core::str::from_utf8(&stat.name[..end]).unwrap_or("");
            if stat.format != 2 {
                continue;
            }
            match name {
                "Scratch size" | "scratch_memory" => scratch = Some(stat.value),
                "VGPRs" | "num_vgprs" => vgprs = Some(stat.value),
                "SGPRs" | "num_sgprs" => sgprs = Some(stat.value),
                "LDS size" | "lds_size" => lds = Some(stat.value),
                "Spilled VGPRs" => spilled_vgprs = Some(stat.value),
                "Spilled SGPRs" => spilled_sgprs = Some(stat.value),
                _ => {}
            }
        }
        let tel = crate::vulkan::PipelineTelemetry {
            subgroup_size: Some(subgroup_size),
            scratch_bytes: scratch,
            vgprs,
            sgprs,
            lds_bytes: lds,
            spilled_vgprs,
            spilled_sgprs,
        };
        Ok(tel)
    }

    unsafe fn collect_telemetry(
        &mut self,
        slot: KernelSlot,
        pipeline: VkPipeline,
    ) -> Result<(), VulkanError> {
        let tel = match unsafe { self.query_pipeline_telemetry(pipeline) } {
            Ok(tel) => tel,
            Err(VulkanError::PipelineAuditFailed(_)) if !self.require_exec_telemetry => {
                crate::vulkan::PipelineTelemetry::default()
            }
            Err(err) => return Err(err),
        };
        if self.require_exec_telemetry {
            if !self.wave32 || tel.subgroup_size != Some(32) {
                return Err(VulkanError::UnexpectedSubgroupSize {
                    slot,
                    required: 32,
                    reported: tel.subgroup_size.unwrap_or(0),
                });
            }
            tel.audit()?;
        }
        self.telemetry[slot.index()] = tel;
        Ok(())
    }

    unsafe fn create_dsl(&self, num_bindings: u32) -> Result<VkDescriptorSetLayout, VulkanError> {
        let mut bindings = [VkDescriptorSetLayoutBinding {
            binding: 0,
            descriptor_type: VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
            descriptor_count: 1,
            stage_flags: VK_SHADER_STAGE_COMPUTE_BIT,
            p_immutable_samplers: null(),
        }; 6];
        for (i, b) in bindings.iter_mut().enumerate().take(num_bindings as usize) {
            b.binding = i as u32;
        }
        let info = VkDescriptorSetLayoutCreateInfo {
            s_type: VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO,
            p_next: null(),
            flags: 0,
            binding_count: num_bindings,
            p_bindings: bindings.as_ptr(),
        };
        let mut dsl: VkDescriptorSetLayout = 0;
        check_vk("vkCreateDescriptorSetLayout", unsafe {
            (self.fns.create_descriptor_set_layout)(self.device, &info, null(), &mut dsl)
        })?;
        Ok(dsl)
    }

    #[cfg(feature = "fault-injection-audit")]
    pub(crate) fn replace_kernel_pipeline_for_audit(
        &mut self,
        slot: KernelSlot,
        spv: &[u32],
    ) -> Result<crate::vulkan::PipelineTelemetry, VulkanError> {
        let (dsl, pc_size) = self.kernel_layout(slot);
        let (kp, rc) = unsafe { self.build_one_pipeline(spv, dsl, pc_size)? };
        if let Err(e) = check_vk("vkCreateComputePipelines(audit)", rc)
            .and_then(|()| {
                check_vk("vkDeviceWaitIdle(audit)", unsafe {
                    (self.fns.device_wait_idle)(self.device)
                })
            })
            .and_then(|()| unsafe { self.collect_telemetry(slot, kp.pipeline) })
        {
            unsafe {
                if kp.pipeline != 0 {
                    (self.fns.destroy_pipeline)(self.device, kp.pipeline, null());
                }
                if kp.pipeline_layout != 0 {
                    (self.fns.destroy_pipeline_layout)(self.device, kp.pipeline_layout, null());
                }
                if kp.shader_module != 0 {
                    (self.fns.destroy_shader_module)(self.device, kp.shader_module, null());
                }
            }
            return Err(e);
        }
        let old = self.pipelines[slot.index()];
        self.pipelines[slot.index()] = kp;
        unsafe {
            if old.pipeline != 0 {
                (self.fns.destroy_pipeline)(self.device, old.pipeline, null());
            }
            if old.pipeline_layout != 0 {
                (self.fns.destroy_pipeline_layout)(self.device, old.pipeline_layout, null());
            }
            if old.shader_module != 0 {
                (self.fns.destroy_shader_module)(self.device, old.shader_module, null());
            }
        }
        Ok(self.telemetry[slot.index()])
    }

    unsafe fn build_one_pipeline(
        &self,
        spv: &[u32],
        dsl: VkDescriptorSetLayout,
        pc_size: u32,
    ) -> Result<(KernelPipeline, i32), VulkanError> {
        let sm_info = VkShaderModuleCreateInfo {
            s_type: VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO,
            p_next: null(),
            flags: 0,
            code_size: spv.len() * 4,
            p_code: spv.as_ptr(),
        };
        let mut sm: VkShaderModule = 0;
        check_vk("vkCreateShaderModule", unsafe {
            (self.fns.create_shader_module)(self.device, &sm_info, null(), &mut sm)
        })?;

        let pc_range = VkPushConstantRange {
            stage_flags: VK_SHADER_STAGE_COMPUTE_BIT,
            offset: 0,
            size: pc_size,
        };
        let pl_info = VkPipelineLayoutCreateInfo {
            s_type: VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO,
            p_next: null(),
            flags: 0,
            set_layout_count: 1,
            p_set_layouts: &dsl,
            push_constant_range_count: 1,
            p_push_constant_ranges: &pc_range,
        };
        let mut pl: VkPipelineLayout = 0;
        if let Err(e) = check_vk("vkCreatePipelineLayout", unsafe {
            (self.fns.create_pipeline_layout)(self.device, &pl_info, null(), &mut pl)
        }) {
            unsafe {
                (self.fns.destroy_shader_module)(self.device, sm, null());
            }
            return Err(e);
        }

        let required = RequiredSubgroup {
            s_type: 1000225001,
            p_next: null(),
            size: 32,
        };
        let cp_info = VkComputePipelineCreateInfo {
            s_type: VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO,
            p_next: null(),
            flags: if self.executable_fns.is_some() {
                0x40
            } else {
                0
            },
            stage: VkPipelineShaderStageCreateInfo {
                s_type: VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO,
                p_next: if self.wave32 {
                    (&required as *const RequiredSubgroup).cast()
                } else {
                    null()
                },
                flags: 0,
                stage: VK_SHADER_STAGE_COMPUTE_BIT,
                module: sm,
                p_name: c"main".as_ptr(),
                p_specialization_info: null(),
            },
            layout: pl,
            base_pipeline_handle: 0,
            base_pipeline_index: -1,
        };
        let mut pipe: VkPipeline = 0;
        let rc = unsafe {
            (self.fns.create_compute_pipelines)(self.device, 0, 1, &cp_info, null(), &mut pipe)
        };
        Ok((
            KernelPipeline {
                shader_module: sm,
                pipeline_layout: pl,
                pipeline: pipe,
            },
            rc,
        ))
    }

    fn kernel_layout(&self, slot: KernelSlot) -> (VkDescriptorSetLayout, u32) {
        match slot {
            KernelSlot::BatchKeccakF1600 | KernelSlot::BatchPoseidon2Perm12 => {
                (self.dsl_1buf, size_of::<BatchStatesPushConsts>() as u32)
            }
            KernelSlot::GoldilocksNtt => (self.dsl_1buf, size_of::<NttPushConsts>() as u32),
            KernelSlot::Fp5CosetLde | KernelSlot::Fp5SumcheckReduce => (self.dsl_3buf, 40),
            KernelSlot::Fp5WhirFold => (self.dsl_3buf, 32),
            KernelSlot::Poseidon2Gl24Merkle | KernelSlot::TurboShake400Canopy => {
                (self.dsl_3buf, 64)
            }
            KernelSlot::MerkleLayerPoseidon2 => {
                (self.dsl_2buf, size_of::<MerklePushConsts>() as u32)
            }
            KernelSlot::BdozGf2128BatchDot => {
                (self.dsl_3buf, size_of::<BdozDotPushConsts>() as u32)
            }
        }
    }

    unsafe fn build_pipelines_and_pools(&mut self, qf_idx: u32) -> Result<(), VulkanError> {
        self.dsl_1buf = unsafe { self.create_dsl(1)? };
        self.dsl_2buf = unsafe { self.create_dsl(2)? };
        self.dsl_3buf = unsafe { self.create_dsl(3)? };

        for slot in KernelSlot::ALL {
            let (dsl, pc_size) = self.kernel_layout(slot);
            let spv = spirv_kernel_words(slot);
            let (kp, rc) = unsafe { self.build_one_pipeline(spv, dsl, pc_size)? };
            self.pipelines[slot.index()] = kp;
            check_vk("vkCreateComputePipelines", rc)?;
            unsafe {
                self.collect_telemetry(slot, kp.pipeline)?;
            }
        }

        // Descriptor pool: 5 sets (1 + 2 + 2 + 2 + 3 = 10 storage buffer descriptors).
        let pool_size = VkDescriptorPoolSize {
            ty: VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
            descriptor_count: 10,
        };
        let dp_info = VkDescriptorPoolCreateInfo {
            s_type: VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO,
            p_next: null(),
            flags: 0,
            max_sets: 5,
            pool_size_count: 1,
            p_pool_sizes: &pool_size,
        };
        check_vk("vkCreateDescriptorPool", unsafe {
            (self.fns.create_descriptor_pool)(self.device, &dp_info, null(), &mut self.desc_pool)
        })?;

        let set_layouts = [
            self.dsl_1buf,
            self.dsl_2buf,
            self.dsl_2buf,
            self.dsl_2buf,
            self.dsl_3buf,
        ];
        let mut sets = [0u64; 5];
        let dsa_info = VkDescriptorSetAllocateInfo {
            s_type: VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO,
            p_next: null(),
            descriptor_pool: self.desc_pool,
            descriptor_set_count: 5,
            p_set_layouts: set_layouts.as_ptr(),
        };
        check_vk("vkAllocateDescriptorSets", unsafe {
            (self.fns.allocate_descriptor_sets)(self.device, &dsa_info, sets.as_mut_ptr())
        })?;
        self.ds_1buf_a = sets[0];
        self.ds_2buf_ab = sets[1];
        self.ds_2buf_ba = sets[2];
        self.ds_2buf_aa = sets[3];
        self.ds_3buf_abc = sets[4];

        let cp_info = VkCommandPoolCreateInfo {
            s_type: VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO,
            p_next: null(),
            flags: VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT,
            queue_family_index: qf_idx,
        };
        check_vk("vkCreateCommandPool", unsafe {
            (self.fns.create_command_pool)(self.device, &cp_info, null(), &mut self.cmd_pool)
        })?;

        let cba_info = VkCommandBufferAllocateInfo {
            s_type: VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO,
            p_next: null(),
            command_pool: self.cmd_pool,
            level: VK_COMMAND_BUFFER_LEVEL_PRIMARY,
            command_buffer_count: 1,
        };
        check_vk("vkAllocateCommandBuffers", unsafe {
            (self.fns.allocate_command_buffers)(self.device, &cba_info, &mut self.cmd_buf)
        })?;

        let fence_info = VkFenceCreateInfo {
            s_type: VK_STRUCTURE_TYPE_FENCE_CREATE_INFO,
            p_next: null(),
            flags: 0,
        };
        check_vk("vkCreateFence", unsafe {
            (self.fns.create_fence)(self.device, &fence_info, null(), &mut self.fence)
        })?;

        // Pre-allocate initial workspace buffers and bind descriptor sets.
        unsafe {
            self.ensure_staging(MIN_BUFFER_ALLOC_BYTES)?;
            self.ensure_vram_buffers(
                MIN_BUFFER_ALLOC_BYTES,
                MIN_BUFFER_ALLOC_BYTES,
                MIN_BUFFER_ALLOC_BYTES,
            )?;
        }
        Ok(())
    }

    /// Free one buffer. Callers reach this only with idle established (`Ready`, or teardown
    /// after a successful `vkDeviceWaitIdle`), so the device no longer reads or writes it.
    /// A host mapping is zeroed over its whole capacity before it is released: staging may
    /// hold job inputs or outputs, including those of the job that is displacing it.
    unsafe fn destroy_gpu_buffer(&mut self, buf: &mut GpuBuffer) {
        if !buf.mapped.is_null() && buf.memory != 0 {
            unsafe {
                Self::wipe_mapping(buf.mapped, buf.capacity);
                #[cfg(test)]
                {
                    let bytes = core::slice::from_raw_parts(buf.mapped, buf.capacity as usize);
                    self.last_unmapped
                        .set(Some((buf.capacity, bytes.iter().all(|&b| b == 0))));
                }
                (self.fns.unmap_memory)(self.device, buf.memory);
            }
            buf.mapped = null_mut();
        }
        if buf.buffer != 0 {
            unsafe {
                (self.fns.destroy_buffer)(self.device, buf.buffer, null());
            }
            buf.buffer = 0;
        }
        if buf.memory != 0 {
            unsafe {
                (self.fns.free_memory)(self.device, buf.memory, null());
            }
            buf.memory = 0;
        }
        buf.capacity = 0;
    }

    /// Volatile zero fill of `len` bytes of a host mapping, followed by a compiler fence.
    unsafe fn wipe_mapping(base: *mut u8, len: u64) {
        let len = len as usize;
        unsafe {
            let align_off = base.align_offset(8).min(len);
            for offset in 0..align_off {
                core::ptr::write_volatile(base.add(offset), 0);
            }
            let words = (len - align_off) / 8;
            let ptr64 = base.add(align_off).cast::<u64>();
            for i in 0..words {
                core::ptr::write_volatile(ptr64.add(i), 0);
            }
            for offset in (align_off + words * 8)..len {
                core::ptr::write_volatile(base.add(offset), 0);
            }
        }
        core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
    }

    unsafe fn alloc_gpu_buffer(
        &self,
        byte_size: u64,
        host_staging: bool,
    ) -> Result<GpuBuffer, VulkanError> {
        #[cfg(test)]
        {
            self.mutation_counters.set(self.mutation_counters.get() + 1);
        }
        #[cfg(test)]
        if let Some(rem) = self.fail_alloc_countdown.get() {
            if rem == 0 {
                self.fail_alloc_countdown.set(None);
                return Err(VulkanError::VkResult {
                    op: "vkAllocateMemory",
                    code: -2,
                });
            }
            self.fail_alloc_countdown.set(Some(rem - 1));
        }
        let cap = byte_size.max(MIN_BUFFER_ALLOC_BYTES);
        if cap > isize::MAX as u64 || (!host_staging && cap > self.max_storage_range) {
            return Err(VulkanError::BufferExceedsMaxStorageRange {
                requested: cap,
                limit: self.max_storage_range.min(isize::MAX as u64),
            });
        }
        let usage = if host_staging {
            VK_BUFFER_USAGE_TRANSFER_SRC_BIT | VK_BUFFER_USAGE_TRANSFER_DST_BIT
        } else {
            VK_BUFFER_USAGE_STORAGE_BUFFER_BIT
                | VK_BUFFER_USAGE_TRANSFER_SRC_BIT
                | VK_BUFFER_USAGE_TRANSFER_DST_BIT
        };
        let b_info = VkBufferCreateInfo {
            s_type: VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO,
            p_next: null(),
            flags: 0,
            size: cap,
            usage,
            sharing_mode: VK_SHARING_MODE_EXCLUSIVE,
            queue_family_index_count: 0,
            p_queue_family_indices: null(),
        };
        let mut buffer: VkBuffer = 0;
        check_vk("vkCreateBuffer", unsafe {
            (self.fns.create_buffer)(self.device, &b_info, null(), &mut buffer)
        })?;

        let mut req = VkMemoryRequirements {
            size: 0,
            alignment: 0,
            memory_type_bits: 0,
            _pad: 0,
        };
        unsafe {
            (self.fns.get_buffer_memory_requirements)(self.device, buffer, &mut req);
        }

        let mem_type = if host_staging {
            find_memory_type(
                &self.mem_props,
                req.memory_type_bits,
                VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT,
                VK_MEMORY_PROPERTY_HOST_CACHED_BIT,
                VK_MEMORY_PROPERTY_DEVICE_UNCACHED_BIT_AMD,
            )
            .ok_or(VulkanError::NoSuitableMemoryType {
                what: "host-coherent staging buffer",
            })
        } else {
            find_memory_type(
                &self.mem_props,
                req.memory_type_bits,
                VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT,
                VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT,
                VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_DEVICE_UNCACHED_BIT_AMD,
            )
            .ok_or(VulkanError::NoSuitableMemoryType {
                what: "device-local VRAM storage buffer",
            })
        };

        let mem_type = match mem_type {
            Ok(idx) => idx,
            Err(e) => {
                unsafe {
                    (self.fns.destroy_buffer)(self.device, buffer, null());
                }
                return Err(e);
            }
        };

        let a_info = VkMemoryAllocateInfo {
            s_type: VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO,
            p_next: null(),
            allocation_size: req.size,
            memory_type_index: mem_type,
        };
        let mut memory: VkDeviceMemory = 0;
        if let Err(e) = check_vk("vkAllocateMemory", unsafe {
            (self.fns.allocate_memory)(self.device, &a_info, null(), &mut memory)
        }) {
            unsafe {
                (self.fns.destroy_buffer)(self.device, buffer, null());
            }
            return Err(e);
        }

        if let Err(e) = check_vk("vkBindBufferMemory", unsafe {
            (self.fns.bind_buffer_memory)(self.device, buffer, memory, 0)
        }) {
            unsafe {
                (self.fns.destroy_buffer)(self.device, buffer, null());
                (self.fns.free_memory)(self.device, memory, null());
            }
            return Err(e);
        }

        let mut mapped: *mut u8 = null_mut();
        if host_staging {
            let mut raw_ptr: *mut c_void = null_mut();
            if let Err(e) = check_vk("vkMapMemory", unsafe {
                (self.fns.map_memory)(self.device, memory, 0, cap, 0, &mut raw_ptr)
            }) {
                unsafe {
                    (self.fns.destroy_buffer)(self.device, buffer, null());
                    (self.fns.free_memory)(self.device, memory, null());
                }
                return Err(e);
            }
            mapped = raw_ptr.cast::<u8>();
        }

        Ok(GpuBuffer {
            buffer,
            memory,
            capacity: cap,
            mapped,
        })
    }

    /// Verify that no prior submission remains potentially in flight before mutating staging
    /// memory, reallocating buffers, updating descriptors, or resetting the command pool.
    /// If a previous fence wait failed transiently, recovery is permitted ONLY after
    /// `vkDeviceWaitIdle` succeeds (`VK_SUCCESS`); the failed job's staging residue is wiped
    /// at that point, before anything else can use the buffer.
    unsafe fn ensure_ready(&mut self) -> Result<(), VulkanError> {
        const VK_ERROR_DEVICE_LOST: i32 = -4;
        match self.exec_state {
            EngineExecState::Ready => Ok(()),
            EngineExecState::DeviceLostQuarantined => Err(VulkanError::WorkspacePoisoned),
            EngineExecState::InFlightQuarantined => {
                let rc = unsafe { self.device_wait_idle_rc() };
                if rc == VK_SUCCESS {
                    self.exec_state = EngineExecState::Ready;
                    unsafe {
                        self.wipe_staging_residue();
                    }
                    Ok(())
                } else {
                    if rc == VK_ERROR_DEVICE_LOST {
                        self.exec_state = EngineExecState::DeviceLostQuarantined;
                    }
                    Err(VulkanError::WorkspacePoisoned)
                }
            }
        }
    }

    /// Test-only replacement of one driver result code; always `None` in a normal build.
    #[inline]
    fn injected_rc(&self, point: FaultPoint) -> Option<i32> {
        #[cfg(test)]
        {
            let mut rcs = self.injected_rcs.get();
            let rc = rcs[point as usize].take();
            self.injected_rcs.set(rcs);
            rc
        }
        #[cfg(not(test))]
        {
            let _ = point;
            None
        }
    }

    unsafe fn device_wait_idle_rc(&self) -> i32 {
        match self.injected_rc(FaultPoint::DeviceWaitIdle) {
            Some(rc) => rc,
            None => unsafe { (self.fns.device_wait_idle)(self.device) },
        }
    }

    unsafe fn ensure_staging(&mut self, required: u64) -> Result<(), VulkanError> {
        unsafe {
            self.ensure_ready()?;
        }
        if self.staging.capacity < required || self.staging.buffer == 0 {
            let target = required
                .checked_next_power_of_two()
                .unwrap_or(required)
                .max(MIN_BUFFER_ALLOC_BYTES);
            let new_buf = unsafe { self.alloc_gpu_buffer(target, true)? };
            // `ensure_ready` returned `Ready`, so the device is done with the displaced mapping;
            // `destroy_gpu_buffer` zeroes it (it can hold what this same job staged earlier).
            let mut old = core::mem::replace(&mut self.staging, new_buf);
            unsafe {
                self.destroy_gpu_buffer(&mut old);
            }
        }
        Ok(())
    }

    /// Reserve the first `required` bytes of staging for the job being started and record them
    /// as residue. `required` is the job's whole staging extent (inputs and read-back).
    unsafe fn reserve_job_staging(&mut self, required: u64) -> Result<(), VulkanError> {
        unsafe {
            self.ensure_staging(required)?;
        }
        self.staging_residue_bytes = self.staging_residue_bytes.max(required);
        Ok(())
    }

    /// Zero the recorded staging residue. The caller has established `Ready`.
    unsafe fn wipe_staging_residue(&mut self) {
        let bytes = core::mem::take(&mut self.staging_residue_bytes);
        if bytes != 0 {
            unsafe {
                self.scrub_staging(bytes);
            }
        }
    }

    /// Wipe what the finished or failed job left in staging, if and only if no submission can
    /// still be live (module docs, "Job data residue and the host wipe").
    unsafe fn settle_staging(&mut self) {
        if self.staging_residue_bytes == 0 {
            return;
        }
        if unsafe { self.ensure_ready() }.is_ok() {
            unsafe {
                self.wipe_staging_residue();
            }
        }
    }

    /// Run one job and settle staging on every way out of it, including an unwind.
    fn run_job<T>(
        &mut self,
        job: impl FnOnce(&mut Self) -> Result<T, VulkanError>,
    ) -> Result<T, VulkanError> {
        struct SettleOnExit<'a>(&'a mut RawVulkanEngine, bool);
        impl SettleOnExit<'_> {
            fn engine(&mut self) -> &mut RawVulkanEngine {
                self.0
            }
        }
        impl Drop for SettleOnExit<'_> {
            fn drop(&mut self) {
                unsafe {
                    self.0.settle_staging();
                    if self.1 && self.0.exec_state == EngineExecState::Ready {
                        let _ = self.0.scrub_batch_vram();
                    }
                }
            }
        }
        // No job touches staging, buffers, descriptors or the command pool while an earlier
        // submission may still be in flight.
        unsafe {
            self.ensure_ready()?;
        }
        let mut guard = SettleOnExit(self, true);
        let res = job(guard.engine());
        guard.1 = res.is_err();
        drop(guard);
        res
    }

    fn plan_vram_growth(&self, cur: &GpuBuffer, required: u64) -> Result<Option<u64>, VulkanError> {
        if required > self.max_storage_range {
            return Err(VulkanError::BufferExceedsMaxStorageRange {
                requested: required,
                limit: self.max_storage_range,
            });
        }
        if required == 0 || (cur.capacity >= required && cur.buffer != 0) {
            return Ok(None);
        }
        let target = if required > (256 << 20) {
            const ALIGN_16M: u64 = 16 << 20;
            required
                .saturating_add(ALIGN_16M - 1)
                .checked_div(ALIGN_16M)
                .map_or(required, |blocks| blocks.saturating_mul(ALIGN_16M))
                .min(self.max_storage_range & !0xFFFF)
                .max(required)
        } else {
            required
                .checked_next_power_of_two()
                .unwrap_or(required)
                .min(self.max_storage_range & !7)
                .max((required + 7) & !7)
                .max(MIN_BUFFER_ALLOC_BYTES)
        };
        Ok(Some(target))
    }

    /// Transactionally grow `vram_a`, `vram_b`, and `vram_c`:
    /// 1. Allocate all required replacements into temporary owners.
    /// 2. On any allocation failure, destroy ONLY the newly allocated temporaries, preserving
    ///    all existing buffers and bound descriptor sets untouched.
    /// 3. Commit all replacements, refresh all descriptor sets, and finally destroy displaced buffers.
    pub(crate) unsafe fn ensure_vram_buffers(
        &mut self,
        req_a: u64,
        req_b: u64,
        req_c: u64,
    ) -> Result<(), VulkanError> {
        unsafe {
            self.ensure_ready()?;
        }
        let tgt_a = self.plan_vram_growth(&self.vram_a, req_a)?;
        let tgt_b = self.plan_vram_growth(&self.vram_b, req_b)?;
        let tgt_c = self.plan_vram_growth(&self.vram_c, req_c)?;
        if tgt_a.is_none() && tgt_b.is_none() && tgt_c.is_none() {
            return Ok(());
        }

        let mut new_a = match tgt_a {
            Some(sz) => Some(unsafe { self.alloc_gpu_buffer(sz, false)? }),
            None => None,
        };
        let mut new_b = match tgt_b {
            Some(sz) => match unsafe { self.alloc_gpu_buffer(sz, false) } {
                Ok(buf) => Some(buf),
                Err(e) => {
                    if let Some(ref mut a) = new_a {
                        unsafe {
                            self.destroy_gpu_buffer(a);
                        }
                    }
                    return Err(e);
                }
            },
            None => None,
        };
        let new_c = match tgt_c {
            Some(sz) => match unsafe { self.alloc_gpu_buffer(sz, false) } {
                Ok(buf) => Some(buf),
                Err(e) => {
                    if let Some(ref mut b) = new_b {
                        unsafe {
                            self.destroy_gpu_buffer(b);
                        }
                    }
                    if let Some(ref mut a) = new_a {
                        unsafe {
                            self.destroy_gpu_buffer(a);
                        }
                    }
                    return Err(e);
                }
            },
            None => None,
        };

        let mut old_a = new_a.map(|nb| core::mem::replace(&mut self.vram_a, nb));
        let mut old_b = new_b.map(|nb| core::mem::replace(&mut self.vram_b, nb));
        let mut old_c = new_c.map(|nb| core::mem::replace(&mut self.vram_c, nb));

        unsafe {
            self.refresh_descriptor_sets();
            if let Some(ref mut oa) = old_a {
                self.destroy_gpu_buffer(oa);
            }
            if let Some(ref mut ob) = old_b {
                self.destroy_gpu_buffer(ob);
            }
            if let Some(ref mut oc) = old_c {
                self.destroy_gpu_buffer(oc);
            }
        }
        Ok(())
    }

    unsafe fn refresh_descriptor_sets(&self) {
        let info_a = VkDescriptorBufferInfo {
            buffer: self.vram_a.buffer,
            offset: 0,
            range: VK_WHOLE_SIZE,
        };
        let info_b = VkDescriptorBufferInfo {
            buffer: self.vram_b.buffer,
            offset: 0,
            range: VK_WHOLE_SIZE,
        };
        let info_c = VkDescriptorBufferInfo {
            buffer: self.vram_c.buffer,
            offset: 0,
            range: VK_WHOLE_SIZE,
        };
        let mk_write =
            |dst_set: VkDescriptorSet, binding: u32, info: *const VkDescriptorBufferInfo| {
                VkWriteDescriptorSet {
                    s_type: VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET,
                    p_next: null(),
                    dst_set,
                    dst_binding: binding,
                    dst_array_element: 0,
                    descriptor_count: 1,
                    descriptor_type: VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
                    p_image_info: null(),
                    p_buffer_info: info,
                    p_texel_buffer_view: null(),
                }
            };
        let writes = [
            mk_write(self.ds_1buf_a, 0, &info_a),
            mk_write(self.ds_2buf_ab, 0, &info_a),
            mk_write(self.ds_2buf_ab, 1, &info_b),
            mk_write(self.ds_2buf_ba, 0, &info_b),
            mk_write(self.ds_2buf_ba, 1, &info_a),
            mk_write(self.ds_2buf_aa, 0, &info_a),
            mk_write(self.ds_2buf_aa, 1, &info_a),
            mk_write(self.ds_3buf_abc, 0, &info_a),
            mk_write(self.ds_3buf_abc, 1, &info_b),
            mk_write(self.ds_3buf_abc, 2, &info_c),
        ];
        unsafe {
            (self.fns.update_descriptor_sets)(
                self.device,
                writes.len() as u32,
                writes.as_ptr(),
                0,
                null(),
            );
        }
    }

    /// Resetting the command pool while one of its command buffers is pending is undefined;
    /// only a `Ready` engine may record.
    unsafe fn begin_cmd(&self) -> Result<(), VulkanError> {
        if self.exec_state != EngineExecState::Ready {
            return Err(VulkanError::WorkspacePoisoned);
        }
        if let Some(code) = self.injected_rc(FaultPoint::BeginCmd) {
            return Err(VulkanError::VkResult {
                op: "vkResetCommandPool",
                code,
            });
        }
        check_vk("vkResetCommandPool", unsafe {
            (self.fns.reset_command_pool)(self.device, self.cmd_pool, 0)
        })?;
        let begin_info = VkCommandBufferBeginInfo {
            s_type: VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO,
            p_next: null(),
            flags: VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT,
            p_inheritance_info: null(),
        };
        check_vk("vkBeginCommandBuffer", unsafe {
            (self.fns.begin_command_buffer)(self.cmd_buf, &begin_info)
        })
    }

    unsafe fn cmd_barrier(&self, src_stage: u32, dst_stage: u32, src_access: u32, dst_access: u32) {
        let mb = VkMemoryBarrier {
            s_type: VK_STRUCTURE_TYPE_MEMORY_BARRIER,
            p_next: null(),
            src_access_mask: src_access,
            dst_access_mask: dst_access,
        };
        unsafe {
            (self.fns.cmd_pipeline_barrier)(
                self.cmd_buf,
                src_stage,
                dst_stage,
                0,
                1,
                &mb,
                0,
                null(),
                0,
                null(),
            );
        }
    }

    /// Record zero fills over the VRAM ranges a job used, after its result was copied to
    /// staging. Inputs, intermediates, and outputs may be secret (shares, witness columns,
    /// hash-chain states); none of them stays resident in device memory past a job that ran.
    /// The fills are commands of the job itself: a submission the device lost never reaches
    /// them, and the host has no other way to clear `DEVICE_LOCAL` memory.
    /// Every `bytes` is a multiple of 8 and at most the buffer's capacity.
    unsafe fn cmd_scrub_vram(&self, ranges: &[(VkBuffer, u64)]) {
        unsafe {
            self.cmd_barrier(
                VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT | VK_PIPELINE_STAGE_TRANSFER_BIT,
                VK_PIPELINE_STAGE_TRANSFER_BIT,
                VK_ACCESS_SHADER_READ_BIT
                    | VK_ACCESS_SHADER_WRITE_BIT
                    | VK_ACCESS_TRANSFER_READ_BIT
                    | VK_ACCESS_TRANSFER_WRITE_BIT,
                VK_ACCESS_TRANSFER_WRITE_BIT,
            );
            for &(buffer, bytes) in ranges {
                let aligned = bytes & !3;
                if aligned != 0 {
                    (self.fns.cmd_fill_buffer)(self.cmd_buf, buffer, 0, aligned, 0);
                }
            }
        }
    }

    /// Scrub batch-job VRAM buffers (`vram_a`, `vram_b`, `vram_c`) after a failed batch job
    /// or before teardown once completion of all previous submissions is established.
    unsafe fn scrub_batch_vram(&mut self) -> Result<(), VulkanError> {
        unsafe {
            self.ensure_ready()?;
        }
        if self.cmd_buf.is_null() || self.vram_a.buffer == 0 {
            return Ok(());
        }
        unsafe {
            self.begin_cmd()?;
            self.cmd_scrub_vram(&[
                (self.vram_a.buffer, self.vram_a.capacity),
                (self.vram_b.buffer, self.vram_b.capacity),
                (self.vram_c.buffer, self.vram_c.capacity),
            ]);
            self.submit_and_wait()
        }
    }

    /// Zero the first `bytes` of the host-mapped staging buffer. Callers reach this only through
    /// `wipe_staging_residue` or teardown, both after device idle was established.
    unsafe fn scrub_staging(&mut self, bytes: u64) {
        if self.staging.mapped.is_null() {
            return;
        }
        unsafe {
            Self::wipe_mapping(self.staging.mapped, bytes.min(self.staging.capacity));
        }
    }

    unsafe fn submit_and_wait(&mut self) -> Result<(), VulkanError> {
        const VK_ERROR_DEVICE_LOST: i32 = -4;
        check_vk("vkEndCommandBuffer", unsafe {
            (self.fns.end_command_buffer)(self.cmd_buf)
        })?;
        check_vk("vkResetFences", unsafe {
            (self.fns.reset_fences)(self.device, 1, &self.fence)
        })?;
        let submit = VkSubmitInfo {
            s_type: VK_STRUCTURE_TYPE_SUBMIT_INFO,
            p_next: null(),
            wait_semaphore_count: 0,
            p_wait_semaphores: null(),
            p_wait_dst_stage_mask: null(),
            command_buffer_count: 1,
            p_command_buffers: &self.cmd_buf,
            signal_semaphore_count: 0,
            p_signal_semaphores: null(),
        };
        // Mark submission in flight BEFORE calling `vkQueueSubmit`; restore `Ready` ONLY after
        // both `vkQueueSubmit` and `vkWaitForFences` return `VK_SUCCESS`.
        self.exec_state = EngineExecState::InFlightQuarantined;
        let submit_rc = match self.injected_rc(FaultPoint::QueueSubmit) {
            Some(rc) => rc,
            None => unsafe { (self.fns.queue_submit)(self.queue, 1, &submit, self.fence) },
        };
        if submit_rc != VK_SUCCESS {
            if submit_rc == VK_ERROR_DEVICE_LOST {
                self.exec_state = EngineExecState::DeviceLostQuarantined;
            }
            return Err(VulkanError::VkResult {
                op: "vkQueueSubmit",
                code: submit_rc,
            });
        }
        let wait_rc = match self.injected_rc(FaultPoint::FenceWait) {
            Some(rc) => rc,
            None => unsafe {
                (self.fns.wait_for_fences)(
                    self.device,
                    1,
                    &self.fence,
                    VK_TRUE,
                    self.fence_timeout_ns,
                )
            },
        };
        if wait_rc != VK_SUCCESS {
            if wait_rc == VK_ERROR_DEVICE_LOST {
                self.exec_state = EngineExecState::DeviceLostQuarantined;
            }
            return Err(VulkanError::VkResult {
                op: "vkWaitForFences",
                code: wait_rc,
            });
        }
        self.exec_state = EngineExecState::Ready;
        Ok(())
    }

    unsafe fn write_staging_u64s(&mut self, offset_bytes: usize, src: &[u64]) {
        assert!(offset_bytes <= self.staging.capacity as usize);
        assert!(core::mem::size_of_val(src) <= self.staging.capacity as usize - offset_bytes);
        let dst = unsafe { self.staging.mapped.add(offset_bytes) };
        // Little-endian x86_64/aarch64 Linux: `u64` native representation is IEEE/SPIR-V little-endian.
        unsafe {
            core::ptr::copy_nonoverlapping(src.as_ptr().cast::<u8>(), dst, src.len() * 8);
        }
    }

    unsafe fn read_staging_u64s(&self, offset_bytes: usize, dst: &mut [u64]) {
        assert!(offset_bytes <= self.staging.capacity as usize);
        assert!(core::mem::size_of_val(dst) <= self.staging.capacity as usize - offset_bytes);
        let src = unsafe { self.staging.mapped.add(offset_bytes) };
        unsafe {
            core::ptr::copy_nonoverlapping(src, dst.as_mut_ptr().cast::<u8>(), dst.len() * 8);
        }
    }

    // maxStorageBufferRange is u32 bytes. Enforcing it BEFORE staging allocation
    // bounds every shader's u32 element/word index, ceil division, and grid stride.
    fn check_storage_bytes(&self, count: usize, element_bytes: usize) -> Result<(), VulkanError> {
        let bytes = count
            .checked_mul(element_bytes)
            .ok_or(crate::AccelError::LengthOverflow)?;
        if bytes as u64 > self.max_storage_range {
            return Err(VulkanError::BufferExceedsMaxStorageRange {
                requested: bytes as u64,
                limit: self.max_storage_range,
            });
        }
        Ok(())
    }

    /// Extent of one kernel buffer of `count` elements of `elem_bytes` each: the element
    /// count as the `u32` the shader indexes with, and the byte length the copies and scrubs
    /// use. Both are derived here from the slice length the job was handed, after the
    /// `maxStorageBufferRange` check, so no later cast can truncate.
    fn kernel_extent(&self, count: usize, elem_bytes: u64) -> Result<(u32, u64), VulkanError> {
        self.check_storage_bytes(
            count,
            usize::try_from(elem_bytes).map_err(|_| length_overflow())?,
        )?;
        Ok((to_u32(count)?, cmul(to_u64(count), elem_bytes)?))
    }

    /// The buffers a kernel job binds must hold the extents its shader indexes.
    fn kernel_buffers_fit(&self, need_a: u64, need_b: u64, need_c: u64) -> Result<(), VulkanError> {
        for (what, buf, need) in [
            ("vram_a (kernel job)", &self.vram_a, need_a),
            ("vram_b (kernel job)", &self.vram_b, need_b),
            ("vram_c (kernel job)", &self.vram_c, need_c),
        ] {
            if need > 0 && (buf.buffer == 0 || need > buf.capacity) {
                return Err(out_of_range(what, buf.capacity, need));
            }
        }
        Ok(())
    }

    unsafe fn exec_inplace_states<const LANES: usize>(
        &mut self,
        slot: KernelSlot,
        states: &mut [[u64; LANES]],
    ) -> Result<(), VulkanError> {
        unsafe {
            self.ensure_ready()?;
        }
        let (num_states, byte_len) =
            self.kernel_extent(states.len(), cmul(to_u64(LANES), WORD_BYTES)?)?;
        if num_states == 0 {
            return Ok(());
        }
        // `byte_len` fits the storage range, so the word count fits `usize`.
        let total_words = states.len() * LANES;
        let total_wg = to_u32(u64::from(num_states).div_ceil(64))?;

        unsafe {
            self.reserve_job_staging(byte_len)?;
            self.ensure_vram_buffers(byte_len, 0, 0)?;
            self.kernel_buffers_fit(byte_len, 0, 0)?;

            let flat_in = core::slice::from_raw_parts(states.as_ptr().cast::<u64>(), total_words);
            self.write_staging_u64s(0, flat_in);

            self.begin_cmd()?;
            let copy = VkBufferCopy {
                src_offset: 0,
                dst_offset: 0,
                size: byte_len,
            };
            (self.fns.cmd_copy_buffer)(
                self.cmd_buf,
                self.staging.buffer,
                self.vram_a.buffer,
                1,
                &copy,
            );
            self.cmd_barrier(
                VK_PIPELINE_STAGE_TRANSFER_BIT,
                VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                VK_ACCESS_TRANSFER_WRITE_BIT,
                VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT,
            );

            let kp = self.pipelines[slot.index()];
            (self.fns.cmd_bind_pipeline)(self.cmd_buf, VK_PIPELINE_BIND_POINT_COMPUTE, kp.pipeline);
            (self.fns.cmd_bind_descriptor_sets)(
                self.cmd_buf,
                VK_PIPELINE_BIND_POINT_COMPUTE,
                kp.pipeline_layout,
                0,
                1,
                &self.ds_1buf_a,
                0,
                null(),
            );

            let mut wg_done = 0u32;
            while wg_done < total_wg {
                let wg_chunk = (total_wg - wg_done).min(self.max_wg_x);
                let pc = BatchStatesPushConsts {
                    num_states,
                    base_state: wg_done * 64,
                    _pad0: 0,
                    _pad1: 0,
                };
                (self.fns.cmd_push_constants)(
                    self.cmd_buf,
                    kp.pipeline_layout,
                    VK_SHADER_STAGE_COMPUTE_BIT,
                    0,
                    size_of::<BatchStatesPushConsts>() as u32,
                    (&pc as *const BatchStatesPushConsts).cast::<c_void>(),
                );
                (self.fns.cmd_dispatch)(self.cmd_buf, wg_chunk, 1, 1);
                wg_done += wg_chunk;
            }

            self.cmd_barrier(
                VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                VK_PIPELINE_STAGE_TRANSFER_BIT,
                VK_ACCESS_SHADER_WRITE_BIT,
                VK_ACCESS_TRANSFER_READ_BIT,
            );
            (self.fns.cmd_copy_buffer)(
                self.cmd_buf,
                self.vram_a.buffer,
                self.staging.buffer,
                1,
                &copy,
            );
            self.cmd_scrub_vram(&[(self.vram_a.buffer, byte_len)]);
            self.cmd_barrier(
                VK_PIPELINE_STAGE_TRANSFER_BIT,
                VK_PIPELINE_STAGE_HOST_BIT,
                VK_ACCESS_TRANSFER_WRITE_BIT,
                VK_ACCESS_HOST_READ_BIT,
            );
            self.submit_and_wait()?;

            let flat_out =
                core::slice::from_raw_parts_mut(states.as_mut_ptr().cast::<u64>(), total_words);
            self.read_staging_u64s(0, flat_out);
        }
        Ok(())
    }

    pub(crate) fn exec_batch_keccak(
        &mut self,
        states: &mut [[u64; 25]],
    ) -> Result<(), VulkanError> {
        self.run_job(|engine| unsafe {
            engine.exec_inplace_states(KernelSlot::BatchKeccakF1600, states)
        })
    }

    pub(crate) fn exec_batch_poseidon2(
        &mut self,
        states: &mut [[u64; 12]],
    ) -> Result<(), VulkanError> {
        self.run_job(|engine| unsafe {
            engine.exec_inplace_states(KernelSlot::BatchPoseidon2Perm12, states)
        })
    }

    unsafe fn dispatch_ntt_mode(&self, pl: VkPipelineLayout, total_wg: u32, mut pc: NttPushConsts) {
        let mut wg_done = 0u32;
        while wg_done < total_wg {
            let chunk = (total_wg - wg_done).min(self.max_wg_x);
            pc.base_wg = wg_done;
            unsafe {
                (self.fns.cmd_push_constants)(
                    self.cmd_buf,
                    pl,
                    VK_SHADER_STAGE_COMPUTE_BIT,
                    0,
                    size_of::<NttPushConsts>() as u32,
                    (&pc as *const NttPushConsts).cast::<c_void>(),
                );
                (self.fns.cmd_dispatch)(self.cmd_buf, chunk, 1, 1);
            }
            wg_done += chunk;
        }
    }

    pub(crate) fn exec_goldilocks_ntt(
        &mut self,
        buf: &mut [u64],
        twiddles: &[u64],
        inverse: bool,
    ) -> Result<(), VulkanError> {
        self.run_job(|engine| engine.job_goldilocks_ntt(buf, twiddles, inverse))
    }

    fn job_goldilocks_ntt(
        &mut self,
        buf: &mut [u64],
        twiddles: &[u64],
        inverse: bool,
    ) -> Result<(), VulkanError> {
        unsafe {
            self.ensure_ready()?;
        }
        let n = buf.len();
        if !n.is_power_of_two() || (n > 1 && twiddles.len() != n / 2) {
            return Err(VulkanError::Accel(crate::AccelError::LengthOverflow));
        }
        let (n32, byte_len) = self.kernel_extent(n, WORD_BYTES)?;
        let log2_n = n.trailing_zeros();

        unsafe {
            self.reserve_job_staging(byte_len)?;
            self.ensure_vram_buffers(byte_len, 0, 0)?;
            self.kernel_buffers_fit(byte_len, 0, 0)?;
            self.write_staging_u64s(0, buf);

            self.begin_cmd()?;
            let copy = VkBufferCopy {
                src_offset: 0,
                dst_offset: 0,
                size: byte_len,
            };
            (self.fns.cmd_copy_buffer)(
                self.cmd_buf,
                self.staging.buffer,
                self.vram_a.buffer,
                1,
                &copy,
            );
            self.cmd_barrier(
                VK_PIPELINE_STAGE_TRANSFER_BIT,
                VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                VK_ACCESS_TRANSFER_WRITE_BIT,
                VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT,
            );

            let kp = self.pipelines[KernelSlot::GoldilocksNtt.index()];
            (self.fns.cmd_bind_pipeline)(self.cmd_buf, VK_PIPELINE_BIND_POINT_COMPUTE, kp.pipeline);
            (self.fns.cmd_bind_descriptor_sets)(
                self.cmd_buf,
                VK_PIPELINE_BIND_POINT_COMPUTE,
                kp.pipeline_layout,
                0,
                1,
                &self.ds_1buf_a,
                0,
                null(),
            );

            // Stage 0: in-place canonical reduction + bit-reversal permutation (`mode = 0`).
            let wg_full = n32.div_ceil(256);
            self.dispatch_ntt_mode(
                kp.pipeline_layout,
                wg_full,
                NttPushConsts {
                    w_step: 0,
                    n: n32,
                    log2_n,
                    stage: 0,
                    mode: 0,
                    base_wg: 0,
                    _pad: 0,
                },
            );

            if n > 1 {
                let stage_root = |s: u32| -> u64 {
                    if s == 1 {
                        if !inverse {
                            gl_reduce_u64(twiddles[0])
                        } else {
                            1u64
                        }
                    } else {
                        let step = n >> s;
                        if !inverse {
                            gl_reduce_u64(twiddles[step])
                        } else {
                            gl_neg(gl_reduce_u64(twiddles[n / 2 - step]))
                        }
                    }
                };

                // The caller has checked the table with `check_goldilocks_twiddles`, so the
                // stage-9 root has order 512 and the fused LDS pass applies whenever it fits.
                let start_stage = if log2_n >= 9 {
                    self.cmd_barrier(
                        VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                        VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                        VK_ACCESS_SHADER_WRITE_BIT,
                        VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT,
                    );
                    let wg_blocks = n32 >> 9;
                    self.dispatch_ntt_mode(
                        kp.pipeline_layout,
                        wg_blocks,
                        NttPushConsts {
                            w_step: stage_root(9),
                            n: n32,
                            log2_n,
                            stage: 9,
                            mode: 1,
                            base_wg: 0,
                            _pad: 0,
                        },
                    );
                    10u32
                } else {
                    1u32
                };

                let wg_half = (n32 >> 1).div_ceil(256);
                for s in start_stage..=log2_n {
                    self.cmd_barrier(
                        VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                        VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                        VK_ACCESS_SHADER_WRITE_BIT,
                        VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT,
                    );
                    self.dispatch_ntt_mode(
                        kp.pipeline_layout,
                        wg_half,
                        NttPushConsts {
                            w_step: stage_root(s),
                            n: n32,
                            log2_n,
                            stage: s,
                            mode: 2,
                            base_wg: 0,
                            _pad: 0,
                        },
                    );
                }

                if inverse {
                    self.cmd_barrier(
                        VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                        VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                        VK_ACCESS_SHADER_WRITE_BIT,
                        VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT,
                    );
                    self.dispatch_ntt_mode(
                        kp.pipeline_layout,
                        wg_full,
                        NttPushConsts {
                            w_step: gl_inv_or_zero(n as u64),
                            n: n32,
                            log2_n,
                            stage: 0,
                            mode: 3,
                            base_wg: 0,
                            _pad: 0,
                        },
                    );
                }
            }

            self.cmd_barrier(
                VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                VK_PIPELINE_STAGE_TRANSFER_BIT,
                VK_ACCESS_SHADER_WRITE_BIT,
                VK_ACCESS_TRANSFER_READ_BIT,
            );
            (self.fns.cmd_copy_buffer)(
                self.cmd_buf,
                self.vram_a.buffer,
                self.staging.buffer,
                1,
                &copy,
            );
            self.cmd_scrub_vram(&[(self.vram_a.buffer, byte_len)]);
            self.cmd_barrier(
                VK_PIPELINE_STAGE_TRANSFER_BIT,
                VK_PIPELINE_STAGE_HOST_BIT,
                VK_ACCESS_TRANSFER_WRITE_BIT,
                VK_ACCESS_HOST_READ_BIT,
            );
            self.submit_and_wait()?;
            self.read_staging_u64s(0, buf);
        }
        Ok(())
    }

    pub(crate) fn exec_goldilocks_ntt_canonical(
        &mut self,
        buf: &mut [u64],
        inverse: bool,
    ) -> Result<(), VulkanError> {
        self.run_job(|engine| engine.job_goldilocks_ntt_canonical(buf, inverse))
    }

    fn job_goldilocks_ntt_canonical(
        &mut self,
        buf: &mut [u64],
        inverse: bool,
    ) -> Result<(), VulkanError> {
        unsafe {
            self.ensure_ready()?;
        }
        let n = buf.len();
        if !n.is_power_of_two() {
            return Err(VulkanError::Accel(crate::AccelError::NotPowerOfTwo {
                what: "NTT input",
                len: n,
            }));
        }
        let (n32, byte_len) = self.kernel_extent(n, WORD_BYTES)?;

        unsafe {
            self.reserve_job_staging(byte_len)?;
            self.ensure_vram_buffers(byte_len, 0, 0)?;
            self.kernel_buffers_fit(byte_len, 0, 0)?;
            self.write_staging_u64s(0, buf);

            self.begin_cmd()?;
            let copy = VkBufferCopy {
                src_offset: 0,
                dst_offset: 0,
                size: byte_len,
            };
            (self.fns.cmd_copy_buffer)(
                self.cmd_buf,
                self.staging.buffer,
                self.vram_a.buffer,
                1,
                &copy,
            );
            self.cmd_barrier(
                VK_PIPELINE_STAGE_TRANSFER_BIT,
                VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                VK_ACCESS_TRANSFER_WRITE_BIT,
                VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT,
            );

            self.record_canonical_ntt(n32, inverse)?;
            self.cmd_barrier(
                VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                VK_PIPELINE_STAGE_TRANSFER_BIT,
                VK_ACCESS_SHADER_WRITE_BIT,
                VK_ACCESS_TRANSFER_READ_BIT,
            );
            (self.fns.cmd_copy_buffer)(
                self.cmd_buf,
                self.vram_a.buffer,
                self.staging.buffer,
                1,
                &copy,
            );
            self.cmd_scrub_vram(&[(self.vram_a.buffer, byte_len)]);
            self.cmd_barrier(
                VK_PIPELINE_STAGE_TRANSFER_BIT,
                VK_PIPELINE_STAGE_HOST_BIT,
                VK_ACCESS_TRANSFER_WRITE_BIT,
                VK_ACCESS_HOST_READ_BIT,
            );
            self.submit_and_wait()?;
            self.read_staging_u64s(0, buf);
        }
        Ok(())
    }

    // Buffer A contains n (power-of-two) words. The caller owns the enclosing
    // upload, inter-pass dependency and readback.
    unsafe fn record_canonical_ntt(&self, n32: u32, inverse: bool) -> Result<(), VulkanError> {
        let log2_n = n32.trailing_zeros();
        let stage_root = |s: u32| -> Result<u64, VulkanError> {
            let r = goldilocks_primitive_root(s).map_err(VulkanError::Accel)?;
            Ok(if inverse { gl_inv_or_zero(r) } else { r })
        };
        unsafe {
            let kp = self.pipelines[KernelSlot::GoldilocksNtt.index()];
            (self.fns.cmd_bind_pipeline)(self.cmd_buf, VK_PIPELINE_BIND_POINT_COMPUTE, kp.pipeline);
            (self.fns.cmd_bind_descriptor_sets)(
                self.cmd_buf,
                VK_PIPELINE_BIND_POINT_COMPUTE,
                kp.pipeline_layout,
                0,
                1,
                &self.ds_1buf_a,
                0,
                null(),
            );

            let wg_full = n32.div_ceil(256);
            self.dispatch_ntt_mode(
                kp.pipeline_layout,
                wg_full,
                NttPushConsts {
                    w_step: 0,
                    n: n32,
                    log2_n,
                    stage: 0,
                    mode: 0,
                    base_wg: 0,
                    _pad: 0,
                },
            );

            if n32 > 1 {
                let start_stage = if log2_n >= 9 {
                    let w9 = stage_root(9)?;
                    self.cmd_barrier(
                        VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                        VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                        VK_ACCESS_SHADER_WRITE_BIT,
                        VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT,
                    );
                    self.dispatch_ntt_mode(
                        kp.pipeline_layout,
                        n32 >> 9,
                        NttPushConsts {
                            w_step: w9,
                            n: n32,
                            log2_n,
                            stage: 9,
                            mode: 1,
                            base_wg: 0,
                            _pad: 0,
                        },
                    );
                    10u32
                } else {
                    1u32
                };

                let wg_half = (n32 >> 1).div_ceil(256);
                for s in start_stage..=log2_n {
                    let ws = stage_root(s)?;
                    self.cmd_barrier(
                        VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                        VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                        VK_ACCESS_SHADER_WRITE_BIT,
                        VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT,
                    );
                    self.dispatch_ntt_mode(
                        kp.pipeline_layout,
                        wg_half,
                        NttPushConsts {
                            w_step: ws,
                            n: n32,
                            log2_n,
                            stage: s,
                            mode: 2,
                            base_wg: 0,
                            _pad: 0,
                        },
                    );
                }

                if inverse {
                    self.cmd_barrier(
                        VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                        VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                        VK_ACCESS_SHADER_WRITE_BIT,
                        VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT,
                    );
                    self.dispatch_ntt_mode(
                        kp.pipeline_layout,
                        wg_full,
                        NttPushConsts {
                            w_step: gl_inv_or_zero(n32.into()),
                            n: n32,
                            log2_n,
                            stage: 0,
                            mode: 3,
                            base_wg: 0,
                            _pad: 0,
                        },
                    );
                }
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    unsafe fn dispatch_merkle_layer_cmd_ext(
        &self,
        pl: VkPipelineLayout,
        ds: VkDescriptorSet,
        pk_seed: &[u64; 4],
        layer: u32,
        level: u32,
        domain_tag: u64,
        tree_idx: u64,
        mode: u32,
        start_parent_idx: u64,
        in_offset_u64: u64,
        out_offset_u64: u64,
        num_parents: u32,
    ) {
        unsafe {
            (self.fns.cmd_bind_descriptor_sets)(
                self.cmd_buf,
                VK_PIPELINE_BIND_POINT_COMPUTE,
                pl,
                0,
                1,
                &ds,
                0,
                null(),
            );
        }
        let total_wg = num_parents.div_ceil(64);
        let mut wg_done = 0u32;
        while wg_done < total_wg {
            let chunk = (total_wg - wg_done).min(self.max_wg_x);
            let pc = MerklePushConsts {
                s0: pk_seed[0],
                s1: pk_seed[1],
                s2: pk_seed[2],
                s3: pk_seed[3],
                start_parent_idx,
                num_parents: u64::from(num_parents),
                in_offset_u64,
                out_offset_u64,
                domain_tag,
                tree_idx,
                layer,
                base_parent: wg_done * 64,
                level,
                mode,
            };
            unsafe {
                (self.fns.cmd_push_constants)(
                    self.cmd_buf,
                    pl,
                    VK_SHADER_STAGE_COMPUTE_BIT,
                    0,
                    size_of::<MerklePushConsts>() as u32,
                    (&pc as *const MerklePushConsts).cast::<c_void>(),
                );
                (self.fns.cmd_dispatch)(self.cmd_buf, chunk, 1, 1);
            }
            wg_done += chunk;
        }
    }

    unsafe fn dispatch_merkle_layer_cmd(
        &self,
        pl: VkPipelineLayout,
        ds: VkDescriptorSet,
        pk_seed: &[u64; 4],
        layer: u32,
        start_parent_idx: u64,
        num_parents: u32,
    ) {
        unsafe {
            self.dispatch_merkle_layer_cmd_ext(
                pl,
                ds,
                pk_seed,
                layer,
                0,
                0,
                0,
                0,
                start_parent_idx,
                0,
                0,
                num_parents,
            );
        }
    }

    pub(crate) fn exec_merkle_layer(
        &mut self,
        children: &[[u64; 4]],
        pk_seed: &[u64; 4],
        layer: u32,
        start_parent_idx: u64,
        out_parents: &mut [[u64; 4]],
    ) -> Result<(), VulkanError> {
        self.run_job(|engine| {
            engine.job_merkle_layer(children, pk_seed, layer, start_parent_idx, out_parents)
        })
    }

    fn job_merkle_layer(
        &mut self,
        children: &[[u64; 4]],
        pk_seed: &[u64; 4],
        layer: u32,
        start_parent_idx: u64,
        out_parents: &mut [[u64; 4]],
    ) -> Result<(), VulkanError> {
        unsafe {
            self.ensure_ready()?;
        }
        let num_parents = out_parents.len();
        if num_parents.checked_mul(2) != Some(children.len()) {
            return Err(crate::AccelError::LengthOverflow.into());
        }
        let (_, in_bytes) = self.kernel_extent(children.len(), 4 * WORD_BYTES)?;
        let (parents32, out_bytes) = self.kernel_extent(num_parents, 4 * WORD_BYTES)?;
        let max_parent_idx = if num_parents == 0 {
            start_parent_idx
        } else {
            start_parent_idx
                .checked_add((num_parents - 1) as u64)
                .ok_or(VulkanError::Accel(crate::AccelError::LengthOverflow))?
        };
        if max_parent_idx > u32::MAX as u64 {
            return Err(VulkanError::Accel(crate::AccelError::LengthOverflow));
        }
        if num_parents == 0 {
            return Ok(());
        }

        unsafe {
            self.reserve_job_staging(in_bytes)?;
            self.ensure_vram_buffers(in_bytes, out_bytes, 0)?;
            self.kernel_buffers_fit(in_bytes, out_bytes, 0)?;

            let flat_in =
                core::slice::from_raw_parts(children.as_ptr().cast::<u64>(), children.len() * 4);
            self.write_staging_u64s(0, flat_in);

            self.begin_cmd()?;
            let copy_in = VkBufferCopy {
                src_offset: 0,
                dst_offset: 0,
                size: in_bytes,
            };
            (self.fns.cmd_copy_buffer)(
                self.cmd_buf,
                self.staging.buffer,
                self.vram_a.buffer,
                1,
                &copy_in,
            );
            self.cmd_barrier(
                VK_PIPELINE_STAGE_TRANSFER_BIT,
                VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                VK_ACCESS_TRANSFER_WRITE_BIT,
                VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT,
            );

            let kp = self.pipelines[KernelSlot::MerkleLayerPoseidon2.index()];
            (self.fns.cmd_bind_pipeline)(self.cmd_buf, VK_PIPELINE_BIND_POINT_COMPUTE, kp.pipeline);
            self.dispatch_merkle_layer_cmd(
                kp.pipeline_layout,
                self.ds_2buf_ab,
                pk_seed,
                layer,
                start_parent_idx,
                parents32,
            );

            let copy_out = VkBufferCopy {
                src_offset: 0,
                dst_offset: 0,
                size: out_bytes,
            };
            self.cmd_barrier(
                VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                VK_PIPELINE_STAGE_TRANSFER_BIT,
                VK_ACCESS_SHADER_WRITE_BIT,
                VK_ACCESS_TRANSFER_READ_BIT,
            );
            (self.fns.cmd_copy_buffer)(
                self.cmd_buf,
                self.vram_b.buffer,
                self.staging.buffer,
                1,
                &copy_out,
            );
            self.cmd_scrub_vram(&[
                (self.vram_a.buffer, in_bytes),
                (self.vram_b.buffer, out_bytes),
            ]);
            self.cmd_barrier(
                VK_PIPELINE_STAGE_TRANSFER_BIT,
                VK_PIPELINE_STAGE_HOST_BIT,
                VK_ACCESS_TRANSFER_WRITE_BIT,
                VK_ACCESS_HOST_READ_BIT,
            );
            self.submit_and_wait()?;

            let flat_out = core::slice::from_raw_parts_mut(
                out_parents.as_mut_ptr().cast::<u64>(),
                num_parents * 4,
            );
            self.read_staging_u64s(0, flat_out);
        }
        Ok(())
    }

    pub(crate) fn exec_merkle_full_tree(
        &mut self,
        leaves: &[[u64; 4]],
        pk_seed: &[u64; 4],
        base_layer: u32,
    ) -> Result<[u64; 4], VulkanError> {
        self.run_job(|engine| engine.job_merkle_full_tree(leaves, pk_seed, base_layer))
    }

    fn job_merkle_full_tree(
        &mut self,
        leaves: &[[u64; 4]],
        pk_seed: &[u64; 4],
        base_layer: u32,
    ) -> Result<[u64; 4], VulkanError> {
        unsafe {
            self.ensure_ready()?;
        }
        let num_leaves = leaves.len();
        if !num_leaves.is_power_of_two() {
            return Err(crate::AccelError::LengthOverflow.into());
        }
        let (leaves32, leaf_bytes) = self.kernel_extent(num_leaves, 4 * WORD_BYTES)?;
        if num_leaves == 1 {
            return Ok([
                gl_reduce_u64(leaves[0][0]),
                gl_reduce_u64(leaves[0][1]),
                gl_reduce_u64(leaves[0][2]),
                gl_reduce_u64(leaves[0][3]),
            ]);
        }
        let height = num_leaves.trailing_zeros();
        // Level `lvl` is tweaked with `base_layer + lvl`: a wrapped sum would hash the top of
        // the tree under another layer's domain.
        if base_layer.checked_add(height - 1).is_none() {
            return Err(length_overflow());
        }
        let half_bytes = leaf_bytes / 2;

        unsafe {
            self.reserve_job_staging(leaf_bytes)?;
            self.ensure_vram_buffers(leaf_bytes, half_bytes, 0)?;
            self.kernel_buffers_fit(leaf_bytes, half_bytes, 0)?;

            let flat_in =
                core::slice::from_raw_parts(leaves.as_ptr().cast::<u64>(), num_leaves * 4);
            self.write_staging_u64s(0, flat_in);

            self.begin_cmd()?;
            let copy_in = VkBufferCopy {
                src_offset: 0,
                dst_offset: 0,
                size: leaf_bytes,
            };
            (self.fns.cmd_copy_buffer)(
                self.cmd_buf,
                self.staging.buffer,
                self.vram_a.buffer,
                1,
                &copy_in,
            );
            self.cmd_barrier(
                VK_PIPELINE_STAGE_TRANSFER_BIT,
                VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                VK_ACCESS_TRANSFER_WRITE_BIT,
                VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT,
            );

            let kp = self.pipelines[KernelSlot::MerkleLayerPoseidon2.index()];
            (self.fns.cmd_bind_pipeline)(self.cmd_buf, VK_PIPELINE_BIND_POINT_COMPUTE, kp.pipeline);

            for lvl in 0..height {
                if lvl > 0 {
                    self.cmd_barrier(
                        VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                        VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                        VK_ACCESS_SHADER_WRITE_BIT,
                        VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT,
                    );
                }
                let ds = if lvl % 2 == 0 {
                    self.ds_2buf_ab
                } else {
                    self.ds_2buf_ba
                };
                let cur_parents = leaves32 >> (lvl + 1);
                self.dispatch_merkle_layer_cmd(
                    kp.pipeline_layout,
                    ds,
                    pk_seed,
                    base_layer + lvl,
                    0,
                    cur_parents,
                );
            }

            let root_buf = if (height - 1).is_multiple_of(2) {
                self.vram_b.buffer
            } else {
                self.vram_a.buffer
            };
            let copy_root = VkBufferCopy {
                src_offset: 0,
                dst_offset: 0,
                size: 32,
            };
            self.cmd_barrier(
                VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                VK_PIPELINE_STAGE_TRANSFER_BIT,
                VK_ACCESS_SHADER_WRITE_BIT,
                VK_ACCESS_TRANSFER_READ_BIT,
            );
            (self.fns.cmd_copy_buffer)(self.cmd_buf, root_buf, self.staging.buffer, 1, &copy_root);
            self.cmd_scrub_vram(&[
                (self.vram_a.buffer, leaf_bytes),
                (self.vram_b.buffer, half_bytes),
            ]);
            self.cmd_barrier(
                VK_PIPELINE_STAGE_TRANSFER_BIT,
                VK_PIPELINE_STAGE_HOST_BIT,
                VK_ACCESS_TRANSFER_WRITE_BIT,
                VK_ACCESS_HOST_READ_BIT,
            );
            self.submit_and_wait()?;

            let mut root = [0u64; 4];
            self.read_staging_u64s(0, &mut root);
            Ok(root)
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn exec_merkle_layer_mode(
        &mut self,
        children: &[[u64; 4]],
        s_words: &[u64; 4],
        layer: u32,
        level: u32,
        domain_tag: u64,
        tree_idx: u64,
        mode: u32,
        start_parent_idx: u64,
        out_parents: &mut [[u64; 4]],
    ) -> Result<(), VulkanError> {
        self.run_job(|engine| {
            engine.job_merkle_layer_mode(
                children,
                s_words,
                layer,
                level,
                domain_tag,
                tree_idx,
                mode,
                start_parent_idx,
                out_parents,
            )
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn job_merkle_layer_mode(
        &mut self,
        children: &[[u64; 4]],
        s_words: &[u64; 4],
        layer: u32,
        level: u32,
        domain_tag: u64,
        tree_idx: u64,
        mode: u32,
        start_parent_idx: u64,
        out_parents: &mut [[u64; 4]],
    ) -> Result<(), VulkanError> {
        unsafe {
            self.ensure_ready()?;
        }
        let num_parents = out_parents.len();
        if num_parents.checked_mul(2) != Some(children.len()) {
            return Err(crate::AccelError::LengthOverflow.into());
        }
        if mode == 1 && (layer > 0xFFFE || level > 0xFFFF) {
            return Err(crate::AccelError::LengthOverflow.into());
        }
        let (_, in_bytes) = self.kernel_extent(children.len(), 4 * WORD_BYTES)?;
        let (parents32, out_bytes) = self.kernel_extent(num_parents, 4 * WORD_BYTES)?;
        let max_parent_idx = if num_parents == 0 {
            start_parent_idx
        } else {
            start_parent_idx
                .checked_add((num_parents - 1) as u64)
                .ok_or(VulkanError::Accel(crate::AccelError::LengthOverflow))?
        };
        if max_parent_idx > u32::MAX as u64 {
            return Err(VulkanError::Accel(crate::AccelError::LengthOverflow));
        }
        if num_parents == 0 {
            return Ok(());
        }

        unsafe {
            self.reserve_job_staging(in_bytes)?;
            self.ensure_vram_buffers(in_bytes, out_bytes, 0)?;
            self.kernel_buffers_fit(in_bytes, out_bytes, 0)?;

            let flat_in =
                core::slice::from_raw_parts(children.as_ptr().cast::<u64>(), children.len() * 4);
            self.write_staging_u64s(0, flat_in);

            self.begin_cmd()?;
            let copy_in = VkBufferCopy {
                src_offset: 0,
                dst_offset: 0,
                size: in_bytes,
            };
            (self.fns.cmd_copy_buffer)(
                self.cmd_buf,
                self.staging.buffer,
                self.vram_a.buffer,
                1,
                &copy_in,
            );
            self.cmd_barrier(
                VK_PIPELINE_STAGE_TRANSFER_BIT,
                VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                VK_ACCESS_TRANSFER_WRITE_BIT,
                VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT,
            );

            let kp = self.pipelines[KernelSlot::MerkleLayerPoseidon2.index()];
            (self.fns.cmd_bind_pipeline)(self.cmd_buf, VK_PIPELINE_BIND_POINT_COMPUTE, kp.pipeline);
            self.dispatch_merkle_layer_cmd_ext(
                kp.pipeline_layout,
                self.ds_2buf_ab,
                s_words,
                layer,
                level,
                domain_tag,
                tree_idx,
                mode,
                start_parent_idx,
                0,
                0,
                parents32,
            );

            let copy_out = VkBufferCopy {
                src_offset: 0,
                dst_offset: 0,
                size: out_bytes,
            };
            self.cmd_barrier(
                VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                VK_PIPELINE_STAGE_TRANSFER_BIT,
                VK_ACCESS_SHADER_WRITE_BIT,
                VK_ACCESS_TRANSFER_READ_BIT,
            );
            (self.fns.cmd_copy_buffer)(
                self.cmd_buf,
                self.vram_b.buffer,
                self.staging.buffer,
                1,
                &copy_out,
            );
            self.cmd_scrub_vram(&[
                (self.vram_a.buffer, in_bytes),
                (self.vram_b.buffer, out_bytes),
            ]);
            self.cmd_barrier(
                VK_PIPELINE_STAGE_TRANSFER_BIT,
                VK_PIPELINE_STAGE_HOST_BIT,
                VK_ACCESS_TRANSFER_WRITE_BIT,
                VK_ACCESS_HOST_READ_BIT,
            );
            self.submit_and_wait()?;

            let flat_out = core::slice::from_raw_parts_mut(
                out_parents.as_mut_ptr().cast::<u64>(),
                num_parents * 4,
            );
            self.read_staging_u64s(0, flat_out);
        }
        Ok(())
    }

    pub(crate) fn exec_merkle_full_tree_2block(
        &mut self,
        leaves: &[[u64; 4]],
        domain_tag: u64,
        pk_seed: &[u64; 4],
        layer: u32,
        tree_idx: u64,
        base_level: u32,
    ) -> Result<[u64; 4], VulkanError> {
        self.run_job(|engine| {
            engine.job_merkle_full_tree_2block(
                leaves, domain_tag, pk_seed, layer, tree_idx, base_level,
            )
        })
    }

    fn job_merkle_full_tree_2block(
        &mut self,
        leaves: &[[u64; 4]],
        domain_tag: u64,
        pk_seed: &[u64; 4],
        layer: u32,
        tree_idx: u64,
        base_level: u32,
    ) -> Result<[u64; 4], VulkanError> {
        unsafe {
            self.ensure_ready()?;
        }
        let num_leaves = leaves.len();
        if !num_leaves.is_power_of_two() || layer > 0xFFFE {
            return Err(crate::AccelError::LengthOverflow.into());
        }
        let (leaves32, leaf_bytes) = self.kernel_extent(num_leaves, 4 * WORD_BYTES)?;
        if num_leaves == 1 {
            if base_level > 0xFFFF {
                return Err(length_overflow());
            }
            return Ok([
                gl_reduce_u64(leaves[0][0]),
                gl_reduce_u64(leaves[0][1]),
                gl_reduce_u64(leaves[0][2]),
                gl_reduce_u64(leaves[0][3]),
            ]);
        }
        let height = num_leaves.trailing_zeros();
        let Some(max_lvl) = base_level.checked_add(height - 1) else {
            return Err(length_overflow());
        };
        if max_lvl > 0xFFFF {
            return Err(length_overflow());
        }
        let half_bytes = leaf_bytes / 2;

        unsafe {
            self.reserve_job_staging(leaf_bytes)?;
            self.ensure_vram_buffers(leaf_bytes, half_bytes, 0)?;
            self.kernel_buffers_fit(leaf_bytes, half_bytes, 0)?;

            let flat_in =
                core::slice::from_raw_parts(leaves.as_ptr().cast::<u64>(), num_leaves * 4);
            self.write_staging_u64s(0, flat_in);

            self.begin_cmd()?;
            let copy_in = VkBufferCopy {
                src_offset: 0,
                dst_offset: 0,
                size: leaf_bytes,
            };
            (self.fns.cmd_copy_buffer)(
                self.cmd_buf,
                self.staging.buffer,
                self.vram_a.buffer,
                1,
                &copy_in,
            );
            self.cmd_barrier(
                VK_PIPELINE_STAGE_TRANSFER_BIT,
                VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                VK_ACCESS_TRANSFER_WRITE_BIT,
                VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT,
            );

            let kp = self.pipelines[KernelSlot::MerkleLayerPoseidon2.index()];
            (self.fns.cmd_bind_pipeline)(self.cmd_buf, VK_PIPELINE_BIND_POINT_COMPUTE, kp.pipeline);

            for lvl in 0..height {
                if lvl > 0 {
                    self.cmd_barrier(
                        VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                        VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                        VK_ACCESS_SHADER_WRITE_BIT,
                        VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT,
                    );
                }
                let ds = if lvl % 2 == 0 {
                    self.ds_2buf_ab
                } else {
                    self.ds_2buf_ba
                };
                let cur_parents = leaves32 >> (lvl + 1);
                self.dispatch_merkle_layer_cmd_ext(
                    kp.pipeline_layout,
                    ds,
                    pk_seed,
                    layer,
                    base_level + lvl,
                    domain_tag,
                    tree_idx,
                    1,
                    0,
                    0,
                    0,
                    cur_parents,
                );
            }

            let root_buf = if (height - 1).is_multiple_of(2) {
                self.vram_b.buffer
            } else {
                self.vram_a.buffer
            };
            let copy_root = VkBufferCopy {
                src_offset: 0,
                dst_offset: 0,
                size: 32,
            };
            self.cmd_barrier(
                VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                VK_PIPELINE_STAGE_TRANSFER_BIT,
                VK_ACCESS_SHADER_WRITE_BIT,
                VK_ACCESS_TRANSFER_READ_BIT,
            );
            (self.fns.cmd_copy_buffer)(self.cmd_buf, root_buf, self.staging.buffer, 1, &copy_root);
            self.cmd_scrub_vram(&[
                (self.vram_a.buffer, leaf_bytes),
                (self.vram_b.buffer, half_bytes),
            ]);
            self.cmd_barrier(
                VK_PIPELINE_STAGE_TRANSFER_BIT,
                VK_PIPELINE_STAGE_HOST_BIT,
                VK_ACCESS_TRANSFER_WRITE_BIT,
                VK_ACCESS_HOST_READ_BIT,
            );
            self.submit_and_wait()?;

            let mut root = [0u64; 4];
            self.read_staging_u64s(0, &mut root);
            Ok(root)
        }
    }

    /// Build a complete 1-indexed binary heap Canopy Merkle tree (`out_nodes.len() == 2 * leaves.len()`)
    /// in `vram_a` within ONE `VkCommandBuffer` submission (`mode == 2`: Poseidon2 WHIR Canopy Jive;
    /// `mode == 1`: 2-block Poseidon2 node sponge).
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn exec_canopy_tree_poseidon2(
        &mut self,
        leaves: &[[u64; 4]],
        s_words: &[u64; 4],
        layer: u32,
        domain_tag: u64,
        tree_idx: u64,
        mode: u32,
        out_nodes: &mut [[u64; 4]],
    ) -> Result<[u64; 4], VulkanError> {
        self.run_job(|engine| {
            engine.job_canopy_tree_poseidon2(
                leaves, s_words, layer, domain_tag, tree_idx, mode, out_nodes,
            )
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn job_canopy_tree_poseidon2(
        &mut self,
        leaves: &[[u64; 4]],
        s_words: &[u64; 4],
        layer: u32,
        domain_tag: u64,
        tree_idx: u64,
        mode: u32,
        out_nodes: &mut [[u64; 4]],
    ) -> Result<[u64; 4], VulkanError> {
        unsafe {
            self.ensure_ready()?;
        }
        let num_leaves = leaves.len();
        if !num_leaves.is_power_of_two() || num_leaves == 0 {
            return Err(crate::AccelError::LengthOverflow.into());
        }
        let total_nodes = num_leaves
            .checked_mul(2)
            .ok_or(crate::AccelError::LengthOverflow)?;
        if out_nodes.len() != total_nodes {
            return Err(crate::AccelError::LengthMismatch {
                what: "Canopy tree nodes",
                expected: total_nodes,
                actual: out_nodes.len(),
            }
            .into());
        }
        let log_leaves = num_leaves.trailing_zeros();
        if mode == 1 && (layer > 0xFFFE || log_leaves > 0x10000) {
            return Err(length_overflow());
        }
        let (_, total_bytes) = self.kernel_extent(total_nodes, 4 * WORD_BYTES)?;
        let (_, leaf_bytes) = self.kernel_extent(num_leaves, 4 * WORD_BYTES)?;
        if num_leaves == 1 {
            let top = [
                gl_reduce_u64(leaves[0][0]),
                gl_reduce_u64(leaves[0][1]),
                gl_reduce_u64(leaves[0][2]),
                gl_reduce_u64(leaves[0][3]),
            ];
            out_nodes[0] = [0u64; 4];
            out_nodes[1] = top;
            return Ok(top);
        }

        unsafe {
            self.reserve_job_staging(total_bytes)?;
            self.ensure_vram_buffers(total_bytes, 0, 0)?;
            self.kernel_buffers_fit(total_bytes, 0, 0)?;

            let flat_leaves =
                core::slice::from_raw_parts(leaves.as_ptr().cast::<u64>(), num_leaves * 4);
            self.write_staging_u64s(0, flat_leaves);

            self.begin_cmd()?;
            let copy_in = VkBufferCopy {
                src_offset: 0,
                dst_offset: leaf_bytes,
                size: leaf_bytes,
            };
            (self.fns.cmd_copy_buffer)(
                self.cmd_buf,
                self.staging.buffer,
                self.vram_a.buffer,
                1,
                &copy_in,
            );
            self.cmd_barrier(
                VK_PIPELINE_STAGE_TRANSFER_BIT,
                VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                VK_ACCESS_TRANSFER_WRITE_BIT,
                VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT,
            );

            let kp = self.pipelines[KernelSlot::MerkleLayerPoseidon2.index()];
            (self.fns.cmd_bind_pipeline)(self.cmd_buf, VK_PIPELINE_BIND_POINT_COMPUTE, kp.pipeline);

            for depth in (0..log_leaves).rev() {
                if depth + 1 < log_leaves {
                    self.cmd_barrier(
                        VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                        VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                        VK_ACCESS_SHADER_WRITE_BIT,
                        VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT,
                    );
                }
                let half = 1u32 << depth;
                let level = log_leaves - 1 - depth;
                let start_idx = if mode == 2 { u64::from(half) } else { 0 };
                self.dispatch_merkle_layer_cmd_ext(
                    kp.pipeline_layout,
                    self.ds_2buf_aa,
                    s_words,
                    layer,
                    level,
                    domain_tag,
                    tree_idx,
                    mode,
                    start_idx,
                    u64::from(half) * 8,
                    u64::from(half) * 4,
                    half,
                );
            }

            let copy_all = VkBufferCopy {
                src_offset: 32,
                dst_offset: 32,
                size: total_bytes - 32,
            };
            self.cmd_barrier(
                VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                VK_PIPELINE_STAGE_TRANSFER_BIT,
                VK_ACCESS_SHADER_WRITE_BIT,
                VK_ACCESS_TRANSFER_READ_BIT,
            );
            (self.fns.cmd_copy_buffer)(
                self.cmd_buf,
                self.vram_a.buffer,
                self.staging.buffer,
                1,
                &copy_all,
            );
            self.cmd_scrub_vram(&[(self.vram_a.buffer, total_bytes)]);
            self.cmd_barrier(
                VK_PIPELINE_STAGE_TRANSFER_BIT,
                VK_PIPELINE_STAGE_HOST_BIT,
                VK_ACCESS_TRANSFER_WRITE_BIT,
                VK_ACCESS_HOST_READ_BIT,
            );
            self.submit_and_wait()?;

            let flat_out = core::slice::from_raw_parts_mut(
                out_nodes[1..].as_mut_ptr().cast::<u64>(),
                (total_nodes - 1) * 4,
            );
            self.read_staging_u64s(32, flat_out);
            out_nodes[0] = [0u64; 4];
            Ok(out_nodes[1])
        }
    }

    pub(crate) fn exec_bdoz_gf2_128_dot(
        &mut self,
        shares: &[(u128, u128)],
        weights: &[(u128, u128)],
    ) -> Result<(u128, u128), VulkanError> {
        self.run_job(|engine| engine.job_bdoz_gf2_128_dot(shares, weights))
    }

    fn job_bdoz_gf2_128_dot(
        &mut self,
        shares: &[(u128, u128)],
        weights: &[(u128, u128)],
    ) -> Result<(u128, u128), VulkanError> {
        unsafe {
            self.ensure_ready()?;
        }
        let n = shares.len();
        if weights.len() != n {
            return Err(crate::AccelError::LengthOverflow.into());
        }
        let (n32, vec_bytes) = self.kernel_extent(n, 4 * WORD_BYTES)?;
        if n == 0 {
            return Ok((0, 0));
        }
        let staging_bytes = cmul(vec_bytes, 2)?;
        // Mode 0 strides each of `num_groups * 256` invocations over the whole input and
        // writes one partial per group; mode 1 folds at most 1024 partials in one group.
        let num_groups = n32.div_ceil(256).min(1024).min(self.max_wg_x);
        let partials_bytes = cmul(u64::from(num_groups), 4 * WORD_BYTES)?;

        unsafe {
            self.reserve_job_staging(staging_bytes)?;
            self.ensure_vram_buffers(vec_bytes, vec_bytes, partials_bytes)?;
            self.kernel_buffers_fit(vec_bytes, vec_bytes, partials_bytes)?;

            // Pack `(s0, s1)` and `(w0, w1)` deterministically as `[lo64, hi64, lo64, hi64]`.
            // Mapped allocation need not be initialized: raw writes avoid constructing
            // references to indeterminate u64 values before every input word is stored.
            let dst_u64 = self.staging.mapped.cast::<u64>();
            for (i, &(s0, s1)) in shares.iter().enumerate() {
                let b = i * 4;
                dst_u64.add(b).write(s0 as u64);
                dst_u64.add(b + 1).write((s0 >> 64) as u64);
                dst_u64.add(b + 2).write(s1 as u64);
                dst_u64.add(b + 3).write((s1 >> 64) as u64);
            }
            let w_off = n * 4;
            for (i, &(w0, w1)) in weights.iter().enumerate() {
                let b = w_off + i * 4;
                dst_u64.add(b).write(w0 as u64);
                dst_u64.add(b + 1).write((w0 >> 64) as u64);
                dst_u64.add(b + 2).write(w1 as u64);
                dst_u64.add(b + 3).write((w1 >> 64) as u64);
            }

            self.begin_cmd()?;
            let copy_s = VkBufferCopy {
                src_offset: 0,
                dst_offset: 0,
                size: vec_bytes,
            };
            let copy_w = VkBufferCopy {
                src_offset: vec_bytes,
                dst_offset: 0,
                size: vec_bytes,
            };
            (self.fns.cmd_copy_buffer)(
                self.cmd_buf,
                self.staging.buffer,
                self.vram_a.buffer,
                1,
                &copy_s,
            );
            (self.fns.cmd_copy_buffer)(
                self.cmd_buf,
                self.staging.buffer,
                self.vram_b.buffer,
                1,
                &copy_w,
            );
            self.cmd_barrier(
                VK_PIPELINE_STAGE_TRANSFER_BIT,
                VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                VK_ACCESS_TRANSFER_WRITE_BIT,
                VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT,
            );

            let kp = self.pipelines[KernelSlot::BdozGf2128BatchDot.index()];
            (self.fns.cmd_bind_pipeline)(self.cmd_buf, VK_PIPELINE_BIND_POINT_COMPUTE, kp.pipeline);
            (self.fns.cmd_bind_descriptor_sets)(
                self.cmd_buf,
                VK_PIPELINE_BIND_POINT_COMPUTE,
                kp.pipeline_layout,
                0,
                1,
                &self.ds_3buf_abc,
                0,
                null(),
            );

            let pc0 = BdozDotPushConsts {
                num_elements: n32,
                num_groups,
                mode: 0,
                _pad: 0,
            };
            (self.fns.cmd_push_constants)(
                self.cmd_buf,
                kp.pipeline_layout,
                VK_SHADER_STAGE_COMPUTE_BIT,
                0,
                size_of::<BdozDotPushConsts>() as u32,
                (&pc0 as *const BdozDotPushConsts).cast::<c_void>(),
            );
            (self.fns.cmd_dispatch)(self.cmd_buf, num_groups, 1, 1);

            if num_groups > 1 {
                self.cmd_barrier(
                    VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                    VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                    VK_ACCESS_SHADER_WRITE_BIT,
                    VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT,
                );
                let pc1 = BdozDotPushConsts {
                    num_elements: n32,
                    num_groups,
                    mode: 1,
                    _pad: 0,
                };
                (self.fns.cmd_push_constants)(
                    self.cmd_buf,
                    kp.pipeline_layout,
                    VK_SHADER_STAGE_COMPUTE_BIT,
                    0,
                    size_of::<BdozDotPushConsts>() as u32,
                    (&pc1 as *const BdozDotPushConsts).cast::<c_void>(),
                );
                (self.fns.cmd_dispatch)(self.cmd_buf, 1, 1, 1);
            }

            let copy_out = VkBufferCopy {
                src_offset: 0,
                dst_offset: 0,
                size: 32,
            };
            self.cmd_barrier(
                VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                VK_PIPELINE_STAGE_TRANSFER_BIT,
                VK_ACCESS_SHADER_WRITE_BIT,
                VK_ACCESS_TRANSFER_READ_BIT,
            );
            (self.fns.cmd_copy_buffer)(
                self.cmd_buf,
                self.vram_c.buffer,
                self.staging.buffer,
                1,
                &copy_out,
            );
            self.cmd_scrub_vram(&[
                (self.vram_a.buffer, vec_bytes),
                (self.vram_b.buffer, vec_bytes),
                (self.vram_c.buffer, partials_bytes),
            ]);
            self.cmd_barrier(
                VK_PIPELINE_STAGE_TRANSFER_BIT,
                VK_PIPELINE_STAGE_HOST_BIT,
                VK_ACCESS_TRANSFER_WRITE_BIT,
                VK_ACCESS_HOST_READ_BIT,
            );
            self.submit_and_wait()?;

            let mut res = [0u64; 4];
            self.read_staging_u64s(0, &mut res);
            let lane0 = (res[0] as u128) | ((res[1] as u128) << 64);
            let lane1 = (res[2] as u128) | ((res[3] as u128) << 64);
            Ok((lane0, lane1))
        }
    }

    unsafe fn record_fused_dispatch(
        &self,
        slot: KernelSlot,
        constants: &[u32],
        groups: u32,
        base_word: usize,
        base_scale: u32,
    ) {
        if groups == 0 {
            return;
        }
        unsafe {
            let kp = self.pipelines[slot.index()];
            (self.fns.cmd_bind_pipeline)(self.cmd_buf, VK_PIPELINE_BIND_POINT_COMPUTE, kp.pipeline);
            (self.fns.cmd_bind_descriptor_sets)(
                self.cmd_buf,
                VK_PIPELINE_BIND_POINT_COMPUTE,
                kp.pipeline_layout,
                0,
                1,
                &self.ds_3buf_abc,
                0,
                null(),
            );
            let mut pc = constants.to_vec();
            let mut done = 0u32;
            while done < groups {
                let chunk = (groups - done).min(self.max_wg_x);
                pc[base_word] = done * base_scale;
                (self.fns.cmd_push_constants)(
                    self.cmd_buf,
                    kp.pipeline_layout,
                    VK_SHADER_STAGE_COMPUTE_BIT,
                    0,
                    (pc.len() * 4) as u32,
                    pc.as_ptr().cast(),
                );
                (self.fns.cmd_dispatch)(self.cmd_buf, chunk, 1, 1);
                done += chunk;
            }
        }
    }

    /// Execute a multi-kernel VRAM-resident pipeline (e.g. `coset_lde -> canopy`) in a single
    /// Vulkan command buffer submission with zero intermediate PCIe round-trips.
    pub(crate) fn exec_fp5_fused(
        &mut self,
        vram_needs_bytes: [u64; 3],
        uploads: &[&[u64]],
        ops: &[crate::vulkan::FusedOp],
        downloads: &mut [(usize, u64, &mut [u64])],
    ) -> Result<(), VulkanError> {
        use crate::AccelError;
        use crate::vulkan::FusedOp;

        if vram_needs_bytes.iter().any(|&n| (n & 7) != 0) {
            return Err(AccelError::LengthOverflow.into());
        }
        let needs = vram_needs_bytes.map(|n| n.max(8));
        for &n in &needs {
            self.check_storage_bytes(n as usize, 1)?;
        }

        let mut upload_bytes = 0u64;
        for u in uploads {
            upload_bytes = upload_bytes
                .checked_add(core::mem::size_of_val(*u) as u64)
                .ok_or(AccelError::LengthOverflow)?;
        }
        let mut download_bytes = 0u64;
        for (buf, off, dst) in downloads.iter() {
            if *buf >= 3 {
                return Err(AccelError::LengthOverflow.into());
            }
            let len = core::mem::size_of_val(*dst) as u64;
            let end = off.checked_add(len).ok_or(AccelError::LengthOverflow)?;
            if end > needs[*buf] {
                return Err(AccelError::LengthOverflow.into());
            }
            download_bytes = download_bytes
                .checked_add(len)
                .ok_or(AccelError::LengthOverflow)?;
        }

        for op in ops {
            match op {
                FusedOp::Upload {
                    staging_off,
                    dst_buf,
                    dst_off,
                    len_bytes,
                } => {
                    if *dst_buf >= 3 {
                        return Err(AccelError::LengthOverflow.into());
                    }
                    let s_end = staging_off
                        .checked_add(*len_bytes)
                        .ok_or(AccelError::LengthOverflow)?;
                    let d_end = dst_off
                        .checked_add(*len_bytes)
                        .ok_or(AccelError::LengthOverflow)?;
                    if s_end > upload_bytes || d_end > needs[*dst_buf] {
                        return Err(AccelError::LengthOverflow.into());
                    }
                }
                FusedOp::VramCopy {
                    src_buf,
                    src_off,
                    dst_buf,
                    dst_off,
                    len_bytes,
                } => {
                    if *src_buf >= 3 || *dst_buf >= 3 {
                        return Err(AccelError::LengthOverflow.into());
                    }
                    let s_end = src_off
                        .checked_add(*len_bytes)
                        .ok_or(AccelError::LengthOverflow)?;
                    let d_end = dst_off
                        .checked_add(*len_bytes)
                        .ok_or(AccelError::LengthOverflow)?;
                    if s_end > needs[*src_buf] || d_end > needs[*dst_buf] {
                        return Err(AccelError::LengthOverflow.into());
                    }
                    if *src_buf == *dst_buf && src_off.abs_diff(*dst_off) < *len_bytes {
                        return Err(AccelError::LengthOverflow.into());
                    }
                }
                FusedOp::VramZero {
                    dst_buf,
                    dst_off,
                    len_bytes,
                } => {
                    if *dst_buf >= 3 || (*dst_off & 3) != 0 || (*len_bytes & 3) != 0 {
                        return Err(AccelError::LengthOverflow.into());
                    }
                    let d_end = dst_off
                        .checked_add(*len_bytes)
                        .ok_or(AccelError::LengthOverflow)?;
                    if d_end > needs[*dst_buf] {
                        return Err(AccelError::LengthOverflow.into());
                    }
                }
                FusedOp::Dispatch {
                    constants,
                    base_word,
                    ..
                } => {
                    if *base_word >= constants.len() || constants.len() > 32 {
                        return Err(AccelError::LengthOverflow.into());
                    }
                }
                FusedOp::CanonicalNtt { size, .. } => {
                    if *size == 0
                        || !size.is_power_of_two()
                        || u64::from(*size).saturating_mul(8) > needs[0]
                    {
                        return Err(AccelError::LengthOverflow.into());
                    }
                }
            }
        }

        self.run_job(|engine| {
            #[derive(Clone, Copy, PartialEq, Eq)]
            enum Prev {
                None,
                Transfer,
                Compute,
            }
            unsafe {
                engine.ensure_vram_buffers(needs[0], needs[1], needs[2])?;
                engine.reserve_job_staging(upload_bytes.max(download_bytes).max(8))?;
                let mut off = 0usize;
                for u in uploads {
                    if !u.is_empty() {
                        engine.write_staging_u64s(off, u);
                        off += core::mem::size_of_val(*u);
                    }
                }
                let buffers = [
                    engine.vram_a.buffer,
                    engine.vram_b.buffer,
                    engine.vram_c.buffer,
                ];
                engine.begin_cmd()?;
                let mut prev = Prev::None;
                for op in ops {
                    match op {
                        FusedOp::Upload {
                            staging_off,
                            dst_buf,
                            dst_off,
                            len_bytes,
                        } => {
                            if *len_bytes == 0 {
                                continue;
                            }
                            match prev {
                                Prev::None => {}
                                Prev::Transfer => engine.cmd_barrier(
                                    VK_PIPELINE_STAGE_TRANSFER_BIT,
                                    VK_PIPELINE_STAGE_TRANSFER_BIT,
                                    VK_ACCESS_TRANSFER_READ_BIT | VK_ACCESS_TRANSFER_WRITE_BIT,
                                    VK_ACCESS_TRANSFER_READ_BIT | VK_ACCESS_TRANSFER_WRITE_BIT,
                                ),
                                Prev::Compute => engine.cmd_barrier(
                                    VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                                    VK_PIPELINE_STAGE_TRANSFER_BIT,
                                    VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT,
                                    VK_ACCESS_TRANSFER_READ_BIT | VK_ACCESS_TRANSFER_WRITE_BIT,
                                ),
                            }
                            let copy = VkBufferCopy {
                                src_offset: *staging_off,
                                dst_offset: *dst_off,
                                size: *len_bytes,
                            };
                            (engine.fns.cmd_copy_buffer)(
                                engine.cmd_buf,
                                engine.staging.buffer,
                                buffers[*dst_buf],
                                1,
                                &copy,
                            );
                            prev = Prev::Transfer;
                        }
                        FusedOp::VramCopy {
                            src_buf,
                            src_off,
                            dst_buf,
                            dst_off,
                            len_bytes,
                        } => {
                            if *len_bytes == 0 {
                                continue;
                            }
                            match prev {
                                Prev::None => {}
                                Prev::Transfer => engine.cmd_barrier(
                                    VK_PIPELINE_STAGE_TRANSFER_BIT,
                                    VK_PIPELINE_STAGE_TRANSFER_BIT,
                                    VK_ACCESS_TRANSFER_READ_BIT | VK_ACCESS_TRANSFER_WRITE_BIT,
                                    VK_ACCESS_TRANSFER_READ_BIT | VK_ACCESS_TRANSFER_WRITE_BIT,
                                ),
                                Prev::Compute => engine.cmd_barrier(
                                    VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                                    VK_PIPELINE_STAGE_TRANSFER_BIT,
                                    VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT,
                                    VK_ACCESS_TRANSFER_READ_BIT | VK_ACCESS_TRANSFER_WRITE_BIT,
                                ),
                            }
                            let copy = VkBufferCopy {
                                src_offset: *src_off,
                                dst_offset: *dst_off,
                                size: *len_bytes,
                            };
                            (engine.fns.cmd_copy_buffer)(
                                engine.cmd_buf,
                                buffers[*src_buf],
                                buffers[*dst_buf],
                                1,
                                &copy,
                            );
                            prev = Prev::Transfer;
                        }
                        FusedOp::VramZero {
                            dst_buf,
                            dst_off,
                            len_bytes,
                        } => {
                            if *len_bytes == 0 {
                                continue;
                            }
                            match prev {
                                Prev::None => {}
                                Prev::Transfer => engine.cmd_barrier(
                                    VK_PIPELINE_STAGE_TRANSFER_BIT,
                                    VK_PIPELINE_STAGE_TRANSFER_BIT,
                                    VK_ACCESS_TRANSFER_READ_BIT | VK_ACCESS_TRANSFER_WRITE_BIT,
                                    VK_ACCESS_TRANSFER_WRITE_BIT,
                                ),
                                Prev::Compute => engine.cmd_barrier(
                                    VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                                    VK_PIPELINE_STAGE_TRANSFER_BIT,
                                    VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT,
                                    VK_ACCESS_TRANSFER_WRITE_BIT,
                                ),
                            }
                            (engine.fns.cmd_fill_buffer)(
                                engine.cmd_buf,
                                buffers[*dst_buf],
                                *dst_off,
                                *len_bytes,
                                0,
                            );
                            prev = Prev::Transfer;
                        }
                        FusedOp::Dispatch {
                            slot,
                            constants,
                            groups,
                            base_word,
                            base_scale,
                        } => {
                            match prev {
                                Prev::None => {}
                                Prev::Transfer => engine.cmd_barrier(
                                    VK_PIPELINE_STAGE_TRANSFER_BIT,
                                    VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                                    VK_ACCESS_TRANSFER_WRITE_BIT,
                                    VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT,
                                ),
                                Prev::Compute => engine.cmd_barrier(
                                    VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                                    VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                                    VK_ACCESS_SHADER_WRITE_BIT,
                                    VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT,
                                ),
                            }
                            engine.record_fused_dispatch(
                                *slot,
                                constants,
                                *groups,
                                *base_word,
                                *base_scale,
                            );
                            prev = Prev::Compute;
                        }
                        FusedOp::CanonicalNtt { size, inverse } => {
                            match prev {
                                Prev::None => {}
                                Prev::Transfer => engine.cmd_barrier(
                                    VK_PIPELINE_STAGE_TRANSFER_BIT,
                                    VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                                    VK_ACCESS_TRANSFER_WRITE_BIT,
                                    VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT,
                                ),
                                Prev::Compute => engine.cmd_barrier(
                                    VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                                    VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                                    VK_ACCESS_SHADER_WRITE_BIT,
                                    VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT,
                                ),
                            }
                            engine.record_canonical_ntt(*size, *inverse)?;
                            prev = Prev::Compute;
                        }
                    }
                }
                // Wait for all compute writes AND earlier staging upload reads before copying
                // results back into the shared staging buffer.
                engine.cmd_barrier(
                    VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT | VK_PIPELINE_STAGE_TRANSFER_BIT,
                    VK_PIPELINE_STAGE_TRANSFER_BIT,
                    VK_ACCESS_SHADER_READ_BIT
                        | VK_ACCESS_SHADER_WRITE_BIT
                        | VK_ACCESS_TRANSFER_READ_BIT
                        | VK_ACCESS_TRANSFER_WRITE_BIT,
                    VK_ACCESS_TRANSFER_READ_BIT | VK_ACCESS_TRANSFER_WRITE_BIT,
                );
                let mut dl_off = 0u64;
                for (buf, vram_off, dst) in downloads.iter() {
                    let len = core::mem::size_of_val(*dst) as u64;
                    if len != 0 {
                        let copy = VkBufferCopy {
                            src_offset: *vram_off,
                            dst_offset: dl_off,
                            size: len,
                        };
                        (engine.fns.cmd_copy_buffer)(
                            engine.cmd_buf,
                            buffers[*buf],
                            engine.staging.buffer,
                            1,
                            &copy,
                        );
                        dl_off += len;
                    }
                }
                engine.cmd_scrub_vram(&[
                    (buffers[0], needs[0]),
                    (buffers[1], needs[1]),
                    (buffers[2], needs[2]),
                ]);
                engine.cmd_barrier(
                    VK_PIPELINE_STAGE_TRANSFER_BIT,
                    VK_PIPELINE_STAGE_HOST_BIT,
                    VK_ACCESS_TRANSFER_WRITE_BIT,
                    VK_ACCESS_HOST_READ_BIT,
                );
                engine.submit_and_wait()?;
                let mut dl_off = 0usize;
                for (_, _, dst) in downloads.iter_mut() {
                    if !dst.is_empty() {
                        engine.read_staging_u64s(dl_off, dst);
                        dl_off += core::mem::size_of_val(*dst);
                    }
                }
            }
            Ok(())
        })
    }

    unsafe fn teardown_device_only(&mut self) {
        if !self.device.is_null() {
            unsafe {
                let idle_rc = self.device_wait_idle_rc();
                if idle_rc != VK_SUCCESS {
                    self.device = null_mut();
                    self.instance = null_mut();
                    self.lib_handle = null_mut();
                    self.radv_lib_handle = null_mut();
                    return;
                }
                self.exec_state = EngineExecState::Ready;
                if self.scrub_batch_vram().is_err() {
                    self.device = null_mut();
                    self.instance = null_mut();
                    self.lib_handle = null_mut();
                    self.radv_lib_handle = null_mut();
                    return;
                }
                self.scrub_staging(self.staging.capacity);
                self.staging_residue_bytes = 0;
                let mut st = core::mem::take(&mut self.staging);
                let mut va = core::mem::take(&mut self.vram_a);
                let mut vb = core::mem::take(&mut self.vram_b);
                let mut vc = core::mem::take(&mut self.vram_c);
                self.destroy_gpu_buffer(&mut st);
                self.destroy_gpu_buffer(&mut va);
                self.destroy_gpu_buffer(&mut vb);
                self.destroy_gpu_buffer(&mut vc);

                if self.fence != 0 {
                    (self.fns.destroy_fence)(self.device, self.fence, null());
                    self.fence = 0;
                }
                if self.desc_pool != 0 {
                    (self.fns.destroy_descriptor_pool)(self.device, self.desc_pool, null());
                    self.desc_pool = 0;
                }
                if self.cmd_pool != 0 {
                    (self.fns.destroy_command_pool)(self.device, self.cmd_pool, null());
                    self.cmd_pool = 0;
                    self.cmd_buf = null_mut();
                }
                for kp in &mut self.pipelines {
                    if kp.pipeline != 0 {
                        (self.fns.destroy_pipeline)(self.device, kp.pipeline, null());
                        kp.pipeline = 0;
                    }
                    if kp.pipeline_layout != 0 {
                        (self.fns.destroy_pipeline_layout)(self.device, kp.pipeline_layout, null());
                        kp.pipeline_layout = 0;
                    }
                    if kp.shader_module != 0 {
                        (self.fns.destroy_shader_module)(self.device, kp.shader_module, null());
                        kp.shader_module = 0;
                    }
                }
                for dsl in [&mut self.dsl_1buf, &mut self.dsl_2buf, &mut self.dsl_3buf] {
                    if *dsl != 0 {
                        (self.fns.destroy_descriptor_set_layout)(self.device, *dsl, null());
                        *dsl = 0;
                    }
                }
                (self.fns.destroy_device)(self.device, null());
                self.device = null_mut();
            }
        }
    }
}

impl Drop for RawVulkanEngine {
    fn drop(&mut self) {
        unsafe {
            self.teardown_device_only();
            if !self.instance.is_null() {
                (self.destroy_instance)(self.instance, null());
                self.instance = null_mut();
            }
            if !self.radv_lib_handle.is_null() {
                let _ = dlclose(self.radv_lib_handle);
                self.radv_lib_handle = null_mut();
            }
            if !self.lib_handle.is_null() {
                let _ = dlclose(self.lib_handle);
                self.lib_handle = null_mut();
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{AcceleratorBackend, CpuReferenceBackend};

    #[test]
    fn finished_job_leaves_no_residue_in_staging_or_vram() {
        let (mut engine, _info) = match RawVulkanEngine::try_new() {
            Ok(v) => v,
            Err(VulkanError::LibraryLoadFailed | VulkanError::NoDiscreteGpuFound) => return,
            Err(other) => panic!("unexpected engine init error: {other}"),
        };

        let mut gpu_states = [[0xA5A5_5A5A_DEAD_BEEFu64; 25]; 70];
        let mut cpu_states = gpu_states;
        engine.exec_batch_keccak(&mut gpu_states).expect("keccak");
        CpuReferenceBackend.batch_keccak_f1600(&mut cpu_states);
        assert_eq!(gpu_states, cpu_states);

        let words = 70 * 25;
        let mut seen = std::vec![u64::MAX; words];
        unsafe {
            engine.read_staging_u64s(0, &mut seen);
        }
        assert!(seen.iter().all(|&w| w == 0), "staging keeps job data");

        // Read the device-local buffer back through a fresh transfer.
        seen.fill(u64::MAX);
        unsafe {
            engine.begin_cmd().expect("begin");
            let copy = VkBufferCopy {
                src_offset: 0,
                dst_offset: 0,
                size: (words * 8) as u64,
            };
            (engine.fns.cmd_copy_buffer)(
                engine.cmd_buf,
                engine.vram_a.buffer,
                engine.staging.buffer,
                1,
                &copy,
            );
            engine.cmd_barrier(
                VK_PIPELINE_STAGE_TRANSFER_BIT,
                VK_PIPELINE_STAGE_HOST_BIT,
                VK_ACCESS_TRANSFER_WRITE_BIT,
                VK_ACCESS_HOST_READ_BIT,
            );
            engine.submit_and_wait().expect("readback");
            engine.read_staging_u64s(0, &mut seen);
        }
        assert!(seen.iter().all(|&w| w == 0), "VRAM keeps job data");
    }

    #[test]
    fn transactional_vram_growth_and_quarantine_state_machine() {
        let (mut engine, _info) = match RawVulkanEngine::try_new() {
            Ok(v) => v,
            Err(VulkanError::LibraryLoadFailed | VulkanError::NoDiscreteGpuFound) => return,
            Err(other) => panic!("unexpected engine init error: {other}"),
        };

        let orig_a = engine.vram_a.buffer;
        let orig_b = engine.vram_b.buffer;
        let orig_cap_a = engine.vram_a.capacity;
        let orig_cap_b = engine.vram_b.capacity;

        // 1. Partial VRAM allocation failure: `new_a` succeeds (alloc #0), `new_b` fails (alloc #1).
        //    `ensure_vram_buffers` must destroy `new_a`, preserve `vram_a` / `vram_b` and bound
        //    descriptors untouched, and allow subsequent small dispatches to run cleanly!
        engine.fail_alloc_countdown.set(Some(1));
        let res = unsafe { engine.ensure_vram_buffers(orig_cap_a * 2, orig_cap_b * 2, 0) };
        assert!(matches!(
            res,
            Err(VulkanError::VkResult {
                op: "vkAllocateMemory",
                code: -2
            })
        ));
        assert_eq!(engine.vram_a.buffer, orig_a);
        assert_eq!(engine.vram_b.buffer, orig_b);
        assert_eq!(engine.vram_a.capacity, orig_cap_a);
        assert_eq!(engine.vram_b.capacity, orig_cap_b);

        let mut gpu_states = [[0x1234_5678_9ABC_DEF0u64; 25]; 4];
        let mut cpu_states = gpu_states;
        engine
            .exec_batch_keccak(&mut gpu_states)
            .expect("keccak after rollback");
        CpuReferenceBackend.batch_keccak_f1600(&mut cpu_states);
        assert_eq!(gpu_states, cpu_states);

        // 2. `InFlightQuarantined` recovers cleanly once `vkDeviceWaitIdle` returns `VK_SUCCESS`.
        engine.exec_state = EngineExecState::InFlightQuarantined;
        engine
            .exec_batch_keccak(&mut gpu_states)
            .expect("keccak after idle drain");
        CpuReferenceBackend.batch_keccak_f1600(&mut cpu_states);
        assert_eq!(gpu_states, cpu_states);
        assert_eq!(engine.exec_state, EngineExecState::Ready);

        // 3. `DeviceLostQuarantined` rejects every execution & resize entry point before touching
        //    staging or VRAM buffers.
        let cap_before = engine.vram_a.capacity;
        engine.exec_state = EngineExecState::DeviceLostQuarantined;
        assert!(matches!(
            engine.exec_batch_keccak(&mut gpu_states),
            Err(VulkanError::WorkspacePoisoned)
        ));
        assert!(matches!(
            unsafe { engine.ensure_vram_buffers(cap_before * 4, 0, 0) },
            Err(VulkanError::WorkspacePoisoned)
        ));
        assert_eq!(engine.vram_a.capacity, cap_before);

        // Restore `Ready` so test teardown frees the live test device cleanly.
        engine.exec_state = EngineExecState::Ready;
    }

    fn live_engine() -> Option<RawVulkanEngine> {
        match RawVulkanEngine::try_new() {
            Ok((engine, _info)) => Some(engine),
            Err(VulkanError::LibraryLoadFailed | VulkanError::NoDiscreteGpuFound) => {
                // The audit gate must not turn missing hardware into a green skip.
                assert!(
                    std::env::var_os("QSAG_REQUIRE_GPU_AUDIT").is_none(),
                    "QSAG_REQUIRE_GPU_AUDIT is set but no Vulkan GPU is available"
                );
                None
            }
            Err(other) => panic!("unexpected engine init error: {other}"),
        }
    }

    fn staging_words(engine: &RawVulkanEngine, words: usize) -> std::vec::Vec<u64> {
        let mut seen = std::vec![u64::MAX; words];
        unsafe {
            engine.read_staging_u64s(0, &mut seen);
        }
        seen
    }

    fn inject(engine: &RawVulkanEngine, point: FaultPoint, rc: i32) {
        let mut rcs = engine.injected_rcs.get();
        rcs[point as usize] = Some(rc);
        engine.injected_rcs.set(rcs);
    }

    const SECRET_WORD: u64 = 0x5EC2_E75E_C2E7_5EC2;
    const VK_ERROR_OUT_OF_HOST_MEMORY: i32 = -1;
    const VK_ERROR_DEVICE_LOST: i32 = -4;

    #[test]
    fn failed_job_wipes_staging_once_no_submission_is_live() {
        let Some(mut engine) = live_engine() else {
            return;
        };
        let words = 70 * 25;

        // Not submitted at all, submit refused, and a real submission whose fence wait is
        // reported as failed while the job is still running on the device.
        for point in [
            FaultPoint::BeginCmd,
            FaultPoint::QueueSubmit,
            FaultPoint::FenceWait,
        ] {
            let input = [[SECRET_WORD; 25]; 70];
            let mut states = input;
            inject(&engine, point, VK_ERROR_OUT_OF_HOST_MEMORY);
            let err = engine.exec_batch_keccak(&mut states);
            assert!(
                matches!(
                    err,
                    Err(VulkanError::VkResult {
                        code: VK_ERROR_OUT_OF_HOST_MEMORY,
                        ..
                    })
                ),
                "{point:?}: {err:?}"
            );
            assert_eq!(states, input, "{point:?}: failed job wrote caller memory");
            assert_eq!(engine.exec_state, EngineExecState::Ready, "{point:?}");
            assert_eq!(engine.staging_residue_bytes, 0, "{point:?}");
            // For `FenceWait` the job's copy-back lands in staging after the call returned
            // from the (skipped) wait; a wipe that did not wait for idle would lose to it.
            assert!(
                staging_words(&engine, words).iter().all(|&w| w == 0),
                "{point:?}: staging keeps the failed job's data"
            );

            let mut gpu = [[0x1234_5678_9ABC_DEF0u64; 25]; 4];
            let mut cpu = gpu;
            engine
                .exec_batch_keccak(&mut gpu)
                .expect("job after failure");
            CpuReferenceBackend.batch_keccak_f1600(&mut cpu);
            assert_eq!(gpu, cpu, "{point:?}");
        }

        // The secret-bearing BDOZ slot packs staging by hand; same guarantee.
        let shares = [(SECRET_WORD as u128, !(SECRET_WORD as u128)); 300];
        let weights = [(3u128, 5u128); 300];
        inject(
            &engine,
            FaultPoint::QueueSubmit,
            VK_ERROR_OUT_OF_HOST_MEMORY,
        );
        assert!(engine.exec_bdoz_gf2_128_dot(&shares, &weights).is_err());
        assert_eq!(engine.staging_residue_bytes, 0);
        assert!(
            staging_words(&engine, 300 * 8).iter().all(|&w| w == 0),
            "staging keeps BDOZ shares after a failed job"
        );
        assert_eq!(
            engine
                .exec_bdoz_gf2_128_dot(&shares, &weights)
                .expect("bdoz"),
            CpuReferenceBackend
                .bdoz_gf2_128_batch_dot(&shares, &weights)
                .expect("cpu bdoz")
        );
    }

    #[test]
    fn wipe_is_deferred_while_idle_is_unproven_and_the_engine_fails_closed() {
        let Some(mut engine) = live_engine() else {
            return;
        };
        let words = 70 * 25;
        let byte_len = (words * 8) as u64;
        let input = [[SECRET_WORD; 25]; 70];
        let flat_input = std::vec![SECRET_WORD; words];

        // 1. Submit fails and `vkDeviceWaitIdle` fails too: nothing proves the device is done,
        //    so the host must not touch staging yet.
        let mut states = input;
        inject(
            &engine,
            FaultPoint::QueueSubmit,
            VK_ERROR_OUT_OF_HOST_MEMORY,
        );
        inject(
            &engine,
            FaultPoint::DeviceWaitIdle,
            VK_ERROR_OUT_OF_HOST_MEMORY,
        );
        assert!(engine.exec_batch_keccak(&mut states).is_err());
        assert_eq!(engine.exec_state, EngineExecState::InFlightQuarantined);
        assert_eq!(engine.staging_residue_bytes, byte_len);
        assert_eq!(staging_words(&engine, words), flat_input);

        //    The next job first establishes idle, wipes the whole old extent, then runs in a
        //    prefix of it.
        let mut gpu = [[0x0F0F_F0F0_1234_4321u64; 25]; 4];
        let mut cpu = gpu;
        engine.exec_batch_keccak(&mut gpu).expect("job after idle");
        CpuReferenceBackend.batch_keccak_f1600(&mut cpu);
        assert_eq!(gpu, cpu);
        assert_eq!(engine.staging_residue_bytes, 0);
        assert!(staging_words(&engine, words).iter().all(|&w| w == 0));

        // 2. Device lost: no wipe, and every later job is refused before it writes anything.
        let mut states = input;
        inject(&engine, FaultPoint::QueueSubmit, VK_ERROR_DEVICE_LOST);
        assert!(matches!(
            engine.exec_batch_keccak(&mut states),
            Err(VulkanError::VkResult {
                op: "vkQueueSubmit",
                code: VK_ERROR_DEVICE_LOST
            })
        ));
        assert_eq!(engine.exec_state, EngineExecState::DeviceLostQuarantined);
        assert_eq!(engine.staging_residue_bytes, byte_len);
        assert_eq!(staging_words(&engine, words), flat_input);
        let mut other = [[7u64; 25]; 2];
        assert!(matches!(
            engine.exec_batch_keccak(&mut other),
            Err(VulkanError::WorkspacePoisoned)
        ));
        assert!(matches!(
            engine.exec_bdoz_gf2_128_dot(&[(1, 2)], &[(3, 4)]),
            Err(VulkanError::WorkspacePoisoned)
        ));
        assert_eq!(other, [[7u64; 25]; 2]);
        assert_eq!(staging_words(&engine, words), flat_input);

        // 3. Teardown that cannot establish idle detaches without wiping or freeing.
        let (device, instance, lib_handle, radv_lib_handle) = (
            engine.device,
            engine.instance,
            engine.lib_handle,
            engine.radv_lib_handle,
        );
        inject(&engine, FaultPoint::DeviceWaitIdle, VK_ERROR_DEVICE_LOST);
        unsafe {
            engine.teardown_device_only();
        }
        assert!(engine.device.is_null());
        assert_ne!(engine.staging.buffer, 0);
        assert_eq!(staging_words(&engine, words), flat_input);

        // Hand the (really idle) device back so dropping the engine wipes and frees it.
        engine.device = device;
        engine.instance = instance;
        engine.lib_handle = lib_handle;
        engine.radv_lib_handle = radv_lib_handle;
        engine.exec_state = EngineExecState::Ready;
    }

    #[test]
    fn canopy_submission_failure_preserves_all_caller_nodes() {
        let Some(mut engine) = live_engine() else {
            return;
        };
        let leaves = [[1, 2, 3, 4]; 4];
        for mode in [1, 2] {
            for point in [
                FaultPoint::BeginCmd,
                FaultPoint::QueueSubmit,
                FaultPoint::FenceWait,
            ] {
                let mut nodes = [[SECRET_WORD; 4]; 8];
                inject(&engine, point, VK_ERROR_OUT_OF_HOST_MEMORY);
                assert!(
                    engine
                        .exec_canopy_tree_poseidon2(&leaves, &[0; 4], 0, 0, 0, mode, &mut nodes,)
                        .is_err()
                );
                assert_eq!(nodes, [[SECRET_WORD; 4]; 8], "mode={mode} point={point:?}");
                assert_eq!(engine.exec_state, EngineExecState::Ready);
            }
        }
    }

    /// Every kernel job derives its extents from the slices it was handed and
    /// refuses, before touching the device, what the storage range or the layer tweak cannot
    /// hold. The storage limit is lowered here so the refusals need no large allocation.
    #[test]
    fn kernel_jobs_rederive_their_ranges_and_refuse_before_dispatch() {
        let Some(mut engine) = live_engine() else {
            return;
        };
        let real_limit = engine.max_storage_range;
        let seed = [1u64, 2, 3, 4];
        let leaves: std::vec::Vec<[u64; 4]> = (0..4u64).map(|i| [i, i + 1, i + 2, i + 3]).collect();

        // 96 bytes: one Poseidon2 state fits, two do not; twelve words fit, sixteen do not.
        engine.max_storage_range = 96;
        let submissions = engine.mutation_counters.get();
        let too_big = |res: Result<(), VulkanError>| {
            assert!(
                matches!(res, Err(VulkanError::BufferExceedsMaxStorageRange { .. })),
                "{res:?}"
            );
        };
        too_big(engine.exec_batch_keccak(&mut [[0u64; 25]; 1]));
        too_big(engine.exec_batch_poseidon2(&mut [[0u64; 12]; 2]));
        too_big(engine.exec_goldilocks_ntt_canonical(&mut [0u64; 16], false));
        too_big(engine.exec_goldilocks_ntt(&mut [0u64; 16], &[1u64; 8], false));
        too_big(engine.exec_merkle_layer(&leaves, &seed, 0, 0, &mut [[0u64; 4]; 2]));
        too_big(engine.exec_merkle_full_tree(&leaves, &seed, 0).map(|_| ()));
        too_big(
            engine
                .exec_bdoz_gf2_128_dot(&[(1, 2); 4], &[(3, 4); 4])
                .map(|_| ()),
        );
        assert_eq!(
            engine.mutation_counters.get(),
            submissions,
            "a refused job allocated or rebound a buffer"
        );
        assert_eq!(engine.exec_state, EngineExecState::Ready);
        engine.max_storage_range = real_limit;

        // Shapes the shaders assume.
        let shape = |res: Result<(), VulkanError>| {
            assert!(matches!(res, Err(VulkanError::Accel(_))), "{res:?}");
        };
        shape(engine.exec_goldilocks_ntt_canonical(&mut [], false));
        shape(engine.exec_goldilocks_ntt_canonical(&mut [0u64; 12], false));
        shape(engine.exec_goldilocks_ntt(&mut [0u64; 8], &[1u64; 3], false));
        shape(engine.exec_merkle_layer(&leaves, &seed, 0, 0, &mut [[0u64; 4]; 1]));
        shape(engine.exec_merkle_layer(
            &leaves,
            &seed,
            0,
            u64::from(u32::MAX),
            &mut [[0u64; 4]; 2],
        ));
        shape(
            engine
                .exec_merkle_full_tree(&leaves[..3], &seed, 0)
                .map(|_| ()),
        );
        shape(engine.exec_merkle_full_tree(&[], &seed, 0).map(|_| ()));
        shape(
            engine
                .exec_bdoz_gf2_128_dot(&[(1, 2); 4], &[(3, 4); 3])
                .map(|_| ()),
        );

        // A four-leaf tree uses layers `base` and `base + 1`: the last base that fits is
        // `u32::MAX - 1`, and it must agree with the CPU reference layer by layer.
        shape(
            engine
                .exec_merkle_full_tree(&leaves, &seed, u32::MAX)
                .map(|_| ()),
        );
        let base = u32::MAX - 1;
        let mut mid = [[0u64; 4]; 2];
        let mut root = [[0u64; 4]; 1];
        crate::poseidon2::merkle_layer_poseidon2_at_cpu(&leaves, &seed, base, 0, &mut mid)
            .expect("cpu layer 0");
        crate::poseidon2::merkle_layer_poseidon2_at_cpu(&mid, &seed, base + 1, 0, &mut root)
            .expect("cpu layer 1");
        assert_eq!(
            engine
                .exec_merkle_full_tree(&leaves, &seed, base)
                .expect("gpu tree"),
            root[0]
        );
        assert_eq!(engine.exec_state, EngineExecState::Ready);
    }

    /// What the driver reports for each pipeline on this device, and that it passes the gate
    /// the engine applied at construction.
    #[test]
    fn live_driver_reports_scratch_and_spill_statistics_for_every_pipeline() {
        let Ok((_engine, info)) = RawVulkanEngine::try_new() else {
            assert!(
                std::env::var_os("QSAG_REQUIRE_GPU_AUDIT").is_none(),
                "QSAG_REQUIRE_GPU_AUDIT is set but no Vulkan GPU is available"
            );
            return;
        };
        for tel in &info.pipelines {
            std::eprintln!("PIPELINE_TELEMETRY {tel:?}");
            assert_eq!(tel.audit(), Ok(()));
            assert_eq!(tel.subgroup_size, Some(32));
        }
    }

    #[test]
    fn displaced_buffers_are_wiped_before_they_are_released() {
        let Some(mut engine) = live_engine() else {
            return;
        };
        // 1. Host-mapped staging displaced by a second, larger reservation inside one job.
        let first = engine.staging.capacity.max(4096);
        let words = (first / 8) as usize;
        unsafe {
            engine.reserve_job_staging(first).expect("reserve");
            engine.write_staging_u64s(0, &std::vec![SECRET_WORD; words]);
            assert!(
                staging_words(&engine, words)
                    .iter()
                    .all(|&w| w == SECRET_WORD)
            );
            let old = engine.staging.buffer;
            engine.last_unmapped.set(None);
            engine.reserve_job_staging(first * 2 + 8).expect("grow");
            assert_ne!(engine.staging.buffer, old);
            assert_eq!(
                engine.last_unmapped.get(),
                Some((first, true)),
                "the displaced mapping still held job data when it was unmapped"
            );
            engine.settle_staging();
        }
        assert_eq!(engine.staging_residue_bytes, 0);
    }

    #[test]
    fn fused_job_leaves_no_residue_and_rejects_bad_bounds() {
        use crate::vulkan::FusedOp;

        let Some(mut engine) = live_engine() else {
            return;
        };

        // 1. Out-of-bounds, overlapping, unaligned, and oversized fused plans fail closed
        //    before mutating any buffers or touching the device.
        let muts = engine.mutation_counters.get();
        let data = [SECRET_WORD; 16];
        let mut out = [0u64; 16];
        assert!(matches!(
            engine.exec_fp5_fused(
                [128, 128, 128],
                &[&data],
                &[FusedOp::Upload {
                    staging_off: 64,
                    dst_buf: 0,
                    dst_off: 0,
                    len_bytes: 128, // exceeds upload_bytes (128)
                }],
                &mut [],
            ),
            Err(VulkanError::Accel(crate::AccelError::LengthOverflow))
        ));
        assert!(matches!(
            engine.exec_fp5_fused(
                [128, 128, 128],
                &[&data],
                &[FusedOp::VramCopy {
                    src_buf: 0,
                    src_off: 0,
                    dst_buf: 0,
                    dst_off: 32,
                    len_bytes: 64, // overlapping in-place copy
                }],
                &mut [],
            ),
            Err(VulkanError::Accel(crate::AccelError::LengthOverflow))
        ));
        assert!(matches!(
            engine.exec_fp5_fused(
                [128, 128, 128],
                &[&data],
                &[FusedOp::VramZero {
                    dst_buf: 1,
                    dst_off: 2, // not 4-byte aligned
                    len_bytes: 8,
                }],
                &mut [],
            ),
            Err(VulkanError::Accel(crate::AccelError::LengthOverflow))
        ));
        assert!(matches!(
            engine.exec_fp5_fused([engine.max_storage_range + 8, 8, 8], &[&data], &[], &mut [],),
            Err(VulkanError::BufferExceedsMaxStorageRange { .. })
        ));
        assert_eq!(engine.mutation_counters.get(), muts);

        // 2. Successful fused copy/zero pipeline leaves ZERO residue in staging and all 3 VRAM buffers.
        let ops = [
            FusedOp::Upload {
                staging_off: 0,
                dst_buf: 2,
                dst_off: 0,
                len_bytes: 128,
            },
            FusedOp::VramCopy {
                src_buf: 2,
                src_off: 0,
                dst_buf: 0,
                dst_off: 0,
                len_bytes: 128,
            },
            FusedOp::VramCopy {
                src_buf: 0,
                src_off: 0,
                dst_buf: 1,
                dst_off: 0,
                len_bytes: 128,
            },
        ];
        engine
            .exec_fp5_fused([128, 128, 128], &[&data], &ops, &mut [(1, 0, &mut out)])
            .expect("fused transfer job");
        assert_eq!(out, data);
        assert_eq!(engine.staging_residue_bytes, 0);
        assert!(staging_words(&engine, 16).iter().all(|&w| w == 0));
        for buf in [
            engine.vram_a.buffer,
            engine.vram_b.buffer,
            engine.vram_c.buffer,
        ] {
            let mut seen = [u64::MAX; 16];
            unsafe {
                engine.begin_cmd().expect("begin");
                let copy = VkBufferCopy {
                    src_offset: 0,
                    dst_offset: 0,
                    size: 128,
                };
                (engine.fns.cmd_copy_buffer)(engine.cmd_buf, buf, engine.staging.buffer, 1, &copy);
                engine.cmd_barrier(
                    VK_PIPELINE_STAGE_TRANSFER_BIT,
                    VK_PIPELINE_STAGE_HOST_BIT,
                    VK_ACCESS_TRANSFER_WRITE_BIT,
                    VK_ACCESS_HOST_READ_BIT,
                );
                engine.submit_and_wait().expect("readback");
                engine.read_staging_u64s(0, &mut seen);
            }
            assert!(
                seen.iter().all(|&w| w == 0),
                "VRAM buffer kept fused job data"
            );
        }

        // 3. Injected submit/wait failures preserve caller outputs and scrub staging once idle.
        for point in [
            FaultPoint::BeginCmd,
            FaultPoint::QueueSubmit,
            FaultPoint::FenceWait,
        ] {
            let mut sentinel = [0x1122_3344_5566_7788u64; 16];
            inject(&engine, point, VK_ERROR_OUT_OF_HOST_MEMORY);
            assert!(
                engine
                    .exec_fp5_fused(
                        [128, 128, 128],
                        &[&data],
                        &ops,
                        &mut [(1, 0, &mut sentinel)]
                    )
                    .is_err()
            );
            assert_eq!(sentinel, [0x1122_3344_5566_7788u64; 16]);
            assert_eq!(engine.exec_state, EngineExecState::Ready);
            assert_eq!(engine.staging_residue_bytes, 0);
            assert!(staging_words(&engine, 16).iter().all(|&w| w == 0));
        }
    }

    #[test]
    fn macos_portability_candidates_and_device_type_policy() {
        let names: std::vec::Vec<&str> = MACOS_VULKAN_LIB_CANDIDATES
            .iter()
            .map(|c| c.to_str().expect("utf8 dylib path"))
            .collect();
        assert_eq!(
            names,
            [
                "/opt/homebrew/lib/libvulkan.1.dylib",
                "/opt/homebrew/lib/libMoltenVK.dylib",
            ]
        );
        assert!(names.iter().all(|p| p.starts_with('/')));
        assert_eq!(
            VK_INSTANCE_CREATE_ENUMERATE_PORTABILITY_BIT_KHR,
            0x0000_0001
        );
        // Linux: accepts integrated & discrete hardware GPUs; rejects virtual & CPU ICDs (`llvmpipe = 4`).
        assert!(is_accepted_gpu_device_type(
            VK_PHYSICAL_DEVICE_TYPE_INTEGRATED_GPU,
            false
        ));
        assert!(is_accepted_gpu_device_type(
            VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU,
            false
        ));
        assert!(!is_accepted_gpu_device_type(
            VK_PHYSICAL_DEVICE_TYPE_VIRTUAL_GPU,
            false
        ));
        assert!(!is_accepted_gpu_device_type(4, false));
        assert!(!is_accepted_gpu_device_type(0, false));
        // macOS MoltenVK: accepts integrated, discrete, and virtualized Apple Silicon GPUs; still rejects CPU (`4`).
        assert!(is_accepted_gpu_device_type(
            VK_PHYSICAL_DEVICE_TYPE_INTEGRATED_GPU,
            true
        ));
        assert!(is_accepted_gpu_device_type(
            VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU,
            true
        ));
        assert!(is_accepted_gpu_device_type(
            VK_PHYSICAL_DEVICE_TYPE_VIRTUAL_GPU,
            true
        ));
        assert!(!is_accepted_gpu_device_type(4, true));
        assert!(!is_accepted_gpu_device_type(0, true));
    }
}

mod fp5;
pub(crate) use fp5::Resident;
