// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Minimal zero-dependency Vulkan 1.2 compute runner loaded with `dlopen("libvulkan.so.1")`.
//!
//! One instance, one device (a discrete GPU, falling back to an integrated GPU when no discrete GPU is
//! present, with a compute queue and `shaderInt64`, unless `DPW_VK_DEVICE` selects an index), and any number
//! of compute pipelines, each with `n` storage-buffer bindings and a
//! push-constant block. [`VkCompute::new`] builds a device with one pipeline (index 0) driven by
//! [`VkCompute::bind`] / [`VkCompute::dispatch`]; [`VkCompute::open`] builds a bare device, and
//! [`VkCompute::add_pipeline`] / [`VkCompute::run`] drive several kernels over shared buffers.
//! Buffers are device-local; uploads and downloads go through one host-visible staging buffer. Every
//! submission waits on a fence, so a returned call has no work in flight.
//!
//! [`VkCompute::begin_batch`] switches [`VkCompute::run`] from one submission per dispatch to recording: the
//! dispatches (each followed by a full compute barrier and a GPU timestamp) go into one command buffer that
//! [`VkCompute::end_batch`] submits once. A transfer or a buffer release inside a batch first submits what has
//! been recorded, so host-visible state is always consistent.
//!
//! Every `unsafe` block of the crate's GPU path is in this module.

use core::ffi::{c_char, c_void};
use core::mem::size_of;
use core::ptr::{null, null_mut};

#[cfg(not(target_family = "wasm"))]
const RTLD_NOW: i32 = 2;

#[cfg_attr(target_os = "linux", link(name = "dl"))]
unsafe extern "C" {
    #[cfg(not(target_family = "wasm"))]
    fn dlopen(filename: *const c_char, flags: i32) -> *mut c_void;
    fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
    fn dlclose(handle: *mut c_void) -> i32;
}

const VK_SUCCESS: i32 = 0;
const VK_API_VERSION_1_3: u32 = (1 << 22) | (3 << 12);
const ST_PHYSICAL_DEVICE_FEATURES_2: u32 = 1_000_059_000;
const ST_PHYSICAL_DEVICE_SHADER_INTEGER_DOT_PRODUCT_FEATURES: u32 = 1_000_280_000;

const ST_APPLICATION_INFO: u32 = 0;
const ST_INSTANCE_CREATE_INFO: u32 = 1;
const ST_DEVICE_QUEUE_CREATE_INFO: u32 = 2;
const ST_DEVICE_CREATE_INFO: u32 = 3;
const ST_SUBMIT_INFO: u32 = 4;
const ST_MEMORY_ALLOCATE_INFO: u32 = 5;
const ST_FENCE_CREATE_INFO: u32 = 8;
const ST_BUFFER_CREATE_INFO: u32 = 12;
const ST_SHADER_MODULE_CREATE_INFO: u32 = 16;
const ST_PIPELINE_SHADER_STAGE_CREATE_INFO: u32 = 18;
const ST_COMPUTE_PIPELINE_CREATE_INFO: u32 = 29;
const ST_PIPELINE_LAYOUT_CREATE_INFO: u32 = 30;
const ST_DESCRIPTOR_SET_LAYOUT_CREATE_INFO: u32 = 32;
const ST_DESCRIPTOR_POOL_CREATE_INFO: u32 = 33;
const ST_DESCRIPTOR_SET_ALLOCATE_INFO: u32 = 34;
const ST_WRITE_DESCRIPTOR_SET: u32 = 35;
const ST_COMMAND_POOL_CREATE_INFO: u32 = 39;
const ST_COMMAND_BUFFER_ALLOCATE_INFO: u32 = 40;
const ST_COMMAND_BUFFER_BEGIN_INFO: u32 = 42;
const ST_MEMORY_BARRIER: u32 = 46;
const ST_QUERY_POOL_CREATE_INFO: u32 = 11;
const QUERY_TYPE_TIMESTAMP: u32 = 2;
const QUERY_RESULT_64: u32 = 1;
const QUERY_RESULT_WAIT: u32 = 2;
const PIPE_BOTTOM: u32 = 8192;
/// Timestamps per query pool, so dispatches per submission before a batch flushes itself.
const MAX_QUERIES: u32 = 4096;

const DEVICE_TYPE_OTHER: u32 = 0;
const DEVICE_TYPE_INTEGRATED_GPU: u32 = 1;
const DEVICE_TYPE_DISCRETE_GPU: u32 = 2;
const DEVICE_TYPE_VIRTUAL_GPU: u32 = 3;
const DEVICE_TYPE_CPU: u32 = 4;
const QUEUE_COMPUTE_BIT: u32 = 2;
const MEM_HEAP_DEVICE_LOCAL: u32 = 1;
const MEM_DEVICE_LOCAL: u32 = 1;
const MEM_HOST_VISIBLE: u32 = 2;
const MEM_HOST_COHERENT: u32 = 4;
const MEM_HOST_CACHED: u32 = 8;
const BUF_TRANSFER_SRC: u32 = 1;
const BUF_TRANSFER_DST: u32 = 2;
const BUF_STORAGE: u32 = 32;
const STAGE_COMPUTE: u32 = 32;
const DESC_STORAGE_BUFFER: u32 = 7;
const BIND_POINT_COMPUTE: u32 = 1;
const POOL_RESET_CMD: u32 = 2;
const PIPE_COMPUTE: u32 = 2048;
const PIPE_TRANSFER: u32 = 4096;
const PIPE_HOST: u32 = 16384;
const ACC_SHADER_READ: u32 = 32;
const ACC_SHADER_WRITE: u32 = 64;
const ACC_TRANSFER_READ: u32 = 2048;
const ACC_TRANSFER_WRITE: u32 = 4096;
const ACC_HOST_READ: u32 = 8192;
const FEATURE_SHADER_INT64: usize = 40;

type Handle = *mut c_void;
type U64Handle = u64;

#[repr(C)]
struct ApplicationInfo {
    s_type: u32,
    p_next: *const c_void,
    p_application_name: *const c_char,
    application_version: u32,
    p_engine_name: *const c_char,
    engine_version: u32,
    api_version: u32,
}

#[repr(C)]
struct InstanceCreateInfo {
    s_type: u32,
    p_next: *const c_void,
    flags: u32,
    p_application_info: *const ApplicationInfo,
    enabled_layer_count: u32,
    pp_enabled_layer_names: *const *const c_char,
    enabled_extension_count: u32,
    pp_enabled_extension_names: *const *const c_char,
}

#[repr(C, align(8))]
struct PhysicalDeviceProperties {
    api_version: u32,
    driver_version: u32,
    vendor_id: u32,
    device_id: u32,
    device_type: u32,
    device_name: [u8; 256],
    pipeline_cache_uuid: [u8; 16],
    _pad: [u8; 4],
    /// `VkPhysicalDeviceLimits` (504 bytes from offset 296), read by offset: `maxComputeSharedMemorySize` at
    /// 216, `timestampPeriod` at 424.
    limits: [u8; 504],
    _sparse: [u8; 24],
}
const _: () = assert!(size_of::<PhysicalDeviceProperties>() == 824);
const LIMIT_MAX_COMPUTE_SHARED: usize = 216;
const LIMIT_TIMESTAMP_PERIOD: usize = 424;

#[repr(C)]
struct QueryPoolCreateInfo {
    s_type: u32,
    p_next: *const c_void,
    flags: u32,
    query_type: u32,
    query_count: u32,
    pipeline_statistics: u32,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct PhysicalDeviceFeatures {
    flags: [u32; 55],
}

#[repr(C)]
struct PhysicalDeviceFeatures2 {
    s_type: u32,
    p_next: *mut c_void,
    features: PhysicalDeviceFeatures,
}
#[cfg(not(target_family = "wasm"))]
const _: () = assert!(size_of::<PhysicalDeviceFeatures2>() == 240);

#[repr(C)]
#[derive(Clone, Copy)]
struct MemoryType {
    property_flags: u32,
    heap_index: u32,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct MemoryHeap {
    size: u64,
    flags: u32,
    _pad: u32,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct MemoryProperties {
    memory_type_count: u32,
    memory_types: [MemoryType; 32],
    memory_heap_count: u32,
    memory_heaps: [MemoryHeap; 16],
}
const _: () = assert!(size_of::<MemoryProperties>() == 520);

#[repr(C)]
#[derive(Clone, Copy)]
struct QueueFamilyProperties {
    queue_flags: u32,
    queue_count: u32,
    timestamp_valid_bits: u32,
    min_image_transfer_granularity: [u32; 3],
}

#[repr(C)]
struct DeviceQueueCreateInfo {
    s_type: u32,
    p_next: *const c_void,
    flags: u32,
    queue_family_index: u32,
    queue_count: u32,
    p_queue_priorities: *const f32,
}

#[repr(C)]
struct DeviceCreateInfo {
    s_type: u32,
    p_next: *const c_void,
    flags: u32,
    queue_create_info_count: u32,
    p_queue_create_infos: *const DeviceQueueCreateInfo,
    enabled_layer_count: u32,
    pp_enabled_layer_names: *const *const c_char,
    enabled_extension_count: u32,
    pp_enabled_extension_names: *const *const c_char,
    p_enabled_features: *const PhysicalDeviceFeatures,
}
#[cfg(not(target_family = "wasm"))]
const _: () = assert!(size_of::<DeviceCreateInfo>() == 72);

#[repr(C)]
struct ShaderIntegerDotProductFeatures {
    s_type: u32,
    p_next: *mut c_void,
    shader_integer_dot_product: u32,
}

#[repr(C)]
struct BufferCreateInfo {
    s_type: u32,
    p_next: *const c_void,
    flags: u32,
    size: u64,
    usage: u32,
    sharing_mode: u32,
    queue_family_index_count: u32,
    p_queue_family_indices: *const u32,
}
#[cfg(not(target_family = "wasm"))]
const _: () = assert!(size_of::<BufferCreateInfo>() == 56);

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct MemoryRequirements {
    size: u64,
    alignment: u64,
    memory_type_bits: u32,
    _pad: u32,
}

#[repr(C)]
struct MemoryAllocateInfo {
    s_type: u32,
    p_next: *const c_void,
    allocation_size: u64,
    memory_type_index: u32,
}

#[repr(C)]
struct ShaderModuleCreateInfo {
    s_type: u32,
    p_next: *const c_void,
    flags: u32,
    code_size: usize,
    p_code: *const u32,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct DescriptorSetLayoutBinding {
    binding: u32,
    descriptor_type: u32,
    descriptor_count: u32,
    stage_flags: u32,
    p_immutable_samplers: *const c_void,
}

#[repr(C)]
struct DescriptorSetLayoutCreateInfo {
    s_type: u32,
    p_next: *const c_void,
    flags: u32,
    binding_count: u32,
    p_bindings: *const DescriptorSetLayoutBinding,
}

#[repr(C)]
struct PushConstantRange {
    stage_flags: u32,
    offset: u32,
    size: u32,
}

#[repr(C)]
struct PipelineLayoutCreateInfo {
    s_type: u32,
    p_next: *const c_void,
    flags: u32,
    set_layout_count: u32,
    p_set_layouts: *const U64Handle,
    push_constant_range_count: u32,
    p_push_constant_ranges: *const PushConstantRange,
}

#[repr(C)]
struct PipelineShaderStageCreateInfo {
    s_type: u32,
    p_next: *const c_void,
    flags: u32,
    stage: u32,
    module: U64Handle,
    p_name: *const c_char,
    p_specialization_info: *const c_void,
}

#[repr(C)]
struct ComputePipelineCreateInfo {
    s_type: u32,
    p_next: *const c_void,
    flags: u32,
    stage: PipelineShaderStageCreateInfo,
    layout: U64Handle,
    base_pipeline_handle: U64Handle,
    base_pipeline_index: i32,
}
#[cfg(not(target_family = "wasm"))]
const _: () = assert!(size_of::<ComputePipelineCreateInfo>() == 96);

#[repr(C)]
struct DescriptorPoolSize {
    ty: u32,
    descriptor_count: u32,
}

#[repr(C)]
struct DescriptorPoolCreateInfo {
    s_type: u32,
    p_next: *const c_void,
    flags: u32,
    max_sets: u32,
    pool_size_count: u32,
    p_pool_sizes: *const DescriptorPoolSize,
}

#[repr(C)]
struct DescriptorSetAllocateInfo {
    s_type: u32,
    p_next: *const c_void,
    descriptor_pool: U64Handle,
    descriptor_set_count: u32,
    p_set_layouts: *const U64Handle,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct DescriptorBufferInfo {
    buffer: U64Handle,
    offset: u64,
    range: u64,
}

#[repr(C)]
struct WriteDescriptorSet {
    s_type: u32,
    p_next: *const c_void,
    dst_set: U64Handle,
    dst_binding: u32,
    dst_array_element: u32,
    descriptor_count: u32,
    descriptor_type: u32,
    p_image_info: *const c_void,
    p_buffer_info: *const DescriptorBufferInfo,
    p_texel_buffer_view: *const c_void,
}
#[cfg(not(target_family = "wasm"))]
const _: () = assert!(size_of::<WriteDescriptorSet>() == 64);

#[repr(C)]
struct CommandPoolCreateInfo {
    s_type: u32,
    p_next: *const c_void,
    flags: u32,
    queue_family_index: u32,
}

#[repr(C)]
struct CommandBufferAllocateInfo {
    s_type: u32,
    p_next: *const c_void,
    command_pool: U64Handle,
    level: u32,
    command_buffer_count: u32,
}

#[repr(C)]
struct CommandBufferBeginInfo {
    s_type: u32,
    p_next: *const c_void,
    flags: u32,
    p_inheritance_info: *const c_void,
}

#[repr(C)]
struct BufferCopy {
    src_offset: u64,
    dst_offset: u64,
    size: u64,
}

#[repr(C)]
struct MemoryBarrier {
    s_type: u32,
    p_next: *const c_void,
    src_access_mask: u32,
    dst_access_mask: u32,
}

#[repr(C)]
struct FenceCreateInfo {
    s_type: u32,
    p_next: *const c_void,
    flags: u32,
}

#[repr(C)]
struct SubmitInfo {
    s_type: u32,
    p_next: *const c_void,
    wait_semaphore_count: u32,
    p_wait_semaphores: *const u64,
    p_wait_dst_stage_mask: *const u32,
    command_buffer_count: u32,
    p_command_buffers: *const Handle,
    signal_semaphore_count: u32,
    p_signal_semaphores: *const u64,
}
#[cfg(not(target_family = "wasm"))]
const _: () = assert!(size_of::<SubmitInfo>() == 72);

type FnGetInstanceProcAddr = unsafe extern "C" fn(Handle, *const c_char) -> *mut c_void;
type FnCreateInstance = unsafe extern "C" fn(*const InstanceCreateInfo, *const c_void, *mut Handle) -> i32;
type FnDestroyInstance = unsafe extern "C" fn(Handle, *const c_void);
type FnEnumeratePhysicalDevices = unsafe extern "C" fn(Handle, *mut u32, *mut Handle) -> i32;
type FnGetPhysicalDeviceProperties = unsafe extern "C" fn(Handle, *mut PhysicalDeviceProperties);
type FnGetPhysicalDeviceFeatures = unsafe extern "C" fn(Handle, *mut PhysicalDeviceFeatures);
type FnGetPhysicalDeviceFeatures2 = unsafe extern "C" fn(Handle, *mut PhysicalDeviceFeatures2);
type FnGetPhysicalDeviceMemoryProperties = unsafe extern "C" fn(Handle, *mut MemoryProperties);
type FnGetPhysicalDeviceQueueFamilyProperties = unsafe extern "C" fn(Handle, *mut u32, *mut QueueFamilyProperties);
type FnCreateDevice = unsafe extern "C" fn(Handle, *const DeviceCreateInfo, *const c_void, *mut Handle) -> i32;
type FnGetDeviceProcAddr = unsafe extern "C" fn(Handle, *const c_char) -> *mut c_void;
type FnDestroyDevice = unsafe extern "C" fn(Handle, *const c_void);
type FnGetDeviceQueue = unsafe extern "C" fn(Handle, u32, u32, *mut Handle);
type FnCreateBuffer = unsafe extern "C" fn(Handle, *const BufferCreateInfo, *const c_void, *mut U64Handle) -> i32;
type FnDestroyBuffer = unsafe extern "C" fn(Handle, U64Handle, *const c_void);
type FnGetBufferMemoryRequirements = unsafe extern "C" fn(Handle, U64Handle, *mut MemoryRequirements);
type FnAllocateMemory = unsafe extern "C" fn(Handle, *const MemoryAllocateInfo, *const c_void, *mut U64Handle) -> i32;
type FnFreeMemory = unsafe extern "C" fn(Handle, U64Handle, *const c_void);
type FnBindBufferMemory = unsafe extern "C" fn(Handle, U64Handle, U64Handle, u64) -> i32;
type FnMapMemory = unsafe extern "C" fn(Handle, U64Handle, u64, u64, u32, *mut *mut c_void) -> i32;
type FnUnmapMemory = unsafe extern "C" fn(Handle, U64Handle);
type FnCreateShaderModule = unsafe extern "C" fn(Handle, *const ShaderModuleCreateInfo, *const c_void, *mut U64Handle) -> i32;
type FnDestroyShaderModule = unsafe extern "C" fn(Handle, U64Handle, *const c_void);
type FnCreateDescriptorSetLayout =
    unsafe extern "C" fn(Handle, *const DescriptorSetLayoutCreateInfo, *const c_void, *mut U64Handle) -> i32;
type FnDestroyDescriptorSetLayout = unsafe extern "C" fn(Handle, U64Handle, *const c_void);
type FnCreatePipelineLayout = unsafe extern "C" fn(Handle, *const PipelineLayoutCreateInfo, *const c_void, *mut U64Handle) -> i32;
type FnDestroyPipelineLayout = unsafe extern "C" fn(Handle, U64Handle, *const c_void);
type FnCreateComputePipelines =
    unsafe extern "C" fn(Handle, U64Handle, u32, *const ComputePipelineCreateInfo, *const c_void, *mut U64Handle) -> i32;
type FnDestroyPipeline = unsafe extern "C" fn(Handle, U64Handle, *const c_void);
type FnEnumerateDeviceExtensionProperties = unsafe extern "C" fn(Handle, *const c_char, *mut u32, *mut ExtensionProperties) -> i32;

/// `VkExtensionProperties`.
#[repr(C)]
struct ExtensionProperties {
    extension_name: [c_char; 256],
    spec_version: u32,
}

type FnGetPipelineExecutableStatistics =
    unsafe extern "C" fn(Handle, *const PipelineExecutableInfo, *mut u32, *mut PipelineExecutableStatistic) -> i32;

/// `VkPhysicalDevicePipelineExecutablePropertiesFeaturesKHR`.
#[repr(C)]
struct PipelineExecutablePropertiesFeatures {
    s_type: u32,
    p_next: *mut c_void,
    pipeline_executable_info: u32,
}

/// `VkPipelineExecutableInfoKHR`.
#[repr(C)]
struct PipelineExecutableInfo {
    s_type: u32,
    p_next: *const c_void,
    pipeline: U64Handle,
    executable_index: u32,
}

/// `VkPipelineExecutableStatisticKHR`; `format` 0 bool32, 1 int64, 2 uint64, 3 float64.
#[repr(C)]
struct PipelineExecutableStatistic {
    s_type: u32,
    p_next: *mut c_void,
    name: [c_char; 256],
    description: [c_char; 256],
    format: u32,
    value: u64,
}

const ST_PHYSICAL_DEVICE_PIPELINE_EXECUTABLE_PROPERTIES_FEATURES: u32 = 1_000_269_000;
const ST_PIPELINE_EXECUTABLE_INFO: u32 = 1_000_269_003;
const ST_PIPELINE_EXECUTABLE_STATISTIC: u32 = 1_000_269_004;
const PIPELINE_CREATE_CAPTURE_STATISTICS: u32 = 0x40;
const EXT_PIPELINE_EXECUTABLE_PROPERTIES: &[u8] = b"VK_KHR_pipeline_executable_properties\0";
type FnCreateDescriptorPool = unsafe extern "C" fn(Handle, *const DescriptorPoolCreateInfo, *const c_void, *mut U64Handle) -> i32;
type FnDestroyDescriptorPool = unsafe extern "C" fn(Handle, U64Handle, *const c_void);
type FnAllocateDescriptorSets = unsafe extern "C" fn(Handle, *const DescriptorSetAllocateInfo, *mut U64Handle) -> i32;
type FnUpdateDescriptorSets = unsafe extern "C" fn(Handle, u32, *const WriteDescriptorSet, u32, *const c_void);
type FnCreateCommandPool = unsafe extern "C" fn(Handle, *const CommandPoolCreateInfo, *const c_void, *mut U64Handle) -> i32;
type FnDestroyCommandPool = unsafe extern "C" fn(Handle, U64Handle, *const c_void);
type FnAllocateCommandBuffers = unsafe extern "C" fn(Handle, *const CommandBufferAllocateInfo, *mut Handle) -> i32;
type FnBeginCommandBuffer = unsafe extern "C" fn(Handle, *const CommandBufferBeginInfo) -> i32;
type FnEndCommandBuffer = unsafe extern "C" fn(Handle) -> i32;
type FnResetCommandBuffer = unsafe extern "C" fn(Handle, u32) -> i32;
type FnCmdBindPipeline = unsafe extern "C" fn(Handle, u32, U64Handle);
type FnCmdBindDescriptorSets = unsafe extern "C" fn(Handle, u32, U64Handle, u32, u32, *const U64Handle, u32, *const u32);
type FnCmdPushConstants = unsafe extern "C" fn(Handle, U64Handle, u32, u32, u32, *const c_void);
type FnCmdDispatch = unsafe extern "C" fn(Handle, u32, u32, u32);
type FnCmdCopyBuffer = unsafe extern "C" fn(Handle, U64Handle, U64Handle, u32, *const BufferCopy);
type FnCmdPipelineBarrier =
    unsafe extern "C" fn(Handle, u32, u32, u32, u32, *const MemoryBarrier, u32, *const c_void, u32, *const c_void);
type FnCreateFence = unsafe extern "C" fn(Handle, *const FenceCreateInfo, *const c_void, *mut U64Handle) -> i32;
type FnDestroyFence = unsafe extern "C" fn(Handle, U64Handle, *const c_void);
type FnResetFences = unsafe extern "C" fn(Handle, u32, *const U64Handle) -> i32;
type FnWaitForFences = unsafe extern "C" fn(Handle, u32, *const U64Handle, u32, u64) -> i32;
type FnQueueSubmit = unsafe extern "C" fn(Handle, u32, *const SubmitInfo, U64Handle) -> i32;
type FnDeviceWaitIdle = unsafe extern "C" fn(Handle) -> i32;
type FnResetDescriptorPool = unsafe extern "C" fn(Handle, U64Handle, u32) -> i32;
type FnCreateQueryPool = unsafe extern "C" fn(Handle, *const QueryPoolCreateInfo, *const c_void, *mut U64Handle) -> i32;
type FnDestroyQueryPool = unsafe extern "C" fn(Handle, U64Handle, *const c_void);
type FnCmdResetQueryPool = unsafe extern "C" fn(Handle, U64Handle, u32, u32);
type FnCmdWriteTimestamp = unsafe extern "C" fn(Handle, u32, U64Handle, u32);
type FnGetQueryPoolResults = unsafe extern "C" fn(Handle, U64Handle, u32, u32, usize, *mut c_void, u64, u32) -> i32;

struct DeviceFns {
    destroy_device: FnDestroyDevice,
    get_device_queue: FnGetDeviceQueue,
    create_buffer: FnCreateBuffer,
    destroy_buffer: FnDestroyBuffer,
    get_buffer_memory_requirements: FnGetBufferMemoryRequirements,
    allocate_memory: FnAllocateMemory,
    free_memory: FnFreeMemory,
    bind_buffer_memory: FnBindBufferMemory,
    map_memory: FnMapMemory,
    unmap_memory: FnUnmapMemory,
    create_shader_module: FnCreateShaderModule,
    destroy_shader_module: FnDestroyShaderModule,
    create_descriptor_set_layout: FnCreateDescriptorSetLayout,
    destroy_descriptor_set_layout: FnDestroyDescriptorSetLayout,
    create_pipeline_layout: FnCreatePipelineLayout,
    destroy_pipeline_layout: FnDestroyPipelineLayout,
    create_compute_pipelines: FnCreateComputePipelines,
    destroy_pipeline: FnDestroyPipeline,
    create_descriptor_pool: FnCreateDescriptorPool,
    destroy_descriptor_pool: FnDestroyDescriptorPool,
    allocate_descriptor_sets: FnAllocateDescriptorSets,
    update_descriptor_sets: FnUpdateDescriptorSets,
    create_command_pool: FnCreateCommandPool,
    destroy_command_pool: FnDestroyCommandPool,
    allocate_command_buffers: FnAllocateCommandBuffers,
    begin_command_buffer: FnBeginCommandBuffer,
    end_command_buffer: FnEndCommandBuffer,
    reset_command_buffer: FnResetCommandBuffer,
    cmd_bind_pipeline: FnCmdBindPipeline,
    cmd_bind_descriptor_sets: FnCmdBindDescriptorSets,
    cmd_push_constants: FnCmdPushConstants,
    cmd_dispatch: FnCmdDispatch,
    cmd_copy_buffer: FnCmdCopyBuffer,
    cmd_pipeline_barrier: FnCmdPipelineBarrier,
    create_fence: FnCreateFence,
    destroy_fence: FnDestroyFence,
    reset_fences: FnResetFences,
    wait_for_fences: FnWaitForFences,
    queue_submit: FnQueueSubmit,
    device_wait_idle: FnDeviceWaitIdle,
    reset_descriptor_pool: FnResetDescriptorPool,
    create_query_pool: FnCreateQueryPool,
    destroy_query_pool: FnDestroyQueryPool,
    cmd_reset_query_pool: FnCmdResetQueryPool,
    cmd_write_timestamp: FnCmdWriteTimestamp,
    get_query_pool_results: FnGetQueryPoolResults,
}

fn check(op: &str, code: i32) -> Result<(), String> {
    if code == VK_SUCCESS {
        Ok(())
    } else {
        Err(format!("{op} failed: VkResult {code}"))
    }
}

/// A device-local storage buffer.
pub struct GpuBuffer {
    buf: U64Handle,
    mem: U64Handle,
    size: u64,
}

impl GpuBuffer {
    pub fn size(&self) -> u64 {
        self.size
    }
}

struct Staging {
    buf: U64Handle,
    mem: U64Handle,
    size: u64,
    ptr: *mut u8,
}

#[derive(Default)]
struct Batch {
    /// A command buffer is open and has `queries` timestamps written (the first marks the start).
    recording: bool,
    queries: u32,
    /// Dispatches recorded in the open command buffer.
    pending: u32,
    /// Whether per-dispatch timestamps were enabled when this command buffer began recording.
    profile_dispatches: bool,
    /// Buffers written since the last compute barrier in the open command buffer.
    written: Vec<U64Handle>,
    /// Buffers read since the last compute barrier in the open command buffer.
    read: Vec<U64Handle>,
    /// Total compute barriers emitted across this batch.
    barriers: u64,
    /// Per-dispatch GPU time of every dispatch submitted so far in this batch, in milliseconds (empty when
    /// `profile_dispatches` is false).
    times: Vec<f64>,
    /// Total GPU timestamp interval across submissions of this batch, in milliseconds.
    gpu_ms: f64,
    /// Host wall time spent in submissions of this batch, and their number.
    wall_ms: f64,
    submissions: u32,
}

/// What [`VkCompute::end_batch`] returns: per-dispatch GPU times (when `profile_dispatches` is set),
/// total GPU time, barrier count, and host wall time of the submissions.
pub struct BatchTimes {
    pub dispatch_ms: Vec<f64>,
    pub gpu_ms: f64,
    pub barriers: u64,
    pub wall_ms: f64,
    pub submissions: u32,
}

struct Pipe {
    shader: U64Handle,
    dsl: U64Handle,
    playout: U64Handle,
    pipeline: U64Handle,
    n_bindings: u32,
    push_size: u32,
}

/// Identifies a pipeline of one [`VkCompute`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PipeId(usize);

/// Descriptor sets of the pool behind [`VkCompute::run`], which caches one per distinct `(pipeline, buffers)`.
/// When the pool is full, pending work is submitted, the pool is reset and the cache emptied.
const MAX_SETS: u32 = 4096;
const MAX_DESCRIPTORS: u32 = 16 * MAX_SETS;

/// Loaded library, device, and its compute pipelines.
pub struct VkCompute {
    lib: *mut c_void,
    instance: Handle,
    destroy_instance: FnDestroyInstance,
    device: Handle,
    queue: Handle,
    mem_props: MemoryProperties,
    f: DeviceFns,
    pipes: Vec<Pipe>,
    /// `vkGetPipelineExecutableStatisticsKHR`, when the device was opened with `DPW_VK_PIPELINE_STATS=1`
    /// (pipelines are then created with statistics capture: register counts, spills, occupancy).
    get_stats: Option<FnGetPipelineExecutableStatistics>,
    /// Pool of the set [`Self::bind`] writes (pipeline 0), never reset.
    dpool: U64Handle,
    /// Pool of the sets [`Self::run`] caches, and how many it has handed out since its last reset.
    rpool: U64Handle,
    rpool_used: u32,
    /// The set [`Self::bind`] writes for pipeline 0.
    dset: U64Handle,
    /// Sets of [`Self::run`], by pipeline and bound buffer handles.
    sets: std::collections::HashMap<(usize, Vec<U64Handle>), U64Handle>,
    cpool: U64Handle,
    cmd: Handle,
    fence: U64Handle,
    staging: Option<Staging>,
    /// Timestamp query pool (0 when the queue has no timestamp bits) and nanoseconds per tick.
    qpool: U64Handle,
    ts_period_ns: f64,
    /// `2^timestampValidBits - 1` of the compute queue.
    ts_mask: u64,
    /// Batch state: `Some` between `begin_batch` and `end_batch`.
    batch: Option<Batch>,
    /// When `true`, `begin_batch` records a `PIPE_BOTTOM` timestamp and barrier after every dispatch for
    /// per-kernel profiling. When `false` (default), only true buffer-hazard barriers and start/end
    /// submission timestamps are emitted so independent dispatches overlap across CUs.
    pub profile_dispatches: bool,
    /// Bytes of workgroup memory a compute shader may use.
    pub max_shared_memory: u32,
    /// Staging for downloads, in host-cached memory when the device offers it: reading back through
    /// write-combined memory is an order of magnitude slower.
    readback: Option<Staging>,
    pub device_name: String,
    pub api_version: (u32, u32, u32),
    pub vendor_id: u32,
    pub device_id: u32,
}

// CPU miners share types with the native GPU implementation. WASM has no
// Vulkan loader or native pointer ABI, so fail before any FFI call.
#[cfg(target_family = "wasm")]
fn load_library() -> Result<Handle, String> {
    Err("Vulkan unavailable on WebAssembly".into())
}

#[cfg(not(target_family = "wasm"))]
fn load_library() -> Result<Handle, String> {
    library_candidates()
        .into_iter()
        .map(|n| unsafe { dlopen(n.as_ptr() as *const c_char, RTLD_NOW) })
        .find(|h| !h.is_null())
        .ok_or_else(|| "no Vulkan loader found (libvulkan.so.1)".to_string())
}

#[cfg(not(target_family = "wasm"))]
fn library_candidates() -> Vec<&'static [u8]> {
    if cfg!(target_os = "macos") {
        vec![b"/opt/homebrew/lib/libvulkan.1.dylib\0", b"/opt/homebrew/lib/libMoltenVK.dylib\0", b"libvulkan.1.dylib\0"]
    } else {
        vec![b"libvulkan.so.1\0", b"libvulkan.so\0"]
    }
}

unsafe fn sym<F: Copy>(lib: *mut c_void, name: &[u8]) -> Result<F, String> {
    let p = unsafe { dlsym(lib, name.as_ptr() as *const c_char) };
    if p.is_null() {
        return Err(format!("missing symbol {}", String::from_utf8_lossy(&name[..name.len() - 1])));
    }
    Ok(unsafe { core::mem::transmute_copy::<*mut c_void, F>(&p) })
}

unsafe fn inst_fn<F: Copy>(gipa: FnGetInstanceProcAddr, inst: Handle, name: &[u8]) -> Result<F, String> {
    let p = unsafe { gipa(inst, name.as_ptr() as *const c_char) };
    if p.is_null() {
        return Err(format!("vkGetInstanceProcAddr({}) returned null", String::from_utf8_lossy(&name[..name.len() - 1])));
    }
    Ok(unsafe { core::mem::transmute_copy::<*mut c_void, F>(&p) })
}

unsafe fn dev_fn<F: Copy>(gdpa: FnGetDeviceProcAddr, dev: Handle, name: &[u8]) -> Result<F, String> {
    let p = unsafe { gdpa(dev, name.as_ptr() as *const c_char) };
    if p.is_null() {
        return Err(format!("vkGetDeviceProcAddr({}) returned null", String::from_utf8_lossy(&name[..name.len() - 1])));
    }
    Ok(unsafe { core::mem::transmute_copy::<*mut c_void, F>(&p) })
}

macro_rules! dfn {
    ($g:expr, $d:expr, $name:literal) => {
        unsafe { dev_fn($g, $d, concat!($name, "\0").as_bytes())? }
    };
}

/// Human-readable label for a `VkPhysicalDeviceType` discriminant.
pub fn device_type_name(device_type: u32) -> &'static str {
    match device_type {
        DEVICE_TYPE_OTHER => "other",
        DEVICE_TYPE_INTEGRATED_GPU => "integrated",
        DEVICE_TYPE_DISCRETE_GPU => "discrete",
        DEVICE_TYPE_VIRTUAL_GPU => "virtual",
        DEVICE_TYPE_CPU => "cpu",
        _ => "unknown",
    }
}

/// Discovered Vulkan physical device metadata returned by [`list_devices`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VkDeviceInfo {
    pub index: usize,
    pub name: String,
    pub device_type: u32,
    pub device_type_name: &'static str,
    pub api_version: (u32, u32, u32),
    pub vram_bytes: u64,
    pub shader_int64: bool,
    pub shader_int_dot: bool,
    pub has_compute: bool,
}

impl core::fmt::Display for VkDeviceInfo {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let vram_mib = self.vram_bytes / (1024 * 1024);
        write!(
            f,
            "[{}] {} ({}, Vulkan {}.{}.{}, {} MiB VRAM, int64={}, int_dot={}, compute={})",
            self.index,
            self.name,
            self.device_type_name,
            self.api_version.0,
            self.api_version.1,
            self.api_version.2,
            vram_mib,
            self.shader_int64,
            self.shader_int_dot,
            self.has_compute,
        )
    }
}

fn device_name_from_props(pr: &PhysicalDeviceProperties) -> String {
    let name_len = pr.device_name.iter().position(|&b| b == 0).unwrap_or(pr.device_name.len());
    String::from_utf8_lossy(&pr.device_name[..name_len]).into_owned()
}

fn api_version_tuple(raw: u32) -> (u32, u32, u32) {
    ((raw >> 22) & 0x7f, (raw >> 12) & 0x3ff, raw & 0xfff)
}

fn format_device_summary(entries: &[(usize, &str, u32)]) -> String {
    if entries.is_empty() {
        return "none".to_string();
    }
    entries
        .iter()
        .map(|&(idx, name, ty)| format!("[{idx}] {name} ({})", device_type_name(ty)))
        .collect::<Vec<_>>()
        .join(", ")
}

/// Picks the physical device index: honors an explicit `DPW_VK_DEVICE` override, otherwise prefers a
/// discrete GPU and cleanly falls back to an integrated GPU (e.g. an APU) before refusing software-only devices.
fn select_device_index(device_types: &[u32], forced: Option<usize>, summary: &str) -> Result<usize, String> {
    if let Some(i) = forced {
        if i >= device_types.len() {
            return Err(format!(
                "DPW_VK_DEVICE={i} out of range (discovered {} device(s): {summary}); set DPW_VK_DEVICE=<idx>",
                device_types.len()
            ));
        }
        return Ok(i);
    }
    device_types
        .iter()
        .position(|&t| t == DEVICE_TYPE_DISCRETE_GPU)
        .or_else(|| device_types.iter().position(|&t| t == DEVICE_TYPE_INTEGRATED_GPU))
        .ok_or_else(|| {
            format!(
                "no discrete or integrated GPU found (discovered {} device(s): {summary}); set DPW_VK_DEVICE=<idx> to select one",
                device_types.len()
            )
        })
}

fn enumerate_device_infos(gipa: FnGetInstanceProcAddr, instance: Handle) -> Result<Vec<VkDeviceInfo>, String> {
    let enum_pd: FnEnumeratePhysicalDevices = unsafe { inst_fn(gipa, instance, b"vkEnumeratePhysicalDevices\0")? };
    let get_props: FnGetPhysicalDeviceProperties = unsafe { inst_fn(gipa, instance, b"vkGetPhysicalDeviceProperties\0")? };
    let get_feats: FnGetPhysicalDeviceFeatures = unsafe { inst_fn(gipa, instance, b"vkGetPhysicalDeviceFeatures\0")? };
    let get_feats2: Option<FnGetPhysicalDeviceFeatures2> =
        unsafe { inst_fn(gipa, instance, b"vkGetPhysicalDeviceFeatures2\0").ok() };
    let get_mem: FnGetPhysicalDeviceMemoryProperties =
        unsafe { inst_fn(gipa, instance, b"vkGetPhysicalDeviceMemoryProperties\0")? };
    let get_qf: FnGetPhysicalDeviceQueueFamilyProperties =
        unsafe { inst_fn(gipa, instance, b"vkGetPhysicalDeviceQueueFamilyProperties\0")? };

    let mut count = 0u32;
    check("vkEnumeratePhysicalDevices", unsafe { enum_pd(instance, &mut count, null_mut()) })?;
    let mut pds = vec![null_mut(); count as usize];
    if count > 0 {
        check("vkEnumeratePhysicalDevices", unsafe { enum_pd(instance, &mut count, pds.as_mut_ptr()) })?;
    }
    pds.truncate(count as usize);

    let mut infos = Vec::with_capacity(pds.len());
    for (index, &pd) in pds.iter().enumerate() {
        let mut pr: PhysicalDeviceProperties = unsafe { core::mem::zeroed() };
        unsafe { get_props(pd, &mut pr) };
        let name = device_name_from_props(&pr);
        let api_version = api_version_tuple(pr.api_version);

        let mut feats: PhysicalDeviceFeatures = unsafe { core::mem::zeroed() };
        unsafe { get_feats(pd, &mut feats) };
        let shader_int64 = feats.flags[FEATURE_SHADER_INT64] != 0;

        let shader_int_dot = if pr.api_version >= VK_API_VERSION_1_3 {
            if let Some(gf2) = get_feats2 {
                let mut dot = ShaderIntegerDotProductFeatures {
                    s_type: ST_PHYSICAL_DEVICE_SHADER_INTEGER_DOT_PRODUCT_FEATURES,
                    p_next: null_mut(),
                    shader_integer_dot_product: 0,
                };
                let mut f2 = PhysicalDeviceFeatures2 {
                    s_type: ST_PHYSICAL_DEVICE_FEATURES_2,
                    p_next: &mut dot as *mut _ as *mut c_void,
                    features: PhysicalDeviceFeatures { flags: [0; 55] },
                };
                unsafe { gf2(pd, &mut f2) };
                dot.shader_integer_dot_product != 0
            } else {
                false
            }
        } else {
            false
        };

        let mut mem_props: MemoryProperties = unsafe { core::mem::zeroed() };
        unsafe { get_mem(pd, &mut mem_props) };
        let heap_count = (mem_props.memory_heap_count as usize).min(mem_props.memory_heaps.len());
        let vram_bytes = mem_props.memory_heaps[..heap_count]
            .iter()
            .filter(|h| h.flags & MEM_HEAP_DEVICE_LOCAL != 0)
            .map(|h| h.size)
            .fold(0u64, u64::saturating_add);

        let mut qn = 0u32;
        unsafe { get_qf(pd, &mut qn, null_mut()) };
        let mut qfs = vec![
            QueueFamilyProperties {
                queue_flags: 0,
                queue_count: 0,
                timestamp_valid_bits: 0,
                min_image_transfer_granularity: [0; 3],
            };
            qn as usize
        ];
        if qn > 0 {
            unsafe { get_qf(pd, &mut qn, qfs.as_mut_ptr()) };
        }
        let has_compute = qfs
            .iter()
            .take(qn as usize)
            .any(|q| q.queue_flags & QUEUE_COMPUTE_BIT != 0 && q.queue_count > 0);

        infos.push(VkDeviceInfo {
            index,
            name,
            device_type: pr.device_type,
            device_type_name: device_type_name(pr.device_type),
            api_version,
            vram_bytes,
            shader_int64,
            shader_int_dot,
            has_compute,
        });
    }
    Ok(infos)
}

/// Safely load the Vulkan loader, enumerate all physical devices with their features, VRAM, and
/// compute queue availability, destroy the temporary instance, and close the loader.
pub fn list_devices() -> Result<Vec<VkDeviceInfo>, String> {
    let lib = load_library()?;
    let res = (|| -> Result<Vec<VkDeviceInfo>, String> {
        let gipa: FnGetInstanceProcAddr = unsafe { sym(lib, b"vkGetInstanceProcAddr\0")? };
        let create_instance: FnCreateInstance = unsafe { inst_fn(gipa, null_mut(), b"vkCreateInstance\0")? };
        let app = ApplicationInfo {
            s_type: ST_APPLICATION_INFO,
            p_next: null(),
            p_application_name: b"dark-pouw\0".as_ptr() as *const c_char,
            application_version: 1,
            p_engine_name: b"dark-pouw\0".as_ptr() as *const c_char,
            engine_version: 1,
            api_version: VK_API_VERSION_1_3,
        };
        let ici = InstanceCreateInfo {
            s_type: ST_INSTANCE_CREATE_INFO,
            p_next: null(),
            flags: 0,
            p_application_info: &app,
            enabled_layer_count: 0,
            pp_enabled_layer_names: null(),
            enabled_extension_count: 0,
            pp_enabled_extension_names: null(),
        };
        let mut instance: Handle = null_mut();
        check("vkCreateInstance", unsafe { create_instance(&ici, null(), &mut instance) })?;
        let destroy_instance: FnDestroyInstance = unsafe { inst_fn(gipa, instance, b"vkDestroyInstance\0")? };
        let out = enumerate_device_infos(gipa, instance);
        unsafe { destroy_instance(instance, null()) };
        out
    })();
    unsafe { dlclose(lib) };
    res
}

impl VkCompute {
    /// Load the loader, pick a device, and build a compute pipeline from `spv` (entry `main`) with
    /// `n_bindings` storage buffers at set 0 and a `push_size`-byte push-constant block. `int_dot` enables the
    /// Vulkan 1.3 `shaderIntegerDotProduct` feature (device creation fails if the device lacks it).
    pub fn new(spv: &[u32], n_bindings: u32, push_size: u32, int_dot: bool) -> Result<Self, String> {
        if spv.first() != Some(&0x0723_0203) {
            return Err("not a SPIR-V module (bad magic)".into());
        }
        let mut me = Self::open(int_dot)?;
        let pipe = me.add_pipeline(spv, n_bindings, push_size)?;
        me.dset = me.alloc_set(pipe)?;
        Ok(me)
    }

    /// Load the loader and pick a device, with no pipeline yet ([`Self::add_pipeline`]).
    pub fn open(int_dot: bool) -> Result<Self, String> {
        let lib = load_library()?;
        let gipa: FnGetInstanceProcAddr = unsafe { sym(lib, b"vkGetInstanceProcAddr\0")? };
        let create_instance: FnCreateInstance = unsafe { inst_fn(gipa, null_mut(), b"vkCreateInstance\0")? };
        let app = ApplicationInfo {
            s_type: ST_APPLICATION_INFO,
            p_next: null(),
            p_application_name: b"dark-pouw\0".as_ptr() as *const c_char,
            application_version: 1,
            p_engine_name: b"dark-pouw\0".as_ptr() as *const c_char,
            engine_version: 1,
            api_version: VK_API_VERSION_1_3,
        };
        let ici = InstanceCreateInfo {
            s_type: ST_INSTANCE_CREATE_INFO,
            p_next: null(),
            flags: 0,
            p_application_info: &app,
            enabled_layer_count: 0,
            pp_enabled_layer_names: null(),
            enabled_extension_count: 0,
            pp_enabled_extension_names: null(),
        };
        let mut instance: Handle = null_mut();
        check("vkCreateInstance", unsafe { create_instance(&ici, null(), &mut instance) })?;
        let destroy_instance: FnDestroyInstance = unsafe { inst_fn(gipa, instance, b"vkDestroyInstance\0")? };
        let result = Self::with_instance(lib, gipa, instance, destroy_instance, int_dot);
        if result.is_err() {
            unsafe {
                destroy_instance(instance, null());
                dlclose(lib);
            }
        }
        result
    }

    fn with_instance(
        lib: *mut c_void, gipa: FnGetInstanceProcAddr, instance: Handle, destroy_instance: FnDestroyInstance, int_dot: bool,
    ) -> Result<Self, String> {
        let enum_pd: FnEnumeratePhysicalDevices = unsafe { inst_fn(gipa, instance, b"vkEnumeratePhysicalDevices\0")? };
        let get_props: FnGetPhysicalDeviceProperties = unsafe { inst_fn(gipa, instance, b"vkGetPhysicalDeviceProperties\0")? };
        let get_feats: FnGetPhysicalDeviceFeatures = unsafe { inst_fn(gipa, instance, b"vkGetPhysicalDeviceFeatures\0")? };
        let get_mem: FnGetPhysicalDeviceMemoryProperties =
            unsafe { inst_fn(gipa, instance, b"vkGetPhysicalDeviceMemoryProperties\0")? };
        let get_qf: FnGetPhysicalDeviceQueueFamilyProperties =
            unsafe { inst_fn(gipa, instance, b"vkGetPhysicalDeviceQueueFamilyProperties\0")? };
        let create_device: FnCreateDevice = unsafe { inst_fn(gipa, instance, b"vkCreateDevice\0")? };
        let gdpa: FnGetDeviceProcAddr = unsafe { inst_fn(gipa, instance, b"vkGetDeviceProcAddr\0")? };

        let mut count = 0u32;
        check("vkEnumeratePhysicalDevices", unsafe { enum_pd(instance, &mut count, null_mut()) })?;
        let mut pds = vec![null_mut(); count as usize];
        check("vkEnumeratePhysicalDevices", unsafe { enum_pd(instance, &mut count, pds.as_mut_ptr()) })?;
        pds.truncate(count as usize);
        if pds.is_empty() {
            return Err("no Vulkan physical devices".into());
        }
        let props: Vec<PhysicalDeviceProperties> = pds
            .iter()
            .map(|&pd| {
                let mut p: PhysicalDeviceProperties = unsafe { core::mem::zeroed() };
                unsafe { get_props(pd, &mut p) };
                p
            })
            .collect();
        let names: Vec<String> = props.iter().map(device_name_from_props).collect();
        let summary = || {
            let entries: Vec<(usize, &str, u32)> = props
                .iter()
                .enumerate()
                .map(|(i, p)| (i, names[i].as_str(), p.device_type))
                .collect();
            format_device_summary(&entries)
        };
        let forced = std::env::var("DPW_VK_DEVICE")
            .ok()
            .map(|s| s.parse::<usize>().map_err(|e| format!("DPW_VK_DEVICE: {e}")))
            .transpose()?;
        let device_types: Vec<u32> = props.iter().map(|p| p.device_type).collect();
        let idx = select_device_index(&device_types, forced, &summary())?;
        let pd = pds[idx];
        let pr = &props[idx];
        let device_name = names[idx].clone();
        let api_version = api_version_tuple(pr.api_version);

        let mut feats: PhysicalDeviceFeatures = unsafe { core::mem::zeroed() };
        unsafe { get_feats(pd, &mut feats) };
        if feats.flags[FEATURE_SHADER_INT64] == 0 {
            return Err(format!("{device_name}: shaderInt64 not supported"));
        }
        let mut enabled = PhysicalDeviceFeatures { flags: [0; 55] };
        enabled.flags[FEATURE_SHADER_INT64] = 1;

        let mut mem_props: MemoryProperties = unsafe { core::mem::zeroed() };
        unsafe { get_mem(pd, &mut mem_props) };
        let mut qn = 0u32;
        unsafe { get_qf(pd, &mut qn, null_mut()) };
        let mut qfs = vec![QueueFamilyProperties { queue_flags: 0, queue_count: 0, timestamp_valid_bits: 0, min_image_transfer_granularity: [0; 3] }; qn as usize];
        unsafe { get_qf(pd, &mut qn, qfs.as_mut_ptr()) };
        let qfi = qfs
            .iter()
            .position(|q| q.queue_flags & QUEUE_COMPUTE_BIT != 0 && q.queue_count > 0)
            .ok_or_else(|| format!("{device_name}: no compute queue"))? as u32;

        let prio = 1.0f32;
        let qci = DeviceQueueCreateInfo {
            s_type: ST_DEVICE_QUEUE_CREATE_INFO,
            p_next: null(),
            flags: 0,
            queue_family_index: qfi,
            queue_count: 1,
            p_queue_priorities: &prio,
        };
        if int_dot && pr.api_version < VK_API_VERSION_1_3 {
            return Err(format!("{device_name}: shaderIntegerDotProduct needs Vulkan 1.3, device reports {api_version:?}"));
        }
        let want_stats = std::env::var("DPW_VK_PIPELINE_STATS").is_ok_and(|v| v == "1");
        if want_stats {
            let enum_ext: FnEnumerateDeviceExtensionProperties = unsafe { inst_fn(gipa, instance, b"vkEnumerateDeviceExtensionProperties\0")? };
            let mut count = 0u32;
            check("vkEnumerateDeviceExtensionProperties", unsafe { enum_ext(pd, null(), &mut count, null_mut()) })?;
            let mut ext: Vec<ExtensionProperties> = (0..count).map(|_| ExtensionProperties { extension_name: [0; 256], spec_version: 0 }).collect();
            check("vkEnumerateDeviceExtensionProperties", unsafe { enum_ext(pd, null(), &mut count, ext.as_mut_ptr()) })?;
            let want = &EXT_PIPELINE_EXECUTABLE_PROPERTIES[..EXT_PIPELINE_EXECUTABLE_PROPERTIES.len() - 1];
            let has = ext[..count as usize].iter().any(|e| unsafe { std::ffi::CStr::from_ptr(e.extension_name.as_ptr()) }.to_bytes() == want);
            if !has {
                return Err(format!("DPW_VK_PIPELINE_STATS=1, but {device_name} has no VK_KHR_pipeline_executable_properties"));
            }
        }
        let mut exec_props = PipelineExecutablePropertiesFeatures {
            s_type: ST_PHYSICAL_DEVICE_PIPELINE_EXECUTABLE_PROPERTIES_FEATURES,
            p_next: null_mut(),
            pipeline_executable_info: 1,
        };
        let mut dot = ShaderIntegerDotProductFeatures {
            s_type: ST_PHYSICAL_DEVICE_SHADER_INTEGER_DOT_PRODUCT_FEATURES,
            p_next: if want_stats { &mut exec_props as *mut _ as *mut c_void } else { null_mut() },
            shader_integer_dot_product: 1,
        };
        let chain: *const c_void = match (int_dot, want_stats) {
            (true, _) => &mut dot as *mut _ as *const c_void,
            (false, true) => &mut exec_props as *mut _ as *const c_void,
            (false, false) => null(),
        };
        let ext_names = [EXT_PIPELINE_EXECUTABLE_PROPERTIES.as_ptr() as *const c_char];
        let dci = DeviceCreateInfo {
            s_type: ST_DEVICE_CREATE_INFO,
            p_next: chain,
            flags: 0,
            queue_create_info_count: 1,
            p_queue_create_infos: &qci,
            enabled_layer_count: 0,
            pp_enabled_layer_names: null(),
            enabled_extension_count: want_stats as u32,
            pp_enabled_extension_names: if want_stats { ext_names.as_ptr() } else { null() },
            p_enabled_features: &enabled,
        };
        let mut device: Handle = null_mut();
        check("vkCreateDevice", unsafe { create_device(pd, &dci, null(), &mut device) })?;
        let f = match Self::load_device_fns(gdpa, device) {
            Ok(f) => f,
            Err(e) => {
                if let Ok(dd) = unsafe { dev_fn::<FnDestroyDevice>(gdpa, device, b"vkDestroyDevice\0") } {
                    unsafe { dd(device, null()) };
                }
                return Err(e);
            }
        };
        let mut queue: Handle = null_mut();
        unsafe { (f.get_device_queue)(device, qfi, 0, &mut queue) };
        let get_stats = if want_stats {
            Some(unsafe { dev_fn::<FnGetPipelineExecutableStatistics>(gdpa, device, b"vkGetPipelineExecutableStatisticsKHR\0")? })
        } else {
            None
        };

        let mut me = Self {
            lib,
            instance,
            destroy_instance,
            device,
            queue,
            mem_props,
            f,
            pipes: Vec::new(),
            get_stats,
            dpool: 0,
            rpool: 0,
            rpool_used: 0,
            dset: 0,
            sets: std::collections::HashMap::new(),
            cpool: 0,
            cmd: null_mut(),
            fence: 0,
            staging: None,
            qpool: 0,
            ts_period_ns: f32::from_le_bytes(pr.limits[LIMIT_TIMESTAMP_PERIOD..LIMIT_TIMESTAMP_PERIOD + 4].try_into().unwrap()) as f64,
            ts_mask: u64::MAX,
            batch: None,
            profile_dispatches: false,
            max_shared_memory: u32::from_le_bytes(pr.limits[LIMIT_MAX_COMPUTE_SHARED..LIMIT_MAX_COMPUTE_SHARED + 4].try_into().unwrap()),
            readback: None,
            device_name,
            api_version,
            vendor_id: pr.vendor_id,
            device_id: pr.device_id,
        };
        // From here `Drop` releases whatever was created.
        me.init_pools(qfi)?;
        let bits = qfs[qfi as usize].timestamp_valid_bits;
        me.ts_mask = if bits >= 64 { u64::MAX } else { (1u64 << bits) - 1 };
        if bits >= 32 && me.ts_period_ns > 0.0 {
            let qci = QueryPoolCreateInfo {
                s_type: ST_QUERY_POOL_CREATE_INFO,
                p_next: null(),
                flags: 0,
                query_type: QUERY_TYPE_TIMESTAMP,
                query_count: MAX_QUERIES,
                pipeline_statistics: 0,
            };
            check("vkCreateQueryPool", unsafe { (me.f.create_query_pool)(me.device, &qci, null(), &mut me.qpool) })?;
        }
        Ok(me)
    }

    fn load_device_fns(g: FnGetDeviceProcAddr, d: Handle) -> Result<DeviceFns, String> {
        Ok(DeviceFns {
            destroy_device: dfn!(g, d, "vkDestroyDevice"),
            get_device_queue: dfn!(g, d, "vkGetDeviceQueue"),
            create_buffer: dfn!(g, d, "vkCreateBuffer"),
            destroy_buffer: dfn!(g, d, "vkDestroyBuffer"),
            get_buffer_memory_requirements: dfn!(g, d, "vkGetBufferMemoryRequirements"),
            allocate_memory: dfn!(g, d, "vkAllocateMemory"),
            free_memory: dfn!(g, d, "vkFreeMemory"),
            bind_buffer_memory: dfn!(g, d, "vkBindBufferMemory"),
            map_memory: dfn!(g, d, "vkMapMemory"),
            unmap_memory: dfn!(g, d, "vkUnmapMemory"),
            create_shader_module: dfn!(g, d, "vkCreateShaderModule"),
            destroy_shader_module: dfn!(g, d, "vkDestroyShaderModule"),
            create_descriptor_set_layout: dfn!(g, d, "vkCreateDescriptorSetLayout"),
            destroy_descriptor_set_layout: dfn!(g, d, "vkDestroyDescriptorSetLayout"),
            create_pipeline_layout: dfn!(g, d, "vkCreatePipelineLayout"),
            destroy_pipeline_layout: dfn!(g, d, "vkDestroyPipelineLayout"),
            create_compute_pipelines: dfn!(g, d, "vkCreateComputePipelines"),
            destroy_pipeline: dfn!(g, d, "vkDestroyPipeline"),
            create_descriptor_pool: dfn!(g, d, "vkCreateDescriptorPool"),
            destroy_descriptor_pool: dfn!(g, d, "vkDestroyDescriptorPool"),
            allocate_descriptor_sets: dfn!(g, d, "vkAllocateDescriptorSets"),
            update_descriptor_sets: dfn!(g, d, "vkUpdateDescriptorSets"),
            create_command_pool: dfn!(g, d, "vkCreateCommandPool"),
            destroy_command_pool: dfn!(g, d, "vkDestroyCommandPool"),
            allocate_command_buffers: dfn!(g, d, "vkAllocateCommandBuffers"),
            begin_command_buffer: dfn!(g, d, "vkBeginCommandBuffer"),
            end_command_buffer: dfn!(g, d, "vkEndCommandBuffer"),
            reset_command_buffer: dfn!(g, d, "vkResetCommandBuffer"),
            cmd_bind_pipeline: dfn!(g, d, "vkCmdBindPipeline"),
            cmd_bind_descriptor_sets: dfn!(g, d, "vkCmdBindDescriptorSets"),
            cmd_push_constants: dfn!(g, d, "vkCmdPushConstants"),
            cmd_dispatch: dfn!(g, d, "vkCmdDispatch"),
            cmd_copy_buffer: dfn!(g, d, "vkCmdCopyBuffer"),
            cmd_pipeline_barrier: dfn!(g, d, "vkCmdPipelineBarrier"),
            create_fence: dfn!(g, d, "vkCreateFence"),
            destroy_fence: dfn!(g, d, "vkDestroyFence"),
            reset_fences: dfn!(g, d, "vkResetFences"),
            wait_for_fences: dfn!(g, d, "vkWaitForFences"),
            queue_submit: dfn!(g, d, "vkQueueSubmit"),
            device_wait_idle: dfn!(g, d, "vkDeviceWaitIdle"),
            reset_descriptor_pool: dfn!(g, d, "vkResetDescriptorPool"),
            create_query_pool: dfn!(g, d, "vkCreateQueryPool"),
            destroy_query_pool: dfn!(g, d, "vkDestroyQueryPool"),
            cmd_reset_query_pool: dfn!(g, d, "vkCmdResetQueryPool"),
            cmd_write_timestamp: dfn!(g, d, "vkCmdWriteTimestamp"),
            get_query_pool_results: dfn!(g, d, "vkGetQueryPoolResults"),
        })
    }

    /// Build a compute pipeline from `spv` (entry `main`) with `n_bindings` storage buffers at set 0 and a
    /// `push_size`-byte push-constant block.
    pub fn add_pipeline(&mut self, spv: &[u32], n_bindings: u32, push_size: u32) -> Result<PipeId, String> {
        if spv.first() != Some(&0x0723_0203) {
            return Err("not a SPIR-V module (bad magic)".into());
        }
        let d = self.device;
        // Pushed first so `Drop` releases whatever was created if a later step fails.
        self.pipes.push(Pipe { shader: 0, dsl: 0, playout: 0, pipeline: 0, n_bindings, push_size });
        let id = self.pipes.len() - 1;
        let smci = ShaderModuleCreateInfo {
            s_type: ST_SHADER_MODULE_CREATE_INFO,
            p_next: null(),
            flags: 0,
            code_size: spv.len() * 4,
            p_code: spv.as_ptr(),
        };
        let mut shader = 0;
        check("vkCreateShaderModule", unsafe { (self.f.create_shader_module)(d, &smci, null(), &mut shader) })?;
        self.pipes[id].shader = shader;
        let bindings: Vec<DescriptorSetLayoutBinding> = (0..n_bindings)
            .map(|b| DescriptorSetLayoutBinding {
                binding: b,
                descriptor_type: DESC_STORAGE_BUFFER,
                descriptor_count: 1,
                stage_flags: STAGE_COMPUTE,
                p_immutable_samplers: null(),
            })
            .collect();
        let dslci = DescriptorSetLayoutCreateInfo {
            s_type: ST_DESCRIPTOR_SET_LAYOUT_CREATE_INFO,
            p_next: null(),
            flags: 0,
            binding_count: n_bindings,
            p_bindings: bindings.as_ptr(),
        };
        let mut dsl = 0;
        check("vkCreateDescriptorSetLayout", unsafe { (self.f.create_descriptor_set_layout)(d, &dslci, null(), &mut dsl) })?;
        self.pipes[id].dsl = dsl;
        let pcr = PushConstantRange { stage_flags: STAGE_COMPUTE, offset: 0, size: push_size };
        let plci = PipelineLayoutCreateInfo {
            s_type: ST_PIPELINE_LAYOUT_CREATE_INFO,
            p_next: null(),
            flags: 0,
            set_layout_count: 1,
            p_set_layouts: &dsl,
            push_constant_range_count: if push_size == 0 { 0 } else { 1 },
            p_push_constant_ranges: &pcr,
        };
        let mut playout = 0;
        check("vkCreatePipelineLayout", unsafe { (self.f.create_pipeline_layout)(d, &plci, null(), &mut playout) })?;
        self.pipes[id].playout = playout;
        let cpci = ComputePipelineCreateInfo {
            s_type: ST_COMPUTE_PIPELINE_CREATE_INFO,
            p_next: null(),
            flags: if self.get_stats.is_some() { PIPELINE_CREATE_CAPTURE_STATISTICS } else { 0 },
            stage: PipelineShaderStageCreateInfo {
                s_type: ST_PIPELINE_SHADER_STAGE_CREATE_INFO,
                p_next: null(),
                flags: 0,
                stage: STAGE_COMPUTE,
                module: shader,
                p_name: b"main\0".as_ptr() as *const c_char,
                p_specialization_info: null(),
            },
            layout: playout,
            base_pipeline_handle: 0,
            base_pipeline_index: -1,
        };
        let mut pipeline = 0;
        check("vkCreateComputePipelines", unsafe { (self.f.create_compute_pipelines)(d, 0, 1, &cpci, null(), &mut pipeline) })?;
        self.pipes[id].pipeline = pipeline;
        Ok(PipeId(id))
    }

    /// The driver's statistics of pipeline `id`'s compute executable (name, value), or an error when the
    /// device was not opened with `DPW_VK_PIPELINE_STATS=1`.
    pub fn pipeline_stats(&self, id: PipeId) -> Result<Vec<(String, String)>, String> {
        let f = self.get_stats.ok_or("pipeline statistics need DPW_VK_PIPELINE_STATS=1 when the device is opened")?;
        let info = PipelineExecutableInfo { s_type: ST_PIPELINE_EXECUTABLE_INFO, p_next: null(), pipeline: self.pipes[id.0].pipeline, executable_index: 0 };
        let mut count = 0u32;
        check("vkGetPipelineExecutableStatisticsKHR", unsafe { f(self.device, &info, &mut count, null_mut()) })?;
        let mut st: Vec<PipelineExecutableStatistic> = (0..count)
            .map(|_| PipelineExecutableStatistic { s_type: ST_PIPELINE_EXECUTABLE_STATISTIC, p_next: null_mut(), name: [0; 256], description: [0; 256], format: 0, value: 0 })
            .collect();
        check("vkGetPipelineExecutableStatisticsKHR", unsafe { f(self.device, &info, &mut count, st.as_mut_ptr()) })?;
        let text = |c: &[c_char; 256]| unsafe { std::ffi::CStr::from_ptr(c.as_ptr()) }.to_string_lossy().into_owned();
        Ok(st[..count as usize]
            .iter()
            .map(|x| {
                let v = match x.format {
                    0 => (x.value as u32 != 0).to_string(),
                    1 => (x.value as i64).to_string(),
                    3 => f64::from_bits(x.value).to_string(),
                    _ => x.value.to_string(),
                };
                (text(&x.name), v)
            })
            .collect())
    }

    fn init_pools(&mut self, qfi: u32) -> Result<(), String> {
        let d = self.device;
        let ps = DescriptorPoolSize { ty: DESC_STORAGE_BUFFER, descriptor_count: MAX_DESCRIPTORS };
        let dpci = DescriptorPoolCreateInfo {
            s_type: ST_DESCRIPTOR_POOL_CREATE_INFO,
            p_next: null(),
            flags: 0,
            max_sets: MAX_SETS,
            pool_size_count: 1,
            p_pool_sizes: &ps,
        };
        check("vkCreateDescriptorPool", unsafe { (self.f.create_descriptor_pool)(d, &dpci, null(), &mut self.rpool) })?;
        let ps0 = DescriptorPoolSize { ty: DESC_STORAGE_BUFFER, descriptor_count: 64 };
        let dpci0 = DescriptorPoolCreateInfo { max_sets: 1, p_pool_sizes: &ps0, ..dpci };
        check("vkCreateDescriptorPool", unsafe { (self.f.create_descriptor_pool)(d, &dpci0, null(), &mut self.dpool) })?;
        let cpi = CommandPoolCreateInfo {
            s_type: ST_COMMAND_POOL_CREATE_INFO,
            p_next: null(),
            flags: POOL_RESET_CMD,
            queue_family_index: qfi,
        };
        check("vkCreateCommandPool", unsafe { (self.f.create_command_pool)(d, &cpi, null(), &mut self.cpool) })?;
        let cbai = CommandBufferAllocateInfo {
            s_type: ST_COMMAND_BUFFER_ALLOCATE_INFO,
            p_next: null(),
            command_pool: self.cpool,
            level: 0,
            command_buffer_count: 1,
        };
        check("vkAllocateCommandBuffers", unsafe { (self.f.allocate_command_buffers)(d, &cbai, &mut self.cmd) })?;
        let fci = FenceCreateInfo { s_type: ST_FENCE_CREATE_INFO, p_next: null(), flags: 0 };
        check("vkCreateFence", unsafe { (self.f.create_fence)(d, &fci, null(), &mut self.fence) })?;
        Ok(())
    }

    fn alloc_set(&self, pipe: PipeId) -> Result<U64Handle, String> {
        self.alloc_set_in(self.dpool, pipe)
    }

    fn alloc_set_in(&self, pool: U64Handle, pipe: PipeId) -> Result<U64Handle, String> {
        let dsai = DescriptorSetAllocateInfo {
            s_type: ST_DESCRIPTOR_SET_ALLOCATE_INFO,
            p_next: null(),
            descriptor_pool: pool,
            descriptor_set_count: 1,
            p_set_layouts: &self.pipes[pipe.0].dsl,
        };
        let mut dset = 0;
        check("vkAllocateDescriptorSets", unsafe { (self.f.allocate_descriptor_sets)(self.device, &dsai, &mut dset) })?;
        Ok(dset)
    }

    fn write_set(&self, dset: U64Handle, bufs: &[&GpuBuffer]) {
        let infos: Vec<DescriptorBufferInfo> =
            bufs.iter().map(|b| DescriptorBufferInfo { buffer: b.buf, offset: 0, range: u64::MAX }).collect();
        let writes: Vec<WriteDescriptorSet> = infos
            .iter()
            .enumerate()
            .map(|(b, info)| WriteDescriptorSet {
                s_type: ST_WRITE_DESCRIPTOR_SET,
                p_next: null(),
                dst_set: dset,
                dst_binding: b as u32,
                dst_array_element: 0,
                descriptor_count: 1,
                descriptor_type: DESC_STORAGE_BUFFER,
                p_image_info: null(),
                p_buffer_info: info,
                p_texel_buffer_view: null(),
            })
            .collect();
        unsafe { (self.f.update_descriptor_sets)(self.device, writes.len() as u32, writes.as_ptr(), 0, null()) };
    }

    fn memory_type(&self, bits: u32, want: u32) -> Result<u32, String> {
        (0..self.mem_props.memory_type_count)
            .find(|&i| bits & (1 << i) != 0 && self.mem_props.memory_types[i as usize].property_flags & want == want)
            .ok_or_else(|| format!("no memory type with flags {want:#x} in mask {bits:#x}"))
    }

    fn raw_buffer(&self, size: u64, usage: u32, want: u32) -> Result<(U64Handle, U64Handle), String> {
        let bci = BufferCreateInfo {
            s_type: ST_BUFFER_CREATE_INFO,
            p_next: null(),
            flags: 0,
            size: size.max(16),
            usage,
            sharing_mode: 0,
            queue_family_index_count: 0,
            p_queue_family_indices: null(),
        };
        let mut buf = 0;
        check("vkCreateBuffer", unsafe { (self.f.create_buffer)(self.device, &bci, null(), &mut buf) })?;
        let mut req = MemoryRequirements::default();
        unsafe { (self.f.get_buffer_memory_requirements)(self.device, buf, &mut req) };
        let ty = match self.memory_type(req.memory_type_bits, want) {
            Ok(t) => t,
            Err(e) => {
                unsafe { (self.f.destroy_buffer)(self.device, buf, null()) };
                return Err(e);
            }
        };
        let mai = MemoryAllocateInfo { s_type: ST_MEMORY_ALLOCATE_INFO, p_next: null(), allocation_size: req.size, memory_type_index: ty };
        let mut mem = 0;
        let r = unsafe { (self.f.allocate_memory)(self.device, &mai, null(), &mut mem) };
        if r != VK_SUCCESS {
            unsafe { (self.f.destroy_buffer)(self.device, buf, null()) };
            return Err(format!("vkAllocateMemory({} bytes) failed: VkResult {r}", req.size));
        }
        let r = unsafe { (self.f.bind_buffer_memory)(self.device, buf, mem, 0) };
        if r != VK_SUCCESS {
            unsafe {
                (self.f.destroy_buffer)(self.device, buf, null());
                (self.f.free_memory)(self.device, mem, null());
            }
            return Err(format!("vkBindBufferMemory failed: VkResult {r}"));
        }
        Ok((buf, mem))
    }

    /// A device-local storage buffer of `size` bytes (rounded up to a multiple of 4).
    pub fn alloc(&self, size: u64) -> Result<GpuBuffer, String> {
        let size = size.div_ceil(4) * 4;
        let (buf, mem) = self.raw_buffer(size, BUF_STORAGE | BUF_TRANSFER_SRC | BUF_TRANSFER_DST, MEM_DEVICE_LOCAL)?;
        Ok(GpuBuffer { buf, mem, size })
    }

    pub fn free(&mut self, b: GpuBuffer) {
        if let Err(e) = self.flush() {
            // A buffer that pending work may still use must not be destroyed.
            panic!("submitting recorded work before freeing a buffer: {e}");
        }
        // Cached sets that name this buffer are dropped from the cache; their pool slots come back when `run`
        // resets the pool.
        self.sets.retain(|(_, key), _| !key.contains(&b.buf));
        unsafe {
            (self.f.destroy_buffer)(self.device, b.buf, null());
            (self.f.free_memory)(self.device, b.mem, null());
        }
    }

    fn free_staging(&self, s: Staging) {
        unsafe {
            core::ptr::write_bytes(s.ptr, 0, s.size as usize);
            (self.f.unmap_memory)(self.device, s.mem);
            (self.f.destroy_buffer)(self.device, s.buf, null());
            (self.f.free_memory)(self.device, s.mem, null());
        }
    }

    fn new_staging(&self, size: u64, read: bool) -> Result<Staging, String> {
        let size = size.max(1 << 20).next_power_of_two();
        let usage = BUF_TRANSFER_SRC | BUF_TRANSFER_DST;
        let plain = MEM_HOST_VISIBLE | MEM_HOST_COHERENT;
        let (buf, mem) = if read {
            self.raw_buffer(size, usage, plain | MEM_HOST_CACHED).or_else(|_| self.raw_buffer(size, usage, plain))?
        } else {
            self.raw_buffer(size, usage, plain)?
        };
        let mut ptr: *mut c_void = null_mut();
        let r = unsafe { (self.f.map_memory)(self.device, mem, 0, size, 0, &mut ptr) };
        if r != VK_SUCCESS {
            unsafe {
                (self.f.destroy_buffer)(self.device, buf, null());
                (self.f.free_memory)(self.device, mem, null());
            }
            return Err(format!("vkMapMemory failed: VkResult {r}"));
        }
        Ok(Staging { buf, mem, size, ptr: ptr as *mut u8 })
    }

    /// Makes the upload (`read = false`) or download (`read = true`) staging buffer at least `size` bytes.
    fn ensure_staging(&mut self, size: u64, read: bool) -> Result<(), String> {
        let cur = if read { &self.readback } else { &self.staging };
        if cur.as_ref().is_some_and(|s| s.size >= size) {
            return Ok(());
        }
        let old = if read { self.readback.take() } else { self.staging.take() };
        if let Some(s) = old {
            self.free_staging(s);
        }
        let st = self.new_staging(size, read)?;
        if read {
            self.readback = Some(st);
        } else {
            self.staging = Some(st);
        }
        Ok(())
    }

    fn begin(&self) -> Result<(), String> {
        check("vkResetCommandBuffer", unsafe { (self.f.reset_command_buffer)(self.cmd, 0) })?;
        let bi = CommandBufferBeginInfo { s_type: ST_COMMAND_BUFFER_BEGIN_INFO, p_next: null(), flags: 1, p_inheritance_info: null() };
        check("vkBeginCommandBuffer", unsafe { (self.f.begin_command_buffer)(self.cmd, &bi) })
    }

    fn submit_wait(&self) -> Result<(), String> {
        check("vkEndCommandBuffer", unsafe { (self.f.end_command_buffer)(self.cmd) })?;
        check("vkResetFences", unsafe { (self.f.reset_fences)(self.device, 1, &self.fence) })?;
        let si = SubmitInfo {
            s_type: ST_SUBMIT_INFO,
            p_next: null(),
            wait_semaphore_count: 0,
            p_wait_semaphores: null(),
            p_wait_dst_stage_mask: null(),
            command_buffer_count: 1,
            p_command_buffers: &self.cmd,
            signal_semaphore_count: 0,
            p_signal_semaphores: null(),
        };
        check("vkQueueSubmit", unsafe { (self.f.queue_submit)(self.queue, 1, &si, self.fence) })?;
        check("vkWaitForFences", unsafe { (self.f.wait_for_fences)(self.device, 1, &self.fence, 1, u64::MAX) })
    }

    fn barrier(&self, src_stage: u32, src: u32, dst_stage: u32, dst: u32) {
        let mb = MemoryBarrier { s_type: ST_MEMORY_BARRIER, p_next: null(), src_access_mask: src, dst_access_mask: dst };
        unsafe { (self.f.cmd_pipeline_barrier)(self.cmd, src_stage, dst_stage, 0, 1, &mb, 0, null(), 0, null()) };
    }

    /// Copy `data` into `dst` (through the staging buffer); returns after the copy completed.
    pub fn upload(&mut self, dst: &GpuBuffer, data: &[u8]) -> Result<(), String> {
        self.flush()?;
        let n = data.len() as u64;
        if n > dst.size {
            return Err(format!("upload of {n} bytes into a {}-byte buffer", dst.size));
        }
        let padded = n.div_ceil(4) * 4;
        self.ensure_staging(padded.max(4), false)?;
        let st = self.staging.as_ref().unwrap();
        unsafe {
            core::ptr::copy_nonoverlapping(data.as_ptr(), st.ptr, data.len());
            core::ptr::write_bytes(st.ptr.add(data.len()), 0, (padded - n) as usize);
        }
        let (sbuf, dbuf) = (st.buf, dst.buf);
        self.begin()?;
        let region = BufferCopy { src_offset: 0, dst_offset: 0, size: padded.max(4) };
        unsafe { (self.f.cmd_copy_buffer)(self.cmd, sbuf, dbuf, 1, &region) };
        self.barrier(PIPE_TRANSFER, ACC_TRANSFER_WRITE, PIPE_COMPUTE, ACC_SHADER_READ);
        self.submit_wait()
    }

    /// Copy the first `out.len()` bytes of `src` back to the host.
    pub fn download(&mut self, src: &GpuBuffer, out: &mut [u8]) -> Result<(), String> {
        self.flush()?;
        let n = out.len() as u64;
        if n > src.size {
            return Err(format!("download of {n} bytes from a {}-byte buffer", src.size));
        }
        let padded = n.div_ceil(4) * 4;
        self.ensure_staging(padded.max(4), true)?;
        let sbuf = self.readback.as_ref().unwrap().buf;
        self.begin()?;
        self.barrier(PIPE_COMPUTE, ACC_SHADER_WRITE, PIPE_TRANSFER, ACC_TRANSFER_READ);
        let region = BufferCopy { src_offset: 0, dst_offset: 0, size: padded.max(4) };
        unsafe { (self.f.cmd_copy_buffer)(self.cmd, src.buf, sbuf, 1, &region) };
        self.barrier(PIPE_TRANSFER, ACC_TRANSFER_WRITE, PIPE_HOST, ACC_HOST_READ);
        self.submit_wait()?;
        let st = self.readback.as_ref().unwrap();
        unsafe {
            core::ptr::copy_nonoverlapping(st.ptr, out.as_mut_ptr(), out.len());
        }
        Ok(())
    }

    /// Bind `bufs[b]` to binding `b` of pipeline 0's descriptor set (devices built by [`Self::new`]).
    pub fn bind(&self, bufs: &[&GpuBuffer]) -> Result<(), String> {
        let n_bindings = self.pipes.first().map_or(0, |p| p.n_bindings);
        if self.dset == 0 || bufs.len() != n_bindings as usize {
            return Err(format!("{} buffers for {} bindings", bufs.len(), n_bindings));
        }
        self.write_set(self.dset, bufs);
        Ok(())
    }

    fn submit_dispatch(&self, pipe: &Pipe, dset: U64Handle, push: &[u8], groups: [u32; 3]) -> Result<f64, String> {
        if push.len() != pipe.push_size as usize {
            return Err(format!("push block of {} bytes, pipeline expects {}", push.len(), pipe.push_size));
        }
        self.begin()?;
        unsafe {
            (self.f.cmd_bind_pipeline)(self.cmd, BIND_POINT_COMPUTE, pipe.pipeline);
            (self.f.cmd_bind_descriptor_sets)(self.cmd, BIND_POINT_COMPUTE, pipe.playout, 0, 1, &dset, 0, null());
            if pipe.push_size != 0 {
                (self.f.cmd_push_constants)(self.cmd, pipe.playout, STAGE_COMPUTE, 0, pipe.push_size, push.as_ptr() as *const c_void);
            }
            (self.f.cmd_dispatch)(self.cmd, groups[0], groups[1], groups[2]);
        }
        self.barrier(PIPE_COMPUTE, ACC_SHADER_WRITE, PIPE_COMPUTE | PIPE_TRANSFER, ACC_SHADER_READ | ACC_TRANSFER_READ);
        let t0 = std::time::Instant::now();
        self.submit_wait()?;
        Ok(t0.elapsed().as_secs_f64() * 1e3)
    }

    /// Dispatch a `gx x gy` grid of pipeline 0 with push constants `push`; returns the host wall time of
    /// submit + fence wait.
    pub fn dispatch(&self, push: &[u8], gx: u32, gy: u32) -> Result<f64, String> {
        let pipe = self.pipes.first().ok_or("no pipeline")?;
        self.submit_dispatch(pipe, self.dset, push, [gx, gy, 1])
    }

    /// Dispatch `groups` workgroups of `pipe` with `bufs[b]` at binding `b` and push constants `push`; returns
    /// the host wall time of submit + fence wait in milliseconds. Conservatively assumes all bindings may be
    /// written for batch hazard tracking; use [`Self::run_rw`] to enable concurrent overlap of independent
    /// dispatches across CUs.
    pub fn run(&mut self, pipe: PipeId, bufs: &[&GpuBuffer], push: &[u8], groups: [u32; 3]) -> Result<f64, String> {
        self.run_rw(pipe, bufs, u32::MAX, push, groups)
    }

    /// Dispatch `groups` workgroups of `pipe` with explicit `write_mask` (bit `b` is 1 iff binding `b` is
    /// written by the shader). In batch mode (`profile_dispatches == false`), compute barriers are emitted
    /// only when a true RAW, WAW, or WAR buffer hazard occurs against prior dispatches since the last barrier.
    pub fn run_rw(&mut self, pipe: PipeId, bufs: &[&GpuBuffer], write_mask: u32, push: &[u8], groups: [u32; 3]) -> Result<f64, String> {
        let n_bindings = self.pipes[pipe.0].n_bindings;
        if bufs.len() != n_bindings as usize {
            return Err(format!("{} buffers for {} bindings", bufs.len(), n_bindings));
        }
        if groups.contains(&0) {
            return Ok(0.0);
        }
        let handles: Vec<U64Handle> = bufs.iter().map(|b| b.buf).collect();
        let key = (pipe.0, handles.clone());
        let dset = match self.sets.get(&key) {
            Some(&s) => s,
            None => {
                if self.rpool_used == MAX_SETS {
                    // Recorded commands still name sets of this pool.
                    self.flush()?;
                    check("vkResetDescriptorPool", unsafe { (self.f.reset_descriptor_pool)(self.device, self.rpool, 0) })?;
                    self.sets.clear();
                    self.rpool_used = 0;
                }
                let s = self.alloc_set_in(self.rpool, pipe)?;
                self.rpool_used += 1;
                self.write_set(s, bufs);
                self.sets.insert(key, s);
                s
            }
        };
        if self.batch.is_some() {
            self.record_dispatch(pipe.0, dset, &handles, write_mask, push, groups)?;
            return Ok(0.0);
        }
        self.submit_dispatch(&self.pipes[pipe.0], dset, push, groups)
    }

    /// Starts recording: until [`Self::end_batch`], [`Self::run`] / [`Self::run_rw`] records instead of submitting.
    pub fn begin_batch(&mut self) -> Result<(), String> {
        if self.batch.is_some() {
            return Err("batch already open".into());
        }
        self.batch = Some(Batch { profile_dispatches: self.profile_dispatches, ..Batch::default() });
        Ok(())
    }

    /// Submits everything recorded since [`Self::begin_batch`], waits for it, and leaves batch mode.
    pub fn end_batch(&mut self) -> Result<BatchTimes, String> {
        self.flush()?;
        let b = self.batch.take().ok_or("no batch open")?;
        Ok(BatchTimes {
            dispatch_ms: b.times,
            gpu_ms: b.gpu_ms,
            barriers: b.barriers,
            wall_ms: b.wall_ms,
            submissions: b.submissions,
        })
    }

    fn record_dispatch(
        &mut self,
        pipe: usize,
        dset: U64Handle,
        handles: &[U64Handle],
        write_mask: u32,
        push: &[u8],
        groups: [u32; 3],
    ) -> Result<(), String> {
        let p = &self.pipes[pipe];
        if push.len() != p.push_size as usize {
            return Err(format!("push block of {} bytes, pipeline expects {}", push.len(), p.push_size));
        }
        let (pipeline, playout, push_size) = (p.pipeline, p.playout, p.push_size);
        let prof = self.batch.as_ref().unwrap().profile_dispatches;
        let needs_flush = self.batch.as_ref().is_some_and(|b| b.recording && prof && b.queries >= MAX_QUERIES);
        if needs_flush {
            self.flush()?;
        }
        let start = !self.batch.as_ref().unwrap().recording;
        if start {
            self.begin()?;
            if self.qpool != 0 {
                unsafe {
                    (self.f.cmd_reset_query_pool)(self.cmd, self.qpool, 0, if prof { MAX_QUERIES } else { 2 });
                    (self.f.cmd_write_timestamp)(self.cmd, PIPE_BOTTOM, self.qpool, 0);
                }
            }
            let b = self.batch.as_mut().unwrap();
            b.recording = true;
            b.queries = 1;
            b.pending = 0;
            b.written.clear();
            b.read.clear();
        }
        // Hazard detection: emit a compute barrier BEFORE this dispatch only if it reads a buffer
        // written since the last barrier (RAW), writes a buffer written since the last barrier (WAW),
        // or writes a buffer read since the last barrier (WAR).
        let need_barrier = {
            let b = self.batch.as_ref().unwrap();
            if prof {
                false // per-dispatch profiling already emits a post-dispatch barrier below
            } else {
                handles.iter().enumerate().any(|(idx, &h)| {
                    let is_write = idx < 32 && ((write_mask >> idx) & 1) != 0;
                    b.written.contains(&h) || (is_write && b.read.contains(&h))
                })
            }
        };
        if need_barrier {
            self.barrier(PIPE_COMPUTE, ACC_SHADER_WRITE, PIPE_COMPUTE, ACC_SHADER_READ | ACC_SHADER_WRITE);
            let b = self.batch.as_mut().unwrap();
            b.written.clear();
            b.read.clear();
            b.barriers += 1;
        }
        unsafe {
            (self.f.cmd_bind_pipeline)(self.cmd, BIND_POINT_COMPUTE, pipeline);
            (self.f.cmd_bind_descriptor_sets)(self.cmd, BIND_POINT_COMPUTE, playout, 0, 1, &dset, 0, null());
            if push_size != 0 {
                (self.f.cmd_push_constants)(self.cmd, playout, STAGE_COMPUTE, 0, push_size, push.as_ptr() as *const c_void);
            }
            (self.f.cmd_dispatch)(self.cmd, groups[0], groups[1], groups[2]);
        }
        if prof {
            self.barrier(PIPE_COMPUTE, ACC_SHADER_WRITE, PIPE_COMPUTE | PIPE_TRANSFER, ACC_SHADER_READ | ACC_SHADER_WRITE | ACC_TRANSFER_READ);
            let b = self.batch.as_mut().unwrap();
            if self.qpool != 0 {
                unsafe { (self.f.cmd_write_timestamp)(self.cmd, PIPE_BOTTOM, self.qpool, b.queries) };
            }
            b.queries += 1;
            b.barriers += 1;
            b.pending += 1;
        } else {
            let b = self.batch.as_mut().unwrap();
            for (idx, &h) in handles.iter().enumerate() {
                let is_write = idx < 32 && ((write_mask >> idx) & 1) != 0;
                if is_write {
                    if !b.written.contains(&h) {
                        b.written.push(h);
                    }
                } else if !b.read.contains(&h) {
                    b.read.push(h);
                }
            }
            b.pending += 1;
        }
        Ok(())
    }

    /// Submits and waits for whatever the open batch has recorded, keeping the batch open so callers can
    /// bound per-submission execution time (preventing GPU watchdog resets on large multi-block workloads)
    /// while preserving cumulative [`BatchTimes`] accounting.
    pub fn flush_batch(&mut self) -> Result<(), String> {
        self.flush()
    }

    /// Submits and waits for whatever the open batch has recorded (no-op outside a batch or when nothing is
    /// recorded); the batch stays open.
    fn flush(&mut self) -> Result<(), String> {
        let Some(b) = self.batch.as_ref() else { return Ok(()) };
        if !b.recording {
            return Ok(());
        }
        let (prof, mut queries, pending) = (b.profile_dispatches, b.queries, b.pending);
        if !prof {
            // Make all written compute outputs visible to subsequent transfers/submissions, and capture
            // one end-of-submission GPU timestamp.
            self.barrier(PIPE_COMPUTE, ACC_SHADER_WRITE, PIPE_COMPUTE | PIPE_TRANSFER, ACC_SHADER_READ | ACC_SHADER_WRITE | ACC_TRANSFER_READ);
            if self.qpool != 0 {
                unsafe { (self.f.cmd_write_timestamp)(self.cmd, PIPE_BOTTOM, self.qpool, 1) };
                queries = 2;
            }
        }
        let t0 = std::time::Instant::now();
        let res = self.submit_wait();
        let wall = t0.elapsed().as_secs_f64() * 1e3;
        let b = self.batch.as_mut().unwrap();
        b.recording = false;
        b.written.clear();
        b.read.clear();
        b.wall_ms += wall;
        b.submissions += 1;
        res?;
        if self.qpool != 0 && queries >= 2 {
            let mut ts = vec![0u64; queries as usize];
            check("vkGetQueryPoolResults", unsafe {
                (self.f.get_query_pool_results)(
                    self.device,
                    self.qpool,
                    0,
                    queries,
                    ts.len() * 8,
                    ts.as_mut_ptr() as *mut c_void,
                    8,
                    QUERY_RESULT_64 | QUERY_RESULT_WAIT,
                )
            })?;
            let period = self.ts_period_ns;
            let mask = self.ts_mask;
            let b = self.batch.as_mut().unwrap();
            let total_ms = (ts[queries as usize - 1].wrapping_sub(ts[0]) & mask) as f64 * period * 1e-6;
            b.gpu_ms += total_ms;
            if prof {
                b.times.reserve(pending as usize);
                b.times.extend(ts.windows(2).map(|w| (w[1].wrapping_sub(w[0]) & mask) as f64 * period * 1e-6));
            }
        } else if prof {
            let b = self.batch.as_mut().unwrap();
            b.times.reserve(pending as usize);
            b.times.extend(std::iter::repeat_n(f64::NAN, pending as usize));
        }
        Ok(())
    }
}


impl Drop for VkCompute {
    fn drop(&mut self) {
        let d = self.device;
        unsafe {
            let idle = (self.f.device_wait_idle)(d) == VK_SUCCESS;
            if idle {
                for s in [self.staging.take(), self.readback.take()].into_iter().flatten() {
                    self.free_staging(s);
                }
                if self.qpool != 0 {
                    (self.f.destroy_query_pool)(d, self.qpool, null());
                }
                if self.fence != 0 {
                    (self.f.destroy_fence)(d, self.fence, null());
                }
                if self.cpool != 0 {
                    (self.f.destroy_command_pool)(d, self.cpool, null());
                }
                if self.rpool != 0 {
                    (self.f.destroy_descriptor_pool)(d, self.rpool, null());
                }
                if self.dpool != 0 {
                    (self.f.destroy_descriptor_pool)(d, self.dpool, null());
                }
                for p in &self.pipes {
                    if p.pipeline != 0 {
                        (self.f.destroy_pipeline)(d, p.pipeline, null());
                    }
                    if p.playout != 0 {
                        (self.f.destroy_pipeline_layout)(d, p.playout, null());
                    }
                    if p.dsl != 0 {
                        (self.f.destroy_descriptor_set_layout)(d, p.dsl, null());
                    }
                    if p.shader != 0 {
                        (self.f.destroy_shader_module)(d, p.shader, null());
                    }
                }
                (self.f.destroy_device)(d, null());
                (self.destroy_instance)(self.instance, null());
                dlclose(self.lib);
            }
            // If the device did not go idle its memory may still be in use; leave it to process exit.
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn device_info_formatting_and_type_names() {
        assert_eq!(device_type_name(0), "other");
        assert_eq!(device_type_name(1), "integrated");
        assert_eq!(device_type_name(2), "discrete");
        assert_eq!(device_type_name(3), "virtual");
        assert_eq!(device_type_name(4), "cpu");
        assert_eq!(device_type_name(99), "unknown");

        let d0 = VkDeviceInfo {
            index: 0,
            name: "GPU Alpha".to_string(),
            device_type: DEVICE_TYPE_DISCRETE_GPU,
            device_type_name: device_type_name(DEVICE_TYPE_DISCRETE_GPU),
            api_version: (1, 3, 296),
            vram_bytes: 24 * 1024 * 1024 * 1024,
            shader_int64: true,
            shader_int_dot: true,
            has_compute: true,
        };
        assert_eq!(
            d0.to_string(),
            "[0] GPU Alpha (discrete, Vulkan 1.3.296, 24576 MiB VRAM, int64=true, int_dot=true, compute=true)"
        );

        let d1 = VkDeviceInfo {
            index: 1,
            name: "Software Rasterizer".to_string(),
            device_type: DEVICE_TYPE_CPU,
            device_type_name: device_type_name(DEVICE_TYPE_CPU),
            api_version: (1, 2, 0),
            vram_bytes: 0,
            shader_int64: true,
            shader_int_dot: false,
            has_compute: true,
        };
        assert_eq!(
            d1.to_string(),
            "[1] Software Rasterizer (cpu, Vulkan 1.2.0, 0 MiB VRAM, int64=true, int_dot=false, compute=true)"
        );

        let summary = format_device_summary(&[
            (d0.index, d0.name.as_str(), d0.device_type),
            (d1.index, d1.name.as_str(), d1.device_type),
        ]);
        assert_eq!(summary, "[0] GPU Alpha (discrete), [1] Software Rasterizer (cpu)");
        assert_eq!(format_device_summary(&[]), "none");
        assert_eq!(api_version_tuple(VK_API_VERSION_1_3), (1, 3, 0));
    }

    #[test]
    fn device_selection_prefers_discrete_falls_back_to_integrated_and_honors_override() {
        // Discrete GPU preferred even when an integrated GPU appears earlier.
        assert_eq!(
            select_device_index(&[DEVICE_TYPE_INTEGRATED_GPU, DEVICE_TYPE_DISCRETE_GPU], None, "sum").unwrap(),
            1
        );
        // Integrated GPU (e.g. APU) cleanly selected when no discrete GPU is present, skipping CPU rasterizers.
        assert_eq!(
            select_device_index(&[DEVICE_TYPE_CPU, DEVICE_TYPE_INTEGRATED_GPU], None, "sum").unwrap(),
            1
        );
        assert_eq!(
            select_device_index(&[DEVICE_TYPE_INTEGRATED_GPU], None, "sum").unwrap(),
            0
        );
        // Software CPU-only devices are not auto-selected unless explicitly overridden.
        let err = select_device_index(&[DEVICE_TYPE_CPU], None, "[0] llvmpipe (cpu)").unwrap_err();
        assert!(err.contains("no discrete or integrated GPU found"), "{err}");
        // Explicit DPW_VK_DEVICE override selects any valid index and rejects out-of-range indices.
        assert_eq!(select_device_index(&[DEVICE_TYPE_CPU, DEVICE_TYPE_INTEGRATED_GPU], Some(0), "sum").unwrap(), 0);
        let oob = select_device_index(&[DEVICE_TYPE_INTEGRATED_GPU], Some(2), "[0] APU (integrated)").unwrap_err();
        assert!(oob.contains("DPW_VK_DEVICE=2 out of range"), "{oob}");
    }
}
