//! Raw Vulkan 1.2 compute FFI over the system loader, adapted from an earlier runtime (struct layouts
//! with their size assertions, loader policy, memory-type selection), reduced to what a
//! synchronous storage-buffer compute job needs. Every `unsafe` call of the crate lives here.

use core::ffi::{c_char, c_void};
use core::mem::{MaybeUninit, size_of};
use core::ptr::{null, null_mut};

use crate::VulkanError;

#[cfg(not(windows))]
#[cfg_attr(target_os = "linux", link(name = "dl"))]
unsafe extern "C" {
    fn dlopen(filename: *const c_char, flags: i32) -> *mut c_void;
    #[link_name = "dlsym"]
    fn loader_symbol(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
    #[link_name = "dlclose"]
    fn close_loader(handle: *mut c_void) -> i32;
}

#[cfg(not(windows))]
unsafe fn open_loader(path: &std::ffi::OsStr) -> *mut c_void {
    const RTLD_NOW: i32 = 2;
    let Ok(name) = std::ffi::CString::new(path.as_encoded_bytes()) else { return null_mut() };
    // SAFETY: the name is NUL-terminated and lives through the call.
    unsafe { dlopen(name.as_ptr(), RTLD_NOW) }
}

#[cfg(windows)]
#[link(name = "kernel32")]
unsafe extern "system" {
    #[link_name = "LoadLibraryExW"]
    fn load_library(name: *const u16, file: *mut c_void, flags: u32) -> *mut c_void;
    #[link_name = "GetProcAddress"]
    fn loader_symbol(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
    #[link_name = "FreeLibrary"]
    fn close_loader(handle: *mut c_void) -> i32;
}

#[cfg(windows)]
unsafe fn open_loader(path: &std::ffi::OsStr) -> *mut c_void {
    use std::os::windows::ffi::OsStrExt;
    const LOAD_LIBRARY_SEARCH_SYSTEM32: u32 = 0x800;
    const LOAD_LIBRARY_SEARCH_DLL_LOAD_DIR: u32 = 0x100;
    // Search only System32 for the stock loader. An absolute override can have sibling DLLs.
    let mut flags = LOAD_LIBRARY_SEARCH_SYSTEM32;
    if std::path::Path::new(path).is_absolute() {
        flags |= LOAD_LIBRARY_SEARCH_DLL_LOAD_DIR;
    }
    let name: Vec<u16> = path.encode_wide().chain([0]).collect();
    // SAFETY: paths originate in the environment or literals and have no interior NUL.
    unsafe { load_library(name.as_ptr(), null_mut(), flags) }
}

unsafe extern "C" {
    fn atexit(f: extern "C" fn()) -> i32;
}

/// `DSIG_VK_PROF`: device milliseconds and dispatches per `(kernel, mode)` (the first push word)
/// over every engine of the process, from a timestamp before and after each dispatch, printed to
/// stderr at exit (a device service's engine is never dropped).
type KernelProfile = std::collections::BTreeMap<(usize, u32), (u64, f64)>;
static PROFILE: std::sync::Mutex<Option<KernelProfile>> = std::sync::Mutex::new(None);

fn profiling_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| {
        let on = std::env::var_os("DSIG_VK_PROF").is_some();
        if on {
            *PROFILE.lock().unwrap_or_else(|e| e.into_inner()) = Some(KernelProfile::new());
            // SAFETY: registers a plain function with the C runtime once.
            unsafe { atexit(print_profile) };
        }
        on
    })
}

extern "C" fn print_profile() {
    use std::io::Write as _;
    let guard = PROFILE.lock().unwrap_or_else(|e| e.into_inner());
    let Some(m) = guard.as_ref() else { return };
    let total: f64 = m.values().map(|v| v.1).sum();
    let _ = writeln!(std::io::stderr().lock(), "[vk-prof] {total:.3} ms in {} dispatches", m.values().map(|v| v.0).sum::<u64>());
    let mut rows: Vec<_> = m.iter().collect();
    rows.sort_by(|a, b| b.1.1.total_cmp(&a.1.1));
    for ((k, mode), (n, ms)) in rows {
        let _ = writeln!(std::io::stderr().lock(), "[vk-prof] kernel {k:>3} mode {mode:>3}  {n:>7} dispatches  {ms:>10.3} ms");
    }
}

const VK_SUCCESS: i32 = 0;
const VK_INCOMPLETE: i32 = 5;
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
const VK_STRUCTURE_TYPE_MAPPED_MEMORY_RANGE: u32 = 6;
const VK_STRUCTURE_TYPE_FENCE_CREATE_INFO: u32 = 8;
const VK_STRUCTURE_TYPE_QUERY_POOL_CREATE_INFO: u32 = 11;
const VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO: u32 = 12;
const VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO: u32 = 16;
const VK_STRUCTURE_TYPE_PIPELINE_CACHE_CREATE_INFO: u32 = 17;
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
const VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_2_FEATURES: u32 = 51;
const VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_FEATURES_2: u32 = 1_000_059_000;
const VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_ID_PROPERTIES: u32 = 1_000_071_004;
const VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2: u32 = 1_000_059_001;
const VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_MAINTENANCE_3_PROPERTIES: u32 = 1_000_168_000;
const VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SUBGROUP_PROPERTIES: u32 = 1_000_094_000;
const VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SUBGROUP_SIZE_CONTROL_PROPERTIES: u32 = 1_000_225_000;
const VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_REQUIRED_SUBGROUP_SIZE_CREATE_INFO: u32 = 1_000_225_001;
const VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SUBGROUP_SIZE_CONTROL_FEATURES_EXT: u32 = 1_000_225_002;
const VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_COOPERATIVE_MATRIX_FEATURES_KHR: u32 = 1_000_506_000;
const VK_STRUCTURE_TYPE_COOPERATIVE_MATRIX_PROPERTIES_KHR: u32 = 1_000_506_001;
const VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_COOPERATIVE_MATRIX_PROPERTIES_KHR: u32 = 1_000_506_002;

// All subgroup kernels together use BASIC, VOTE, ARITHMETIC, BALLOT and SHUFFLE.
const SUBGROUP_OPS: u32 = 0x01 | 0x02 | 0x04 | 0x08 | 0x10;

const VK_PIPELINE_SHADER_STAGE_CREATE_REQUIRE_FULL_SUBGROUPS_BIT: u32 = 2;
const VK_COMPONENT_TYPE_SINT8_KHR: u32 = 3;
const VK_COMPONENT_TYPE_SINT32_KHR: u32 = 5;
const VK_SCOPE_SUBGROUP_KHR: u32 = 3;

const VK_PHYSICAL_DEVICE_TYPE_INTEGRATED_GPU: u32 = 1;
const VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU: u32 = 2;
const VK_PHYSICAL_DEVICE_TYPE_VIRTUAL_GPU: u32 = 3;
const VK_INSTANCE_CREATE_ENUMERATE_PORTABILITY_BIT_KHR: u32 = 1;

const VK_QUEUE_COMPUTE_BIT: u32 = 2;
const VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT: u32 = 1;
const VK_MEMORY_HEAP_DEVICE_LOCAL_BIT: u32 = 1;
const VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT: u32 = 2;
const VK_MEMORY_PROPERTY_HOST_COHERENT_BIT: u32 = 4;
const VK_MEMORY_PROPERTY_HOST_CACHED_BIT: u32 = 8;
const VK_MEMORY_PROPERTY_DEVICE_COHERENT_BIT_AMD: u32 = 64;
const VK_MEMORY_PROPERTY_DEVICE_UNCACHED_BIT_AMD: u32 = 128;

const VK_BUFFER_USAGE_TRANSFER_SRC_BIT: u32 = 1;
const VK_BUFFER_USAGE_TRANSFER_DST_BIT: u32 = 2;
const VK_BUFFER_USAGE_STORAGE_BUFFER_BIT: u32 = 32;
const VK_SHARING_MODE_EXCLUSIVE: u32 = 0;
const VK_SHADER_STAGE_COMPUTE_BIT: u32 = 32;
const VK_DESCRIPTOR_TYPE_STORAGE_BUFFER: u32 = 7;
const VK_PIPELINE_BIND_POINT_COMPUTE: u32 = 1;
const VK_COMMAND_BUFFER_LEVEL_PRIMARY: u32 = 0;
const VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT: u32 = 1;
const VK_QUERY_TYPE_TIMESTAMP: u32 = 2;
const VK_QUERY_RESULT_64_BIT: u32 = 1;
const VK_QUERY_RESULT_WAIT_BIT: u32 = 2;

const VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT: u32 = 2048;
const VK_PIPELINE_STAGE_TRANSFER_BIT: u32 = 4096;
const VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT: u32 = 8192;
const VK_PIPELINE_STAGE_HOST_BIT: u32 = 16384;
const VK_ACCESS_SHADER_READ_BIT: u32 = 32;
const VK_ACCESS_SHADER_WRITE_BIT: u32 = 64;
const VK_ACCESS_TRANSFER_READ_BIT: u32 = 2048;
const VK_ACCESS_TRANSFER_WRITE_BIT: u32 = 4096;
const VK_ACCESS_HOST_READ_BIT: u32 = 8192;

const FEATURE_SHADER_INT64_INDEX: usize = 40;
pub(crate) const MAX_SETS: u32 = 1024;
pub(crate) const MAX_BINDINGS: usize = 8;
/// The offset of every binding is a multiple of this, the most a device may ask for
/// (`minStorageBufferOffsetAlignment` is at most 256).
pub(crate) const BINDING_ALIGN: u64 = 256;
pub(crate) const PUSH_BYTES: usize = 32;

/// The existing eight kernel words followed by the logical group count at byte 32.
/// The GLSL declaration has an explicit offset, including in shorter push blocks.
#[repr(C)]
struct DispatchPush {
    args: [u8; PUSH_BYTES],
    groups: u32,
}
const _: () = assert!(size_of::<DispatchPush>() == 36);

/// A row-major grid for shaders/include/dispatch.glsl. Bound both axes by the
/// Vulkan portable minimum so even the last padding group's index fits in u32.
/// Use the fewest rows, then the narrowest width that holds all real groups.
fn dispatch_grid(groups: u32, max_x: u32, max_y: u32) -> Result<(u32, u32), VulkanError> {
    let width = max_x.min(65_535);
    let limit = width * max_y.min(65_535);
    if groups == 0 {
        return Ok((0, 1));
    }
    if groups > limit {
        return Err(VulkanError::TooLarge { bytes: groups.into(), limit: limit.into() });
    }
    let y = groups.div_ceil(width);
    Ok((groups.div_ceil(y), y))
}

type VkInstance = *mut c_void;
type VkPhysicalDevice = *mut c_void;
type VkDevice = *mut c_void;
type VkQueue = *mut c_void;
type VkCommandBuffer = *mut c_void;
type VkBuffer = u64;
type VkDeviceMemory = u64;
type VkShaderModule = u64;
type VkPipelineCache = u64;
type VkDescriptorSetLayout = u64;
type VkPipelineLayout = u64;
type VkPipeline = u64;
type VkDescriptorPool = u64;
type VkDescriptorSet = u64;
type VkCommandPool = u64;
type VkFence = u64;
type VkQueryPool = u64;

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
struct VkPhysicalDeviceProperties {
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
const _: () = assert!(size_of::<VkPhysicalDeviceProperties>() == 824);

impl VkPhysicalDeviceProperties {
    /// A `u32` / `f32` field of `VkPhysicalDeviceLimits` by its byte offset in that struct.
    fn limit_u32(&self, offset: usize) -> u32 {
        let mut b = [0u8; 4];
        b.copy_from_slice(&self.limits_and_sparse[offset..offset + 4]);
        u32::from_ne_bytes(b)
    }
    fn max_storage_buffer_range(&self) -> u32 {
        self.limit_u32(28)
    }
    fn max_compute_shared_memory(&self) -> u32 {
        self.limit_u32(216)
    }
    fn max_compute_work_group_count_x(&self) -> u32 {
        self.limit_u32(220)
    }
    fn timestamp_period(&self) -> f32 {
        f32::from_bits(self.limit_u32(424))
    }
    fn name(&self) -> String {
        let end = self.device_name.iter().position(|&b| b == 0).unwrap_or(256);
        String::from_utf8_lossy(&self.device_name[..end]).into_owned()
    }
}

#[repr(C)]
#[derive(Clone, Copy)]
struct VkPhysicalDeviceFeatures {
    flags: [u32; 55],
}
const _: () = assert!(size_of::<VkPhysicalDeviceFeatures>() == 220);

#[repr(C)]
struct VkPhysicalDeviceFeatures2 {
    s_type: u32,
    _pad0: u32,
    p_next: *mut c_void,
    features: VkPhysicalDeviceFeatures,
    _pad1: u32,
}
const _: () = assert!(size_of::<VkPhysicalDeviceFeatures2>() == 240);

#[repr(C)]
struct VkPhysicalDeviceVulkan12Features {
    s_type: u32,
    _pad0: u32,
    p_next: *mut c_void,
    // 47 `VkBool32` flags followed by a padding word at offsets 16..208:
    //   idx 2  (off 24): storageBuffer8BitAccess
    //   idx 8  (off 48): shaderInt8
    //   idx 41 (off 180): vulkanMemoryModel
    //   idx 42 (off 184): vulkanMemoryModelDeviceScope
    flags: [u32; 48],
}
const _: () = assert!(size_of::<VkPhysicalDeviceVulkan12Features>() == 208);

const VK12_STORAGE_BUFFER_8BIT: usize = 2;
const VK12_SHADER_INT8: usize = 8;
const VK12_VULKAN_MEMORY_MODEL: usize = 41;
const VK12_VULKAN_MEMORY_MODEL_DEVICE_SCOPE: usize = 42;

#[repr(C)]
struct VkPhysicalDeviceSubgroupSizeControlFeaturesEXT {
    s_type: u32,
    _pad0: u32,
    p_next: *mut c_void,
    subgroup_size_control: u32,
    compute_full_subgroups: u32,
}
const _: () = assert!(size_of::<VkPhysicalDeviceSubgroupSizeControlFeaturesEXT>() == 24);

#[repr(C)]
struct VkPhysicalDeviceProperties2 {
    s_type: u32,
    _pad0: u32,
    p_next: *mut c_void,
    properties: VkPhysicalDeviceProperties,
}
const _: () = assert!(size_of::<VkPhysicalDeviceProperties2>() == 840);

#[repr(C)]
struct VkPhysicalDeviceIDProperties {
    s_type: u32,
    _pad0: u32,
    p_next: *mut c_void,
    device_uuid: [u8; 16],
    driver_uuid: [u8; 16],
    device_luid: [u8; 8],
    device_node_mask: u32,
    device_luid_valid: u32,
}
const _: () = assert!(size_of::<VkPhysicalDeviceIDProperties>() == 64);

#[repr(C)]
struct VkPhysicalDeviceMaintenance3Properties {
    s_type: u32,
    _pad0: u32,
    p_next: *mut c_void,
    max_per_set_descriptors: u32,
    _pad1: u32,
    max_memory_allocation_size: u64,
}
const _: () = assert!(size_of::<VkPhysicalDeviceMaintenance3Properties>() == 32);

#[repr(C)]
struct VkPhysicalDeviceSubgroupProperties {
    s_type: u32,
    _pad0: u32,
    p_next: *mut c_void,
    subgroup_size: u32,
    supported_stages: u32,
    supported_operations: u32,
    quad_operations_in_all_stages: u32,
}
const _: () = assert!(size_of::<VkPhysicalDeviceSubgroupProperties>() == 32);

#[repr(C)]
struct VkPhysicalDeviceCooperativeMatrixPropertiesKHR {
    s_type: u32,
    _pad0: u32,
    p_next: *mut c_void,
    cooperative_matrix_supported_stages: u32,
    _pad1: u32,
}
const _: () = assert!(size_of::<VkPhysicalDeviceCooperativeMatrixPropertiesKHR>() == 24);

#[repr(C)]
struct VkPhysicalDeviceSubgroupSizeControlProperties {
    s_type: u32,
    _pad0: u32,
    p_next: *mut c_void,
    min_subgroup_size: u32,
    max_subgroup_size: u32,
    max_compute_workgroup_subgroups: u32,
    required_subgroup_size_stages: u32,
}
const _: () = assert!(size_of::<VkPhysicalDeviceSubgroupSizeControlProperties>() == 32);

#[repr(C)]
struct VkPhysicalDeviceCooperativeMatrixFeaturesKHR {
    s_type: u32,
    _pad0: u32,
    p_next: *mut c_void,
    cooperative_matrix: u32,
    cooperative_matrix_robust_buffer_access: u32,
}
const _: () = assert!(size_of::<VkPhysicalDeviceCooperativeMatrixFeaturesKHR>() == 24);

#[repr(C)]
#[derive(Clone, Copy)]
struct VkCooperativeMatrixPropertiesKHR {
    s_type: u32,
    _pad0: u32,
    p_next: *mut c_void,
    m_size: u32,
    n_size: u32,
    k_size: u32,
    a_type: u32,
    b_type: u32,
    c_type: u32,
    result_type: u32,
    saturating_accumulation: u32,
    scope: u32,
    _pad1: u32,
}
const _: () = assert!(size_of::<VkCooperativeMatrixPropertiesKHR>() == 56);

#[repr(C)]
struct VkPipelineShaderStageRequiredSubgroupSizeCreateInfo {
    s_type: u32,
    _pad0: u32,
    p_next: *const c_void,
    required_subgroup_size: u32,
    _pad1: u32,
}
const _: () = assert!(size_of::<VkPipelineShaderStageRequiredSubgroupSizeCreateInfo>() == 24);

#[repr(C)]
#[derive(Clone, Copy)]
struct VkMemoryType {
    property_flags: u32,
    heap_index: u32,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct VkMemoryHeap {
    size: u64,
    flags: u32,
    _pad: u32,
}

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
struct VkPipelineCacheCreateInfo {
    s_type: u32,
    p_next: *const c_void,
    flags: u32,
    initial_data_size: usize,
    p_initial_data: *const c_void,
}
const _: () = assert!(size_of::<VkPipelineCacheCreateInfo>() == 40);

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

#[repr(C)]
struct VkMappedMemoryRange {
    s_type: u32,
    p_next: *const c_void,
    memory: VkDeviceMemory,
    offset: u64,
    size: u64,
}
const _: () = assert!(size_of::<VkMappedMemoryRange>() == 40);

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

#[repr(C)]
struct VkQueryPoolCreateInfo {
    s_type: u32,
    p_next: *const c_void,
    flags: u32,
    query_type: u32,
    query_count: u32,
    pipeline_statistics: u32,
}
const _: () = assert!(size_of::<VkQueryPoolCreateInfo>() == 32);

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

type PfnVoid = Option<unsafe extern "system" fn()>;
type PfnGetInstanceProcAddr = unsafe extern "system" fn(VkInstance, *const c_char) -> PfnVoid;
type PfnGetDeviceProcAddr = unsafe extern "system" fn(VkDevice, *const c_char) -> PfnVoid;
type PfnDestroyInstance = unsafe extern "system" fn(VkInstance, *const c_void);

#[repr(C)]
#[derive(Clone, Copy)]
struct ExtensionProperties {
    name: [u8; 256],
    version: u32,
}

macro_rules! device_fns {
    ($($field:ident : $name:literal => fn($($arg:ty),*) $(-> $ret:ty)?;)*) => {
        struct DeviceFns {
            $($field: unsafe extern "system" fn($($arg),*) $(-> $ret)?,)*
        }
        impl DeviceFns {
            unsafe fn load(gdpa: PfnGetDeviceProcAddr, device: VkDevice) -> Result<Self, VulkanError> {
                Ok(Self { $($field: unsafe { load_fn(|n| gdpa(device, n), $name)? },)* })
            }
        }
    };
}

device_fns! {
    destroy_device: c"vkDestroyDevice" => fn(VkDevice, *const c_void);
    get_device_queue: c"vkGetDeviceQueue" => fn(VkDevice, u32, u32, *mut VkQueue);
    create_buffer: c"vkCreateBuffer" => fn(VkDevice, *const VkBufferCreateInfo, *const c_void, *mut VkBuffer) -> i32;
    destroy_buffer: c"vkDestroyBuffer" => fn(VkDevice, VkBuffer, *const c_void);
    get_buffer_memory_requirements: c"vkGetBufferMemoryRequirements" => fn(VkDevice, VkBuffer, *mut VkMemoryRequirements);
    allocate_memory: c"vkAllocateMemory" => fn(VkDevice, *const VkMemoryAllocateInfo, *const c_void, *mut VkDeviceMemory) -> i32;
    free_memory: c"vkFreeMemory" => fn(VkDevice, VkDeviceMemory, *const c_void);
    map_memory: c"vkMapMemory" => fn(VkDevice, VkDeviceMemory, u64, u64, u32, *mut *mut c_void) -> i32;
    unmap_memory: c"vkUnmapMemory" => fn(VkDevice, VkDeviceMemory);
    flush_mapped: c"vkFlushMappedMemoryRanges" => fn(VkDevice, u32, *const VkMappedMemoryRange) -> i32;
    invalidate_mapped: c"vkInvalidateMappedMemoryRanges" => fn(VkDevice, u32, *const VkMappedMemoryRange) -> i32;
    bind_buffer_memory: c"vkBindBufferMemory" => fn(VkDevice, VkBuffer, VkDeviceMemory, u64) -> i32;
    create_shader_module: c"vkCreateShaderModule" => fn(VkDevice, *const VkShaderModuleCreateInfo, *const c_void, *mut VkShaderModule) -> i32;
    destroy_shader_module: c"vkDestroyShaderModule" => fn(VkDevice, VkShaderModule, *const c_void);
    create_pipeline_cache: c"vkCreatePipelineCache" => fn(VkDevice, *const VkPipelineCacheCreateInfo, *const c_void, *mut VkPipelineCache) -> i32;
    destroy_pipeline_cache: c"vkDestroyPipelineCache" => fn(VkDevice, VkPipelineCache, *const c_void);
    get_pipeline_cache_data: c"vkGetPipelineCacheData" => fn(VkDevice, VkPipelineCache, *mut usize, *mut c_void) -> i32;
    create_descriptor_set_layout: c"vkCreateDescriptorSetLayout" => fn(VkDevice, *const VkDescriptorSetLayoutCreateInfo, *const c_void, *mut VkDescriptorSetLayout) -> i32;
    destroy_descriptor_set_layout: c"vkDestroyDescriptorSetLayout" => fn(VkDevice, VkDescriptorSetLayout, *const c_void);
    create_pipeline_layout: c"vkCreatePipelineLayout" => fn(VkDevice, *const VkPipelineLayoutCreateInfo, *const c_void, *mut VkPipelineLayout) -> i32;
    destroy_pipeline_layout: c"vkDestroyPipelineLayout" => fn(VkDevice, VkPipelineLayout, *const c_void);
    create_compute_pipelines: c"vkCreateComputePipelines" => fn(VkDevice, VkPipelineCache, u32, *const VkComputePipelineCreateInfo, *const c_void, *mut VkPipeline) -> i32;
    destroy_pipeline: c"vkDestroyPipeline" => fn(VkDevice, VkPipeline, *const c_void);
    create_descriptor_pool: c"vkCreateDescriptorPool" => fn(VkDevice, *const VkDescriptorPoolCreateInfo, *const c_void, *mut VkDescriptorPool) -> i32;
    destroy_descriptor_pool: c"vkDestroyDescriptorPool" => fn(VkDevice, VkDescriptorPool, *const c_void);
    reset_descriptor_pool: c"vkResetDescriptorPool" => fn(VkDevice, VkDescriptorPool, u32) -> i32;
    allocate_descriptor_sets: c"vkAllocateDescriptorSets" => fn(VkDevice, *const VkDescriptorSetAllocateInfo, *mut VkDescriptorSet) -> i32;
    update_descriptor_sets: c"vkUpdateDescriptorSets" => fn(VkDevice, u32, *const VkWriteDescriptorSet, u32, *const c_void);
    create_command_pool: c"vkCreateCommandPool" => fn(VkDevice, *const VkCommandPoolCreateInfo, *const c_void, *mut VkCommandPool) -> i32;
    destroy_command_pool: c"vkDestroyCommandPool" => fn(VkDevice, VkCommandPool, *const c_void);
    reset_command_pool: c"vkResetCommandPool" => fn(VkDevice, VkCommandPool, u32) -> i32;
    allocate_command_buffers: c"vkAllocateCommandBuffers" => fn(VkDevice, *const VkCommandBufferAllocateInfo, *mut VkCommandBuffer) -> i32;
    begin_command_buffer: c"vkBeginCommandBuffer" => fn(VkCommandBuffer, *const VkCommandBufferBeginInfo) -> i32;
    end_command_buffer: c"vkEndCommandBuffer" => fn(VkCommandBuffer) -> i32;
    cmd_copy_buffer: c"vkCmdCopyBuffer" => fn(VkCommandBuffer, VkBuffer, VkBuffer, u32, *const VkBufferCopy);
    cmd_fill_buffer: c"vkCmdFillBuffer" => fn(VkCommandBuffer, VkBuffer, u64, u64, u32);
    cmd_bind_pipeline: c"vkCmdBindPipeline" => fn(VkCommandBuffer, u32, VkPipeline);
    cmd_bind_descriptor_sets: c"vkCmdBindDescriptorSets" => fn(VkCommandBuffer, u32, VkPipelineLayout, u32, u32, *const VkDescriptorSet, u32, *const u32);
    cmd_push_constants: c"vkCmdPushConstants" => fn(VkCommandBuffer, VkPipelineLayout, u32, u32, u32, *const c_void);
    cmd_dispatch: c"vkCmdDispatch" => fn(VkCommandBuffer, u32, u32, u32);
    cmd_pipeline_barrier: c"vkCmdPipelineBarrier" => fn(VkCommandBuffer, u32, u32, u32, u32, *const VkMemoryBarrier, u32, *const c_void, u32, *const c_void);
    create_fence: c"vkCreateFence" => fn(VkDevice, *const VkFenceCreateInfo, *const c_void, *mut VkFence) -> i32;
    destroy_fence: c"vkDestroyFence" => fn(VkDevice, VkFence, *const c_void);
    reset_fences: c"vkResetFences" => fn(VkDevice, u32, *const VkFence) -> i32;
    wait_for_fences: c"vkWaitForFences" => fn(VkDevice, u32, *const VkFence, u32, u64) -> i32;
    queue_submit: c"vkQueueSubmit" => fn(VkQueue, u32, *const VkSubmitInfo, VkFence) -> i32;
    device_wait_idle: c"vkDeviceWaitIdle" => fn(VkDevice) -> i32;
    create_query_pool: c"vkCreateQueryPool" => fn(VkDevice, *const VkQueryPoolCreateInfo, *const c_void, *mut VkQueryPool) -> i32;
    destroy_query_pool: c"vkDestroyQueryPool" => fn(VkDevice, VkQueryPool, *const c_void);
    cmd_reset_query_pool: c"vkCmdResetQueryPool" => fn(VkCommandBuffer, VkQueryPool, u32, u32);
    cmd_write_timestamp: c"vkCmdWriteTimestamp" => fn(VkCommandBuffer, u32, VkQueryPool, u32);
    get_query_pool_results: c"vkGetQueryPoolResults" => fn(VkDevice, VkQueryPool, u32, u32, usize, *mut c_void, u64, u32) -> i32;
}

/// Resolve `name` through `get` and reinterpret it as the function pointer type `F`.
unsafe fn load_fn<F: Copy>(get: impl Fn(*const c_char) -> PfnVoid, name: &'static core::ffi::CStr) -> Result<F, VulkanError> {
    match get(name.as_ptr()) {
        Some(ptr) => {
            assert_eq!(size_of::<F>(), size_of::<unsafe extern "system" fn()>());
            // SAFETY: `F` is an `extern "system"` function pointer type with the signature the
            // Vulkan registry gives `name`; both are pointer-sized.
            Ok(unsafe { core::mem::transmute_copy(&ptr) })
        }
        None => Err(VulkanError::SymbolMissing(name.to_str().unwrap_or("?"))),
    }
}

fn check(op: &'static str, code: i32) -> Result<(), VulkanError> {
    if code == VK_SUCCESS { Ok(()) } else { Err(VulkanError::Vk { op, code }) }
}

fn find_memory_type(props: &VkPhysicalDeviceMemoryProperties, bits: u32, required: u32, preferred: u32) -> Option<u32> {
    let count = (props.memory_type_count as usize).min(32);
    let ok = |i: usize, want: u32| {
        bits & (1 << i) != 0
            && props.memory_types[i].property_flags & want == want
            // The deviceCoherentMemory feature is not enabled on this device.
            && props.memory_types[i].property_flags & (VK_MEMORY_PROPERTY_DEVICE_COHERENT_BIT_AMD | VK_MEMORY_PROPERTY_DEVICE_UNCACHED_BIT_AMD) == 0
    };
    // Readback prefers cached + coherent, then cached (with explicit cache management).
    if required == VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT
        && let Some(i) = (0..count).find(|&i| ok(i, required | preferred | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT))
    {
        return Some(i as u32);
    }
    (0..count)
        .find(|&i| ok(i, required | preferred))
        .or_else(|| (0..count).find(|&i| ok(i, required)))
        .map(|i| i as u32)
}

/// What a physical device offers; filled at [`Engine::open`].
#[derive(Clone, Debug)]
pub struct DeviceInfo {
    pub name: String,
    pub api_version: (u32, u32, u32),
    pub driver_version: u32,
    pub vendor_id: u32,
    pub device_id: u32,
    pub pipeline_cache_uuid: [u8; 16],
    pub device_type: &'static str,
    /// Nanoseconds per timestamp tick, `None` if the compute queue cannot time.
    pub timestamp_period_ns: Option<f64>,
    pub max_compute_shared_memory: u32,
    /// Bytes of the largest storage buffer the engine makes: the lesser of what one descriptor may
    /// bind (`maxStorageBufferRange`) and what one allocation may hold (`maxMemoryAllocationSize`).
    /// A longer table is several buffers ([`crate::tiles`]).
    pub max_storage_buffer_range: u32,
    pub max_work_group_count_x: u32,
    pub max_work_group_count_y: u32,
    pub max_work_group_count_z: u32,
    /// The default size. Kernels requiring full subgroups request exactly 32.
    pub subgroup_size: u32,
    pub min_subgroup_size: u32,
    pub max_subgroup_size: u32,
    /// Zero if neither core nor extension size control is available.
    pub max_compute_workgroup_subgroups: u32,
    /// Bytes of the largest device-local memory heap (the card's VRAM).
    pub device_local_bytes: u64,
    /// The device supports the subgroup operations and full 32-lane groups required here,
    /// through core Vulkan 1.3 or `VK_EXT_subgroup_size_control`.
    pub has_subgroup_size_control_32: bool,
    /// True iff the device supports `VK_KHR_cooperative_matrix` `16x16x16` `s8 x s8 -> s32`
    /// non-saturating subgroup WMMA with `shaderInt8`, `storageBuffer8BitAccess`, and size-32
    /// subgroup size control.
    pub has_coopmat_int8: bool,
    pub loader: String,
}

/// Kernel creation descriptor passed into [`Engine::open`].
#[derive(Clone, Copy)]
pub(crate) struct KernelSpec<'a> {
    pub words: &'a [u32],
    pub bindings: usize,
    pub required_subgroup_size: Option<u32>,
    pub requires_subgroup_size_32: bool,
    pub requires_coopmat_int8: bool,
}

/// Our Vulkan 1.2 modules each have a single entry point with a literal LocalSize.
fn local_size(words: &[u32]) -> Option<[u32; 3]> {
    let mut code = words.get(5..)?;
    while let Some(&header) = code.first() {
        let count = (header >> 16) as usize;
        if count == 0 {
            return None;
        }
        let instruction = code.get(..count)?;
        if header & 0xffff == 16 && count == 6 && instruction[2] == 17 {
            // OpExecutionMode %main LocalSize x y z
            return Some([instruction[3], instruction[4], instruction[5]]);
        }
        code = &code[count..];
    }
    None
}

/// Aggregate the actual modules before considering a device. VUID 02757 concerns X alone.
/// VUID 02756 caps the total number of invocations by size times maxComputeWorkgroupSubgroups.
#[derive(Default)]
struct KernelLimits {
    dims: [u32; 3],
    invocations: u32,
    subgroups: u32,
    bindings: u32,
}

impl KernelLimits {
    fn include(&mut self, spec: &KernelSpec<'_>) -> Option<()> {
        let [x, y, z] = local_size(spec.words)?;
        let n = x.checked_mul(y)?.checked_mul(z)?;
        if n == 0 || !(1..=MAX_BINDINGS).contains(&spec.bindings) || spec.required_subgroup_size != spec.requires_subgroup_size_32.then_some(32) {
            return None;
        }
        if spec.requires_subgroup_size_32 {
            if !x.is_multiple_of(32) {
                return None;
            }
            self.subgroups = self.subgroups.max(n / 32);
        }
        self.invocations = self.invocations.max(n);
        self.bindings = self.bindings.max(spec.bindings as u32);
        for (limit, dim) in self.dims.iter_mut().zip([x, y, z]) {
            *limit = (*limit).max(dim);
        }
        Some(())
    }

    fn fits(&self, props: &VkPhysicalDeviceProperties) -> bool {
        // sidecar_ecfft_tile_fp25519 holds 1024 eight-limb values in workgroup memory.
        props.max_compute_shared_memory() >= 32 * 1024
            && props.limit_u32(32) >= size_of::<DispatchPush>() as u32 // maxPushConstantsSize
            && props.limit_u32(76) >= self.bindings // maxPerStageDescriptorStorageBuffers
            && props.limit_u32(108) >= self.bindings // maxDescriptorSetStorageBuffers
            && props.limit_u32(232) >= self.invocations // maxComputeWorkGroupInvocations
            && self.dims.iter().enumerate().all(|(i, &d)| props.limit_u32(236 + 4 * i) >= d)
    }
}

#[derive(Default)]
struct SubgroupSupport {
    size: u32,
    min: u32,
    max: u32,
    max_groups: u32,
    enable_ext: bool,
    full_32: bool,
}

/// A compiled compute kernel: its pipeline and the number of storage-buffer bindings.
struct Pipeline {
    module: VkShaderModule,
    layout: VkPipelineLayout,
    pipeline: VkPipeline,
    bindings: usize,
}

/// A device-local storage buffer.
#[derive(Clone, Copy)]
pub(crate) struct RawBuffer {
    pub buffer: VkBuffer,
    memory: VkDeviceMemory,
    pub size: u64,
    pub logical_size: u64,
    /// The account its bytes are charged to, 0 for none ([`Engine::open_account`]).
    owner: u64,
    /// The caller of `Device::buffer` that asked for it.
    site: &'static core::panic::Location<'static>,
}

impl RawBuffer {
    fn check_range(&self, offset: u64, len: u64) -> Result<(), VulkanError> {
        if offset.checked_add(len).is_some_and(|end| end <= self.logical_size) {
            Ok(())
        } else {
            Err(VulkanError::OutOfBounds)
        }
    }
}

/// Where an engine's time and device memory went, over every job so far.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct EngineMeter {
    /// Jobs run ([`Engine::run_with`]).
    pub jobs: u64,
    /// Wall nanoseconds inside `run_with`: staging copies, recording, the device's work, the
    /// reads of the downloads and the staging wipe.
    pub run_ns: u64,
    /// Wall nanoseconds during which the queue held a submission of this engine: from a job's
    /// first submission (a ring slot's, else the job's own) to its fence, and the wipes of
    /// released buffers. The device is busy or idle-waiting on a transfer for all of it.
    pub submitted_ns: u64,
    /// Device-local bytes allocated now (idle pool buffers included), and the most at once.
    pub vram_bytes: u64,
    pub vram_peak: u64,
    /// Bytes of caches (idle pool buffers, [`DeviceCache`] holders) given back to make room for
    /// an allocation.
    pub evicted_bytes: u64,
}

/// A holder of device memory kept for reuse between proofs (resident twiddle domains) that
/// lives in the part of the device no account reserves, and gives it back when an allocation
/// needs the room. Registered on an engine by [`Device::add_cache`](crate::Device::add_cache),
/// held weakly.
pub(crate) trait DeviceCache {
    /// Bytes [`Self::evict`] could give back now.
    fn evictable(&self) -> u64;
    /// Drop held buffers not in use, least recently used first, until `need` bytes are released
    /// or nothing more can be; return the bytes released.
    fn evict(&self, need: u64) -> u64;
}

/// Device bytes reserved for one phase of a prover and the bytes allocated for it
/// ([`Engine::open_account`]): every buffer acquired while the account is current is charged to
/// it until released, and no allocation may take it past its estimate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Account {
    pub phase: &'static str,
    pub estimate: u64,
    pub used: u64,
    pub peak: u64,
}

/// Key of a resident object shared by the phases of every prover (a sidecar twiddle domain).
pub type SharedKey = (&'static str, usize);

/// The open accounts, the one charged now, and the shared objects open phases hold.
#[derive(Default)]
struct Budget {
    open: std::collections::HashMap<u64, Account>,
    next: u64,
    current: u64,
    /// Sums over `open` of the estimates and of the bytes used.
    reserved: u64,
    used: u64,
    pins: std::collections::HashMap<SharedKey, usize>,
    /// `DSIG_VK_VRAM_TRACE`: each open account's live buffers and, at its peak, its bytes by the
    /// site that asked for them.
    trace: Option<std::collections::HashMap<u64, AccountTrace>>,
}

type Site = &'static core::panic::Location<'static>;

#[derive(Default)]
struct AccountTrace {
    live: std::collections::HashMap<VkBuffer, (Site, u64)>,
    at_peak: Vec<(Site, u64, u32)>,
    /// Every site's live bytes and buffers now and the most of each at once.
    sites: std::collections::HashMap<Site, [u64; 4]>,
    /// The most bytes charged at once and every site's most since the last mark
    /// ([`Engine::trace_mark`]).
    mark_peak: u64,
    mark_sites: std::collections::HashMap<Site, u64>,
}

impl AccountTrace {
    fn add(&mut self, buffer: VkBuffer, site: Site, size: u64, used: u64) {
        self.live.insert(buffer, (site, size));
        let e = self.sites.entry(site).or_default();
        e[0] += size;
        e[1] += 1;
        e[2] = e[2].max(e[0]);
        e[3] = e[3].max(e[1]);
        let m = self.mark_sites.entry(site).or_default();
        *m = (*m).max(e[0]);
        self.mark_peak = self.mark_peak.max(used);
    }

    fn remove(&mut self, buffer: VkBuffer) {
        if let Some((site, size)) = self.live.remove(&buffer) {
            let e = self.sites.entry(site).or_default();
            e[0] -= size;
            e[1] -= 1;
        }
    }

    fn snapshot(&mut self) {
        let mut by: std::collections::HashMap<&'static core::panic::Location<'static>, (u64, u32)> = std::collections::HashMap::new();
        for &(site, size) in self.live.values() {
            let e = by.entry(site).or_default();
            e.0 += size;
            e.1 += 1;
        }
        self.at_peak = by.into_iter().map(|(s, (b, n))| (s, b, n)).collect();
        self.at_peak.sort_unstable_by_key(|&(_, b, _)| std::cmp::Reverse(b));
    }
}

fn vram_trace_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("DSIG_VK_VRAM_TRACE").is_some_and(|v| v != "0"))
}

const VK_ERROR_OUT_OF_DEVICE_MEMORY: i32 = -2;

/// Bytes of device memory the engine lets its buffers take: the device-local heap less a 64th
/// (200 MB of a 12.9 GB card) for the driver's own objects (pipelines, descriptor and command
/// pools, query pools), which it allocates there outside this accounting.
fn capacity_of(heap: u64) -> u64 {
    heap - heap / 64
}

/// Bytes of the buffer [`Engine::acquire_buffer`] allocates for `need` bytes on a device whose
/// largest storage buffer is `limit`: 4 KiB at least, powers of two below 32 MiB, multiples of
/// 4 MiB above.
pub(crate) fn bucket_of(need: u64, limit: u64) -> u64 {
    if need <= 4096 {
        4096
    } else if need >= (32 << 20) {
        need.next_multiple_of(4 << 20).min(limit)
    } else {
        need.next_power_of_two().min(limit)
    }
}

/// Idle buffers kept for reuse: a cache in the unreserved part of the device, given back
/// (oldest first) whenever an allocation needs the room.
struct BufferPool {
    free: Vec<RawBuffer>,
    free_bytes: u64,
}

struct Staging {
    buffer: VkBuffer,
    memory: VkDeviceMemory,
    size: u64,
    mapped: *mut u8,
    coherent: bool,
    /// Bytes `[0, dirty)` of the mapping may still hold a job's uploads or downloads.
    dirty: u64,
}

/// Bytes per task of the pool when the host fills or wipes the staging mapping: one thread copies
/// a few GB/s, so an 84 MB upload took tens of milliseconds before the device saw a byte.
const HOST_COPY_CHUNK: usize = 1 << 21;

/// `dst.copy_from_slice(src)` split across the pool in [`HOST_COPY_CHUNK`] pieces.
fn host_copy(src: &[u8], dst: &mut [u8]) {
    dsig_field::par::for_each_chunk_mut(dst, HOST_COPY_CHUNK, |off, chunk| chunk.copy_from_slice(&src[off..off + chunk.len()]));
}

impl Staging {
    const EMPTY: Self = Self { buffer: 0, memory: 0, size: 0, mapped: null_mut(), coherent: true, dirty: 0 };

    // The mapping owns a dedicated allocation. A whole-allocation range is valid for
    // every nonCoherentAtomSize and cannot overlap the concurrently read upload ring.
    fn range(&self) -> VkMappedMemoryRange {
        VkMappedMemoryRange { s_type: VK_STRUCTURE_TYPE_MAPPED_MEMORY_RANGE, p_next: null(), memory: self.memory, offset: 0, size: VK_WHOLE_SIZE }
    }

    /// # Safety
    /// This dedicated allocation is mapped on `d` and idle on the device.
    unsafe fn flush(&self, d: VkDevice, f: &DeviceFns) -> Result<(), VulkanError> {
        if !self.coherent && self.dirty != 0 {
            check("vkFlushMappedMemoryRanges", unsafe { (f.flush_mapped)(d, 1, &self.range()) })?;
        }
        Ok(())
    }

    /// Zero the bytes a job left in the host-visible mapping (uploaded witness words, downloaded
    /// results), so they do not outlive the job that needed them.
    ///
    /// # Safety
    /// No submission may be using the staging buffer, and no slice into it may be live.
    unsafe fn wipe(&mut self, d: VkDevice, f: &DeviceFns) -> Result<(), VulkanError> {
        if self.dirty > 0 && !self.mapped.is_null() {
            // SAFETY: `mapped` covers `size >= dirty` bytes of host-visible memory owned by us.
            let dirty = unsafe { core::slice::from_raw_parts_mut(self.mapped, self.dirty.min(self.size) as usize) };
            dsig_field::par::for_each_chunk_mut(dirty, HOST_COPY_CHUNK, |_, chunk| chunk.fill(0));
            core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
            // Unmapping does not flush a non-coherent allocation.
            unsafe { self.flush(d, f)? };
        }
        self.dirty = 0;
        Ok(())
    }
}

/// Slots of the upload ring and the bytes of each.
const RING_SLOTS: usize = 4;
const RING_SLOT_BYTES: u64 = 32 << 20;
/// A job whose leading uploads reach this many bytes streams them through the ring.
const RING_MIN_BYTES: u64 = 16 << 20;

/// The upload ring: a job's leading uploads go to the device a slot at a time, each slot copied by
/// its own submission while the host fills the next, instead of the whole upload copied into the
/// staging buffer before one submission (host copy, then transfer, then wipe, one after another).
/// A slot is refilled only after its fence; the bytes the job left in the slots are wiped once its
/// work has finished ([`RingGuard`]), as the staging buffer's are.
struct Ring {
    buffer: VkBuffer,
    memory: VkDeviceMemory,
    mapped: *mut u8,
    pools: [VkCommandPool; RING_SLOTS],
    cmds: [VkCommandBuffer; RING_SLOTS],
    fences: [VkFence; RING_SLOTS],
    /// Submitted and its fence not yet waited for.
    busy: [bool; RING_SLOTS],
    /// Bytes `[0, dirty)` of the slot hold a job's uploads.
    dirty: [u64; RING_SLOTS],
    next: usize,
}

impl Ring {
    const EMPTY: Self = Self {
        buffer: 0,
        memory: 0,
        mapped: null_mut(),
        pools: [0; RING_SLOTS],
        cmds: [null_mut(); RING_SLOTS],
        fences: [0; RING_SLOTS],
        busy: [false; RING_SLOTS],
        dirty: [0; RING_SLOTS],
        next: 0,
    };
}

/// Waits for every ring submission and wipes the ring's dirty bytes, on every exit of a job that
/// used the ring.
struct RingGuard<'a> {
    ring: std::cell::RefMut<'a, Ring>,
    device: VkDevice,
    fns: &'a DeviceFns,
}

impl Drop for RingGuard<'_> {
    fn drop(&mut self) {
        let r = &mut *self.ring;
        // SAFETY: the fences and mapping belong to this engine; the host touches a slot only after
        // its submission finished.
        unsafe {
            for k in 0..RING_SLOTS {
                if r.busy[k] {
                    if (self.fns.wait_for_fences)(self.device, 1, &r.fences[k], 1, u64::MAX) != VK_SUCCESS {
                        let _ = (self.fns.device_wait_idle)(self.device);
                    }
                    r.busy[k] = false;
                }
            }
            for k in 0..RING_SLOTS {
                if r.dirty[k] > 0 {
                    let slot = core::slice::from_raw_parts_mut(r.mapped.add(k * RING_SLOT_BYTES as usize), r.dirty[k] as usize);
                    dsig_field::par::for_each_chunk_mut(slot, HOST_COPY_CHUNK, |_, chunk| chunk.fill(0));
                    r.dirty[k] = 0;
                }
            }
            core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
        }
    }
}

pub(crate) struct Engine {
    lib: *mut c_void,
    destroy_instance: PfnDestroyInstance,
    instance: VkInstance,
    device: VkDevice,
    fns: DeviceFns,
    queue: VkQueue,
    mem_props: VkPhysicalDeviceMemoryProperties,
    max_allocation: u64,
    dsl: [VkDescriptorSetLayout; MAX_BINDINGS + 1],
    pipelines: Vec<Pipeline>,
    desc_pool: VkDescriptorPool,
    cmd_pool: VkCommandPool,
    cmd: VkCommandBuffer,
    fence: VkFence,
    query_pool: VkQueryPool,
    /// Mask elapsed ticks to the selected queue family's timestampValidBits.
    timestamp_mask: u64,
    /// Whether jobs time each dispatch ([`PROFILE`]).
    prof: bool,
    pool: core::cell::RefCell<BufferPool>,
    /// Caches asked for room when an allocation needs it ([`DeviceCache`]).
    caches: core::cell::RefCell<Vec<std::rc::Weak<dyn DeviceCache>>>,
    budget: core::cell::RefCell<Budget>,
    staging: core::cell::RefCell<Staging>,
    ring: core::cell::RefCell<Ring>,
    meter: core::cell::Cell<EngineMeter>,
    /// When the running job's first submission went to the queue (a ring slot's).
    first_submit: core::cell::Cell<Option<std::time::Instant>>,
    /// The compute queue's family.
    qfi: u32,
    /// Set once construction succeeded; before that the caller owns instance and library.
    owns_instance: bool,
    pub info: DeviceInfo,
}

/// One recorded operation of a job, in submission order. A full memory barrier separates
/// consecutive operations.
pub(crate) enum Op<'a> {
    Upload { dst: &'a RawBuffer, offset: u64, data: &'a [u8] },
    Fill { dst: &'a RawBuffer, offset: u64, size: u64, value: u32 },
    Copy { src: &'a RawBuffer, src_offset: u64, dst: &'a RawBuffer, dst_offset: u64, size: u64 },
    /// Each binding is `(buffer, offset, bytes)`.
    Dispatch { kernel: usize, buffers: Vec<(&'a RawBuffer, u64, u64)>, push: [u8; PUSH_BYTES], groups: u32 },
    Download { src: &'a RawBuffer, offset: u64, len: u64 },
    DownloadGather { src: &'a RawBuffer, offsets: &'a [u64], elem_len: u64 },
    TimestampBegin,
    TimestampEnd,
}

fn device_type_name(t: u32) -> &'static str {
    match t {
        VK_PHYSICAL_DEVICE_TYPE_INTEGRATED_GPU => "integrated_gpu",
        VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU => "discrete_gpu",
        VK_PHYSICAL_DEVICE_TYPE_VIRTUAL_GPU => "virtual_gpu",
        4 => "cpu",
        _ => "other",
    }
}

fn loader_candidates() -> Result<(Vec<std::ffi::OsString>, bool), VulkanError> {
    if cfg!(target_endian = "big") || size_of::<usize>() != 8 {
        return Err(VulkanError::UnsupportedPlatform("the Vulkan runtime requires a 64-bit little-endian host"));
    }
    if let Some(p) = std::env::var_os("DSIG_VULKAN_LOADER") {
        return Ok((vec![p], cfg!(target_os = "macos")));
    }
    if cfg!(windows) {
        return Ok((vec!["vulkan-1.dll".into()], false));
    }
    if cfg!(target_os = "macos") {
        return Err(VulkanError::UnsupportedPlatform(
            "macOS has no system Vulkan loader; set DSIG_VULKAN_LOADER to a MoltenVK-backed libvulkan to try one",
        ));
    }
    if !cfg!(target_os = "linux") {
        return Err(VulkanError::UnsupportedPlatform("set DSIG_VULKAN_LOADER outside Linux and Windows"));
    }
    let mut out = Vec::new();
    for p in [
        "/usr/lib/x86_64-linux-gnu/libvulkan.so.1",
        "/usr/lib/aarch64-linux-gnu/libvulkan.so.1",
        "/usr/lib64/libvulkan.so.1",
        "/usr/lib/libvulkan.so.1",
        "libvulkan.so.1",
    ] {
        out.push(p.into());
    }
    Ok((out, false))
}

/// Dispatches a job times one by one under `DSIG_VK_PROF` (two timestamps each; [`PROFILE`]).
const PROF_DISPATCHES: u32 = 1024;

const PIPELINE_CACHE_MAGIC: [u8; 8] = *b"DSIGVKC2";
const PIPELINE_CACHE_HEADER_LEN: usize = 8 + 4 + 4 + 4 + 16 + 16 + 32 + 8 + 32;

#[derive(Clone, Debug, PartialEq, Eq)]
struct PipelineCacheKey {
    vendor_id: u32,
    device_id: u32,
    driver_version: u32,
    uuid: [u8; 16],
    driver_uuid: [u8; 16],
    spirv_hash: [u8; 32],
}

impl PipelineCacheKey {
    fn from_device(info: &DeviceInfo, driver_uuid: [u8; 16], spirv: &[KernelSpec<'_>]) -> Self {
        let mut raw = Vec::new();
        raw.push(u8::from(info.has_subgroup_size_control_32));
        raw.push(u8::from(info.has_coopmat_int8));
        raw.extend_from_slice(&(spirv.len() as u64).to_le_bytes());
        for spec in spirv {
            raw.extend_from_slice(&(spec.bindings as u64).to_le_bytes());
            raw.push(u8::from(spec.required_subgroup_size.is_some()));
            raw.extend_from_slice(&spec.required_subgroup_size.unwrap_or(0).to_le_bytes());
            raw.push(u8::from(spec.requires_subgroup_size_32));
            raw.push(u8::from(spec.requires_coopmat_int8));
            raw.extend_from_slice(&(spec.words.len() as u64).to_le_bytes());
            for &w in spec.words {
                raw.extend_from_slice(&w.to_le_bytes());
            }
        }
        Self {
            vendor_id: info.vendor_id,
            device_id: info.device_id,
            driver_version: info.driver_version,
            uuid: info.pipeline_cache_uuid,
            driver_uuid,
            spirv_hash: dsig_field::keccak::keccak256(&raw),
        }
    }

    fn file_name(&self) -> String {
        let mut uuid_hex = String::with_capacity(64);
        for b in self.uuid.into_iter().chain(self.driver_uuid) {
            use core::fmt::Write as _;
            let _ = write!(&mut uuid_hex, "{b:02x}");
        }
        let mut spv_hex = String::with_capacity(32);
        for b in &self.spirv_hash[..16] {
            use core::fmt::Write as _;
            let _ = write!(&mut spv_hex, "{b:02x}");
        }
        format!(
            "pipelines-v2-{:04x}-{:04x}-{:08x}-{uuid_hex}-{spv_hex}.vkcache",
            self.vendor_id, self.device_id, self.driver_version
        )
    }
}

/// Where the driver's compiled pipelines are kept: `DSIG_VULKAN_CACHE_DIR` (`off` for nowhere), or the user's cache directory.
fn pipeline_cache_dir() -> Option<std::path::PathBuf> {
    if let Some(dir) = std::env::var_os("DSIG_VULKAN_CACHE_DIR") {
        let s = dir.to_string_lossy();
        let trimmed = s.trim();
        if trimmed.is_empty() || matches!(trimmed.to_ascii_lowercase().as_str(), "0" | "off" | "none") {
            return None;
        }
        return Some(std::path::PathBuf::from(dir));
    }
    #[cfg(windows)]
    if let Some(local) = std::env::var_os("LOCALAPPDATA")
        && !local.is_empty()
    {
        return Some(std::path::PathBuf::from(local).join("dsig-vulkan"));
    }
    if let Some(xdg) = std::env::var_os("XDG_CACHE_HOME")
        && !xdg.is_empty()
    {
        return Some(std::path::PathBuf::from(xdg).join("dsig-vulkan"));
    }
    // A directory of this user alone: a driver runs what it reads of a cache, and the hash in the file is no signature.
    std::env::var_os("HOME").filter(|h| !h.is_empty()).map(|h| std::path::PathBuf::from(h).join(".cache/dsig-vulkan"))
}

fn encode_pipeline_cache_file(key: &PipelineCacheKey, payload: &[u8]) -> Vec<u8> {
    let payload_hash = dsig_field::keccak::keccak256(payload);
    let mut out = Vec::with_capacity(PIPELINE_CACHE_HEADER_LEN + payload.len());
    out.extend_from_slice(&PIPELINE_CACHE_MAGIC);
    out.extend_from_slice(&key.vendor_id.to_le_bytes());
    out.extend_from_slice(&key.device_id.to_le_bytes());
    out.extend_from_slice(&key.driver_version.to_le_bytes());
    out.extend_from_slice(&key.uuid);
    out.extend_from_slice(&key.driver_uuid);
    out.extend_from_slice(&key.spirv_hash);
    out.extend_from_slice(&(payload.len() as u64).to_le_bytes());
    out.extend_from_slice(&payload_hash);
    out.extend_from_slice(payload);
    out
}

fn decode_pipeline_cache_file<'a>(key: &PipelineCacheKey, raw: &'a [u8]) -> Option<&'a [u8]> {
    if raw.len() <= PIPELINE_CACHE_HEADER_LEN || raw[..8] != PIPELINE_CACHE_MAGIC {
        return None;
    }
    let vendor_id = u32::from_le_bytes(raw[8..12].try_into().ok()?);
    let device_id = u32::from_le_bytes(raw[12..16].try_into().ok()?);
    let driver_version = u32::from_le_bytes(raw[16..20].try_into().ok()?);
    if vendor_id != key.vendor_id
        || device_id != key.device_id
        || driver_version != key.driver_version
        || raw[20..36] != key.uuid
        || raw[36..52] != key.driver_uuid
        || raw[52..84] != key.spirv_hash
    {
        return None;
    }
    let payload_len = u64::from_le_bytes(raw[84..92].try_into().ok()?);
    let payload = &raw[PIPELINE_CACHE_HEADER_LEN..];
    if payload.len() as u64 != payload_len {
        return None;
    }
    if dsig_field::keccak::keccak256(payload) != raw[92..124] {
        return None;
    }
    Some(payload)
}

fn read_pipeline_cache_file(path: &std::path::Path, key: &PipelineCacheKey) -> Option<Vec<u8>> {
    let raw = std::fs::read(path).ok()?;
    decode_pipeline_cache_file(key, &raw).map(|p| p.to_vec())
}

fn write_pipeline_cache_file_atomic(path: &std::path::Path, key: &PipelineCacheKey, payload: &[u8]) -> std::io::Result<()> {
    use std::io::Write as _;
    use std::sync::atomic::{AtomicU64, Ordering};
    static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

    let Some(dir) = path.parent() else {
        return Err(std::io::Error::new(std::io::ErrorKind::InvalidInput, "pipeline cache path has no parent"));
    };
    std::fs::create_dir_all(dir)?;
    let encoded = encode_pipeline_cache_file(key, payload);
    let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("pipelines.vkcache");
    let pid = std::process::id();
    let mut tmp = None;
    let mut file = None;
    for _ in 0..16 {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let cand = dir.join(format!(".{name}.tmp.{pid}.{seq}"));
        match std::fs::OpenOptions::new().write(true).create_new(true).open(&cand) {
            Ok(f) => {
                tmp = Some(cand);
                file = Some(f);
                break;
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e),
        }
    }
    let (Some(tmp_path), Some(mut f)) = (tmp, file) else {
        return Err(std::io::Error::new(std::io::ErrorKind::AlreadyExists, "could not allocate temp cache file"));
    };
    let write_res = f.write_all(&encoded).and_then(|()| f.flush());
    drop(f);
    if let Err(e) = write_res {
        let _ = std::fs::remove_file(&tmp_path);
        return Err(e);
    }
    if let Err(e) = std::fs::rename(&tmp_path, path) {
        let _ = std::fs::remove_file(&tmp_path);
        return Err(e);
    }
    Ok(())
}

unsafe fn save_pipeline_cache(
    device: VkDevice,
    fns: &DeviceFns,
    cache: VkPipelineCache,
    key: &PipelineCacheKey,
    path: &std::path::Path,
    loaded_from_disk: bool,
    initial_blob: Option<&[u8]>,
) {
    let mut size: usize = 0;
    // SAFETY: `device` and `cache` are live handles created by this engine.
    let rc = unsafe { (fns.get_pipeline_cache_data)(device, cache, &mut size, null_mut()) };
    if rc != VK_SUCCESS || size == 0 {
        return;
    }
    let mut data = vec![0u8; size];
    // SAFETY: `data` has capacity and length `size` bytes.
    let rc = unsafe { (fns.get_pipeline_cache_data)(device, cache, &mut size, data.as_mut_ptr().cast()) };
    if rc != VK_SUCCESS || size == 0 {
        return;
    }
    data.truncate(size);
    if loaded_from_disk && initial_blob == Some(data.as_slice()) {
        return;
    }
    let _ = write_pipeline_cache_file_atomic(path, key, &data);
}

impl Engine {
    /// Timestamp queries a job may write: the kernel timer's two, and two a dispatch under
    /// `DSIG_VK_PROF`.
    fn query_count(&self) -> u32 {
        if self.prof { 2 + 2 * PROF_DISPATCHES } else { 2 }
    }

    /// Load the Vulkan loader, pick a hardware GPU with `shaderInt64` and a compute queue, and
    /// build every kernel pipeline in `spirv`.
    pub(crate) fn open(spirv: &[KernelSpec<'_>]) -> Result<Self, VulkanError> {
        let cache_dir = pipeline_cache_dir();
        Self::open_with_cache_dir(spirv, cache_dir.as_deref())
    }

    pub(crate) fn open_with_cache_dir(spirv: &[KernelSpec<'_>], cache_dir: Option<&std::path::Path>) -> Result<Self, VulkanError> {
        let (candidates, portability) = loader_candidates()?;
        let mut lib = null_mut();
        let mut loader = String::new();
        for c in &candidates {
            // SAFETY: the system loader or the user's explicit override is trusted code.
            let h = unsafe { open_loader(c) };
            if !h.is_null() {
                lib = h;
                loader = c.to_string_lossy().into_owned();
                break;
            }
        }
        if lib.is_null() {
            return Err(VulkanError::LoaderUnavailable { tried: candidates.iter().map(|c| c.to_string_lossy().into_owned()).collect() });
        }
        // SAFETY: `lib` is a live loader handle; on error it is closed exactly once.
        match unsafe { Self::open_with_lib(lib, portability, loader, spirv, cache_dir) } {
            Ok(e) => Ok(e),
            Err(e) => {
                unsafe { close_loader(lib) };
                Err(e)
            }
        }
    }

    unsafe fn open_with_lib(
        lib: *mut c_void,
        portability: bool,
        loader: String,
        spirv: &[KernelSpec<'_>],
        cache_dir: Option<&std::path::Path>,
    ) -> Result<Self, VulkanError> {
        let gipa_raw = unsafe { loader_symbol(lib, c"vkGetInstanceProcAddr".as_ptr()) };
        if gipa_raw.is_null() {
            return Err(VulkanError::SymbolMissing("vkGetInstanceProcAddr"));
        }
        // SAFETY: the loader exports `vkGetInstanceProcAddr` with this signature.
        let gipa: PfnGetInstanceProcAddr = unsafe { core::mem::transmute(gipa_raw) };
        let global = |n: *const c_char| unsafe { gipa(null_mut(), n) };

        type CreateInstance = unsafe extern "system" fn(*const VkInstanceCreateInfo, *const c_void, *mut VkInstance) -> i32;
        type EnumVersion = unsafe extern "system" fn(*mut u32) -> i32;
        let create_instance: CreateInstance = unsafe { load_fn(global, c"vkCreateInstance")? };
        let mut api = VK_API_VERSION_1_2;
        if let Ok(ev) = unsafe { load_fn::<EnumVersion>(global, c"vkEnumerateInstanceVersion") } {
            let mut v = 0;
            if unsafe { ev(&mut v) } == VK_SUCCESS && v >= VK_API_VERSION_1_3 {
                api = VK_API_VERSION_1_3;
            }
        }
        let port_ext: *const c_char = c"VK_KHR_portability_enumeration".as_ptr();
        let app = VkApplicationInfo {
            s_type: VK_STRUCTURE_TYPE_APPLICATION_INFO,
            p_next: null(),
            p_application_name: c"dsig-vulkan".as_ptr(),
            application_version: 1,
            p_engine_name: c"dsig-vulkan".as_ptr(),
            engine_version: 1,
            api_version: api,
        };
        let ici = VkInstanceCreateInfo {
            s_type: VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO,
            p_next: null(),
            flags: if portability { VK_INSTANCE_CREATE_ENUMERATE_PORTABILITY_BIT_KHR } else { 0 },
            p_application_info: &app,
            enabled_layer_count: 0,
            pp_enabled_layer_names: null(),
            enabled_extension_count: portability as u32,
            pp_enabled_extension_names: if portability { &port_ext } else { null() },
        };
        let mut instance: VkInstance = null_mut();
        let rc = unsafe { create_instance(&ici, null(), &mut instance) };
        if rc == -9 || rc == -3 {
            return Err(VulkanError::NoSuitableDevice(format!("vkCreateInstance returned {rc} (no driver)")));
        }
        check("vkCreateInstance", rc)?;
        let inst_fn = |n: *const c_char| unsafe { gipa(instance, n) };
        let destroy_instance: PfnDestroyInstance = unsafe { load_fn(inst_fn, c"vkDestroyInstance") }?;
        let res = unsafe { Self::open_with_instance(lib, instance, destroy_instance, gipa, api, loader, spirv, cache_dir) };
        if res.is_err() {
            unsafe { destroy_instance(instance, null()) };
        }
        res
    }

    unsafe fn open_with_instance(
        lib: *mut c_void,
        instance: VkInstance,
        destroy_instance: PfnDestroyInstance,
        gipa: PfnGetInstanceProcAddr,
        api: u32,
        loader: String,
        spirv: &[KernelSpec<'_>],
        cache_dir: Option<&std::path::Path>,
    ) -> Result<Self, VulkanError> {
        let f = |n: *const c_char| unsafe { gipa(instance, n) };
        type EnumDevs = unsafe extern "system" fn(VkInstance, *mut u32, *mut VkPhysicalDevice) -> i32;
        type GetProps = unsafe extern "system" fn(VkPhysicalDevice, *mut VkPhysicalDeviceProperties);
        type GetProps2 = unsafe extern "system" fn(VkPhysicalDevice, *mut VkPhysicalDeviceProperties2);
        type GetFeats = unsafe extern "system" fn(VkPhysicalDevice, *mut VkPhysicalDeviceFeatures);
        type GetFeats2 = unsafe extern "system" fn(VkPhysicalDevice, *mut VkPhysicalDeviceFeatures2);
        type GetCoopProps = unsafe extern "system" fn(VkPhysicalDevice, *mut u32, *mut VkCooperativeMatrixPropertiesKHR) -> i32;
        type GetMem = unsafe extern "system" fn(VkPhysicalDevice, *mut VkPhysicalDeviceMemoryProperties);
        type GetQueues = unsafe extern "system" fn(VkPhysicalDevice, *mut u32, *mut VkQueueFamilyProperties);
        type CreateDevice = unsafe extern "system" fn(VkPhysicalDevice, *const VkDeviceCreateInfo, *const c_void, *mut VkDevice) -> i32;
        type EnumDevExts = unsafe extern "system" fn(VkPhysicalDevice, *const c_char, *mut u32, *mut ExtensionProperties) -> i32;
        let enum_devs: EnumDevs = unsafe { load_fn(f, c"vkEnumeratePhysicalDevices")? };
        let get_props: GetProps = unsafe { load_fn(f, c"vkGetPhysicalDeviceProperties")? };
        let get_props2: Option<GetProps2> = unsafe { load_fn(f, c"vkGetPhysicalDeviceProperties2").ok() };
        let get_feats: GetFeats = unsafe { load_fn(f, c"vkGetPhysicalDeviceFeatures")? };
        let get_feats2: Option<GetFeats2> = unsafe { load_fn(f, c"vkGetPhysicalDeviceFeatures2").ok() };
        let get_coop_props: Option<GetCoopProps> =
            unsafe { load_fn(f, c"vkGetPhysicalDeviceCooperativeMatrixPropertiesKHR").ok() };
        let get_mem: GetMem = unsafe { load_fn(f, c"vkGetPhysicalDeviceMemoryProperties")? };
        let get_queues: GetQueues = unsafe { load_fn(f, c"vkGetPhysicalDeviceQueueFamilyProperties")? };
        let create_device: CreateDevice = unsafe { load_fn(f, c"vkCreateDevice")? };
        let gdpa: PfnGetDeviceProcAddr = unsafe { load_fn(f, c"vkGetDeviceProcAddr")? };
        let enum_exts: Option<EnumDevExts> = unsafe { load_fn(f, c"vkEnumerateDeviceExtensionProperties").ok() };

        let mut devs: Vec<VkPhysicalDevice> = Vec::new();
        for _ in 0..4 {
            let mut n = 0u32;
            check("vkEnumeratePhysicalDevices", unsafe { enum_devs(instance, &mut n, null_mut()) })?;
            devs = vec![null_mut(); n as usize];
            let rc = unsafe { enum_devs(instance, &mut n, devs.as_mut_ptr()) };
            if rc == VK_INCOMPLETE {
                devs.clear();
                continue;
            }
            check("vkEnumeratePhysicalDevices", rc)?;
            devs.truncate(n as usize);
            break;
        }
        let name_filter = std::env::var("DSIG_VULKAN_DEVICE").ok();
        let mut seen = Vec::new();
        let mut required = KernelLimits::default();
        for (i, spec) in spirv.iter().enumerate() {
            // An omitted pipeline has a reserved index but no device requirements.
            if spec.words.is_empty() && spec.bindings == 0 { continue; }
            if required.include(spec).is_none() {
                return Err(VulkanError::NoSuitableDevice(format!("invalid workgroup or subgroup size in kernel {i}")));
            }
        }
        let mut best: Option<(u32, VkPhysicalDevice, VkPhysicalDeviceProperties, u32, u32, bool, bool, SubgroupSupport)> = None;
        for &pd in &devs {
            let mut props: VkPhysicalDeviceProperties = unsafe { MaybeUninit::zeroed().assume_init() };
            let mut feats = VkPhysicalDeviceFeatures { flags: [0; 55] };
            unsafe {
                get_props(pd, &mut props);
                get_feats(pd, &mut feats);
            }
            let name = props.name();
            let kind = device_type_name(props.device_type);
            let rank = match props.device_type {
                VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU => 3,
                VK_PHYSICAL_DEVICE_TYPE_INTEGRATED_GPU => 2,
                VK_PHYSICAL_DEVICE_TYPE_VIRTUAL_GPU => 1,
                // Unit tests exercise real Vulkan submissions on headless software drivers.
                #[cfg(test)]
                4 => 1,
                _ => 0,
            };
            if rank == 0 {
                seen.push(format!("{name} ({kind}): rejected, not a hardware GPU"));
                continue;
            }
            if props.api_version < VK_API_VERSION_1_2 || !required.fits(&props) {
                seen.push(format!("{name} ({kind}): rejected, requires Vulkan 1.2 and sufficient compute, storage and shared memory limits"));
                continue;
            }
            if feats.flags[FEATURE_SHADER_INT64_INDEX] == 0 {
                seen.push(format!("{name} ({kind}): rejected, no shaderInt64"));
                continue;
            }
            if let Some(filter) = &name_filter
                && !name.contains(filter.as_str())
            {
                seen.push(format!("{name} ({kind}): rejected by DSIG_VULKAN_DEVICE"));
                continue;
            }
            let mut qn = 0u32;
            unsafe { get_queues(pd, &mut qn, null_mut()) };
            let mut qs = vec![VkQueueFamilyProperties { queue_flags: 0, queue_count: 0, timestamp_valid_bits: 0, min_image_transfer_granularity: [0; 3] }; qn as usize];
            unsafe { get_queues(pd, &mut qn, qs.as_mut_ptr()) };
            qs.truncate(qn as usize);
            let Some(qfi) = qs.iter().position(|q| q.queue_flags & VK_QUEUE_COMPUTE_BIT != 0 && q.queue_count > 0) else {
                seen.push(format!("{name} ({kind}): rejected, no compute queue"));
                continue;
            };
            let mut portability_subset = false;
            let mut ext_coopmat = false;
            let mut ext_sg_ctrl = false;
            if let Some(ee) = enum_exts {
                let mut n = 0u32;
                if unsafe { ee(pd, null(), &mut n, null_mut()) } == VK_SUCCESS && n > 0 {
                    let mut exts = vec![ExtensionProperties { name: [0; 256], version: 0 }; n as usize];
                    if unsafe { ee(pd, null(), &mut n, exts.as_mut_ptr()) } == VK_SUCCESS {
                        for e in &exts[..n as usize] {
                            if e.name.starts_with(c"VK_KHR_portability_subset".to_bytes_with_nul()) {
                                portability_subset = true;
                            } else if e.name.starts_with(c"VK_KHR_cooperative_matrix".to_bytes_with_nul()) {
                                ext_coopmat = true;
                            } else if e.name.starts_with(c"VK_EXT_subgroup_size_control".to_bytes_with_nul()) {
                                ext_sg_ctrl = true;
                            }
                        }
                    }
                }
            }
            let mut sg = SubgroupSupport::default();
            let mut has_coopmat_int8 = false;
            let core_sg = api.min(props.api_version) >= VK_API_VERSION_1_3;
            if let (Some(gf2), Some(gp2)) = (get_feats2, get_props2) {
                let mut cm_p = VkPhysicalDeviceCooperativeMatrixPropertiesKHR {
                    s_type: VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_COOPERATIVE_MATRIX_PROPERTIES_KHR,
                    _pad0: 0,
                    p_next: null_mut(),
                    cooperative_matrix_supported_stages: 0,
                    _pad1: 0,
                };
                let mut sg_p = VkPhysicalDeviceSubgroupSizeControlProperties {
                    s_type: VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SUBGROUP_SIZE_CONTROL_PROPERTIES,
                    _pad0: 0,
                    p_next: if ext_coopmat {
                        (&mut cm_p as *mut VkPhysicalDeviceCooperativeMatrixPropertiesKHR).cast()
                    } else {
                        null_mut()
                    },
                    min_subgroup_size: 0,
                    max_subgroup_size: 0,
                    max_compute_workgroup_subgroups: 0,
                    required_subgroup_size_stages: 0,
                };
                let mut base = VkPhysicalDeviceSubgroupProperties {
                    s_type: VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SUBGROUP_PROPERTIES,
                    _pad0: 0,
                    p_next: if core_sg || ext_sg_ctrl {
                        (&mut sg_p as *mut VkPhysicalDeviceSubgroupSizeControlProperties).cast()
                    } else {
                        null_mut()
                    },
                    subgroup_size: 0,
                    supported_stages: 0,
                    supported_operations: 0,
                    quad_operations_in_all_stages: 0,
                };
                let mut p2 = VkPhysicalDeviceProperties2 {
                    s_type: VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2,
                    _pad0: 0,
                    p_next: (&mut base as *mut VkPhysicalDeviceSubgroupProperties).cast(),
                    properties: unsafe { MaybeUninit::zeroed().assume_init() },
                };
                unsafe { gp2(pd, &mut p2) };
                sg.size = base.subgroup_size;
                sg.min = sg.size;
                sg.max = sg.size;
                if core_sg || ext_sg_ctrl {
                    sg.min = sg_p.min_subgroup_size;
                    sg.max = sg_p.max_subgroup_size;
                    sg.max_groups = sg_p.max_compute_workgroup_subgroups;
                    let sg32_prop_ok = (sg.min..=sg.max).contains(&32)
                        && sg.max_groups >= required.subgroups
                        && (base.supported_stages & VK_SHADER_STAGE_COMPUTE_BIT) != 0
                        && (base.supported_operations & SUBGROUP_OPS) == SUBGROUP_OPS
                        && (sg_p.required_subgroup_size_stages & VK_SHADER_STAGE_COMPUTE_BIT) != 0;

                    let mut cm_f = VkPhysicalDeviceCooperativeMatrixFeaturesKHR {
                        s_type: VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_COOPERATIVE_MATRIX_FEATURES_KHR,
                        _pad0: 0,
                        p_next: null_mut(),
                        cooperative_matrix: 0,
                        cooperative_matrix_robust_buffer_access: 0,
                    };
                    let mut sg_f = VkPhysicalDeviceSubgroupSizeControlFeaturesEXT {
                        s_type: VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SUBGROUP_SIZE_CONTROL_FEATURES_EXT,
                        _pad0: 0,
                        p_next: if ext_coopmat {
                            (&mut cm_f as *mut VkPhysicalDeviceCooperativeMatrixFeaturesKHR).cast()
                        } else {
                            null_mut()
                        },
                        subgroup_size_control: 0,
                        compute_full_subgroups: 0,
                    };
                    let mut vk12_f = VkPhysicalDeviceVulkan12Features {
                        s_type: VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_2_FEATURES,
                        _pad0: 0,
                        p_next: (&mut sg_f as *mut VkPhysicalDeviceSubgroupSizeControlFeaturesEXT).cast(),
                        flags: [0; 48],
                    };
                    let mut f2 = VkPhysicalDeviceFeatures2 {
                        s_type: VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_FEATURES_2,
                        _pad0: 0,
                        p_next: (&mut vk12_f as *mut VkPhysicalDeviceVulkan12Features).cast(),
                        features: VkPhysicalDeviceFeatures { flags: [0; 55] },
                        _pad1: 0,
                    };
                    unsafe { gf2(pd, &mut f2) };
                    sg.full_32 = sg32_prop_ok && sg_f.subgroup_size_control != 0 && sg_f.compute_full_subgroups != 0;
                    sg.enable_ext = !core_sg && sg.full_32;
                    if ext_coopmat && sg.full_32 && (cm_p.cooperative_matrix_supported_stages & VK_SHADER_STAGE_COMPUTE_BIT) != 0 {
                        if let Some(gcp) = get_coop_props {
                            let feats_ok = cm_f.cooperative_matrix != 0
                                && vk12_f.flags[VK12_STORAGE_BUFFER_8BIT] != 0
                                && vk12_f.flags[VK12_SHADER_INT8] != 0
                                && vk12_f.flags[VK12_VULKAN_MEMORY_MODEL] != 0
                                && vk12_f.flags[VK12_VULKAN_MEMORY_MODEL_DEVICE_SCOPE] != 0;
                            if feats_ok {
                                let mut cnt = 0u32;
                                if unsafe { gcp(pd, &mut cnt, null_mut()) } == VK_SUCCESS && cnt > 0 {
                                    let mut props_cm = vec![
                                        VkCooperativeMatrixPropertiesKHR {
                                            s_type: VK_STRUCTURE_TYPE_COOPERATIVE_MATRIX_PROPERTIES_KHR,
                                            _pad0: 0,
                                            p_next: null_mut(),
                                            m_size: 0,
                                            n_size: 0,
                                            k_size: 0,
                                            a_type: 0,
                                            b_type: 0,
                                            c_type: 0,
                                            result_type: 0,
                                            saturating_accumulation: 0,
                                            scope: 0,
                                            _pad1: 0,
                                        };
                                        cnt as usize
                                    ];
                                    if unsafe { gcp(pd, &mut cnt, props_cm.as_mut_ptr()) } == VK_SUCCESS {
                                        has_coopmat_int8 = props_cm[..cnt as usize].iter().any(|p| {
                                            p.m_size == 16
                                                && p.n_size == 16
                                                && p.k_size == 16
                                                && p.a_type == VK_COMPONENT_TYPE_SINT8_KHR
                                                && p.b_type == VK_COMPONENT_TYPE_SINT8_KHR
                                                && p.c_type == VK_COMPONENT_TYPE_SINT32_KHR
                                                && p.result_type == VK_COMPONENT_TYPE_SINT32_KHR
                                                && p.saturating_accumulation == 0
                                                && p.scope == VK_SCOPE_SUBGROUP_KHR
                                        });
                                    }
                                }
                            }
                        }
                    }
                }
            }
            seen.push(format!("{name} ({kind}): eligible (sg32={}, coopmat_int8={has_coopmat_int8})", sg.full_32));
            // Prefer a prover-capable device even when a second device has a higher hardware rank.
            let rank = rank + if sg.full_32 && required.subgroups != 0 { 4 } else { 0 };
            if best.as_ref().is_none_or(|b| rank > b.0) {
                best = Some((
                    rank,
                    pd,
                    props,
                    qfi as u32,
                    qs[qfi].timestamp_valid_bits,
                    portability_subset,
                    has_coopmat_int8,
                    sg,
                ));
            }
        }
        let Some((_, pd, props, qfi, ts_bits, portability_subset, has_coopmat_int8, sg)) = best else {
            return Err(VulkanError::NoSuitableDevice(if seen.is_empty() { "no physical devices".into() } else { seen.join("; ") }));
        };
        let has_subgroup_size_control_32 = sg.full_32;
        let mut mem_props: VkPhysicalDeviceMemoryProperties = unsafe { MaybeUninit::zeroed().assume_init() };
        unsafe { get_mem(pd, &mut mem_props) };

        let prio = 1.0f32;
        let qci = VkDeviceQueueCreateInfo {
            s_type: VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO,
            p_next: null(),
            flags: 0,
            queue_family_index: qfi,
            queue_count: 1,
            p_queue_priorities: &prio,
        };
        let mut feats = VkPhysicalDeviceFeatures { flags: [0; 55] };
        feats.flags[FEATURE_SHADER_INT64_INDEX] = 1;
        let mut enabled_exts: Vec<*const c_char> = Vec::new();
        if portability_subset {
            enabled_exts.push(c"VK_KHR_portability_subset".as_ptr());
        }
        let mut cm_enable = VkPhysicalDeviceCooperativeMatrixFeaturesKHR {
            s_type: VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_COOPERATIVE_MATRIX_FEATURES_KHR,
            _pad0: 0,
            p_next: null_mut(),
            cooperative_matrix: 1,
            cooperative_matrix_robust_buffer_access: 0,
        };
        let mut sg_enable = VkPhysicalDeviceSubgroupSizeControlFeaturesEXT {
            s_type: VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SUBGROUP_SIZE_CONTROL_FEATURES_EXT,
            _pad0: 0,
            p_next: if has_coopmat_int8 {
                (&mut cm_enable as *mut VkPhysicalDeviceCooperativeMatrixFeaturesKHR).cast()
            } else {
                null_mut()
            },
            subgroup_size_control: 1,
            compute_full_subgroups: 1,
        };
        let mut vk12_enable = VkPhysicalDeviceVulkan12Features {
            s_type: VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_2_FEATURES,
            _pad0: 0,
            p_next: (&mut sg_enable as *mut VkPhysicalDeviceSubgroupSizeControlFeaturesEXT).cast(),
            flags: [0; 48],
        };
        vk12_enable.flags[VK12_STORAGE_BUFFER_8BIT] = 1;
        vk12_enable.flags[VK12_SHADER_INT8] = 1;
        vk12_enable.flags[VK12_VULKAN_MEMORY_MODEL] = 1;
        vk12_enable.flags[VK12_VULKAN_MEMORY_MODEL_DEVICE_SCOPE] = 1;
        if has_coopmat_int8 {
            enabled_exts.push(c"VK_KHR_cooperative_matrix".as_ptr());
        }
        if sg.enable_ext {
            enabled_exts.push(c"VK_EXT_subgroup_size_control".as_ptr());
        }
        let dci = VkDeviceCreateInfo {
            s_type: VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO,
            p_next: if has_coopmat_int8 {
                (&vk12_enable as *const VkPhysicalDeviceVulkan12Features).cast()
            } else if has_subgroup_size_control_32 {
                (&sg_enable as *const VkPhysicalDeviceSubgroupSizeControlFeaturesEXT).cast()
            } else {
                null()
            },
            flags: 0,
            queue_create_info_count: 1,
            p_queue_create_infos: &qci,
            enabled_layer_count: 0,
            pp_enabled_layer_names: null(),
            enabled_extension_count: enabled_exts.len() as u32,
            pp_enabled_extension_names: if enabled_exts.is_empty() { null() } else { enabled_exts.as_ptr() },
            p_enabled_features: &feats,
        };
        let mut device: VkDevice = null_mut();
        check("vkCreateDevice", unsafe { create_device(pd, &dci, null(), &mut device) })?;
        let fns = match unsafe { DeviceFns::load(gdpa, device) } {
            Ok(f) => f,
            Err(e) => {
                // vkDestroyDevice is resolvable from the instance too.
                if let Ok(dd) = unsafe { load_fn::<unsafe extern "system" fn(VkDevice, *const c_void)>(f, c"vkDestroyDevice") } {
                    unsafe { dd(device, null()) };
                }
                return Err(e);
            }
        };
        // Core since Vulkan 1.1; the specification has every device allow 2^30 bytes.
        let mut max_allocation = 1 << 30;
        // Core VkPhysicalDeviceIDProperties since 1.1. Keep the driver identity
        // private to pipeline creation, independent of the public device limits.
        let mut id = VkPhysicalDeviceIDProperties {
            s_type: VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_ID_PROPERTIES,
            _pad0: 0,
            p_next: null_mut(),
            device_uuid: [0; 16],
            driver_uuid: [0; 16],
            device_luid: [0; 8],
            device_node_mask: 0,
            device_luid_valid: 0,
        };
        if let Some(gp2) = get_props2 {
            let mut m3 = VkPhysicalDeviceMaintenance3Properties {
                s_type: VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_MAINTENANCE_3_PROPERTIES,
                _pad0: 0,
                p_next: (&mut id as *mut VkPhysicalDeviceIDProperties).cast(),
                max_per_set_descriptors: 0,
                _pad1: 0,
                max_memory_allocation_size: 0,
            };
            let mut p2 = VkPhysicalDeviceProperties2 {
                s_type: VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2,
                _pad0: 0,
                p_next: (&mut m3 as *mut VkPhysicalDeviceMaintenance3Properties).cast(),
                properties: unsafe { MaybeUninit::zeroed().assume_init() },
            };
            unsafe { gp2(pd, &mut p2) };
            max_allocation = m3.max_memory_allocation_size;
        }
        let (maj, min, pat) = ((props.api_version >> 22) & 0x7f, (props.api_version >> 12) & 0x3ff, props.api_version & 0xfff);
        let ts_ok = ts_bits > 0;
        let info = DeviceInfo {
            name: props.name(),
            api_version: (maj, min, pat),
            driver_version: props.driver_version,
            vendor_id: props.vendor_id,
            device_id: props.device_id,
            pipeline_cache_uuid: props.pipeline_cache_uuid,
            device_type: device_type_name(props.device_type),
            timestamp_period_ns: ts_ok.then_some(props.timestamp_period() as f64),
            max_compute_shared_memory: props.max_compute_shared_memory(),
            max_storage_buffer_range: (props.max_storage_buffer_range() as u64).min(max_allocation) as u32,
            max_work_group_count_x: props.max_compute_work_group_count_x(),
            max_work_group_count_y: props.limit_u32(224),
            max_work_group_count_z: props.limit_u32(228),
            subgroup_size: sg.size,
            min_subgroup_size: sg.min,
            max_subgroup_size: sg.max,
            max_compute_workgroup_subgroups: sg.max_groups,
            device_local_bytes: mem_props.memory_heaps[..(mem_props.memory_heap_count as usize).min(16)]
                .iter()
                .filter(|h| h.flags & VK_MEMORY_HEAP_DEVICE_LOCAL_BIT != 0)
                .map(|h| h.size)
                .max()
                .unwrap_or(0),
            has_subgroup_size_control_32,
            has_coopmat_int8,
            loader,
        };
        let mut eng = Self {
            lib,
            destroy_instance,
            instance,
            device,
            fns,
            queue: null_mut(),
            mem_props,
            max_allocation,
            dsl: [0; MAX_BINDINGS + 1],
            pipelines: Vec::new(),
            desc_pool: 0,
            cmd_pool: 0,
            cmd: null_mut(),
            fence: 0,
            query_pool: 0,
            timestamp_mask: 1u64.checked_shl(ts_bits).unwrap_or(0).wrapping_sub(1),
            prof: profiling_enabled(),
            pool: core::cell::RefCell::new(BufferPool { free: Vec::new(), free_bytes: 0 }),
            caches: core::cell::RefCell::new(Vec::new()),
            budget: core::cell::RefCell::new(Budget { trace: vram_trace_enabled().then(Default::default), ..Default::default() }),
            staging: core::cell::RefCell::new(Staging::EMPTY),
            ring: core::cell::RefCell::new(Ring::EMPTY),
            meter: core::cell::Cell::new(EngineMeter::default()),
            first_submit: core::cell::Cell::new(None),
            qfi: 0,
            owns_instance: false,
            info,
        };
        // On error `Drop` releases the device objects; the caller still owns instance and library.
        unsafe { eng.init_objects(qfi, spirv, id.driver_uuid, cache_dir.filter(|_| get_props2.is_some())) }?;
        eng.owns_instance = true;
        Ok(eng)
    }

    unsafe fn init_objects(&mut self, qfi: u32, spirv: &[KernelSpec<'_>], driver_uuid: [u8; 16], cache_dir: Option<&std::path::Path>) -> Result<(), VulkanError> {
        self.qfi = qfi;
        let d = self.device;
        let fns = &self.fns;
        unsafe { (fns.get_device_queue)(d, qfi, 0, &mut self.queue) };
        for n in 1..=spirv.iter().map(|spec| spec.bindings).max().unwrap_or(0) {
            let bindings: Vec<VkDescriptorSetLayoutBinding> = (0..n as u32)
                .map(|b| VkDescriptorSetLayoutBinding {
                    binding: b,
                    descriptor_type: VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
                    descriptor_count: 1,
                    stage_flags: VK_SHADER_STAGE_COMPUTE_BIT,
                    p_immutable_samplers: null(),
                })
                .collect();
            let ci = VkDescriptorSetLayoutCreateInfo {
                s_type: VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO,
                p_next: null(),
                flags: 0,
                binding_count: n as u32,
                p_bindings: bindings.as_ptr(),
            };
            check("vkCreateDescriptorSetLayout", unsafe { (fns.create_descriptor_set_layout)(d, &ci, null(), &mut self.dsl[n]) })?;
        }

        let cache_key = PipelineCacheKey::from_device(&self.info, driver_uuid, spirv);
        let cache_path = cache_dir.map(|dir| dir.join(cache_key.file_name()));
        let initial_blob = cache_path.as_deref().and_then(|p| read_pipeline_cache_file(p, &cache_key));

        struct PipelineCacheGuard<'a> {
            device: VkDevice,
            fns: &'a DeviceFns,
            cache: VkPipelineCache,
        }
        impl Drop for PipelineCacheGuard<'_> {
            fn drop(&mut self) {
                if self.cache != 0 {
                    // SAFETY: `device` and `cache` belong to this engine and pipeline creation is complete.
                    unsafe { (self.fns.destroy_pipeline_cache)(self.device, self.cache, null()) };
                }
            }
        }

        let mut cache_handle: VkPipelineCache = 0;
        let mut loaded_from_disk = false;
        if let Some(blob) = initial_blob.as_deref() {
            let pcci = VkPipelineCacheCreateInfo {
                s_type: VK_STRUCTURE_TYPE_PIPELINE_CACHE_CREATE_INFO,
                p_next: null(),
                flags: 0,
                initial_data_size: blob.len(),
                p_initial_data: blob.as_ptr().cast(),
            };
            if unsafe { (fns.create_pipeline_cache)(d, &pcci, null(), &mut cache_handle) } == VK_SUCCESS {
                loaded_from_disk = true;
            } else {
                cache_handle = 0;
            }
        }
        if cache_handle == 0 {
            let pcci = VkPipelineCacheCreateInfo {
                s_type: VK_STRUCTURE_TYPE_PIPELINE_CACHE_CREATE_INFO,
                p_next: null(),
                flags: 0,
                initial_data_size: 0,
                p_initial_data: null(),
            };
            check("vkCreatePipelineCache", unsafe { (fns.create_pipeline_cache)(d, &pcci, null(), &mut cache_handle) })?;
        }
        let cache_guard = PipelineCacheGuard { device: d, fns, cache: cache_handle };

        let mut active_indices: Vec<usize> = Vec::with_capacity(spirv.len());
        let mut req_sg_infos: Vec<VkPipelineShaderStageRequiredSubgroupSizeCreateInfo> = Vec::with_capacity(spirv.len());
        for (idx, spec) in spirv.iter().enumerate() {
            let bindings = spec.bindings;
            if bindings == 0 || (spec.requires_coopmat_int8 && !self.info.has_coopmat_int8)
                || (spec.requires_subgroup_size_32 && !self.info.has_subgroup_size_control_32)
            {
                self.pipelines.push(Pipeline { module: 0, layout: 0, pipeline: 0, bindings });
                continue;
            }
            let words = spec.words;
            let mci = VkShaderModuleCreateInfo {
                s_type: VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO,
                p_next: null(),
                flags: 0,
                code_size: words.len() * 4,
                p_code: words.as_ptr(),
            };
            let mut p = Pipeline { module: 0, layout: 0, pipeline: 0, bindings };
            let rc = unsafe { (fns.create_shader_module)(d, &mci, null(), &mut p.module) };
            if rc != VK_SUCCESS {
                return Err(VulkanError::Vk { op: "vkCreateShaderModule", code: rc });
            }
            let range = VkPushConstantRange { stage_flags: VK_SHADER_STAGE_COMPUTE_BIT, offset: 0, size: size_of::<DispatchPush>() as u32 };
            let lci = VkPipelineLayoutCreateInfo {
                s_type: VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO,
                p_next: null(),
                flags: 0,
                set_layout_count: 1,
                p_set_layouts: &self.dsl[bindings],
                push_constant_range_count: 1,
                p_push_constant_ranges: &range,
            };
            let rc = unsafe { (fns.create_pipeline_layout)(d, &lci, null(), &mut p.layout) };
            self.pipelines.push(p);
            if rc != VK_SUCCESS {
                return Err(VulkanError::Vk { op: "vkCreatePipelineLayout", code: rc });
            }
            active_indices.push(idx);
            req_sg_infos.push(VkPipelineShaderStageRequiredSubgroupSizeCreateInfo {
                s_type: VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_REQUIRED_SUBGROUP_SIZE_CREATE_INFO,
                _pad0: 0,
                p_next: null(),
                required_subgroup_size: spec.required_subgroup_size.unwrap_or(32),
                _pad1: 0,
            });
        }
        if !active_indices.is_empty() {
            // `req_sg_infos` will not reallocate, so every `p_next` pointer remains valid for the batch call.
            let create_infos: Vec<VkComputePipelineCreateInfo> = active_indices
                .iter()
                .enumerate()
                .map(|(k, &idx)| {
                    let spec = &spirv[idx];
                    let p = &self.pipelines[idx];
                    VkComputePipelineCreateInfo {
                        s_type: VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO,
                        p_next: null(),
                        flags: 0,
                        stage: VkPipelineShaderStageCreateInfo {
                            s_type: VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO,
                            p_next: if spec.required_subgroup_size.is_some() {
                                (&req_sg_infos[k] as *const VkPipelineShaderStageRequiredSubgroupSizeCreateInfo).cast()
                            } else {
                                null()
                            },
                            flags: if spec.required_subgroup_size.is_some() {
                                VK_PIPELINE_SHADER_STAGE_CREATE_REQUIRE_FULL_SUBGROUPS_BIT
                            } else {
                                0
                            },
                            stage: VK_SHADER_STAGE_COMPUTE_BIT,
                            module: p.module,
                            p_name: c"main".as_ptr(),
                            p_specialization_info: null(),
                        },
                        layout: p.layout,
                        base_pipeline_handle: 0,
                        base_pipeline_index: -1,
                    }
                })
                .collect();
            let mut out_pipelines = vec![0 as VkPipeline; create_infos.len()];
            let rc = unsafe {
                (fns.create_compute_pipelines)(
                    d,
                    cache_guard.cache,
                    create_infos.len() as u32,
                    create_infos.as_ptr(),
                    null(),
                    out_pipelines.as_mut_ptr(),
                )
            };
            for (&idx, handle) in active_indices.iter().zip(out_pipelines) {
                self.pipelines[idx].pipeline = handle;
            }
            check("vkCreateComputePipelines", rc)?;
            if let Some(path) = cache_path.as_deref() {
                unsafe { save_pipeline_cache(d, fns, cache_guard.cache, &cache_key, path, loaded_from_disk, initial_blob.as_deref()) };
            }
        }
        drop(cache_guard);
        let sizes = VkDescriptorPoolSize { ty: VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, descriptor_count: MAX_SETS * MAX_BINDINGS as u32 };
        let dpci = VkDescriptorPoolCreateInfo {
            s_type: VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO,
            p_next: null(),
            flags: 0,
            max_sets: MAX_SETS,
            pool_size_count: 1,
            p_pool_sizes: &sizes,
        };
        check("vkCreateDescriptorPool", unsafe { (fns.create_descriptor_pool)(d, &dpci, null(), &mut self.desc_pool) })?;
        let cpci = VkCommandPoolCreateInfo { s_type: VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO, p_next: null(), flags: 0, queue_family_index: qfi };
        check("vkCreateCommandPool", unsafe { (fns.create_command_pool)(d, &cpci, null(), &mut self.cmd_pool) })?;
        let cbai = VkCommandBufferAllocateInfo {
            s_type: VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO,
            p_next: null(),
            command_pool: self.cmd_pool,
            level: VK_COMMAND_BUFFER_LEVEL_PRIMARY,
            command_buffer_count: 1,
        };
        check("vkAllocateCommandBuffers", unsafe { (fns.allocate_command_buffers)(d, &cbai, &mut self.cmd) })?;
        let fci = VkFenceCreateInfo { s_type: VK_STRUCTURE_TYPE_FENCE_CREATE_INFO, p_next: null(), flags: 0 };
        check("vkCreateFence", unsafe { (fns.create_fence)(d, &fci, null(), &mut self.fence) })?;
        if self.info.timestamp_period_ns.is_some() {
            let qpci = VkQueryPoolCreateInfo {
                s_type: VK_STRUCTURE_TYPE_QUERY_POOL_CREATE_INFO,
                p_next: null(),
                flags: 0,
                query_type: VK_QUERY_TYPE_TIMESTAMP,
                query_count: self.query_count(),
                pipeline_statistics: 0,
            };
            check("vkCreateQueryPool", unsafe { (fns.create_query_pool)(d, &qpci, null(), &mut self.query_pool) })?;
        }
        Ok(())
    }

    fn alloc(&self, size: u64, usage: u32, required: u32, preferred: u32) -> Result<(VkBuffer, VkDeviceMemory, u64, u32), VulkanError> {
        let size = size.max(16).checked_next_multiple_of(16).ok_or(VulkanError::OutOfBounds)?;
        if size > self.max_allocation {
            return Err(VulkanError::TooLarge { bytes: size, limit: self.max_allocation });
        }
        let bci = VkBufferCreateInfo {
            s_type: VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO,
            p_next: null(),
            flags: 0,
            size,
            usage,
            sharing_mode: VK_SHARING_MODE_EXCLUSIVE,
            queue_family_index_count: 0,
            p_queue_family_indices: null(),
        };
        let mut buffer = 0;
        // SAFETY: valid device and create info; the buffer is destroyed on every error path.
        unsafe {
            check("vkCreateBuffer", (self.fns.create_buffer)(self.device, &bci, null(), &mut buffer))?;
            let mut req = VkMemoryRequirements { size: 0, alignment: 0, memory_type_bits: 0, _pad: 0 };
            (self.fns.get_buffer_memory_requirements)(self.device, buffer, &mut req);
            let Some(mt) = find_memory_type(&self.mem_props, req.memory_type_bits, required, preferred) else {
                (self.fns.destroy_buffer)(self.device, buffer, null());
                return Err(VulkanError::NoMemoryType);
            };
            // The implementation may pad the allocation beyond the buffer's requested size.
            let heap = self.mem_props.memory_types[mt as usize].heap_index as usize;
            let limit = self.max_allocation.min(self.mem_props.memory_heaps[heap].size);
            if req.size > limit {
                (self.fns.destroy_buffer)(self.device, buffer, null());
                return Err(VulkanError::TooLarge { bytes: req.size, limit });
            }
            let mai = VkMemoryAllocateInfo { s_type: VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO, p_next: null(), allocation_size: req.size, memory_type_index: mt };
            let mut memory = 0;
            let rc = (self.fns.allocate_memory)(self.device, &mai, null(), &mut memory);
            if rc != VK_SUCCESS {
                (self.fns.destroy_buffer)(self.device, buffer, null());
                return Err(VulkanError::Vk { op: "vkAllocateMemory", code: rc });
            }
            let rc = (self.fns.bind_buffer_memory)(self.device, buffer, memory, 0);
            if rc != VK_SUCCESS {
                (self.fns.destroy_buffer)(self.device, buffer, null());
                (self.fns.free_memory)(self.device, memory, null());
                return Err(VulkanError::Vk { op: "vkBindBufferMemory", code: rc });
            }
            Ok((buffer, memory, size, self.mem_props.memory_types[mt as usize].property_flags))
        }
    }

    fn create_raw_buffer(&self, size: u64, site: &'static core::panic::Location<'static>) -> Result<RawBuffer, VulkanError> {
        if size > self.info.max_storage_buffer_range as u64 {
            return Err(VulkanError::TooLarge { bytes: size, limit: self.info.max_storage_buffer_range as u64 });
        }
        let usage = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT | VK_BUFFER_USAGE_TRANSFER_SRC_BIT | VK_BUFFER_USAGE_TRANSFER_DST_BIT;
        let (buffer, memory, size, _) = self.alloc(size, usage, VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT, 0)?;
        let mut m = self.meter.get();
        m.vram_bytes += size;
        m.vram_peak = m.vram_peak.max(m.vram_bytes);
        self.meter.set(m);
        Ok(RawBuffer { buffer, memory, size, logical_size: size, owner: 0, site })
    }

    /// Time and device memory so far ([`EngineMeter`]).
    pub(crate) fn meter(&self) -> EngineMeter {
        self.meter.get()
    }

    /// Start the peak of device-local bytes over from the bytes allocated now.
    pub(crate) fn reset_vram_peak(&self) {
        let mut m = self.meter.get();
        m.vram_peak = m.vram_bytes;
        self.meter.set(m);
    }

    /// Count `since`..now as time the queue held this engine's work.
    fn add_submitted(&self, since: std::time::Instant) {
        let mut m = self.meter.get();
        m.submitted_ns += since.elapsed().as_nanos() as u64;
        self.meter.set(m);
    }

    /// Bytes of device memory this engine's buffers may take together ([`capacity_of`]).
    pub(crate) fn capacity(&self) -> u64 {
        capacity_of(self.info.device_local_bytes)
    }

    /// Bytes the caches (the idle pool, [`DeviceCache`] holders) could give back now.
    fn evictable(&self) -> u64 {
        let holders: Vec<std::rc::Rc<dyn DeviceCache>> = self.caches.borrow().iter().filter_map(std::rc::Weak::upgrade).collect();
        self.pool.borrow().free_bytes + holders.iter().map(|h| h.evictable()).sum::<u64>()
    }

    /// Bytes resident on the device that no open account is charged for and no cache can give
    /// back: buffers allocated outside every account, or kept after their account closed (a
    /// committed table that later proofs open, a domain an open phase holds).
    fn fixed_bytes(&self) -> u64 {
        let used = self.budget.borrow().used;
        self.meter.get().vram_bytes.saturating_sub(used + self.evictable())
    }

    /// Bytes a new account may reserve now: the capacity less the open accounts' estimates and
    /// the fixed bytes. Caches do not count: they give their memory back on demand.
    pub(crate) fn headroom(&self) -> u64 {
        let reserved = self.budget.borrow().reserved;
        self.capacity().saturating_sub(reserved + self.fixed_bytes())
    }

    /// Open an account of `estimate` bytes for `phase` (the caller has checked
    /// [`Self::headroom`]); return its id.
    pub(crate) fn open_account(&self, phase: &'static str, estimate: u64) -> u64 {
        let mut b = self.budget.borrow_mut();
        b.next += 1;
        let id = b.next;
        b.open.insert(id, Account { phase, estimate, used: 0, peak: 0 });
        b.reserved += estimate;
        if let Some(t) = b.trace.as_mut() {
            t.insert(id, AccountTrace::default());
        }
        id
    }

    /// Close account `id` and return it. The buffers still charged to it stay resident, fixed
    /// until released ([`Self::fixed_bytes`]). Under `DSIG_VK_VRAM_TRACE` prints its peak by site.
    pub(crate) fn close_account(&self, id: u64) -> Option<Account> {
        let mut b = self.budget.borrow_mut();
        let a = b.open.remove(&id)?;
        b.reserved -= a.estimate;
        b.used -= a.used;
        if b.current == id {
            b.current = 0;
        }
        if let Some(t) = b.trace.as_mut().and_then(|t| t.remove(&id)) {
            let name = |s: Site| format!("{}:{}:{}", s.file().rsplit('/').next().unwrap_or(""), s.line(), s.column());
            let at_peak: Vec<String> = t.at_peak.iter().map(|&(s, bytes, n)| format!("{} {:.1} MB ({n})", name(s), bytes as f64 / 1e6)).collect();
            let mut sites: Vec<(Site, [u64; 4])> = t.sites.into_iter().collect();
            sites.sort_unstable_by_key(|&(s, e)| (std::cmp::Reverse(e[2]), s.file(), s.line(), s.column()));
            let sites: Vec<String> = sites.iter().map(|&(s, e)| format!("{} {:.1} MB ({})", name(s), e[2] as f64 / 1e6, e[3])).collect();
            eprintln!(
                "vram account {}: estimate {:.1} MB, peak {:.1} MB, left {:.1} MB; at peak: {}; every site at its most: {}",
                a.phase,
                a.estimate as f64 / 1e6,
                a.peak as f64 / 1e6,
                a.used as f64 / 1e6,
                at_peak.join(", "),
                sites.join(", ")
            );
        }
        Some(a)
    }

    /// Under `DSIG_VK_VRAM_TRACE`, print the current account's bytes now, the most at once since
    /// the last mark and each site's most in that interval, then start the next interval.
    pub(crate) fn trace_mark(&self, label: &str) {
        let mut b = self.budget.borrow_mut();
        let id = b.current;
        let Some(a) = b.open.get(&id).copied() else { return };
        let Some(t) = b.trace.as_mut().and_then(|t| t.get_mut(&id)) else { return };
        let mut sites: Vec<(Site, u64)> = t.mark_sites.drain().filter(|&(_, bytes)| bytes > 0).collect();
        sites.sort_unstable_by_key(|&(s, bytes)| (std::cmp::Reverse(bytes), s.file(), s.line(), s.column()));
        let sites: Vec<String> = sites
            .iter()
            .map(|&(s, bytes)| format!("{}:{}:{} {:.1} MB", s.file().rsplit('/').next().unwrap_or(""), s.line(), s.column(), bytes as f64 / 1e6))
            .collect();
        eprintln!("vram mark {} {label}: {:.1} MB now, {:.1} MB at most since the last mark: {}", a.phase, a.used as f64 / 1e6, t.mark_peak as f64 / 1e6, sites.join(", "));
        t.mark_peak = a.used;
        for (&site, e) in &t.sites {
            if e[0] > 0 {
                t.mark_sites.insert(site, e[0]);
            }
        }
    }

    /// Charge the buffers acquired from now on to account `id` (0: none); return the previous.
    pub(crate) fn set_account(&self, id: u64) -> u64 {
        std::mem::replace(&mut self.budget.borrow_mut().current, id)
    }

    pub(crate) fn account(&self, id: u64) -> Option<Account> {
        self.budget.borrow().open.get(&id).copied()
    }

    /// Hold (`true`) or let go of shared object `key`: a held one is not given back by its cache.
    pub(crate) fn pin(&self, key: SharedKey, hold: bool) {
        let mut b = self.budget.borrow_mut();
        let n = b.pins.entry(key).or_default();
        *n = if hold { *n + 1 } else { n.saturating_sub(1) };
        if *n == 0 {
            b.pins.remove(&key);
        }
    }

    pub(crate) fn is_pinned(&self, key: SharedKey) -> bool {
        self.budget.borrow().pins.contains_key(&key)
    }

    /// Whether `b` is charged to an open account (so not a cache's to give back).
    pub(crate) fn charged_to_open(&self, b: &RawBuffer) -> bool {
        b.owner != 0 && self.budget.borrow().open.contains_key(&b.owner)
    }

    /// Charge `raw` to the current account (none outside one).
    fn charge(&self, raw: &mut RawBuffer) {
        let mut b = self.budget.borrow_mut();
        let id = b.current;
        let Some(a) = b.open.get_mut(&id) else {
            raw.owner = 0;
            return;
        };
        raw.owner = id;
        a.used += raw.size;
        let new_peak = a.used > a.peak;
        a.peak = a.peak.max(a.used);
        let used = a.used;
        b.used += raw.size;
        if let Some(t) = b.trace.as_mut().and_then(|t| t.get_mut(&id)) {
            t.add(raw.buffer, raw.site, raw.size, used);
            if new_peak {
                t.snapshot();
            }
        }
    }

    /// Take `raw`'s bytes off the account it is charged to, if that is still open.
    fn uncharge(&self, raw: &RawBuffer) {
        let mut b = self.budget.borrow_mut();
        let Some(a) = b.open.get_mut(&raw.owner) else { return };
        a.used -= raw.size;
        b.used -= raw.size;
        if let Some(t) = b.trace.as_mut().and_then(|t| t.get_mut(&raw.owner)) {
            t.remove(raw.buffer);
        }
    }

    /// A buffer of at least `need` bytes for the current account. Inside an account the
    /// allocation may not take it past its estimate ([`VulkanError::OverEstimate`]); outside
    /// every account it may not take the device past what the open accounts leave. Caches give
    /// back memory first when the device would pass its capacity; a device that still refuses is
    /// [`VulkanError::DeviceFull`].
    pub(crate) fn acquire_buffer(&self, need: u64, site: &'static core::panic::Location<'static>, exact: bool) -> Result<RawBuffer, VulkanError> {
        let limit = self.info.max_storage_buffer_range as u64;
        if need > limit {
            return Err(VulkanError::TooLarge { bytes: need, limit });
        }
        let bucket = bucket_of(need, limit);
        let account = {
            let b = self.budget.borrow();
            b.open.get(&b.current).copied()
        };
        // Room left in the account; outside one, room left on the device beside the accounts.
        let room = match account {
            Some(a) => a.estimate - a.used,
            None => {
                let reserved = self.budget.borrow().reserved;
                self.capacity().saturating_sub(reserved + self.fixed_bytes())
            }
        };
        let full = |need: u64| {
            let a = account.unwrap_or(Account { phase: "no phase", estimate: room, used: 0, peak: 0 });
            VulkanError::OverEstimate { phase: a.phase, estimate: a.estimate, used: a.used, need }
        };
        // Inside an account only a buffer of exactly the bucket's size is reused, so what the
        // phase is charged follows from its sizes alone, not from what the pool holds.
        let widest = if exact || account.is_some() { bucket } else { bucket.saturating_mul(2) };
        let mut pool = self.pool.borrow_mut();
        let mut best_idx: Option<usize> = None;
        for (i, b) in pool.free.iter().enumerate() {
            if b.size >= bucket && b.size <= widest && b.size <= room {
                if best_idx.is_none_or(|bi| b.size < pool.free[bi].size) {
                    best_idx = Some(i);
                }
            }
        }
        if let Some(i) = best_idx {
            let mut raw = pool.free.swap_remove(i);
            pool.free_bytes -= raw.size;
            drop(pool);
            raw.logical_size = need;
            raw.site = site;
            self.charge(&mut raw);
            return Ok(raw);
        }
        drop(pool);
        if bucket > room {
            return Err(full(bucket));
        }
        self.make_room(bucket);
        let mut raw = match self.create_raw_buffer(bucket, site) {
            Err(VulkanError::Vk { code: VK_ERROR_OUT_OF_DEVICE_MEMORY, .. }) => {
                let a = account.unwrap_or(Account { phase: "no phase", estimate: 0, used: 0, peak: 0 });
                return Err(VulkanError::DeviceFull {
                    phase: a.phase,
                    estimate: a.estimate,
                    used: a.used,
                    need: bucket,
                    allocated: self.meter.get().vram_bytes,
                    capacity: self.capacity(),
                });
            }
            r => r?,
        };
        raw.logical_size = need;
        self.charge(&mut raw);
        Ok(raw)
    }

    /// Give back cache memory (the idle pool oldest first, then the [`DeviceCache`] holders)
    /// until `need` more bytes fit within [`Self::capacity`], or nothing more can be given.
    fn make_room(&self, need: u64) {
        let over = |e: &Self| (e.meter.get().vram_bytes + need).saturating_sub(e.capacity());
        let before = self.meter.get().vram_bytes;
        self.evict_pool(over(self));
        if over(self) > 0 {
            let holders: Vec<std::rc::Rc<dyn DeviceCache>> = {
                let mut hooks = self.caches.borrow_mut();
                hooks.retain(|w| w.strong_count() > 0);
                hooks.iter().filter_map(std::rc::Weak::upgrade).collect()
            };
            for h in holders {
                let short = over(self) + self.pool.borrow().free_bytes;
                if short == 0 {
                    break;
                }
                h.evict(short);
                // What the holder released came back through the pool.
                self.evict_pool(over(self));
            }
        }
        let mut m = self.meter.get();
        m.evicted_bytes += before.saturating_sub(m.vram_bytes);
        self.meter.set(m);
    }

    /// Zero and free idle pool buffers, oldest first, until `bytes` are freed or the pool is empty.
    pub(crate) fn evict_pool(&self, bytes: u64) {
        if bytes == 0 {
            return;
        }
        let evicted: Vec<RawBuffer> = {
            let mut pool = self.pool.borrow_mut();
            let (mut freed, mut k) = (0, 0);
            while freed < bytes && k < pool.free.len() {
                freed += pool.free[k].size;
                k += 1;
            }
            pool.free_bytes -= freed;
            pool.free.drain(..k).collect()
        };
        self.wipe_and_destroy(&evicted);
    }

    /// Register `holder` to be asked for room when an allocation needs it.
    pub(crate) fn add_cache(&self, holder: std::rc::Weak<dyn DeviceCache>) {
        self.caches.borrow_mut().push(holder);
    }

    /// Return `b` to the pool, off its account. Buffers that leave the pool (evicted for room,
    /// or dropping the engine) are zeroed on the device before their memory goes back to the
    /// driver, so a later allocation, possibly another process's, cannot read their contents.
    pub(crate) fn release_buffer(&self, b: RawBuffer) {
        self.uncharge(&b);
        let mut pool = self.pool.borrow_mut();
        pool.free_bytes += b.size;
        pool.free.push(b);
    }

    /// Zero `bufs` on the device in one submission (`vkCmdFillBuffer`), wait for it, then destroy
    /// them. Never called while a job is recording or in flight: buffers are released only
    /// outside [`Self::run_with`] or from its `map_out`, after the job's fence. If the fill
    /// cannot be submitted the buffers are destroyed anyway (the device is then lost or idle).
    fn wipe_and_destroy(&self, bufs: &[RawBuffer]) {
        let _ = self.fill_zero(bufs);
        for b in bufs {
            self.destroy_buffer(b);
        }
    }

    /// Order buffer accesses on our single queue, including earlier submissions. A fence
    /// permits host-side reuse of the command pool but does not replace this dependency.
    ///
    /// # Safety
    /// `cmd` is recording on this engine's compute queue family.
    unsafe fn device_barrier(&self, cmd: VkCommandBuffer) {
        let stages = VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT | VK_PIPELINE_STAGE_TRANSFER_BIT;
        let barrier = VkMemoryBarrier {
            s_type: VK_STRUCTURE_TYPE_MEMORY_BARRIER,
            p_next: null(),
            src_access_mask: VK_ACCESS_SHADER_WRITE_BIT | VK_ACCESS_TRANSFER_WRITE_BIT,
            dst_access_mask: VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT | VK_ACCESS_TRANSFER_READ_BIT | VK_ACCESS_TRANSFER_WRITE_BIT,
        };
        unsafe { (self.fns.cmd_pipeline_barrier)(cmd, stages, stages, 0, 1, &barrier, 0, null(), 0, null()) };
    }

    /// Keep each fill within 256 MiB. Large single fills can leave an unwritten
    /// tail on RADV 24.2.8, including when clearing a buffer before release.
    ///
    /// # Safety
    /// The buffer must be live and the range in bounds and four-byte aligned.
    /// The caller records on this queue with any previous accesses ordered.
    unsafe fn fill(&self, cmd: VkCommandBuffer, buffer: VkBuffer, mut offset: u64, mut size: u64, value: u32) {
        while size != 0 {
            let n = size.min(256 << 20);
            unsafe { (self.fns.cmd_fill_buffer)(cmd, buffer, offset, n, value) };
            size -= n;
            offset += n;
        }
    }

    fn fill_zero(&self, bufs: &[RawBuffer]) -> Result<(), VulkanError> {
        if bufs.is_empty() {
            return Ok(());
        }
        let d = self.device;
        let f = &self.fns;
        let cmd = self.cmd;
        // SAFETY: no submission is in flight (see `wipe_and_destroy`); every handle is live.
        unsafe {
            check("vkResetCommandPool", (f.reset_command_pool)(d, self.cmd_pool, 0))?;
            let bi = VkCommandBufferBeginInfo {
                s_type: VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO,
                p_next: null(),
                flags: VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT,
                p_inheritance_info: null(),
            };
            check("vkBeginCommandBuffer", (f.begin_command_buffer)(cmd, &bi))?;
            self.device_barrier(cmd);
            for b in bufs {
                self.fill(cmd, b.buffer, 0, b.size, 0);
            }
            check("vkEndCommandBuffer", (f.end_command_buffer)(cmd))?;
            let si = VkSubmitInfo {
                s_type: VK_STRUCTURE_TYPE_SUBMIT_INFO,
                p_next: null(),
                wait_semaphore_count: 0,
                p_wait_semaphores: null(),
                p_wait_dst_stage_mask: null(),
                command_buffer_count: 1,
                p_command_buffers: &cmd,
                signal_semaphore_count: 0,
                p_signal_semaphores: null(),
            };
            check("vkResetFences", (f.reset_fences)(d, 1, &self.fence))?;
            let submitted = std::time::Instant::now();
            check("vkQueueSubmit", (f.queue_submit)(self.queue, 1, &si, self.fence))?;
            let rc = (f.wait_for_fences)(d, 1, &self.fence, 1, u64::MAX);
            self.add_submitted(submitted);
            if rc != VK_SUCCESS {
                let _ = (f.device_wait_idle)(d);
                return Err(VulkanError::Vk { op: "vkWaitForFences", code: rc });
            }
        }
        Ok(())
    }

    pub(crate) fn pool_stats(&self) -> (usize, u64) {
        let pool = self.pool.borrow();
        (pool.free.len(), pool.free_bytes)
    }

    pub(crate) fn destroy_buffer(&self, b: &RawBuffer) {
        let mut m = self.meter.get();
        m.vram_bytes -= b.size;
        self.meter.set(m);
        // SAFETY: every job waits for its fence, so no submission references `b` any more.
        unsafe {
            (self.fns.destroy_buffer)(self.device, b.buffer, null());
            (self.fns.free_memory)(self.device, b.memory, null());
        }
    }

    fn ensure_staging(&self, size: u64) -> Result<(), VulkanError> {
        let mut st = self.staging.borrow_mut();
        if st.size >= size {
            return Ok(());
        }
        if st.buffer != 0 {
            // SAFETY: no submission is in flight between jobs.
            unsafe {
                st.wipe(self.device, &self.fns)?;
                (self.fns.unmap_memory)(self.device, st.memory);
                (self.fns.destroy_buffer)(self.device, st.buffer, null());
                (self.fns.free_memory)(self.device, st.memory, null());
            }
            *st = Staging::EMPTY;
        }
        if size > self.max_allocation {
            return Err(VulkanError::TooLarge { bytes: size, limit: self.max_allocation });
        }
        let want = size.checked_next_power_of_two().ok_or(VulkanError::OutOfBounds)?.max(1 << 20).min(self.max_allocation);
        let (buffer, memory, got, flags) = self.alloc(
            want,
            VK_BUFFER_USAGE_TRANSFER_SRC_BIT | VK_BUFFER_USAGE_TRANSFER_DST_BIT,
            VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT,
            VK_MEMORY_PROPERTY_HOST_CACHED_BIT,
        )?;
        let mut ptr: *mut c_void = null_mut();
        // SAFETY: host-visible memory, mapped whole once and kept mapped.
        let rc = unsafe { (self.fns.map_memory)(self.device, memory, 0, VK_WHOLE_SIZE, 0, &mut ptr) };
        if rc != VK_SUCCESS {
            unsafe {
                (self.fns.destroy_buffer)(self.device, buffer, null());
                (self.fns.free_memory)(self.device, memory, null());
            }
            return Err(VulkanError::Vk { op: "vkMapMemory", code: rc });
        }
        let coherent = flags & VK_MEMORY_PROPERTY_HOST_COHERENT_BIT != 0;
        *st = Staging { buffer, memory, size: got, mapped: ptr.cast(), coherent, dirty: 0 };
        Ok(())
    }

    /// The ring's command pools, command buffers, fences and buffer, made on first use (a failed
    /// attempt leaves what it made for the next one, or for `Drop`).
    fn ensure_ring(&self) -> Result<(), VulkanError> {
        let mut r = self.ring.borrow_mut();
        if !r.mapped.is_null() {
            return Ok(());
        }
        let (d, f) = (self.device, &self.fns);
        // SAFETY: every handle made here is this engine's and destroyed in `Drop`.
        unsafe {
            for k in 0..RING_SLOTS {
                if r.pools[k] == 0 {
                    let cpci = VkCommandPoolCreateInfo { s_type: VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO, p_next: null(), flags: 0, queue_family_index: self.qfi };
                    check("vkCreateCommandPool", (f.create_command_pool)(d, &cpci, null(), &mut r.pools[k]))?;
                }
                if r.cmds[k].is_null() {
                    let cbai = VkCommandBufferAllocateInfo {
                        s_type: VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO,
                        p_next: null(),
                        command_pool: r.pools[k],
                        level: VK_COMMAND_BUFFER_LEVEL_PRIMARY,
                        command_buffer_count: 1,
                    };
                    check("vkAllocateCommandBuffers", (f.allocate_command_buffers)(d, &cbai, &mut r.cmds[k]))?;
                }
                if r.fences[k] == 0 {
                    let fci = VkFenceCreateInfo { s_type: VK_STRUCTURE_TYPE_FENCE_CREATE_INFO, p_next: null(), flags: 0 };
                    check("vkCreateFence", (f.create_fence)(d, &fci, null(), &mut r.fences[k]))?;
                }
            }
        }
        let (buffer, memory, _, _) = self.alloc(
            RING_SLOTS as u64 * RING_SLOT_BYTES,
            VK_BUFFER_USAGE_TRANSFER_SRC_BIT,
            VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT,
            VK_MEMORY_PROPERTY_HOST_CACHED_BIT,
        )?;
        let mut ptr: *mut c_void = null_mut();
        // SAFETY: host-visible memory, mapped whole once and kept mapped.
        let rc = unsafe { (f.map_memory)(d, memory, 0, VK_WHOLE_SIZE, 0, &mut ptr) };
        if rc != VK_SUCCESS {
            unsafe {
                (f.destroy_buffer)(d, buffer, null());
                (f.free_memory)(d, memory, null());
            }
            return Err(VulkanError::Vk { op: "vkMapMemory", code: rc });
        }
        r.buffer = buffer;
        r.memory = memory;
        r.mapped = ptr.cast();
        Ok(())
    }

    /// Send `uploads` to the device through the ring: each slot is filled on the host (across the
    /// pool) and copied by its own submission, the next slot filled meanwhile. The caller's later
    /// submissions on the queue follow these in order; it starts them with a transfer barrier.
    ///
    /// # Safety
    /// `guard` is the ring of this engine; the destinations' ranges were checked.
    unsafe fn stream_uploads(&self, guard: &mut RingGuard<'_>, uploads: &[(&RawBuffer, u64, &[u8])]) -> Result<(), VulkanError> {
        let (d, f) = (self.device, &self.fns);
        let r = &mut *guard.ring;
        let mut pieces = uploads.iter().flat_map(|&(dst, offset, data)| {
            data.chunks(RING_SLOT_BYTES as usize).enumerate().map(move |(i, part)| (dst, offset + (i as u64) * RING_SLOT_BYTES, part))
        });
        let mut pending = pieces.next();
        while pending.is_some() {
            let k = r.next;
            r.next = (k + 1) % RING_SLOTS;
            if r.busy[k] {
                let rc = unsafe { (f.wait_for_fences)(d, 1, &r.fences[k], 1, u64::MAX) };
                if rc != VK_SUCCESS {
                    return Err(VulkanError::Vk { op: "vkWaitForFences", code: rc });
                }
                r.busy[k] = false;
            }
            let base = k as u64 * RING_SLOT_BYTES;
            // SAFETY: slot `k` is `RING_SLOT_BYTES` of the mapping and no submission reads it.
            let slot = unsafe { core::slice::from_raw_parts_mut(r.mapped.add(base as usize), RING_SLOT_BYTES as usize) };
            let mut regions: Vec<(&RawBuffer, VkBufferCopy)> = Vec::new();
            let mut used = 0u64;
            while let Some((dst, at, part)) = pending {
                let len = part.len() as u64;
                if used + len > RING_SLOT_BYTES {
                    break;
                }
                host_copy(part, &mut slot[used as usize..(used + len) as usize]);
                regions.push((dst, VkBufferCopy { src_offset: base + used, dst_offset: at, size: len }));
                used = (used + len).next_multiple_of(256).min(RING_SLOT_BYTES);
                pending = pieces.next();
            }
            r.dirty[k] = r.dirty[k].max(used);
            // SAFETY: the slot's command pool is idle (its fence was waited for).
            unsafe {
                let cmd = r.cmds[k];
                check("vkResetCommandPool", (f.reset_command_pool)(d, r.pools[k], 0))?;
                let bi = VkCommandBufferBeginInfo {
                    s_type: VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO,
                    p_next: null(),
                    flags: VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT,
                    p_inheritance_info: null(),
                };
                check("vkBeginCommandBuffer", (f.begin_command_buffer)(cmd, &bi))?;
                for (dst, region) in &regions {
                    if region.size > 0 {
                        // Leading UploadAt operations can overlap within a slot or across submissions.
                        self.device_barrier(cmd);
                        (f.cmd_copy_buffer)(cmd, r.buffer, dst.buffer, 1, region);
                    }
                }
                check("vkEndCommandBuffer", (f.end_command_buffer)(cmd))?;
                let si = VkSubmitInfo {
                    s_type: VK_STRUCTURE_TYPE_SUBMIT_INFO,
                    p_next: null(),
                    wait_semaphore_count: 0,
                    p_wait_semaphores: null(),
                    p_wait_dst_stage_mask: null(),
                    command_buffer_count: 1,
                    p_command_buffers: &cmd,
                    signal_semaphore_count: 0,
                    p_signal_semaphores: null(),
                };
                check("vkResetFences", (f.reset_fences)(d, 1, &r.fences[k]))?;
                check("vkQueueSubmit", (f.queue_submit)(self.queue, 1, &si, r.fences[k]))?;
                if self.first_submit.get().is_none() {
                    self.first_submit.set(Some(std::time::Instant::now()));
                }
            }
            r.busy[k] = true;
        }
        Ok(())
    }

    /// Record `ops` into one command buffer (full barrier between operations), submit, wait, and
    /// pass borrowed `HOST_CACHED` staging slices directly to `map_out` without intermediate heap copies.
    /// Leading uploads of at least [`RING_MIN_BYTES`] go ahead through the ring ([`Ring`]).
    pub(crate) fn run_with<R>(&self, ops: &[Op<'_>], map_out: impl FnOnce(&[&[u8]], Option<f64>) -> R) -> Result<R, VulkanError> {
        let started = std::time::Instant::now();
        self.first_submit.set(None);
        let out = self.run_job(ops, map_out);
        let mut m = self.meter.get();
        m.jobs += 1;
        m.run_ns += started.elapsed().as_nanos() as u64;
        self.meter.set(m);
        out
    }

    fn run_job<R>(&self, ops: &[Op<'_>], map_out: impl FnOnce(&[&[u8]], Option<f64>) -> R) -> Result<R, VulkanError> {
        let align = |x: u64| x.next_multiple_of(256);
        let mut staging_need = 0u64;
        let mut sets_need = 0u32;
        for op in ops {
            let bytes = match op {
                Op::Upload { dst, offset, data } => {
                    dst.check_range(*offset, data.len() as u64)?;
                    data.len() as u64
                }
                Op::Fill { dst, offset, size, .. } => {
                    dst.check_range(*offset, *size)?;
                    if !offset.is_multiple_of(4) || !size.is_multiple_of(4) {
                        return Err(VulkanError::OutOfBounds);
                    }
                    0
                }
                Op::Copy { src, src_offset, dst, dst_offset, size } => {
                    src.check_range(*src_offset, *size)?;
                    dst.check_range(*dst_offset, *size)?;
                    if src.buffer == dst.buffer && src_offset.abs_diff(*dst_offset) < *size {
                        return Err(VulkanError::OutOfBounds);
                    }
                    0
                }
                Op::Download { src, offset, len } => {
                    src.check_range(*offset, *len)?;
                    *len
                }
                Op::DownloadGather { src, offsets, elem_len } => {
                    if offsets.len() > u32::MAX as usize {
                        return Err(VulkanError::OutOfBounds);
                    }
                    for &off in *offsets {
                        src.check_range(off, *elem_len)?;
                    }
                    (offsets.len() as u64).checked_mul(*elem_len).ok_or(VulkanError::OutOfBounds)?
                }
                Op::Dispatch { buffers, .. } => {
                    for &(b, offset, len) in buffers {
                        b.check_range(offset, len)?;
                        // An unused zero-byte view still binds one byte of physical padding.
                        // Empty dummy inputs still need a legal one-byte descriptor.
                        let limit = self.info.max_storage_buffer_range as u64;
                        if len.max(1) > limit {
                            return Err(VulkanError::TooLarge { bytes: len.max(1), limit });
                        }
                        if !offset.is_multiple_of(BINDING_ALIGN) || offset >= b.size {
                            return Err(VulkanError::OutOfBounds);
                        }
                    }
                    sets_need += 1;
                    0
                }
                _ => 0,
            };
            staging_need = bytes.checked_next_multiple_of(256)
                .and_then(|n| staging_need.checked_add(n)).ok_or(VulkanError::OutOfBounds)?;
        }
        if sets_need > MAX_SETS {
            return Err(VulkanError::TooManyDispatches(sets_need as usize));
        }
        // The uploads before the job's first other operation, and their bytes.
        let lead = ops.iter().take_while(|op| matches!(op, Op::Upload { .. })).count();
        let lead_bytes: u64 = ops[..lead].iter().map(|op| if let Op::Upload { data, .. } = op { data.len() as u64 } else { 0 }).sum();
        let (ops, mut ring_guard) = if lead_bytes >= RING_MIN_BYTES {
            self.ensure_ring()?;
            let uploads: Vec<(&RawBuffer, u64, &[u8])> = ops[..lead]
                .iter()
                .map(|op| match op {
                    Op::Upload { dst, offset, data } => (*dst, *offset, *data),
                    _ => unreachable!("leading uploads"),
                })
                .collect();
            let mut guard = RingGuard { ring: self.ring.borrow_mut(), device: self.device, fns: &self.fns };
            // SAFETY: the ring is this engine's and the ranges were checked above.
            unsafe { self.stream_uploads(&mut guard, &uploads)? };
            staging_need -= ops[..lead].iter().map(|op| if let Op::Upload { data, .. } = op { (data.len() as u64).next_multiple_of(256) } else { 0 }).sum::<u64>();
            (&ops[lead..], Some(guard))
        } else {
            (ops, None)
        };
        self.ensure_staging(staging_need.max(256))?;
        // RAII guard ensures mapped host-visible staging memory is zeroized even if command
        // recording, submission, wait, or `map_out` returns early with `?` or unwinds.
        struct StagingWipeGuard<'a> {
            staging: std::cell::RefMut<'a, Staging>,
            device: VkDevice,
            fns: &'a DeviceFns,
        }
        impl Drop for StagingWipeGuard<'_> {
            fn drop(&mut self) {
                // SAFETY: every exit path either never submitted the command buffer or waited
                // for fence/device idle before dropping this guard.
                unsafe {
                    let _ = self.staging.wipe(self.device, self.fns);
                }
            }
        }
        let d = self.device;
        let f = &self.fns;
        let mut st_guard = StagingWipeGuard { staging: self.staging.borrow_mut(), device: d, fns: f };
        let st = &mut *st_guard.staging;
        let cmd = self.cmd;
        let mut downloads_at: Vec<(u64, u64)> = Vec::new();
        let mut uses_ts = false;
        // SAFETY: single-threaded engine; previous job's fence was waited on, so the pool,
        // descriptor sets and staging are free for reuse. Every pointer passed below outlives
        // its call.
        unsafe {
            check("vkResetCommandPool", (f.reset_command_pool)(d, self.cmd_pool, 0))?;
            check("vkResetDescriptorPool", (f.reset_descriptor_pool)(d, self.desc_pool, 0))?;
            let bi = VkCommandBufferBeginInfo {
                s_type: VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO,
                p_next: null(),
                flags: VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT,
                p_inheritance_info: null(),
            };
            check("vkBeginCommandBuffer", (f.begin_command_buffer)(cmd, &bi))?;
            if self.query_pool != 0 {
                (f.cmd_reset_query_pool)(cmd, self.query_pool, 0, self.query_count());
            }
            let profiling = self.prof && self.query_pool != 0;
            let mut profiled: Vec<(usize, u32)> = Vec::new();
            let mut cursor = 0u64;
            for op in ops {
                // The first operation also consumes writes from prior jobs and ring slots.
                self.device_barrier(cmd);
                match op {
                    Op::Upload { dst, offset, data } => {
                        host_copy(data, core::slice::from_raw_parts_mut(st.mapped.add(cursor as usize), data.len()));
                        st.dirty = st.dirty.max(cursor + data.len() as u64);
                        if !data.is_empty() {
                            let region = VkBufferCopy { src_offset: cursor, dst_offset: *offset, size: data.len() as u64 };
                            (f.cmd_copy_buffer)(cmd, st.buffer, dst.buffer, 1, &region);
                        }
                        cursor += align(data.len() as u64);
                    }
                    Op::Fill { dst, offset, size, value } => {
                        self.fill(cmd, dst.buffer, *offset, *size, *value);
                    }
                    Op::Copy { src, src_offset, dst, dst_offset, size } => {
                        if *size > 0 {
                            let region = VkBufferCopy { src_offset: *src_offset, dst_offset: *dst_offset, size: *size };
                            (f.cmd_copy_buffer)(cmd, src.buffer, dst.buffer, 1, &region);
                        }
                    }
                    Op::Download { src, offset, len } => {
                        if *len > 0 {
                            let region = VkBufferCopy { src_offset: *offset, dst_offset: cursor, size: *len };
                            (f.cmd_copy_buffer)(cmd, src.buffer, st.buffer, 1, &region);
                        }
                        downloads_at.push((cursor, *len));
                        cursor += align(*len);
                    }
                    Op::DownloadGather { src, offsets, elem_len } => {
                        let total = (offsets.len() as u64).saturating_mul(*elem_len);
                        if *elem_len > 0 && !offsets.is_empty() {
                            let mut regions = Vec::with_capacity(offsets.len());
                            for (i, &off) in offsets.iter().enumerate() {
                                regions.push(VkBufferCopy {
                                    src_offset: off,
                                    dst_offset: cursor + (i as u64) * (*elem_len),
                                    size: *elem_len,
                                });
                            }
                            (f.cmd_copy_buffer)(cmd, src.buffer, st.buffer, regions.len() as u32, regions.as_ptr());
                        }
                        downloads_at.push((cursor, total));
                        cursor += align(total);
                    }
                    Op::Dispatch { kernel, buffers, push, groups } => {
                        let p = &self.pipelines[*kernel];
                        if p.pipeline == 0 {
                            return Err(VulkanError::Vk { op: "unavailable optional pipeline", code: -13 });
                        }
                        if buffers.len() != p.bindings {
                            return Err(VulkanError::BindingMismatch { expected: p.bindings, got: buffers.len() });
                        }
                        let (x, y) = dispatch_grid(*groups, self.info.max_work_group_count_x, self.info.max_work_group_count_y)?;
                        let dsai = VkDescriptorSetAllocateInfo {
                            s_type: VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO,
                            p_next: null(),
                            descriptor_pool: self.desc_pool,
                            descriptor_set_count: 1,
                            p_set_layouts: &self.dsl[p.bindings],
                        };
                        let mut set = 0;
                        check("vkAllocateDescriptorSets", (f.allocate_descriptor_sets)(d, &dsai, &mut set))?;
                        let infos: Vec<VkDescriptorBufferInfo> =
                            buffers.iter().map(|&(b, offset, len)| VkDescriptorBufferInfo { buffer: b.buffer, offset, range: len.max(1) }).collect();
                        let writes: Vec<VkWriteDescriptorSet> = infos
                            .iter()
                            .enumerate()
                            .map(|(i, info)| VkWriteDescriptorSet {
                                s_type: VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET,
                                p_next: null(),
                                dst_set: set,
                                dst_binding: i as u32,
                                dst_array_element: 0,
                                descriptor_count: 1,
                                descriptor_type: VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
                                p_image_info: null(),
                                p_buffer_info: info,
                                p_texel_buffer_view: null(),
                            })
                            .collect();
                        (f.update_descriptor_sets)(d, writes.len() as u32, writes.as_ptr(), 0, null());
                        (f.cmd_bind_pipeline)(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, p.pipeline);
                        (f.cmd_bind_descriptor_sets)(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, p.layout, 0, 1, &set, 0, null());
                        let params = DispatchPush { args: *push, groups: *groups };
                        (f.cmd_push_constants)(cmd, p.layout, VK_SHADER_STAGE_COMPUTE_BIT, 0, size_of::<DispatchPush>() as u32, core::ptr::from_ref(&params).cast());
                        let prof_at = (profiling && *groups > 0 && profiled.len() < PROF_DISPATCHES as usize).then(|| 2 + 2 * profiled.len() as u32);
                        if let Some(q) = prof_at {
                            (f.cmd_write_timestamp)(cmd, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, self.query_pool, q);
                        }
                        if *groups > 0 {
                            (f.cmd_dispatch)(cmd, x, y, 1);
                        }
                        if let Some(q) = prof_at {
                            (f.cmd_write_timestamp)(cmd, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, self.query_pool, q + 1);
                            profiled.push((*kernel, u32::from_le_bytes([push[0], push[1], push[2], push[3]])));
                        }
                    }
                    Op::TimestampBegin | Op::TimestampEnd => {
                        if self.query_pool != 0 {
                            // Both boundaries must drain earlier work, including the upload
                            // before the first timestamp. Keep later compute and readback
                            // from overlapping the timestamp operation itself.
                            let index = u32::from(matches!(op, Op::TimestampEnd));
                            (f.cmd_write_timestamp)(cmd, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, self.query_pool, index);
                            let next = VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT | VK_PIPELINE_STAGE_TRANSFER_BIT;
                            (f.cmd_pipeline_barrier)(cmd, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, next, 0, 0, null(), 0, null(), 0, null());
                            uses_ts |= index == 0;
                        }
                    }
                }
            }
            let readback = downloads_at.iter().any(|&(_, len)| len != 0);
            if readback {
                // In particular this must follow a job's LAST download.
                let barrier = VkMemoryBarrier {
                    s_type: VK_STRUCTURE_TYPE_MEMORY_BARRIER,
                    p_next: null(),
                    src_access_mask: VK_ACCESS_TRANSFER_WRITE_BIT,
                    dst_access_mask: VK_ACCESS_HOST_READ_BIT,
                };
                (f.cmd_pipeline_barrier)(cmd, VK_PIPELINE_STAGE_TRANSFER_BIT, VK_PIPELINE_STAGE_HOST_BIT, 0, 1, &barrier, 0, null(), 0, null());
            }
            check("vkEndCommandBuffer", (f.end_command_buffer)(cmd))?;
            // Queue submission publishes host writes after non-coherent caches are flushed.
            st.flush(d, f)?;
            st.dirty = st.dirty.max(cursor);
            let si = VkSubmitInfo {
                s_type: VK_STRUCTURE_TYPE_SUBMIT_INFO,
                p_next: null(),
                wait_semaphore_count: 0,
                p_wait_semaphores: null(),
                p_wait_dst_stage_mask: null(),
                command_buffer_count: 1,
                p_command_buffers: &cmd,
                signal_semaphore_count: 0,
                p_signal_semaphores: null(),
            };
            check("vkResetFences", (f.reset_fences)(d, 1, &self.fence))?;
            let submitted = std::time::Instant::now();
            check("vkQueueSubmit", (f.queue_submit)(self.queue, 1, &si, self.fence))?;
            let rc = (f.wait_for_fences)(d, 1, &self.fence, 1, u64::MAX);
            self.add_submitted(self.first_submit.take().unwrap_or(submitted));
            if rc != VK_SUCCESS {
                // Never let the host touch staging or free buffers while the device may still run.
                let _ = (f.device_wait_idle)(d);
                return Err(VulkanError::Vk { op: "vkWaitForFences", code: rc });
            }
            if readback && !st.coherent {
                check("vkInvalidateMappedMemoryRanges", (f.invalidate_mapped)(d, 1, &st.range()))?;
            }
            let mut kernel_ns = None;
            if uses_ts && let Some(period) = self.info.timestamp_period_ns {
                let mut ts = [0u64; 2];
                let rc = (f.get_query_pool_results)(d, self.query_pool, 0, 2, 16, ts.as_mut_ptr().cast(), 8, VK_QUERY_RESULT_64_BIT | VK_QUERY_RESULT_WAIT_BIT);
                check("vkGetQueryPoolResults", rc)?;
                kernel_ns = Some((ts[1].wrapping_sub(ts[0]) & self.timestamp_mask) as f64 * period);
            }
            if let Some(period) = self.info.timestamp_period_ns
                && !profiled.is_empty()
            {
                let mut ts = vec![0u64; 2 * profiled.len()];
                let rc = (f.get_query_pool_results)(
                    d,
                    self.query_pool,
                    2,
                    ts.len() as u32,
                    ts.len() * 8,
                    ts.as_mut_ptr().cast(),
                    8,
                    VK_QUERY_RESULT_64_BIT | VK_QUERY_RESULT_WAIT_BIT,
                );
                check("vkGetQueryPoolResults", rc)?;
                let mut guard = PROFILE.lock().unwrap_or_else(|e| e.into_inner());
                let m = guard.get_or_insert_with(KernelProfile::new);
                for (i, key) in profiled.iter().enumerate() {
                    let e = m.entry(*key).or_insert((0, 0.0));
                    e.0 += 1;
                    e.1 += (ts[2 * i + 1].wrapping_sub(ts[2 * i]) & self.timestamp_mask) as f64 * period / 1e6;
                }
            }
            let out = {
                let borrowed: Vec<&[u8]> = downloads_at
                    .iter()
                    .map(|&(at, len)| std::slice::from_raw_parts(st.mapped.add(at as usize), len as usize))
                    .collect();
                map_out(&borrowed, kernel_ns)
            };
            st.wipe(d, f)?;
            drop(st_guard);
            drop(ring_guard.take());
            Ok(out)
        }
    }
}

impl Drop for Engine {
    fn drop(&mut self) {
        // SAFETY: handles are destroyed once, children before parents, after the device is idle.
        unsafe {
            let d = self.device;
            let f = &self.fns;
            let _ = (f.device_wait_idle)(d);
            let pooled: Vec<RawBuffer> = self.pool.get_mut().free.drain(..).collect();
            let _ = self.fill_zero(&pooled);
            for b in pooled {
                (f.destroy_buffer)(d, b.buffer, null());
                (f.free_memory)(d, b.memory, null());
            }
            let r = self.ring.get_mut();
            for k in 0..RING_SLOTS {
                if r.fences[k] != 0 {
                    (f.destroy_fence)(d, r.fences[k], null());
                }
                if r.pools[k] != 0 {
                    (f.destroy_command_pool)(d, r.pools[k], null());
                }
            }
            if r.buffer != 0 {
                (f.unmap_memory)(d, r.memory);
                (f.destroy_buffer)(d, r.buffer, null());
                (f.free_memory)(d, r.memory, null());
            }
            let st = self.staging.get_mut();
            if st.buffer != 0 {
                let _ = st.wipe(d, f);
                (f.unmap_memory)(d, st.memory);
                (f.destroy_buffer)(d, st.buffer, null());
                (f.free_memory)(d, st.memory, null());
            }
            if self.query_pool != 0 {
                (f.destroy_query_pool)(d, self.query_pool, null());
            }
            if self.fence != 0 {
                (f.destroy_fence)(d, self.fence, null());
            }
            if self.cmd_pool != 0 {
                (f.destroy_command_pool)(d, self.cmd_pool, null());
            }
            if self.desc_pool != 0 {
                (f.destroy_descriptor_pool)(d, self.desc_pool, null());
            }
            for p in &self.pipelines {
                if p.pipeline != 0 {
                    (f.destroy_pipeline)(d, p.pipeline, null());
                }
                if p.layout != 0 {
                    (f.destroy_pipeline_layout)(d, p.layout, null());
                }
                if p.module != 0 {
                    (f.destroy_shader_module)(d, p.module, null());
                }
            }
            for &l in &self.dsl {
                if l != 0 {
                    (f.destroy_descriptor_set_layout)(d, l, null());
                }
            }
            (f.destroy_device)(d, null());
            if self.owns_instance {
                (self.destroy_instance)(self.instance, null());
                close_loader(self.lib);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Exercise actual atexit callbacks in a child with a failing stderr.
    #[cfg(target_os = "linux")]
    #[test]
    fn tracing_survives_stderr_write_errors() {
        const CHILD: &str = "DSIG_TRACE_WRITE_ERROR_CHILD";
        if std::env::var_os(CHILD).is_some() {
            assert!(profiling_enabled() && crate::jobs_table_on());
            crate::count_call(std::panic::Location::caller(), std::time::Instant::now());
            return;
        }
        let full = std::fs::OpenOptions::new().write(true).open("/dev/full").unwrap();
        let child = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "ffi::tests::tracing_survives_stderr_write_errors", "--nocapture"])
            .env(CHILD, "1")
            .env("DSIG_VK_PROF", "1")
            .env("DSIG_VK_JOBS", "1")
            .stderr(full)
            .output().unwrap();
        assert!(child.status.success(), "traced process exited with {}", child.status);
        assert!(String::from_utf8_lossy(&child.stdout).contains("1 passed"));
    }

    #[test]
    fn embedded_workgroup_limits() {
        let mut limits = KernelLimits::default();
        for (i, &(bytes, bindings, required_subgroup_size, requires_subgroup_size_32, requires_coopmat_int8))
            in crate::KERNELS.iter().enumerate()
        {
            let words = crate::spirv_words(bytes);
            let spec = KernelSpec { words: &words, bindings, required_subgroup_size, requires_subgroup_size_32, requires_coopmat_int8 };
            assert!(limits.include(&spec).is_some(), "kernel {i} has an invalid local or required subgroup size");
        }
        assert_eq!(limits.dims, [972, 16, 1]);
        assert_eq!(limits.invocations, 972);
        assert_eq!(limits.subgroups, 8);
        assert_eq!(limits.bindings, 7);

        // Total 32 is insufficient when X itself is only 16.
        let mut words = [0, 0, 0, 0, 0, (6 << 16) | 16, 1, 17, 16, 2, 1];
        let check = |words: &[u32]| KernelLimits::default().include(&KernelSpec {
            words, bindings: 1, required_subgroup_size: Some(32), requires_subgroup_size_32: true, requires_coopmat_int8: false,
        });
        assert_eq!(check(&words), None);
        words[8] = 32;
        assert_eq!(check(&words), Some(()));
    }

    #[test]
    fn dispatch_grid_covers_exactly_the_logical_groups() {
        assert_eq!(dispatch_grid(0, 7, 3).unwrap(), (0, 1));
        assert_eq!(dispatch_grid(65_535, 65_535, 65_535).unwrap(), (65_535, 1));
        assert_eq!(dispatch_grid(65_536, u32::MAX, 65_535).unwrap(), (32_768, 2));
        for groups in 1..=21 {
            let (x, y) = dispatch_grid(groups, 7, 3).unwrap();
            assert!(x <= 7 && y <= 3);
            let ids = (0..y).flat_map(|row| (0..x).map(move |col| row * x + col));
            assert!(ids.filter(|&id| id < groups).eq(0..groups));
        }
        for groups in [65_537, 1 << 24, 1 << 30, 65_535 * 65_535] {
            let (x, y) = dispatch_grid(groups, 65_535, 65_535).unwrap();
            assert!(x <= 65_535 && y <= 65_535 && groups <= x * y && x * y - groups < y);
        }
        assert!(dispatch_grid(22, 7, 3).is_err());
        assert!(dispatch_grid(1, 0, 3).is_err());
        assert!(dispatch_grid(1, 7, 0).is_err());
        assert!(dispatch_grid(u32::MAX, u32::MAX, u32::MAX).is_err());
    }

    #[test]
    fn pooled_capacity_does_not_extend_the_logical_range() {
        let raw = RawBuffer { buffer: 0, memory: 0, size: 4096, logical_size: 48, owner: 0, site: core::panic::Location::caller() };
        assert!(raw.check_range(32, 16).is_ok());
        for (offset, length) in [(32, 17), (49, 0), (u64::MAX, 2)] {
            assert!(matches!(raw.check_range(offset, length), Err(VulkanError::OutOfBounds)));
        }
    }

    #[test]
    fn staging_ring_and_readback_preserve_operation_order() {
        use crate::{Device, Error, Step};
        let dev = match Device::open() {
            Ok(dev) => dev,
            Err(e) => {
                assert!(std::env::var_os("DSIG_VULKAN_REQUIRE_GPU").is_none(), "Vulkan GPU required: {e}");
                eprintln!("skipped: no Vulkan device ({e})");
                return;
            }
        };
        let buf = dev.buffer(RING_SLOT_BYTES).unwrap();
        let data = vec![1u8; RING_SLOT_BYTES as usize];
        // Overwrite across slots and within one slot. End the job without a consumer.
        dev.run_with(
            &[Step::Upload(&buf, &data), Step::UploadAt(&buf, 4, &[2; 8]), Step::UploadAt(&buf, 8, &[3; 4])],
            |_| (),
        ).unwrap();

        // Force the cache management path even if the selected type is coherent.
        dev.eng.staging.borrow_mut().coherent = false;
        dev.run_with(
            &[
                Step::Copy(&buf, 0, &buf, 16, 12),
                Step::ZeroAt(&buf, 12, 0),
                Step::UploadAt(&buf, 0, &[4; 4]),
                Step::Download(&buf, 0, 4),
                Step::Download(&buf, buf.size(), 0),
                Step::DownloadGather(&buf, &[24, 16, 20, 24], 4),
            ],
            |out| {
                assert_eq!(out[0], &[4; 4]);
                assert!(out[1].is_empty());
                assert_eq!(out[2], &[3, 3, 3, 3, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3]);
            },
        ).unwrap();
        assert_eq!(dev.run_with(&[Step::Copy(&buf, 0, &buf, 4, 8)], |_| ()), Err(Error::Vulkan(VulkanError::OutOfBounds)));
    }

    #[test]
    fn pipeline_cache_envelope_round_trip_and_rejects_corruption() {
        let key = PipelineCacheKey {
            vendor_id: 0x1002,
            device_id: 0x73df,
            driver_version: 0x0600_0001,
            driver_uuid: [0x33; 16],
            uuid: [0x11; 16],
            spirv_hash: [0x22; 32],
        };
        let payload = b"vulkan-driver-pipeline-cache-blob-bytes";
        let encoded = encode_pipeline_cache_file(&key, payload);
        assert_eq!(decode_pipeline_cache_file(&key, &encoded), Some(payload.as_slice()));

        // Every byte in the header or payload is authenticated.
        for pos in [0usize, 8, 12, 16, 20, 36, 52, 84, 92, encoded.len() - 1] {
            let mut bad = encoded.clone();
            bad[pos] ^= 1;
            assert!(decode_pipeline_cache_file(&key, &bad).is_none(), "flipped byte {pos} must be rejected");
        }
        assert!(decode_pipeline_cache_file(&key, &encoded[..encoded.len() - 1]).is_none());
        let mut extended = encoded.clone();
        extended.push(0);
        assert!(decode_pipeline_cache_file(&key, &extended).is_none());
        assert!(decode_pipeline_cache_file(&key, &encode_pipeline_cache_file(&key, &[])).is_none());

        // A changed device/driver/SPIR-V key rejects the old file.
        let mut other = key.clone();
        other.driver_uuid[0] ^= 1;
        assert_ne!(key.file_name(), other.file_name());
        assert!(decode_pipeline_cache_file(&other, &encoded).is_none());
        let mut other = key.clone();
        other.spirv_hash[0] ^= 1;
        assert!(decode_pipeline_cache_file(&other, &encoded).is_none());
    }

    #[test]
    fn pipeline_cache_atomic_write_and_read_round_trip() {
        let key = PipelineCacheKey {
            vendor_id: 0x1002,
            device_id: 0x73df,
            driver_version: 1,
            driver_uuid: [0x33; 16],
            uuid: [0xab; 16],
            spirv_hash: [0xcd; 32],
        };
        let dir = std::env::temp_dir().join(format!("dsig-vk-cache-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let path = dir.join(key.file_name());
        write_pipeline_cache_file_atomic(&path, &key, b"blob-v1").unwrap();
        assert_eq!(read_pipeline_cache_file(&path, &key).as_deref(), Some(b"blob-v1".as_slice()));
        write_pipeline_cache_file_atomic(&path, &key, b"blob-v2-updated").unwrap();
        assert_eq!(read_pipeline_cache_file(&path, &key).as_deref(), Some(b"blob-v2-updated".as_slice()));
        // No temp files left behind.
        let entries: Vec<_> = std::fs::read_dir(&dir).unwrap().map(|e| e.unwrap().file_name()).collect();
        assert_eq!(entries.len(), 1);
        let _ = std::fs::remove_dir_all(&dir);
    }
}
