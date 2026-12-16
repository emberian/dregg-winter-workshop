// GPU engine of the StreamReinsPIRe server (Metal or Vulkan, through the stream_dev calls of dark-pouw-gpu.h): the
// chain inputs of the packing and the scan Y = B W mod q. Both are element for element the CPU results. On a device that
// needs more than one run per block (stream_dev_block_runs), a block is computed again until two runs agree.
#pragma once

#include "dark-pouw-gpu.h"
#include "stream-reinspire.h"

#include <functional>
#include <map>
#include <memory>

namespace dpw {

class stream_gpu : public stream_block_engine {
  public:
    // nullptr when the device context cannot be made; err says why
    static std::unique_ptr<stream_gpu> open(gpu_ctx * ctx, std::string & err, bool verify_twice = false);
    ~stream_gpu() override;

    bool supports(int ring_n) const override { return ring_n == 256 || ring_n == 2048 || ring_n == 4096; }
    bool supports_pack_blocks_gpu(int ring_n) const override;
    bool chain_inputs(int ring_n, const std::vector<uint64_t> & a_specs, const stream_weight & w, int jb, std::vector<uint64_t> out[2],
                      std::string & err) override;
    bool chain_inputs_packed(int ring_n, const std::vector<uint64_t> & a_specs, const stream_weight & w,
                             int packed_rows, int block_cols, int jb, std::vector<uint64_t> out[2],
                             std::string & err) override;
    bool pack_blocks_gpu(int ring_n, int z_bits, int ell,
                         const std::vector<uint64_t> & a_specs, const stream_weight & w,
                         int packed_rows, int block_cols,
                         const uint64_t * ksk_a_hat, const uint64_t * key_slots,
                         const std::vector<int> & jbs, bool want_masks,
                         std::vector<uint64_t> & out_blocks,
                         std::vector<uint64_t> * a1_blocks, std::vector<uint64_t> * a2_blocks,
                         std::string & err) override;
    bool pack_window(const stream_params &, const std::vector<std::vector<uint64_t>> &,
                     const uint64_t *, const uint64_t *, std::vector<stream_packed_job> &) override;
    // Buyer-local only. Probes and the resulting contractions must stay private.
    bool local_adjoint(const digest & seed, uint64_t layer, const stream_weight & w,
                       const std::vector<uint64_t> & probes, std::vector<uint64_t> & answers,
                       std::vector<uint64_t> & m1, std::vector<uint64_t> & m2, std::string & err);
    // out = B W mod q (rows x N) for int8 (ColMaxNorm7), 2-bit packed ternary PTQ1_0, or int16 (ColMaxNorm8 / ColSharedExp) weights; |b| <= q / 2
    bool scan(const stream_weight & w, const int64_t * b, size_t rows, std::vector<uint64_t> & out, std::string & err);

    // Background packing: when set, preempt_point runs before every device submission of chain_inputs_packed and
    // pack_blocks_gpu (it may block), and pack_blocks_gpu submits at most preempt_slice_blocks blocks at a time
    // (0: the caller's batch). The blocks of a batch are independent, so the results do not change.
    std::function<void()> preempt_point;
    size_t preempt_slice_blocks = 0;

    int block_runs() const { return runs; }
    bool has_wmma_i8() const;
    double kernel_ms = 0;
    size_t recomputed = 0;   // blocks whose first runs differed and were computed again
    size_t f_cache_hits = 0; // persistent CRS F_hat cache hits (OP_COLSPEC skipped)
    size_t f_cache_misses = 0;

  private:
    bool pack_range(size_t offset, size_t total, int ring_n, int z_bits, int ell,
                         const std::vector<uint64_t> & a_specs, const stream_weight & w,
                         int packed_rows, int block_cols,
                         const uint64_t * ksk_a_hat, const uint64_t * key_slots,
                         const std::vector<int> & jbs, bool want_masks,
                         std::vector<uint64_t> & out_blocks,
                         std::vector<uint64_t> * a1_blocks, std::vector<uint64_t> * a2_blocks,
                         std::string & err, const std::vector<uint64_t> * probes = nullptr);
    struct tables;
    struct packed;
    struct f_cache_state;
    stream_gpu() = default;
    int runs = 1;
    int fault_runs = 0; // DPW_STREAM_FAULT_RUNS (testing): the first so many runs of every block come back wrong
    tables * ring_tables(int ring_n, std::string & err);
    // The device copy of w, taken from or left in the slot of w when it has one.
    std::shared_ptr<packed> device_weight(const stream_weight & w, std::string & err);
    bool upload_aspecs(tables * t, const std::vector<uint64_t> & a_specs, std::string & err);

    stream_dev * dev = nullptr;
    std::map<int, std::unique_ptr<tables>> rings;
    std::unique_ptr<f_cache_state> fcache;
    uint64_t next_weight_id = 0;
};

} // namespace dpw
