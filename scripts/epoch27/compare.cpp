// Trusted local GPU comparison only. Private probes never leave this process.
#include "stream-gpu.h"
#include <algorithm>
#include <cstdio>
#include <openssl/crypto.h>
using namespace dpw;
namespace {
auto params = stream_params::everyday80();
std::unique_ptr<gpu_ctx, decltype(&gpu_free)> ctx(nullptr,gpu_free);
std::unique_ptr<stream_gpu> gpu;
std::shared_ptr<void> persistent;
digest seed() {
    digest d{}; d.fill(19); return d;
}
void init() {
    if (gpu) return;
    set_threads(2);
    std::string err;
    ctx.reset(gpu_init(err));
    if (ctx) gpu=stream_gpu::open(ctx.get(),err);
    if (!gpu || !gpu->supports_pack_blocks_gpu(2048)) {
        fprintf(stderr,"Vulkan: %s\n",err.c_str()); abort();
    }
    fprintf(stderr,"device %s\n",gpu_desc(ctx.get()).c_str());
}
stream_weight weight(size_t k,size_t n,const int8_t *v) {
    stream_weight w; w.k=k; w.n=n; w.w8=v; return w;
}
}
extern "C" void adjoint(size_t id,size_t k,size_t n,const int8_t *v,const uint64_t *in,uint64_t *out) {
    init();
    if (k*n>64ULL<<20 || k>17408 || n>32768) abort();
    const size_t len=((n+2047)/2048)*2048;
    std::vector<uint64_t> probes(in,in+2*len),answers,m1,m2;
    std::string err;
    if (!gpu->local_adjoint(seed(),id,weight(k,n,v),probes,answers,m1,m2,err) ||
        m1.size()!=len || m2.size()!=len || answers.size()!=32*len) {
        fprintf(stderr,"adjoint: %s\n",err.c_str()); abort();
    }
    for(auto *a:{&m1,&m2,&answers}) out=std::copy(a->begin(),a->end(),out);
    for(auto *a:{&probes,&answers}) OPENSSL_cleanse(a->data(),a->size()*sizeof(uint64_t));
}
extern "C" void pack(size_t id,size_t k,size_t n,const int8_t *v,const uint64_t *key,uint64_t *out,bool first){
    init();
    if (first) persistent.reset();
    std::vector<stream_packed_job> jobs(1);
    auto &j=jobs[0];
    j.layer=id; j.packed_rows=1; j.w=weight(k,n,v); j.w.dev=&persistent;
    stream_pack_stats st;
    stream_pack_packed(params,seed(),key,jobs,gpu.get(),&st);
    if (st.device_horner_blocks!=(n+2047)/2048 || j.out.size()!=st.device_horner_blocks*2048) abort();
    std::copy_n(j.out.data(),n,out);
}

// Public BSGS setup only. Each column of the result is a length-2048
// polynomial. The 31-coefficient negacyclic halo is already centered.
extern "C" double correlate_public(const uint8_t *raw, size_t k, size_t n,
                                   const int64_t *windows, uint64_t *const *cols) {
    init();
    std::string err;
    ptq1_quantized_weight qw;
    if (!ptq1_quantize_columns(raw,k,n,PTQ1_SCALE_COL_MAX_NORM7,7,qw,err)) {
        fprintf(stderr,"public weight: %s\n",err.c_str()); abort();
    }
    std::shared_ptr<void> dev;
    auto sw=qw.view(&dev);
    constexpr size_t rows=128;
    std::vector<int64_t> slab(rows*k);
    std::vector<uint64_t> res;
    gpu->kernel_ms=0;
    for (size_t start=0; start<2048; start+=rows) {
        for (size_t b=0; b<k/32; ++b) {
            const int64_t *src=windows+b*(2048+31)+start;
            for (size_t r=0; r<rows; ++r)
                std::copy_n(src+r,32,slab.data()+r*k+b*32);
        }
        if (!gpu->scan(sw,slab.data(),rows,res,err) || res.size()!=rows*n) {
            fprintf(stderr,"public scan: %s\n",err.c_str()); abort();
        }
        for (size_t j=0; j<n; j+=32)
            for (size_t r=0; r<rows; ++r)
                for(size_t c=j; c<j+32; ++c) cols[c][start+r]=res[r*n+c];
    }
    return gpu->kernel_ms;
}
