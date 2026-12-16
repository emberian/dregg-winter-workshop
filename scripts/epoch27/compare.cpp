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
