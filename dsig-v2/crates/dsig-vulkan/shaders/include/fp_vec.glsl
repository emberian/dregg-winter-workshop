// Loading and storing FP_LIMBS-limb elements held as FP_LIMBS / 4 uvec4 words (after montfp.glsl).
// The macro parameters avoid swizzle letters: a parameter named x would replace the .x below.

#define FP_VECS (FP_LIMBS / 4)

#define FP_LOAD(BUF_, E_, DST_) \
    [[unroll]] for (int v_ = 0; v_ < FP_VECS; ++v_) { \
        uvec4 q_ = BUF_[(E_) * FP_VECS + v_]; \
        DST_[4 * v_] = q_.x; DST_[4 * v_ + 1] = q_.y; DST_[4 * v_ + 2] = q_.z; DST_[4 * v_ + 3] = q_.w; \
    }

#define FP_STORE(BUF_, E_, SRC_) \
    [[unroll]] for (int v_ = 0; v_ < FP_VECS; ++v_) { \
        BUF_[(E_) * FP_VECS + v_] = uvec4(SRC_[4 * v_], SRC_[4 * v_ + 1], SRC_[4 * v_ + 2], SRC_[4 * v_ + 3]); \
    }

void fp_zero(out uint a[FP_LIMBS]) {
    [[unroll]] for (int k = 0; k < FP_LIMBS; ++k) {
        a[k] = 0u;
    }
}
