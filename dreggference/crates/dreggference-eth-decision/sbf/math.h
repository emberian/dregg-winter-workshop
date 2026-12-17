/* lean.h includes <math.h> only for float fallbacks the unboxed export never
   calls; the SBF toolchain has no libc. Declarations and builtins suffice. */
#pragma once
#define signbit(x) __builtin_signbit(x)
#define isnan(x) __builtin_isnan(x)
#define NAN __builtin_nan("")
#define INFINITY __builtin_inf()
double fmin(double, double);
double fmax(double, double);
float fminf(float, float);
float fmaxf(float, float);
