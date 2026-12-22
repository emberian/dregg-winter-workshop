import numpy as np
rng = np.random.default_rng(1)
vals = []
for _ in range(300):
    R = rng.choice([0, 0, 1, -1], size=(256, 2048)).astype(np.float64)
    vals.append(np.linalg.eigvalsh(R @ R.T)[-1])
v = np.array(vals)
print("s1(R R^T) over 300 samples: mean %.0f sd %.1f max %.0f" % (v.mean(), v.std(), v.max()))
for s1 in [1876, v.max(), v.mean() + 20 * v.std()]:
    print("s1=%.0f -> isotropic width (1+s1/1600)^-1/2 = %.4f" % (s1, (1 + s1 / 1600) ** -0.5))
