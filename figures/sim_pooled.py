"""Complete pooling in the uniform duopoly (Figure 1).

Coefficients A = 1 - c, B = 1, mu = c, cap 1, datum b = 1.  The solution is
beta(t, c) = 1 - f(t)(1 - c), where f inverts F(f) = -f/2 - log(1 - 2f)/4.
(a) pooled_profiles.dat: the exact profile; pooled_grid.dat: Algorithm 1 (N = 40, ell = N^(-1/2)).
(b) pooled_convergence.dat: sup over grid times kh <= T and types of |beta^k_i - beta(kh, c_i)|
    against N, for floors ell_N = N^(-1/3) and ell_N = N^(-1/2), steps h = ell^2 / N.
"""
import numpy as np


def f_of_t(t):
    """Invert F(f) = -f/2 - log(1-2f)/4 on [0, 1/2) by bisection (vectorized)."""
    t = np.asarray(t, dtype=float)
    lo, hi = np.zeros_like(t), np.full_like(t, 0.5)
    for _ in range(200):
        mid = (lo + hi) / 2
        F = -mid / 2 - np.log1p(-2 * mid) / 4
        go = F < t
        lo = np.where(go, mid, lo)
        hi = np.where(go, hi, mid)
    return (lo + hi) / 2


def exact(t, c):
    return 1 - f_of_t(t) * (1 - c)


def run(N, ell, T, record=None):
    c = np.arange(N + 1) / N
    A = 1 - c
    D = 1.0 / N
    mu = c.copy()
    h = min(ell, ell**2 * D)
    beta = np.ones(N + 1)
    steps = int(np.floor(T / h))
    err = 0.0
    snaps = {}
    rec = sorted(record or [])
    j = 0
    for k in range(1, steps + 1):
        d = beta[1:] - beta[:-1]
        G = A[:-1] - D * (beta[:-1] - mu[:-1]) / np.maximum(d, ell * D)
        beta[:-1] = np.minimum(1.0, np.maximum(mu[:-1], beta[:-1] + h * G))
        beta[N] = 1.0
        t = k * h
        if k % max(1, steps // 400) == 0 or k == steps:
            err = max(err, np.max(np.abs(beta - exact(t, c))))
        while j < len(rec) and t >= rec[j]:
            snaps[rec[j]] = beta.copy()
            j += 1
    return err, snaps, c


if __name__ == "__main__":
    times = [0.01, 0.05, 0.2, 0.6, 2.0]
    _, snaps, c20 = run(40, 40 ** (-1 / 2), 2.1, record=times)
    cc = np.linspace(0, 1, 101)
    with open("pooled_profiles.dat", "w") as fh:
        fh.write("c " + " ".join(f"ex{i}" for i in range(len(times))) + "\n")
        for x in cc:
            fh.write(f"{x:.4f} " + " ".join(f"{exact(t, x):.6f}" for t in times) + "\n")
    with open("pooled_grid.dat", "w") as fh:
        fh.write("c " + " ".join(f"gr{i}" for i in range(len(times))) + "\n")
        for i, x in enumerate(c20):
            fh.write(f"{x:.4f} " + " ".join(f"{snaps[t][i]:.6f}" for t in times) + "\n")
    rows = []
    for N in [25, 50, 100, 200, 400, 800]:
        e1, _, _ = run(N, N ** (-1 / 3), 2.0)
        e2, _, _ = run(N, N ** (-1 / 2), 2.0)
        rows.append((N, e1, e2))
        print(N, e1, e2)
    np.savetxt("pooled_convergence.dat", np.array(rows), header="N err13 err12", comments="")
