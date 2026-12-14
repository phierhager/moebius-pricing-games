"""Stochastic gradient noise (Figure 2, right panel).

First-price procurement auction, n = 3 bidders, uniform costs, N = 50 types with equal steps of
the loss coordinate, floor 1/8, from complete pooling.  Each type observes its payoff gradient
with independent Gaussian noise of standard deviation sigma = 1 per sample.
* constant step h (largest CFL step) and mini-batches of M samples (noise sd 1/sqrt(M));
* Robbins-Monro steps h_k = h (1 + k/k0)^(-0.7), single samples.
Output: stochastic_rates.dat with columns k (rounds) and max_i |beta^k_i - hat beta_i|.
"""
import numpy as np

N = 50
n = 3


def setup():
    i = np.arange(N + 1)
    A = 1 - i / N
    c = 1 - np.sqrt(A)  # S^2 = A for uniform costs
    c[-1] = 1.0
    mu = c.copy()
    D = np.full(N, 1.0 / N)
    return A, D, mu


def rest(A, D, mu, ell):
    r = np.empty(N + 1)
    r[N] = mu[N]
    for k in range(N - 1, -1, -1):
        r[k] = max((A[k] * r[k + 1] + D[k] * mu[k]) / (A[k] + D[k]), min(mu[k] + ell * A[k], mu[N]))
    return r


def run(K, ell, sigma, steps_fn, seed):
    A, D, mu = setup()
    r = rest(A, D, mu, ell)
    rng = np.random.default_rng(seed)
    beta = np.ones(N + 1)
    marks = np.unique(np.round(np.logspace(0, np.log10(K), 200)).astype(int))
    out = []
    j = 0
    for k in range(1, K + 1):
        h = steps_fn(k - 1)
        d = beta[1:] - beta[:-1]
        G = A[:-1] - D * (beta[:-1] - mu[:-1]) / np.maximum(d, ell * D)
        xi = sigma * rng.standard_normal(N) if sigma > 0 else 0.0
        beta[:-1] = np.minimum(1.0, np.maximum(mu[:-1], beta[:-1] + h * (G + xi)))
        beta[N] = 1.0
        if j < len(marks) and k == marks[j]:
            out.append((k, np.max(np.abs(beta - r))))
            j += 1
    return np.array(out)


if __name__ == "__main__":
    ell = 1 / 8
    hmax = ell**2 / N  # R = 1
    K = 2_000_000
    cols = {}
    for M in (1, 16, 256):
        res = run(K, ell, 1 / np.sqrt(M), lambda k: hmax, seed=M)
        cols[f"const{M}"] = res
        print("const", M, res[-1])
    res = run(K, ell, 1.0, lambda k: hmax * (1 + k / 1e4) ** (-0.7), seed=7)
    cols["rm"] = res
    print("rm", res[-1])
    res = run(K, ell, 0.0, lambda k: hmax, seed=0)
    cols["free"] = res
    ks = cols["rm"][:, 0]
    data = np.column_stack([ks] + [np.interp(ks, cols[n][:, 0], cols[n][:, 1]) for n in ("free", "const1", "const16", "const256", "rm")])
    np.savetxt("stochastic_rates.dat", data, header="k free const1 const16 const256 rm", comments="")
