"""Algorithm 1 on six Moebius pricing games (Figure 1a).

Every game is standard (A = X(1) - X), so on the grid with equal steps of the loss coordinate
the data are A_i = A(0)(1 - i/N), Delta_i = A(0)/N and mu_i = mu(c_i); only the anchor in the
loss coordinate distinguishes the games.  Each run starts from complete pooling at the cap, uses
the floor ell (the sorting floor where it exists) and the largest step allowed by the CFL
condition h <= ell, h R <= ell^2 Delta.  Output: general_rates.dat with columns t and the
normalized errors max_i |beta^k_i - hat beta_i| / R of the six games.
"""
import numpy as np
from math import comb

N = 100


def binom_cdf_terms(F, S, n, K):
    """Q_K = P(at most K-1 of n-1 rivals below) and its density factor q_K / f."""
    Q = sum(comb(n - 1, j) * F**j * S ** (n - 1 - j) for j in range(K))
    q = (n - 1) * comb(n - 2, K - 1) * F ** (K - 1) * S ** (n - 1 - K)
    return Q, q


def game(name):
    """Return (A, mu, cap, label) as functions of the type c (uniform costs unless noted)."""
    if name == "fpa3":  # first-price, n = 3, density 2(1+c)/3
        F = lambda c: (c + c * c / 2) / 1.5
        n = 3
        A = lambda c: (1 - F(c)) ** (n - 1)
        return A, (lambda c: c), 1.0
    if name == "payasbid":  # n = 4 bidders, K = 2 units
        A = lambda c: binom_cdf_terms(c, 1 - c, 4, 2)[0]
        return A, (lambda c: c), 1.0
    if name == "gfp":  # n = 4, click-through rates (1, 1/2, 1/4)
        al = [1.0, 0.5, 0.25, 0.0]
        def A(c):
            return sum((al[k] - al[k + 1]) * binom_cdf_terms(c, 1 - c, 4, k + 1)[0] for k in range(3))
        return A, (lambda c: c), 1.0
    if name == "advalorem":  # n = 2, kappa = 0.8: A = kappa S, mu = c/kappa
        kap = 0.8
        return (lambda c: kap * (1 - c)), (lambda c: c / kap), 1 / kap
    if name == "interdep":  # n = 3, cbar(c,c) = c^2 (convex expected cost)
        return (lambda c: (1 - c) ** 2), (lambda c: c * c), 1.0
    if name == "optimal3":  # optimality family p = 3: A = 1 - c, mu = 1 - (1-c)^(1/3)
        return (lambda c: 1 - c), (lambda c: 1 - (1 - c) ** (1 / 3)), 1.0
    raise ValueError(name)


def xgrid(A):
    """Types with A(c_i) = A(0)(1 - i/N), by bisection (A strictly decreasing)."""
    A0 = A(0.0)
    targets = A0 * (1 - np.arange(N + 1) / N)
    lo, hi = np.zeros(N + 1), np.ones(N + 1)
    for _ in range(80):
        mid = (lo + hi) / 2
        go_right = A(mid) > targets
        lo = np.where(go_right, mid, lo)
        hi = np.where(go_right, hi, mid)
    c = (lo + hi) / 2
    c[0], c[-1] = 0.0, 1.0
    return c, A0


def rest_point(Ai, Di, mu, ell):
    r = np.empty(N + 1)
    r[N] = mu[N]
    for k in range(N - 1, -1, -1):
        r[k] = max((Ai[k] * r[k + 1] + Di[k] * mu[k]) / (Ai[k] + Di[k]), min(mu[k] + ell * Ai[k], mu[N]))
    return r


def run(name, T, ell, samples=160):
    A, muf, cap = game(name)
    c, A0 = xgrid(A)
    Ai = A0 * (1 - np.arange(N + 1) / N)
    Di = np.full(N, A0 / N)
    mu = muf(c)
    mu[N] = cap
    R = cap - mu[0]
    h = min(ell, ell**2 * Di.min() / R)
    rhat = rest_point(Ai, Di, mu, ell)
    beta = np.full(N + 1, cap)
    steps = int(T / h)
    marks = np.unique(np.round(np.logspace(0, np.log10(steps), samples)).astype(int))
    ts, es = [0.0], [np.max(np.abs(beta - rhat)) / R]
    j = 0
    for k in range(1, steps + 1):
        d = beta[1:] - beta[:-1]
        G = Ai[:-1] - Di * (beta[:-1] - mu[:-1]) / np.maximum(d, ell * Di)
        beta[:-1] = np.minimum(cap, np.maximum(mu[:-1], beta[:-1] + h * G))
        beta[N] = cap
        if j < len(marks) and k == marks[j]:
            ts.append(k * h)
            es.append(np.max(np.abs(beta - rhat)) / R)
            j += 1
    return np.array(ts), np.array(es)


if __name__ == "__main__":
    T = 200.0
    grid_t = np.logspace(-2, np.log10(T), 120)
    cols, names = [grid_t], []
    # floors: sorting floors ell <= m0 / (2 Bbar) in the loss coordinate (Bbar = A(0) here,
    # since dmu/dX >= 1/(sup B) and Delta is uniform); a common safe choice is 1/4.
    for name, ell in [("fpa3", 0.125), ("payasbid", 0.125), ("gfp", 0.125), ("advalorem", 0.125),
                      ("interdep", 0.125), ("optimal3", 0.125)]:
        t, e = run(name, T, ell)
        cols.append(np.interp(grid_t, t, e))
        names.append(name)
        print(name, e[-1])
    np.savetxt("general_rates.dat", np.column_stack(cols), header="t " + " ".join(names), comments="")
