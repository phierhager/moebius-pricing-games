"""Algorithm 1 in four separable geometries (Figure 3).

Left panel (geometry_rates.dat): the first-price procurement auction with n = 3 uniform bidders
(A = (1-c)^2, B = 2(1-c), mu = c, C = R = 1) on the grid with equal steps of the loss coordinate,
X(c_i) = i/N, N = 100, floor 1/8, from
complete pooling at the cap, in the geometries
    euclid   phi = 1                 (phi- = phi+ = 1, L = 0)
    type     phi = 1/2 + c           (phi- = 1/2, phi+ = 3/2, L = 0)
    entropy  phi = z + 1/2           (shifted entropy, phi- = 1/2, phi+ = 3/2, L = 1)
    decr     phi = 3/(1 + 2z)        (phi- = 1, phi+ = 3, L = 6)
each with the largest step allowed by the metric CFL condition.  Columns: t and the errors
max_i |beta^k_i - hat beta_i| (hat beta is the same in every geometry), and the bounds of
Theorem 4(b2) with p = 2, a = 1: 1/(1 + (phi-/2) t).

Right panel (geometry_convergence.dat): the uniform duopoly (A = 1-c, B = 1, mu = c) in the
shifted-entropy geometry from complete pooling, on the non-uniform grids
c_i = x_i + sin(2 pi x_i)/(4 pi), x_i = i/N, with floor N^(-1/2) and the largest CFL step; the
error is the largest deviation at the times 0.1, 0.25, 0.5, 1 from a reference run with N = 1600
(linear interpolation in the type).
"""
import numpy as np


def cfl_step(ell, Dmin, phimax, L, R, Abar):
    Phi = phimax + L * R
    return min(ell / (L * Abar * ell + Phi), ell**2 * Dmin / (L * Abar * ell**2 * Dmin + Phi * R))


def rest_point(Ai, Di, mu, ell):
    N = len(Ai) - 1
    r = np.empty(N + 1)
    r[N] = mu[N]
    for k in range(N - 1, -1, -1):
        r[k] = max((Ai[k] * r[k + 1] + Di[k] * mu[k]) / (Ai[k] + Di[k]), min(mu[k] + ell * Ai[k], mu[N]))
    return r


def step(beta, c, Ai, Di, mu, cap, ell, h, phi):
    d = beta[1:] - beta[:-1]
    G = Ai[:-1] - Di * (beta[:-1] - mu[:-1]) / np.maximum(d, ell * Di)
    new = beta.copy()
    new[:-1] = np.minimum(cap, np.maximum(mu[:-1], beta[:-1] + h * phi(c[:-1], beta[:-1]) * G))
    new[-1] = cap
    return new


GEOMETRIES = {
    "euclid": (lambda c, z: np.ones_like(z), 1.0, 1.0, 0.0),
    "type": (lambda c, z: 0.5 + c, 0.5, 1.5, 0.0),
    "entropy": (lambda c, z: z + 0.5, 0.5, 1.5, 1.0),
    "decr": (lambda c, z: 3.0 / (1.0 + 2.0 * z), 1.0, 3.0, 6.0),
}


def rates(T=40.0, N=100, ell=0.125, samples=160):
    X = np.arange(N + 1) / N
    c = 1 - np.sqrt(1 - X)
    A = (1 - c) ** 2
    Ai, Di, mu, cap, R = A, np.diff(X), c.copy(), 1.0, 1.0
    rhat = rest_point(Ai, Di, mu, ell)
    grid_t = np.logspace(-2, np.log10(T), 120)
    cols, names = [grid_t], []
    for name, (phi, pmin, pmax, L) in GEOMETRIES.items():
        h = cfl_step(ell, Di.min(), pmax, L, R, 1.0)
        beta = np.full(N + 1, cap)
        steps = int(T / h)
        marks = set(np.unique(np.round(np.logspace(0, np.log10(steps), samples)).astype(int)))
        ts, es = [0.0], [np.max(np.abs(beta - rhat))]
        for k in range(1, steps + 1):
            beta = step(beta, c, Ai, Di, mu, cap, ell, h, phi)
            if k in marks:
                ts.append(k * h)
                es.append(np.max(np.abs(beta - rhat)))
        cols.append(np.interp(grid_t, ts, es))
        names.append(name)
        print(name, "h =", h, "final error", es[-1])
    for name, (phi, pmin, pmax, L) in GEOMETRIES.items():
        cols.append(1.0 / (1.0 + pmin / 2 * grid_t))
        names.append("bound_" + name)
    np.savetxt("geometry_rates.dat", np.column_stack(cols), header="t " + " ".join(names), comments="")


def duopoly_run(N, times, ell=None):
    x = np.arange(N + 1) / N
    c = x + np.sin(2 * np.pi * x) / (4 * np.pi)
    c[0], c[-1] = 0.0, 1.0
    Ai, Di, mu, cap, R = 1 - c, np.diff(c), c.copy(), 1.0, 1.0
    if ell is None:
        ell = N ** -0.5
    phi, pmin, pmax, L = GEOMETRIES["entropy"]
    h = cfl_step(ell, Di.min(), pmax, L, R, 1.0)
    beta = np.full(N + 1, cap)
    out, k, t = [], 0, 0.0
    for T in times:
        while (k + 1) * h <= T:
            beta = step(beta, c, Ai, Di, mu, cap, ell, h, phi)
            k += 1
        out.append(beta.copy())
    return c, out


def convergence(Ns=(25, 50, 100, 200, 400), Nref=1600, times=(0.1, 0.25, 0.5, 1.0)):
    cref, ref = duopoly_run(Nref, times)
    rows = []
    for N in Ns:
        c, sol = duopoly_run(N, times)
        err = max(np.max(np.abs(s - np.interp(c, cref, r))) for s, r in zip(sol, ref))
        rows.append((N, err))
        print("N", N, "error", err)
    np.savetxt("geometry_convergence.dat", np.array(rows), header="N err", comments="")


if __name__ == "__main__":
    rates()
    convergence()
