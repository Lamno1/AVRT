"""Independent check of Remark 10.9 with scaled epigraph and analytic Jacobians."""
import json
from pathlib import Path

import numpy as np
from scipy.optimize import minimize

K = 24
N_T = 200
n = np.arange(1, N_T + 1)
p = 2.0 ** (-n)
u = np.where(n % 2 == 0, 0.02, 0.4)
u[0], u[1] = 1, 0.4
d, a = p * u, p * (1 - u) / 2
free = slice(1, K)
p_f, d_f, a_f = p[free], d[free], a[free]
tail_p, tail_d, tail_a = p[K:], d[K:], a[K:]
tail_mass = tail_d.sum()
m = K - 1
epi_jac = np.c_[np.outer(a_f / p_f, p_f) - np.eye(m), np.eye(m)]

def allocation(v):
    t = d.copy()
    t[0] = 0
    t[free] = p_f * v
    return t

def mass(v):
    return np.dot(p_f, v) + tail_mass

def energy(t, lam):
    denom = p + t + lam * (1 + t.sum())
    return float(np.sum(((t - d) / denom) ** 2))

def baseline(lam):
    return float(np.linalg.norm(d / (p + lam)))

def calc(lam, M):
    def objective(x):
        T = mass(x[:m])
        tail_excess = np.maximum(tail_d - T * tail_a, 0).sum()
        return (p_f @ x[m:] + tail_excess) / (1 + T)

    def objective_jac(x):
        T = mass(x[:m])
        tail_H_T = -np.sum(tail_a[tail_d > T * tail_a])
        return np.r_[p_f * (tail_H_T - objective(x)), p_f] / (1 + T)

    def energy_budget(x):
        return M * M - energy(allocation(x[:m]), lam)

    def energy_jac(x):
        t = allocation(x[:m])
        base = p + lam * (1 + t.sum())
        denom = base + t
        f = (t - d) / denom
        c = -2 * lam * np.sum(f * f / denom)
        g = 2 * f * (base + d) / denom**2
        return np.r_[-p_f * (g[free] + c), np.zeros(m)]

    def epigraph(x):
        return x[m:] - x[:m] + mass(x[:m]) * a_f / p_f

    # Rescale the objective uniformly to make derivatives of small p_n visible.
    # The epigraph constraints, already dimensionless, have order-one entries.
    scale = 10
    vectors = [u[free], np.zeros(m)]
    rng = np.random.default_rng(1)
    vectors.extend(u[free] * rng.uniform(0.3, 1.7, m) for _ in range(3))
    results = []
    for v in vectors:
        s = np.maximum(v - mass(v) * a_f / p_f, 0)
        res = minimize(lambda x: scale * objective(x), np.r_[v, s],
                       jac=lambda x: scale * objective_jac(x), method="SLSQP",
                       bounds=[(0, 60)] * m + [(0, None)] * m,
                       constraints=[
                           dict(type="ineq", fun=epigraph, jac=lambda x: epi_jac),
                           dict(type="ineq", fun=energy_budget, jac=energy_jac),
                           dict(type="ineq", fun=lambda x: 1 - mass(x[:m]),
                                jac=lambda x: np.r_[-p_f, np.zeros(m)]),
                       ],
                       options=dict(ftol=1e-13, maxiter=2500))
        t = allocation(res.x[:m])
        T = t.sum()
        D = np.maximum(t - T * a, 0).sum() / (1 + T)
        ep = epigraph(res.x).min()
        en = energy(t, lam)
        results.append((float(D), float(T), t, res, float(ep), en))
    good = [r for r in results if r[5] <= M * M * (1 + 1e-10) and
            r[1] <= 1 + 1e-10 and r[4] >= -1e-9]
    if not good:
        raise RuntimeError([(D, T, res.status, ep, en - M * M)
                            for D, T, _, res, ep, en in results])
    D, T, t, res, ep, en = min(good, key=lambda r: r[0])
    rel = (t[free] - T * a_f) / (T * a_f)
    over = (t[free] - d_f) / d_f
    idx = n[free]
    base = p + lam * (1 + T)
    denom = base + t
    f = (t - d) / denom
    C = -2 * lam * np.sum(f * f / denom)
    gp = 2 * f * (base + d) / denom**2
    gA, gI = gp[free][rel > 1e-4], gp[free][rel < -1e-4]
    threshold = {}
    if lam > 0 and gA.size and gI.size:
        for name, kI in (("kappaI", np.median(gI)), ("absC", abs(C))):
            x = (lam * (1 + T))**2 / 4 * min(kI / max(1, T / 2), abs(np.median(gA)))
            threshold[name] = {"value": float(x), "modes": idx[p_f < x].tolist()}
    return dict(M=M, lam=lam, D=D, T=T, energy=en,
                energy_slack=M * M - en, mass_slack=1 - T, epigraph_min=ep,
                solver_success=bool(res.success), status=int(res.status), message=res.message,
                starts=len(results), feasible_starts=len(good), n_iters=int(res.nit),
                over=idx[over > 1e-4].tolist(), kink=idx[abs(rel) <= 1e-4].tolist(),
                inactive=idx[rel < -1e-4].tolist(), active=idx[rel > 1e-4].tolist(),
                threshold=threshold, t2_to_t24=t[free].tolist(), kink_relative_residual=rel.tolist())

if __name__ == "__main__":
    out = []
    for M, lam in [(1.02, 0), (1.02, 1e-4), (1.02, 1e-3),
                   (1.02, 1e-2), (1.1, 1e-3), (1.1, 3e-2)]:
        norm = baseline(lam) if lam else None
        if norm is not None and norm <= M:
            row = dict(M=M, lam=lam, D=0, T=0, energy=norm**2, baseline_feasible=True)
        else:
            row = calc(lam, M)
        row["normfP"] = norm
        out.append(row)
        print({k: v for k, v in row.items() if k not in {"t2_to_t24", "kink_relative_residual"}}, flush=True)
        Path("independent_out.json").write_text(json.dumps(out, indent=2) + "\n")
