"""Direction 1 (beyond diagonal kernels), exploratory, 2026-11-11.

Reduction. If H_K is dense in L^2(Q_X) and Q = (P + T R (x) delta_{+1})/(1+T) with R << P, then the population
least-squares problem on Q is Picard-solvable iff m_Q in H_K, and ||f_Q^dagger|| = ||m_Q||_{H_K}, where
    m_Q(x) = (m_P(x) + g(x)) / (1 + g(x)),   g := T dR/dP >= 0,   T = int g dP.
The TV budget keeps the diagonal form  D = int (g - T a)_+ dP / (1+T),  a(x) = (1 + m_P(x))/2.
So the only change from the diagonal model is the energy: sum_n h_n becomes ||m_Q||^2_{H_K}.

Test case: Laplace-type kernel whose RKHS is H^1 on [-L, L] with ||f||^2 = int (f^2 + f'^2) dx (local coupling through
the derivative), P_X = N(0,1) truncated to [-L, L]. Label fidelity: g = 0 where eta_P < 1/4 (m_P < -1/2).
Discretised on a uniform grid; solved by multi-start SLSQP with analytic gradients (slack formulation).

Questions: does the sign rule of Proposition 6.1 survive (g* > u exactly where u < T*(1-u)/2, capped at the kink
g = T*(1-u)/2), and if not, how does it fail? In the diagonal limit (no derivative term) it must hold.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import minimize

HERE = Path(__file__).resolve().parent
import os
L, N = 4.0, int(os.environ.get("SK_N", "161"))
x = np.linspace(-L, L, N); dx = x[1] - x[0]
w = np.exp(-x ** 2 / 2); w /= w.sum()                       # P_X weights on the grid


def m_P(x):
    """Blend -1 with a clipped deficit profile using a logistic transition centered at -2.5."""
    u = 0.25 + 0.2 * np.cos(0.9 * x) - 0.2 * np.exp(-((x - 2.0) / 0.35) ** 2)
    u = np.clip(u, 0.02, 0.45)
    s = 1 / (1 + np.exp((x + 2.5) / 0.15))                     # 1 on the excluded side
    return -(s * 1.0 + (1 - s) * u)


m = m_P(x)
u = -m
a = (1 + m) / 2
free = m >= -0.5                                            # label fidelity (eta >= 1/4)


def make(M, coupling):
    E = M * M

    def mq(g):
        return (m + g) / (1 + g)

    def energy(g):
        q = mq(g)
        e = dx * (q ** 2).sum()
        if coupling:
            e += ((np.diff(q)) ** 2).sum() / dx
        return e

    def energy_grad(g):
        q = mq(g)
        dq = 2 * dx * q
        if coupling:
            dd = np.diff(q) / dx
            dq += 2 * np.r_[-dd, 0] + 2 * np.r_[0, dd]          # d/dq_i of sum (q_{i+1}-q_i)^2/dx
        return dq * (1 - m) / (1 + g) ** 2

    def obj(v):
        g, s = v[:N], v[N:]
        return (w * s).sum() / (1 + (w * g).sum())

    def obj_grad(v):
        g, s = v[:N], v[N:]
        T = (w * g).sum(); Hs = (w * s).sum()
        return np.r_[-Hs / (1 + T) ** 2 * w, w / (1 + T)]

    # s_i - g_i + T a_i >= 0, with T = sum w g  (linear)
    Aslack = np.zeros((N, 2 * N))
    Aslack[:, :N] = -np.eye(N) + np.outer(a, w)
    Aslack[:, N:] = np.eye(N)
    cons = [{"type": "ineq", "fun": lambda v: Aslack @ v, "jac": lambda v: Aslack},
            {"type": "ineq", "fun": lambda v: E - energy(v[:N]),
             "jac": lambda v: np.r_[-energy_grad(v[:N]), np.zeros(N)]}]
    bounds = [(0, 5.0) if f else (0, 0) for f in free] + [(0, None)] * N
    return obj, obj_grad, cons, bounds, energy, mq


def solve(M, coupling, starts=12, seed=0):
    obj, og, cons, bounds, energy, mq = make(M, coupling)
    rng = np.random.default_rng(seed); best = None
    for k in range(starts):
        g0 = np.where(free, u * rng.uniform(0.3, 1.5, N), 0.0)
        T0 = (w * g0).sum(); s0 = np.maximum(g0 - T0 * a, 0)
        r = minimize(obj, np.r_[g0, s0], jac=og, method="SLSQP", constraints=cons, bounds=bounds,
                     options={"ftol": 1e-14, "maxiter": 4000})
        g = r.x[:N]
        if energy(g) <= M * M + 1e-8:
            T = (w * g).sum(); D = (w * np.maximum(g - T * a, 0)).sum() / (1 + T)
            if best is None or D < best[0]:
                best = (D, g, T)
    return best, energy, mq


def sign_rule_report(g, T, label):
    kink = T * a                                               # density-ratio kink
    tol = 1e-5
    O = free & (u < kink - tol)                                 # predicted over-cancellation region (u < T(1-u)/2)
    over = free & (g > u + tol)
    act = free & (g > kink + tol)
    viol_i = int(np.sum(act & (g > u + tol)))                   # active and over-cancelled
    miss_over = int(np.sum(O & ~over))                          # predicted over-cancel but not
    extra_over = int(np.sum(over & ~O))                         # over-cancelled outside O
    above_cap = int(np.sum(O & (g > kink + tol)))
    rep = dict(label=label, T=T, n_free=int(free.sum()), n_O=int(O.sum()), n_over=int(over.sum()),
               viol_i_active_overcancel=viol_i, O_not_overcancelled=miss_over, overcancelled_outside_O=extra_over,
               O_above_cap=above_cap)
    return rep


if __name__ == "__main__":
    # energy budget as a fraction f between full cancellation (g = u on the free set, always feasible) and doing nothing
    fracs = [float(v) for v in sys.argv[1:]] or [0.3]
    out = []
    for fr in fracs:
        for coupling in (False, True):
            _, _, _, _, en, _ = make(1.0, coupling)
            E_none = en(np.zeros(N))
            # smallest achievable energy (minimise the norm alone over admissible g), multi-start
            _, _, _, bnds, _, _ = make(1.0, coupling)
            egrad = make(1.0, coupling)[4]
            best_e = np.inf
            for k in range(6):
                g0 = np.where(free, u * np.random.default_rng(k).uniform(0.5, 1.5, N), 0.0)
                r = minimize(en, g0, method="L-BFGS-B", bounds=bnds[:N], options={"maxiter": 20000})
                best_e = min(best_e, en(r.x))
            E_full = best_e
            M = float(np.sqrt(E_full + fr * (E_none - E_full)))
            (D, g, T), energy, mq = solve(M, coupling)
            rep = sign_rule_report(g, T, f"f={fr} {'H1 (coupled)' if coupling else 'L2 (diagonal)'}")
            rep.update(D=D, energy=energy(g), M2=M * M, E_full=E_full, E_none=E_none)
            print(json.dumps(rep), flush=True)
            out.append(rep)
            np.save(HERE / f"smooth_f{fr}_{'H1' if coupling else 'L2'}.npy", dict(x=x, g=g, u=u, a=a, T=T, w=w, free=free,
                    mq=mq(g)), allow_pickle=True)
    (HERE / "smooth_kernel_example.json").write_text(json.dumps(out, indent=1))
