"""Exact checks for the identity-Gram example and the three rows of Table 1."""

import json
from fractions import Fraction as F
from pathlib import Path
from zipfile import ZipFile


S = F(101, 600)
PI_MINUS = F(1001, 1200)
U_HIGH = F(2, 5)


def p(i):
    return F(1, 2**i)


def u(i):
    if i == 1:
        return F(1)
    return U_HIGH if i == 2 or i % 2 else F(1, 50)


def d(i):
    return p(i) * u(i)


def a(i):
    return p(i) * (1 - u(i)) / 2


def allocation(i, deficit):
    return p(i) * (u(i) - deficit) / (1 + deficit)


def check_zero_ridge_interval():
    # The high-deficit coordinates are 2 and all odd indices from 3 on.
    high_probability = p(2) + F(4, 3) * p(3)
    low_probability = F(4, 3) * p(4)
    high_positive_mass = high_probability * (1 - U_HIGH) / 2
    assert high_positive_mass == F(1, 8)
    assert high_probability * U_HIGH + low_probability * u(4) == S
    assert (1 + p(1) + S) / 2 == PI_MINUS
    assert (high_probability * U_HIGH - S * high_positive_mass) / (1 + S) == F(699, 5608)

    # b is the opposite slope of the convex inverse allocation map at q.
    # The term -b^2/(4 eta) comes from completing the square in the deficit.
    eta = F(6, 25)
    anchors = {2: F(3, 8), 3: F(1, 4), 5: F(2, 25)}
    high_mass_lower = -eta * F(21, 100)
    for i, q in anchors.items():
        b = p(i) * (1 + u(i)) / (1 + q) ** 2
        high_mass_lower += allocation(i, q) + b * q - b**2 / (4 * eta)
    # Remaining high indices 7,9,... have q=0.
    high_mass_lower += U_HIGH * p(7) * F(4, 3)
    high_mass_lower -= (1 + U_HIGH) ** 2 * p(7) ** 2 * F(16, 15) / (4 * eta)
    assert high_mass_lower > 0
    lower = PI_MINUS * high_mass_lower / (PI_MINUS + high_positive_mass + high_mass_lower)

    # All other coordinates beyond 1 take their exact cancellation allocation.
    trial = {**anchors, 7: F(1, 50), 9: F(1, 200)}
    energy = 1 + sum(y**2 for y in trial.values())
    mass = S + sum(allocation(i, y) - d(i) for i, y in trial.items())
    assert energy == F(24199, 20000) < F(121, 100)
    assert 0 < mass == F(29799199, 866004480) < F(2, 49) < 1
    assert all(allocation(i, y) > mass * a(i) for i, y in trial.items())
    assert min(d(i) / a(i) for i in (2, 3, 4)) == F(2, 49)
    upper = PI_MINUS * mass / (1 + mass)
    assert upper == F(29828998199, 1074964414800)
    assert F("0.0274436") < lower <= upper < F("0.0277489")
    print(f"Zero ridge, M=1.1: lower certificate {float(lower):.12f}, "
          f"feasible cost {float(upper):.12f}.")


def check_unmodified_norms():
    for ridge, norm_lower, norm_upper in (
        (F(1, 50), F("1.12001396"), F("1.12001398")),
        (F(3, 100), F("1.08211000"), F("1.08211003")),
    ):
        head_energy = sum((d(i) / (p(i) + ridge)) ** 2 for i in range(1, 25))
        tail_upper = (U_HIGH / ridge) ** 2 / (3 * 4**24)
        assert norm_lower**2 < head_energy < head_energy + tail_upper < norm_upper**2
        print(f"Untreated predictor norm at ridge {float(ridge):.2f} lies "
              f"between {float(norm_lower):.8f} and {float(norm_upper):.8f}.")


def read_table_witnesses():
    root = Path(__file__).resolve().parent
    filename = "numerics/independent_out.json"
    if (root / filename).exists():
        raw = (root / filename).read_bytes()
    else:
        with ZipFile(root.parent / "ESM_2.zip") as z:
            raw = z.read(filename)
    return json.loads(raw, parse_float=F)


def infinite_tail_metrics(core, ridge):
    # Beyond 24, all predictions vanish. TV and mass still have two exact tails.
    tail_mass = F(4, 3) * (d(25) + d(26))
    mass = sum(core.values()) + tail_mass
    effective_ridge = ridge * (1 + mass)
    energy = (p(1) / (p(1) + effective_ridge)) ** 2
    energy += sum(((t - d(i)) / (p(i) + t + effective_ridge)) ** 2 for i, t in core.items())
    numerator = sum(max(0, t - mass * a(i)) for i, t in core.items())
    numerator += F(4, 3) * sum(max(0, d(i) - mass * a(i)) for i in (25, 26))
    return mass, energy, numerator / (1 + mass)


def check_table_upper_bounds():
    cap = F(51, 50)
    mix = F(1, 10**8)
    outward = {F(0): F(".07781384"), F(".001"): F(".07530961"), F(".01"): F(".05674499")}
    seen = set()
    for row in read_table_witnesses():
        ridge = row["lam"]
        if row["M"] != cap or ridge not in outward:
            continue
        core = dict(enumerate(row["t2_to_t24"], 2))
        assert max(core) == 24 and all(t >= 0 for t in core.values())
        seen.add(ridge)
        _, archived_energy, _ = infinite_tail_metrics(core, ridge)
        assert cap**2 < archived_energy < cap**2 + F(2, 10**11)
        corrected = {i: (1 - mix) * t + mix * d(i) for i, t in core.items()}
        mass, energy, cost = infinite_tail_metrics(corrected, ridge)
        assert 0 < mass < 1 and energy < cap**2 and cost < outward[ridge]
        print(f"Table 1 at ridge {float(ridge):.3f}: archived violation "
              f"{float(archived_energy-cap**2):.4g}; repaired feasibility slack "
              f"{float(cap**2-energy):.4g}; cost < {float(outward[ridge]):.8f}.")
    assert seen == set(outward)


if __name__ == "__main__":
    check_zero_ridge_interval()
    check_unmodified_norms()
    check_table_upper_bounds()
