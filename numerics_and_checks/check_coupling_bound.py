"""Recompute the lower and upper Gram-radius certificates with rational arithmetic."""
from fractions import Fraction as F


RIDGE = F(1, 50)
NORM_SQUARED = F(121, 100)
PI_MINUS = F(1001, 1200)
RADIUS = F(1, 10)
MASS_BOUND = F(".0302")
RIDGE_COEFFICIENT_BOUND = F(".020604")
CUTOFF = 24


def baseline_mode(n):
    if n == 1:
        u = F(1)
    elif n == 2 or n % 2:
        u = F(2, 5)
    else:
        u = F(1, 50)
    p = F(1, 2**n)
    return p, p * u


def tail_probability_square_sum():
    return F(1, 3 * 4**CUTOFF)


def positive_mass(n):
    p, d = baseline_mode(n)
    return (p - d) / 2


def diagonal_enclosures(allocation, total_mass, *, gram_scale=F(1), kink_mass=F(0)):
    c = RIDGE * (1 + total_mass) / gram_scale
    assert all(1 <= n <= CUTOFF for n in allocation)
    energy = F(0)
    weighted = F(0)
    for n in range(1, CUTOFF + 1):
        p, d = baseline_mode(n)
        t = allocation.get(n, F(0)) + kink_mass * positive_mass(n)
        q = p + t + c
        term = ((t - d) / q)**2 / gram_scale
        energy += term
        weighted += (2 * c / q - 1)**2 * term
    assert 0 <= kink_mass / 2 <= F(2, 5)
    tail = (F(2, 5) / c)**2 * tail_probability_square_sum() / gram_scale
    return (energy, energy + tail), (weighted, weighted + tail)


def check_energy_and_mass():
    retained = 1 - RADIUS
    d = [baseline_mode(n)[1] for n in (1, 2, 3, 4)]
    total_d = d[0] + d[1] + (d[2] + d[3]) / (1 - F(1, 4))
    assert total_d == F(401, 600) and PI_MINUS == (1 + total_d) / 2

    x = {2: F(".003327"), 3: F(".013545"), 5: F(".006748"), 7: MASS_BOUND * PI_MINUS - F(".02362")}
    assert x[7] == F(9431, 6000000) and all(t > 0 for t in x.values())
    assert sum(x.values()) + MASS_BOUND * (1 - PI_MINUS) == MASS_BOUND < 1
    (_, trial), _ = diagonal_enclosures(x, MASS_BOUND, kink_mass=MASS_BOUND)
    assert retained == F(".9")
    assert trial < F("1.100127")

    nu = F(91, 20)
    r2 = RADIUS**2
    c = RIDGE * (1 + MASS_BOUND)
    correction = F(0)
    for n in range(1, CUTOFF + 1):
        p, d = baseline_mode(n)
        t = x.get(n, F(0)) + MASS_BOUND * positive_mass(n)
        q = p + t + c
        diag_r = (p + t) / q
        z0 = (t - d) / q
        quadratic = diag_r * (1 - diag_r) + nu * (1 - r2 * diag_r**2)
        correction += ((1 - 2*diag_r - 2*nu*r2*diag_r) * z0)**2 / (4 * quadratic)
    tail_scale = (1 + 2*nu*r2)**2 / (4 * nu * (1 - r2))
    correction += tail_scale * (F(2, 5) / c)**2 * tail_probability_square_sum()
    assert correction < F(".059035")
    assert (1 + nu*r2) * F("1.100127") + F(".059035") < NORM_SQUARED

    (baseline, _), _ = diagonal_enclosures({}, F(0))
    assert baseline > F("1.2544")
    assert (1 - F(7, 200)) * F("1.2544") > NORM_SQUARED
    (_, zero_witness), (_, zero_weighted) = diagonal_enclosures({}, F(1))
    assert zero_witness < F("1.104") and zero_weighted < F(".712")
    assert F("1.104") * F(".712") < F(".887")**2
    assert F("1.104") + F(".887") / 9 < NORM_SQUARED

    witness = {2: F(".04"), 3: F(".025"), 20: F(".027")}
    witness_mass = sum(witness.values())
    assert witness_mass == F(".092")
    (genuine, _), _ = diagonal_enclosures(witness, witness_mass)
    (_, relaxed), (_, relaxed_weighted) = diagonal_enclosures(witness, F(1))
    assert genuine > F("1.3498") and retained * F("1.3498") > NORM_SQUARED
    assert relaxed < F("1.10571") and relaxed_weighted < F(".65575")
    assert F("1.10571") * F(".65575") < F(".852")**2
    assert F("1.10571") + F(".852") / 9 < NORM_SQUARED

    (_, at_scaled_gram), _ = diagonal_enclosures({}, F(0), gram_scale=F(21, 20))
    assert F(21, 20) - 1 < RADIUS and at_scaled_gram < F("1.204") < NORM_SQUARED
    assert RIDGE * (1 + MASS_BOUND) == RIDGE_COEFFICIENT_BOUND
    print("Exact trial, mass and feasibility bounds passed at radius 0.10.")


STAGES = (
    (".1972", ".2107", ".0051", ".0113", ".00485", ".00096"),
    (".1454", ".1514", ".0092", ".0147", ".0056", ".00123"),
)


def check_adjoint_and_gradient():
    retained = 1 - RADIUS
    inverse_sqrt = F("1.0541")
    g = F("1.15952")
    theta = RADIUS * g
    a_star = theta / 4
    assert F("1.1")**2 == NORM_SQUARED
    assert retained * inverse_sqrt**2 > 1
    assert inverse_sqrt * F("1.1") < g and theta == F(".115952")
    assert MASS_BOUND / (MASS_BOUND + RIDGE) + theta < 1
    assert RADIUS / retained == F(1, 9)
    assert MASS_BOUND < F(2, 49)

    p2, d2 = baseline_mode(2)
    assert MASS_BOUND < d2
    assert (d2 - MASS_BOUND) / (p2 + MASS_BOUND + RIDGE_COEFFICIENT_BOUND) > F(".23") > theta
    p4 = baseline_mode(4)[0]
    p0 = p4 + MASS_BOUND
    d_max = p0 * (1 + RADIUS) * NORM_SQUARED
    for j in (1, 2, 3):
        p, d = baseline_mode(j)
        allocation_bound = F(0) if j == 1 else MASS_BOUND
        assert allocation_bound < d
        z_bound = (d + theta * RIDGE_COEFFICIENT_BOUND) / (p + RIDGE)
        d_max += (p + allocation_bound - p0) * z_bound**2
    assert d_max < F(".53869")
    mu0 = F(".052")
    assert RIDGE * NORM_SQUARED**2 / (F(".53869") + RIDGE * NORM_SQUARED) > mu0

    def baseline_term(n, t):
        p, d = baseline_mode(n)
        return (RIDGE_COEFFICIENT_BOUND * max(0, d - t) / (p + RIDGE + t)**2)**2

    diagonal_sum = sum(baseline_term(n, F(0)) for n in range(1, CUTOFF + 1))
    tail_scale = RIDGE_COEFFICIENT_BOUND * F(2, 5) / RIDGE**2
    diagonal_sum += tail_scale**2 * tail_probability_square_sum()
    baseline_ceiling = F(".02246")
    assert diagonal_sum < baseline_ceiling
    assert RADIUS * inverse_sqrt**2 < 1

    def interval_bound(left, right, b_sq):
        scale = mu0 if right <= F(1, 2) else b_sq
        correction = min(b_sq - 2*(1-right)*mu0, (2*right-1)*scale)
        bound = (1-left)**2 * NORM_SQUARED + correction
        assert bound >= 0
        return bound

    receivers = (2, 3, 5, 7)
    intervals = [(F(i, 2000), F(i+1, 2000)) for i in range(2000)]
    previous = dict.fromkeys(receivers, F(0))
    for stage, row in enumerate(STAGES, start=1):
        b, area, *values = map(F, row)
        thresholds = dict(zip(receivers, values))
        assert all(thresholds[j] > previous[j] for j in receivers)
        n_sq = baseline_ceiling - sum(baseline_term(j, F(0)) - baseline_term(j, t)
                                      for j, t in previous.items())
        assert n_sq > 0 and b / inverse_sqrt - a_star > 0
        assert (b / inverse_sqrt - a_star)**2 > n_sq + (RADIUS*inverse_sqrt*b + a_star)**2
        assert area**2 > NORM_SQUARED*b**2 - mu0**2 >= 0

        r_i = RADIUS * inverse_sqrt
        for j, t in thresholds.items():
            p, d = baseline_mode(j)
            q_bar = p + t + RIDGE_COEFFICIENT_BOUND
            ell = (d-t) / q_bar
            alpha = RIDGE / q_bar
            beta = RIDGE_COEFFICIENT_BOUND / (p + RIDGE)
            eta = ell - theta * beta
            assert 0 < t < d and 0 < alpha <= beta < 1 and 1+eta > 0
            factor = alpha * (1+eta)
            receiver_sq = interval_bound(alpha, beta, b**2)
            scalar_test = ell - (1+theta)*r_i*b/factor
            assert scalar_test > 0 and scalar_test**2 > r_i**2 * receiver_sq, (stage, j)

            for left, right in intervals:
                ratio = right / factor
                distance = max(abs(left-beta), abs(right-alpha))
                joint_sq = ratio**2 * interval_bound(left, right, b**2) + receiver_sq
                joint_sq += 2 * ratio * distance * area
                assert ell**2 > r_i**2 * joint_sq, (stage, j, left, right)
        print(f"Exact adjoint and joint gradient margins passed at radius 0.10, stage {stage}.")
        previous = thresholds
    assert sum(previous.values()) == F(".03073") > MASS_BOUND


def check_counterexample():
    rare = (32, 34)
    indices = (1, *rare)
    k, m, h = F(".73525"), F(".04625"), F("1.26475")
    third_eigenvalue = F("1.1")
    c_rot, s_rot = F(1599, 1601), F(80, 1601)
    assert c_rot**2 + s_rot**2 == 1
    bad_radius_sq = (1 - k)**2 + m**2
    assert h + k == 2 and bad_radius_sq == F(".072231625")
    assert F(1, 4)**2 < bad_radius_sq < F(".27")**2
    assert bad_radius_sq < (1 - 1 / F("1.37"))**2
    assert F(".26875941")**2 < bad_radius_sq < F(".26875942")**2
    coupling = (h - third_eigenvalue) * c_rot * s_rot
    assert m * c_rot > 0 and m * s_rot > 0 and coupling > 0
    block = (
        (k, m * c_rot, m * s_rot),
        (m * c_rot, h*c_rot**2 + third_eigenvalue*s_rot**2, coupling),
        (m * s_rot, coupling, h*s_rot**2 + third_eigenvalue*c_rot**2),
    )

    def scalar_gram(j):
        return F("1.25") if j in (2, 3, 5) else F(".75")

    def energy_enclosure(excess, u):
        c = RIDGE * (1 + u)
        p = {j: baseline_mode(j)[0] for j in range(1, 35)}
        d = {j: baseline_mode(j)[1] for j in p}
        t = {j: excess.get(j, F(0)) + u * positive_mass(j) for j in p}

        # Solve (D K + c I)x=t-d within the block, with x=Gz.
        rows = [
            [(p[j] + t[j]) * block[a][b] + (c if a == b else 0) for b in range(3)]
            + [t[j] - d[j]]
            for a, j in enumerate(indices)
        ]
        for a in range(3):
            pivot = rows[a][a]
            assert pivot > 0
            rows[a] = [value / pivot for value in rows[a]]
            for b in range(3):
                if b != a:
                    factor = rows[b][a]
                    rows[b] = [v - factor * w for v, w in zip(rows[b], rows[a])]
        x = [row[-1] for row in rows]
        energy = sum(x[a] * block[a][b] * x[b] for a in range(3) for b in range(3))
        for j in p:
            if j not in indices:
                scale = scalar_gram(j)
                energy += scale * ((t[j] - d[j]) / (c + scale*(p[j] + t[j])))**2
        assert 0 <= u / 2 <= F(2, 5)
        tail = (F(2, 5) / c)**2 / (3 * 4**34)
        return energy, energy + tail

    u0 = F(".1682")
    excess = {3: F(".04257"), 5: F(".010804"), 7: F(".002698"), 9: F(".000662"),
              11: F(".000152"), 32: F(".000052")}
    excess[2] = PI_MINUS * u0 - sum(excess.values())
    assert excess[2] == F(500213, 6000000) and all(x > 0 for x in excess.values())
    assert sum(excess.values()) + u0 * (1 - PI_MINUS) == u0 < 1
    assert energy_enclosure(excess, u0)[1] < F("1.205210") < NORM_SQUARED
    assert energy_enclosure({}, F(0))[0] > NORM_SQUARED
    assert F(101, 600) - sum(baseline_mode(j)[1] for j in rare) > u0

    p = F(1, 2)
    p32, p34 = (baseline_mode(j)[0] for j in rare)
    inverse_bound = F("63.5")
    assert F("1.27") / RIDGE == inverse_bound
    assert k*k + m*m < F(".74")**2
    q_min = RIDGE + p*k
    assert p * F(".74") / q_min < F(".955")
    assert p * F(".74") / q_min**2 < F("2.47")
    z_error, v_error = F("5e-8"), F("5e-6")
    assert inverse_bound * (p32 + p34 + 2*p32*F(".955")) < z_error
    assert inverse_bound * (F("1.37")*z_error + 2*p32*F("2.47")) < v_error

    def block_floor(c):
        z1_magnitude = p*k / (c + p*k) - z_error
        assert z1_magnitude > 0
        return z1_magnitude**2 / k

    u_min = F(".1064")
    c0 = RIDGE * (1 + u_min)
    assert c0 == F(".022128") and u_min > F(2, 49)
    assert block_floor(c0) > F("1.210029") > NORM_SQUARED
    q_upper = RIDGE * (1 + u0) + p*k
    z32_bound = -p*m*c_rot/q_upper + z_error
    v32_bound = -p*m*c_rot/q_upper**2 + v_error
    assert z32_bound < 0 and v32_bound < 0
    assert 2 * (1 - z32_bound) * v32_bound < -F(".32")

    caps = {2: F(".077605"), 3: F(".0433192"), 5: F(".0117713"),
            7: F(".0029316"), 9: F(".000658"), 11: F(".0000872")}
    for j, t in caps.items():
        pj, dj = baseline_mode(j)
        scale = scalar_gram(j)
        assert u0 * positive_mass(j) < t < dj
        gradient = 2*scale*(t-dj)*(c0 + scale*(pj+dj)) / (c0 + scale*(pj+t))**3
        assert gradient > -F(".32")
    d_star = F(2, 5) / 2**13
    scale = F(".75")
    assert 2*scale*d_star*(1 + scale*d_star/c0)/c0**2 < F(".15")
    u1 = sum(caps.values()) / (PI_MINUS + sum(positive_mass(j) for j in caps))
    assert u_min < u1 < F(".142186") < u0
    c_upper = RIDGE * (1 + u1)
    energy_floor = block_floor(c_upper)
    for j, t in caps.items():
        pj, dj = baseline_mode(j)
        scale = scalar_gram(j)
        energy_floor += scale*((dj-t)/(c_upper + scale*(pj+t)))**2
    assert energy_floor > F("1.210154") > NORM_SQUARED
    print("Exact three-coordinate counterexample margins passed at squared radius 0.072231625.")


if __name__ == "__main__":
    check_energy_and_mass()
    check_adjoint_and_gradient()
    check_counterexample()
