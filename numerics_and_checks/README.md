# Numerical examples and exact rational checks

**Article** — Attainment and Vanishing Ridge in Total-Variation Repair of Least-Squares Normal Equations  
**Authors** — Van Thong Nguyen and Manh Tuan Nguyen

The scripts generate the inputs from the stated formulas. The bundled JSON files are archived example outputs. To preserve them, first work in a copy of the extracted directory.

The exact checks use the Python standard library. Run both commands from the extraction root.

    python check_picard_example.py
    python check_coupling_bound.py

The first command checks the analytic lower bound and feasible upper bound for the zero-ridge example at M = 1.1, the two untreated predictor norm intervals in Section 6.1, and the three infinite-coordinate upper bounds in Table 1. It reads the archived finite cores from numerics/independent_out.json, evaluates the geometric tails and checks the energy and TV inequalities using rational arithmetic. Each archived core slightly exceeds the energy cap before the stated correction. The script verifies strict feasibility after mixing it with the cancellation allocation by a fraction of 1/100000000.

The second command checks rational inequalities in Propositions C.2 and C.3, including both stages of the bound at radius 0.10 and the counterexample at squared distance 0.072231625. The article gives the proof using these inequalities.

For the numerical examples use Python 3.13.2, NumPy 2.4.4, and SciPy 1.16.0. From the extraction root, install the pinned packages, then enter the numerics directory.

    python -m venv .venv

Activate the virtual environment for your shell before running the next commands.

    python -m pip install -r numerics/requirements.txt
    cd numerics
    python probe2_finite_lambda.py probe2_out.json
    python check_kink_tail.py
    python audit_scaled_jacobians.py

The first command in the numerics directory regenerates the finite-core evidence underlying the ridge example in §6.1. It uses the first 200 modes, varies modes 2 through 24, and uses seed 1, 20 starts, and a classification tolerance of 0.0001. The next command regenerates check_kink_tail_out.json for the two positive ridge threshold cases. The third regenerates independent_out.json using analytic Jacobians and scaled coordinates. At zero ridge, the archived independent trial includes a solver exit status of 8 and a small negative energy slack of approximately −1.94×10⁻¹¹. Use §6.1 and Online Resource 1 for how the finite candidates are interpreted.

For the grid example in Online Resource 1, Section SM4, Table SM2, explicitly set SK_N=241. These two shell commands are equivalent.

    # PowerShell
    $env:SK_N = "241"
    python smooth_kernel_example.py 0.3 0.6

    # POSIX shell
    SK_N=241 python smooth_kernel_example.py 0.3 0.6

This produces smooth_kernel_example.json. The fractions 0.3 and 0.6 interpolate separately within each energy model. Compare T, n_O, and n_over to Table SM2 of Online Resource 1. The scripts use no external datasets. Numerically generated candidates illustrate the results. Their optimizer diagnostics and tiny floating-point differences can vary with the environment.
