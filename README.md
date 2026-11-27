# AVRT — Code, Exact Rational Checkers, and Lean 4 Formalization

Companion code and formalization archive for:

> **Attainment and Vanishing Ridge in Total-Variation Repair of Least-Squares Normal Equations**  
> Van Thong Nguyen ([ORCID: 0009-0007-9360-9112](https://orcid.org/0009-0007-9360-9112)) and Manh Tuan Nguyen ([ORCID: 0000-0002-7158-6550](https://orcid.org/0000-0002-7158-6550))  
> University of Economics Ho Chi Minh City (UEH), Ho Chi Minh City, Vietnam  
> Submitted to *Applied Mathematics & Optimization*

## Repository layout

- [`numerics_and_checks/`](numerics_and_checks/) — Exact rational arithmetic checkers (Python standard library only), numerical scripts, pinned environment (`requirements.txt`), and archived JSON outputs for Section 6.1, Appendix C, and Online Resource 1 (Sections SM3–SM4).
- [`lean/`](lean/) — Lean 4.35.0 formalization of the diagonal coordinate results (Sections 3–5 and Appendix A). The active AMO library (`AMODiagonal`, `PicardMath/H0/`, `PicardMath/H0U/`, `PicardMath/H0R/`) and root check files (`checks/*.lean`) are cleanly separated from archived pre-AMO drafts quarantined under `lean/legacy/`.

## Quick verification

### 1. Exact rational certificates (Python 3 standard library, < 1 s)

```bash
cd numerics_and_checks
python check_picard_example.py
python check_coupling_bound.py
```

- `check_picard_example.py` verifies the two-sided zero-ridge Picard budget bracket (`0.0274436 < alpha*(1.1) < 0.0277489`), the untreated predictor norms at `lambda = 0.02` and `0.03`, and the three strictly feasible infinite-coordinate upper bounds in Table 1 (`M = 1.02`).
- `check_coupling_bound.py` verifies all rational inequalities in Propositions C.2 and C.3 (fixed-ridge coupling radius `0.10` and three-coordinate counterexample at squared radius `0.072231625`).

For regenerating the floating-point numerical examples and the 241-node coupled grid experiment (Online Resource 1, Table SM2), see [`numerics_and_checks/README.md`](numerics_and_checks/README.md).

### 2. Lean 4 formalization (diagonal model)

Requires [`elan`](https://github.com/leanprover/elan). Toolchain (`leanprover/lean4:v4.35.0`) and mathlib commit (`56a005855ea17e0b0958f73ec801ae140b0a1679`) are pinned in `lean/lean-toolchain` and `lean/lake-manifest.json`.

```bash
cd lean
lake exe cache get
lake build
lake env lean checks/AMO.lean
```

`checks/AMO.lean` verifies axiom dependencies for all 22 named diagonal declarations in the AMO statement map (`propext`, `Classical.choice`, `Quot.sound` only; zero `sorry`). See [`lean/README.md`](lean/README.md) and Online Resource 1 (Section SM5) for the exact theorem-to-declaration map and scope boundary.

## License

Released under the [MIT License](LICENSE).
