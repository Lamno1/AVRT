# Lean 4 formalization

**Article** — Attainment and Vanishing Ridge in Total-Variation Repair of Least-Squares Normal Equations  
**Authors** — Van Thong Nguyen and Manh Tuan Nguyen  
**Journal** — *Applied Mathematics & Optimization*

## Current AMO build

Install `elan`. The project pins Lean 4.35.0 in `lean-toolchain` and pins mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies in `lake-manifest.json`. From the extraction root run:

    lake exe cache get
    lake build
    lake env lean checks/AMO.lean

The first command downloads compiled mathlib dependencies and can be omitted to build dependencies from source. The default target `AMODiagonal` imports only the active diagonal Picard, uniqueness, and fixed-ridge modules (`PicardMath/H0/`, `PicardMath/H0U/`, and `PicardMath/H0R/`). The check `checks/AMO.lean` prints the axiom dependencies of the 22 declarations listed below, including the relaxed exclusion step. Index `0` in Lean represents mode `1` in the article.

Individual family check files are also included at the root and depend solely on the active `AMODiagonal` modules:

    lake env lean checks/H0.lean
    lake env lean checks/H0U.lean
    lake env lean checks/Ridge.lean
    lake env lean checks/RidgeAllPos.lean

## Statement map for *Applied Mathematics & Optimization*

All declarations below lie in namespace `Picard.H0.Model`. Section SM5 of Online Resource 1 summarizes their relation to the manuscript.

| Article result | Check file and Lean declarations |
| --- | --- |
| Diagonal Picard compactness and existence (Section 3, Lemma 3.1) | `checks/H0.lean`: `seq_lsc`, `optimizer_subseq_l1`, `exists_optimal_iff` |
| Diagonal Picard saturation and sign rule (Section 3, Theorem 3.2) | `checks/H0.lean`: `saturation`, `opt_active_le_d`, `inactive_over`, `sign_rule_ratio` |
| Diagonal Picard uniqueness (Section 3, Theorem 3.2) | `checks/H0U.lean`: `optimal_unique` |
| Fixed-ridge attainment, compactness, saturation, active sign (Section 4, Theorem 4.1) | `checks/Ridge.lean`: `exists_optimalR`, `optimizerR_subseq_l1`, `saturationR`, `activeR_lt_d` |
| Exclusion of escaped mass and active equality for relaxed global minimizers (Section 4) | `PicardMath/H0R/Exclusion.lean`: `relaxed_exclude_source` |
| Fixed-ridge sign rule and quantitative kink tail (Section 4, Theorem 4.5) | `checks/Ridge.lean` and `checks/RidgeAllPos.lean`: `inactiveR_over`, `sign_ruleR`, `allPosR`, `kink_tailR_quantitative` |
| Vanishing-ridge budget recovery and L1 convergence (Section 5, Theorem 5.1) | `checks/Ridge.lean`: `alphaR_tendsto_alphaMix`, `nearOptimizerR_tendsto_l1` (with `S <= T_max` and infinite baseline Picard energy) |
| Norm-bound transition and kink phase (Appendix A, Theorems A.1–A.2) | `checks/H0.lean`: `A1`, `threshold`, `kink_phase` (under the eventual positive ratio gap) |

The fixed-ridge proof in Lean first establishes attainment over all relaxed competitors, then proves equality of the displayed and actual masses at a relaxed optimizer, and transfers optimality to genuine competitors. The diffuse-tail approximation in Lemma 4.2 and the manuscript's strict-slack recovery argument use paper proofs. The formal Theorem 5.1 declarations assume `S <= T_max` and infinite untreated Picard energy. Proposition 4.6 (tight mass cap), the Hilbert-space spectral bridge, general TV bounds, smoothed-intervention results, and all coupled Gram theorems use paper proofs.

## Archived provenance (`legacy/`)

Earlier exploratory draft modules (using pre-AMO numbering), the historical `PicardMath.lean` aggregate, `checks/Baseline.lean`, and the 15 November 2026 clean-build log are quarantined under `legacy/` for provenance only. They are not part of `lakefile.toml` and are not imported by `AMODiagonal` or any root check file.
