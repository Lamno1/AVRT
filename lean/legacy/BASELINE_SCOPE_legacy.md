# Scope for the explicit diagonal baseline

All 58 exported statements build and their printed axiom dependencies contain only `propext`, `Classical.choice`, and `Quot.sound`. The six proof holes in the original ZIP have been replaced in `B4Sec3c.lean`; no exported statement header in batches 2–4 was changed. The default library now imports batch 4 as well.

This is **statement-level verification in the encoded model**, not whole-paper verification.

| Batch | Statements | Model | Coverage limits |
|---|---:|---|---|
| 1 | 7 | Explicit p_n=2^(-n), c in (0,1/2], diagonal delta kernel | Selected Lemma 4.4/4.5, Thm 5.4, Thm 5.6 Item 1, Cor 5.7, Thm 5.8 |
| 2 | 27 | Same explicit diagonal baseline | Selected remaining Sections 4–5 statements. One-sided derivative results do not certify the full Clarke subdifferential assertion |
| 3 | 13 | Same explicit diagonal baseline | Selected Section 6 statements. The finite-I lower bound of Thm 6.5 assumes compensation, mass feasibility and preservation of the mode classification |
| 4 | 11 | Delta kernel on naturals, kappa=1, explicit P; arbitrary laws Q where stated | Section 3 operator/risk/budget results only in this diagonal model, not general RKHS versions |

## Priority theorem mapping

| Paper claim | Lean representation | Verdict about equivalence |
|---|---|---|
| Thm 5.6 Item 1 | `thm_5_6_item1` | Matches attainment in t-coordinates, with existence of feasible points as hypothesis |
| Thm 5.6 Item 2 | No exported theorem | Strong ell1 compactness of every minimizing sequence is not formalized |
| Thm 5.6 Item 3 | No separate export | Attainment and strict-gap facts exist separately; do not claim a theorem formalizing every distribution-level reconstruction clause |
| Thm 6.5 finite constructive lower bound | `thm_6_5` | Finite I; exact hypotheses must be checked at use. Not the whole two-sided theorem |
| Thm 6.5 upper bound | `prop_6_3`, `prop_6_1`, `prop_6_3_kappa` | Components only; kappa refinement also assumes no kink and x_n<1/2 |
| Thm 6.5 local delta expansion | None | Mathematical remark only |
| Thm 6.5 W->0 exact-order statement from old version | None | Withdrawn from working theorem; not verified |
| Thm 6.6 | `thm_6_6_i`–`iv` and baseline automatic-hypothesis lemma | Localization, strict convexity/quasiconvexity, no nonglobal ell1-local minimum, unique optimum, and selected parametric facts. No export for every extra remark: semistrict quasiconvexity itself, full F-min attainment/strict-decrease/argmin uniqueness and Clarke-KKT sufficiency are not all separately encoded |
| Thm 7.2 | None | General p_n/u_n under (H) is outside the explicit baseline definitions |
| Thm 9.7 | None | Coupled RKHS existence is not formalized |
| Thm 9.8 | None | Bump tests, pairing sign and coupled equalization are not formalized |

## Definition fidelity checks

- Lean index k=0 corresponds to paper n=1. `p`, `mP`, `a`, `b`, `d`, `mass`, `mQ`, `energy`, and the positive-part objective match that indexing convention.
- `dTV` and `tvd` are defined from the two joint laws, rather than assigning the desired positive-part formula by definition.
- `Feasible` contains nonnegativity, summability, excluded anchor t(0)=0, positive mass, finite ceiling and energy<=M². The paper's lower mass bound follows from other hypotheses rather than being assumed as a replacement for mass positivity.
- Picard solvability in batch 4 is an ell2 witness satisfying each diagonal coordinate equation. This encodes the delta-kernel operator-range problem; it is not an abstract-RKHS operator formalization.
- `deltaM` is the infimum of the diagonal ell2 residual over the ell2 ball. The new proofs establish nonempty residual and all-law feasible-value sets before using their real infima. The all-law set contains a balanced-label law with zero regression, including when M=0.
- `alphaAll` ranges over all laws and `alphaMix` over minority mixtures. Their lower bounds are stronger than lower bounds for a specified intermediate admissible class; they are not definitions of that intermediate class. The manuscript now defines the class sandwich explicitly.
- `riskP` is the original-law square risk. The new risk proof first compares the repaired regression to every competitor in the norm ball, then takes the infimum. It proves an upper bound on excess risk, not that intervention improves risk on P.

