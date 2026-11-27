/-
  PicardMath/StatementsB3.lean — Lean statements of the batch-3 results of Bài 2
  (Section 6, explicit baseline). STATUS: ALL 13 STATEMENTS VERIFIED
  against proofs in B3Sec6a..d. Only axioms used: [propext, Classical.choice, Quot.sound].
  0 sorryAx. 0 custom axioms.
-/
import PicardMath.B3Sec6a
import PicardMath.B3Sec6b
import PicardMath.B3Sec6c
import PicardMath.B3Sec6d

open scoped BigOperators ENNReal Topology
open Filter Set

noncomputable section

namespace Picard

/-- **Prop 6.1** (L1486–1495): the sign rule, and the cap on the excess mass. -/
theorem prop_6_1 {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    {t : ℕ → ℝ} (hopt : IsOptimal c Tmax M t) :
    (∀ k, 1 ≤ k → mass t * a c k < t k → t k ≤ d c k) ∧
    (∀ k, 1 ≤ k → d c k < mass t * a c k → d c k < t k ∧ t k ≤ mass t * a c k) ∧
    (∀ k, 1 ≤ k → mass t * a c k ≤ d c k → t k ≤ d c k) ∧
    (∀ k, 1 ≤ k → (d c k < t k ↔ k ∈ overSet c t)) ∧
    Summable (fun k => max (t (k + 1) - d c (k + 1)) 0) ∧
    Summable (fun k => max (mass t * a c (k + 1) - d c (k + 1)) 0) ∧
    rExcess c t ≤ ∑' k, max (mass t * a c (k + 1) - d c (k + 1)) 0 :=
  prop_6_1_proof hc hM hT hopt

/-- **Prop 6.2** (L1526–1528): the minimal-mass program has a unique minimizer. -/
theorem prop_6_2 {c M : ℝ} (hc : ValidC c) (hM : 1 < M) :
    ∃! tm : ℕ → ℝ, MassFeasible c M tm ∧ ∀ s, MassFeasible c M s → mass tm ≤ mass s :=
  prop_6_2_proof hc hM

theorem prop_6_2_structure {c M : ℝ} (hc : ValidC c) (hM : 1 < M) {tm : ℕ → ℝ}
    (hmin : MassFeasible c M tm ∧ ∀ s, MassFeasible c M s → mass tm ≤ mass s) :
    (∀ k, 1 ≤ k → tm k < d c k) ∧
    ∃ lam : ℝ, 0 < lam ∧ ∀ k, 1 ≤ k → 0 < tm k → deriv (hfun c k) (tm k) = -1 / lam :=
  prop_6_2_structure_proof hc hM hmin

/-- **Prop 6.3** (L1546–1550), first display. -/
theorem prop_6_3 {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    {t : ℕ → ℝ} (hopt : IsOptimal c Tmax M t) :
    0 < 1 + mass t - rExcess c t ∧
    0 < betaPC c Tmax M - alphaMix c Tmax M ∧
    betaPC c Tmax M - alphaMix c Tmax M ≤
      rExcess c t * (piPlus c + alphaMix c Tmax M) / (1 + mass t - rExcess c t) :=
  prop_6_3_proof hc hM hT hopt

/-- **Prop 6.3** (L1548–1550), second bound. -/
theorem prop_6_3_kappa {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    {t : ℕ → ℝ} (hopt : IsOptimal c Tmax M t) {κ : ℝ} (hκ : 0 < κ)
    (heq : ∀ k, 1 ≤ k → t k < mass t * a c k → deriv (hfun c k) (t k) = κ)
    (hnokink : ∀ k ∈ overSet c t, t k ≠ mass t * a c k)
    (hx : ∀ k ∈ overSet c t, (t k - d c k) / w c k < 1 / 2) :
    rExcess c t ≤ 27 / 16 * κ * ∑' k, (overSet c t).indicator (fun k => w c k ^ 2) k :=
  prop_6_3_kappa_proof hc hM hT hopt hκ heq hnokink hx

/-- The hypothesis `D(d) ≤ π₋ / 2` of Thm 6.6 holds automatically. -/
theorem Dd_le_half_piMinus {c : ℝ} (hc : ValidC c) : Dd c ≤ piMinus c / 2 :=
  Dd_le_half_piMinus_proof hc

/-- **Thm 6.4** (L1570–1574). -/
theorem thm_6_4 {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    {t : ℕ → ℝ} (hopt : IsOptimal c Tmax M t) :
    0 < mass t ∧ mass t ≤ Tbar c ∧
    0 < (betaPC c Tmax M - alphaMix c Tmax M) / alphaMix c Tmax M ∧
    (betaPC c Tmax M - alphaMix c Tmax M) / alphaMix c Tmax M ≤
      (1 + mass t) * Phi c (mass t) ∧
    (1 + mass t) * Phi c (mass t) ≤ (1 + Tbar c) * Phi c (Tbar c) ∧
    (1 + Tbar c) * Phi c (Tbar c) ≤ (1 + Tbar c) / 2 * nu c (Tbar c) :=
  thm_6_4_proof hc hM hT hopt

/-- **Thm 6.5** (L1594–1595). -/
theorem thm_6_5 {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    {tpc : ℕ → ℝ} (hpc : IsOptimalPC c Tmax M tpc) (hTlt : mass tpc < Tmax)
    {I : Finset ℕ} (hI : ∀ k ∈ I, 1 ≤ k ∧ tpc k = d c k ∧ d c k < mass tpc * a c k)
    {j : ℕ} (hj1 : 1 ≤ j) (hjA : mass tpc * a c j < tpc j) (hjd : tpc j < d c j)
    {θ δ : ℝ} (hθ : 0 ≤ θ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ d c j - tpc j)
    (hδ : let e := ∑ k ∈ I, hfun c k (d c k + θ * w c k ^ 2) -
                    (M ^ 2 - (energy c tpc).toReal)
          (0 < e → hfun c j (tpc j) - hfun c j (tpc j + δ) = e) ∧ (e ≤ 0 → δ = 0))
    (hmass : mass tpc + θ * (∑ k ∈ I, w c k ^ 2) + δ ≤ Tmax)
    (hIin : let t' := fun k => tpc k + (if k ∈ I then θ * w c k ^ 2 else 0) +
                                 (if k = j then δ else 0)
            ∀ k ∈ I, t' k < mass t' * a c k)
    (hAin : let t' := fun k => tpc k + (if k ∈ I then θ * w c k ^ 2 else 0) +
                                 (if k = j then δ else 0)
            (∀ k, mass tpc * a c k < tpc k → mass t' * a c k < t' k) ∧
            (∀ k, k ∉ I → tpc k ≤ mass tpc * a c k → t' k ≤ mass t' * a c k)) :
    let W := ∑ k ∈ I, w c k ^ 2
    let aA := ∑' k, {k | mass tpc * a c k < tpc k}.indicator (a c) k
    let β := betaPC c Tmax M
    (θ * W * (aA + β) - δ * (1 - aA - β)) / (1 + mass tpc + θ * W + δ) ≤
      β - alphaMix c Tmax M :=
  thm_6_5_proof hc hM hT hpc hTlt hI hj1 hjA hjd hθ hδ0 hδ1 hδ hmass hIin hAin

/-- **Thm 6.6** (L1618–1628), under `D(d) ≤ π₋ / 2`. -/
theorem thm_6_6_i {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    (hDd : Dd c ≤ piMinus c / 2) {t : ℕ → ℝ} (hopt : IsOptimal c Tmax M t) :
    t ∈ regionC c Tmax M ∧ ∀ k, mQ c t k < 1 / 3 :=
  thm_6_6_i_proof hc hM hT hDd hopt

theorem thm_6_6_ii {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    (hDd : Dd c ≤ piMinus c / 2) :
    Convex ℝ (regionC c Tmax M) ∧
    StrictConvexOn ℝ (regionC c Tmax M) (fun t => (energy c t).toReal) ∧
    QuasiconvexOn ℝ (regionC c Tmax M) (D c) ∧
    ∀ t ∈ regionC c Tmax M,
      (∃ ε > 0, ∀ s ∈ regionC c Tmax M, ∑' k, |s k - t k| < ε → D c t ≤ D c s) →
      ∀ s ∈ regionC c Tmax M, D c t ≤ D c s :=
  thm_6_6_ii_proof hc hM hT hDd

theorem thm_6_6_iii {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    (hDd : Dd c ≤ piMinus c / 2) :
    ∃! t, IsOptimal c Tmax M t :=
  thm_6_6_iii_proof hc hM hT hDd

theorem thm_6_6_iv {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    (hDd : Dd c ≤ piMinus c / 2) {t : ℕ → ℝ} (hopt : IsOptimal c Tmax M t) :
    Antitone (Fdink c Tmax M) ∧
    Fdink c Tmax M (alphaMix c Tmax M) = 0 ∧
    (∀ α, Fdink c Tmax M α = 0 → α = alphaMix c Tmax M) ∧
    ∀ s ∈ regionC c Tmax M,
      H c t - alphaMix c Tmax M * (1 + mass t) ≤ H c s - alphaMix c Tmax M * (1 + mass s) :=
  thm_6_6_iv_proof hc hM hT hDd hopt

/-- **Thm 6.7** (L1653–1656): `α*(M) = D_d − K√(M²−1) + O(M²−1)` as `M ↓ 1`. -/
theorem thm_6_7 {c Tmax : ℝ} (hc : ValidC c) (hT : S c < Tmax)
    (hnoeq : ∀ k, 1 ≤ k → d c k ≠ S c * a c k) :
    (A0 c).Finite ∧ 0 < Kconst c ∧
    ∃ C δ : ℝ, 0 < δ ∧ ∀ M, 1 < M → M < 1 + δ →
      |alphaMix c Tmax M - (Dd c - Kconst c * Real.sqrt (M ^ 2 - 1))| ≤ C * (M ^ 2 - 1) :=
  thm_6_7_proof hc hT hnoeq

end Picard
