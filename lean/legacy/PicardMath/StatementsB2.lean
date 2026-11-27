/-
  PicardMath/StatementsB2.lean — Lean statements of the batch-2 results of Bài 2
  (rest of Sections 4–5).
  all 27 proved, axioms = [propext, Classical.choice, Quot.sound] (2026-11-11).

  Paper line numbers refer to focused/paper_body.md.
  Index convention: Lean k ↔ paper n = k+1 (see Basic.lean), except AJ/tauM (paper J).
-/
import PicardMath.BasicB2
import PicardMath.B2Sec4
import PicardMath.B2Sec5a
import PicardMath.B2Sec4b
import PicardMath.B2Sec5b
import PicardMath.B2Sec5c
import PicardMath.B2Sec5d
import PicardMath.B2Num

open scoped BigOperators ENNReal Topology
open Filter Set

noncomputable section

namespace Picard

/-! ## Section 4 -/

/-- **Prop 4.1, item 1** (L367–370) + label-fidelity set (L365). Mixtures ↔ allocations via
    `t = α/(1−α)·R`; the mixture law equals `Q_t`; `π_target = π_+` leaves the class empty. -/
theorem prop_4_1_item1 {c πt : ℝ} (hc : ValidC c) (hπ : piPlus c ≤ πt) (hπ1 : πt < 1) :
    {k : ℕ | 1 / 4 ≤ a c k / p k} = {k | 1 ≤ k} ∧
    Set.BijOn (fun αR : ℝ × (ℕ → ℝ) => fun k => αR.1 / (1 - αR.1) * αR.2 k)
      {αR | MixAdm c πt αR} {t | AllocAdm c πt t} ∧
    (∀ αR, MixAdm c πt αR →
      mass (fun k => αR.1 / (1 - αR.1) * αR.2 k) = αR.1 / (1 - αR.1) ∧
      ∀ k y, mixLaw c αR k y = Qj c (fun k => αR.1 / (1 - αR.1) * αR.2 k) k y) ∧
    (πt = piPlus c → ∀ αR, ¬ MixAdm c πt αR) :=
  prop_4_1_item1_proof hc hπ hπ1

/-- **Prop 4.1, item 2** (L372–379): μ_Q ∈ Ran(Σ_Q) ⇔ 𝒩(t) < ∞; the solution is unique,
    equals m_Q, and its squared ℓ² norm is 𝒩(t). -/
theorem prop_4_1_item2 {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k)
    (hs : Summable t) :
    (InRange c t ↔ energy c t < ⊤) ∧
    (∀ f : ℕ → ℝ, (∀ k, qX t k * f k = muQ c t k) → f = mQ c t) ∧
    (energy c t < ⊤ → HasSum (fun k => mQ c t k ^ 2) (energy c t).toReal) :=
  prop_4_1_item2_proof hc ht hs

/-- **Prop 4.1, item 3** (L381–385): closed form of d_TV, the overlap form, and the bounds
    `α π_- ≤ d_TV ≤ α`, strict upper bound when `Σ min(a_n, R(n)) > 0`. -/
theorem prop_4_1_item3 {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k)
    (hs : Summable t) (hT : 0 < mass t) :
    let T := mass t
    let α := T / (1 + T)
    dTV c t = (T * piMinus c + ∑' k, |t k - T * a c k|) / (2 * (1 + T)) ∧
    dTV c t = α * (1 - ∑' k, min (a c k) (t k / T)) ∧
    α * piMinus c ≤ dTV c t ∧ dTV c t ≤ α ∧
    (0 < ∑' k, min (a c k) (t k / T) → dTV c t < α) :=
  prop_4_1_item3_proof hc ht hs hT

/-- **Prop 4.1, item 5** (L395–399): the four coordinate regimes for n ≥ 2, and mass
    conservation: `T > S` forces some over-cancelled coordinate. -/
theorem prop_4_1_item5 {c : ℝ} (hc : ValidC c) (k : ℕ) (hk : 1 ≤ k) :
    (hfun c k 0 = mP c k ^ 2 ∧ mP c k ^ 2 = c ^ 2 / ((k : ℝ) + 2) ∧ mP c k < 0) ∧
    (∀ y, 0 < y → y < d c k →
      mP c k < (p k * mP c k + y) / (p k + y) ∧ (p k * mP c k + y) / (p k + y) < 0 ∧
      hfun c k y < mP c k ^ 2) ∧
    (hfun c k (d c k) = 0 ∧ (p k * mP c k + d c k) / (p k + d c k) = 0) ∧
    (∀ y, d c k < y → 0 < (p k * mP c k + y) / (p k + y)) ∧
    StrictAntiOn (hfun c k) (Icc 0 (d c k)) ∧
    StrictMonoOn (hfun c k) (Ici (d c k)) :=
  prop_4_1_item5_proof hc k hk

theorem prop_4_1_item5_mass {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k)
    (hs : Summable t) (h0 : t 0 = 0) (hTS : S c < mass t) :
    ∃ k, 1 ≤ k ∧ d c k < t k :=
  prop_4_1_item5_mass_proof hc ht hs h0 hTS

/-- **Cor 4.3, item 1** (L496–497): for `M < 1` the program is infeasible. -/
theorem cor_4_3_item1 {c Tmax M : ℝ} (hc : ValidC c) (hM0 : 0 < M) (hM : M < 1) :
    ∀ t, ¬ Feasible c Tmax M t :=
  cor_4_3_item1_proof hc hM0 hM

/-- **Cor 4.3, item 2** (L498–499): at `M = 1` the only feasible allocation is exact
    cancellation `t* = (0, d_2, d_3, …)` (it is feasible iff `S ≤ T_max`). -/
theorem cor_4_3_item2 {c Tmax : ℝ} (hc : ValidC c) :
    (∀ t, Feasible c Tmax 1 t → t = dd c) ∧ (Feasible c Tmax 1 (dd c) ↔ S c ≤ Tmax) :=
  cor_4_3_item2_proof hc

/-- **Cor 4.3, item 3** (L500–502): the exact budget at `M = 1`, and infeasibility if `S > T_max`. -/
theorem cor_4_3_item3 {c Tmax : ℝ} (hc : ValidC c) :
    (S c ≤ Tmax →
      alphaMix c Tmax 1 =
        (S c * piMinus c + ∑' k, |dd c k - S c * a c k|) / (2 * (1 + S c)) ∧
      alphaMix c Tmax 1 =
        S c / (1 + S c) * (1 - ∑' k, min (a c (k + 1)) (d c (k + 1) / S c))) ∧
    (Tmax < S c → ∀ t, ¬ Feasible c Tmax 1 t) :=
  cor_4_3_item3_proof hc

/-- **Cor 4.3, item 4** (L504–509): numerical benchmark at c = 1/2, each value to within
    the paper's displayed precision (6 decimals, tolerance 10⁻⁶). -/
theorem cor_4_3_item4 :
    |piPlus (1 / 2) - 0.185325| ≤ 1e-6 ∧ |piMinus (1 / 2) - 0.814675| ≤ 1e-6 ∧
    |S (1 / 2) - 0.129350| ≤ 1e-6 ∧ |S (1 / 2) / (1 + S (1 / 2)) - 0.114535| ≤ 1e-6 ∧
    |dTV (1 / 2) (dd (1 / 2)) - 0.093309| ≤ 1e-6 ∧
    |(piPlus (1 / 2) + S (1 / 2)) / (1 + S (1 / 2)) - 0.278634| ≤ 1e-6 :=
  cor_4_3_item4_proof

/-- **Lemma 4.4, item 2** (L582–586): coordinate (Gâteaux) derivative of D away from
    breakpoints. NOTE: the paper requires `t_n ≠ T a_n` for all n; since `a_1 = 0`, that
    excludes every t with `t_1 = 0`. Mode 1 does not depend on T, so the Lean version only
    requires no breakpoint at modes n ≥ 2 and differentiates along modes j ≥ 2. -/
theorem lemma_4_4_item2 {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k)
    (hs : Summable t) (hbp : ∀ k, 1 ≤ k → t k ≠ mass t * a c k) (j : ℕ) (hj : 1 ≤ j) :
    HasDerivAt (fun s : ℝ => D c (fun k => t k + if k = j then s else 0))
      (((1 + mass t) * ((activeSet c t).indicator (fun _ => (1 : ℝ)) j -
          ∑' n, (activeSet c t).indicator (a c) n) - H c t) / (1 + mass t) ^ 2) 0 :=
  lemma_4_4_item2_proof hc ht hs hbp j hj

/-- **Lemma 4.4, item 4(a)** (L594–596), one-sided form: at a deficit coordinate
    `t_j < T a_j` the right derivative of D along `e_j` is
    `(−(1+T) Σ_{n∈I} a_n − H)/(1+T)²`, which is `≤ −H/(1+T)²`.
    (The paper phrases this via the Clarke subdifferential, item 3, which is not formalized.) -/
theorem lemma_4_4_item4a {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k)
    (hs : Summable t) (j : ℕ) (hj : t j < mass t * a c j) :
    HasDerivWithinAt (fun s : ℝ => D c (fun k => t k + if k = j then s else 0))
      ((-(1 + mass t) * (∑' n, (activeSet c t).indicator (a c) n) - H c t) /
        (1 + mass t) ^ 2) (Ici 0) 0 ∧
    (-(1 + mass t) * (∑' n, (activeSet c t).indicator (a c) n) - H c t) / (1 + mass t) ^ 2
      ≤ -H c t / (1 + mass t) ^ 2 ∧
    -H c t / (1 + mass t) ^ 2 < 0 :=
  lemma_4_4_item4a_proof hc ht hs j hj

/-- **Lemma 4.4, item 4(b)** (L597): `d_n/a_n → 0`; hence for T > 0 the window
    `d_n < T a_n` holds eventually, and on `(d_n, T a_n)` the energy increases (`h_n' > 0`). -/
theorem lemma_4_4_item4b {c : ℝ} (hc : ValidC c) :
    Tendsto (fun k => d c k / a c k) atTop (𝓝 0) ∧
    ∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, d c k < T * a c k ∧
      ∀ y, d c k < y → 0 < deriv (hfun c k) y :=
  lemma_4_4_item4b_proof hc

/-- **Lemma 4.5, item 2** (L664–665): under Picard solvability D is a finite sum. -/
theorem lemma_4_5_item2 {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k)
    (hs : Summable t) (hT : 0 < mass t) (hN : energy c t < ⊤) :
    ∃ hfin : (activeSet c t).Finite,
      dTV c t = (∑ k ∈ hfin.toFinset, (t k - mass t * a c k)) / (1 + mass t) :=
  lemma_4_5_item2_proof hc ht hs hT hN

/-! ## Section 5 -/

/-- **Prop 5.1, item 1** (L708–710): every partial-cancellation allocation has `T ≤ S`. -/
theorem prop_5_1_item1 {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k)
    (hs : Summable t) (h0 : t 0 = 0) (hd : ∀ k, 1 ≤ k → t k ≤ d c k) : mass t ≤ S c :=
  prop_5_1_item1_proof hc ht hs h0 hd

/-- **Prop 5.1, item 2** (L712–714): formula and lower bound for `h_n''` on `[0, d_n]`,
    strict convexity of `h_n` there; `𝒜_pc(M)` is convex and compact in ℓ¹. -/
theorem prop_5_1_item2 {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 ≤ M) (hT : S c ≤ Tmax) :
    (∀ k, 1 ≤ k → ∀ y ∈ Icc 0 (d c k),
      deriv (deriv (hfun c k)) y =
        2 * p k * (1 - mP c k) * (p k * (1 - 3 * mP c k) - 2 * y) / (p k + y) ^ 4 ∧
      2 * p k ^ 2 * (1 - mP c k) ^ 2 / (p k + y) ^ 4 ≤ deriv (deriv (hfun c k)) y ∧
      0 < 2 * p k ^ 2 * (1 - mP c k) ^ 2 / (p k + y) ^ 4) ∧
    (∀ k, 1 ≤ k → StrictConvexOn ℝ (Icc 0 (d c k)) (hfun c k)) ∧
    Convex ℝ {t | FeasiblePC c Tmax M t} ∧ L1SeqCompact {t | FeasiblePC c Tmax M t} :=
  prop_5_1_item2_proof hc hM hT

/-- **Prop 5.1, item 3** (L716–720): under tail completion the energy is a finite sum. -/
theorem prop_5_1_item3 {c Tmax M : ℝ} (hc : ValidC c) {N : ℕ} (hN : 2 ≤ N) {t : ℕ → ℝ}
    (ht : FeasiblePCN c Tmax M N t) :
    energy c t = ENNReal.ofReal (1 + ∑ k ∈ Finset.Ico 1 N, hfun c k (t k)) :=
  prop_5_1_item3_proof hc hN ht

/-- **Prop 5.1, item 4** (L722–725): d_TV is quasiconvex on `𝒜_pc^{(N)}(M)`. -/
theorem prop_5_1_item4 {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 ≤ M) (hT : S c ≤ Tmax)
    {N : ℕ} (hN : 2 ≤ N) :
    QuasiconvexOn ℝ {t | FeasiblePCN c Tmax M N t} (dTV c) :=
  prop_5_1_item4_proof hc hM hT hN

/-- **Prop 5.1, item 5** (L727–730): β_pc is attained, `β_N` is non-increasing and
    converges to `β_pc`, and `α*_mix ≤ β_pc`. -/
theorem prop_5_1_item5 {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 ≤ M) (hT : S c ≤ Tmax) :
    (∃ t, IsOptimalPC c Tmax M t ∧ dTV c t = betaPC c Tmax M) ∧
    (∀ N, 2 ≤ N → betaN c Tmax M (N + 1) ≤ betaN c Tmax M N) ∧
    Tendsto (betaN c Tmax M) atTop (𝓝 (betaPC c Tmax M)) ∧
    alphaMix c Tmax M ≤ betaPC c Tmax M :=
  prop_5_1_item5_proof hc hM hT

/-- **Cor 5.2, item 1** (L787–789): mass lower bound `T ≥ τ_M > 0` for every allocation
    with `t_1 = 0` and `𝒩(t) ≤ M²` (no `T_max` needed). -/
theorem cor_5_2_item1 {c M : ℝ} (hc : ValidC c) (hM : 1 ≤ M) :
    0 < tauM c M ∧
    ∀ t : ℕ → ℝ, (∀ k, 0 ≤ t k) → Summable t → t 0 = 0 →
      energy c t ≤ ENNReal.ofReal (M ^ 2) → tauM c M ≤ mass t :=
  cor_5_2_item1_proof hc hM

/-- **Cor 5.2, item 2** (L791–795): a finite tail threshold `N_M` exists, beyond which every
    partial-cancellation allocation is strictly TV-inactive. -/
theorem cor_5_2_item2 {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 ≤ M) :
    ∃ NM : ℕ, ∀ k, NM ≤ k → d c k < tauM c M * a c k :=
  cor_5_2_item2_proof (Tmax := Tmax) hc hM

theorem cor_5_2_item2_consequence {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 ≤ M) {NM : ℕ}
    (hNM : ∀ k, NM ≤ k → d c k < tauM c M * a c k) {t : ℕ → ℝ}
    (ht : FeasiblePC c Tmax M t) : ∀ k, NM ≤ k → 1 ≤ k → t k < mass t * a c k :=
  cor_5_2_item2_consequence_proof hc hM hNM ht

/-- **Cor 5.2, items 3–5** (L797–803), for any threshold `N_M` with the property of item 2:
    every optimal partial-cancellation allocation equals d beyond `N_M`; `β_N = β_pc` for
    `N ≥ N_M`; and on `𝒜_pc^{(N)}` the objective is a finite sum. -/
theorem cor_5_2_items345 {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 ≤ M) (hT : S c ≤ Tmax)
    {NM : ℕ} (hNM1 : 1 ≤ NM) (hNM : ∀ k, NM ≤ k → d c k < tauM c M * a c k) :
    (∀ t, IsOptimalPC c Tmax M t → ∀ k, NM ≤ k → t k = d c k) ∧
    (∀ N, NM ≤ N → betaN c Tmax M N = betaPC c Tmax M) ∧
    (∀ N, NM ≤ N → ∀ t, FeasiblePCN c Tmax M N t →
      dTV c t = (∑ k ∈ Finset.Ico 1 N, max (t k - mass t * a c k) 0) / (1 + mass t)) :=
  cor_5_2_items345_proof hc hM hT hNM1 hNM

/-- **Cor 5.9** (L1287–1291): the deep tail of every global minimizer is strictly
    over-cancelled and strictly TV-inactive. -/
theorem cor_5_9 {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax) {t : ℕ → ℝ}
    (hopt : IsOptimal c Tmax M t) :
    ∃ J : ℕ, ∀ k, J ≤ k → d c k < t k ∧ t k < mass t * a c k :=
  cor_5_9_proof hc hM hT hopt

/-- **Prop 5.10** (L1315–1322), for paper N ≥ 1 (Lean N ≥ 1). -/
theorem prop_5_10_i {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    {N : ℕ} (hN : 1 ≤ N) :
    (∃ t, CN c Tmax M N t) ∧ L1SeqCompact {t | CN c Tmax M N t} ∧
    ∃ t, CN c Tmax M N t ∧ dTV c t = gammaN c Tmax M N :=
  prop_5_10_i_proof hc hM hT hN

theorem prop_5_10_ii {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    {N : ℕ} (hN : 1 ≤ N) : alphaMix c Tmax M < gammaN c Tmax M N :=
  prop_5_10_ii_proof hc hM hT hN

theorem prop_5_10_iii {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    {t : ℕ → ℝ} (hopt : IsOptimal c Tmax M t) :
    ∃ J : ℕ, ∀ N, J ≤ N →
      Summable (fun k => t (k + N) - d c (k + N)) ∧
      0 < gammaN c Tmax M N - alphaMix c Tmax M ∧
      gammaN c Tmax M N - alphaMix c Tmax M ≤
        (∑' k, (t (k + N) - d c (k + N))) / (1 + mass t) ∧
      (∑' k, (t (k + N) - d c (k + N))) / (1 + mass t) ≤ Tmax * (1 / 2) ^ (N + 1) :=
  prop_5_10_iii_proof hc hM hT hopt

/-- **Thm 5.11** (L1355–1361): per-optimizer marginal-energy equalization and tail law. -/
theorem thm_5_11 {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax) {t : ℕ → ℝ}
    (hopt : IsOptimal c Tmax M t) :
    ∃ κ : ℝ, 0 < κ ∧
      (∀ k, 1 ≤ k → t k < mass t * a c k → deriv (hfun c k) (t k) = κ) ∧
      Tendsto (fun k => (t k - d c k) / (κ / 2 * w c k ^ 2)) atTop (𝓝 1) ∧
      Tendsto (fun k => (t k - d c k) / (κ / 2 * (1 / 4 : ℝ) ^ (k + 1))) atTop (𝓝 1) ∧
      Tendsto (fun k => mQ c t k / (κ / 2 * (1 / 2 : ℝ) ^ (k + 1))) atTop (𝓝 1) ∧
      Tendsto (fun k => hfun c k (t k) / (κ ^ 2 / 4 * (1 / 4 : ℝ) ^ (k + 1))) atTop (𝓝 1) ∧
      Tendsto (fun N => (∑' k, hfun c (k + N) (t (k + N))) / (κ ^ 2 / 12 * (1 / 4 : ℝ) ^ N))
        atTop (𝓝 1) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ N in atTop,
        0 < gammaN c Tmax M N - alphaMix c Tmax M ∧
        gammaN c Tmax M N - alphaMix c Tmax M ≤
          (κ / (6 * (1 + mass t)) + ε N) * (1 / 4 : ℝ) ^ N :=
  thm_5_11_proof hc hM hT hopt

end Picard
