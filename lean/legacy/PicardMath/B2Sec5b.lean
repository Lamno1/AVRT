/-
  PicardMath/B2Sec5b.lean — proofs of Prop 5.1 items 2, 4, 5 and Cor 5.2 items 3–5
  (batch 2), plus the generic "box limit" compactness lemma reused for Prop 5.10.

  Compactness route: every set considered lies in a box Π_k [0, B_k] with B summable;
  Tychonoff gives a coordinatewise convergent subsequence, and dominated convergence
  upgrades it to ℓ¹ convergence and to convergence of the mass and of D; the energy is
  lower semicontinuous along it (Fatou on finite partial sums).
-/
import PicardMath.B2Sec4b

open scoped BigOperators ENNReal Topology
open Filter Set

noncomputable section

namespace Picard

/-! ### Generic box-limit lemma -/

lemma box_limit {c : ℝ} (hc : ValidC c) {B : ℕ → ℝ} (hB : Summable B)
    (u : ℕ → ℕ → ℝ) (hu : ∀ j k, 0 ≤ u j k ∧ u j k ≤ B k) :
    ∃ t : ℕ → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k, 0 ≤ t k ∧ t k ≤ B k) ∧
      (∀ k, Tendsto (fun j => u (φ j) k) atTop (𝓝 (t k))) ∧
      Tendsto (fun j => mass (u (φ j))) atTop (𝓝 (mass t)) ∧
      Tendsto (fun j => D c (u (φ j))) atTop (𝓝 (D c t)) ∧
      (∀ j, Summable (fun k => |u (φ j) k - t k|)) ∧
      Tendsto (fun j => ∑' k, |u (φ j) k - t k|) atTop (𝓝 0) ∧
      (∀ E, (∀ j, energy c (u j) ≤ E) → energy c t ≤ E) := by
  set K : Set (ℕ → ℝ) := Set.pi univ (fun k => Icc 0 (B k))
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hmem : ∀ j, u j ∈ K := fun j k _ => hu j k
  obtain ⟨t, htK, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  have htb : ∀ k, 0 ≤ t k ∧ t k ≤ B k := fun k => htK k (mem_univ k)
  have hcoord : ∀ k, Tendsto (fun j => u (φ j) k) atTop (𝓝 (t k)) := fun k =>
    ((continuous_apply k).tendsto t).comp hlim
  have hmass : Tendsto (fun j => mass (u (φ j))) atTop (𝓝 (mass t)) := by
    unfold mass
    refine tendsto_tsum_of_dominated_convergence hB hcoord (Eventually.of_forall fun j k => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hu _ k).1]; exact (hu _ k).2
  have ht0 : ∀ k, 0 ≤ t k := fun k => (htb k).1
  have hH : Tendsto (fun j => H c (u (φ j))) atTop (𝓝 (H c t)) := by
    unfold H
    refine tendsto_tsum_of_dominated_convergence hB
      (fun k => ((hcoord k).sub (hmass.mul tendsto_const_nhds)).max tendsto_const_nhds)
      (Eventually.of_forall fun j k => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    have hm := mass_nonneg (fun k => (hu (φ j) k).1)
    have ha := a_nonneg hc k
    exact max_le (by nlinarith [(hu (φ j) k).2]) (le_trans (hu (φ j) k).1 (hu (φ j) k).2)
  have hD : Tendsto (fun j => D c (u (φ j))) atTop (𝓝 (D c t)) := by
    unfold D
    exact hH.div (tendsto_const_nhds.add hmass) (by linarith [mass_nonneg ht0])
  have hbd : ∀ j k, |u (φ j) k - t k| ≤ B k := by
    intro j k
    rw [abs_le]; constructor <;> linarith [(hu (φ j) k).1, (hu (φ j) k).2, htb k]
  refine ⟨t, φ, hφ, htb, hcoord, hmass, hD, fun j => ?_, ?_, ?_⟩
  · exact Summable.of_nonneg_of_le (fun k => abs_nonneg _) (hbd j) hB
  · have := tendsto_tsum_of_dominated_convergence (f := fun j k => |u (φ j) k - t k|)
      (g := fun k => |t k - t k|) hB
      (fun k => ((hcoord k).sub tendsto_const_nhds).abs)
      (Eventually.of_forall fun j k => by rw [Real.norm_eq_abs, abs_abs]; exact hbd j k)
    simpa using this
  · intro E hE
    unfold energy
    refine ENNReal.tsum_le_of_sum_range_le (fun N => ?_)
    have hcont : ∀ n, Tendsto (fun j => ENNReal.ofReal (mQ c (u (φ j)) n ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (mQ c t n ^ 2))) := by
      intro n
      apply (ENNReal.continuous_ofReal.tendsto _).comp
      apply Tendsto.pow
      unfold mQ
      exact (tendsto_const_nhds.add (hcoord n)).div (tendsto_const_nhds.add (hcoord n))
        (ne_of_gt (add_pos_of_pos_of_nonneg (p_pos n) (ht0 n)))
    refine le_of_tendsto' (tendsto_finsetSum _ (fun n _ => hcont n)) (fun j => ?_)
    exact le_trans (ENNReal.sum_le_tsum _) (hE (φ j))

/-- Limits of feasible allocations in a box are feasible. -/
lemma box_limit_feasible {c Tmax M : ℝ} (hc : ValidC c) {B : ℕ → ℝ} (hB : Summable B)
    (u : ℕ → ℕ → ℝ) (hu : ∀ j k, 0 ≤ u j k ∧ u j k ≤ B k) (hF : ∀ j, Feasible c Tmax M (u j)) :
    ∃ t : ℕ → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Feasible c Tmax M t ∧
      (∀ k, Tendsto (fun j => u (φ j) k) atTop (𝓝 (t k))) ∧
      Tendsto (fun j => D c (u (φ j))) atTop (𝓝 (D c t)) ∧
      (∀ j, Summable (fun k => |u (φ j) k - t k|)) ∧
      Tendsto (fun j => ∑' k, |u (φ j) k - t k|) atTop (𝓝 0) := by
  obtain ⟨t, φ, hφ, htb, hcoord, hmass, hD, hsum, hl1, hE⟩ := box_limit hc hB u hu
  have ht0 : ∀ k, 0 ≤ t k := fun k => (htb k).1
  have hts : Summable t := Summable.of_nonneg_of_le ht0 (fun k => (htb k).2) hB
  have hen : energy c t ≤ ENNReal.ofReal (M ^ 2) := hE _ (fun j => (hF j).2.2.2.2.2)
  have hfin : energy c t < ⊤ := lt_of_le_of_lt hen ENNReal.ofReal_lt_top
  refine ⟨t, φ, hφ, ⟨ht0, hts, ?_, mass_pos_of_energy_lt_top hc ht0 hts hfin, ?_, hen⟩,
    hcoord, hD, hsum, hl1⟩
  · exact tendsto_nhds_unique (hcoord 0)
      (by simp only [(hF _).2.2.1]; exact tendsto_const_nhds)
  · exact le_of_tendsto' hmass (fun j => (hF (φ j)).2.2.2.2.1)

/-! ### Basic membership facts -/

lemma dd_feasiblePC {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 ≤ M) (hT : S c ≤ Tmax) :
    FeasiblePC c Tmax M (dd c) := by
  refine ⟨⟨dd_nonneg hc, dd_summable hc, by simp [dd], ?_, ?_, ?_⟩, ?_⟩
  · exact mass_pos_of_energy_lt_top hc (dd_nonneg hc) (dd_summable hc)
      (by rw [energy_dd]; exact ENNReal.one_lt_top)
  · rw [mass_dd hc]; exact hT
  · rw [energy_dd, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · intro k hk; simp [dd, Nat.one_le_iff_ne_zero.mp hk]

lemma dd_feasiblePCN {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 ≤ M) (hT : S c ≤ Tmax)
    {N : ℕ} (hN : 1 ≤ N) : FeasiblePCN c Tmax M N (dd c) :=
  ⟨dd_feasiblePC hc hM hT, fun k hk => by simp [dd, show k ≠ 0 by omega]⟩

lemma pc_le_dd {c Tmax M : ℝ} {t : ℕ → ℝ} (ht : FeasiblePC c Tmax M t) (k : ℕ) :
    t k ≤ dd c k := by
  unfold dd; split_ifs with h
  · subst h; exact ht.1.2.2.1.le
  · exact ht.2 k (Nat.one_le_iff_ne_zero.mpr h)

lemma dTV_bddBelow (c : ℝ) (X : Set (ℕ → ℝ)) : BddBelow (dTV c '' X) :=
  ⟨0, by rintro _ ⟨s, _, rfl⟩; exact dTV_nonneg c s⟩

/-! ### Convex combinations -/

lemma convex_comb_facts {c : ℝ} (hc : ValidC c) {x y : ℕ → ℝ} (hx0 : ∀ k, 0 ≤ x k)
    (hy0 : ∀ k, 0 ≤ y k) (hxs : Summable x) (hys : Summable y) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) :
    Summable (fun k => α * x k + β * y k) ∧
    mass (fun k => α * x k + β * y k) = α * mass x + β * mass y ∧
    H c (fun k => α * x k + β * y k) ≤ α * H c x + β * H c y := by
  have hs : Summable (fun k => α * x k + β * y k) := (hxs.mul_left α).add (hys.mul_left β)
  have hm : mass (fun k => α * x k + β * y k) = α * mass x + β * mass y := by
    unfold mass; rw [(hxs.mul_left α).tsum_add (hys.mul_left β), tsum_mul_left, tsum_mul_left]
  refine ⟨hs, hm, ?_⟩
  unfold H
  rw [hm]
  have s1 := posterm_summable hc hx0 hxs (mass_nonneg hx0)
  have s2 := posterm_summable hc hy0 hys (mass_nonneg hy0)
  rw [← tsum_mul_left, ← tsum_mul_left, ← (s1.mul_left α).tsum_add (s2.mul_left β)]
  refine (summable_max_zero (hs.sub ((a_summable hc).mul_left _))).tsum_le_tsum (fun k => ?_)
    ((s1.mul_left α).add (s2.mul_left β))
  have e : α * x k + β * y k - (α * mass x + β * mass y) * a c k
      = α * (x k - mass x * a c k) + β * (y k - mass y * a c k) := by ring
  rw [e]
  apply max_le
  · have := mul_le_mul_of_nonneg_left (le_max_left (x k - mass x * a c k) 0) hα
    have := mul_le_mul_of_nonneg_left (le_max_left (y k - mass y * a c k) 0) hβ
    linarith
  · exact add_nonneg (mul_nonneg hα (le_max_right _ _)) (mul_nonneg hβ (le_max_right _ _))

lemma smul_comb_eq (x y : ℕ → ℝ) (α β : ℝ) :
    α • x + β • y = fun k => α * x k + β * y k := by
  funext k; simp

/-! ### Prop 5.1 item 2 -/

lemma hfun_second_deriv {c : ℝ} (k : ℕ) {y : ℝ} (hy : 0 < p k + y) :
    deriv (deriv (hfun c k)) y =
      2 * p k * (1 - mP c k) * (p k * (1 - 3 * mP c k) - 2 * y) / (p k + y) ^ 4 := by
  have hev : deriv (hfun c k) =ᶠ[𝓝 y]
      fun z => 2 * p k * (1 - mP c k) * (p k * mP c k + z) / (p k + z) ^ 3 := by
    have : Ioi (-p k) ∈ 𝓝 y := Ioi_mem_nhds (by linarith)
    filter_upwards [this] with z (hz : -p k < z)
    exact deriv_hfun c k (by linarith)
  rw [hev.deriv_eq]
  have h1 : HasDerivAt (fun z => 2 * p k * (1 - mP c k) * (p k * mP c k + z)) (2 * p k * (1 - mP c k)) y := by
    simpa using ((hasDerivAt_id y).const_add (p k * mP c k)).const_mul (2 * p k * (1 - mP c k))
  have h2 : HasDerivAt (fun z => (p k + z) ^ 3) (3 * (p k + y) ^ 2) y := by
    convert ((hasDerivAt_id y).const_add (p k)).pow 3 using 1
    · funext z; simp [Pi.pow_apply]
    · simp
  have h3 := h1.div h2 (pow_ne_zero 3 hy.ne')
  have h4 : deriv (fun z => 2 * p k * (1 - mP c k) * (p k * mP c k + z) / (p k + z) ^ 3) y
      = (2 * p k * (1 - mP c k) * (p k + y) ^ 3
          - 2 * p k * (1 - mP c k) * (p k * mP c k + y) * (3 * (p k + y) ^ 2))
        / ((p k + y) ^ 3) ^ 2 := h3.deriv
  rw [h4]
  have hne : p k + y ≠ 0 := hy.ne'
  field_simp
  ring

lemma hfun_strictConvexOn {c : ℝ} (hc : ValidC c) {k : ℕ} (hk : 1 ≤ k) :
    StrictConvexOn ℝ (Icc 0 (d c k)) (hfun c k) := by
  apply strictConvexOn_of_deriv2_pos (convex_Icc _ _)
  · intro x hx
    exact (continuousAt_hfun c k hx.1).continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hp := p_pos k
    have hm := mP_bounds hc k
    have hpx : 0 < p k + x := by linarith [hx.1]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [hfun_second_deriv k hpx]
    have hd : d c k = -(p k * mP c k) := rfl
    have h1 : 0 < 1 - mP c k := by linarith
    have h2 : 0 < p k * (1 - 3 * mP c k) - 2 * x := by nlinarith [hx.2]
    positivity

theorem convex_feasiblePC {c Tmax M : ℝ} (hc : ValidC c) :
    Convex ℝ {t | FeasiblePC c Tmax M t} := by
  intro x hx y hy α β hα hβ hαβ
  obtain ⟨⟨hx0, hxs, hx1, hxT, hxTm, hxE⟩, hxd⟩ := hx
  obtain ⟨⟨hy0, hys, hy1, hyT, hyTm, hyE⟩, hyd⟩ := hy
  rw [mem_setOf_eq, smul_comb_eq]
  obtain ⟨hs, hm, -⟩ := convex_comb_facts hc hx0 hy0 hxs hys hα hβ
  set z := fun k => α * x k + β * y k with hz
  have hz0 : ∀ k, 0 ≤ z k := fun k => by
    simp only [z]; exact add_nonneg (mul_nonneg hα (hx0 k)) (mul_nonneg hβ (hy0 k))
  have hzd : ∀ k, 1 ≤ k → z k ≤ d c k := by
    intro k hk
    simp only [z]
    have := mul_le_mul_of_nonneg_left (hxd k hk) hα
    have := mul_le_mul_of_nonneg_left (hyd k hk) hβ
    have e : d c k = α * d c k + β * d c k := by rw [← add_mul, hαβ, one_mul]
    linarith
  -- energy
  have hterm : ∀ k, mQ c z k ^ 2 ≤ α * mQ c x k ^ 2 + β * mQ c y k ^ 2 := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hz1 : z 0 = 0 := by simp only [z, hx1, hy1]; ring
      rw [mQ_zero_of_t0 hz1, mQ_zero_of_t0 hx1, mQ_zero_of_t0 hy1]; nlinarith
    · have hconv := (hfun_strictConvexOn hc hk).convexOn.2
        (⟨hx0 k, hxd k hk⟩ : x k ∈ Icc 0 (d c k)) (⟨hy0 k, hyd k hk⟩ : y k ∈ Icc 0 (d c k))
        hα hβ hαβ
      simpa [hfun, mQ, smul_eq_mul, z] using hconv
  have hE : energy c z ≤ ENNReal.ofReal (M ^ 2) := by
    calc energy c z
        ≤ ∑' k, (ENNReal.ofReal α * ENNReal.ofReal (mQ c x k ^ 2)
            + ENNReal.ofReal β * ENNReal.ofReal (mQ c y k ^ 2)) := by
          unfold energy
          refine ENNReal.tsum_le_tsum (fun k => ?_)
          rw [← ENNReal.ofReal_mul hα, ← ENNReal.ofReal_mul hβ,
            ← ENNReal.ofReal_add (mul_nonneg hα (sq_nonneg _)) (mul_nonneg hβ (sq_nonneg _))]
          exact ENNReal.ofReal_le_ofReal (hterm k)
      _ = ENNReal.ofReal α * energy c x + ENNReal.ofReal β * energy c y := by
          unfold energy
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal α * ENNReal.ofReal (M ^ 2) + ENNReal.ofReal β * ENNReal.ofReal (M ^ 2) :=
          add_le_add (mul_le_mul_right hxE _) (mul_le_mul_right hyE _)
      _ = ENNReal.ofReal (M ^ 2) := by
          rw [← ENNReal.ofReal_mul hα, ← ENNReal.ofReal_mul hβ,
            ← ENNReal.ofReal_add (mul_nonneg hα (sq_nonneg _)) (mul_nonneg hβ (sq_nonneg _))]
          congr 1
          rw [← add_mul, hαβ, one_mul]
  refine ⟨⟨hz0, hs, by simp only [z, hx1, hy1]; ring, ?_, ?_, hE⟩, hzd⟩
  · rw [hm]
    rcases eq_or_lt_of_le hα with h | h
    · subst h; simp at hαβ; subst hαβ; simpa using hyT
    · nlinarith [mul_pos h hxT, mul_nonneg hβ hyT.le]
  · rw [hm]; nlinarith

theorem l1SeqCompact_feasiblePC {c Tmax M : ℝ} (hc : ValidC c) :
    L1SeqCompact {t | FeasiblePC c Tmax M t} := by
  intro u hu
  have hub : ∀ j k, 0 ≤ u j k ∧ u j k ≤ dd c k := fun j k =>
    ⟨(hu j).1.1 k, pc_le_dd (hu j) k⟩
  obtain ⟨t, φ, hφ, htF, hcoord, -, hsum, hl1⟩ :=
    box_limit_feasible hc (dd_summable hc) u hub (fun j => (hu j).1)
  refine ⟨t, ⟨htF, fun k hk => ?_⟩, φ, hφ, hsum, hl1⟩
  exact le_of_tendsto' (hcoord k) (fun j => (hu (φ j)).2 k hk)

theorem prop_5_1_item2_proof {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 ≤ M) (hT : S c ≤ Tmax) :
    (∀ k, 1 ≤ k → ∀ y ∈ Icc 0 (d c k),
      deriv (deriv (hfun c k)) y =
        2 * p k * (1 - mP c k) * (p k * (1 - 3 * mP c k) - 2 * y) / (p k + y) ^ 4 ∧
      2 * p k ^ 2 * (1 - mP c k) ^ 2 / (p k + y) ^ 4 ≤ deriv (deriv (hfun c k)) y ∧
      0 < 2 * p k ^ 2 * (1 - mP c k) ^ 2 / (p k + y) ^ 4) ∧
    (∀ k, 1 ≤ k → StrictConvexOn ℝ (Icc 0 (d c k)) (hfun c k)) ∧
    Convex ℝ {t | FeasiblePC c Tmax M t} ∧ L1SeqCompact {t | FeasiblePC c Tmax M t} := by
  refine ⟨fun k hk y hy => ?_, fun k hk => hfun_strictConvexOn hc hk, convex_feasiblePC hc,
    l1SeqCompact_feasiblePC hc⟩
  have hp := p_pos k
  have hm := mP_bounds hc k
  have hpy : 0 < p k + y := by linarith [hy.1]
  have h1 : 0 < 1 - mP c k := by linarith
  have hd : d c k = -(p k * mP c k) := rfl
  rw [hfun_second_deriv k hpy]
  refine ⟨rfl, ?_, by positivity⟩
  apply div_le_div_of_nonneg_right _ (by positivity)
  have key : p k * (1 - mP c k) ≤ p k * (1 - 3 * mP c k) - 2 * y := by nlinarith [hy.2]
  have := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 2 * p k * (1 - mP c k))
  nlinarith

/-! ### Prop 5.1 item 4 -/

theorem prop_5_1_item4_proof {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 ≤ M) (hT : S c ≤ Tmax)
    {N : ℕ} (hN : 2 ≤ N) :
    QuasiconvexOn ℝ {t | FeasiblePCN c Tmax M N t} (dTV c) := by
  intro r x hx y hy α β hα hβ hαβ
  obtain ⟨hxN, hxr⟩ := hx
  obtain ⟨hyN, hyr⟩ := hy
  have hxpc : FeasiblePC c Tmax M x := hxN.1
  have hypc : FeasiblePC c Tmax M y := hyN.1
  have hzpc := convex_feasiblePC hc hxpc hypc hα hβ hαβ
  rw [mem_setOf_eq] at hzpc
  refine ⟨⟨hzpc, fun k hk => ?_⟩, ?_⟩
  · rw [smul_comb_eq]; simp only
    rw [hxN.2 k hk, hyN.2 k hk, ← add_mul, hαβ, one_mul]
  · rw [smul_comb_eq] at hzpc ⊢
    obtain ⟨hx0, hxs, -⟩ := hxpc.1
    obtain ⟨hy0, hys, -⟩ := hypc.1
    obtain ⟨-, hm, hH⟩ := convex_comb_facts hc hx0 hy0 hxs hys hα hβ
    have hxr' : dTV c x ≤ r := hxr
    have hyr' : dTV c y ≤ r := hyr
    rw [lemma_4_4_item1_proof hc hx0 hxs] at hxr'
    rw [lemma_4_4_item1_proof hc hy0 hys] at hyr'
    show dTV c _ ≤ r
    rw [lemma_4_4_item1_proof hc hzpc.1.1 hzpc.1.2.1]
    unfold D at hxr' hyr' ⊢
    have hTx := mass_nonneg hx0
    have hTy := mass_nonneg hy0
    rw [div_le_iff₀ (by linarith)] at hxr' hyr'
    rw [div_le_iff₀ (by rw [hm]; positivity), hm]
    have := mul_le_mul_of_nonneg_left hxr' hα
    have := mul_le_mul_of_nonneg_left hyr' hβ
    have e : r * (1 + (α * mass x + β * mass y)) = α * (r * (1 + mass x)) + β * (r * (1 + mass y)) := by
      linear_combination (-r) * hαβ
    nlinarith

/-! ### Raising a strictly inactive deficit coordinate (Cor 5.2 item 3) -/

theorem pc_raise {c Tmax M : ℝ} (hc : ValidC c) (hT : S c ≤ Tmax) {t : ℕ → ℝ}
    (htpc : FeasiblePC c Tmax M t) {j : ℕ} (hj0 : j ≠ 0) (hlt : t j < d c j)
    (hdj : d c j < mass t * a c j) :
    ∃ v, FeasiblePC c Tmax M v ∧ D c v < D c t := by
  obtain ⟨⟨ht0, hts, ht1, hTpos, _, hE⟩, htd⟩ := htpc
  have htle : ∀ k, t k ≤ dd c k := fun k =>
    pc_le_dd (⟨⟨ht0, hts, ht1, hTpos, ‹_›, hE⟩, htd⟩ : FeasiblePC c Tmax M t) k
  have hfin : energy c t < ⊤ := lt_of_le_of_lt hE ENNReal.ofReal_lt_top
  obtain ⟨hsq, hEt⟩ := energy_real hfin
  have hH := H_pos hc ht0 hts hTpos
  obtain ⟨δ, hδpos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ t j + δ = d c j :=
    ⟨d c j - t j, by linarith, by ring⟩
  obtain ⟨v, hvj, hvn⟩ : ∃ v : ℕ → ℝ, v j = d c j ∧ ∀ n, n ≠ j → v n = t n :=
    ⟨fun n => if n = j then d c j else t n, by simp, fun n hn => by simp [hn]⟩
  obtain ⟨hvs, hvm⟩ := tsum_one_point (g := v) (i := j) hts hvn
  have hmv : mass v = mass t + δ := by
    unfold mass at *; rw [hvm, hvj]; linarith
  have hv0 : ∀ n, 0 ≤ v n := by
    intro n; by_cases h : n = j
    · subst h; rw [hvj]; exact d_nonneg hc _
    · rw [hvn n h]; exact ht0 n
  have hvle : ∀ n, v n ≤ dd c n := by
    intro n; by_cases h : n = j
    · subst h; rw [hvj]; simp [dd, hj0]
    · rw [hvn n h]; exact htle n
  obtain ⟨hsqv, hEv⟩ := tsum_one_point (g := fun n => mQ c v n ^ 2) (i := j) hsq
    (fun n hn => by simp only [mQ, hvn n hn])
  have hEvle : energy c v ≤ ENNReal.ofReal (M ^ 2) := by
    refine le_trans ?_ hE
    rw [energy_eq_ofReal hsqv, hEv, hEt]
    apply ENNReal.ofReal_le_ofReal
    have e1 : mQ c v j ^ 2 = hfun c j (d c j) := by simp only [mQ, hfun, hvj]
    have e2 : mQ c t j ^ 2 = hfun c j (t j) := rfl
    rw [e1, e2, hfun_d]
    have : 0 ≤ hfun c j (t j) := sq_nonneg _
    linarith
  have hvpc : FeasiblePC c Tmax M v := by
    refine ⟨⟨hv0, hvs, by rw [hvn 0 (Ne.symm hj0)]; exact ht1, by rw [hmv]; linarith, ?_,
      hEvle⟩, ?_⟩
    · calc mass v ≤ mass (dd c) := hvs.tsum_le_tsum hvle (dd_summable hc)
        _ = S c := mass_dd hc
        _ ≤ Tmax := hT
    · intro n hn; simpa [dd, Nat.one_le_iff_ne_zero.mp hn] using hvle n
  have hHv : H c v ≤ H c t := by
    unfold H
    rw [hmv]
    refine (posterm_summable hc hv0 hvs (by linarith)).tsum_le_tsum (fun n => ?_)
      (posterm_summable hc ht0 hts hTpos.le)
    have han := a_nonneg hc n
    by_cases h : n = j
    · subst h; rw [hvj, max_eq_right (by nlinarith)]; exact le_max_right _ _
    · rw [hvn n h]; exact max_le_max (by nlinarith) le_rfl
  refine ⟨v, hvpc, ?_⟩
  unfold D
  rw [hmv, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-! ### Cor 5.2 items 3–5 -/

lemma isOptimalPC_D {c Tmax M : ℝ} (hc : ValidC c) {t : ℕ → ℝ} (h : IsOptimalPC c Tmax M t) :
    ∀ s, FeasiblePC c Tmax M s → D c t ≤ D c s := by
  intro s hs
  have := h.2 s hs
  rwa [lemma_4_4_item1_proof hc h.1.1.1 h.1.1.2.1, lemma_4_4_item1_proof hc hs.1.1 hs.1.2.1]
    at this

lemma exists_optimalPC {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 ≤ M) (hT : S c ≤ Tmax) :
    ∃ t, IsOptimalPC c Tmax M t ∧ dTV c t = betaPC c Tmax M := by
  obtain ⟨t, htpc, htmin⟩ := pc_exists_min hc hM hT
  have hopt : IsOptimalPC c Tmax M t := by
    refine ⟨htpc, fun s hs => ?_⟩
    rw [lemma_4_4_item1_proof hc htpc.1.1 htpc.1.2.1, lemma_4_4_item1_proof hc hs.1.1 hs.1.2.1]
    exact htmin s hs
  refine ⟨t, hopt, ?_⟩
  unfold betaPC
  exact ((show IsLeast (dTV c '' {s | FeasiblePC c Tmax M s}) (dTV c t) from
    ⟨⟨t, htpc, rfl⟩, by rintro _ ⟨s, hs, rfl⟩; exact hopt.2 s hs⟩).csInf_eq).symm

theorem cor_5_2_items345_proof {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 ≤ M) (hT : S c ≤ Tmax)
    {NM : ℕ} (hNM1 : 1 ≤ NM) (hNM : ∀ k, NM ≤ k → d c k < tauM c M * a c k) :
    (∀ t, IsOptimalPC c Tmax M t → ∀ k, NM ≤ k → t k = d c k) ∧
    (∀ N, NM ≤ N → betaN c Tmax M N = betaPC c Tmax M) ∧
    (∀ N, NM ≤ N → ∀ t, FeasiblePCN c Tmax M N t →
      dTV c t = (∑ k ∈ Finset.Ico 1 N, max (t k - mass t * a c k) 0) / (1 + mass t)) := by
  have item3 : ∀ t, IsOptimalPC c Tmax M t → ∀ k, NM ≤ k → t k = d c k := by
    intro t hopt k hk
    have hk1 : 1 ≤ k := le_trans hNM1 hk
    refine le_antisymm (hopt.1.2 k hk1) ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨⟨ht0, hs, h0, -, -, hE⟩, -⟩ := hopt.1
    have htau := (cor_5_2_item1_proof hc hM).2 t ht0 hs h0 hE
    have hdj : d c k < mass t * a c k :=
      lt_of_lt_of_le (hNM k hk) (mul_le_mul_of_nonneg_right htau (a_nonneg hc k))
    obtain ⟨v, hv, hvD⟩ := pc_raise hc hT hopt.1 (by omega) hlt hdj
    have := isOptimalPC_D hc hopt v hv
    linarith
  refine ⟨item3, fun N hN => ?_, fun N hN t ht => ?_⟩
  · obtain ⟨t, hopt, hval⟩ := exists_optimalPC hc hM hT
    have hsub : {s | FeasiblePCN c Tmax M N s} ⊆ {s | FeasiblePC c Tmax M s} :=
      fun s hs => hs.1
    have hne : (dTV c '' {s | FeasiblePCN c Tmax M N s}).Nonempty :=
      ⟨_, dd c, dd_feasiblePCN hc hM hT (le_trans hNM1 hN), rfl⟩
    apply le_antisymm
    · rw [← hval]
      exact csInf_le (dTV_bddBelow c _)
        ⟨t, ⟨hopt.1, fun k hk => item3 t hopt k (le_trans hN hk)⟩, rfl⟩
    · exact csInf_le_csInf (dTV_bddBelow c _) hne (image_mono hsub)
  · obtain ⟨⟨⟨ht0, hs, h0, -, -, hE⟩, hd⟩, htail⟩ := ht
    have htau := (cor_5_2_item1_proof hc hM).2 t ht0 hs h0 hE
    rw [lemma_4_4_item1_proof hc ht0 hs]
    unfold D H
    congr 1
    have ha0 : a c 0 = 0 := by simp [a, mP]
    rw [tsum_eq_sum (s := Finset.range N) (fun k hk => ?_),
      Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), h0, ha0]
    · simp
    · rw [Finset.mem_range, not_lt] at hk
      have hk1 : 1 ≤ k := le_trans hNM1 (le_trans hN hk)
      have : t k < mass t * a c k := by
        rw [htail k hk]
        exact lt_of_lt_of_le (hNM k (le_trans hN hk))
          (mul_le_mul_of_nonneg_right htau (a_nonneg hc k))
      exact max_eq_right (by linarith)

/-! ### Prop 5.1 item 5 -/

theorem prop_5_1_item5_proof {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 ≤ M) (hT : S c ≤ Tmax) :
    (∃ t, IsOptimalPC c Tmax M t ∧ dTV c t = betaPC c Tmax M) ∧
    (∀ N, 2 ≤ N → betaN c Tmax M (N + 1) ≤ betaN c Tmax M N) ∧
    Tendsto (betaN c Tmax M) atTop (𝓝 (betaPC c Tmax M)) ∧
    alphaMix c Tmax M ≤ betaPC c Tmax M := by
  refine ⟨exists_optimalPC hc hM hT, fun N hN => ?_, ?_, ?_⟩
  · unfold betaN
    refine csInf_le_csInf (dTV_bddBelow c _)
      ⟨_, dd c, dd_feasiblePCN hc hM hT (by omega), rfl⟩ (image_mono ?_)
    intro s hs
    exact ⟨hs.1, fun k hk => hs.2 k (by omega)⟩
  · obtain ⟨NM0, hNM0⟩ := cor_5_2_item2_proof (Tmax := Tmax) hc hM
    have h345 := cor_5_2_items345_proof hc hM hT (NM := max NM0 1) (le_max_right _ _)
      (fun k hk => hNM0 k (le_trans (le_max_left _ _) hk))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (max NM0 1)] with N hN
    exact (h345.2.1 N hN).symm
  · unfold alphaMix betaPC
    exact csInf_le_csInf (dTV_bddBelow c _) ⟨_, dd c, dd_feasiblePC hc hM hT, rfl⟩
      (image_mono (fun s hs => hs.1))

end Picard
