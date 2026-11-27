import PicardMath.H0.Perturbation
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-! L1′ (exact existence criterion) for the general diagonal model `Picard.H0.Model`.

  (∃ optimizer) ↔ M² < 𝒩(0) = 1 + Σ_{k≥1} u_k²     (given 1 ≤ M, S ≤ Tmax).

Existence: port of `Picard.thm_5_6_item1_proof` (Thm56.lean). The only
baseline-specific step there, `mass_pos_of_energy_lt_top`, is replaced by
`mass_pos_of_energy_lt_energy_zero`, which uses M² < 𝒩(0).
Non-existence: the allocations ε·dd with a fixed small ε (no limits). -/
open scoped BigOperators ENNReal
open Filter Topology Set
noncomputable section
namespace Picard.H0.Model
variable (P : Model)

/-! ### The zero allocation -/

lemma hfun_zero (k : ℕ) : P.hfun k 0 = P.u k ^ 2 := by
  have hp := P.p_pos k
  unfold hfun d
  rw [zero_sub, add_zero, neg_div, neg_sq, mul_div_cancel_left₀ _ hp.ne']

lemma energy_zero : P.energy 0 = ∑' k, ENNReal.ofReal (P.u k ^ 2) := by
  unfold energy
  simp only [Pi.zero_apply, P.hfun_zero]

/-- Under the divergence assumption of (H₀) the zero allocation has infinite energy. -/
lemma energy_zero_eq_top_of_divergent (hdiv : ¬ Summable (fun k => P.u (k+1) ^ 2)) :
    P.energy 0 = ⊤ := by
  by_contra hne
  have hlt : P.energy 0 < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨hs, -⟩ := P.energy_real hlt
  simp only [Pi.zero_apply, P.hfun_zero] at hs
  exact hdiv ((summable_nat_add_iff 1).mpr hs)

/-- A nonnegative summable allocation with energy below that of `0` has positive mass. -/
lemma mass_pos_of_energy_lt_energy_zero {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k)
    (hs : Summable t) (hE : P.energy t < P.energy 0) : 0 < mass t := by
  rcases (mass_nonneg ht).lt_or_eq with h | h
  · exact h
  · exfalso
    have hz : HasSum t 0 := by
      have := hs.hasSum; unfold mass at h; rwa [← h] at this
    have ht0 : t = 0 := (hasSum_zero_iff_of_nonneg ht).mp hz
    rw [ht0] at hE
    exact lt_irrefl _ hE

/-! ### Existence (port of Thm 5.6 item 1) -/

lemma D_nonneg {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) : 0 ≤ P.D t :=
  div_nonneg (P.H_nonneg t) (by linarith [mass_nonneg ht])

lemma sum_a_le_half : (∑' k, P.a k) ≤ 1 / 2 := by
  rw [P.sum_a]; linarith [P.piMinus_gt_half]

/-- `H(t) ≥ (T − T·Σa) + Σ_{n<N} ((z_n)_+ − z_n)` with `z_n = t_n − T a_n`. -/
lemma H_ge_partial {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hs : Summable t) (N : ℕ) :
    mass t - mass t * (1 - P.piMinus)
      + ∑ n ∈ Finset.range N, (max (t n - mass t * P.a n) 0 - (t n - mass t * P.a n))
      ≤ P.H t := by
  set T := mass t
  have sa := P.a_summable
  have sz : Summable (fun n => t n - T * P.a n) := hs.sub (sa.mul_left T)
  have sp := P.posterm_summable ht hs (mass_nonneg ht)
  have sw : Summable (fun n => max (t n - T * P.a n) 0 - (t n - T * P.a n)) := sp.sub sz
  have hw0 : ∀ n, 0 ≤ max (t n - T * P.a n) 0 - (t n - T * P.a n) :=
    fun n => by linarith [le_max_left (t n - T * P.a n) 0]
  have hz : ∑' n, (t n - T * P.a n) = T - T * (1 - P.piMinus) := by
    rw [hs.tsum_sub (sa.mul_left T), tsum_mul_left, P.sum_a]; rfl
  have hsplit : P.H t = ∑' n, (t n - T * P.a n)
      + ∑' n, (max (t n - T * P.a n) 0 - (t n - T * P.a n)) := by
    unfold H; rw [← sz.tsum_add sw]; congr 1; ext n; ring
  have hfin := sw.sum_le_tsum (Finset.range N) (fun n _ => hw0 n)
  rw [hsplit, hz]; linarith

theorem exists_optimal {Tmax M : ℝ} (hM : 1 ≤ M) (hT : P.S ≤ Tmax)
    (hE : ENNReal.ofReal (M ^ 2) < P.energy 0) :
    ∃ t, P.IsOptimal Tmax M t := by
  set Fs := {t | P.Feasible Tmax M t}
  have hbdd : BddBelow (P.D '' Fs) := ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact P.D_nonneg hs.1⟩
  have ht0F : P.Feasible Tmax M P.dd := P.dd_feasible hM hT
  -- Step 1: minimizing sequence and extraction
  obtain ⟨u, -, hu_lim, hu_mem⟩ := exists_seq_tendsto_sInf (S := P.D '' Fs)
    ⟨_, ⟨P.dd, ht0F, rfl⟩⟩ hbdd
  choose tk htkF htku using hu_mem
  set α := sInf (P.D '' Fs) with hα
  have hTmax0 : 0 ≤ Tmax := le_trans (mass_nonneg ht0F.1) ht0F.2.2.2.2.1
  set K : Set ((ℕ → ℝ) × ℝ) := (Set.pi univ fun _ => Icc 0 Tmax) ×ˢ Icc 0 Tmax
  have hK : IsCompact K := (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc
  have hmemK : ∀ k, (tk k, mass (tk k)) ∈ K := by
    intro k
    obtain ⟨h0, hs, -, -, hT', -⟩ := htkF k
    exact ⟨fun n _ => ⟨h0 n, le_trans (coord_le_mass h0 hs n) hT'⟩, mass_nonneg h0, hT'⟩
  obtain ⟨⟨ts, L⟩, hmem, φ, hφ, hlim⟩ := hK.tendsto_subseq hmemK
  have hcoord : ∀ n, Tendsto (fun k => tk (φ k) n) atTop (𝓝 (ts n)) := fun n =>
    ((continuous_apply n).tendsto ts).comp ((continuous_fst.tendsto _).comp hlim)
  have hmassL : Tendsto (fun k => mass (tk (φ k))) atTop (𝓝 L) :=
    (continuous_snd.tendsto _).comp hlim
  have hL0 : 0 ≤ L := hmem.2.1
  have hLT : L ≤ Tmax := hmem.2.2
  have hDlim : Tendsto (fun k => P.D (tk (φ k))) atTop (𝓝 α) := by
    simp only [htku]; exact hu_lim.comp hφ.tendsto_atTop
  -- Step 2: the limit is feasible
  have hts0 : ∀ n, 0 ≤ ts n := fun n => (hmem.1 n (mem_univ n)).1
  have hpart : ∀ N, ∑ n ∈ Finset.range N, ts n ≤ L := by
    intro N
    have hlimN : Tendsto (fun k => ∑ n ∈ Finset.range N, tk (φ k) n) atTop
        (𝓝 (∑ n ∈ Finset.range N, ts n)) := tendsto_finsetSum _ (fun n _ => hcoord n)
    refine le_of_tendsto_of_tendsto' hlimN hmassL (fun k => ?_)
    exact (htkF (φ k)).2.1.sum_le_tsum _ (fun n _ => (htkF (φ k)).1 n)
  have htss : Summable ts := summable_of_sum_range_le hts0 hpart
  have hmass_le : mass ts ≤ L := Real.tsum_le_of_sum_range_le hts0 hpart
  have hts_zero : ts 0 = 0 :=
    tendsto_nhds_unique (hcoord 0) (by simp only [(htkF _).2.2.1]; exact tendsto_const_nhds)
  have henergy : P.energy ts ≤ ENNReal.ofReal (M ^ 2) := by
    unfold energy
    refine ENNReal.tsum_le_of_sum_range_le (fun N => ?_)
    have hcont : ∀ n, Tendsto (fun k => ENNReal.ofReal (P.hfun n (tk (φ k) n))) atTop
        (𝓝 (ENNReal.ofReal (P.hfun n (ts n)))) := fun n =>
      (ENNReal.continuous_ofReal.tendsto _).comp
        ((P.continuousAt_hfun n (hts0 n)).tendsto.comp (hcoord n))
    refine le_of_tendsto' (tendsto_finsetSum _ (fun n _ => hcont n)) (fun k => ?_)
    exact le_trans (ENNReal.sum_le_tsum _) (htkF (φ k)).2.2.2.2.2
  have hTs : 0 < mass ts :=
    P.mass_pos_of_energy_lt_energy_zero hts0 htss (lt_of_le_of_lt henergy hE)
  have hfeas : P.Feasible Tmax M ts :=
    ⟨hts0, htss, hts_zero, hTs, le_trans hmass_le hLT, henergy⟩
  -- Step 3: α (1 + L) ≥ H_L(t*) + (L − T*)
  set T := mass ts with hTdef
  set s := L - T with hsdef
  have hs0 : 0 ≤ s := by linarith
  have sa := P.a_summable
  have hHk : Tendsto (fun k => P.H (tk (φ k))) atTop (𝓝 (α * (1 + L))) := by
    have h := hDlim.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hmassL)
    refine h.congr' (Eventually.of_forall fun k => ?_)
    have : 0 < 1 + mass (tk (φ k)) := by linarith [mass_nonneg (htkF (φ k)).1]
    simp only [D]; field_simp
  set zs : ℕ → ℝ := fun n => ts n - L * P.a n
  have szs : Summable zs := htss.sub (sa.mul_left L)
  have spL : Summable (fun n => max (zs n) 0) :=
    Summable.of_nonneg_of_le (fun n => le_max_right _ _)
      (fun n => max_le (by simp only [zs]; nlinarith [P.a_nonneg n]) (hts0 n)) htss
  set HL := ∑' n, max (zs n) 0
  have hGN : ∀ N, L - L * (1 - P.piMinus) + ∑ n ∈ Finset.range N, (max (zs n) 0 - zs n)
      ≤ α * (1 + L) := by
    intro N
    have hlimG : Tendsto (fun k => mass (tk (φ k)) - mass (tk (φ k)) * (1 - P.piMinus)
        + ∑ n ∈ Finset.range N, (max (tk (φ k) n - mass (tk (φ k)) * P.a n) 0
            - (tk (φ k) n - mass (tk (φ k)) * P.a n))) atTop
        (𝓝 (L - L * (1 - P.piMinus) + ∑ n ∈ Finset.range N, (max (zs n) 0 - zs n))) := by
      refine (hmassL.sub (hmassL.mul tendsto_const_nhds)).add
        (tendsto_finsetSum _ (fun n _ => ?_))
      have hzn : Tendsto (fun k => tk (φ k) n - mass (tk (φ k)) * P.a n) atTop
          (𝓝 (zs n)) := (hcoord n).sub (hmassL.mul tendsto_const_nhds)
      exact (hzn.max tendsto_const_nhds).sub hzn
    exact le_of_tendsto_of_tendsto' hlimG hHk
      (fun k => P.H_ge_partial (htkF (φ k)).1 (htkF (φ k)).2.1 N)
  have hw : Summable (fun n => max (zs n) 0 - zs n) := spL.sub szs
  have hsum_w : ∑' n, (max (zs n) 0 - zs n) = HL - (T - L * (1 - P.piMinus)) := by
    rw [spL.tsum_sub szs, htss.tsum_sub (sa.mul_left L), tsum_mul_left, P.sum_a]; rfl
  have hstep3 : HL + (L - T) ≤ α * (1 + L) := by
    have hlimN := hw.hasSum.tendsto_sum_nat
    have := le_of_tendsto' (tendsto_const_nhds.add hlimN) hGN
    rw [hsum_w] at this; linarith
  -- Step 4: non-escape
  set AI := ∑' n, (if ts n > T * P.a n then P.a n else 0) with hAI
  have sAI : Summable (fun n => if ts n > T * P.a n then P.a n else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> simp [P.a_nonneg n])
      (fun n => by split_ifs <;> simp [P.a_nonneg n]) sa
  have hAI1 : AI ≤ 1 / 2 := by
    have : AI ≤ ∑' n, P.a n :=
      sAI.tsum_le_tsum (fun n => by split_ifs <;> simp [P.a_nonneg n]) sa
    linarith [P.sum_a_le_half]
  have hAI0 : 0 ≤ AI := tsum_nonneg (fun n => by split_ifs <;> simp [P.a_nonneg n])
  have spT := P.posterm_summable hts0 htss hTs.le
  have hHT : P.H ts ≤ T - T * AI := by
    have h := spT.tsum_le_tsum
      (g := fun n => ts n - T * (if ts n > T * P.a n then P.a n else 0))
      (fun n => by
        split_ifs with h
        · rw [max_eq_left (by linarith)]
        · rw [max_eq_right (by push Not at h; linarith)]
          simp; exact hts0 n)
      (htss.sub (sAI.mul_left T))
    rw [htss.tsum_sub (sAI.mul_left T), tsum_mul_left] at h
    exact h
  have hHL : P.H ts - s * AI ≤ HL := by
    have h := (spT.sub (sAI.mul_left s)).tsum_le_tsum (g := fun n => max (zs n) 0)
      (fun n => by
        have han := P.a_nonneg n
        simp only [zs]
        split_ifs with h
        · rw [max_eq_left (by linarith)]
          exact le_trans (by rw [hsdef]; nlinarith) (le_max_left _ _)
        · rw [max_eq_right (by push Not at h; linarith)]
          simp)
      spL
    rw [spT.tsum_sub (sAI.mul_left s), tsum_mul_left] at h
    unfold H; exact h
  have hDle : P.D ts ≤ α := by
    unfold D
    rw [div_le_iff₀ (by linarith)]
    by_contra hcon
    push Not at hcon
    have hHn := P.H_nonneg ts
    have hα1 : α < 1 - AI := by
      by_contra h2; push Not at h2
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hα1.le hs0
    nlinarith
  refine ⟨ts, hfeas, fun r hr => ?_⟩
  have : α ≤ P.D r := csInf_le hbdd ⟨r, hr, rfl⟩
  linarith

/-! ### Non-existence when 𝒩(0) ≤ M² -/

lemma dd_le_d (k : ℕ) : P.dd k ≤ P.d k := by
  unfold dd; split_ifs
  · exact (P.d_pos k).le
  · exact le_rfl

/-- On `[0, d_k]` the energy term is at most its value at `0`. -/
lemma hfun_le_hfun_zero (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hxd : x ≤ P.d k) :
    P.hfun k x ≤ P.hfun k 0 := by
  have hp := P.p_pos k
  have hd := P.d_pos k
  have e1 : P.hfun k x = ((P.d k - x) / (P.p k + x)) ^ 2 := by
    unfold hfun; rw [← neg_sq]; congr 1; ring
  have e0 : P.hfun k 0 = (P.d k / P.p k) ^ 2 := by unfold hfun; ring
  rw [e1, e0]
  have h1 : 0 ≤ (P.d k - x) / (P.p k + x) := div_nonneg (by linarith) (by linarith)
  have h2 : (P.d k - x) / (P.p k + x) ≤ P.d k / P.p k := by
    rw [div_le_div_iff₀ (by linarith) hp]; nlinarith
  exact pow_le_pow_left₀ h1 h2 2

lemma smul_dd_feasible {Tmax M ε : ℝ} (hT : P.S ≤ Tmax) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hE : P.energy 0 ≤ ENNReal.ofReal (M ^ 2)) :
    P.Feasible Tmax M (fun k => ε * P.dd k) := by
  have hm : mass (fun k => ε * P.dd k) = ε * P.S := by unfold mass S mass; rw [tsum_mul_left]
  refine ⟨fun k => mul_nonneg hε0.le (P.dd_nonneg k), P.dd_summable.mul_left ε,
    by simp [dd], ?_, ?_, ?_⟩
  · rw [hm]; exact mul_pos hε0 P.S_pos
  · rw [hm]; nlinarith [P.S_pos]
  · calc P.energy (fun k => ε * P.dd k) ≤ P.energy 0 := by
          unfold energy
          refine ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal ?_
          simp only [Pi.zero_apply]
          exact P.hfun_le_hfun_zero k (mul_nonneg hε0.le (P.dd_nonneg k))
            (le_trans (by nlinarith [P.dd_nonneg k]) (P.dd_le_d k))
      _ ≤ _ := hE

theorem not_exists_optimal {Tmax M : ℝ} (hT : P.S ≤ Tmax)
    (hE : P.energy 0 ≤ ENNReal.ofReal (M ^ 2)) :
    ¬ ∃ t, P.IsOptimal Tmax M t := by
  rintro ⟨t, ⟨ht, hs, -, hTpos, -, -⟩, hmin⟩
  set T := mass t
  have hS := P.S_pos
  have hpi := P.piMinus_pos
  set c := P.piMinus * T / (1 + T) with hc
  have hc0 : 0 < c := div_pos (mul_pos hpi hTpos) (by linarith)
  have hcD : c ≤ P.D t := by
    unfold D; rw [hc]
    exact div_le_div_of_nonneg_right (by linarith [P.H_ge ht hs]) (by linarith)
  set ε := min (1/2) (c / (2 * P.S)) with hεdef
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hc0 (by linarith))
  have hε1 : ε ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hεS : ε * P.S ≤ c / 2 := by
    have := min_le_right (1/2 : ℝ) (c / (2 * P.S))
    calc ε * P.S ≤ c / (2 * P.S) * P.S := by nlinarith
      _ = c / 2 := by field_simp
  have hF := P.smul_dd_feasible hT hε0 hε1 hE
  have hle := hmin _ hF
  have hm : mass (fun k => ε * P.dd k) = ε * P.S := by unfold mass S mass; rw [tsum_mul_left]
  have hD : P.D (fun k => ε * P.dd k) ≤ ε * P.S := by
    unfold D
    have hH := P.H_le_mass hF.1 hF.2.1
    rw [hm] at hH ⊢
    rw [div_le_iff₀ (by nlinarith)]; nlinarith [sq_nonneg (ε * P.S)]
  linarith

/-! ### L1′ -/

/-- **L1′.** An optimizer exists iff `M² < 𝒩(0) = 1 + Σ u_k²`. The boundary case
`𝒩(0) = M²` has no optimizer. -/
theorem exists_optimal_iff {Tmax M : ℝ} (hM : 1 ≤ M) (hT : P.S ≤ Tmax) :
    (∃ t, P.IsOptimal Tmax M t) ↔ ENNReal.ofReal (M ^ 2) < P.energy 0 := by
  constructor
  · intro h
    by_contra hn
    exact P.not_exists_optimal hT (not_lt.mp hn) h
  · exact P.exists_optimal hM hT

/-- Under the divergence assumption of (H₀), an optimizer exists for every `M ≥ 1`. -/
theorem exists_optimal_of_divergent {Tmax M : ℝ} (hM : 1 ≤ M) (hT : P.S ≤ Tmax)
    (hdiv : ¬ Summable (fun k => P.u (k+1) ^ 2)) :
    ∃ t, P.IsOptimal Tmax M t :=
  P.exists_optimal hM hT (by
    rw [P.energy_zero_eq_top_of_divergent hdiv]; exact ENNReal.ofReal_lt_top)

end Picard.H0.Model
