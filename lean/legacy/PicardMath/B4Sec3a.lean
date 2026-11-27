/-
  PicardMath/B4Sec3a.lean — Batch 4 (Section 3 in diagonal model): Prop 3.1 items 1-4.
  Only standard axioms: [propext, Classical.choice, Quot.sound]. 0 sorryAx.
-/
import PicardMath.BasicB4
import PicardMath.B2Sec5a
import PicardMath.B2Sec4

open scoped BigOperators ENNReal Topology
open Filter Set

noncomputable section

namespace Picard

lemma Pj_true (c : ℝ) (k : ℕ) : Pj c k true = a c k := rfl
lemma Pj_false (c : ℝ) (k : ℕ) : Pj c k false = b c k := rfl

lemma Qj_true (c : ℝ) (t : ℕ → ℝ) (k : ℕ) :
    Qj c t k true = (a c k + t k) / (1 + mass t) := rfl

lemma Qj_false (c : ℝ) (t : ℕ → ℝ) (k : ℕ) :
    Qj c t k false = b c k / (1 + mass t) := by
  change (b c k + 0) / (1 + mass t) = b c k / (1 + mass t)
  rw [add_zero]

lemma lawX_lawP (c : ℝ) (k : ℕ) : lawX (lawP c) k = p k := by
  change Pj c k true + Pj c k false = p k
  rw [Pj_true, Pj_false]
  unfold a b
  ring

lemma lawMu_lawP (c : ℝ) (k : ℕ) : lawMu (lawP c) k = p k * mP c k := by
  change Pj c k true - Pj c k false = p k * mP c k
  rw [Pj_true, Pj_false]
  unfold a b
  ring

lemma fReg_lawP (c lam : ℝ) (k : ℕ) :
    fReg (lawP c) lam k = (p k * mP c k) / (p k + lam) := by
  unfold fReg
  rw [lawMu_lawP, lawX_lawP]

lemma not_summable_mP_sq {c : ℝ} (hc : ValidC c) : ¬ Summable (fun k => mP c k ^ 2) := by
  intro hsum
  have hmQ0 : (fun k => mQ c (fun _ => 0) k ^ 2) = fun k => mP c k ^ 2 := by
    funext k
    simp [mQ, mul_div_cancel_left₀ _ (p_pos k).ne']
  have := energy_zero_eq_top hc
  rw [energy_eq_ofReal (by rw [hmQ0]; exact hsum)] at this
  exact ENNReal.ofReal_ne_top this

lemma not_picardSolv_lawP {c : ℝ} (hc : ValidC c) : ¬ PicardSolv (lawP c) := by
  intro ⟨f, hf2, hf_eq⟩
  have hf_mP : ∀ k, f k = mP c k := by
    intro k
    have h1 := hf_eq k
    rw [lawX_lawP, lawMu_lawP] at h1
    have hp : p k ≠ 0 := (p_pos k).ne'
    exact mul_left_cancel₀ hp h1
  have hnorm : ∀ x : ℝ, ‖x‖ ^ ((2 : ℝ≥0∞).toReal) = x ^ 2 := by
    intro x
    rw [show ((2 : ℝ≥0∞).toReal) = (2 : ℝ) by norm_num, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hsum : Summable (fun k => mP c k ^ 2) := by
    have hf_sum : Summable (fun k => f k ^ 2) := by
      have := (memℓp_gen_iff (p := 2) (by norm_num)).mp hf2
      simpa only [hnorm] using this
    have : (fun k => mP c k ^ 2) = fun k => f k ^ 2 := by
      funext k; rw [hf_mP k]
    rw [this]
    exact hf_sum
  exact not_summable_mP_sq hc hsum

lemma fReg_sq_summable {c : ℝ} (hc : ValidC c) {lam : ℝ} (hlam : 0 < lam) :
    Summable (fun k => fReg (lawP c) lam k ^ 2) := by
  have hp_sq : Summable (fun k => (p k) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_) p_summable
    have hpk : p k ≤ 1 := by
      unfold p
      exact pow_le_one₀ (by norm_num) (by norm_num)
    calc (p k) ^ 2 ≤ p k * 1 := by nlinarith [p_pos k]
      _ = p k := mul_one (p k)
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_)
    (hp_sq.mul_left (1 / lam ^ 2))
  rw [fReg_lawP]
  have hpk : 0 < p k := p_pos k
  have hden : lam ≤ p k + lam := by linarith
  have hden_pos : 0 < p k + lam := by linarith
  have hfrac : 1 / (p k + lam) ≤ 1 / lam := one_div_le_one_div_of_le hlam hden
  have hmP_le : |mP c k| ≤ 1 := by
    have ⟨h1, h2⟩ := mP_bounds hc k
    rw [abs_le]
    exact ⟨h1, by linarith⟩
  have hnum : |p k * mP c k| ≤ p k := by
    rw [abs_mul, abs_of_pos hpk]
    exact mul_le_of_le_one_right hpk.le hmP_le
  have habs : |(p k * mP c k) / (p k + lam)| ≤ (1 / lam) * p k := by
    rw [abs_div, abs_of_pos hden_pos]
    calc |p k * mP c k| / (p k + lam) ≤ p k / (p k + lam) :=
        div_le_div_of_nonneg_right hnum hden_pos.le
      _ = (1 / (p k + lam)) * p k := by ring
      _ ≤ (1 / lam) * p k := mul_le_mul_of_nonneg_right hfrac hpk.le
  calc ((p k * mP c k) / (p k + lam)) ^ 2 = |(p k * mP c k) / (p k + lam)| ^ 2 := (sq_abs _).symm
    _ ≤ ((1 / lam) * p k) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = 1 / lam ^ 2 * p k ^ 2 := by ring

theorem prop_3_1_item1_proof {c : ℝ} (hc : ValidC c) :
    ¬ Summable (fun k => mP c k ^ 2) ∧ ¬ PicardSolv (lawP c) ∧
    Tendsto (fun lam : ℝ => ∑' k, fReg (lawP c) lam k ^ 2) (𝓝[>] 0) atTop := by
  refine ⟨not_summable_mP_sq hc, not_picardSolv_lawP hc, ?_⟩
  rw [tendsto_atTop]
  intro B
  have htend := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun k => sq_nonneg (mP c k))).mp (not_summable_mP_sq hc)
  obtain ⟨n, hn⟩ := eventually_atTop.mp (htend.eventually_gt_atTop (B + 1))
  have hlim : Tendsto (fun lam => ∑ k ∈ Finset.range n, ((p k * mP c k) / (p k + lam)) ^ 2)
      (𝓝[>] 0) (𝓝 (∑ k ∈ Finset.range n, mP c k ^ 2)) := by
    have hterm : ∀ k ∈ Finset.range n,
        Tendsto (fun lam => ((p k * mP c k) / (p k + lam)) ^ 2) (𝓝[>] 0) (𝓝 (mP c k ^ 2)) := by
      intro k _
      have hp : p k ≠ 0 := (p_pos k).ne'
      have h1 : Tendsto (fun lam => (p k * mP c k) / (p k + lam)) (𝓝[>] (0 : ℝ))
          (𝓝 ((p k * mP c k) / p k)) := by
        have hden : Tendsto (fun lam => p k + lam) (𝓝[>] (0 : ℝ)) (𝓝 (p k + 0)) :=
          tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
        rw [add_zero] at hden
        exact tendsto_const_nhds.div hden hp
      rw [mul_div_cancel_left₀ _ hp] at h1
      exact h1.pow 2
    exact tendsto_finsetSum (Finset.range n) hterm
  have hgt : B < ∑ k ∈ Finset.range n, mP c k ^ 2 := by
    have := hn n le_rfl
    linarith
  have hevt : ∀ᶠ lam in 𝓝[>] (0 : ℝ), B ≤ ∑ k ∈ Finset.range n, ((p k * mP c k) / (p k + lam)) ^ 2 := by
    filter_upwards [hlim.eventually (eventually_ge_nhds hgt)] with lam hlam
    exact hlam
  filter_upwards [hevt, self_mem_nhdsWithin] with lam hF_ge hlam_gt
  have hlam_pos : 0 < lam := hlam_gt
  have hF_eq : (∑ k ∈ Finset.range n, ((p k * mP c k) / (p k + lam)) ^ 2) =
      ∑ k ∈ Finset.range n, fReg (lawP c) lam k ^ 2 := by
    refine Finset.sum_congr rfl (fun k _ => by rw [fReg_lawP])
  have hsum_ge : (∑ k ∈ Finset.range n, ((p k * mP c k) / (p k + lam)) ^ 2) ≤
      ∑' k, fReg (lawP c) lam k ^ 2 := by
    rw [hF_eq]
    exact (fReg_sq_summable hc hlam_pos).sum_le_tsum (Finset.range n) (fun _ _ => sq_nonneg _)
  exact le_trans hF_ge hsum_ge

/-! ## Prop 3.1 Item 2 -/

lemma summable_d {c : ℝ} (hc : ValidC c) : Summable (d c) :=
  Summable.of_nonneg_of_le (d_nonneg hc) (d_le_p hc) p_summable

lemma summable_d_nat_add {c : ℝ} (hc : ValidC c) (N : ℕ) :
    Summable (fun k => d c (k + N)) :=
  (summable_nat_add_iff N).mpr (summable_d hc)

lemma SN_pos {c : ℝ} (hc : ValidC c) {N : ℕ} (hN : 2 ≤ N) : 0 < SN c N := by
  unfold SN
  have h0 : 0 < d c N := d_pos hc (by omega)
  have hs := summable_d_nat_add hc N
  have hle : d c N ≤ ∑' k, d c (k + N) := by
    have := hs.sum_le_tsum {0} (fun k _ => d_nonneg hc (k + N))
    rwa [Finset.sum_singleton, zero_add] at this
  exact lt_of_lt_of_le h0 hle

lemma d_shift_le_p {c : ℝ} (hc : ValidC c) (N : ℕ) (k : ℕ) :
    d c (k + N) ≤ (1 / 2 : ℝ) ^ N * p k := by
  have hd := d_le_p hc (k + N)
  unfold p at hd ⊢
  have : k + N + 1 = N + (k + 1) := by omega
  rw [this, pow_add] at hd
  exact hd

lemma SN_le_bound {c : ℝ} (hc : ValidC c) (N : ℕ) :
    SN c N ≤ (1 / 2 : ℝ) ^ N := by
  unfold SN
  have hs := summable_d_nat_add hc N
  have hp : Summable (fun k => (1 / 2 : ℝ) ^ N * p k) := p_summable.mul_left _
  have hle := hs.tsum_le_tsum (d_shift_le_p hc N) hp
  rw [tsum_mul_left, tsum_p, mul_one] at hle
  exact hle

lemma tendsto_SN {c : ℝ} (hc : ValidC c) : Tendsto (SN c) atTop (𝓝 0) := by
  have h_bound : ∀ N, 0 ≤ SN c N ∧ SN c N ≤ (1 / 2 : ℝ) ^ N := by
    intro N
    refine ⟨tsum_nonneg (fun k => d_nonneg hc (k + N)), SN_le_bound hc N⟩
  have h_geom : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_geom
    (fun N => (h_bound N).1) (fun N => (h_bound N).2)

lemma summable_tN {c : ℝ} (hc : ValidC c) (N : ℕ) : Summable (tN c N) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (summable_d hc)
  · unfold tN; split_ifs with h
    · exact d_nonneg hc k
    · exact le_rfl
  · unfold tN; split_ifs with h
    · exact le_rfl
    · exact d_nonneg hc k

lemma tsum_tN {c : ℝ} (hc : ValidC c) (N : ℕ) : ∑' k, tN c N k = SN c N := by
  have hs := summable_tN hc N
  have hsplit := Summable.sum_add_tsum_nat_add N hs
  have h0 : (∑ k ∈ Finset.range N, tN c N k) = 0 := by
    refine Finset.sum_eq_zero (fun k hk => ?_)
    rw [Finset.mem_range] at hk
    unfold tN; rw [if_neg (not_le.mpr hk)]
  rw [← hsplit, h0, zero_add]
  unfold SN
  refine tsum_congr (fun k => ?_)
  unfold tN
  rw [if_pos (by omega)]

lemma mass_tN {c : ℝ} (hc : ValidC c) (N : ℕ) : mass (tN c N) = SN c N := by
  unfold mass
  exact tsum_tN hc N

theorem prop_3_1_item2_proof {c : ℝ} (hc : ValidC c) :
    (∀ N, 2 ≤ N → 0 < SN c N) ∧ Tendsto (SN c) atTop (𝓝 0) ∧
    (∀ N, 2 ≤ N → (∀ k, 0 ≤ RN c N k) ∧ HasSum (RN c N) 1) ∧
    (∀ N, 2 ≤ N → 0 < alphaN c N ∧ alphaN c N < 1) ∧ Tendsto (alphaN c) atTop (𝓝 0) ∧
    (∀ N, 2 ≤ N → ∀ k y,
      mixLaw c (alphaN c N, RN c N) k y = Qj c (tN c N) k y) := by
  refine ⟨fun N hN => SN_pos hc hN, tendsto_SN hc, ?_, ?_, ?_, ?_⟩
  · intro N hN
    have hS := SN_pos hc hN
    constructor
    · intro k
      unfold RN tN
      split_ifs with h
      · exact div_nonneg (d_nonneg hc k) hS.le
      · simp
    · unfold RN
      have hs : HasSum (tN c N) (SN c N) := by
        have h := (summable_tN hc N).hasSum
        rwa [tsum_tN hc N] at h
      have := hs.div_const (SN c N)
      rw [div_self hS.ne'] at this
      exact this
  · intro N hN
    have hS := SN_pos hc hN
    unfold alphaN
    have h1 : 0 < SN c N / (1 + SN c N) := div_pos hS (by linarith)
    have h2 : SN c N / (1 + SN c N) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    exact ⟨h1, h2⟩
  · unfold alphaN
    have h_top := tendsto_SN hc
    have h_bot : Tendsto (fun N => 1 + SN c N) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add h_top
    rw [add_zero] at h_bot
    have hdiv := h_top.div h_bot (by norm_num)
    rw [show (0 : ℝ) / 1 = 0 by norm_num] at hdiv
    exact hdiv
  · intro N hN k y
    have hS := SN_pos hc hN
    have hmass : mass (tN c N) = SN c N := mass_tN hc N
    unfold mixLaw Qj RN alphaN
    have h1a : 1 - SN c N / (1 + SN c N) = 1 / (1 + SN c N) := by
      have hne : 1 + SN c N ≠ 0 := by linarith
      calc 1 - SN c N / (1 + SN c N)
          = (1 + SN c N) / (1 + SN c N) - SN c N / (1 + SN c N) := by rw [div_self hne]
        _ = (1 + SN c N - SN c N) / (1 + SN c N) := by rw [div_sub_div_same]
        _ = 1 / (1 + SN c N) := by ring
    have h2a : (SN c N / (1 + SN c N)) * (tN c N k / SN c N) = tN c N k / (1 + SN c N) := by
      calc (SN c N / (1 + SN c N)) * (tN c N k / SN c N)
          = (SN c N * tN c N k) / ((1 + SN c N) * SN c N) := by rw [div_mul_div_comm]
        _ = (tN c N k * SN c N) / ((1 + SN c N) * SN c N) := by rw [mul_comm (SN c N)]
        _ = tN c N k / (1 + SN c N) := mul_div_mul_right (tN c N k) (1 + SN c N) hS.ne'
    rw [hmass]
    rcases y with _ | _
    · simp only [Bool.false_eq_true, ite_false, mul_zero, add_zero]
      rw [h1a]
      ring
    · simp only [ite_true]
      rw [h1a, h2a]
      ring

/-! ## Prop 3.1 Item 3 -/

lemma lawMu_Qj (c : ℝ) (t : ℕ → ℝ) (k : ℕ) :
    lawMu (Qj c t) k = (p k * mP c k + t k) / (1 + mass t) := by
  change Qj c t k true - Qj c t k false = (p k * mP c k + t k) / (1 + mass t)
  rw [Qj_true, Qj_false]
  unfold a b
  ring

lemma lawX_Qj (c : ℝ) (t : ℕ → ℝ) (k : ℕ) :
    lawX (Qj c t) k = (p k + t k) / (1 + mass t) := by
  change Qj c t k true + Qj c t k false = (p k + t k) / (1 + mass t)
  rw [Qj_true, Qj_false]
  unfold a b
  ring

theorem prop_3_1_item3_proof {c : ℝ} (hc : ValidC c) {N : ℕ} (hN : 2 ≤ N) :
    (∀ k, N ≤ k → lawMu (Qj c (tN c N)) k = 0) ∧
    (∀ k, k < N → mQ c (tN c N) k = mP c k) ∧
    (∀ k, mQ c (tN c N) k = if N ≤ k then 0 else mP c k) ∧
    energy c (tN c N) = ENNReal.ofReal (1 + c ^ 2 * ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) + 1)) ∧
    PicardSolv (Qj c (tN c N)) := by
  have hS := SN_pos hc hN
  have hmass : mass (tN c N) = SN c N := mass_tN hc N
  have hmu_zero : ∀ k, N ≤ k → lawMu (Qj c (tN c N)) k = 0 := by
    intro k hk
    rw [lawMu_Qj, hmass]
    have ht : tN c N k = d c k := by unfold tN; rw [if_pos hk]
    rw [ht, p_mul_mP c k]
    ring
  have hmQ_lt : ∀ k, k < N → mQ c (tN c N) k = mP c k := by
    intro k hk
    unfold mQ tN
    rw [if_neg (not_le.mpr hk), add_zero, add_zero,
        mul_div_cancel_left₀ _ (p_pos k).ne']
  have hmQ_all : ∀ k, mQ c (tN c N) k = if N ≤ k then 0 else mP c k := by
    intro k
    by_cases hk : N ≤ k
    · rw [if_pos hk]
      unfold mQ tN
      rw [if_pos hk, p_mul_mP c k]
      have hpk : p k + d c k ≠ 0 := by linarith [p_pos k, d_nonneg hc k]
      simp only [neg_add_cancel, zero_div]
    · rw [if_neg hk, hmQ_lt k (not_le.mp hk)]
  refine ⟨hmu_zero, hmQ_lt, hmQ_all, ?_, ?_⟩
  · unfold energy
    have hmQ_sq : (fun k => ENNReal.ofReal (mQ c (tN c N) k ^ 2)) =
        (fun k => if k < N then ENNReal.ofReal (mP c k ^ 2) else 0) := by
      funext k
      rw [hmQ_all k]
      by_cases hk : N ≤ k
      · rw [if_pos hk, sq, mul_zero, ENNReal.ofReal_zero, if_neg (not_lt.mpr hk)]
      · rw [if_neg hk, if_pos (not_le.mp hk)]
    rw [hmQ_sq]
    have h_tsum : (∑' k, (if k < N then ENNReal.ofReal (mP c k ^ 2) else 0)) =
        ENNReal.ofReal (∑ k ∈ Finset.range N, mP c k ^ 2) := by
      rw [tsum_eq_sum (s := Finset.range N)]
      · have h1 : (∑ b ∈ Finset.range N, if b < N then ENNReal.ofReal (mP c b ^ 2) else 0) =
            ∑ b ∈ Finset.range N, ENNReal.ofReal (mP c b ^ 2) := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          rw [Finset.mem_range] at hk
          rw [if_pos hk]
        rw [h1, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [if_neg hk]
    rw [h_tsum, sum_mP_sq_eq c (by omega : 1 ≤ N)]
  · refine ⟨mQ c (tN c N), ?_, ?_⟩
    · apply memℓp_gen
      have hnorm : ∀ x : ℝ, ‖x‖ ^ ((2 : ℝ≥0∞).toReal) = x ^ 2 := by
        intro x
        rw [show ((2 : ℝ≥0∞).toReal) = (2 : ℝ) by norm_num, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      have h_zero : ∀ k ∉ Finset.range N, ‖mQ c (tN c N) k‖ ^ ((2 : ℝ≥0∞).toReal) = 0 := by
        intro k hk
        rw [Finset.mem_range, not_lt] at hk
        rw [hmQ_all k, if_pos hk, norm_zero, Real.zero_rpow (by norm_num)]
      exact (hasSum_sum_of_ne_finset_zero h_zero).summable
    · intro k
      rw [lawX_Qj, lawMu_Qj, hmass]
      have hpk : p k + tN c N k ≠ 0 := by
        have : 0 ≤ tN c N k := by unfold tN; split_ifs with h <;> [exact d_nonneg hc k; exact le_rfl]
        linarith [p_pos k]
      unfold mQ
      field_simp

/-! ## Prop 3.1 Item 4 -/

lemma piMinus_pos {c : ℝ} (hc : ValidC c) : 0 < piMinus c := by
  have hb0 : (0 : ℝ) < b c 0 := by
    unfold b p mP; norm_num
  have hsum : Summable (b c) := b_summable hc
  have hle : b c 0 ≤ ∑' k, b c k := by
    have := hsum.sum_le_tsum {0} (fun k _ => b_nonneg hc k)
    rwa [Finset.sum_singleton] at this
  exact lt_of_lt_of_le hb0 hle

theorem prop_3_1_item4_proof {c : ℝ} (hc : ValidC c) :
    (∀ N, 2 ≤ N → 0 < dTV c (tN c N) ∧ dTV c (tN c N) ≤ alphaN c N) ∧
    ∀ ε > 0, ∃ N₀, ∀ N, N₀ ≤ N → dTV c (tN c N) < ε := by
  have hTV_pos_le : ∀ N, 2 ≤ N → 0 < dTV c (tN c N) ∧ dTV c (tN c N) ≤ alphaN c N := by
    intro N hN
    have hS := SN_pos hc hN
    have ht0 : ∀ k, 0 ≤ tN c N k := by
      intro k; unfold tN; split_ifs with h <;> [exact d_nonneg hc k; exact le_rfl]
    have hts := summable_tN hc N
    have hmass : mass (tN c N) = SN c N := mass_tN hc N
    have hmass_pos : 0 < mass (tN c N) := by rw [hmass]; exact hS
    have h3 := prop_4_1_item3_proof hc ht0 hts hmass_pos
    have hα_pos : 0 < alphaN c N := (prop_3_1_item2_proof hc).2.2.2.1 N hN |>.1
    have hlb : alphaN c N * piMinus c ≤ dTV c (tN c N) := by
      have this := h3.2.2.1
      rw [hmass] at this
      exact this
    have hpos : 0 < dTV c (tN c N) :=
      lt_of_lt_of_le (mul_pos hα_pos (piMinus_pos hc)) hlb
    have hub : dTV c (tN c N) ≤ alphaN c N := by
      have this := h3.2.2.2.1
      rw [hmass] at this
      exact this
    exact ⟨hpos, hub⟩
  refine ⟨hTV_pos_le, ?_⟩
  intro ε hε
  have htend := (prop_3_1_item2_proof hc).2.2.2.2.1
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (htend.eventually (eventually_lt_nhds hε))
  refine ⟨max 2 N0, fun N hN => ?_⟩
  have h2 : 2 ≤ N := le_of_max_le_left hN
  have hN0_le : N0 ≤ N := le_of_max_le_right hN
  have hTV_le := (hTV_pos_le N h2).2
  have h_alpha := hN0 N hN0_le
  exact lt_of_le_of_lt hTV_le h_alpha

end Picard
