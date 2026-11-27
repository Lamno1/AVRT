/-
  PicardMath/B4Sec3b.lean — Batch 4: Prop 3.1 items 5 and 6.
  Only standard axioms: [propext, Classical.choice, Quot.sound]. 0 sorryAx.
-/
import PicardMath.BasicB4
import PicardMath.B4Sec3a
import PicardMath.B2Sec4
import PicardMath.B2Sec5c

open scoped BigOperators ENNReal Topology
open Filter Set

noncomputable section

namespace Picard

/-! ## Prop 3.1 Item 5 -/

lemma tvd_nonneg (c : ℝ) (q : ℕ → Bool → ℝ) : 0 ≤ tvd c q := by
  unfold tvd
  refine mul_nonneg (by norm_num) (tsum_nonneg (fun k => ?_))
  exact add_nonneg (abs_nonneg _) (abs_nonneg _)

lemma tvd_summable {c : ℝ} (hc : ValidC c) {q : ℕ → Bool → ℝ} (hq : IsLaw q) :
    Summable (fun k => |Pj c k true - q k true| + |Pj c k false - q k false|) := by
  have hp : Summable p := p_summable
  have hq_sum : Summable (fun k => q k true + q k false) := hq.2.summable
  have hbound : Summable (fun k => p k + (q k true + q k false)) := hp.add hq_sum
  refine Summable.of_nonneg_of_le (fun k => add_nonneg (abs_nonneg _) (abs_nonneg _))
    (fun k => ?_) hbound
  have h1 : |Pj c k true - q k true| ≤ Pj c k true + q k true := by
    have hP : 0 ≤ Pj c k true := by rw [Pj_true]; exact a_nonneg hc k
    have hq0 : 0 ≤ q k true := hq.1 k true
    calc |Pj c k true - q k true| = |Pj c k true + -q k true| := by rw [sub_eq_add_neg]
      _ ≤ |Pj c k true| + |-q k true| := abs_add_le _ _
      _ = Pj c k true + q k true := by rw [abs_neg, abs_of_nonneg hP, abs_of_nonneg hq0]
  have h2 : |Pj c k false - q k false| ≤ Pj c k false + q k false := by
    have hP : 0 ≤ Pj c k false := by rw [Pj_false]; exact b_nonneg hc k
    have hq0 : 0 ≤ q k false := hq.1 k false
    calc |Pj c k false - q k false| = |Pj c k false + -q k false| := by rw [sub_eq_add_neg]
      _ ≤ |Pj c k false| + |-q k false| := abs_add_le _ _
      _ = Pj c k false + q k false := by rw [abs_neg, abs_of_nonneg hP, abs_of_nonneg hq0]
  have h3 : Pj c k true + Pj c k false = p k := by
    rw [Pj_true, Pj_false]; unfold a b; ring
  linarith

lemma q_eq_Pj_of_tvd_eq_zero {c : ℝ} (hc : ValidC c) {q : ℕ → Bool → ℝ} (hq : IsLaw q)
    (htvd : tvd c q = 0) : ∀ k y, q k y = Pj c k y := by
  unfold tvd at htvd
  have htsum : (∑' k, (|Pj c k true - q k true| + |Pj c k false - q k false|)) = 0 := by
    linarith
  have hs := tvd_summable hc hq
  have hterm0 : ∀ k, |Pj c k true - q k true| + |Pj c k false - q k false| = 0 := by
    intro k
    have hle := hs.sum_le_tsum {k} (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
    rw [Finset.sum_singleton, htsum] at hle
    have hge : 0 ≤ |Pj c k true - q k true| + |Pj c k false - q k false| :=
      add_nonneg (abs_nonneg _) (abs_nonneg _)
    exact le_antisymm hle hge
  intro k y
  have hk := hterm0 k
  have hpos1 : 0 ≤ |Pj c k true - q k true| := abs_nonneg _
  have hpos2 : 0 ≤ |Pj c k false - q k false| := abs_nonneg _
  rcases y with _ | _
  · have : |Pj c k false - q k false| = 0 := by linarith
    exact (sub_eq_zero.mp (abs_eq_zero.mp this)).symm
  · have : |Pj c k true - q k true| = 0 := by linarith
    exact (sub_eq_zero.mp (abs_eq_zero.mp this)).symm

lemma tN_zero {c : ℝ} {N : ℕ} (hN : 2 ≤ N) : tN c N 0 = 0 := by
  unfold tN
  rw [if_neg (by omega)]

theorem prop_3_1_item5_proof {c Tmax : ℝ} (hc : ValidC c) (hT : 0 < Tmax) :
    sInf (dTV c '' {t | (∀ k, 0 ≤ t k) ∧ Summable t ∧ t 0 = 0 ∧ 0 < mass t ∧
                        mass t ≤ Tmax ∧ PicardSolv (Qj c t)}) = 0 ∧
    (∀ q, IsLaw q → tvd c q = 0 → ¬ PicardSolv q) := by
  refine ⟨?_, ?_⟩
  · set S := dTV c '' {t | (∀ k, 0 ≤ t k) ∧ Summable t ∧ t 0 = 0 ∧ 0 < mass t ∧
                           mass t ≤ Tmax ∧ PicardSolv (Qj c t)}
    have ht0_le : ∀ N, (∀ k, 0 ≤ tN c N k) := fun N k => by
      unfold tN; split_ifs with h <;> [exact d_nonneg hc k; exact le_rfl]
    have h_nonempty : S.Nonempty := by
      obtain ⟨N0, hN0⟩ := eventually_atTop.mp ((tendsto_SN hc).eventually (eventually_le_nhds hT))
      have hN : 2 ≤ max 2 N0 := le_max_left 2 N0
      have hN_le : N0 ≤ max 2 N0 := le_max_right 2 N0
      refine ⟨dTV c (tN c (max 2 N0)), ?_⟩
      refine mem_image_of_mem _ ?_
      simp only [mem_setOf_eq]
      refine ⟨ht0_le _, summable_tN hc _, tN_zero hN, ?_, ?_, (prop_3_1_item3_proof hc hN).2.2.2.2⟩
      · rw [mass_tN hc]; exact SN_pos hc hN
      · rw [mass_tN hc]; exact hN0 (max 2 N0) hN_le
    have h_bddBelow : BddBelow S := by
      refine ⟨0, fun x hx => ?_⟩
      obtain ⟨t, ht, rfl⟩ := hx
      exact dTV_nonneg c t
    have h_ge : 0 ≤ sInf S := le_csInf h_nonempty (fun x ⟨t, ht, heq⟩ => by
      rw [← heq]; exact dTV_nonneg c t)
    have h_le : ∀ ε > 0, sInf S ≤ ε := by
      intro ε hε
      obtain ⟨N_T, hN_T⟩ := eventually_atTop.mp ((tendsto_SN hc).eventually (eventually_le_nhds hT))
      obtain ⟨N_ε, hN_ε⟩ := (prop_3_1_item4_proof hc).2 ε hε
      set N := max (max 2 N_T) N_ε
      have h2 : 2 ≤ N := le_trans (le_max_left 2 N_T) (le_max_left _ _)
      have hNT_le : N_T ≤ N := le_trans (le_max_right 2 N_T) (le_max_left _ _)
      have hNε_le : N_ε ≤ N := le_max_right _ _
      have h_mem : dTV c (tN c N) ∈ S := by
        refine mem_image_of_mem _ ?_
        simp only [mem_setOf_eq]
        refine ⟨ht0_le _, summable_tN hc _, tN_zero h2, ?_, ?_, (prop_3_1_item3_proof hc h2).2.2.2.2⟩
        · rw [mass_tN hc]; exact SN_pos hc h2
        · rw [mass_tN hc]; exact hN_T N hNT_le
      have h_lt := hN_ε N hNε_le
      have := csInf_le h_bddBelow h_mem
      exact le_trans this h_lt.le
    have h_le_zero : sInf S ≤ 0 := le_of_forall_pos_le_add (fun ε hε => by
      have := h_le ε hε
      linarith)
    exact le_antisymm h_le_zero h_ge
  · intro q hq htvd hsolv
    have heq := q_eq_Pj_of_tvd_eq_zero hc hq htvd
    have hlaw : lawP c = q := by
      funext k y
      unfold lawP
      exact (heq k y).symm
    have hP_solv : PicardSolv (lawP c) := by
      rwa [hlaw]
    exact (prop_3_1_item1_proof hc).2.1 hP_solv

/-! ## Prop 3.1 Item 6 -/

lemma a_div_p_eq (c : ℝ) (k : ℕ) : a c k / p k = (1 + mP c k) / 2 := by
  unfold a
  have hp : p k ≠ 0 := (p_pos k).ne'
  field_simp

lemma mP_neg_all {c : ℝ} (hc : ValidC c) (k : ℕ) : mP c k < 0 := by
  rcases k with _ | k
  · simp [mP]
  · exact mP_neg hc (by omega)

lemma piPlus_le_one_fourth {c : ℝ} (hc : ValidC c) : piPlus c ≤ 1 / 4 := by
  have hp0 : a c 0 = 0 := by unfold a mP; norm_num
  have hs : Summable (a c) := a_summable hc
  have hshift := hs.tsum_eq_zero_add
  unfold piPlus
  rw [hshift, hp0, zero_add]
  have hle : ∀ k, a c (k + 1) ≤ (1 / 2) * p (k + 1) := by
    intro k
    unfold a
    have hm : mP c (k + 1) < 0 := mP_neg hc (by omega)
    have hp : 0 < p (k + 1) := p_pos (k + 1)
    nlinarith
  have hp_sum : Summable (fun k => (1 / 2 : ℝ) * p (k + 1)) :=
    ((summable_nat_add_iff 1).mpr p_summable).mul_left _
  have h_bound := ((summable_nat_add_iff 1).mpr hs).tsum_le_tsum hle hp_sum
  rw [tsum_mul_left] at h_bound
  have hp_split := p_summable.tsum_eq_zero_add
  rw [tsum_p] at hp_split
  have hp00 : p 0 = 1 / 2 := by unfold p; norm_num
  have hp_tail : ∑' k, p (k + 1) = 1 / 2 := by linarith
  rw [hp_tail] at h_bound
  linarith

lemma geom_half_le_fourth {N : ℕ} (hN : 2 ≤ N) : (1 / 2 : ℝ) ^ N ≤ 1 / 4 := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith

theorem prop_3_1_item6_proof {c : ℝ} (hc : ValidC c) :
    (∀ N, 2 ≤ N → ∀ k, Qj c (tN c N) k false = (1 - alphaN c N) * b c k) ∧
    (∀ N, 2 ≤ N →
      piPlus c < (1 - alphaN c N) * piPlus c + alphaN c N ∧
      (1 - alphaN c N) * piPlus c + alphaN c N < 1 / 2) ∧
    Tendsto (fun N => (1 - alphaN c N) * piPlus c + alphaN c N) atTop (𝓝 (piPlus c)) ∧
    (∀ N, 2 ≤ N → ∀ k, RN c N k ≠ 0 → 1 / 4 < a c k / p k) ∧
    (∀ N, 2 ≤ N → ∀ lam : ℝ, 0 < lam → ∀ k,
      fReg (Qj c (tN c N)) lam k ≤ 0 ∧ fReg (lawP c) lam k < 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N hN k
    have := (prop_3_1_item2_proof hc).2.2.2.2.2 N hN k false
    unfold mixLaw at this
    simp only [Bool.false_eq_true, ite_false, mul_zero, add_zero] at this
    exact this.symm
  · intro N hN
    have hα := (prop_3_1_item2_proof hc).2.2.2.1 N hN
    have hα_pos : 0 < alphaN c N := hα.1
    have hpi_le : piPlus c ≤ 1 / 4 := piPlus_le_one_fourth hc
    have h1 : piPlus c < (1 - alphaN c N) * piPlus c + alphaN c N := by
      have : (1 - alphaN c N) * piPlus c + alphaN c N - piPlus c = alphaN c N * (1 - piPlus c) := by ring
      rw [← sub_pos, this]
      exact mul_pos hα_pos (by linarith)
    have h2 : (1 - alphaN c N) * piPlus c + alphaN c N < 1 / 2 := by
      have hS_le : SN c N ≤ 1 / 4 := by
        have hSN := SN_le_bound hc N
        exact le_trans hSN (geom_half_le_fourth hN)
      have hS_pos : 0 < SN c N := SN_pos hc hN
      have hα_le : alphaN c N ≤ 1 / 5 := by
        unfold alphaN
        have hden : 0 < 1 + SN c N := by linarith
        rw [div_le_iff₀ hden]
        linarith
      have hpi_pos : 0 ≤ piPlus c := tsum_nonneg (fun k => a_nonneg hc k)
      calc (1 - alphaN c N) * piPlus c + alphaN c N
          = piPlus c + alphaN c N * (1 - piPlus c) := by ring
        _ ≤ 1 / 4 + (1 / 5) * (1 - 0) := by nlinarith [hpi_le, hα_le, hα_pos]
        _ < 1 / 2 := by norm_num
    exact ⟨h1, h2⟩
  · have htend := (prop_3_1_item2_proof hc).2.2.2.2.1
    have h1 : Tendsto (fun N => (1 - alphaN c N) * piPlus c + alphaN c N) atTop
        (𝓝 ((1 - 0) * piPlus c + 0)) := by
      have h_sub : Tendsto (fun N => 1 - alphaN c N) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub htend
      have h_mul : Tendsto (fun N => (1 - alphaN c N) * piPlus c) atTop (𝓝 ((1 - 0) * piPlus c)) :=
        h_sub.mul_const (piPlus c)
      exact h_mul.add htend
    rw [sub_zero, one_mul, add_zero] at h1
    exact h1
  · intro N hN k hk
    have hkN : N ≤ k := by
      by_contra hlt
      have : k < N := not_le.mp hlt
      unfold RN tN at hk
      rw [if_neg (not_le.mpr this)] at hk
      simp at hk
    have hk2 : 2 ≤ k := le_trans hN hkN
    have hk1 : 1 ≤ k := by omega
    rw [a_div_p_eq]
    have hmP := mP_of_pos (c := c) hk1
    have hc_le : c ≤ 1 / 2 := hc.2
    have hsqrt : 2 ≤ Real.sqrt ((k : ℝ) + 2) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have : (2 : ℝ) ^ 2 = 4 := by norm_num
      rw [this]
      exact_mod_cast (by omega : 4 ≤ k + 2)
    have hfrac : c / Real.sqrt ((k : ℝ) + 2) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hc_le, hsqrt]
    rw [hmP, neg_div]
    linarith [hfrac]
  · intro N hN lam hlam k
    constructor
    · unfold fReg
      have hden : 0 < lawX (Qj c (tN c N)) k + lam := by
        rw [lawX_Qj]
        have hp : 0 < p k := p_pos k
        have ht : 0 ≤ tN c N k := by unfold tN; split_ifs with h <;> [exact d_nonneg hc k; exact le_rfl]
        have hS : 0 ≤ mass (tN c N) := tsum_nonneg (fun j => by
          unfold tN; split_ifs with h <;> [exact d_nonneg hc j; exact le_rfl])
        have : 0 < (p k + tN c N k) / (1 + mass (tN c N)) := div_pos (by linarith) (by linarith)
        linarith
      by_cases hk : N ≤ k
      · have hmu0 := (prop_3_1_item3_proof hc hN).1 k hk
        rw [hmu0, zero_div]
      · have hmu := lawMu_Qj c (tN c N) k
        have ht0 : tN c N k = 0 := by unfold tN; rw [if_neg hk]
        rw [ht0, add_zero] at hmu
        rw [hmu]
        have hp : 0 < p k := p_pos k
        have hmP := mP_neg_all hc k
        have hnum : p k * mP c k < 0 := mul_neg_of_pos_of_neg hp hmP
        have hmass : 0 < 1 + mass (tN c N) := by
          have : 0 < SN c N := SN_pos hc hN
          rw [mass_tN hc]; linarith
        have : (p k * mP c k) / (1 + mass (tN c N)) < 0 := div_neg_of_neg_of_pos hnum hmass
        have : ((p k * mP c k) / (1 + mass (tN c N))) / (lawX (Qj c (tN c N)) k + lam) < 0 :=
          div_neg_of_neg_of_pos this hden
        exact this.le
    · rw [fReg_lawP]
      have hp : 0 < p k := p_pos k
      have hmP := mP_neg_all hc k
      have hnum : p k * mP c k < 0 := mul_neg_of_pos_of_neg hp hmP
      have hden : 0 < p k + lam := add_pos hp hlam
      exact div_neg_of_neg_of_pos hnum hden

end Picard
