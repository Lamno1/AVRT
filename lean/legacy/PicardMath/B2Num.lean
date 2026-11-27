/-
  PicardMath/B2Num.lean — Cor 4.3 item 4: the numerical benchmark at c = 1/2.
  (Generated in part by a script: the 25 rational term bounds below.)

  Everything reduces to S = S(1/2): π_+ = 1/4 − S/2 (exact, any c), and
  D(d') = H(d')/(1+S) with H(d') = S(3/4 + S/2) + S·tA − tD, where tA, tD ∈ [0, 2^{-66}]
  are tails (the TV-active set of d' at c = 1/2 is exactly Lean k = 1..65, paper n = 2..66).
  S is enclosed by 25 terms with rational bounds (each certified by squaring) plus a
  geometric tail ≤ 2^{-26}.
-/
import PicardMath.B2Sec5c

open scoped BigOperators ENNReal Topology
open Filter Set

noncomputable section

namespace Picard

lemma term_lo_hi {n q lo hi : ℝ} (hn : 0 < n) (hq : 0 < q) (hlo : 0 < lo) (hhi : 0 < hi)
    (h1 : n ≤ (q / (2 * lo)) ^ 2) (h2 : (q / (2 * hi)) ^ 2 ≤ n) :
    lo ≤ q / (2 * Real.sqrt n) ∧ q / (2 * Real.sqrt n) ≤ hi := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hA : Real.sqrt n ≤ q / (2 * lo) := by
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at this
  have hB : q / (2 * hi) ≤ Real.sqrt n := by
    have := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq (by positivity)] at this
  rw [le_div_iff₀ (by positivity)] at hA
  rw [div_le_iff₀ (by positivity)] at hB
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith

lemma validC_half : ValidC (1 / 2) := ⟨by norm_num, le_rfl⟩

/-- The summand of S(1/2). -/
def Fh (k : ℕ) : ℝ := d (1 / 2) (k + 1)

lemma Fh_eq (k : ℕ) : Fh k = (1 / 2) ^ (k + 2) / (2 * Real.sqrt ((k : ℝ) + 3)) := by
  have hs : 0 < Real.sqrt ((k : ℝ) + 3) := Real.sqrt_pos.mpr (by positivity)
  unfold Fh d p
  rw [mP_of_pos (by omega)]
  push_cast
  rw [show (k : ℝ) + 1 + 2 = k + 3 by ring]
  field_simp

lemma S_half_eq : S (1 / 2) = ∑' k, Fh k := rfl

lemma S_half_bounds : (1293500263601 / 10000000000000 : ℝ) ≤ S (1 / 2) ∧ S (1 / 2) ≤ (8084377579 / 62500000000 : ℝ) := by
  have hc := validC_half
  have hsum : Summable Fh := (summable_nat_add_iff 1).mpr (d_summable hc)
  have hsplit := Summable.sum_add_tsum_nat_add 25 hsum
  have ht0 : 0 ≤ ∑' k, Fh (k + 25) := tsum_nonneg (fun k => d_nonneg hc _)
  have ht1 : ∑' k, Fh (k + 25) ≤ (1 / 2) ^ 26 := by
    rw [← tsum_p_shift 26]
    exact ((summable_nat_add_iff 25).mpr hsum).tsum_le_tsum (fun k => d_le_p hc _)
      ((summable_nat_add_iff 26).mpr p_summable)
  rw [S_half_eq, ← hsplit]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h0 : (721687836487 / 10000000000000 : ℝ) ≤ Fh 0 ∧ Fh 0 ≤ (721687836488 / 10000000000000 : ℝ) := by
    rw [Fh_eq]; exact term_lo_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : (312500000000 / 10000000000000 : ℝ) ≤ Fh 1 ∧ Fh 1 ≤ (312500000000 / 10000000000000 : ℝ) := by
    rw [Fh_eq]; exact term_lo_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : (139754248593 / 10000000000000 : ℝ) ≤ Fh 2 ∧ Fh 2 ≤ (139754248594 / 10000000000000 : ℝ) := by
    rw [Fh_eq]; exact term_lo_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : (63788795384 / 10000000000000 : ℝ) ≤ Fh 3 ∧ Fh 3 ≤ (63788795385 / 10000000000000 : ℝ) := by
    rw [Fh_eq]; exact term_lo_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : (29528474453 / 10000000000000 : ℝ) ≤ Fh 4 ∧ Fh 4 ≤ (29528474454 / 10000000000000 : ℝ) := by
    rw [Fh_eq]; exact term_lo_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : (13810679320 / 10000000000000 : ℝ) ≤ Fh 5 ∧ Fh 5 ≤ (13810679321 / 10000000000000 : ℝ) := by
    rw [Fh_eq]; exact term_lo_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : (6510416666 / 10000000000000 : ℝ) ≤ Fh 6 ∧ Fh 6 ≤ (6510416667 / 10000000000000 : ℝ) := by
    rw [Fh_eq]; exact term_lo_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : (3088161777 / 10000000000000 : ℝ) ≤ Fh 7 ∧ Fh 7 ≤ (3088161778 / 10000000000000 : ℝ) := by
    rw [Fh_eq]; exact term_lo_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : (1472223362 / 10000000000000 : ℝ) ≤ Fh 8 ∧ Fh 8 ≤ (1472223363 / 10000000000000 : ℝ) := by
    rw [Fh_eq]; exact term_lo_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 : (704773277 / 10000000000000 : ℝ) ≤ Fh 9 ∧ Fh 9 ≤ (704773278 / 10000000000000 : ℝ) := by
    rw [Fh_eq]; exact term_lo_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 : (338562131 / 10000000000000 : ℝ) ≤ Fh 10 ∧ Fh 10 ≤ (338562132 / 10000000000000 : ℝ) := by
    rw [Fh_eq]; exact term_lo_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 : (163123316 / 10000000000000 : ℝ) ≤ Fh 11 ∧ Fh 11 ≤ (163123317 / 10000000000000 : ℝ) := by
    rw [Fh_eq]; exact term_lo_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 : (78796047 / 10000000000000 : ℝ) ≤ Fh 12 ∧ Fh 12 ≤ (78796048 / 10000000000000 : ℝ) := by
    rw [Fh_eq]; exact term_lo_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h13 : (38146972 / 10000000000000 : ℝ) ≤ Fh 13 ∧ Fh 13 ≤ (38146973 / 10000000000000 : ℝ) := by
    rw [Fh_eq]; exact term_lo_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h14 : (18503999 / 10000000000000 : ℝ) ≤ Fh 14 ∧ Fh 14 ≤ (18504000 / 10000000000000 : ℝ) := by
    rw [Fh_eq]; exact term_lo_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 : (8991327 / 10000000000000 : ℝ) ≤ Fh 15 ∧ Fh 15 ≤ (8991328 / 10000000000000 : ℝ) := by
    rw [Fh_eq]; exact term_lo_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h16 : (4375757 / 10000000000000 : ℝ) ≤ Fh 16 ∧ Fh 16 ≤ (4375758 / 10000000000000 : ℝ) := by
    rw [Fh_eq]; exact term_lo_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h17 : (2132480 / 10000000000000 : ℝ) ≤ Fh 17 ∧ Fh 17 ≤ (2132481 / 10000000000000 : ℝ) := by
    rw [Fh_eq]; exact term_lo_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h18 : (1040543 / 10000000000000 : ℝ) ≤ Fh 18 ∧ Fh 18 ≤ (1040544 / 10000000000000 : ℝ) := by
    rw [Fh_eq]; exact term_lo_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h19 : (508310 / 10000000000000 : ℝ) ≤ Fh 19 ∧ Fh 19 ≤ (508311 / 10000000000000 : ℝ) := by
    rw [Fh_eq]; exact term_lo_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h20 : (248568 / 10000000000000 : ℝ) ≤ Fh 20 ∧ Fh 20 ≤ (248569 / 10000000000000 : ℝ) := by
    rw [Fh_eq]; exact term_lo_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 : (121667 / 10000000000000 : ℝ) ≤ Fh 21 ∧ Fh 21 ≤ (121668 / 10000000000000 : ℝ) := by
    rw [Fh_eq]; exact term_lo_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h22 : (59604 / 10000000000000 : ℝ) ≤ Fh 22 ∧ Fh 22 ≤ (59605 / 10000000000000 : ℝ) := by
    rw [Fh_eq]; exact term_lo_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h23 : (29223 / 10000000000000 : ℝ) ≤ Fh 23 ∧ Fh 23 ≤ (29224 / 10000000000000 : ℝ) := by
    rw [Fh_eq]; exact term_lo_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h24 : (14338 / 10000000000000 : ℝ) ≤ Fh 24 ∧ Fh 24 ≤ (14339 / 10000000000000 : ℝ) := by
    rw [Fh_eq]; exact term_lo_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at ht1
  constructor
  · linarith [h0.1, h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, h8.1, h9.1, h10.1, h11.1, h12.1, h13.1, h14.1, h15.1, h16.1, h17.1, h18.1, h19.1, h20.1, h21.1, h22.1, h23.1, h24.1]
  · linarith [h0.2, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, h7.2, h8.2, h9.2, h10.2, h11.2, h12.2, h13.2, h14.2, h15.2, h16.2, h17.2, h18.2, h19.2, h20.2, h21.2, h22.2, h23.2, h24.2]

/-- π_+ = 1/4 − S/2 for every admissible c. -/
lemma piPlus_eq_S {c : ℝ} (hc : ValidC c) : piPlus c = 1 / 4 - S c / 2 := by
  have hds := d_summable hc
  have ha : ∀ k, a c k = (p k - d c k) / 2 := fun k => by unfold a d; ring
  have hsum : ∑' k, d c k = 1 / 2 + S c := by
    rw [hds.tsum_eq_zero_add]
    have : d c 0 = 1 / 2 := by simp [d, p, mP]
    rw [this]; rfl
  unfold piPlus
  simp_rw [ha]
  rw [tsum_div_const, p_summable.tsum_sub hds, tsum_p, hsum]
  ring

lemma sqrt_67_le : Real.sqrt 67 ≤ 81854 / 10000 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

lemma le_sqrt_68 : 82462 / 10000 ≤ Real.sqrt 68 := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num

lemma d_a_half (k : ℕ) (hk : 1 ≤ k) (Sx : ℝ) :
    d (1 / 2) k - Sx * a (1 / 2) k
      = p k * (2 + Sx - 2 * Sx * Real.sqrt ((k : ℝ) + 2)) / (4 * Real.sqrt ((k : ℝ) + 2)) := by
  have hs : 0 < Real.sqrt ((k : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
  unfold d a
  rw [mP_of_pos hk]
  field_simp
  ring

lemma H_dd_half : ∃ tD tA : ℝ, 0 ≤ tD ∧ tD ≤ (1 / 2) ^ 66 ∧ 0 ≤ tA ∧ tA ≤ (1 / 2) ^ 66 ∧
    H (1 / 2) (dd (1 / 2)) = S (1 / 2) * (3 / 4 + S (1 / 2) / 2) + S (1 / 2) * tA - tD := by
  have hc := validC_half
  obtain ⟨hSlo, hShi⟩ := S_half_bounds
  set Sv := S (1 / 2) with hSv
  have hterm : ∀ k, max (dd (1 / 2) k - Sv * a (1 / 2) k) 0
      = if k < 66 then dd (1 / 2) k - Sv * a (1 / 2) k else 0 := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [dd, a, mP]
    have hk0 : k ≠ 0 := by omega
    have hdd : dd (1 / 2) k = d (1 / 2) k := by simp [dd, hk0]
    rw [hdd, d_a_half k hk]
    have hs : 0 < Real.sqrt ((k : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
    have hp := p_pos k
    split_ifs with h
    · apply max_eq_left
      apply div_nonneg _ (by positivity)
      apply mul_nonneg hp.le
      have hk65 : (k : ℝ) ≤ 65 := by exact_mod_cast (by omega : k ≤ 65)
      have h1 : Real.sqrt ((k : ℝ) + 2) ≤ Real.sqrt 67 := Real.sqrt_le_sqrt (by linarith)
      have h2 := sqrt_67_le
      norm_num at hSlo hShi
      nlinarith
    · apply max_eq_right
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      apply mul_nonpos_of_nonneg_of_nonpos hp.le
      have hk66 : (66 : ℝ) ≤ k := by exact_mod_cast (by omega : 66 ≤ k)
      have h1 : Real.sqrt 68 ≤ Real.sqrt ((k : ℝ) + 2) := Real.sqrt_le_sqrt (by linarith)
      have h2 := le_sqrt_68
      norm_num at hSlo hShi
      nlinarith
  have hH : H (1 / 2) (dd (1 / 2))
      = ∑ k ∈ Finset.range 66, (dd (1 / 2) k - Sv * a (1 / 2) k) := by
    unfold H
    rw [mass_dd hc, ← hSv]
    simp_rw [hterm]
    rw [tsum_eq_sum (s := Finset.range 66) (fun k hk => by
      rw [Finset.mem_range] at hk; simp [hk])]
    exact Finset.sum_congr rfl (fun k hk => by rw [if_pos (Finset.mem_range.mp hk)])
  have hsd := Summable.sum_add_tsum_nat_add 66 (dd_summable hc)
  have hsa := Summable.sum_add_tsum_nat_add 66 (a_summable hc)
  refine ⟨∑' k, dd (1 / 2) (k + 66), ∑' k, a (1 / 2) (k + 66),
    tsum_nonneg (fun k => dd_nonneg hc _), ?_, tsum_nonneg (fun k => a_nonneg hc _), ?_, ?_⟩
  · rw [← tsum_p_shift 66]
    exact ((summable_nat_add_iff 66).mpr (dd_summable hc)).tsum_le_tsum (fun k => dd_le_p hc _)
      ((summable_nat_add_iff 66).mpr p_summable)
  · rw [← tsum_p_shift 66]
    exact ((summable_nat_add_iff 66).mpr (a_summable hc)).tsum_le_tsum (fun k => a_le_p hc _)
      ((summable_nat_add_iff 66).mpr p_summable)
  · rw [hH, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have e1 : ∑' k, dd (1 / 2) k = Sv := mass_dd hc
    have e2 : ∑' k, a (1 / 2) k = 1 / 4 - Sv / 2 := piPlus_eq_S hc
    rw [e1] at hsd
    rw [e2] at hsa
    have f1 : ∑ k ∈ Finset.range 66, dd (1 / 2) k = Sv - ∑' k, dd (1 / 2) (k + 66) := by
      linarith
    have f2 : ∑ k ∈ Finset.range 66, a (1 / 2) k
        = 1 / 4 - Sv / 2 - ∑' k, a (1 / 2) (k + 66) := by linarith
    rw [f1, f2]
    ring

lemma abs_div_target {H D t e : ℝ} (hD : 0 < D) (h1 : (t - e) * D ≤ H)
    (h2 : H ≤ (t + e) * D) : |H / D - t| ≤ e := by
  rw [abs_sub_le_iff]
  constructor
  · have : H / D ≤ t + e := by rw [div_le_iff₀ hD]; linarith
    linarith
  · have : t - e ≤ H / D := by rw [le_div_iff₀ hD]; linarith
    linarith

theorem cor_4_3_item4_proof :
    |piPlus (1 / 2) - 0.185325| ≤ 1e-6 ∧ |piMinus (1 / 2) - 0.814675| ≤ 1e-6 ∧
    |S (1 / 2) - 0.129350| ≤ 1e-6 ∧ |S (1 / 2) / (1 + S (1 / 2)) - 0.114535| ≤ 1e-6 ∧
    |dTV (1 / 2) (dd (1 / 2)) - 0.093309| ≤ 1e-6 ∧
    |(piPlus (1 / 2) + S (1 / 2)) / (1 + S (1 / 2)) - 0.278634| ≤ 1e-6 := by
  have hc := validC_half
  obtain ⟨hSlo, hShi⟩ := S_half_bounds
  have hpP := piPlus_eq_S hc
  have hpM : piMinus (1 / 2) = 3 / 4 + S (1 / 2) / 2 := by
    have := piPlus_add_piMinus hc; linarith
  obtain ⟨tD, tA, htD0, htD1, htA0, htA1, hH⟩ := H_dd_half
  have hdTV : dTV (1 / 2) (dd (1 / 2)) = H (1 / 2) (dd (1 / 2)) / (1 + S (1 / 2)) := by
    rw [lemma_4_4_item1_proof hc (dd_nonneg hc) (dd_summable hc)]
    unfold D; rw [mass_dd hc]
  rw [hdTV, hH, hpP, hpM]
  set Sv := S (1 / 2)
  have hS0 : 0 < 1 + Sv := by linarith
  have hS2lo : (1293500263601 / 10000000000000 : ℝ) ^ 2 ≤ Sv ^ 2 := pow_le_pow_left₀ (by norm_num) hSlo 2
  have hS2hi : Sv ^ 2 ≤ (8084377579 / 62500000000 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hShi 2
  have hSA : Sv * tA ≤ tA := by nlinarith
  have hSA0 : 0 ≤ Sv * tA := by nlinarith
  norm_num at htD1 htA1 hS2lo hS2hi ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_sub_le_iff]; constructor <;> linarith
  · rw [abs_sub_le_iff]; constructor <;> linarith
  · rw [abs_sub_le_iff]; constructor <;> linarith
  · apply abs_div_target hS0 <;> linarith
  · apply abs_div_target hS0 <;> linarith
  · apply abs_div_target hS0 <;> linarith

end Picard
