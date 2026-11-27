/-
  PicardMath/Thm56.lean — proof of Theorem 5.6, item 1 (the infimum α*_mix is attained).

  Route: the non-escape argument that READING_GUIDE item 1 recommends as the cross-check
  (the idea of Thm 9.7 specialised to the delta kernel), not the paper's Step-by-step
  ℓ¹-compactness proof of Thm 5.6. Item 2 of Thm 5.6 (strong ℓ¹ compactness of every
  minimizing sequence) is NOT proved here.

    1. Minimizing sequence t^k (feasible), with (t^k, T_k) in the compact
       [0, T_max]^ℕ × [0, T_max]; extract t^k → t* coordinatewise and T_k → L.
    2. Fatou: t* is summable with T* := Σ t*_n ≤ L, and 𝒩(t*) ≤ M²; hence T* > 0 and
       t* is feasible.
    3. Lower bound: H(t^k) ≥ T_k π_- + Σ_{n<N} ((z^k_n)_+ − z^k_n), z^k_n = t^k_n − T_k a_n;
       pass k → ∞ then N → ∞:  α*(1+L) ≥ H_L(t*) + (L − T*).
    4. Non-escape: with s = L − T* ≥ 0 and A_I = Σ_{active} a_n ≤ π_+ < 1,
       H_L ≥ H(t*) − s A_I and H(t*) ≤ T*(1 − A_I), which give D(t*) ≤ α*.
-/
import PicardMath.Thm54Main

open scoped BigOperators ENNReal
open Filter Topology Set

noncomputable section

namespace Picard

lemma piPlus_le_half {c : ℝ} (hc : ValidC c) : piPlus c ≤ 1 / 2 := by
  have := piPlus_add_piMinus hc; have := piMinus_ge_half hc; linarith

lemma coord_le_mass {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hs : Summable t) (n : ℕ) :
    t n ≤ mass t := hs.le_tsum n (fun j _ => ht j)

/-- Step 3, for one allocation: `H(t) ≥ (T − T π_+) + Σ_{n<N} ((z_n)_+ − z_n)`. -/
lemma H_ge_partial {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k)
    (hs : Summable t) (N : ℕ) :
    mass t - mass t * piPlus c
      + ∑ n ∈ Finset.range N, (max (t n - mass t * a c n) 0 - (t n - mass t * a c n))
      ≤ H c t := by
  set T := mass t
  have sa := a_summable hc
  have sz : Summable (fun n => t n - T * a c n) := hs.sub (sa.mul_left T)
  have sp := posterm_summable hc ht hs (mass_nonneg ht)
  have sw : Summable (fun n => max (t n - T * a c n) 0 - (t n - T * a c n)) := sp.sub sz
  have hw0 : ∀ n, 0 ≤ max (t n - T * a c n) 0 - (t n - T * a c n) :=
    fun n => by linarith [le_max_left (t n - T * a c n) 0]
  have hz : ∑' n, (t n - T * a c n) = T - T * piPlus c := by
    rw [hs.tsum_sub (sa.mul_left T), tsum_mul_left]; rfl
  have hsplit : H c t = ∑' n, (t n - T * a c n)
      + ∑' n, (max (t n - T * a c n) 0 - (t n - T * a c n)) := by
    unfold H; rw [← sz.tsum_add sw]; congr 1; ext n; ring
  have hfin := sw.sum_le_tsum (Finset.range N) (fun n _ => hw0 n)
  rw [hsplit, hz]; linarith

theorem thm_5_6_item1_proof {c Tmax M : ℝ} (hc : ValidC c)
    (hne : ∃ t, Feasible c Tmax M t) :
    ∃ t, IsOptimal c Tmax M t ∧ dTV c t = alphaMix c Tmax M := by
  set Fs := {t | Feasible c Tmax M t}
  have hbdd : BddBelow (dTV c '' Fs) := ⟨0, by rintro _ ⟨s, _, rfl⟩; exact dTV_nonneg c s⟩
  obtain ⟨t0, ht0F⟩ := hne
  -- Step 1: minimizing sequence and extraction
  obtain ⟨u, -, hu_lim, hu_mem⟩ := exists_seq_tendsto_sInf (S := dTV c '' Fs)
    ⟨_, ⟨t0, ht0F, rfl⟩⟩ hbdd
  choose tk htkF htku using hu_mem
  set α := alphaMix c Tmax M with hα
  have hTmax0 : 0 ≤ Tmax := le_trans (mass_nonneg ht0F.1) ht0F.2.2.2.2.1
  set K : Set ((ℕ → ℝ) × ℝ) := (Set.pi univ fun _ => Icc 0 Tmax) ×ˢ Icc 0 Tmax
  have hK : IsCompact K := (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc
  have hmemK : ∀ k, (tk k, mass (tk k)) ∈ K := by
    intro k
    obtain ⟨h0, hs, -, -, hT, -⟩ := htkF k
    refine ⟨fun n _ => ⟨h0 n, le_trans (coord_le_mass h0 hs n) hT⟩, mass_nonneg h0, hT⟩
  obtain ⟨⟨ts, L⟩, hmem, φ, hφ, hlim⟩ := hK.tendsto_subseq hmemK
  have hcoord : ∀ n, Tendsto (fun k => tk (φ k) n) atTop (𝓝 (ts n)) := fun n =>
    ((continuous_apply n).tendsto ts).comp ((continuous_fst.tendsto _).comp hlim)
  have hmassL : Tendsto (fun k => mass (tk (φ k))) atTop (𝓝 L) :=
    (continuous_snd.tendsto _).comp hlim
  have hL0 : 0 ≤ L := hmem.2.1
  have hLT : L ≤ Tmax := hmem.2.2
  have hDk : ∀ k, D c (tk k) = u k := fun k => by
    rw [← htku k, lemma_4_4_item1_proof hc (htkF k).1 (htkF k).2.1]
  have hDlim : Tendsto (fun k => D c (tk (φ k))) atTop (𝓝 α) := by
    simp only [hDk]; exact hu_lim.comp hφ.tendsto_atTop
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
  have henergy : energy c ts ≤ ENNReal.ofReal (M ^ 2) := by
    unfold energy
    refine ENNReal.tsum_le_of_sum_range_le (fun N => ?_)
    have hcont : ∀ n, Tendsto (fun k => ENNReal.ofReal (mQ c (tk (φ k)) n ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (mQ c ts n ^ 2))) := by
      intro n
      apply (ENNReal.continuous_ofReal.tendsto _).comp
      apply Tendsto.pow
      unfold mQ
      exact (tendsto_const_nhds.add (hcoord n)).div (tendsto_const_nhds.add (hcoord n))
        (ne_of_gt (add_pos_of_pos_of_nonneg (p_pos n) (hts0 n)))
    refine le_of_tendsto' (tendsto_finsetSum _ (fun n _ => hcont n)) (fun k => ?_)
    exact le_trans (ENNReal.sum_le_tsum _) (htkF (φ k)).2.2.2.2.2
  have hfin : energy c ts < ⊤ := lt_of_le_of_lt henergy ENNReal.ofReal_lt_top
  have hTs : 0 < mass ts := mass_pos_of_energy_lt_top hc hts0 htss hfin
  have hfeas : Feasible c Tmax M ts :=
    ⟨hts0, htss, hts_zero, hTs, le_trans hmass_le hLT, henergy⟩
  -- Step 3: α (1 + L) ≥ H_L(t*) + (L − T*)
  set T := mass ts with hTdef
  set s := L - T with hsdef
  have hs0 : 0 ≤ s := by linarith
  have sa := a_summable hc
  have hHk : Tendsto (fun k => H c (tk (φ k))) atTop (𝓝 (α * (1 + L))) := by
    have h := hDlim.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hmassL)
    refine h.congr' (Eventually.of_forall fun k => ?_)
    have : 0 < 1 + mass (tk (φ k)) := by linarith [mass_nonneg (htkF (φ k)).1]
    simp only [D]; field_simp
  set zs : ℕ → ℝ := fun n => ts n - L * a c n
  have szs : Summable zs := htss.sub (sa.mul_left L)
  have spL : Summable (fun n => max (zs n) 0) :=
    Summable.of_nonneg_of_le (fun n => le_max_right _ _)
      (fun n => max_le (by simp only [zs]; nlinarith [a_nonneg hc n]) (hts0 n)) htss
  set HL := ∑' n, max (zs n) 0
  have hGN : ∀ N, L - L * piPlus c + ∑ n ∈ Finset.range N, (max (zs n) 0 - zs n)
      ≤ α * (1 + L) := by
    intro N
    have hlimG : Tendsto (fun k => mass (tk (φ k)) - mass (tk (φ k)) * piPlus c
        + ∑ n ∈ Finset.range N, (max (tk (φ k) n - mass (tk (φ k)) * a c n) 0
            - (tk (φ k) n - mass (tk (φ k)) * a c n))) atTop
        (𝓝 (L - L * piPlus c + ∑ n ∈ Finset.range N, (max (zs n) 0 - zs n))) := by
      refine (hmassL.sub (hmassL.mul tendsto_const_nhds)).add
        (tendsto_finsetSum _ (fun n _ => ?_))
      have hzn : Tendsto (fun k => tk (φ k) n - mass (tk (φ k)) * a c n) atTop (𝓝 (zs n)) :=
        (hcoord n).sub (hmassL.mul tendsto_const_nhds)
      exact (hzn.max tendsto_const_nhds).sub hzn
    exact le_of_tendsto_of_tendsto' hlimG hHk
      (fun k => H_ge_partial hc (htkF (φ k)).1 (htkF (φ k)).2.1 N)
  have hw : Summable (fun n => max (zs n) 0 - zs n) := spL.sub szs
  have hsum_w : ∑' n, (max (zs n) 0 - zs n) = HL - (T - L * piPlus c) := by
    rw [spL.tsum_sub szs, htss.tsum_sub (sa.mul_left L), tsum_mul_left]; rfl
  have hstep3 : HL + (L - T) ≤ α * (1 + L) := by
    have hlimN := hw.hasSum.tendsto_sum_nat
    have := le_of_tendsto' (tendsto_const_nhds.add hlimN) hGN
    rw [hsum_w] at this; linarith
  -- Step 4: non-escape
  set AI := ∑' n, (if ts n > T * a c n then a c n else 0) with hAI
  have sAI : Summable (fun n => if ts n > T * a c n then a c n else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> simp [a_nonneg hc n])
      (fun n => by split_ifs <;> simp [a_nonneg hc n]) sa
  have hAI1 : AI ≤ 1 / 2 := by
    have : AI ≤ piPlus c := sAI.tsum_le_tsum (fun n => by split_ifs <;> simp [a_nonneg hc n]) sa
    linarith [piPlus_le_half hc]
  have hAI0 : 0 ≤ AI := tsum_nonneg (fun n => by split_ifs <;> simp [a_nonneg hc n])
  have spT := posterm_summable hc hts0 htss hTs.le
  have hHT : H c ts ≤ T - T * AI := by
    have h := spT.tsum_le_tsum (g := fun n => ts n - T * (if ts n > T * a c n then a c n else 0))
      (fun n => by
        split_ifs with h
        · rw [max_eq_left (by linarith)]
        · rw [max_eq_right (by push Not at h; linarith)]
          simp; exact hts0 n)
      (htss.sub (sAI.mul_left T))
    rw [htss.tsum_sub (sAI.mul_left T), tsum_mul_left] at h
    exact h
  have hHL : H c ts - s * AI ≤ HL := by
    have h := (spT.sub (sAI.mul_left s)).tsum_le_tsum (g := fun n => max (zs n) 0)
      (fun n => by
        have han := a_nonneg hc n
        simp only [zs]
        split_ifs with h
        · rw [max_eq_left (by linarith)]
          exact le_trans (by rw [hsdef]; nlinarith) (le_max_left _ _)
        · rw [max_eq_right (by push Not at h; linarith)]
          simp)
      spL
    rw [spT.tsum_sub (sAI.mul_left s), tsum_mul_left] at h
    unfold H; exact h
  have hDle : D c ts ≤ α := by
    unfold D
    rw [div_le_iff₀ (by linarith)]
    by_contra hcon
    push Not at hcon
    have hHn := H_nonneg (c := c) ts
    have hα1 : α < 1 - AI := by
      by_contra h2; push Not at h2
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hα1.le hs0
    nlinarith
  -- conclusion
  have hα_le : α ≤ dTV c ts := csInf_le hbdd ⟨ts, hfeas, rfl⟩
  have hdTV : dTV c ts = D c ts := lemma_4_4_item1_proof hc hts0 htss
  refine ⟨ts, ⟨hfeas, fun r hr => ?_⟩, by linarith⟩
  have : α ≤ dTV c r := csInf_le hbdd ⟨r, hr, rfl⟩
  linarith

end Picard
