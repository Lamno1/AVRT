/-
  PicardMath/Thm54Main.lean — Steps 2–4 and the conclusion of Theorem 5.4.
  See the header of Thm54.lean for the deviation from the paper's bookkeeping.
-/
import PicardMath.Thm54

open scoped BigOperators ENNReal
open Filter Topology Set

noncomputable section

namespace Picard

/-- Step 2 (paper L908–927): a pc-minimizer has `t_j = d_j` on some strictly inactive j ≥ 2. -/
theorem pc_step2 {c Tmax M : ℝ} (hc : ValidC c) (hT : S c ≤ Tmax) {t : ℕ → ℝ}
    (htpc : FeasiblePC c Tmax M t) (htmin : ∀ s, FeasiblePC c Tmax M s → D c t ≤ D c s) :
    ∃ j, j ≠ 0 ∧ t j = d c j ∧ d c j < mass t * a c j := by
  obtain ⟨⟨ht0, hts, ht1, hTpos, _, hE⟩, htd⟩ := htpc
  have htle : ∀ k, t k ≤ dd c k := by
    intro k; unfold dd; split_ifs with h
    · subst h; exact ht1.le
    · exact htd k (Nat.one_le_iff_ne_zero.mpr h)
  have hfin : energy c t < ⊤ := lt_of_le_of_lt hE ENNReal.ofReal_lt_top
  obtain ⟨hsq, hEt⟩ := energy_real hfin
  have hH := H_pos hc ht0 hts hTpos
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_d_lt hc hTpos)
  have hj0 : N + 1 ≠ 0 := by omega
  have hdj : d c (N + 1) < mass t * a c (N + 1) := hN (N + 1) (by omega)
  refine ⟨N + 1, hj0, ?_, hdj⟩
  by_contra hcon
  have hlt : t (N + 1) < d c (N + 1) :=
    lt_of_le_of_ne (by simpa [dd, hj0] using htle (N + 1)) hcon
  obtain ⟨δ, hδpos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ t (N + 1) + δ = d c (N + 1) :=
    ⟨d c (N + 1) - t (N + 1), by linarith, by ring⟩
  obtain ⟨v, hvj, hvn⟩ : ∃ v : ℕ → ℝ, v (N + 1) = d c (N + 1) ∧
      ∀ n, n ≠ N + 1 → v n = t n :=
    ⟨fun n => if n = N + 1 then d c (N + 1) else t n, by simp, fun n hn => by simp [hn]⟩
  obtain ⟨hvs, hvm⟩ := tsum_one_point (g := v) (i := N + 1) hts hvn
  have hmv : mass v = mass t + δ := by
    unfold mass at *; rw [hvm, hvj]; linarith
  have hv0 : ∀ n, 0 ≤ v n := by
    intro n; by_cases h : n = N + 1
    · subst h; rw [hvj]; exact d_nonneg hc _
    · rw [hvn n h]; exact ht0 n
  have hvle : ∀ n, v n ≤ dd c n := by
    intro n; by_cases h : n = N + 1
    · subst h; rw [hvj]; simp [dd]
    · rw [hvn n h]; exact htle n
  obtain ⟨hsqv, hEv⟩ := tsum_one_point (g := fun n => mQ c v n ^ 2) (i := N + 1) hsq
    (fun n hn => by simp only [mQ, hvn n hn])
  have hEvle : energy c v ≤ ENNReal.ofReal (M ^ 2) := by
    refine le_trans ?_ hE
    rw [energy_eq_ofReal hsqv, hEv, hEt]
    apply ENNReal.ofReal_le_ofReal
    have e1 : mQ c v (N + 1) ^ 2 = hfun c (N + 1) (d c (N + 1)) := by
      simp only [mQ, hfun, hvj]
    have e2 : mQ c t (N + 1) ^ 2 = hfun c (N + 1) (t (N + 1)) := rfl
    rw [e1, e2, hfun_d]
    have : 0 ≤ hfun c (N + 1) (t (N + 1)) := sq_nonneg _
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
    by_cases h : n = N + 1
    · subst h; rw [hvj, max_eq_right (by nlinarith)]; exact le_max_right _ _
    · rw [hvn n h]; exact max_le_max (by nlinarith) le_rfl
  have hcmp := htmin v hvpc
  unfold D at hcmp
  rw [hmv] at hcmp
  have h1 : H c v / (1 + (mass t + δ)) < H c t / (1 + mass t) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  linarith

/-- Choice of ε in Steps 3–4: finitely many strict upper bounds. -/
lemma exists_small {x₁ x₂ x₃ x₄ x₅ : ℝ} (h₁ : 0 < x₁) (h₂ : 0 < x₂) (h₃ : 0 < x₃)
    (h₄ : 0 < x₄) (h₅ : 0 < x₅) :
    ∃ ε : ℝ, 0 < ε ∧ ε < x₁ ∧ ε < x₂ ∧ ε < x₃ ∧ ε < x₄ ∧ ε < x₅ := by
  refine ⟨min (min x₁ x₂) (min x₃ (min x₄ x₅)) / 2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · have h0 : 0 < min (min x₁ x₂) (min x₃ (min x₄ x₅)) :=
      lt_min (lt_min h₁ h₂) (lt_min h₃ (lt_min h₄ h₅))
    have := min_le_left (min x₁ x₂) (min x₃ (min x₄ x₅))
    have := min_le_right (min x₁ x₂) (min x₃ (min x₄ x₅))
    have := min_le_left x₁ x₂
    have := min_le_right x₁ x₂
    have := min_le_left x₃ (min x₄ x₅)
    have := min_le_right x₃ (min x₄ x₅)
    have := min_le_left x₄ x₅
    have := min_le_right x₄ x₅
    linarith

set_option maxHeartbeats 1000000 in
/-- Steps 3–4 (paper L929–990), Cases A and B merged. -/
theorem pc_step34 {c Tmax M : ℝ} (hc : ValidC c) (hT : S c ≤ Tmax) {t : ℕ → ℝ}
    (htpc : FeasiblePC c Tmax M t) (hTS : mass t < S c)
    {j k : ℕ} (hj0 : j ≠ 0) (hk0 : k ≠ 0) (htj : t j = d c j)
    (hdj : d c j < mass t * a c j) (hkd : t k < d c k) :
    ∃ w, Feasible c Tmax M w ∧ D c w < D c t := by
  obtain ⟨⟨ht0, hts, ht1, hTpos, _, hE⟩, _⟩ := htpc
  have hfin : energy c t < ⊤ := lt_of_le_of_lt hE ENNReal.ofReal_lt_top
  obtain ⟨hsq, hEt⟩ := energy_real hfin
  have hH := H_pos hc ht0 hts hTpos
  have hjk : j ≠ k := by intro h; rw [h] at htj; linarith
  have hpj := p_pos j
  have hpk := p_pos k
  have hdk := d_nonneg hc k
  have htk := ht0 k
  obtain ⟨κ, hκpos, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ κ = (d c k - t k) / (p k + d c k) ^ 2 :=
    ⟨_, div_pos (by linarith) (by positivity), rfl⟩
  have hqpos : 0 < κ * p j ^ 2 := by positivity
  have hT1 : (0 : ℝ) < 1 + mass t := by linarith
  obtain ⟨ε, hε, hε1, hε2, hε3, hε4, hε5⟩ := exists_small (x₁ := mass t * a c j - d c j)
    (x₂ := d c k - t k) (x₃ := κ * p j ^ 2) (x₄ := (S c - mass t) / 2)
    (x₅ := H c t * (κ * p j ^ 2) / (1 + mass t))
    (by linarith) (by linarith) hqpos (by linarith) (by positivity)
  have hε5' : ε * (1 + mass t) < H c t * (κ * p j ^ 2) := (lt_div_iff₀ hT1).mp hε5
  obtain ⟨η, hη, hηε, hηH, hcancel⟩ : ∃ η : ℝ, 0 < η ∧ η < ε ∧
      η * (1 + mass t) < H c t * ε ∧ κ * η = ε ^ 2 / p j ^ 2 := by
    refine ⟨ε ^ 2 / (κ * p j ^ 2), by positivity, ?_, ?_, ?_⟩
    · rw [div_lt_iff₀ hqpos]; nlinarith
    · rw [div_mul_eq_mul_div, div_lt_iff₀ hqpos]; nlinarith
    · field_simp
  obtain ⟨w, hwj, hwk, hwn⟩ : ∃ w : ℕ → ℝ, w j = d c j + ε ∧ w k = t k + η ∧
      ∀ n, n ≠ j → n ≠ k → w n = t n :=
    ⟨fun n => if n = j then d c j + ε else if n = k then t k + η else t n,
      by simp, by simp [hjk.symm], fun n h1 h2 => by simp [h1, h2]⟩
  obtain ⟨hws, hwm⟩ := tsum_two_point (g := w) hjk hts hwn
  have hmw : mass w = mass t + ε + η := by
    unfold mass at *; rw [hwm, hwj, hwk, htj]; ring
  have hw0 : ∀ n, 0 ≤ w n := by
    intro n
    by_cases h1 : n = j
    · subst h1; rw [hwj]; linarith [d_nonneg hc n]
    · by_cases h2 : n = k
      · subst h2; rw [hwk]; linarith
      · rw [hwn n h1 h2]; exact ht0 n
  have hEw : energy c w ≤ ENNReal.ofReal (M ^ 2) := by
    obtain ⟨hsqw, hEw⟩ := tsum_two_point (g := fun n => mQ c w n ^ 2) hjk hsq
      (fun n h1 h2 => by simp only [mQ, hwn n h1 h2])
    refine le_trans ?_ hE
    rw [energy_eq_ofReal hsqw, hEw, hEt]
    apply ENNReal.ofReal_le_ofReal
    have e1 : mQ c w j ^ 2 = hfun c j (d c j + ε) := by simp only [mQ, hfun, hwj]
    have e2 : mQ c t j ^ 2 = hfun c j (d c j) := by simp only [mQ, hfun, htj]
    have e3 : mQ c w k ^ 2 = hfun c k (t k + η) := by simp only [mQ, hfun, hwk]
    have e4 : mQ c t k ^ 2 = hfun c k (t k) := rfl
    rw [e1, e2, e3, e4, hfun_d]
    have hjb := hfun_d_add_le hc j hε.le
    have hkb := hfun_decrease (c := c) k htk hη.le (by linarith)
    have hc2 : η * (d c k - t k) / (p k + d c k) ^ 2 = ε ^ 2 / p j ^ 2 := by
      rw [mul_div_assoc, ← hκ, mul_comm, hcancel]
    linarith
  have hfeas : Feasible c Tmax M w :=
    ⟨hw0, hws, by rw [hwn 0 (Ne.symm hj0) (Ne.symm hk0)]; exact ht1,
      by rw [hmw]; linarith, by rw [hmw]; linarith, hEw⟩
  refine ⟨w, hfeas, ?_⟩
  have st := posterm_summable hc ht0 hts hTpos.le
  have sk : Summable (fun n => if n = k then η else (0 : ℝ)) :=
    summable_of_ne_finset_zero (s := {k}) (fun n hn => by
      rw [Finset.mem_singleton] at hn; simp [hn])
  have hpt : ∀ n, max (w n - (mass t + ε + η) * a c n) 0
      ≤ max (t n - mass t * a c n) 0 + (if n = k then η else 0) := by
    intro n
    have han := a_nonneg hc n
    by_cases h1 : n = j
    · subst h1
      rw [hwj, if_neg hjk, add_zero, max_eq_right (by nlinarith)]
      exact le_max_right _ _
    · by_cases h2 : n = k
      · subst h2
        rw [hwk, if_pos rfl]
        calc max (t n + η - (mass t + ε + η) * a c n) 0
            ≤ max (t n - mass t * a c n + η) 0 := max_le_max (by nlinarith) le_rfl
          _ ≤ _ := max_add_le_max_add hη.le
      · rw [hwn n h1 h2, if_neg h2, add_zero]
        exact max_le_max (by nlinarith) le_rfl
  have hHw : H c w ≤ H c t + η := by
    unfold H
    rw [hmw]
    calc ∑' n, max (w n - (mass t + ε + η) * a c n) 0
        ≤ ∑' n, (max (t n - mass t * a c n) 0 + if n = k then η else 0) :=
          (posterm_summable hc hw0 hws (by linarith)).tsum_le_tsum hpt (st.add sk)
      _ = ∑' n, max (t n - mass t * a c n) 0 + η := by
          rw [st.tsum_add sk, tsum_ite_eq]
  unfold D
  rw [hmw]
  calc H c w / (1 + (mass t + ε + η)) ≤ (H c t + η) / (1 + (mass t + ε + η)) :=
        div_le_div_of_nonneg_right hHw (by linarith)
    _ < H c t / (1 + mass t) := by
        rw [div_lt_div_iff₀ (by linarith) hT1]; nlinarith

/-- **Theorem 5.4** (paper L874–885). -/
theorem thm_5_4_proof {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax) :
    alphaMix c Tmax M < betaPC c Tmax M := by
  obtain ⟨t, htpc, htmin⟩ := pc_exists_min hc hM.le hT
  obtain ⟨u, hupc, hulow⟩ := pc_step1 hc hM hT
  have ht0 := htpc.1.1
  have hts := htpc.1.2.1
  have ht1 := htpc.1.2.2.1
  have htd := htpc.2
  have htle : ∀ k, t k ≤ dd c k := by
    intro k; unfold dd; split_ifs with h
    · subst h; exact ht1.le
    · exact htd k (Nat.one_le_iff_ne_zero.mpr h)
  have hne : t ≠ dd c := by
    intro h
    have := htmin u hupc
    rw [h] at this; linarith
  obtain ⟨k, hk⟩ : ∃ k, t k < dd c k := by
    by_contra hcon; push Not at hcon
    exact hne (funext fun k => le_antisymm (htle k) (hcon k))
  have hk0 : k ≠ 0 := by rintro rfl; simp [dd, ht1] at hk
  have hkd : t k < d c k := by simpa [dd, hk0] using hk
  have hTS : mass t < S c := by
    rw [← mass_dd hc]; exact hts.tsum_lt_tsum htle hk (dd_summable hc)
  obtain ⟨j, hj0, htj, hdj⟩ := pc_step2 hc hT htpc htmin
  obtain ⟨w, hwF, hwD⟩ := pc_step34 hc hT htpc hTS hj0 hk0 htj hdj hkd
  have hbeta : betaPC c Tmax M = D c t := by
    unfold betaPC
    have hleast : IsLeast (dTV c '' {s | FeasiblePC c Tmax M s}) (D c t) := by
      refine ⟨⟨t, htpc, lemma_4_4_item1_proof hc ht0 hts⟩, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      rw [lemma_4_4_item1_proof hc hs.1.1 hs.1.2.1]
      exact htmin s hs
    exact hleast.csInf_eq
  have halpha : alphaMix c Tmax M ≤ D c w := by
    unfold alphaMix
    rw [← lemma_4_4_item1_proof hc hwF.1 hwF.2.1]
    exact csInf_le ⟨0, by rintro _ ⟨s, _, rfl⟩; exact dTV_nonneg c s⟩ ⟨w, hwF, rfl⟩
  rw [hbeta]
  linarith

end Picard
