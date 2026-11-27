/-
  PicardMath/Thm58.lean — proof of Theorem 5.8 (strict over-cancellation on every strictly
  TV-inactive mode of a global optimum, including T* = T_max). Follows paper_body.md
  L1219–1278. Differences in bookkeeping only:
    * Taylor expansions are replaced by exact algebraic bounds on h_n
      (`hfun_down_decrease`, `hfun_up_le`);
    * Step 5 does not split D(t̃) < D(t*) / D(t̃) = D(t*): D(t̃) ≤ D(t*) makes t̃ optimal,
      and Cor 5.7 (verified) then contradicts 𝒩(t̃) < M².
-/
import PicardMath.Thm54Main

open scoped BigOperators ENNReal
open Filter Topology Set

noncomputable section

namespace Picard

/-- Above exact cancellation, lowering t by ε strictly lowers h at a linear rate:
    `h(t − ε) ≤ h(t) − λ ε` with `λ = (p+d)/(p+t)² · (t−d)/(p+t) > 0`, if `d ≤ t − ε`. -/
lemma hfun_down_decrease {c : ℝ} (hc : ValidC c) (k : ℕ) {t ε : ℝ} (hε : 0 ≤ ε)
    (hle : d c k ≤ t - ε) :
    hfun c k (t - ε) ≤ hfun c k t - ε * ((p k + d c k) / (p k + t) ^ 2 * ((t - d c k) / (p k + t))) := by
  have hp := p_pos k
  have hd := d_nonneg hc k
  have hP1 : 0 < p k + t := by linarith
  have hP0 : 0 < p k + (t - ε) := by linarith
  rw [hfun_eq, hfun_eq]
  set G1 := (t - d c k) / (p k + t) with hG1
  set G0 := (t - ε - d c k) / (p k + (t - ε)) with hG0
  have hG0nn : 0 ≤ G0 := div_nonneg (by linarith) hP0.le
  have hG1nn : 0 ≤ G1 := div_nonneg (by linarith) hP1.le
  have hdiff : G1 - G0 = (p k + d c k) * ε / ((p k + t) * (p k + (t - ε))) := by
    rw [hG1, hG0]; field_simp; ring
  have hlow : (p k + d c k) * ε / (p k + t) ^ 2 ≤ G1 - G0 := by
    rw [hdiff]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hP1.le)
  have hge : 0 ≤ G1 - G0 := le_trans (by positivity) hlow
  have hsq : G1 ^ 2 - G0 ^ 2 ≥ (G1 - G0) * G1 := by nlinarith [mul_nonneg hG0nn hge]
  have hfin : (p k + d c k) * ε / (p k + t) ^ 2 * G1
      = ε * ((p k + d c k) / (p k + t) ^ 2 * G1) := by ring
  have := mul_le_mul_of_nonneg_right hlow hG1nn
  linarith

/-- At or below exact cancellation, raising t by ε costs at most ε²/p²:
    `h(t + ε) ≤ h(t) + ε²/p²` for `0 ≤ t ≤ d`, `0 ≤ ε`. -/
lemma hfun_up_le {c : ℝ} (hc : ValidC c) (k : ℕ) {t ε : ℝ} (ht : 0 ≤ t) (htd : t ≤ d c k)
    (hε : 0 ≤ ε) :
    hfun c k (t + ε) ≤ hfun c k t + ε ^ 2 / p k ^ 2 := by
  have hp := p_pos k
  have hnn : 0 ≤ ε ^ 2 / p k ^ 2 := by positivity
  by_cases h : t + ε ≤ d c k
  · have := hfun_decrease (c := c) k ht hε h
    have : 0 ≤ ε * (d c k - t) / (p k + d c k) ^ 2 := by
      have := d_nonneg hc k
      apply div_nonneg _ (sq_nonneg _); nlinarith
    linarith
  · push Not at h
    have h0 : 0 ≤ hfun c k t := sq_nonneg _
    rw [hfun_eq]
    rw [div_pow]
    have hnum : (t + ε - d c k) ^ 2 ≤ ε ^ 2 := by
      apply pow_le_pow_left₀ (by linarith) (by linarith)
    have : (t + ε - d c k) ^ 2 / (p k + (t + ε)) ^ 2 ≤ ε ^ 2 / p k ^ 2 := by
      calc (t + ε - d c k) ^ 2 / (p k + (t + ε)) ^ 2
          ≤ ε ^ 2 / (p k + (t + ε)) ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
        _ ≤ ε ^ 2 / p k ^ 2 := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (pow_le_pow_left₀ hp.le (by linarith) 2)
    linarith

/-- An optimal allocation attains α*_mix. -/
lemma alphaMix_eq_of_optimal {c Tmax M : ℝ} {t : ℕ → ℝ} (hopt : IsOptimal c Tmax M t) :
    alphaMix c Tmax M = dTV c t := by
  unfold alphaMix
  exact (show IsLeast (dTV c '' {s | Feasible c Tmax M s}) (dTV c t) from
    ⟨⟨t, hopt.1, rfl⟩, by rintro _ ⟨s, hs, rfl⟩; exact hopt.2 s hs⟩).csInf_eq

theorem thm_5_8_proof {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    {t : ℕ → ℝ} (hopt : IsOptimal c Tmax M t) :
    ∀ j, 1 ≤ j → t j < mass t * a c j → d c j < t j := by
  intro j hj1 hjin
  obtain ⟨⟨ht0, hts, ht1, hTpos, hTmax, hE⟩, hmin⟩ := hopt
  have hopt' : IsOptimal c Tmax M t := ⟨⟨ht0, hts, ht1, hTpos, hTmax, hE⟩, hmin⟩
  have hj0 : j ≠ 0 := by omega
  by_contra hcon
  push Not at hcon   -- t j ≤ d c j
  -- Step 1: some mode k ≥ 2 is strictly over-cancelled (from Thm 5.4)
  obtain ⟨k, hk0, hkd⟩ : ∃ k, k ≠ 0 ∧ d c k < t k := by
    by_contra hno
    push Not at hno
    have hpc : FeasiblePC c Tmax M t :=
      ⟨⟨ht0, hts, ht1, hTpos, hTmax, hE⟩, fun k hk => hno k (by omega)⟩
    have hb : betaPC c Tmax M ≤ dTV c t :=
      csInf_le ⟨0, by rintro _ ⟨s, _, rfl⟩; exact dTV_nonneg c s⟩ ⟨t, hpc, rfl⟩
    have := thm_5_4_proof hc hM hT
    rw [alphaMix_eq_of_optimal hopt'] at this
    linarith
  have hjk : j ≠ k := by intro h; rw [h] at hcon; linarith
  have hfin : energy c t < ⊤ := lt_of_le_of_lt hE ENNReal.ofReal_lt_top
  obtain ⟨hsq, hEt⟩ := energy_real hfin
  have hsat := cor_5_7_proof hc hopt'
  have hpj := p_pos j
  have hpk := p_pos k
  have hdk := d_nonneg hc k
  -- the rate λ at mode k
  set lam := (p k + d c k) / (p k + t k) ^ 2 * ((t k - d c k) / (p k + t k)) with hlam
  have hlam0 : 0 < lam := by
    have h1 : 0 < p k + t k := by linarith
    rw [hlam]; exact mul_pos (by positivity) (div_pos (by linarith) h1)
  -- choice of ε (Step 2: ε < min{T a_j − t_j, t_k − d_k}, plus the energy condition)
  obtain ⟨ε, hε, hε1, hε2, hε3, -, -⟩ := exists_small (x₁ := mass t * a c j - t j)
    (x₂ := t k - d c k) (x₃ := lam * p j ^ 2) (x₄ := 1) (x₅ := 1)
    (by linarith) (by linarith) (by positivity) one_pos one_pos
  -- the transfer t̃ = t + ε e_j − ε e_k
  obtain ⟨u, huj, huk, hun⟩ : ∃ u : ℕ → ℝ, u j = t j + ε ∧ u k = t k - ε ∧
      ∀ n, n ≠ j → n ≠ k → u n = t n :=
    ⟨fun n => if n = j then t j + ε else if n = k then t k - ε else t n,
      by simp, by simp [hjk.symm], fun n h1 h2 => by simp [h1, h2]⟩
  obtain ⟨hus, hum⟩ := tsum_two_point (g := u) hjk hts hun
  have hmu : mass u = mass t := by
    unfold mass at *; rw [hum, huj, huk]; ring
  have hu0 : ∀ n, 0 ≤ u n := by
    intro n
    by_cases h1 : n = j
    · subst h1; rw [huj]; linarith [ht0 n]
    · by_cases h2 : n = k
      · subst h2; rw [huk]; linarith
      · rw [hun n h1 h2]; exact ht0 n
  -- Step 4: strict energy decrease
  obtain ⟨hsqu, hEu⟩ := tsum_two_point (g := fun n => mQ c u n ^ 2) hjk hsq
    (fun n h1 h2 => by simp only [mQ, hun n h1 h2])
  have hΔ : (mQ c u j ^ 2 - mQ c t j ^ 2) + (mQ c u k ^ 2 - mQ c t k ^ 2) < 0 := by
    have e1 : mQ c u j ^ 2 = hfun c j (t j + ε) := by simp only [mQ, hfun, huj]
    have e2 : mQ c t j ^ 2 = hfun c j (t j) := rfl
    have e3 : mQ c u k ^ 2 = hfun c k (t k - ε) := by simp only [mQ, hfun, huk]
    have e4 : mQ c t k ^ 2 = hfun c k (t k) := rfl
    rw [e1, e2, e3, e4]
    have hup := hfun_up_le hc j (ht0 j) hcon hε.le
    have hdown := hfun_down_decrease hc k hε.le (show d c k ≤ t k - ε by linarith)
    have hq : ε ^ 2 / p j ^ 2 < ε * lam := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    rw [← hlam] at hdown
    linarith
  have hE_lt : ∑' n, mQ c u n ^ 2 < ∑' n, mQ c t n ^ 2 := by rw [hEu]; linarith
  have hEu_le : energy c u ≤ ENNReal.ofReal (M ^ 2) := by
    refine le_trans ?_ hE
    rw [energy_eq_ofReal hsqu, hEt]
    exact ENNReal.ofReal_le_ofReal hE_lt.le
  have hfeas : Feasible c Tmax M u :=
    ⟨hu0, hus, by rw [hun 0 (Ne.symm hj0) (Ne.symm hk0)]; exact ht1,
      by rw [hmu]; exact hTpos, by rw [hmu]; exact hTmax, hEu_le⟩
  -- Step 3: D does not increase
  have hHu : H c u ≤ H c t := by
    unfold H
    rw [hmu]
    refine (posterm_summable hc hu0 hus hTpos.le).tsum_le_tsum (fun n => ?_)
      (posterm_summable hc ht0 hts hTpos.le)
    by_cases h1 : n = j
    · subst h1; rw [huj, max_eq_right (by linarith)]; exact le_max_right _ _
    · by_cases h2 : n = k
      · subst h2; rw [huk]; exact max_le_max (by linarith) le_rfl
      · rw [hun n h1 h2]
  have hDu : dTV c u ≤ dTV c t := by
    rw [lemma_4_4_item1_proof hc hu0 hus, lemma_4_4_item1_proof hc ht0 hts]
    unfold D; rw [hmu]
    exact div_le_div_of_nonneg_right hHu (by linarith)
  -- Step 5: t̃ is optimal, so Cor 5.7 forces 𝒩(t̃) = M², contradicting 𝒩(t̃) < 𝒩(t*) = M²
  have huopt : IsOptimal c Tmax M u := ⟨hfeas, fun s hs => le_trans hDu (hmin s hs)⟩
  have hsatu := cor_5_7_proof hc huopt
  rw [energy_eq_ofReal hsqu] at hsatu
  rw [hEt] at hsat
  have hnn_u : 0 ≤ ∑' n, mQ c u n ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
  have hnn_t : 0 ≤ ∑' n, mQ c t n ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
  have hM2 : (0 : ℝ) ≤ M ^ 2 := sq_nonneg _
  have e_u := (ENNReal.ofReal_eq_ofReal_iff hnn_u hM2).mp hsatu
  have e_t := (ENNReal.ofReal_eq_ofReal_iff hnn_t hM2).mp hsat
  linarith

end Picard
