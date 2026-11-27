import PicardMath.H0R.Defs

/-! Finite ridge energy, its zero-level limit, and comparison of optimal values. -/

open Filter Topology
open scoped ENNReal

noncomputable section

namespace Picard.H0.Model

variable (P : Model)

lemma summable_dR : Summable P.d :=
  Summable.of_nonneg_of_le (fun k => (P.d_pos k).le)
    (fun k => mul_le_of_le_one_right (P.p_pos k).le (P.u_le_one k))
    P.p_sum.summable

lemma fR_denom_pos {lam : ℝ} {t : ℕ → ℝ} (hlam : 0 ≤ lam)
    (ht : ∀ k, 0 ≤ t k) (k : ℕ) :
    0 < P.p k + t k + lam * (1 + mass t) :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (P.p_pos k) (ht k))
    (mul_nonneg hlam (by linarith [mass_nonneg ht]))

lemma summable_fR_sq {lam : ℝ} (hlam : 0 < lam) {t : ℕ → ℝ}
    (ht : ∀ k, 0 ≤ t k) (hs : Summable t) : Summable (fun k => P.fR lam t k ^ 2) := by
  have hb : Summable (fun k => ((t k + P.d k) / lam) ^ 2) := by
    let b : ℕ → ℝ := fun k => (t k + P.d k) / lam
    have hb : Summable b := (hs.add P.summable_dR).div_const lam
    have hb0 (k : ℕ) : 0 ≤ b k := div_nonneg (add_nonneg (ht k) (P.d_pos k).le) hlam.le
    change Summable (fun k => b k ^ 2)
    refine Summable.of_nonneg_of_le (fun k => sq_nonneg (b k)) ?_ (hb.mul_left (∑' i, b i))
    intro k
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hb.le_tsum k (fun i _ => hb0 i)) (hb0 k)
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_) hb
  have hden := P.fR_denom_pos hlam.le ht k
  have hle : lam ≤ P.p k + t k + lam * (1 + mass t) := by
    nlinarith [P.p_pos k, ht k, mul_nonneg hlam.le (mass_nonneg ht)]
  have h : |P.fR lam t k| ≤ (t k + P.d k) / lam := by
    rw [fR, abs_div, abs_of_pos hden]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hlam hle).trans
      (div_le_div_of_nonneg_right (abs_le.mpr
        ⟨by linarith [ht k], by linarith [(P.d_pos k).le]⟩) hlam.le)
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

theorem energyR_ne_top {lam : ℝ} (hlam : 0 < lam) {t : ℕ → ℝ}
    (ht : ∀ k, 0 ≤ t k) (hs : Summable t) : P.energyR lam t ≠ ⊤ := by
  unfold energyR
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => sq_nonneg _) (P.summable_fR_sq hlam ht hs)]
  exact ENNReal.ofReal_ne_top

lemma energyR_antitone_nonneg {lam lam' : ℝ} (hlam : 0 ≤ lam) (hle : lam ≤ lam')
    {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) : P.energyR lam' t ≤ P.energyR lam t := by
  apply ENNReal.tsum_le_tsum
  intro k
  apply ENNReal.ofReal_le_ofReal
  have hp := P.fR_denom_pos hlam ht k
  have hp' := P.fR_denom_pos (hlam.trans hle) ht k
  have hden := mul_le_mul_of_nonneg_right hle (show 0 ≤ 1 + mass t by linarith [mass_nonneg ht])
  have habs : |P.fR lam' t k| ≤ |P.fR lam t k| := by
    simp only [fR, abs_div, abs_of_pos hp, abs_of_pos hp']
    exact div_le_div_of_nonneg_left (abs_nonneg _) hp (by linarith)
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2

theorem energyR_antitone {lam lam' : ℝ} (hlam : 0 < lam) (hlamlam' : lam ≤ lam')
    {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) : P.energyR lam' t ≤ P.energyR lam t :=
  P.energyR_antitone_nonneg hlam.le hlamlam' ht

theorem energyR_tendsto_energy {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (_hs : Summable t) :
    Tendsto (fun lam => P.energyR lam t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (P.energy t)) := by
  rw [← P.energyR_zero]
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨s, hs⟩ : ∃ s : Finset ℕ,
        a < ∑ k ∈ s, ENNReal.ofReal (P.fR 0 t k ^ 2) := by
      simpa only [energyR, ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] using ha
    have hc (k : ℕ) : ContinuousAt (fun lam : ℝ => ENNReal.ofReal (P.fR lam t k ^ 2)) 0 := by
      have hdiv : ContinuousAt (fun lam : ℝ => P.fR lam t k) 0 := by
        unfold fR
        refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
        simpa using (add_pos_of_pos_of_nonneg (P.p_pos k) (ht k)).ne'
      exact ENNReal.continuous_ofReal.continuousAt.comp (hdiv.pow 2)
    have hlim := tendsto_finsetSum s (fun k _ => (hc k).tendsto)
    filter_upwards [nhdsWithin_le_nhds (hlim.eventually (Ioi_mem_nhds hs))] with lam h
    exact h.trans_le (ENNReal.sum_le_tsum s)
  · intro a ha
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with lam hlam
    exact (P.energyR_antitone_nonneg le_rfl hlam.le ht).trans_lt ha

theorem dd_feasibleR {lam Tmax M : ℝ} (hlam : 0 < lam) (hT : P.S ≤ Tmax)
    (hM : P.p 0 / (P.p 0 + lam * (1 + P.S)) ≤ M) (_hM0 : 0 ≤ M) :
    P.FeasibleR lam Tmax M P.dd := by
  have hz : P.dd 0 = 0 := by simp [dd]
  refine ⟨P.dd_nonneg, P.dd_summable, hz, hT, ?_⟩
  have hterm : ∀ k, ENNReal.ofReal (P.fR lam P.dd k ^ 2) =
      if 0 = k then ENNReal.ofReal (P.fR lam P.dd 0 ^ 2) else 0 := by
    intro k
    by_cases hk : k = 0
    · simp [hk]
    · simp [hk, Ne.symm hk, fR, dd]
  rw [energyR, tsum_congr hterm, tsum_ite_eq']
  apply ENNReal.ofReal_le_ofReal
  rw [P.fR_zero_index lam hz]
  change (-(P.p 0) / (P.p 0 + lam * (1 + P.S))) ^ 2 ≤ M ^ 2
  have hpos : 0 ≤ P.p 0 / (P.p 0 + lam * (1 + P.S)) := by
    exact div_nonneg (P.p_pos 0).le (P.fR_denom_pos hlam.le P.dd_nonneg 0 |>.le.trans_eq
      (by rw [hz, add_zero]; rfl))
  simpa [neg_div] using pow_le_pow_left₀ hpos hM 2

lemma feasible_to_ridge {lam Tmax M : ℝ} {t : ℕ → ℝ} (hlam : 0 ≤ lam)
    (ht : P.Feasible Tmax M t) : P.FeasibleR lam Tmax M t := by
  refine ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.2.1, ?_⟩
  exact (P.energyR_antitone_nonneg le_rfl hlam ht.1).trans
    (by simpa only [P.energyR_zero] using ht.2.2.2.2.2)

lemma alphaR_bddBelow (lam Tmax M : ℝ) :
    BddBelow (P.D '' {t | P.FeasibleR lam Tmax M t}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact P.D_nonneg ht.1

lemma alphaR_le_D {lam Tmax M : ℝ} {t : ℕ → ℝ} (ht : P.FeasibleR lam Tmax M t) :
    P.alphaR lam Tmax M ≤ P.D t :=
  csInf_le (P.alphaR_bddBelow lam Tmax M) ⟨t, ht, rfl⟩

theorem alphaR_antitone {lam lam' Tmax M : ℝ} (hlam : 0 < lam) (hlamlam' : lam ≤ lam')
    (hT : P.S ≤ Tmax) (hM : 1 ≤ M) : P.alphaR lam' Tmax M ≤ P.alphaR lam Tmax M := by
  unfold alphaR
  refine le_csInf ⟨P.D P.dd, P.dd, P.feasible_to_ridge hlam.le (P.dd_feasible hM hT), rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact P.alphaR_le_D ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1,
    (P.energyR_antitone hlam hlamlam' ht.1).trans ht.2.2.2.2⟩

theorem alphaR_le_alphaMix {lam Tmax M : ℝ} (hlam : 0 < lam) (hT : P.S ≤ Tmax)
    (hM : 1 ≤ M) : P.alphaR lam Tmax M ≤ P.alphaMix Tmax M := by
  unfold alphaMix
  refine le_csInf ⟨P.dTV P.dd, P.dd, P.dd_feasible hM hT, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  rw [P.dTV_eq_D ht.1 ht.2.1]
  exact P.alphaR_le_D (P.feasible_to_ridge hlam.le ht)

end Picard.H0.Model
