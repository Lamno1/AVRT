import PicardMath.H0R.Compactness
import PicardMath.H0R.Structure
import PicardMath.H0U.Uniqueness

/-! Compact relaxation of the fixed-ridge program by allowing escaped mass. -/

open Filter Topology
open scoped ENNReal

noncomputable section

namespace Picard.H0.Model

variable (P : Model)

def FeasibleRelaxed (lam Tmax M : ℝ) (t : ℕ → ℝ) (U : ℝ) : Prop :=
  (∀ k, 0 ≤ t k) ∧ Summable t ∧ t 0 = 0 ∧ mass t ≤ U ∧ U ≤ Tmax ∧
    P.energyAt lam U t ≤ ENNReal.ofReal (M ^ 2)

def IsOptimalRelaxed (lam Tmax M : ℝ) (t : ℕ → ℝ) (U : ℝ) : Prop :=
  P.FeasibleRelaxed lam Tmax M t U ∧
    ∀ s V, P.FeasibleRelaxed lam Tmax M s V → P.DAt U t ≤ P.DAt V s

lemma feasibleRelaxed_of_feasibleR {lam Tmax M : ℝ} {t : ℕ → ℝ}
    (hF : P.FeasibleR lam Tmax M t) : P.FeasibleRelaxed lam Tmax M t (mass t) :=
  ⟨hF.1, hF.2.1, hF.2.2.1, le_rfl, hF.2.2.2.1, hF.2.2.2.2⟩

lemma feasibleR_of_feasibleRelaxed {lam Tmax M : ℝ} {t : ℕ → ℝ}
    (hF : P.FeasibleRelaxed lam Tmax M t (mass t)) : P.FeasibleR lam Tmax M t :=
  ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2⟩

lemma DAt_ge_mass_prior {t : ℕ → ℝ} (U : ℝ) (hU : 0 ≤ U) :
    U * P.piMinus / (1 + U) ≤ P.DAt U t := by
  unfold DAt
  apply div_le_div_of_nonneg_right _ (by linarith)
  exact le_add_of_nonneg_right (tsum_nonneg (fun _ => le_max_right _ _))

lemma relaxed_subseq {lam Tmax M : ℝ} (hl : 0 ≤ lam)
    {t : ℕ → ℕ → ℝ} {tot : ℕ → ℝ} (hF : ∀ j, P.FeasibleRelaxed lam Tmax M (t j) (tot j)) :
    ∃ (ts : ℕ → ℝ) (U : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ n, Tendsto (fun j => t (φ j) n) atTop (𝓝 (ts n))) ∧
      Tendsto (fun j => tot (φ j)) atTop (𝓝 U) ∧
      P.FeasibleRelaxed lam Tmax M ts U ∧
      Tendsto (fun j => P.DAt (tot (φ j)) (t (φ j))) atTop (𝓝 (P.DAt U ts)) := by
  obtain ⟨ts, U, φ, hφ, hc, hm, hn, hs, hz, hmass, hU⟩ :=
    coord_subseq_with_mass (fun j => ⟨(hF j).1, (hF j).2.1, (hF j).2.2.1,
      (hF j).2.2.2.1, (hF j).2.2.2.2.1⟩)
  have hU0 := (mass_nonneg hn).trans hmass
  have hE := P.energyAt_le_of_coord hl hU0 hn tendsto_const_nhds hm hc
    (fun j => (hF (φ j)).2.2.2.2.2)
  exact ⟨ts, U, φ, hφ, hc, hm, ⟨hn, hs, hz, hmass, hU, hE⟩,
    P.DAt_tendsto_DAt hU0 (hU0.trans hU) (fun j => (hF (φ j)).2.2.2.2.1)
      (fun j => (hF (φ j)).1) hm hc⟩

lemma exists_optimalRelaxed {lam Tmax M : ℝ} (hlam : 0 ≤ lam) (hM : 1 ≤ M)
    (hT : P.S ≤ Tmax) : ∃ t U, P.IsOptimalRelaxed lam Tmax M t U := by
  let vals : Set ℝ := {v | ∃ t U, P.FeasibleRelaxed lam Tmax M t U ∧ P.DAt U t = v}
  have hnonempty : vals.Nonempty :=
    ⟨P.DAt P.S P.dd, P.dd, P.S,
      P.feasibleRelaxed_of_feasibleR (P.feasible_to_ridge hlam (P.dd_feasible hM hT)), rfl⟩
  have hbdd : BddBelow vals := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, U, hF, rfl⟩
    have hU := (mass_nonneg hF.1).trans hF.2.2.2.1
    exact (div_nonneg (mul_nonneg hU P.piMinus_pos.le) (by linarith)).trans
      (P.DAt_ge_mass_prior U hU)
  have hseq (j : ℕ) : ∃ t U, P.FeasibleRelaxed lam Tmax M t U ∧
      P.DAt U t < sInf vals + 1 / ((j : ℝ) + 1) := by
    have hl : sInf vals < sInf vals + 1 / ((j : ℝ) + 1) :=
      lt_add_of_pos_right _ (by positivity)
    obtain ⟨v, ⟨t, U, hF, rfl⟩, hv⟩ := exists_lt_of_csInf_lt hnonempty hl
    exact ⟨t, U, hF, hv⟩
  choose t tot hF hD using hseq
  have hlim : Tendsto (fun j => P.DAt (tot j) (t j)) atTop (𝓝 (sInf vals)) := by
    have hupper : Tendsto (fun j : ℕ => sInf vals + 1 / ((j : ℝ) + 1)) atTop (𝓝 (sInf vals)) :=
      by simpa only [add_zero] using
        (tendsto_const_nhds (x := sInf vals)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun j => csInf_le hbdd ⟨t j, tot j, hF j, rfl⟩) (fun j => (hD j).le)
  obtain ⟨ts, U, φ, hφ, -, -, hFs, hDs⟩ := P.relaxed_subseq hlam hF
  have heq := tendsto_nhds_unique hDs (hlim.comp hφ.tendsto_atTop)
  refine ⟨ts, U, hFs, fun s V hVs => ?_⟩
  rw [heq]
  exact csInf_le hbdd ⟨s, V, hVs, rfl⟩

lemma IsOptimalRelaxed.mass_lt_one {lam Tmax M : ℝ} (hlam : 0 ≤ lam) (hM : 1 ≤ M)
    (hT : P.S ≤ Tmax) {t : ℕ → ℝ} {U : ℝ} (hopt : P.IsOptimalRelaxed lam Tmax M t U) :
    U < 1 := by
  have hU := (mass_nonneg hopt.1.1).trans hopt.1.2.2.2.1
  have hval := hopt.2 P.dd P.S
    (P.feasibleRelaxed_of_feasibleR (P.feasible_to_ridge hlam (P.dd_feasible hM hT)))
  change P.DAt U t ≤ P.DAt (mass P.dd) P.dd at hval
  rw [P.DAt_mass P.dd_nonneg P.dd_summable] at hval
  have hlt := (P.DAt_ge_mass_prior U hU).trans_lt
    (hval.trans_lt (P.D_dd_le.trans_lt P.S_div_lt_half_piMinus))
  rw [div_lt_iff₀ (by linarith)] at hlt
  by_contra! h
  nlinarith [mul_nonneg (sub_nonneg.mpr h) P.piMinus_pos.le]

end Picard.H0.Model
