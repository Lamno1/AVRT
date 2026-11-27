import PicardMath.H0R.Directions

/-! Descent and saturation in the compact relaxed problem. -/

open Filter Topology Set
open scoped ENNReal

noncomputable section

namespace Picard.H0.Model

variable (P : Model)

lemma DAt_nonincreasing {t s : ℕ → ℝ} {U : ℝ} (hU : 0 ≤ U)
    (ht : ∀ k, 0 ≤ t k) (hs : ∀ k, 0 ≤ s k)
    (h : ∀ k, max (U * P.a k - s k) 0 ≤ max (U * P.a k - t k) 0) :
    P.DAt U s ≤ P.DAt U t := by
  have hsum {v : ℕ → ℝ} (hv : ∀ k, 0 ≤ v k) :
      Summable (fun k => max (U * P.a k - v k) 0) :=
    Summable.of_nonneg_of_le (fun k => le_max_right _ _)
      (fun k => max_le (sub_le_self _ (hv k)) (mul_nonneg hU (P.a_nonneg k)))
      (P.a_summable.mul_left U)
  unfold DAt
  exact div_le_div_of_nonneg_right (add_le_add_right ((hsum hs).tsum_le_tsum h (hsum ht)) _)
    (by linarith)

lemma relaxed_mass_pos {lam Tmax M : ℝ} {t : ℕ → ℝ} {U : ℝ}
    (hP : P.RidgeInfeasible lam M) (hF : P.FeasibleRelaxed lam Tmax M t U) : 0 < U := by
  have h0 := (mass_nonneg hF.1).trans hF.2.2.2.1
  refine lt_of_le_of_ne h0 (fun h => ?_)
  have hm : mass t = 0 := le_antisymm (h ▸ hF.2.2.2.1) (mass_nonneg hF.1)
  have hz : HasSum t 0 := hm ▸ hF.2.1.hasSum
  have ht0 : t = 0 := (hasSum_zero_iff_of_nonneg hF.1).mp hz
  apply (not_le_of_gt hP)
  have hE := hF.2.2.2.2.2
  rw [ht0, ← h] at hE
  have hz0 : mass (0 : ℕ → ℝ) = 0 := by simp [mass]
  simpa only [← hz0, P.energyAt_mass] using hE

lemma saturationRelaxed {lam Tmax M : ℝ} (hl : 0 < lam) (hP : P.RidgeInfeasible lam M)
    {t : ℕ → ℝ} {U : ℝ} (hopt : P.IsOptimalRelaxed lam Tmax M t U) :
    P.energyAt lam U t = ENNReal.ofReal (M ^ 2) := by
  have hU := P.relaxed_mass_pos hP hopt.1
  obtain ⟨⟨ht, hs, hz, hm, hcap, hE⟩, hmin⟩ := hopt
  by_contra hne
  have hlt := lt_of_le_of_ne hE hne
  let v : ℕ → ℝ := fun k => -t k
  let V := -U
  have hv : Summable v := hs.neg
  have hreal : P.energyAtReal lam U t < M ^ 2 := by
    rw [P.energyAt_eq_ofReal hl hU.le ht hs] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp hlt).1
  have hsmall : ∀ᶠ e : ℝ in 𝓝[>] 0, e ∈ Ioo 0 1 := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
      nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with e he h1
    exact ⟨he, h1⟩
  have hpath : ∀ᶠ e : ℝ in 𝓝[>] 0, (∀ k, 0 ≤ t k + e * v k) ∧ 0 ≤ U + e * V := by
    filter_upwards [hsmall] with e he
    refine ⟨fun k => ?_, ?_⟩
    · exact (show t k + e * v k = (1 - e) * t k by dsimp [v]; ring) ▸
        mul_nonneg (sub_nonneg.mpr he.2.le) (ht k)
    · exact (show U + e * V = (1 - e) * U by dsimp [V]; ring) ▸
        mul_nonneg (sub_nonneg.mpr he.2.le) hU.le
  have hev := (P.energyAtReal_tendsto hl hU.le ht hs hv hpath).eventually (Iio_mem_nhds hreal)
  obtain ⟨e, he, hsmallE⟩ := (hsmall.and hev).exists
  let c := 1 - e
  have hc : 0 < c := sub_pos.mpr he.2
  have hc1 : c < 1 := by dsimp [c]; linarith [he.1]
  have hEq (k : ℕ) : t k + e * v k = c * t k := by dsimp [v, c]; ring
  have hEqU : U + e * V = c * U := by dsimp [V, c]; ring
  simp only [hEq, hEqU] at hsmallE
  have hu (k : ℕ) : 0 ≤ c * t k := mul_nonneg hc.le (ht k)
  have hsu := hs.mul_left c
  have hU' : 0 ≤ c * U := mul_nonneg hc.le hU.le
  have hm' : mass (fun k => c * t k) = c * mass t := by simp only [mass, tsum_mul_left]
  have hF : P.FeasibleRelaxed lam Tmax M (fun k => c * t k) (c * U) := by
    refine ⟨hu, hsu, by simp [hz], hm' ▸ mul_le_mul_of_nonneg_left hm hc.le,
      (mul_le_of_le_one_left hU.le hc1.le).trans hcap, ?_⟩
    rw [P.energyAt_eq_ofReal hl hU' hu hsu]
    exact ENNReal.ofReal_le_ofReal hsmallE.le
  have hcmp := hmin _ _ hF
  let L := ∑' k, max (U * P.a k - t k) 0
  have hL : 0 ≤ L := tsum_nonneg (fun _ => le_max_right _ _)
  have hLs : (∑' k, max (c * U * P.a k - c * t k) 0) = c * L := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    rw [show c * U * P.a k - c * t k = c * (U * P.a k - t k) by ring]
    simpa only [mul_zero] using (mul_max_of_nonneg (U * P.a k - t k) 0 hc.le).symm
  unfold DAt at hcmp
  rw [hLs, div_le_div_iff₀ (by linarith) (by linarith)] at hcmp
  have hB : 0 < U * P.piMinus + L := add_pos_of_pos_of_nonneg (mul_pos hU P.piMinus_pos) hL
  nlinarith [mul_pos (sub_pos.mpr hc1) hB]

lemma relaxed_no_slack {lam Tmax M : ℝ} (hl : 0 < lam) (hP : P.RidgeInfeasible lam M)
    {t s : ℕ → ℝ} {U W : ℝ} (ht : P.IsOptimalRelaxed lam Tmax M t U)
    (hs : P.FeasibleRelaxed lam Tmax M s W) (hD : P.DAt W s ≤ P.DAt U t) :
    P.energyAt lam W s = ENNReal.ofReal (M ^ 2) :=
  P.saturationRelaxed hl hP ⟨hs, fun v V hF => hD.trans (ht.2 v V hF)⟩

lemma relaxed_slope_nonneg {lam Tmax M U V : ℝ} (hl : 0 < lam)
    (hP : P.RidgeInfeasible lam M) {t v : ℕ → ℝ}
    (hopt : P.IsOptimalRelaxed lam Tmax M t U) (hv : Summable v)
    (hpath : ∀ᶠ e : ℝ in 𝓝[>] 0,
      (∀ k, 0 ≤ t k + e * v k) ∧ t 0 + e * v 0 = 0 ∧
      mass (fun k => t k + e * v k) ≤ U + e * V ∧ U + e * V ≤ Tmax ∧
      P.DAt (U + e * V) (fun k => t k + e * v k) ≤ P.DAt U t) :
    0 ≤ ∑' k, P.ridgeSlope lam U t v V k := by
  by_contra! hneg
  have ht := hopt.1.1
  have hs := hopt.1.2.1
  have hU := (P.relaxed_mass_pos hP hopt.1).le
  have hpos : ∀ᶠ e : ℝ in 𝓝[>] 0, (∀ k, 0 ≤ t k + e * v k) ∧ 0 ≤ U + e * V :=
    hpath.mono (fun e he => ⟨he.1, (mass_nonneg he.1).trans he.2.2.1⟩)
  obtain ⟨e, he, hlt⟩ := (hpath.and (P.energyAtReal_eventually_lt hl hU ht hs hv hpos hneg)).exists
  have hu := hs.add (hv.mul_left e)
  have hU' := (mass_nonneg he.1).trans he.2.2.1
  have hE : P.energyAt lam (U + e * V) (fun k => t k + e * v k) <
      ENNReal.ofReal (M ^ 2) := by
    rw [P.energyAt_eq_ofReal hl hU' he.1 hu, ← P.saturationRelaxed hl hP hopt,
      P.energyAt_eq_ofReal hl hU ht hs]
    exact (ENNReal.ofReal_lt_ofReal_iff'.mpr
      ⟨hlt, hlt.trans_le' (tsum_nonneg (fun k => sq_nonneg _))⟩)
  exact hE.ne (P.relaxed_no_slack hl hP hopt
    ⟨he.1, hu, he.2.1, he.2.2.1, he.2.2.2.1, hE.le⟩ he.2.2.2.2)

end Picard.H0.Model
