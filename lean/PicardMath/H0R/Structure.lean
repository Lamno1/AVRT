import PicardMath.H0R.Energy

/-! Saturation and strict interior structure of fixed-ridge optimizers. -/

open Filter Topology Set
open scoped ENNReal

noncomputable section

namespace Picard.H0.Model

variable (P : Model)

lemma energyR_eq_ofReal {lam : ℝ} (hlam : 0 < lam) {t : ℕ → ℝ}
    (ht : ∀ k, 0 ≤ t k) (hs : Summable t) :
    P.energyR lam t = ENNReal.ofReal (∑' k, P.fR lam t k ^ 2) :=
  (ENNReal.ofReal_tsum_of_nonneg (fun k => sq_nonneg (P.fR lam t k))
    (P.summable_fR_sq hlam ht hs)).symm

lemma mass_pos_of_ridgeInfeasible {lam Tmax M : ℝ} {t : ℕ → ℝ}
    (hP : P.RidgeInfeasible lam M) (ht : P.FeasibleR lam Tmax M t) : 0 < mass t := by
  refine lt_of_le_of_ne (mass_nonneg ht.1) (fun heq => ?_)
  have hz : HasSum t 0 := heq ▸ ht.2.1.hasSum
  have ht0 : t = 0 := (hasSum_zero_iff_of_nonneg ht.1).mp hz
  exact (not_le_of_gt hP) (ht0 ▸ ht.2.2.2.2)

private lemma scale_mass (c : ℝ) (t : ℕ → ℝ) : mass (fun k => c * t k) = c * mass t := by
  simp only [mass, tsum_mul_left]

private lemma H_scale (c : ℝ) (t : ℕ → ℝ) (hc : 0 ≤ c) :
    P.H (fun k => c * t k) = c * P.H t := by
  unfold H
  rw [scale_mass, ← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [show c * t k - c * mass t * P.a k = c * (t k - mass t * P.a k) by ring]
  simpa only [mul_zero] using (mul_max_of_nonneg (t k - mass t * P.a k) 0 hc).symm

private lemma energyR_scale_tendsto {lam : ℝ} (hlam : 0 < lam)
    {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hs : Summable t) :
    Tendsto (fun c : ℝ => P.energyR lam (fun k => c * t k)) (𝓝[<] 1) (𝓝 (P.energyR lam t)) := by
  have hlim : Tendsto (fun c : ℝ => ∑' k, P.fR lam (fun n => c * t n) k ^ 2)
      (𝓝[<] 1) (𝓝 (∑' k, P.fR lam t k ^ 2)) := by
    let b : ℕ → ℝ := fun k => (t k + P.d k) / lam
    have hb : Summable b := (hs.add P.summable_dR).div_const lam
    have hb0 (k : ℕ) : 0 ≤ b k := div_nonneg (add_nonneg (ht k) (P.d_pos k).le) hlam.le
    refine tendsto_tsum_of_dominated_convergence (bound := fun k => (∑' i, b i) * b k)
      (hb.mul_left _) ?_ ?_
    · intro k
      have hdiv : ContinuousAt
          (fun c : ℝ => (c * t k - P.d k) / (P.p k + c * t k + lam * (1 + c * mass t))) 1 := by
        refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
        simpa only [one_mul] using (P.fR_denom_pos hlam.le ht k).ne'
      have h := (hdiv.fun_pow 2).continuousWithinAt (s := Iio 1) |>.tendsto
      simpa only [Pi.pow_apply, fR, mass, tsum_mul_left, one_mul] using h
    · filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Iio 1),
        nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with c hc hc0
      intro k
      have hnon (n : ℕ) : 0 ≤ c * t n := mul_nonneg hc0.le (ht n)
      have hden := P.fR_denom_pos hlam.le hnon k
      have hden_le : lam ≤ P.p k + c * t k + lam * (1 + mass (fun n => c * t n)) := by
        nlinarith [(P.p_pos k).le, hnon k, mul_nonneg hlam.le (mass_nonneg hnon)]
      have hct : c * t k ≤ t k := mul_le_of_le_one_left (ht k) hc.le
      have hq : |P.fR lam (fun n => c * t n) k| ≤ b k := by
        rw [fR, abs_div, abs_of_pos hden]
        exact (div_le_div_of_nonneg_left (abs_nonneg _) hlam hden_le).trans
          (div_le_div_of_nonneg_right (abs_le.mpr
            ⟨by linarith [hnon k], by linarith [(P.d_pos k).le]⟩) hlam.le)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      calc
        _ ≤ b k ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hq 2
        _ ≤ _ := by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right (hb.le_tsum k (fun i _ => hb0 i)) (hb0 k)
  rw [P.energyR_eq_ofReal hlam ht hs]
  refine ((ENNReal.continuous_ofReal.tendsto _).comp hlim).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with c hc
  exact (P.energyR_eq_ofReal hlam (fun k => mul_nonneg hc.le (ht k)) (hs.mul_left c)).symm

theorem saturationR {lam Tmax M : ℝ} (hlam : 0 < lam) (_hM : 1 ≤ M) (_hT : P.S ≤ Tmax)
    (hP : P.RidgeInfeasible lam M) {t : ℕ → ℝ} (ht : P.IsOptimalR lam Tmax M t) :
    P.energyR lam t = ENNReal.ofReal (M ^ 2) := by
  have hmass := P.mass_pos_of_ridgeInfeasible hP ht.1
  obtain ⟨⟨hn, hs, hz, hcap, hE⟩, hopt⟩ := ht
  by_contra hne
  have hlt := lt_of_le_of_ne hE hne
  have hevent : ∀ᶠ c : ℝ in 𝓝[<] 1,
      (c ∈ Ioo 0 1) ∧ P.energyR lam (fun k => c * t k) < ENNReal.ofReal (M ^ 2) := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)),
      self_mem_nhdsWithin (a := (1 : ℝ)) (s := Iio 1),
      (P.energyR_scale_tendsto hlam hn hs).eventually (Iio_mem_nhds hlt)] with c hc0 hc1 he
    exact ⟨⟨hc0, hc1⟩, he⟩
  obtain ⟨c, hc, he⟩ := hevent.exists
  have hu (k : ℕ) : 0 ≤ c * t k := mul_nonneg hc.1.le (hn k)
  have hm := scale_mass c t
  have hfeas : P.FeasibleR lam Tmax M (fun k => c * t k) :=
    ⟨hu, hs.mul_left _, by simp [hz], hm ▸
      (mul_le_of_le_one_left hmass.le hc.2.le).trans hcap, he.le⟩
  have hcmp := hopt _ hfeas
  unfold D at hcmp
  rw [P.H_scale c t hc.1.le, hm] at hcmp
  rw [div_le_div_iff₀ (by linarith) (by linarith [mul_nonneg hc.1.le hmass.le])] at hcmp
  nlinarith [mul_pos (sub_pos.mpr hc.2) (P.H_pos hn hs hmass)]

private lemma update_mass {t : ℕ → ℝ} (hs : Summable t) (k : ℕ) (e : ℝ) :
    Summable (Function.update t k (t k + e)) ∧
      mass (Function.update t k (t k + e)) = mass t + e := by
  obtain ⟨hu, hm⟩ := tsum_one_point (g := Function.update t k (t k + e)) hs
    (fun _ hn => Function.update_of_ne hn _ _)
  refine ⟨hu, ?_⟩
  simpa only [mass, Function.update_self, add_sub_cancel_left] using hm

/-- The mode-zero gain controls the possible quadratic loss at the edited mode. -/
private lemma energyR_update_le {lam : ℝ} (hlam : 0 < lam) {t : ℕ → ℝ}
    (ht : ∀ k, 0 ≤ t k) (hs : Summable t) (hz : t 0 = 0)
    {k : ℕ} (hk : k ≠ 0) (hkd : t k ≤ P.d k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e < δ →
      P.energyR lam (Function.update t k (t k + e)) ≤ P.energyR lam t := by
  let B := P.p 0 + lam * (1 + mass t)
  have hB : 0 < B := by
    simpa only [B, hz, add_zero] using P.fR_denom_pos hlam.le ht 0
  let c := P.p 0 ^ 2 * (2 * B * lam) / (B ^ 2 * (B + lam) ^ 2)
  have hc : 0 < c := by
    dsimp [c]
    positivity [P.p_pos 0]
  refine ⟨min 1 (c * lam ^ 2), lt_min zero_lt_one (by positivity), ?_⟩
  intro e he hδ
  have he1 := hδ.trans_le (min_le_left _ _)
  have hec := hδ.trans_le (min_le_right _ _)
  let u := Function.update t k (t k + e)
  have hu_at : u k = t k + e := Function.update_self _ _ _
  have hu_ne (n : ℕ) (hn : n ≠ k) : u n = t n := Function.update_of_ne hn _ _
  have hu0 : u 0 = 0 := (hu_ne 0 hk.symm).trans hz
  have hu (n : ℕ) : 0 ≤ u n := by
    by_cases hn : n = k
    · subst hn
      rw [hu_at]
      exact add_nonneg (ht _) he.le
    · rw [hu_ne n hn]
      exact ht n
  obtain ⟨hus, hm⟩ : Summable u ∧ mass u = mass t + e := update_mass hs k e
  have hB' : 0 < B + lam * e := by positivity
  have h0 : P.fR lam u 0 ^ 2 + c * e ≤ P.fR lam t 0 ^ 2 := by
    rw [P.fR_zero_index lam hu0, P.fR_zero_index lam hz, hm]
    change (-P.p 0 / (P.p 0 + lam * (1 + (mass t + e)))) ^ 2 + c * e ≤
      (-P.p 0 / B) ^ 2
    rw [show P.p 0 + lam * (1 + (mass t + e)) = B + lam * e by dsimp [B]; ring]
    have hden : B ^ 2 * (B + lam * e) ^ 2 ≤ B ^ 2 * (B + lam) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg B)
      apply pow_le_pow_left₀ hB'.le _ 2
      exact add_le_add_right (mul_le_of_le_one_right hlam.le he1.le) B
    have hdiff : (-P.p 0 / B) ^ 2 - (-P.p 0 / (B + lam * e)) ^ 2 =
        (P.p 0 ^ 2 * (2 * B * lam * e + (lam * e) ^ 2)) /
          (B ^ 2 * (B + lam * e) ^ 2) := by
      field_simp [hB.ne', hB'.ne']
      ring
    apply le_sub_iff_add_le'.mp
    rw [hdiff]
    calc
      c * e = (P.p 0 ^ 2 * (2 * B * lam * e)) / (B ^ 2 * (B + lam) ^ 2) := by
        dsimp [c]
        ring
      _ ≤ (P.p 0 ^ 2 * (2 * B * lam * e)) / (B ^ 2 * (B + lam * e) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _))
        (by positivity)
  have hdelta : lam ≤ P.p k + u k + lam * (1 + mass u) := by
    nlinarith [(P.p_pos k).le, hu k, mul_nonneg hlam.le (mass_nonneg hu)]
  have hkE : P.fR lam u k ^ 2 ≤ P.fR lam t k ^ 2 + c * e := by
    rw [fR, fR, div_pow, div_pow]
    have hdu := P.fR_denom_pos hlam.le hu k
    have hdt := P.fR_denom_pos hlam.le ht k
    have hden : P.p k + t k + lam * (1 + mass t) ≤
        P.p k + u k + lam * (1 + mass u) := by
      rw [hu_at, hm]
      nlinarith [mul_nonneg hlam.le he.le]
    calc
      _ ≤ ((t k - P.d k) ^ 2 + e ^ 2) / (P.p k + u k + lam * (1 + mass u)) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        rw [hu_at]
        nlinarith [mul_nonneg (sub_nonneg.mpr hkd) he.le]
      _ ≤ _ := by
        rw [add_div]
        apply add_le_add
        · exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (pow_le_pow_left₀ hdt.le hden 2)
        · refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (pow_le_pow_left₀ hlam.le hdelta 2)).trans ?_
          apply (div_le_iff₀ (by positivity : 0 < lam ^ 2)).mpr
          nlinarith [mul_nonneg he.le (sub_nonneg.mpr hec.le)]
  have hother (n : ℕ) (hn : n ≠ k) : P.fR lam u n ^ 2 ≤ P.fR lam t n ^ 2 := by
    rw [fR, fR, div_pow, div_pow, hu_ne n hn, hm]
    have hdt := P.fR_denom_pos hlam.le ht n
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_left₀ hdt.le (by nlinarith [mul_nonneg hlam.le he.le]) 2)
  let g := Function.update (Function.update (fun n => P.fR lam t n ^ 2)
    0 (P.fR lam u 0 ^ 2)) k (P.fR lam u k ^ 2)
  obtain ⟨hg, hsum⟩ := tsum_two_point (g := g) hk.symm (P.summable_fR_sq hlam ht hs)
    (fun n hn0 hnk => by simp [g, hn0, hnk])
  have hle := (P.summable_fR_sq hlam hu hus).tsum_le_tsum (g := g) (fun n => by
    by_cases hnk : n = k
    · subst hnk
      simp [g]
    by_cases hn0 : n = 0
    · subst hn0
      simp [g, hk.symm]
    simpa [g, hn0, hnk] using hother n hnk) hg
  rw [hsum] at hle
  simp only [g, Function.update_self, Function.update_of_ne hk.symm] at hle
  rw [P.energyR_eq_ofReal hlam hu hus, P.energyR_eq_ofReal hlam ht hs]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem inactiveR_over_interior {lam Tmax M : ℝ} (hlam : 0 < lam) (_hM : 1 ≤ M)
    (_hT : P.S ≤ Tmax) (hP : P.RidgeInfeasible lam M) {t : ℕ → ℝ}
    (ht : P.IsOptimalR lam Tmax M t) (hcap : mass t < Tmax)
    {k : ℕ} (hk : k ≠ 0) (hin : t k < mass t * P.a k) : P.d k < t k := by
  by_contra! hkd
  have hmass := P.mass_pos_of_ridgeInfeasible hP ht.1
  obtain ⟨⟨hn, hs, hz, -, hE⟩, hopt⟩ := ht
  obtain ⟨δ, hδ, henergy⟩ := P.energyR_update_le hlam hn hs hz hk hkd
  let e := min (min δ (Tmax - mass t)) (mass t * P.a k - t k) / 2
  have he0 := lt_min (lt_min hδ (sub_pos.mpr hcap)) (sub_pos.mpr hin)
  have he : 0 < e := half_pos he0
  have heδ : e < δ := (half_lt_self he0).trans_le
    ((min_le_left _ _).trans (min_le_left _ _))
  have heT : e < Tmax - mass t := (half_lt_self he0).trans_le
    ((min_le_left _ _).trans (min_le_right _ _))
  have hek : e < mass t * P.a k - t k := (half_lt_self he0).trans_le (min_le_right _ _)
  let u := Function.update t k (t k + e)
  obtain ⟨hus, hm⟩ : Summable u ∧ mass u = mass t + e := update_mass hs k e
  have hu (n : ℕ) : 0 ≤ u n := by
    by_cases hnk : n = k
    · subst hnk
      simpa [u] using add_nonneg (hn _) he.le
    · simpa [u, hnk] using hn n
  have hH : P.H u ≤ P.H t := by
    apply (P.pos_summable hu hus).tsum_le_tsum _ (P.pos_summable hn hs)
    intro n
    rw [hm]
    by_cases hnk : n = k
    · subst hnk
      change max (Function.update t n (t n + e) n - (mass t + e) * P.a n) 0 ≤ _
      rw [Function.update_self, max_eq_right (by nlinarith [mul_nonneg he.le (P.a_nonneg n)])]
      exact le_max_right _ _
    · simp only [u, Function.update_of_ne hnk]
      exact max_le_max_right _ (by nlinarith [mul_nonneg he.le (P.a_nonneg n)])
  have hf : P.FeasibleR lam Tmax M u :=
    ⟨hu, hus, by simpa [u, hk.symm] using hz, by rw [hm]; linarith, (henergy e he heδ).trans hE⟩
  have hcmp := hopt u hf
  unfold D at hcmp
  rw [hm, div_le_div_iff₀ (by linarith) (by linarith)] at hcmp
  nlinarith [mul_pos he (P.H_pos hn hs hmass), mul_nonneg (sub_nonneg.mpr hH)
    (show 0 ≤ 1 + mass t by linarith)]

theorem allPosR_interior {lam Tmax M : ℝ} (hlam : 0 < lam) (hM : 1 ≤ M)
    (hT : P.S ≤ Tmax) (hP : P.RidgeInfeasible lam M) {t : ℕ → ℝ}
    (ht : P.IsOptimalR lam Tmax M t) (hcap : mass t < Tmax) :
    ∀ k, k ≠ 0 → 0 < t k := by
  intro k hk
  by_contra! hz
  have hin : t k < mass t * P.a k :=
    hz.trans_lt (mul_pos (P.mass_pos_of_ridgeInfeasible hP ht.1) (P.a_pos hk))
  exact (not_lt_of_ge hz)
    ((P.d_pos k).trans (P.inactiveR_over_interior hlam hM hT hP ht hcap hk hin))

end Picard.H0.Model
