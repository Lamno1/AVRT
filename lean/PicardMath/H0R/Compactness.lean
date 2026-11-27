import PicardMath.H0R.Energy

/-! Coordinate compactness with a separate limit for the total mass. -/

open Filter Topology Set
open scoped ENNReal

noncomputable section

namespace Picard.H0.Model

variable (P : Model)

/-- Energy at a prescribed total mass, which can include mass lost along a sequence. -/
def energyAt (lam T : ℝ) (t : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal (((t k - P.d k) / (P.p k + t k + lam * (1 + T))) ^ 2)

/-- TV expressed by the negative parts, using the prescribed total mass. -/
def DAt (T : ℝ) (t : ℕ → ℝ) : ℝ :=
  (T * P.piMinus + ∑' k, max (T * P.a k - t k) 0) / (1 + T)

lemma energyAt_mass (lam : ℝ) (t : ℕ → ℝ) :
    P.energyAt lam (mass t) t = P.energyR lam t := rfl

lemma energyAt_zero (T : ℝ) (t : ℕ → ℝ) :
    P.energyAt 0 T t = P.energy t := by simp [energyAt, energy, hfun]

lemma DAt_mass {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hs : Summable t) :
    P.DAt (mass t) t = P.D t := by
  unfold DAt D
  rw [P.H_eq_mass_piMinus_add_L ht hs]
  rfl

lemma coord_subseq_with_mass {Tmax : ℝ} {tot : ℕ → ℝ} {t : ℕ → ℕ → ℝ}
    (hF : ∀ j, (∀ n, 0 ≤ t j n) ∧ Summable (t j) ∧ t j 0 = 0 ∧
      mass (t j) ≤ tot j ∧ tot j ≤ Tmax) :
    ∃ (ts : ℕ → ℝ) (U : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ n, Tendsto (fun j => t (φ j) n) atTop (𝓝 (ts n))) ∧
      Tendsto (fun j => tot (φ j)) atTop (𝓝 U) ∧
      (∀ n, 0 ≤ ts n) ∧ Summable ts ∧ ts 0 = 0 ∧ mass ts ≤ U ∧ U ≤ Tmax := by
  let K : Set ((ℕ → ℝ) × ℝ) := (Set.pi univ fun _ => Icc 0 Tmax) ×ˢ Icc 0 Tmax
  have hK : IsCompact K := (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc
  have hmem : ∀ j, (t j, tot j) ∈ K := fun j =>
    ⟨fun n _ => ⟨(hF j).1 n,
      (coord_le_mass (hF j).1 (hF j).2.1 n).trans
        ((hF j).2.2.2.1.trans (hF j).2.2.2.2)⟩,
      (mass_nonneg (hF j).1).trans (hF j).2.2.2.1, (hF j).2.2.2.2⟩
  obtain ⟨⟨ts, U⟩, hmem, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  have hc (n : ℕ) : Tendsto (fun j => t (φ j) n) atTop (𝓝 (ts n)) :=
    ((continuous_apply n).tendsto ts).comp ((continuous_fst.tendsto _).comp hlim)
  have hm : Tendsto (fun j => tot (φ j)) atTop (𝓝 U) :=
    (continuous_snd.tendsto _).comp hlim
  have hn (n : ℕ) : 0 ≤ ts n := (hmem.1 n (mem_univ n)).1
  have hpart (N : ℕ) : ∑ n ∈ Finset.range N, ts n ≤ U :=
    le_of_tendsto_of_tendsto' (tendsto_finsetSum _ (fun n _ => hc n)) hm
      (fun j => ((hF (φ j)).2.1.sum_le_tsum _ (fun n _ => (hF (φ j)).1 n)).trans
        (hF (φ j)).2.2.2.1)
  have hz : ts 0 = 0 := tendsto_nhds_unique (hc 0) (by
    simp only [(hF _).2.2.1]
    exact tendsto_const_nhds)
  exact ⟨ts, U, φ, hφ, hc, hm, hn, summable_of_sum_range_le hn hpart, hz,
    Real.tsum_le_of_sum_range_le hn hpart, hmem.2.2⟩

lemma ridge_coord_subseq {Tmax M : ℝ} {lams : ℕ → ℝ} {t : ℕ → ℕ → ℝ}
    (hF : ∀ j, P.FeasibleR (lams j) Tmax M (t j)) :
    ∃ (ts : ℕ → ℝ) (U : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ n, Tendsto (fun j => t (φ j) n) atTop (𝓝 (ts n))) ∧
      Tendsto (fun j => mass (t (φ j))) atTop (𝓝 U) ∧
      (∀ n, 0 ≤ ts n) ∧ Summable ts ∧ ts 0 = 0 ∧ mass ts ≤ U ∧ U ≤ Tmax :=
  coord_subseq_with_mass (fun j => ⟨(hF j).1, (hF j).2.1, (hF j).2.2.1,
    le_rfl, (hF j).2.2.2.1⟩)

lemma energyAt_le_of_coord {lam U M : ℝ} (hlam : 0 ≤ lam) (hU : 0 ≤ U)
    {lams tot : ℕ → ℝ} {t : ℕ → ℕ → ℝ} {ts : ℕ → ℝ} (hn : ∀ n, 0 ≤ ts n)
    (hl : Tendsto lams atTop (𝓝 lam)) (hm : Tendsto tot atTop (𝓝 U))
    (hc : ∀ n, Tendsto (fun j => t j n) atTop (𝓝 (ts n)))
    (hE : ∀ j, P.energyAt (lams j) (tot j) (t j) ≤ ENNReal.ofReal (M ^ 2)) :
    P.energyAt lam U ts ≤ ENNReal.ofReal (M ^ 2) := by
  unfold energyAt
  apply ENNReal.tsum_le_of_sum_range_le
  intro N
  have hf (n : ℕ) : Tendsto (fun j => ENNReal.ofReal
      (((t j n - P.d n) / (P.p n + t j n + lams j * (1 + tot j))) ^ 2)) atTop
      (𝓝 (ENNReal.ofReal (((ts n - P.d n) / (P.p n + ts n + lam * (1 + U))) ^ 2))) := by
    have hden : 0 < P.p n + ts n + lam * (1 + U) :=
      add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (P.p_pos n) (hn n))
        (mul_nonneg hlam (by linarith))
    have htop := (hc n).sub tendsto_const_nhds (b := P.d n)
    have hbot := (tendsto_const_nhds (x := P.p n)).add (hc n) |>.add
      (hl.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hm))
    exact (ENNReal.continuous_ofReal.tendsto _).comp ((htop.div hbot hden.ne').pow 2)
  refine le_of_tendsto' (tendsto_finsetSum _ (fun n _ => hf n)) (fun j => ?_)
  exact (ENNReal.sum_le_tsum _).trans (hE j)

lemma DAt_tendsto_DAt {Tmax U : ℝ} {tot : ℕ → ℝ} {t : ℕ → ℕ → ℝ} {ts : ℕ → ℝ}
    (hU : 0 ≤ U) (hT : 0 ≤ Tmax) (htot : ∀ j, tot j ≤ Tmax)
    (hn : ∀ j n, 0 ≤ t j n) (hm : Tendsto tot atTop (𝓝 U))
    (hc : ∀ n, Tendsto (fun j => t j n) atTop (𝓝 (ts n))) :
    Tendsto (fun j => P.DAt (tot j) (t j)) atTop (𝓝 (P.DAt U ts)) := by
  have hneg : Tendsto (fun j => ∑' n, max (tot j * P.a n - t j n) 0) atTop
      (𝓝 (∑' n, max (U * P.a n - ts n) 0)) := by
    apply tendsto_tsum_of_dominated_convergence (bound := fun n => Tmax * P.a n)
      (P.a_summable.mul_left _)
    · intro n
      exact ((hm.mul tendsto_const_nhds).sub (hc n)).max tendsto_const_nhds
    · refine Eventually.of_forall (fun j n => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      apply max_le
      · have h := mul_le_mul_of_nonneg_right (htot j) (P.a_nonneg n)
        linarith [hn j n]
      · exact mul_nonneg hT (P.a_nonneg n)
  exact ((hm.mul tendsto_const_nhds).add hneg).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add hm) (by linarith)

lemma D_tendsto_DAt {lams : ℕ → ℝ} {Tmax M U : ℝ} {t : ℕ → ℕ → ℝ} {ts : ℕ → ℝ}
    (hU : 0 ≤ U) (hF : ∀ j, P.FeasibleR (lams j) Tmax M (t j))
    (hm : Tendsto (fun j => mass (t j)) atTop (𝓝 U))
    (hc : ∀ n, Tendsto (fun j => t j n) atTop (𝓝 (ts n))) :
    Tendsto (fun j => P.D (t j)) atTop (𝓝 (P.DAt U ts)) := by
  simp only [← P.DAt_mass (hF _).1 (hF _).2.1]
  exact P.DAt_tendsto_DAt hU ((mass_nonneg (hF 0).1).trans (hF 0).2.2.2.1)
    (fun j => (hF j).2.2.2.1) (fun j => (hF j).1) hm hc

lemma DAt_ge_D {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hs : Summable t) {U : ℝ}
    (hU : mass t ≤ U) (hD : P.DAt U t < P.piMinus) :
    P.D t ≤ P.DAt U t ∧ (P.DAt U t ≤ P.D t → mass t = U) := by
  have hT := mass_nonneg ht
  have hU0 := hT.trans hU
  have hLsum : Summable (fun n => max (U * P.a n - t n) 0) :=
    Summable.of_nonneg_of_le (fun n => le_max_right _ _)
      (fun n => max_le (sub_le_self _ (ht n)) (mul_nonneg hU0 (P.a_nonneg n)))
      (P.a_summable.mul_left _)
  have hL : P.L t ≤ ∑' n, max (U * P.a n - t n) 0 :=
    (P.neg_summable ht).tsum_le_tsum
      (fun n => max_le_max_right _
        (sub_le_sub_right (mul_le_mul_of_nonneg_right hU (P.a_nonneg n)) _))
      hLsum
  have hB : U * P.piMinus + (∑' n, max (U * P.a n - t n) 0) =
      P.DAt U t * (1 + U) := by
    unfold DAt
    rw [div_mul_cancel₀ _ (show 1 + U ≠ 0 by linarith)]
  have hkey : P.D t * (1 + mass t) ≤ P.DAt U t * (1 + mass t) -
      (U - mass t) * (P.piMinus - P.DAt U t) := by
    have hH : P.D t * (1 + mass t) = P.H t := by
      unfold D
      rw [div_mul_cancel₀ _ (show 1 + mass t ≠ 0 by linarith)]
    rw [hH, P.H_eq_mass_piMinus_add_L ht hs]
    linarith [show P.DAt U t * (1 + mass t) - (U - mass t) * (P.piMinus - P.DAt U t) =
      P.DAt U t * (1 + U) - (U - mass t) * P.piMinus by ring]
  have h1 : 0 < 1 + mass t := by linarith
  constructor
  · apply (mul_le_mul_iff_left₀ h1).mp
    exact hkey.trans (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hU) (sub_nonneg.mpr hD.le)))
  · intro h
    by_contra! hne
    have hstrict := mul_pos (sub_pos.mpr (lt_of_le_of_ne hU hne)) (sub_pos.mpr hD)
    linarith [mul_le_mul_of_nonneg_right h h1.le]

end Picard.H0.Model
