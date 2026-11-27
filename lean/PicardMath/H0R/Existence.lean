import PicardMath.H0R.Exclusion

/-! Attainment, no mass escape, and the sign rule for the fixed-ridge program. -/

open Filter Topology
open scoped ENNReal

noncomputable section

namespace Picard.H0.Model

variable (P : Model)

lemma relaxed_mass_eq {lam Tmax M U : ℝ} (hl : 0 < lam) (hM : 1 ≤ M)
    (hT : P.S ≤ Tmax) {t : ℕ → ℝ} (ht : P.IsOptimalRelaxed lam Tmax M t U) :
    mass t = U := by
  have hm := ht.1.2.2.2.1
  by_cases hP : P.RidgeInfeasible lam M
  · refine le_antisymm hm (le_of_not_gt fun hesc => ?_)
    exact P.relaxed_exclude_source hl hM hT hP ht
      (fun k hk => P.relaxed_ge_d_of_escape hl hP ht hesc hk) (Or.inl hesc)
  · have hm0 : mass (0 : ℕ → ℝ) = 0 := by simp [mass]
    have hzero : P.FeasibleR lam Tmax M 0 :=
      ⟨fun _ => le_rfl, summable_zero, rfl, hm0.symm ▸ P.S_pos.le.trans hT, le_of_not_gt hP⟩
    have hz := ht.2 0 (mass 0) (P.feasibleRelaxed_of_feasibleR hzero)
    rw [hm0, show P.DAt 0 0 = 0 by simp [DAt]] at hz
    have hU0 := (mass_nonneg ht.1.1).trans hm
    have hprior := (P.DAt_ge_mass_prior U hU0).trans hz
    rw [div_le_iff₀ (by linarith), zero_mul] at hprior
    have hU : U = 0 :=
      le_antisymm (le_of_not_gt fun h => (mul_pos h P.piMinus_pos).not_ge hprior) hU0
    exact le_antisymm hm (hU ▸ mass_nonneg ht.1.1)

lemma isOptimalR_of_relaxed {lam Tmax M : ℝ} {t : ℕ → ℝ}
    (ht : P.IsOptimalRelaxed lam Tmax M t (mass t)) : P.IsOptimalR lam Tmax M t := by
  have hF := P.feasibleR_of_feasibleRelaxed ht.1
  refine ⟨hF, fun s hs => ?_⟩
  simpa only [P.DAt_mass hF.1 hF.2.1, P.DAt_mass hs.1 hs.2.1] using
    ht.2 s (mass s) (P.feasibleRelaxed_of_feasibleR hs)

theorem exists_optimalR {lam Tmax M : ℝ} (hlam : 0 < lam) (hM : 1 ≤ M) (hT : P.S ≤ Tmax) :
    ∃ t, P.IsOptimalR lam Tmax M t := by
  obtain ⟨t, U, hopt⟩ := P.exists_optimalRelaxed hlam.le hM hT
  exact ⟨t, P.isOptimalR_of_relaxed ((P.relaxed_mass_eq hlam hM hT hopt).symm ▸ hopt)⟩

lemma isOptimalRelaxed_of_optimalR {lam Tmax M : ℝ} (hl : 0 < lam) (hM : 1 ≤ M)
    (hT : P.S ≤ Tmax) {t : ℕ → ℝ} (ht : P.IsOptimalR lam Tmax M t) :
    P.IsOptimalRelaxed lam Tmax M t (mass t) := by
  obtain ⟨s, U, hopt⟩ := P.exists_optimalRelaxed hl.le hM hT
  have hm := P.relaxed_mass_eq hl hM hT hopt
  rw [← hm] at hopt
  have hs := P.isOptimalR_of_relaxed hopt
  refine ⟨P.feasibleRelaxed_of_feasibleR ht.1, fun v V hF => ?_⟩
  have hle := ht.2 s hs.1
  rw [← P.DAt_mass ht.1.1 ht.1.2.1, ← P.DAt_mass hs.1.1 hs.1.2.1] at hle
  exact hle.trans (hopt.2 v V hF)

theorem optimizerR_subseq_l1 {lam Tmax M : ℝ} (hlam : 0 < lam) (hM : 1 ≤ M)
    (hT : P.S ≤ Tmax) {t : ℕ → ℕ → ℝ} (hfeas : ∀ j, P.FeasibleR lam Tmax M (t j))
    (hmin : Tendsto (fun j => P.D (t j)) atTop (nhds (P.alphaR lam Tmax M))) :
    ∃ (φ : ℕ → ℕ) (ts : ℕ → ℝ), StrictMono φ ∧ P.IsOptimalR lam Tmax M ts ∧
      Tendsto (fun j => ∑' n, |t (φ j) n - ts n|) atTop (nhds 0) := by
  obtain ⟨ts, U, φ, hφ, hc, hm, hF, hD⟩ :=
    P.relaxed_subseq hlam.le (fun j => P.feasibleRelaxed_of_feasibleR (hfeas j))
  simp only [P.DAt_mass (hfeas _).1 (hfeas _).2.1] at hD
  have heq := tendsto_nhds_unique hD (hmin.comp hφ.tendsto_atTop)
  obtain ⟨s, hs⟩ := P.exists_optimalR hlam hM hT
  have hrs := P.isOptimalRelaxed_of_optimalR hlam hM hT hs
  have hopt : P.IsOptimalRelaxed lam Tmax M ts U := by
    refine ⟨hF, fun v V hv => ?_⟩
    rw [heq]
    have hval := P.alphaR_le_D hs.1
    rw [← P.DAt_mass hs.1.1 hs.1.2.1] at hval
    exact hval.trans (hrs.2 v V hv)
  have hm' := P.relaxed_mass_eq hlam hM hT hopt
  rw [← hm'] at hopt hm
  exact ⟨φ, ts, hφ, P.isOptimalR_of_relaxed hopt,
    l1_of_coord_mass (fun j => (hfeas (φ j)).1) (fun j => (hfeas (φ j)).2.1)
      hF.1 hF.2.1 hc hm⟩

theorem activeR_lt_d {lam Tmax M : ℝ} (hlam : 0 < lam) (hM : 1 ≤ M) (hT : P.S ≤ Tmax)
    (hP : P.RidgeInfeasible lam M) {t : ℕ → ℝ} (ht : P.IsOptimalR lam Tmax M t)
    {k : ℕ} (hk : k ≠ 0) (hact : mass t * P.a k < t k) : t k < P.d k := by
  have ho := P.isOptimalRelaxed_of_optimalR hlam hM hT ht
  refine lt_of_le_of_ne (P.relaxed_active_le_d hlam hP ho hact) (fun heq => ?_)
  exact P.relaxed_exclude_source hlam hM hT hP ho
    (fun j hj => P.relaxed_ge_d_of_active_eq hlam hP ho hk hact heq hj)
    (Or.inr ⟨k, hact, heq⟩)

theorem inactiveR_over {lam Tmax M : ℝ} (hlam : 0 < lam) (hM : 1 ≤ M) (hT : P.S ≤ Tmax)
    (hP : P.RidgeInfeasible lam M) {t : ℕ → ℝ} (ht : P.IsOptimalR lam Tmax M t)
    {k : ℕ} (hk : k ≠ 0) (hin : t k < mass t * P.a k) : P.d k < t k := by
  rcases ht.1.2.2.2.1.lt_or_eq with hcap | hcap
  · exact P.inactiveR_over_interior hlam hM hT hP ht hcap hk hin
  by_contra! hkd
  have hm := P.mass_pos_of_ridgeInfeasible hP ht.1
  obtain ⟨j, hj⟩ := P.exists_strictActiveR ht.1.1 ht.1.2.1 hm
  have hj0 : j ≠ 0 := by rintro rfl; simp [P.a_zero, ht.1.2.2.1] at hj
  have hjd := P.activeR_lt_d hlam hM hT hP ht hj0 hj
  obtain ⟨i, hid⟩ : ∃ i, P.dd i < t i := by
    by_contra! h
    have hsum := P.dd_summable.sub ht.1.2.1
    have hle := hsum.le_tsum j (fun n _ => sub_nonneg.mpr (h n))
    rw [P.dd_summable.tsum_sub ht.1.2.1] at hle
    change P.dd j - t j ≤ P.S - mass t at hle
    rw [dd, ite_eq_right hj0, hcap] at hle
    linarith
  have hi : i ≠ 0 := by rintro rfl; simp [dd, ht.1.2.2.1] at hid
  rw [dd, ite_eq_right hi] at hid
  have hiI : t i ≤ mass t * P.a i := by
    by_contra! hai
    exact (P.activeR_lt_d hlam hM hT hP ht hi hai).not_gt hid
  have hik : i ≠ k := by rintro rfl; exact hid.not_ge hkd
  have ho := P.isOptimalRelaxed_of_optimalR hlam hM hT ht
  have hg := P.relaxed_grad_le_of_transfer hlam hP ho hi hk hik
    ((P.d_pos i).trans hid) (Or.inr ⟨hiI, hin⟩)
  have hgi := (P.ridgeGrad_sign hlam hm.le ht.1.1 i).2.1.mpr hid
  exact hkd.not_gt ((P.ridgeGrad_sign hlam hm.le ht.1.1 k).2.1.mp (hgi.trans_le hg))

theorem sign_ruleR {lam Tmax M : ℝ} (hlam : 0 < lam) (hM : 1 ≤ M) (hT : P.S ≤ Tmax)
    (hP : P.RidgeInfeasible lam M) {t : ℕ → ℝ} (ht : P.IsOptimalR lam Tmax M t)
    {k : ℕ} (hk : k ≠ 0) :
    P.d k < t k ↔ P.ratio k < mass t := by
  rw [ratio, div_lt_iff₀ (P.a_pos hk)]
  rcases lt_trichotomy (t k) (mass t * P.a k) with hin | heq | hact
  · exact iff_of_true (P.inactiveR_over hlam hM hT hP ht hk hin)
      ((P.inactiveR_over hlam hM hT hP ht hk hin).trans hin)
  · rw [heq]
  · have h := P.activeR_lt_d hlam hM hT hP ht hk hact
    exact iff_of_false h.not_gt (hact.trans h).not_gt

end Picard.H0.Model
