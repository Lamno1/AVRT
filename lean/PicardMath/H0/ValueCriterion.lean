import PicardMath.H0.Inactive

/-! L7 and A1: the exact sign rule and the objective-value criterion. -/
open scoped BigOperators ENNReal
noncomputable section
namespace Picard.H0.Model
variable (P : Model)

/-- L7, with the kink endpoint included. -/
theorem sign_rule {Tmax M : ℝ} (hM : 1 < M) (hT : P.S ≤ Tmax)
    {t : ℕ → ℝ} (hopt : P.IsOptimal Tmax M t) {k : ℕ} (hk : k ≠ 0) :
    (P.d k < t k ↔ P.d k < mass t * P.a k) ∧
    (P.d k < mass t * P.a k → P.d k < t k ∧ t k ≤ mass t * P.a k) := by
  have hA := P.opt_active_le_d hM hT hopt (by omega : 1 ≤ k)
  have hI := P.inactive_over hM hT hopt hk
  have hforward : P.d k < t k → P.d k < mass t * P.a k := by
    intro hd
    by_contra hn; push Not at hn
    have := hA (by linarith); linarith
  have hbackward : P.d k < mass t * P.a k → P.d k < t k := by
    intro hd
    by_contra hn; push Not at hn
    have := hI (by linarith); linarith
  refine ⟨⟨hforward, hbackward⟩, fun hd => ⟨hbackward hd, ?_⟩⟩
  by_contra hn; push Not at hn
  have := hA hn
  linarith [hbackward hd]

lemma ratio_lt_iff {k : ℕ} (hk : k ≠ 0) {T : ℝ} :
    P.ratio k < T ↔ P.d k < T * P.a k := by
  unfold ratio; exact div_lt_iff₀ (P.a_pos hk)

theorem sign_rule_ratio {Tmax M : ℝ} (hM : 1 < M) (hT : P.S ≤ Tmax)
    {t : ℕ → ℝ} (hopt : P.IsOptimal Tmax M t) {k : ℕ} (hk : k ≠ 0) :
    P.d k < t k ↔ P.ratio k < mass t :=
  (P.sign_rule hM hT hopt hk).1.trans (P.ratio_lt_iff hk).symm

lemma ratios_bddBelow : BddBelow (Set.range (fun k => P.ratio (k+1))) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact div_nonneg (P.d_pos _).le (P.a_nonneg _)
lemma rho_nonneg : 0 ≤ P.rho :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; exact div_nonneg (P.d_pos _).le (P.a_nonneg _))
lemma rho_le_ratio (k : ℕ) : P.rho ≤ P.ratio (k+1) :=
  csInf_le P.ratios_bddBelow (Set.mem_range_self k)
lemma exists_ratio_lt_iff {T : ℝ} :
    (∃ k, P.ratio (k+1) < T) ↔ P.rho < T := by
  constructor
  · rintro ⟨k, hk⟩; exact (P.rho_le_ratio k).trans_lt hk
  · intro h
    obtain ⟨x, ⟨k, rfl⟩, hk⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) h
    exact ⟨k, hk⟩

theorem over_iff_rho_lt_mass {Tmax M : ℝ} (hM : 1 < M) (hT : P.S ≤ Tmax)
    {t : ℕ → ℝ} (hopt : P.IsOptimal Tmax M t) :
    (∃ k, k ≠ 0 ∧ P.d k < t k) ↔ P.rho < mass t := by
  rw [← P.exists_ratio_lt_iff]
  constructor
  · rintro ⟨k, hk, hd⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    exact ⟨n, (P.ratio_lt_iff (by omega)).mpr ((P.sign_rule hM hT hopt (by omega)).1.mp hd)⟩
  · rintro ⟨k, hk⟩
    exact ⟨k+1, by omega, (P.sign_rule hM hT hopt (by omega)).1.mpr
      ((P.ratio_lt_iff (by omega)).mp hk)⟩

lemma H_eq_of_mass_le_rho {Tmax M : ℝ} (hM : 1 < M) (hT : P.S ≤ Tmax)
    {t : ℕ → ℝ} (hopt : P.IsOptimal Tmax M t) (hr : mass t ≤ P.rho) :
    P.H t = mass t * P.piMinus := by
  have hall : ∀ k, mass t * P.a k ≤ t k := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [P.a_zero, hopt.1.2.2.1]
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      have hd : mass t * P.a (n+1) ≤ P.d (n+1) := by
        have hrat := hr.trans (P.rho_le_ratio n)
        exact (le_div_iff₀ (P.a_pos (by omega))).mp hrat
      by_contra hn; push Not at hn
      have := P.inactive_over hM hT hopt (by omega) hn
      linarith
  have hL : P.L t = 0 := by
    unfold L
    have hz : ∀ k, max (mass t * P.a k - t k) 0 = 0 := fun k =>
      max_eq_right (by linarith [hall k])
    simp only [hz, tsum_zero]
  rw [P.H_eq_mass_piMinus_add_L hopt.1.1 hopt.1.2.1, hL, add_zero]

lemma mass_fraction_strictMono {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    P.piMinus * x / (1+x) < P.piMinus * y / (1+y) ↔ x < y := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  have hp := P.piMinus_pos
  constructor <;> intro h <;> nlinarith

/-- A1: criterion for the objective value of any optimizer. -/
theorem value_criterion {Tmax M : ℝ} (hM : 1 < M) (hT : P.S ≤ Tmax)
    {t : ℕ → ℝ} (hopt : P.IsOptimal Tmax M t) :
    P.rho < mass t ↔ P.piMinus * P.rho / (1 + P.rho) < P.D t := by
  have hT0 := hopt.1.2.2.2.1
  have hden : 0 < 1 + mass t := by linarith
  constructor
  · intro hr
    have hstrict := (P.mass_fraction_strictMono P.rho_nonneg hT0.le).mpr hr
    have hbound : P.piMinus * mass t / (1+mass t) ≤ P.D t := by
      unfold D
      exact div_le_div_of_nonneg_right (by simpa [mul_comm] using P.H_ge hopt.1.1 hopt.1.2.1) hden.le
    exact hstrict.trans_le hbound
  · intro hv
    by_contra hr; push Not at hr
    have heq := P.H_eq_of_mass_le_rho hM hT hopt hr
    unfold D at hv
    rw [heq, mul_comm (mass t) P.piMinus] at hv
    have := (P.mass_fraction_strictMono P.rho_nonneg hT0.le).mp hv
    linarith

lemma alphaMix_eq_of_optimal {Tmax M : ℝ} {t : ℕ → ℝ} (hopt : P.IsOptimal Tmax M t) :
    P.alphaMix Tmax M = P.dTV t := by
  have ht := P.optimal_iff_dTV.mp hopt
  exact (show IsLeast (P.dTV '' {s | P.Feasible Tmax M s}) (P.dTV t) from
    ⟨⟨t, ht.1, rfl⟩, by rintro _ ⟨s, hs, rfl⟩; exact ht.2 s hs⟩).csInf_eq

/-- A1 in the paper's value notation, with existence witnessed by `hopt`. -/
theorem A1 {Tmax M : ℝ} (hM : 1 < M) (hT : P.S ≤ Tmax)
    {t : ℕ → ℝ} (hopt : P.IsOptimal Tmax M t) :
    ((∃ k, k ≠ 0 ∧ P.d k < t k) ↔ P.rho < mass t) ∧
    (P.rho < mass t ↔ P.piMinus * P.rho / (1 + P.rho) < P.alphaMix Tmax M) := by
  rw [P.alphaMix_eq_of_optimal hopt, P.dTV_eq_D hopt.1.1 hopt.1.2.1]
  exact ⟨P.over_iff_rho_lt_mass hM hT hopt, P.value_criterion hM hT hopt⟩

end Picard.H0.Model
