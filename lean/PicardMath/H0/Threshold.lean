import PicardMath.H0.Endpoints

/-! Lemma C (set-valued continuity of optimizers) and Theorem A′ (exact phase
threshold), for EVERY optimizer, without uniqueness and without Theorem 6.6.
-/
open scoped BigOperators ENNReal
open Filter Topology Set
noncomputable section
namespace Picard.H0.Model
variable (P : Model)

/-- **Lemma C.** If `M_k → M` inside the domain and `t_k` is an optimizer at `M_k`,
then SOME subsequence converges in ℓ¹ to SOME optimizer at `M`. No claim is made
about the whole sequence (uniqueness is not assumed). -/
theorem optimizer_subseq_l1 {Tmax M : ℝ} (hT : P.S ≤ Tmax) (hM : M ∈ P.Dom)
    {Ms : ℕ → ℝ} (hMs : Tendsto Ms atTop (𝓝 M)) (hMsD : ∀ k, Ms k ∈ P.Dom)
    {t : ℕ → ℕ → ℝ} (ht : ∀ k, P.IsOptimal Tmax (Ms k) (t k)) :
    ∃ (ts : ℕ → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ P.IsOptimal Tmax M ts ∧
      Tendsto (fun k => ∑' n, |t (φ k) n - ts n|) atTop (𝓝 0) := by
  have hval : Tendsto (fun k => P.D (t k)) atTop (𝓝 (P.alphaMix Tmax M)) := by
    have hw : Tendsto Ms atTop (𝓝[P.Dom] M) :=
      tendsto_nhdsWithin_iff.mpr ⟨hMs, Eventually.of_forall hMsD⟩
    have := ((P.alphaMix_continuousOn hT) M hM).tendsto.comp hw
    exact this.congr (fun k => P.alphaMix_eq_D_of_optimal (ht k))
  obtain ⟨ts, L, φ, hφ, hcoord, hmassL, hfeas, -, hD, heq⟩ :=
    P.seq_lsc (b := fun k => P.D (t k)) hMs (fun k => (ht k).1) hval (fun _ => le_rfl) hM.2
  have hge := P.alphaMix_le_D hfeas
  have hmass : mass ts = L := heq hge
  have hopt : P.IsOptimal Tmax M ts :=
    ⟨hfeas, fun s hs => le_trans hD (P.alphaMix_le_D hs)⟩
  refine ⟨ts, φ, hφ, hopt, ?_⟩
  exact l1_of_coord_mass (fun k n => (ht (φ k)).1.1 n) (fun k => (ht (φ k)).1.2.1)
    hfeas.1 hfeas.2.1 hcoord (by rw [hmass]; exact hmassL)

/-- **Theorem A′ (exact phase threshold).** Assume `0 < ρ < S ≤ Tmax`
(ρ > 0 already forces Σ u² = ∞). Put `c_ρ = π₋ ρ / (1 + ρ)`. There is a unique
`M_c > 1` with `α*(M_c) = c_ρ`, and for EVERY optimizer `t` at any `M > 1`:
* `M < M_c` ⟹ `t` over-cancels some mode;
* `M_c ≤ M` ⟹ `t` over-cancels no mode;
* `M = M_c` ⟹ `T(t) = ρ`. -/
theorem threshold {Tmax : ℝ} (hT : P.S ≤ Tmax) (hρ0 : 0 < P.rho) (hρS : P.rho < P.S) :
    ∃ Mc : ℝ, 1 < Mc ∧
      P.alphaMix Tmax Mc = P.piMinus * P.rho / (1 + P.rho) ∧
      (∀ M, 1 ≤ M → P.alphaMix Tmax M = P.piMinus * P.rho / (1 + P.rho) → M = Mc) ∧
      ∀ M (t : ℕ → ℝ), 1 < M → P.IsOptimal Tmax M t →
        (M < Mc → ∃ k, k ≠ 0 ∧ P.d k < t k) ∧
        (Mc ≤ M → ¬ ∃ k, k ≠ 0 ∧ P.d k < t k) ∧
        (M = Mc → mass t = P.rho) := by
  set c := P.piMinus * P.rho / (1 + P.rho) with hc
  have hinf := P.energy_zero_eq_top_of_rho_pos hρ0
  have hdom : ∀ M, 1 ≤ M → M ∈ P.Dom := fun M h =>
    ⟨h, by rw [hinf]; exact ENNReal.ofReal_lt_top⟩
  set f := fun M => P.alphaMix Tmax M with hf
  have hanti := P.alphaMix_strictAntiOn hT
  have hcont := P.alphaMix_continuousOn hT
  have hc0 : 0 < c := by have := P.piMinus_pos; positivity
  -- f(1) = D(dd) > c
  have hf1 : c < f 1 := by
    simp only [hf]
    rw [P.alphaMix_one hT]
    have hS := P.S_pos
    have hge : P.piMinus * P.S / (1 + P.S) ≤ P.D P.dd := by
      unfold D
      have := P.H_ge P.dd_nonneg P.dd_summable
      have hm : mass P.dd = P.S := rfl
      rw [hm] at this ⊢
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    exact ((P.mass_fraction_strictMono P.rho_nonneg hS.le).mpr hρS).trans_le hge
  -- some M₁ with f M₁ < c
  obtain ⟨M₁, hM₁, hfM₁⟩ := P.exists_dom_alphaMix_lt hT hc0
  have h1M₁ : 1 ≤ M₁ := hM₁.1
  -- intermediate value theorem on [1, M₁]
  have hsub : Icc 1 M₁ ⊆ P.Dom := fun M hM => hdom M hM.1
  have hivt := intermediate_value_Icc' h1M₁ (hcont.mono hsub)
  obtain ⟨Mc, hMcI, hfMc⟩ := hivt ⟨hfM₁.le, hf1.le⟩
  have hMc1 : 1 < Mc := by
    rcases hMcI.1.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hfMc; simp only [hf] at hfMc hf1; linarith
  have hMcD := hdom Mc hMcI.1
  refine ⟨Mc, hMc1, hfMc, ?_, ?_⟩
  · intro M hM hfM
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hanti (hdom M hM) hMcD h; simp only [hf] at this hfMc; linarith
    · have := hanti hMcD (hdom M hM) h; simp only [hf] at this hfMc; linarith
  · intro M t hM hopt
    have hA1 := P.A1 hM hT hopt
    have hMD := hdom M hM.le
    refine ⟨fun hlt => ?_, fun hle => ?_, fun heq => ?_⟩
    · have h := hanti hMD hMcD hlt
      simp only [hf] at h hfMc
      exact hA1.1.mpr (hA1.2.mpr (by rw [← hc]; linarith))
    · intro hover
      have h2 := hA1.2.mp (hA1.1.mp hover)
      have h3 : P.alphaMix Tmax M ≤ P.alphaMix Tmax Mc := by
        rcases hle.lt_or_eq with h | h
        · exact (hanti hMcD hMD h).le
        · rw [h]
      simp only [hf] at hfMc
      rw [← hc] at h2
      linarith
    · subst heq
      have hfm : P.D t = c := by rw [← P.alphaMix_eq_D_of_optimal hopt]; exact hfMc
      have hT0 := hopt.1.2.2.2.1
      rcases lt_trichotomy (mass t) P.rho with h | h | h
      · exfalso
        have hH := P.H_eq_of_mass_le_rho hM hT hopt h.le
        have hDt : P.D t = P.piMinus * mass t / (1 + mass t) := by
          unfold D; rw [hH, mul_comm]
        have := (P.mass_fraction_strictMono hT0.le P.rho_nonneg).mpr h
        rw [← hDt, hfm] at this
        exact lt_irrefl _ this
      · exact h
      · exfalso
        have := (P.value_criterion hM hT hopt).mp h
        rw [hfm] at this
        exact lt_irrefl _ this

end Picard.H0.Model
