import PicardMath.H0.Basic
/-! Finite changes of convergent series and exact coordinate energy bounds. -/
open scoped BigOperators ENNReal
open Filter Topology Set
noncomputable section
namespace Picard.H0
lemma tsum_two_point {f g : ℕ → ℝ} {i j : ℕ} (hij : i ≠ j) (hf : Summable f)
    (hg : ∀ k, k ≠ i → k ≠ j → g k = f k) :
    Summable g ∧ ∑' k, g k = ∑' k, f k + (g i - f i) + (g j - f j) := by
  have hd : ∀ k ∉ ({i, j} : Finset ℕ), g k - f k = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [hg k hk.1 hk.2, sub_self]
  have hsd : Summable (fun k => g k - f k) := summable_of_ne_finset_zero hd
  have hgs : Summable g := by simpa using hsd.add hf
  refine ⟨hgs, ?_⟩
  have h1 : ∑' k, (g k - f k) = (g i - f i) + (g j - f j) := by
    rw [tsum_eq_sum hd, Finset.sum_pair hij]
  have h2 : ∑' k, (g k - f k) = ∑' k, g k - ∑' k, f k := hgs.tsum_sub hf
  linarith


lemma tsum_one_point {f g : ℕ → ℝ} {i : ℕ} (hf : Summable f)
    (hg : ∀ k, k ≠ i → g k = f k) :
    Summable g ∧ ∑' k, g k = ∑' k, f k + (g i - f i) := by
  obtain ⟨h1, h2⟩ := tsum_two_point (i := i) (j := i + 1) (by omega) hf
    (fun k hk _ => hg k hk)
  refine ⟨h1, ?_⟩
  rw [h2, hg (i + 1) (by omega)]; ring

lemma max_add_le_max_add {x y : ℝ} (hy : 0 ≤ y) : max (x + y) 0 ≤ max x 0 + y := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, zero_add]; exact max_le (by linarith) hy
  · rw [max_eq_left h]; exact max_le le_rfl (by linarith)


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


namespace Model
variable (P : Model)
lemma hfun_nonneg (k : ℕ) (x : ℝ) : 0 ≤ P.hfun k x := sq_nonneg _
lemma energy_eq_ofReal {t : ℕ → ℝ} (hs : Summable (fun k => P.hfun k (t k))) :
    P.energy t = ENNReal.ofReal (∑' k, P.hfun k (t k)) := by
  unfold energy
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k => P.hfun_nonneg k (t k)) hs]
lemma energy_real {t : ℕ → ℝ} (hE : P.energy t < ⊤) :
    Summable (fun k => P.hfun k (t k)) ∧
    P.energy t = ENNReal.ofReal (∑' k, P.hfun k (t k)) := by
  have h : (∑' k, ((Real.toNNReal (P.hfun k (t k)) : NNReal) : ℝ≥0∞)) ≠ ⊤ := by
    simpa [energy, ENNReal.ofReal] using hE.ne
  have hs := NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp h)
  have hs' : Summable (fun k => P.hfun k (t k)) := hs.congr (fun k => by
    simp [Real.coe_toNNReal _ (P.hfun_nonneg k (t k))])
  exact ⟨hs', P.energy_eq_ofReal hs'⟩
lemma continuousAt_hfun (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ContinuousAt (P.hfun k) x := by
  have hp := P.p_pos k
  unfold hfun
  apply ContinuousAt.pow
  apply ContinuousAt.div (by fun_prop) (by fun_prop)
  linarith
lemma hfun_d (k : ℕ) : P.hfun k (P.d k) = 0 := by simp [hfun]
lemma hfun_decrease (k : ℕ) {t η : ℝ} (ht : 0 ≤ t) (hη : 0 ≤ η)
    (hle : t + η ≤ P.d k) :
    P.hfun k (t + η) ≤ P.hfun k t - η * (P.d k - t) / (P.p k + P.d k) ^ 2 := by
  unfold hfun
  have hp := P.p_pos k
  set A := P.d k - t with hA
  have hP1 : 0 < P.p k + t := by linarith
  have hP2 : 0 < P.p k + (t + η) := by linarith
  have e1 : ((t + η - P.d k) / (P.p k + (t + η))) ^ 2 = (A - η) ^ 2 / (P.p k + (t + η)) ^ 2 := by
    rw [div_pow]; congr 1; ring
  have e2 : ((t - P.d k) / (P.p k + t)) ^ 2 = A ^ 2 / (P.p k + t) ^ 2 := by
    rw [div_pow]; congr 1; ring
  rw [e1, e2]
  have h1 : A ^ 2 / (P.p k + (t + η)) ^ 2 ≤ A ^ 2 / (P.p k + t) ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_left₀ hP1.le (by linarith) 2)
  have h2 : η * A / (P.p k + P.d k) ^ 2 ≤ η * A / (P.p k + (t + η)) ^ 2 :=
    div_le_div_of_nonneg_left (by nlinarith) (by positivity)
      (pow_le_pow_left₀ hP2.le (by linarith) 2)
  have h3 : (A - η) ^ 2 / (P.p k + (t + η)) ^ 2
      = A ^ 2 / (P.p k + (t + η)) ^ 2 - η * (2 * A - η) / (P.p k + (t + η)) ^ 2 := by
    field_simp; ring
  have h4 : η * A / (P.p k + (t + η)) ^ 2 ≤ η * (2 * A - η) / (P.p k + (t + η)) ^ 2 :=
    div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
  linarith


lemma hfun_down_decrease (k : ℕ) {t ε : ℝ} (hε : 0 ≤ ε)
    (hle : P.d k ≤ t - ε) :
    P.hfun k (t - ε) ≤ P.hfun k t - ε * ((P.p k + P.d k) / (P.p k + t) ^ 2 * ((t - P.d k) / (P.p k + t))) := by
  have hp := P.p_pos k
  have hd := (P.d_pos k).le
  have hP1 : 0 < P.p k + t := by linarith
  have hP0 : 0 < P.p k + (t - ε) := by linarith
  unfold hfun
  set G1 := (t - P.d k) / (P.p k + t) with hG1
  set G0 := (t - ε - P.d k) / (P.p k + (t - ε)) with hG0
  have hG0nn : 0 ≤ G0 := div_nonneg (by linarith) hP0.le
  have hG1nn : 0 ≤ G1 := div_nonneg (by linarith) hP1.le
  have hdiff : G1 - G0 = (P.p k + P.d k) * ε / ((P.p k + t) * (P.p k + (t - ε))) := by
    rw [hG1, hG0]; field_simp; ring
  have hlow : (P.p k + P.d k) * ε / (P.p k + t) ^ 2 ≤ G1 - G0 := by
    rw [hdiff]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hP1.le)
  have hge : 0 ≤ G1 - G0 := le_trans (by positivity) hlow
  have hsq : G1 ^ 2 - G0 ^ 2 ≥ (G1 - G0) * G1 := by nlinarith [mul_nonneg hG0nn hge]
  have hfin : (P.p k + P.d k) * ε / (P.p k + t) ^ 2 * G1
      = ε * ((P.p k + P.d k) / (P.p k + t) ^ 2 * G1) := by ring
  have := mul_le_mul_of_nonneg_right hlow hG1nn
  linarith

/-- At or below exact cancellation, raising t by ε costs at most ε²/p²:
    `h(t + ε) ≤ h(t) + ε²/p²` for `0 ≤ t ≤ d`, `0 ≤ ε`. -/
lemma hfun_up_le (k : ℕ) {t ε : ℝ} (ht : 0 ≤ t) (htd : t ≤ P.d k)
    (hε : 0 ≤ ε) :
    P.hfun k (t + ε) ≤ P.hfun k t + ε ^ 2 / P.p k ^ 2 := by
  have hp := P.p_pos k
  have hnn : 0 ≤ ε ^ 2 / P.p k ^ 2 := by positivity
  by_cases h : t + ε ≤ P.d k
  · have := P.hfun_decrease k ht hε h
    have : 0 ≤ ε * (P.d k - t) / (P.p k + P.d k) ^ 2 := by
      have := (P.d_pos k).le
      apply div_nonneg _ (sq_nonneg _); nlinarith
    linarith
  · push Not at h
    have h0 : 0 ≤ P.hfun k t := sq_nonneg _
    unfold hfun at h0
    unfold hfun
    rw [div_pow]
    have hnum : (t + ε - P.d k) ^ 2 ≤ ε ^ 2 := by
      apply pow_le_pow_left₀ (by linarith) (by linarith)
    have : (t + ε - P.d k) ^ 2 / (P.p k + (t + ε)) ^ 2 ≤ ε ^ 2 / P.p k ^ 2 := by
      calc (t + ε - P.d k) ^ 2 / (P.p k + (t + ε)) ^ 2
          ≤ ε ^ 2 / (P.p k + (t + ε)) ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
        _ ≤ ε ^ 2 / P.p k ^ 2 := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (pow_le_pow_left₀ hp.le (by linarith) 2)
    linarith



lemma posterm_summable {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hs : Summable t)
    {m : ℝ} (hm : 0 ≤ m) : Summable (fun k => max (t k - m * P.a k) 0) :=
  Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
    (fun k => max_le (by nlinarith [P.a_nonneg k]) (ht k)) hs
lemma H_nonneg (t : ℕ → ℝ) : 0 ≤ P.H t := tsum_nonneg (fun _ => le_max_right _ _)
lemma coord_le_mass {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hs : Summable t) (k : ℕ) :
    t k ≤ mass t := hs.le_tsum k (fun k _ => ht k)
lemma dd_energy : P.energy P.dd = 1 := by
  have he : ∀ k, ENNReal.ofReal (P.hfun k (P.dd k)) = if k = 0 then 1 else 0 := by
    intro k; by_cases hk : k = 0
    · subst hk
      have hp := (P.p_pos 0).ne'
      simp [hfun, dd, d, P.u_zero, hp]
    · simp [dd, hk, P.hfun_d]
  unfold energy; simp_rw [he]; simp
lemma dd_feasible {Tmax M : ℝ} (hM : 1 ≤ M) (hT : P.S ≤ Tmax) :
    P.Feasible Tmax M P.dd := by
  refine ⟨P.dd_nonneg, P.dd_summable, by simp [dd], P.S_pos, hT, ?_⟩
  rw [P.dd_energy]
  exact_mod_cast (show (1 : ℝ≥0∞) ≤ ENNReal.ofReal (M^2) by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by nlinarith))
lemma opt_D_lt_piMinus {Tmax M : ℝ} (hM : 1 ≤ M) (hT : P.S ≤ Tmax)
    {t : ℕ → ℝ} (hopt : P.IsOptimal Tmax M t) : P.D t < P.piMinus := by
  have hd := hopt.2 P.dd (P.dd_feasible hM hT)
  have hh := P.H_le_mass P.dd_nonneg P.dd_summable
  have hS := P.S_pos
  have hS1 := P.S_lt_one
  have hpi := P.piMinus_gt_half
  have h1 : 0 < 1 + mass P.dd := by change 0 < 1 + P.S; linarith
  have hD : P.D P.dd ≤ P.S / (1 + P.S) :=
    div_le_div_of_nonneg_right hh h1.le
  have hhalf : P.S / (1 + P.S) < 1/2 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  linarith
end Model
end Picard.H0
