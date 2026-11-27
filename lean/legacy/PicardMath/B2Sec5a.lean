/-
  PicardMath/B2Sec5a.lean — proof of Cor 5.2 items 1–2 (mass lower bound τ_M and the finite
  tail threshold N_M), following paper_body.md Cor 5.2 proof, Steps 1–2.

  Step 1 deviation (same conclusion): instead of the reverse triangle inequality in ℝ^J
  we use the coordinatewise bound |m_P(n)| ≤ |m_Q(n)| + K t_n (K = (1 + c/√3) 2^J), and
  |m_Q(n)| ≤ M, t_n ≤ T, which gives A_J² ≤ (M + K T)² without Cauchy–Schwarz.
-/
import PicardMath.B2Sec4

open scoped BigOperators ENNReal Topology
open Filter Set

noncomputable section

namespace Picard

lemma sum_mP_sq_eq (c : ℝ) {J : ℕ} (hJ : 1 ≤ J) :
    ∑ k ∈ Finset.range J, mP c k ^ 2
      = 1 + c ^ 2 * ∑ n ∈ Finset.Icc 2 J, (1 : ℝ) / ((n : ℝ) + 1) := by
  induction J, hJ using Nat.le_induction with
  | base => norm_num [mP]
  | succ J hJ ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega : 2 ≤ J + 1),
      mP_of_pos hJ, div_pow, Real.sq_sqrt (by positivity), neg_sq]
    push_cast
    ring

lemma AJ_eq (c : ℝ) {J : ℕ} (hJ : 1 ≤ J) :
    AJ c J = Real.sqrt (∑ k ∈ Finset.range J, mP c k ^ 2) := by
  rw [sum_mP_sq_eq c hJ]; rfl

lemma one_sub_mP_le {c : ℝ} (hc : ValidC c) {k : ℕ} (hk : 1 ≤ k) :
    1 - mP c k ≤ 1 + c / Real.sqrt 3 := by
  rw [mP_of_pos hk]
  have h3 : Real.sqrt 3 ≤ Real.sqrt ((k : ℝ) + 2) :=
    Real.sqrt_le_sqrt (by have : (1 : ℝ) ≤ k := by exact_mod_cast hk
                          linarith)
  have : c / Real.sqrt ((k : ℝ) + 2) ≤ c / Real.sqrt 3 :=
    div_le_div_of_nonneg_left hc.1.le (by positivity) h3
  rw [neg_div]; linarith

lemma two_pow_mul_p_ge {J k : ℕ} (hk : k < J) : 1 ≤ (2 : ℝ) ^ J * p k := by
  have : (2 : ℝ) ^ (k + 1) ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) (by omega)
  unfold p
  rw [one_div_pow, mul_one_div, le_div_iff₀ (by positivity), one_mul]
  exact this

/-- Coordinate bound `|m_P(n) − m_Q(n)| ≤ (1 + c/√3) 2^J t_n` for paper n ≤ J. -/
lemma mP_sub_mQ_le {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (h0 : t 0 = 0)
    {J k : ℕ} (hk : k < J) :
    |mP c k - mQ c t k| ≤ (1 + c / Real.sqrt 3) * 2 ^ J * t k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [mQ_zero_of_t0 h0, h0]; simp [mP]
  · have hp := p_pos k
    have htk := ht k
    have hpt : 0 < p k + t k := by linarith
    have hm := one_sub_mP_le hc hk1
    have hmb := mP_bounds hc k
    have h2 := two_pow_mul_p_ge hk
    have e : mP c k - mQ c t k = -((1 - mP c k) * t k) / (p k + t k) := by
      unfold mQ; field_simp; ring
    rw [e, abs_div, abs_neg, abs_of_nonneg (by nlinarith), abs_of_pos hpt,
      div_le_iff₀ hpt]
    have hc3 : 0 ≤ c / Real.sqrt 3 := div_nonneg hc.1.le (Real.sqrt_nonneg _)
    calc (1 - mP c k) * t k ≤ (1 + c / Real.sqrt 3) * t k :=
          mul_le_mul_of_nonneg_right hm htk
      _ ≤ (1 + c / Real.sqrt 3) * t k * (2 ^ J * p k) := by
          have : 0 ≤ (1 + c / Real.sqrt 3) * t k := by positivity
          nlinarith
      _ ≤ (1 + c / Real.sqrt 3) * 2 ^ J * t k * (p k + t k) := by
          have : 0 ≤ (1 + c / Real.sqrt 3) * 2 ^ J * t k * t k := by positivity
          nlinarith

/-- Paper Step 1: `A_J ≤ M + (1 + c/√3) 2^J T`. -/
lemma AJ_le {c M : ℝ} (hc : ValidC c) (hM : 0 ≤ M) {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k)
    (hs : Summable t) (h0 : t 0 = 0) (hE : energy c t ≤ ENNReal.ofReal (M ^ 2))
    {J : ℕ} (hJ : 1 ≤ J) :
    AJ c J ≤ M + (1 + c / Real.sqrt 3) * 2 ^ J * mass t := by
  have hK : 0 ≤ (1 + c / Real.sqrt 3) * 2 ^ J := by
    have : 0 ≤ c / Real.sqrt 3 := div_nonneg hc.1.le (Real.sqrt_nonneg _)
    positivity
  set K := (1 + c / Real.sqrt 3) * 2 ^ J with hKdef
  have hT : 0 ≤ mass t := mass_nonneg ht
  have hQ : ∑ k ∈ Finset.range J, mQ c t k ^ 2 ≤ M ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      ((ofReal_sum_le_energy t (Finset.range J)).trans hE)
  have hqk : ∀ k ∈ Finset.range J, |mQ c t k| ≤ M := by
    intro k hk
    have h1 : mQ c t k ^ 2 ≤ M ^ 2 :=
      le_trans (Finset.single_le_sum (fun i _ => sq_nonneg (mQ c t i)) hk) hQ
    rw [← sq_abs] at h1
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) hM two_ne_zero).mp h1
  have hterm : ∀ k ∈ Finset.range J,
      mP c k ^ 2 ≤ mQ c t k ^ 2 + (2 * K * M + K ^ 2 * mass t) * t k := by
    intro k hk
    have hkJ : k < J := Finset.mem_range.mp hk
    have hd := mP_sub_mQ_le hc ht h0 hkJ
    have htri : |mP c k| ≤ |mQ c t k| + K * t k := by
      have := abs_sub_abs_le_abs_sub (mP c k) (mQ c t k)
      linarith
    have hq := hqk k hk
    have htk := ht k
    have htT : t k ≤ mass t := coord_le_mass ht hs k
    have hsq : mP c k ^ 2 ≤ (|mQ c t k| + K * t k) ^ 2 := by
      rw [← sq_abs (mP c k)]
      exact pow_le_pow_left₀ (abs_nonneg _) htri 2
    have hq2 : |mQ c t k| ^ 2 = mQ c t k ^ 2 := sq_abs _
    have e1 : K * |mQ c t k| * t k ≤ K * M * t k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hK) htk
    have e2 : K ^ 2 * t k * t k ≤ K ^ 2 * mass t * t k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htT (sq_nonneg K)) htk
    nlinarith
  have hsumt : ∑ k ∈ Finset.range J, t k ≤ mass t :=
    hs.sum_le_tsum (Finset.range J) (fun k _ => ht k)
  have hsum : ∑ k ∈ Finset.range J, mP c k ^ 2 ≤ (M + K * mass t) ^ 2 := by
    calc ∑ k ∈ Finset.range J, mP c k ^ 2
        ≤ ∑ k ∈ Finset.range J, (mQ c t k ^ 2 + (2 * K * M + K ^ 2 * mass t) * t k) :=
          Finset.sum_le_sum hterm
      _ = ∑ k ∈ Finset.range J, mQ c t k ^ 2
            + (2 * K * M + K ^ 2 * mass t) * ∑ k ∈ Finset.range J, t k := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ M ^ 2 + (2 * K * M + K ^ 2 * mass t) * mass t := by
          have : 0 ≤ 2 * K * M + K ^ 2 * mass t := by positivity
          nlinarith
      _ = (M + K * mass t) ^ 2 := by ring
  rw [AJ_eq c hJ]
  calc Real.sqrt (∑ k ∈ Finset.range J, mP c k ^ 2) ≤ Real.sqrt ((M + K * mass t) ^ 2) :=
        Real.sqrt_le_sqrt hsum
    _ = M + K * mass t := Real.sqrt_sq (by positivity)

/-- Each element of the set defining τ_M is at most `(1 + c/√3) T`. -/
lemma tau_elem_le {c M : ℝ} (hc : ValidC c) (hM : 0 ≤ M) {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k)
    (hs : Summable t) (h0 : t 0 = 0) (hE : energy c t ≤ ENNReal.ofReal (M ^ 2))
    {J : ℕ} (hJ : 1 ≤ J) :
    (1 / 2 : ℝ) ^ J * max (AJ c J - M) 0 ≤ (1 + c / Real.sqrt 3) * mass t := by
  have h := AJ_le hc hM ht hs h0 hE hJ
  have hT : 0 ≤ mass t := mass_nonneg ht
  have hc3 : 0 ≤ c / Real.sqrt 3 := div_nonneg hc.1.le (Real.sqrt_nonneg _)
  have hmax : max (AJ c J - M) 0 ≤ (1 + c / Real.sqrt 3) * 2 ^ J * mass t :=
    max_le (by linarith) (by positivity)
  have hhalf : (1 / 2 : ℝ) ^ J * 2 ^ J = 1 := by
    rw [← mul_pow]; norm_num
  calc (1 / 2 : ℝ) ^ J * max (AJ c J - M) 0
      ≤ (1 / 2 : ℝ) ^ J * ((1 + c / Real.sqrt 3) * 2 ^ J * mass t) :=
        mul_le_mul_of_nonneg_left hmax (by positivity)
    _ = (1 + c / Real.sqrt 3) * mass t * ((1 / 2 : ℝ) ^ J * 2 ^ J) := by ring
    _ = (1 + c / Real.sqrt 3) * mass t := by rw [hhalf, mul_one]

theorem cor_5_2_item1_proof {c M : ℝ} (hc : ValidC c) (hM : 1 ≤ M) :
    0 < tauM c M ∧
    ∀ t : ℕ → ℝ, (∀ k, 0 ≤ t k) → Summable t → t 0 = 0 →
      energy c t ≤ ENNReal.ofReal (M ^ 2) → tauM c M ≤ mass t := by
  have hM0 : 0 ≤ M := by linarith
  have hc3 : 0 ≤ c / Real.sqrt 3 := div_nonneg hc.1.le (Real.sqrt_nonneg _)
  have hk0 : 0 < 1 + c / Real.sqrt 3 := by linarith
  set X : Set ℝ := {x : ℝ | ∃ J : ℕ, 2 ≤ J ∧ x = (1 / 2 : ℝ) ^ J * max (AJ c J - M) 0}
    with hX
  have hne : X.Nonempty := ⟨_, 2, le_rfl, rfl⟩
  have hbound : ∀ t : ℕ → ℝ, (∀ k, 0 ≤ t k) → Summable t → t 0 = 0 →
      energy c t ≤ ENNReal.ofReal (M ^ 2) → ∀ x ∈ X, x ≤ (1 + c / Real.sqrt 3) * mass t := by
    rintro t ht hs h0 hE x ⟨J, hJ, rfl⟩
    exact tau_elem_le hc hM0 ht hs h0 hE (by omega)
  have htau : tauM c M = (1 / (1 + c / Real.sqrt 3)) * sSup X := rfl
  -- d' witnesses boundedness
  have hddE : energy c (dd c) ≤ ENNReal.ofReal (M ^ 2) := by
    rw [energy_dd, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have hbdd : BddAbove X :=
    ⟨_, hbound (dd c) (dd_nonneg hc) (dd_summable hc) (by simp [dd]) hddE⟩
  refine ⟨?_, ?_⟩
  · -- some A_J exceeds M
    have hns : ¬ Summable (fun k => mP c k ^ 2) := by
      intro hsum
      have hmQ0 : (fun k => mQ c (fun _ => 0) k ^ 2) = fun k => mP c k ^ 2 := by
        funext k
        simp [mQ, mul_div_cancel_left₀ _ (p_pos k).ne']
      have := energy_zero_eq_top hc
      rw [energy_eq_ofReal (by rw [hmQ0]; exact hsum)] at this
      exact ENNReal.ofReal_ne_top this
    have htend := (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun k => sq_nonneg (mP c k))).mp hns
    obtain ⟨J0, hJ0⟩ := eventually_atTop.mp (htend.eventually_gt_atTop (M ^ 2))
    set J := J0 + 2
    have hJ := hJ0 J (by omega)
    have hAJ : M < AJ c J := by
      rw [AJ_eq c (by omega)]
      exact (Real.lt_sqrt hM0).mpr hJ
    have hxpos : 0 < (1 / 2 : ℝ) ^ J * max (AJ c J - M) 0 :=
      mul_pos (by positivity) (lt_max_of_lt_left (by linarith))
    have hle : (1 / 2 : ℝ) ^ J * max (AJ c J - M) 0 ≤ sSup X :=
      le_csSup hbdd ⟨J, by omega, rfl⟩
    rw [htau]
    exact mul_pos (by positivity) (lt_of_lt_of_le hxpos hle)
  · intro t ht hs h0 hE
    have hsup : sSup X ≤ (1 + c / Real.sqrt 3) * mass t :=
      csSup_le hne (hbound t ht hs h0 hE)
    rw [htau]
    calc 1 / (1 + c / Real.sqrt 3) * sSup X
        ≤ 1 / (1 + c / Real.sqrt 3) * ((1 + c / Real.sqrt 3) * mass t) :=
          mul_le_mul_of_nonneg_left hsup (by positivity)
      _ = mass t := by rw [← mul_assoc, one_div_mul_cancel hk0.ne', one_mul]

theorem cor_5_2_item2_proof {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 ≤ M) :
    ∃ NM : ℕ, ∀ k, NM ≤ k → d c k < tauM c M * a c k :=
  eventually_atTop.mp (eventually_d_lt hc (cor_5_2_item1_proof hc hM).1)

theorem cor_5_2_item2_consequence_proof {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 ≤ M)
    {NM : ℕ} (hNM : ∀ k, NM ≤ k → d c k < tauM c M * a c k) {t : ℕ → ℝ}
    (ht : FeasiblePC c Tmax M t) : ∀ k, NM ≤ k → 1 ≤ k → t k < mass t * a c k := by
  intro k hk hk1
  obtain ⟨⟨ht0, hs, h0, -, -, hE⟩, hd⟩ := ht
  have htau := (cor_5_2_item1_proof hc hM).2 t ht0 hs h0 hE
  calc t k ≤ d c k := hd k hk1
    _ < tauM c M * a c k := hNM k hk
    _ ≤ mass t * a c k := mul_le_mul_of_nonneg_right htau (a_nonneg hc k)

end Picard
