/-
  PicardMath/Lemma45.lean — proof of Lemma 4.5 (finite TV-active set), following the
  paper's argument (paper_body.md L674–691): 𝒩(t) < ∞ ⇒ m_Q → 0; m_P → 0;
  hence t_n = o(p_n) while T a_n ~ T p_n / 2.
-/
import PicardMath.Facts

open scoped BigOperators ENNReal
open Filter Topology

noncomputable section

namespace Picard

/-- Finite energy gives summability of m_Q². -/
lemma summable_mQ_sq_of_energy_lt_top {c : ℝ} {t : ℕ → ℝ} (hN : energy c t < ⊤) :
    Summable (fun k => mQ c t k ^ 2) := by
  unfold energy at hN
  have h : (∑' k, ((Real.toNNReal (mQ c t k ^ 2) : NNReal) : ℝ≥0∞)) ≠ ⊤ := by
    simpa [ENNReal.ofReal] using hN.ne
  have hs := ENNReal.tsum_coe_ne_top_iff_summable.mp h
  have hs' := NNReal.summable_coe.mpr hs
  refine hs'.congr (fun k => ?_)
  simp [Real.coe_toNNReal _ (sq_nonneg _)]

/-- m_Q → 0 along every finite-energy allocation, in the ε form used below. -/
lemma eventually_abs_mQ_lt {c : ℝ} {t : ℕ → ℝ} (hN : energy c t < ⊤) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, |mQ c t k| < δ := by
  have h0 := (summable_mQ_sq_of_energy_lt_top hN).tendsto_atTop_zero
  have h1 : ∀ᶠ k in atTop, mQ c t k ^ 2 < δ ^ 2 :=
    h0.eventually (gt_mem_nhds (by positivity))
  filter_upwards [h1] with k hk
  exact abs_lt_of_sq_lt_sq hk hδ.le

/-- m_P → 0 for the baseline. -/
lemma eventually_abs_mP_lt (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, |mP c k| < δ := by
  have hsq : Tendsto (fun k : ℕ => Real.sqrt ((k : ℝ) + 2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hdiv : Tendsto (fun k : ℕ => -c / Real.sqrt ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsq
  have h1 : ∀ᶠ k : ℕ in atTop, |-c / Real.sqrt ((k : ℝ) + 2)| < δ := by
    have := (hdiv.abs).eventually (gt_mem_nhds (show |(0:ℝ)| < δ by simpa using hδ))
    simpa using this
  filter_upwards [h1, eventually_ge_atTop 1] with k hk hk1
  have : k ≠ 0 := by omega
  simpa [mP, this] using hk

/-- The key step of Lemma 4.5 (L688–689): every mode beyond some N is strictly inactive. -/
theorem lemma_4_5_eventually_proof {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ}
    (ht : ∀ k, 0 ≤ t k) (hT : 0 < mass t) (hN : energy c t < ⊤) :
    ∃ N, ∀ k, N ≤ k → t k < mass t * a c k := by
  set T := mass t
  set δ : ℝ := min (1 / 4) (T / 8)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ2 : δ ≤ T / 8 := min_le_right _ _
  obtain ⟨N, hN'⟩ := eventually_atTop.mp
    ((eventually_abs_mQ_lt hN hδ).and (eventually_abs_mP_lt c hδ))
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨hq, hm⟩ := hN' k hk
  have hp := p_pos k
  have htk := ht k
  rw [abs_lt] at hq hm
  obtain ⟨hq1, hq2⟩ := hq
  obtain ⟨hm1, hm2⟩ := hm
  -- the identity t (1 - m_Q) = p (m_Q - m_P)
  have hden : p k + t k ≠ 0 := by linarith
  have hid : t k * (1 - mQ c t k) = p k * (mQ c t k - mP c k) := by
    have : mQ c t k * (p k + t k) = p k * mP c k + t k := by
      unfold mQ; field_simp
    linarith [this]
  -- (3/4) t ≤ t (1 - m_Q) < 2 δ p
  have h1 : (3 / 4) * t k ≤ t k * (1 - mQ c t k) := by nlinarith
  have h2 : p k * (mQ c t k - mP c k) < p k * (2 * δ) := by
    apply mul_lt_mul_of_pos_left _ hp; linarith
  -- T a ≥ (3/8) T p
  have hTp : 0 < T * p k := mul_pos hT hp
  have ha : (3 / 8) * (T * p k) ≤ T * a c k := by
    have h34 : (3 : ℝ) / 4 ≤ 1 + mP c k := by linarith
    have := mul_le_mul_of_nonneg_left h34 hTp.le
    unfold a; nlinarith
  have h3 : (3 / 4) * t k < p k * (2 * δ) := by linarith
  have h4 : p k * (2 * δ) ≤ p k * (T / 4) := by
    apply mul_le_mul_of_nonneg_left _ hp.le; linarith
  nlinarith

theorem lemma_4_5_item1_proof {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ}
    (ht : ∀ k, 0 ≤ t k) (hT : 0 < mass t) (hN : energy c t < ⊤) :
    (activeSet c t).Finite := by
  obtain ⟨N, hN'⟩ := lemma_4_5_eventually_proof hc ht hT hN
  refine (Set.finite_lt_nat N).subset (fun k hk => ?_)
  by_contra h
  exact lt_asymm (hN' k (not_lt.mp h)) hk

end Picard
