/-
  PicardMath/Lemma44.lean — proof of Lemma 4.4 item 1 (with Prop 4.1 item 3):
  d_TV(P, Q_t) computed from the two measures equals H(t)/(1+T).
-/
import PicardMath.Facts

open scoped BigOperators

noncomputable section

namespace Picard

/-- Coordinate form of the TV summand. -/
lemma tv_term {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hs : Summable t)
    (k : ℕ) :
    |Pj c k true - Qj c t k true| + |Pj c k false - Qj c t k false|
      = (|t k - mass t * a c k| + mass t * b c k) / (1 + mass t) := by
  have hT := mass_nonneg ht
  have h1 : (0 : ℝ) < 1 + mass t := by linarith
  have hb := b_nonneg hc k
  simp only [Pj, Qj, ite_true, add_zero, Bool.false_eq_true, ite_false]
  have e1 : a c k - (a c k + t k) / (1 + mass t) = -(t k - mass t * a c k) / (1 + mass t) := by
    field_simp; ring
  have e2 : b c k - b c k / (1 + mass t) = mass t * b c k / (1 + mass t) := by
    field_simp; ring
  rw [e1, e2, abs_div, abs_div, abs_neg, abs_of_pos h1,
    abs_of_nonneg (by positivity : 0 ≤ mass t * b c k), add_div]

theorem lemma_4_4_item1_proof {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ}
    (ht : ∀ k, 0 ≤ t k) (hs : Summable t) :
    dTV c t = D c t := by
  set T := mass t with hTdef
  have hT : 0 ≤ T := mass_nonneg ht
  have h1 : (0 : ℝ) < 1 + T := by linarith
  have sa := a_summable hc
  have sb := b_summable hc
  -- summability of the pieces
  have sTa : Summable (fun k => T * a c k) := sa.mul_left T
  have sz : Summable (fun k => t k - T * a c k) := hs.sub sTa
  have sabs : Summable (fun k => |t k - T * a c k|) := sz.abs
  have sTb : Summable (fun k => T * b c k) := sb.mul_left T
  have spos : Summable (fun k => max (t k - T * a c k) 0) :=
    Summable.of_nonneg_of_le (fun k => le_max_right _ _)
      (fun k => max_le (by linarith [mul_nonneg hT (a_nonneg hc k)]) (ht k)) hs
  -- Σ (t - T a) = T - T π_+
  have hsum_z : ∑' k, (t k - T * a c k) = T - T * piPlus c := by
    rw [hs.tsum_sub sTa, tsum_mul_left]; rfl
  -- |z| = 2 z_+ − z
  have habs : ∀ z : ℝ, |z| = 2 * max z 0 - z := by
    intro z; rcases le_total z 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h]; ring
    · rw [abs_of_nonneg h, max_eq_left h]; ring
  have hsum_abs : ∑' k, |t k - T * a c k| = 2 * H c t - (T - T * piPlus c) := by
    simp_rw [habs]
    rw [(spos.mul_left 2).tsum_sub sz, tsum_mul_left, hsum_z]; rfl
  have hpm := piPlus_add_piMinus hc
  unfold dTV D
  simp_rw [tv_term hc ht hs]
  rw [tsum_div_const, sabs.tsum_add sTb, hsum_abs, tsum_mul_left]
  change (1 / 2) * ((2 * H c t - (T - T * piPlus c) + T * piMinus c) / (1 + T)) = H c t / (1 + T)
  have : piMinus c = 1 - piPlus c := by linarith
  rw [this]; field_simp; ring

end Picard
