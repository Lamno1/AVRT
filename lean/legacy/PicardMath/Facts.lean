/-
  PicardMath/Facts.lean — elementary facts about the baseline (no paper claims here).
-/
import PicardMath.Basic

open scoped BigOperators

noncomputable section

namespace Picard

lemma p_pos (k : ℕ) : 0 < p k := by unfold p; positivity

lemma p_summable : Summable p := by
  unfold p
  simpa [pow_succ] using (summable_geometric_two).mul_right (1 / 2 : ℝ)

lemma tsum_p : ∑' k, p k = 1 := by
  unfold p
  have h : ∑' k : ℕ, (1 / 2 : ℝ) ^ k = 2 := tsum_geometric_two
  calc ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = ∑' k : ℕ, (1 / 2 : ℝ) ^ k * (1 / 2) := by
        simp only [pow_succ]
    _ = (∑' k : ℕ, (1 / 2 : ℝ) ^ k) * (1 / 2) := tsum_mul_right
    _ = 1 := by rw [h]; norm_num

lemma mP_bounds {c : ℝ} (hc : ValidC c) (k : ℕ) : -1 ≤ mP c k ∧ mP c k ≤ 0 := by
  unfold mP
  split_ifs with h
  · norm_num
  · have hs : 1 ≤ Real.sqrt ((k : ℝ) + 2) := by
      rw [Real.one_le_sqrt]; have := (Nat.cast_nonneg k : (0:ℝ) ≤ k); linarith
    have hspos : 0 < Real.sqrt ((k : ℝ) + 2) := by linarith
    constructor
    · rw [le_div_iff₀ hspos]; nlinarith [hc.1, hc.2]
    · exact div_nonpos_of_nonpos_of_nonneg (by linarith [hc.1]) hspos.le

lemma a_nonneg {c : ℝ} (hc : ValidC c) (k : ℕ) : 0 ≤ a c k := by
  unfold a; have := mP_bounds hc k; have := p_pos k; nlinarith

lemma b_nonneg {c : ℝ} (hc : ValidC c) (k : ℕ) : 0 ≤ b c k := by
  unfold b; have := mP_bounds hc k; have := p_pos k; nlinarith

lemma a_add_b (c : ℝ) (k : ℕ) : a c k + b c k = p k := by unfold a b; ring

lemma a_le_p {c : ℝ} (hc : ValidC c) (k : ℕ) : a c k ≤ p k := by
  have := b_nonneg hc k; have := a_add_b c k; linarith

lemma b_le_p {c : ℝ} (hc : ValidC c) (k : ℕ) : b c k ≤ p k := by
  have := a_nonneg hc k; have := a_add_b c k; linarith

lemma a_summable {c : ℝ} (hc : ValidC c) : Summable (a c) :=
  Summable.of_nonneg_of_le (a_nonneg hc) (a_le_p hc) p_summable

lemma b_summable {c : ℝ} (hc : ValidC c) : Summable (b c) :=
  Summable.of_nonneg_of_le (b_nonneg hc) (b_le_p hc) p_summable

lemma piPlus_add_piMinus {c : ℝ} (hc : ValidC c) : piPlus c + piMinus c = 1 := by
  unfold piPlus piMinus
  rw [← (a_summable hc).tsum_add (b_summable hc)]
  simp_rw [a_add_b]; exact tsum_p

lemma mass_nonneg {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) : 0 ≤ mass t := tsum_nonneg ht

end Picard
