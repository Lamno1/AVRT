import PicardMath.H0.Basic
import PicardMath.Facts

/-! Explicit comparison with the pre-existing definitions. The general proofs
do not depend on the baseline theorems about inactive tails. -/
open scoped BigOperators ENNReal
noncomputable section
namespace Picard.H0

def baseline {c : ℝ} (hc : Picard.ValidC c) : Model where
  p := Picard.p
  u := fun k => -Picard.mP c k
  p_pos := Picard.p_pos
  p_sum := by simpa [Picard.tsum_p] using Picard.p_summable.hasSum
  u_zero := by simp [Picard.mP]
  u_pos := by
    intro k
    by_cases hk : k = 0
    · simp [hk, Picard.mP]
    · have hs : 0 < Real.sqrt ((k : ℝ) + 2) := by positivity
      simp only [Picard.mP, ite_eq_right hk]
      simpa only [neg_div, neg_neg] using div_pos hc.1 hs
  u_lt := by
    intro k hk
    have hs : 1 ≤ Real.sqrt ((k : ℝ) + 2) := by
      rw [Real.one_le_sqrt]; have := (Nat.cast_nonneg k : (0:ℝ) ≤ k); linarith
    have hs0 : 0 < Real.sqrt ((k : ℝ) + 2) := by linarith
    simp only [Picard.mP, ite_eq_right hk, neg_div, neg_neg]
    rw [div_lt_iff₀ hs0]; linarith [hc.2]

namespace Model
variable {c : ℝ} (hc : Picard.ValidC c)

lemma baseline_a (k : ℕ) : (baseline hc).a k = Picard.a c k := by
  simp [a, baseline, Picard.a]
lemma baseline_b (k : ℕ) : (baseline hc).b k = Picard.b c k := by
  simp [b, baseline, Picard.b, sub_eq_add_neg]
lemma baseline_d (k : ℕ) : (baseline hc).d k = Picard.d c k := by
  simp [d, baseline, Picard.d]
lemma baseline_S : (baseline hc).S = Picard.S c := by
  unfold S mass Picard.S
  rw [((baseline hc).dd_summable).tsum_eq_zero_add]
  simp [dd, baseline_d hc]
lemma baseline_piMinus : (baseline hc).piMinus = Picard.piMinus c := by
  unfold piMinus Picard.piMinus
  simp_rw [baseline_b hc]
lemma baseline_hfun (t : ℕ → ℝ) (k : ℕ) :
    (baseline hc).hfun k (t k) = Picard.mQ c t k ^ 2 := by
  simp [hfun, baseline, d, Picard.mQ, add_comm]
lemma baseline_energy (t : ℕ → ℝ) : (baseline hc).energy t = Picard.energy c t := by
  unfold energy Picard.energy
  simp_rw [baseline_hfun hc]
lemma baseline_H (t : ℕ → ℝ) : (baseline hc).H t = Picard.H c t := by
  unfold H Picard.H
  simp_rw [baseline_a hc]
  rfl
lemma baseline_D (t : ℕ → ℝ) : (baseline hc).D t = Picard.D c t := by
  unfold D Picard.D; rw [baseline_H hc]; rfl
lemma baseline_dTV (t : ℕ → ℝ) : (baseline hc).dTV t = Picard.dTV c t := by
  unfold dTV Picard.dTV
  simp_rw [baseline_a hc, baseline_b hc]
  simp only [Picard.Pj, Picard.Qj, ite_true, Bool.false_eq_true, ite_false, add_zero]
  rfl
lemma baseline_feasible (Tmax M : ℝ) (t : ℕ → ℝ) :
    (baseline hc).Feasible Tmax M t ↔ Picard.Feasible c Tmax M t := by
  unfold Feasible Picard.Feasible
  rw [baseline_energy hc]
  rfl
lemma baseline_optimal (Tmax M : ℝ) (t : ℕ → ℝ) :
    (baseline hc).IsOptimal Tmax M t ↔ Picard.IsOptimal c Tmax M t := by
  rw [(baseline hc).optimal_iff_dTV]
  simp_rw [baseline_feasible hc, baseline_dTV hc]
  rfl
lemma baseline_alphaMix (Tmax M : ℝ) :
    (baseline hc).alphaMix Tmax M = Picard.alphaMix c Tmax M := by
  unfold alphaMix Picard.alphaMix
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_setOf_eq, baseline_feasible hc, baseline_dTV hc]

end Model
end Picard.H0

