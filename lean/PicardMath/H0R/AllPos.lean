import PicardMath.H0R.Existence

/-! Positivity of every non-anchor coordinate, including at the mass cap. -/

noncomputable section

namespace Picard.H0.Model

theorem allPosR (P : Model) {lam Tmax M : ℝ} (hlam : 0 < lam) (hM : 1 ≤ M)
    (hT : P.S ≤ Tmax) (hP : P.RidgeInfeasible lam M) {t : ℕ → ℝ}
    (ht : P.IsOptimalR lam Tmax M t) : ∀ k, k ≠ 0 → 0 < t k := by
  intro k hk
  by_contra! hzero
  have hin := hzero.trans_lt (mul_pos (P.mass_pos_of_ridgeInfeasible hP ht.1) (P.a_pos hk))
  exact (not_lt_of_ge hzero) ((P.d_pos k).trans (P.inactiveR_over hlam hM hT hP ht hk hin))

end Picard.H0.Model
