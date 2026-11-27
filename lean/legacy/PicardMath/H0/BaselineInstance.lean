import PicardMath.H0.ValueCriterion
import PicardMath.H0.Baseline
import PicardMath.Statements

/-! Non-vacuity of the H₀ chain.
On the explicit baseline an optimizer exists (old Theorem 5.6 item 1, via the
`Baseline` bridge), so the sign rule L7 and the value criterion A1 of the
general branch hold there without an existence hypothesis. -/
open scoped BigOperators ENNReal
noncomputable section
namespace Picard.H0

theorem baseline_exists_optimal {c Tmax M : ℝ} (hc : Picard.ValidC c) (hM : 1 ≤ M)
    (hT : (baseline hc).S ≤ Tmax) :
    ∃ t, (baseline hc).IsOptimal Tmax M t := by
  have hfe : (baseline hc).Feasible Tmax M (baseline hc).dd :=
    (baseline hc).dd_feasible hM hT
  have hfe' : Picard.Feasible c Tmax M (baseline hc).dd :=
    (Model.baseline_feasible hc Tmax M _).mp hfe
  have hTpos : 0 < Tmax := lt_of_lt_of_le (baseline hc).S_pos hT
  obtain ⟨t, ht, -⟩ := Picard.thm_5_6_item1 hc hM hTpos ⟨_, hfe'⟩
  exact ⟨t, (Model.baseline_optimal hc Tmax M t).mpr ht⟩

/-- A1 and the sign rule on the baseline, with no `hopt` hypothesis. -/
theorem baseline_A1_unconditional {c Tmax M : ℝ} (hc : Picard.ValidC c) (hM : 1 < M)
    (hT : (baseline hc).S ≤ Tmax) :
    ∃ t, (baseline hc).IsOptimal Tmax M t ∧
      ((∃ k, k ≠ 0 ∧ (baseline hc).d k < t k) ↔ (baseline hc).rho < mass t) ∧
      ((baseline hc).rho < mass t ↔
        (baseline hc).piMinus * (baseline hc).rho / (1 + (baseline hc).rho) <
          (baseline hc).alphaMix Tmax M) := by
  obtain ⟨t, ht⟩ := baseline_exists_optimal hc hM.le hT
  exact ⟨t, ht, (baseline hc).A1 hM hT ht⟩

end Picard.H0
