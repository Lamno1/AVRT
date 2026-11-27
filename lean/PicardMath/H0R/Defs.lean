import PicardMath.H0.ValueFunction

/-! The diagonal fixed-ridge repair program over the existing H₀ model. -/

open scoped ENNReal

noncomputable section

namespace Picard.H0.Model

variable (P : Model)

/-- Ridge coordinate at a fixed regularization level. -/
def fR (lam : ℝ) (t : ℕ → ℝ) (k : ℕ) : ℝ :=
  (t k - P.d k) / (P.p k + t k + lam * (1 + mass t))

def energyR (lam : ℝ) (t : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal (P.fR lam t k ^ 2)

/-- The fixed-level program permits zero added mass. -/
def FeasibleR (lam Tmax M : ℝ) (t : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ t k) ∧ Summable t ∧ t 0 = 0 ∧ mass t ≤ Tmax ∧
    P.energyR lam t ≤ ENNReal.ofReal (M ^ 2)

def IsOptimalR (lam Tmax M : ℝ) (t : ℕ → ℝ) : Prop :=
  P.FeasibleR lam Tmax M t ∧ ∀ s, P.FeasibleR lam Tmax M s → P.D t ≤ P.D s

def alphaR (lam Tmax M : ℝ) : ℝ :=
  sInf (P.D '' {t | P.FeasibleR lam Tmax M t})

def RidgeInfeasible (lam M : ℝ) : Prop :=
  ENNReal.ofReal (M ^ 2) < P.energyR lam 0

theorem fR_zero_index (lam : ℝ) {t : ℕ → ℝ} (ht : t 0 = 0) :
    P.fR lam t 0 = -(P.p 0) / (P.p 0 + lam * (1 + mass t)) := by
  simp [fR, ht, d, P.u_zero]

theorem energyR_zero (t : ℕ → ℝ) : P.energyR 0 t = P.energy t := by
  simp [energyR, fR, energy, hfun]

end Picard.H0.Model
