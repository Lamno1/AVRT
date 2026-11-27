/-
  PicardMath/BasicB3.lean — definitions used by the batch-3 statements (Section 6),
  moved verbatim from StatementsB3.lean so that proof files can import them without
  an import cycle. Same conventions as Basic.lean: Lean index k ↔ paper n = k+1.
-/
import PicardMath.BasicB2

open scoped BigOperators ENNReal Topology
open Filter Set

noncomputable section

namespace Picard

/-- Deficit `u_n = |m_P(n)| = −m_P(n)`. -/
def u (c : ℝ) (k : ℕ) : ℝ := -mP c k

/-- Excess mass `r = Σ_{n≥2} (t_n − d_n)_+`. -/
def rExcess (c : ℝ) (t : ℕ → ℝ) : ℝ := ∑' k, max (t (k + 1) - d c (k + 1)) 0

/-- `O(t*) = {n ≥ 2 : d_n < T* a_n}` (Lean k ≥ 1). -/
def overSet (c : ℝ) (t : ℕ → ℝ) : Set ℕ := {k | 1 ≤ k ∧ d c k < mass t * a c k}

/-- Feasible set of the minimal-mass program of Prop 6.2. -/
def MassFeasible (c M : ℝ) (t : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ t k) ∧ Summable t ∧ t 0 = 0 ∧ energy c t ≤ ENNReal.ofReal (M ^ 2)

/-- Exact-cancellation budget `D_d = D(d)` (t_1 = 0, so `dd`). -/
def Dd (c : ℝ) : ℝ := D c (dd c)

/-- `T̄ = D_d/(π_- − D_d)`. -/
def Tbar (c : ℝ) : ℝ := Dd c / (piMinus c - Dd c)

/-- `Φ(τ) = Σ_{n≥2} p_n ((1−u_n)/2 − u_n/τ)_+`. -/
def Phi (c τ : ℝ) : ℝ := ∑' k, p (k + 1) * max ((1 - u c (k + 1)) / 2 - u c (k + 1) / τ) 0

/-- `ν(τ) = Σ_{n≥2, u_n < τ/(2+τ)} p_n`. -/
def nu (c τ : ℝ) : ℝ :=
  ∑' k, {j : ℕ | u c (j + 1) < τ / (2 + τ)}.indicator (fun j => p (j + 1)) k

/-- `t̄_n = (d_n + p_n/3)/(2/3)`: the allocation with `m_Q(n) = 1/3`. -/
def tbar (c : ℝ) (k : ℕ) : ℝ := (d c k + p k / 3) / (2 / 3)

/-- The region `𝒞` of Thm 6.6. -/
def regionC (c Tmax M : ℝ) : Set (ℕ → ℝ) :=
  {t | t 0 = 0 ∧ (∀ k, 1 ≤ k → 0 ≤ t k ∧ t k ≤ tbar c k) ∧ mass t ≤ Tmax ∧
       energy c t ≤ ENNReal.ofReal (M ^ 2)}

/-- `F(α) = min_{t ∈ 𝒞} (H(t) − α(1 + Σ t_n))`. -/
def Fdink (c Tmax M α : ℝ) : ℝ := sInf ((fun t => H c t - α * (1 + mass t)) '' regionC c Tmax M)

/-- `A_0 = {n ≥ 2 : d_n > S a_n}`, `I_0 = {n ≥ 2 : d_n < S a_n}` (Lean k ≥ 1). -/
def A0 (c : ℝ) : Set ℕ := {k | 1 ≤ k ∧ S c * a c k < d c k}
def I0 (c : ℝ) : Set ℕ := {k | 1 ≤ k ∧ d c k < S c * a c k}

/-- The constant K of Thm 6.7. -/
def Kconst (c : ℝ) : ℝ :=
  let aA0 := ∑' k, (A0 c).indicator (a c) k
  1 / (1 + S c) *
    Real.sqrt ((1 - aA0 - Dd c) ^ 2 * (∑' k, (A0 c).indicator (fun k => w c k ^ 2) k) +
               (aA0 + Dd c) ^ 2 * (∑' k, (I0 c).indicator (fun k => w c k ^ 2) k))

end Picard
