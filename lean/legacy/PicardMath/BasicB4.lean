/-
  PicardMath/BasicB4.lean — Batch 4 definitions for Section 3 (diagonal model, κ = 1).
-/
import PicardMath.BasicB2

open scoped BigOperators ENNReal Topology
open Filter Set

noncomputable section

namespace Picard

/-! ## General laws Q on ℕ × {±1} in the diagonal model -/

/-- `q` is a probability law on ℕ × {±1} (`true` = +1). -/
def IsLaw (q : ℕ → Bool → ℝ) : Prop :=
  (∀ k y, 0 ≤ q k y) ∧ HasSum (fun k => q k true + q k false) 1

/-- Marginal `Q(X = n)` = diagonal of `Σ_Q`. -/
def lawX (q : ℕ → Bool → ℝ) (k : ℕ) : ℝ := q k true + q k false

/-- `μ_{Q,n} = E_Q[Y 1{X=n}] = Q(n,+1) − Q(n,−1)`. -/
def lawMu (q : ℕ → Bool → ℝ) (k : ℕ) : ℝ := q k true - q k false

/-- Picard solvability `μ_Q ∈ Ran(Σ_Q)`, Σ_Q = diag(Q(X=n)) on ℓ²(ℕ). -/
def PicardSolv (q : ℕ → Bool → ℝ) : Prop :=
  ∃ f : ℕ → ℝ, Memℓp f 2 ∧ ∀ k, lawX q k * f k = lawMu q k

/-- Minimum-norm solution `f_Q† = Σ_Q† μ_Q` (0 where Q(X=n) = 0). -/
def fdag (q : ℕ → Bool → ℝ) (k : ℕ) : ℝ := if lawX q k = 0 then 0 else lawMu q k / lawX q k

/-- `‖f_Q†‖²` as an extended value. -/
def fdagNormSq (q : ℕ → Bool → ℝ) : ℝ≥0∞ := ∑' k, ENNReal.ofReal (fdag q k ^ 2)

/-- `d_TV(P, Q)` on ℕ × {±1}. -/
def tvd (c : ℝ) (q : ℕ → Bool → ℝ) : ℝ :=
  (1 / 2) * ∑' k, (|Pj c k true - q k true| + |Pj c k false - q k false|)

/-- `α*_all(P; M)`: infimum of d_TV over all Picard-solvable laws with `‖f_Q†‖ ≤ M`. -/
def alphaAll (c M : ℝ) : ℝ :=
  sInf {x | ∃ q, IsLaw q ∧ PicardSolv q ∧ fdagNormSq q ≤ ENNReal.ofReal (M ^ 2) ∧ x = tvd c q}

/-- Best achievable ball residual `δ_M(P) = inf_{‖f‖ ≤ M} ‖μ_P − Σ_P f‖` (Def 3.3). -/
def deltaM (c M : ℝ) : ℝ :=
  sInf {x | ∃ f : ℕ → ℝ, Memℓp f 2 ∧ ∑' k, f k ^ 2 ≤ M ^ 2 ∧
              x = Real.sqrt (∑' k, (p k * mP c k - p k * f k) ^ 2)}

/-- Square-loss risk on P: `R_P(f) = E_P (Y − f(X))²`. -/
def riskP (c : ℝ) (f : ℕ → ℝ) : ℝ := ∑' k, (a c k * (1 - f k) ^ 2 + b c k * (1 + f k) ^ 2)

/-- Regularized solution `f_{Q,λ} = (Σ_Q + λ)^{-1} μ_Q` in the diagonal model. -/
def fReg (q : ℕ → Bool → ℝ) (lam : ℝ) (k : ℕ) : ℝ := lawMu q k / (lawX q k + lam)

/-- The baseline P as a law. -/
def lawP (c : ℝ) : ℕ → Bool → ℝ := Pj c

/-- Tail-cancellation allocation of Prop 3.1: `t_n = d_n` for paper n > N (Lean k ≥ N). -/
def tN (c : ℝ) (N : ℕ) (k : ℕ) : ℝ := if N ≤ k then d c k else 0

/-- `S_N = c Σ_{n>N} 2^{-n}/√(n+1)`. -/
def SN (c : ℝ) (N : ℕ) : ℝ := ∑' k, d c (k + N)

/-- `R_N(n) = c 2^{-n}/(S_N √(n+1))` for n > N, else 0. -/
def RN (c : ℝ) (N : ℕ) (k : ℕ) : ℝ := tN c N k / SN c N

/-- `α_N = S_N/(1+S_N)`. -/
def alphaN (c : ℝ) (N : ℕ) : ℝ := SN c N / (1 + SN c N)

/-- `sup_{J ≥ 2} 2^{-J}(A_J − M)_+`. -/
def supLB (c M : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ J : ℕ, 2 ≤ J ∧ x = (1 / 2 : ℝ) ^ J * max (AJ c J - M) 0}

end Picard

