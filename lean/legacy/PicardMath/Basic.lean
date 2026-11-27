/-
  PicardMath/Basic.lean — faithful definitions of the diagonal model of Bài 2
  ("Minimal total-variation interventions for Picard solvability"), Sections 3–5.

  Source of truth: focused/paper_body.md (Proposition 4.1, Lemma 4.4, Lemma 4.5).

  INDEXING CONVENTION (the only deliberate change of notation):
    Lean index `k : ℕ` (starting at 0) represents paper mode `n = k + 1`.
    So `p k = 2^{-(k+1)}`, `mP c 0 = -1` (paper m_P(1) = -1),
    `mP c k = -c / √(k+2)` for k ≥ 1 (paper m_P(n) = -c/√(n+1), n ≥ 2),
    and synthetic label fidelity `t_1 = 0` becomes `t 0 = 0`.

  Everything is over ℝ. Infinite sums are `tsum` and summability is always an explicit
  hypothesis or part of a definition, never silently assumed.
-/
import Mathlib

open scoped BigOperators ENNReal

noncomputable section

namespace Picard

/-! ## Baseline distribution P (Proposition 4.1) -/

/-- Baseline marginal `p_n = 2^{-n}` (paper index n = k+1). -/
def p (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 1)

/-- Baseline Bayes regression function: `m_P(1) = -1`, `m_P(n) = -c/√(n+1)` for n ≥ 2. -/
def mP (c : ℝ) (k : ℕ) : ℝ := if k = 0 then -1 else -c / Real.sqrt ((k : ℝ) + 2)

/-- `a_n = P(X = n, Y = +1) = p_n (1 + m_P(n)) / 2`. -/
def a (c : ℝ) (k : ℕ) : ℝ := p k * (1 + mP c k) / 2

/-- `b_n = P(X = n, Y = -1) = p_n (1 - m_P(n)) / 2`. -/
def b (c : ℝ) (k : ℕ) : ℝ := p k * (1 - mP c k) / 2

/-- Class probabilities `π_+ = Σ a_n`, `π_- = Σ b_n`. -/
def piPlus (c : ℝ) : ℝ := ∑' k, a c k
def piMinus (c : ℝ) : ℝ := ∑' k, b c k

/-- Exact-cancellation level `d_n = -p_n m_P(n)`. -/
def d (c : ℝ) (k : ℕ) : ℝ := -(p k * mP c k)

/-- Total tail deficit `S = Σ_{n ≥ 2} d_n`. -/
def S (c : ℝ) : ℝ := ∑' k, d c (k + 1)

/-! ## Allocations and the intervened distribution Q_t (Proposition 4.1, items 1–2) -/

/-- Total added mass `T = Σ t_n`. -/
def mass (t : ℕ → ℝ) : ℝ := ∑' k, t k

/-- Post-intervention regression function `m_Q(n) = (p_n m_P(n) + t_n)/(p_n + t_n)`. -/
def mQ (c : ℝ) (t : ℕ → ℝ) (k : ℕ) : ℝ := (p k * mP c k + t k) / (p k + t k)

/-- Extended-value Picard energy `𝒩(t) = Σ m_Q(n)^2 ∈ [0, ∞]`. -/
def energy (c : ℝ) (t : ℕ → ℝ) : ℝ≥0∞ := ∑' k, ENNReal.ofReal (mQ c t k ^ 2)

/-- Joint law of P on ℕ × {±1}; `true` encodes Y = +1. -/
def Pj (c : ℝ) (k : ℕ) (y : Bool) : ℝ := if y then a c k else b c k

/-- Joint law of `Q_t = (P + T·(R ⊗ δ_{+1}))/(1+T)` with `t_n = T R(n)`. -/
def Qj (c : ℝ) (t : ℕ → ℝ) (k : ℕ) (y : Bool) : ℝ :=
  (Pj c k y + (if y then t k else 0)) / (1 + mass t)

/-- Total variation distance between P and Q_t on the discrete space ℕ × {±1},
    `d_TV = ½ Σ_{(n,y)} |P(n,y) − Q(n,y)|`, defined from the two measures directly
    (not from the paper's closed form, which is a theorem: Prop. 4.1(3), Lemma 4.4(1)). -/
def dTV (c : ℝ) (t : ℕ → ℝ) : ℝ :=
  (1 / 2) * ∑' k, (|Pj c k true - Qj c t k true| + |Pj c k false - Qj c t k false|)

/-- Positive-part numerator `H(t) = Σ (t_n − T a_n)_+` (Lemma 4.4(2)). -/
def H (c : ℝ) (t : ℕ → ℝ) : ℝ := ∑' k, max (t k - mass t * a c k) 0

/-- `D(t) = H(t)/(1+T)` (Lemma 4.4(1)). -/
def D (c : ℝ) (t : ℕ → ℝ) : ℝ := H c t / (1 + mass t)

/-- TV-active set `I(t) = {n : t_n > T a_n}`. -/
def activeSet (c : ℝ) (t : ℕ → ℝ) : Set ℕ := {k | t k > mass t * a c k}

/-! ## The minimal minority-mixture program (Proposition 4.1, item 4) -/

/-- Admissible allocation: `t ∈ ℓ¹_+`, `t_1 = 0`, `T ∈ (0, T_max]`, `𝒩(t) ≤ M²`. -/
def Feasible (c Tmax M : ℝ) (t : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ t k) ∧ Summable t ∧ t 0 = 0 ∧ 0 < mass t ∧ mass t ≤ Tmax ∧
    energy c t ≤ ENNReal.ofReal (M ^ 2)

/-- `α*_mix(P; M) = inf { d_TV(P, Q_t) : t feasible }`. -/
def alphaMix (c Tmax M : ℝ) : ℝ := sInf (dTV c '' {t | Feasible c Tmax M t})

/-- `t*` is a global minimizer of the program. -/
def IsOptimal (c Tmax M : ℝ) (t : ℕ → ℝ) : Prop :=
  Feasible c Tmax M t ∧ ∀ s, Feasible c Tmax M s → dTV c t ≤ dTV c s

/-- Partial-cancellation class `𝒜_pc(M)`: feasible and `t_n ≤ d_n` for all n ≥ 2. -/
def FeasiblePC (c Tmax M : ℝ) (t : ℕ → ℝ) : Prop :=
  Feasible c Tmax M t ∧ ∀ k, 1 ≤ k → t k ≤ d c k

/-- `β_pc(M) = inf { d_TV : t ∈ 𝒜_pc(M) }`. -/
def betaPC (c Tmax M : ℝ) : ℝ := sInf (dTV c '' {t | FeasiblePC c Tmax M t})

/-- Standing hypotheses on the baseline parameter: `c ∈ (0, 1/2]`. -/
def ValidC (c : ℝ) : Prop := 0 < c ∧ c ≤ 1 / 2

end Picard
