/-
  PicardMath/BasicB2.lean — extra definitions needed for the batch-2 statements
  (rest of Sections 4–5 of Bài 2). Same conventions as Basic.lean:
  Lean index k ↔ paper mode n = k+1. Exceptions are flagged where a quantity keeps the
  paper's own index (AJ, tauM use the paper's J).
-/
import PicardMath.Cor57
import PicardMath.PCExist

open scoped BigOperators ENNReal Topology
open Filter Set

noncomputable section

namespace Picard

/-- `w_n = p_n + d_n` (Thm 5.11). -/
def w (c : ℝ) (k : ℕ) : ℝ := p k + d c k

/-- Truncated Picard norm `A_J = (1 + c² Σ_{n=2}^J 1/(n+1))^{1/2}` — PAPER index J (J ≥ 2). -/
def AJ (c : ℝ) (J : ℕ) : ℝ :=
  Real.sqrt (1 + c ^ 2 * ∑ n ∈ Finset.Icc 2 J, (1 : ℝ) / ((n : ℝ) + 1))

/-- `τ_M = (1/(1 + c/√3)) · sup_{J ≥ 2} 2^{-J} (A_J − M)_+` — PAPER index J. -/
def tauM (c M : ℝ) : ℝ :=
  (1 / (1 + c / Real.sqrt 3)) *
    sSup {x : ℝ | ∃ J : ℕ, 2 ≤ J ∧ x = (1 / 2 : ℝ) ^ J * max (AJ c J - M) 0}

/-- `t*` minimizes d_TV over the partial-cancellation class `𝒜_pc(M)`. -/
def IsOptimalPC (c Tmax M : ℝ) (t : ℕ → ℝ) : Prop :=
  FeasiblePC c Tmax M t ∧ ∀ s, FeasiblePC c Tmax M s → dTV c t ≤ dTV c s

/-- Finite-core class `𝒜_pc^{(N)}(M)`: partial cancellation with exact tail completion
    `t_n = d_n` for paper n > N, i.e. Lean k ≥ N. -/
def FeasiblePCN (c Tmax M : ℝ) (N : ℕ) (t : ℕ → ℝ) : Prop :=
  FeasiblePC c Tmax M t ∧ ∀ k, N ≤ k → t k = d c k

/-- `β_N(M) = inf { d_TV : t ∈ 𝒜_pc^{(N)}(M) }`. -/
def betaN (c Tmax M : ℝ) (N : ℕ) : ℝ := sInf (dTV c '' {t | FeasiblePCN c Tmax M N t})

/-- `C_N = { t ∈ 𝓕_M : t_n = d_n for n > N }` (Prop 5.10), paper n > N ↔ Lean k ≥ N. -/
def CN (c Tmax M : ℝ) (N : ℕ) (t : ℕ → ℝ) : Prop :=
  Feasible c Tmax M t ∧ ∀ k, N ≤ k → t k = d c k

/-- `γ_N = inf_{t ∈ C_N} D(t)` (stated with d_TV, which equals D on 𝓕_M by Lemma 4.4(1)). -/
def gammaN (c Tmax M : ℝ) (N : ℕ) : ℝ := sInf (dTV c '' {t | CN c Tmax M N t})

/-- Sequential compactness in ℓ¹: every sequence in K has a subsequence converging in ℓ¹
    norm to a point of K. Summability of the differences is required explicitly, so the
    `tsum = 0` junk value of a non-summable series cannot make convergence trivial. -/
def L1SeqCompact (K : Set (ℕ → ℝ)) : Prop :=
  ∀ u : ℕ → ℕ → ℝ, (∀ j, u j ∈ K) →
    ∃ t ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ j, Summable (fun k => |u (φ j) k - t k|)) ∧
      Tendsto (fun j => ∑' k, |u (φ j) k - t k|) atTop (𝓝 0)

/-! ## Minority mixtures (Prop 4.1 item 1) -/

/-- `T_max = (π_target − π_+)/(1 − π_target)`. -/
def TmaxOf (c πt : ℝ) : ℝ := (πt - piPlus c) / (1 - πt)

/-- An admissible minority mixture `Q = (1−α)P + α(R ⊗ δ_{+1})`: α ∈ (0,1), R a probability
    on ℕ with R(1) = 0 (label fidelity), and prevalence `Q(Y=+1) = (1−α)π_+ + α ≤ π_target`. -/
def MixAdm (c πt : ℝ) (αR : ℝ × (ℕ → ℝ)) : Prop :=
  0 < αR.1 ∧ αR.1 < 1 ∧ (∀ k, 0 ≤ αR.2 k) ∧ HasSum αR.2 1 ∧ αR.2 0 = 0 ∧
    (1 - αR.1) * piPlus c + αR.1 ≤ πt

/-- Admissible allocation of Prop 4.1(1): `t ∈ ℓ¹_+`, `t_1 = 0`, `T ∈ (0, T_max]`. -/
def AllocAdm (c πt : ℝ) (t : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ t k) ∧ Summable t ∧ t 0 = 0 ∧ 0 < mass t ∧ mass t ≤ TmaxOf c πt

/-- Joint law of the mixture `(1−α)P + α(R ⊗ δ_{+1})`. -/
def mixLaw (c : ℝ) (αR : ℝ × (ℕ → ℝ)) (k : ℕ) (y : Bool) : ℝ :=
  (1 - αR.1) * Pj c k y + αR.1 * (if y then αR.2 k else 0)

/-! ## Post-intervention covariance / mean embedding in the diagonal model (Prop 4.1 item 2) -/

/-- `Q(X = n) = (p_n + t_n)/(1+T)`: the diagonal of `Σ_Q`. -/
def qX (t : ℕ → ℝ) (k : ℕ) : ℝ := (p k + t k) / (1 + mass t)

/-- `μ_{Q,n} = (p_n m_P(n) + t_n)/(1+T)`. -/
def muQ (c : ℝ) (t : ℕ → ℝ) (k : ℕ) : ℝ := (p k * mP c k + t k) / (1 + mass t)

/-- `μ_Q ∈ Ran(Σ_Q)` for the diagonal operator `Σ_Q = diag(Q(X=n))` on ℓ²(ℕ). -/
def InRange (c : ℝ) (t : ℕ → ℝ) : Prop :=
  ∃ f : ℕ → ℝ, Memℓp f 2 ∧ ∀ k, qX t k * f k = muQ c t k

end Picard
