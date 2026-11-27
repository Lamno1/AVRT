/-
  Lean statements for the explicit diagonal baseline.
-/
import PicardMath.Lemma44
import PicardMath.Lemma45
import PicardMath.Cor57
import PicardMath.Thm54Main
import PicardMath.Thm58
import PicardMath.Thm56

open scoped BigOperators ENNReal

noncomputable section

namespace Picard

/-- **Lemma 4.4, item 1** (paper_body.md L578–580), together with the closed form of
    Proposition 4.1, item 3: the TV distance between P and Q_t equals H(t)/(1+T). -/
theorem lemma_4_4_item1 {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ}
    (ht : ∀ k, 0 ≤ t k) (hs : Summable t) :
    dTV c t = D c t :=
  lemma_4_4_item1_proof hc ht hs

/-- **Lemma 4.5, item 1** (L662–663): finite TV-active set under Picard solvability. -/
theorem lemma_4_5_item1 {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ}
    (ht : ∀ k, 0 ≤ t k) (hs : Summable t) (hT : 0 < mass t) (hN : energy c t < ⊤) :
    (activeSet c t).Finite :=
  lemma_4_5_item1_proof hc ht hT hN

/-- What the proof of Lemma 4.5 actually establishes (L688–689), which is stronger than
    item 1 and is what Corollary 5.7 needs: every mode beyond some N is *strictly*
    TV-inactive. (Proof-internal statement, not a numbered claim of the paper.) -/
theorem lemma_4_5_eventually_strictly_inactive {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ}
    (ht : ∀ k, 0 ≤ t k) (hs : Summable t) (hT : 0 < mass t) (hN : energy c t < ⊤) :
    ∃ N, ∀ k, N ≤ k → t k < mass t * a c k :=
  lemma_4_5_eventually_proof hc ht hT hN

/-- **Theorem 5.4** (L874–885): partial cancellation is strictly suboptimal. -/
theorem thm_5_4 {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax) :
    alphaMix c Tmax M < betaPC c Tmax M :=
  thm_5_4_proof hc hM hT

/-- **Theorem 5.6, item 1** (L1017–1029): the infimum is attained.
    Note: the paper's 𝓕_M uses `τ_M ≤ T`; L1025 states this is the same set as the
    feasible set of Prop. 4.1(4), which is what `Feasible` encodes (`0 < T`). -/
theorem thm_5_6_item1 {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 ≤ M) (hTmax : 0 < Tmax)
    (hne : ∃ t, Feasible c Tmax M t) :
    ∃ t, IsOptimal c Tmax M t ∧ dTV c t = alphaMix c Tmax M :=
  thm_5_6_item1_proof hc hne

/-- **Corollary 5.7** (L1149–1152): every optimal allocation saturates the norm bound,
    whether `T* < T_max` or `T* = T_max`. -/
theorem cor_5_7 {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 ≤ M) {t : ℕ → ℝ}
    (hopt : IsOptimal c Tmax M t) :
    energy c t = ENNReal.ofReal (M ^ 2) :=
  cor_5_7_proof hc hopt

/-- **Theorem 5.8** (L1207–1212): every strictly TV-inactive mode n ≥ 2 of a global
    optimum is strictly over-cancelled. -/
theorem thm_5_8 {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    {t : ℕ → ℝ} (hopt : IsOptimal c Tmax M t) :
    ∀ j, 1 ≤ j → t j < mass t * a c j → d c j < t j :=
  thm_5_8_proof hc hM hT hopt

end Picard
