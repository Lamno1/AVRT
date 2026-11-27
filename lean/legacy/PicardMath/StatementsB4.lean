/-
  PicardMath/StatementsB4.lean — batch 4: Section 3 in the diagonal (delta-kernel) model,
  κ = 1. Proofs are in B4Sec3a..c.

  SCOPE NOTE. Prop 3.4, Cor 3.6 and Prop 3.7 are stated in the paper for a general RKHS
  with bounded feature map. Here they are formalized ONLY for the delta kernel on ℕ
  (H_K = ℓ²(ℕ), κ = 1) with the explicit baseline P and an ARBITRARY law Q on ℕ × {±1}.
  The general-RKHS versions are not covered.

  PAPER ISSUE. The admissible class 𝒞_adm(P; π_target) ("Condition 3", majority
  preservation, label fidelity) is used in Prop 3.1(5), Cor 3.2(3), Prop 3.4(3), Cor 3.5
  but is not defined in focused/paper_body.md. Since minority mixtures ⊆ 𝒞_adm ⊆ all laws,
  lower bounds are stated over ALL Picard-solvable laws (stronger) and upper bounds over
  minority mixtures (stronger), which implies the paper's bracket for any 𝒞_adm in between.
-/
import PicardMath.BasicB4
import PicardMath.B4Sec3a
import PicardMath.B4Sec3b
import PicardMath.B4Sec3c

open scoped BigOperators ENNReal Topology
open Filter Set

noncomputable section

namespace Picard

/-! ## Prop 3.1 (L48–91), paper N ≥ 2 -/

theorem prop_3_1_item1 {c : ℝ} (hc : ValidC c) :
    ¬ Summable (fun k => mP c k ^ 2) ∧ ¬ PicardSolv (lawP c) ∧
    Tendsto (fun lam : ℝ => ∑' k, fReg (lawP c) lam k ^ 2) (𝓝[>] 0) atTop :=
  prop_3_1_item1_proof hc

theorem prop_3_1_item2 {c : ℝ} (hc : ValidC c) :
    (∀ N, 2 ≤ N → 0 < SN c N) ∧ Tendsto (SN c) atTop (𝓝 0) ∧
    (∀ N, 2 ≤ N → (∀ k, 0 ≤ RN c N k) ∧ HasSum (RN c N) 1) ∧
    (∀ N, 2 ≤ N → 0 < alphaN c N ∧ alphaN c N < 1) ∧ Tendsto (alphaN c) atTop (𝓝 0) ∧
    (∀ N, 2 ≤ N → ∀ k y,
      mixLaw c (alphaN c N, RN c N) k y = Qj c (tN c N) k y) :=
  prop_3_1_item2_proof hc

theorem prop_3_1_item3 {c : ℝ} (hc : ValidC c) {N : ℕ} (hN : 2 ≤ N) :
    (∀ k, N ≤ k → lawMu (Qj c (tN c N)) k = 0) ∧
    (∀ k, k < N → mQ c (tN c N) k = mP c k) ∧
    (∀ k, mQ c (tN c N) k = if N ≤ k then 0 else mP c k) ∧
    energy c (tN c N) = ENNReal.ofReal (1 + c ^ 2 * ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) + 1)) ∧
    PicardSolv (Qj c (tN c N)) :=
  prop_3_1_item3_proof hc hN

theorem prop_3_1_item4 {c : ℝ} (hc : ValidC c) :
    (∀ N, 2 ≤ N → 0 < dTV c (tN c N) ∧ dTV c (tN c N) ≤ alphaN c N) ∧
    ∀ ε > 0, ∃ N₀, ∀ N, N₀ ≤ N → dTV c (tN c N) < ε :=
  prop_3_1_item4_proof hc

/-- Item 5: the unconstrained minimal budget over Picard-solvable minority mixtures (any
    `π_target > π_+`, i.e. `T_max > 0`) is 0, and it is not attained, since d_TV = 0 forces
    Q = P, which is not Picard solvable. -/
theorem prop_3_1_item5 {c Tmax : ℝ} (hc : ValidC c) (hT : 0 < Tmax) :
    sInf (dTV c '' {t | (∀ k, 0 ≤ t k) ∧ Summable t ∧ t 0 = 0 ∧ 0 < mass t ∧
                        mass t ≤ Tmax ∧ PicardSolv (Qj c t)}) = 0 ∧
    (∀ q, IsLaw q → tvd c q = 0 → ¬ PicardSolv q) :=
  prop_3_1_item5_proof hc hT

/-- Item 6: admissibility of `Q_N` and zero 0-1 risk change. -/
theorem prop_3_1_item6 {c : ℝ} (hc : ValidC c) :
    (∀ N, 2 ≤ N → ∀ k, Qj c (tN c N) k false = (1 - alphaN c N) * b c k) ∧
    (∀ N, 2 ≤ N →
      piPlus c < (1 - alphaN c N) * piPlus c + alphaN c N ∧
      (1 - alphaN c N) * piPlus c + alphaN c N < 1 / 2) ∧
    Tendsto (fun N => (1 - alphaN c N) * piPlus c + alphaN c N) atTop (𝓝 (piPlus c)) ∧
    (∀ N, 2 ≤ N → ∀ k, RN c N k ≠ 0 → 1 / 4 < a c k / p k) ∧
    (∀ N, 2 ≤ N → ∀ lam : ℝ, 0 < lam → ∀ k,
      fReg (Qj c (tN c N)) lam k ≤ 0 ∧ fReg (lawP c) lam k < 0) :=
  prop_3_1_item6_proof hc

/-! ## Cor 3.2 (L142–160) -/

theorem cor_3_2 {c : ℝ} (hc : ValidC c) :
    (∀ N, 2 ≤ N → fdagNormSq (Qj c (tN c N)) =
        ENNReal.ofReal (1 + c ^ 2 * ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) + 1))) ∧
    Tendsto (fun N : ℕ => (1 + c ^ 2 * ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) + 1)) /
        (c ^ 2 * Real.log N)) atTop (𝓝 1) ∧
    Tendsto (fun N => dTV c (tN c N)) atTop (𝓝 0) ∧
    Tendsto (fun N => fdagNormSq (Qj c (tN c N))) atTop (𝓝 ⊤) ∧
    ∀ M, 1 < M → 0 < alphaAll c M :=
  cor_3_2_proof hc

/-! ## Prop 3.4 (L173–192), delta kernel, κ = 1 -/

theorem prop_3_4 {c M : ℝ} (hc : ValidC c) (hM : 0 ≤ M) :
    0 < deltaM c M ∧
    (∀ q, IsLaw q → PicardSolv q → fdagNormSq q ≤ ENNReal.ofReal (M ^ 2) →
      deltaM c M / (2 + M) ≤ tvd c q) ∧
    deltaM c M / (2 + M) ≤ alphaAll c M :=
  prop_3_4_proof hc hM

/-! ## Cor 3.5 (L250–263) -/

theorem cor_3_5 {c M : ℝ} (hc : ValidC c) (hM : 0 ≤ M) :
    0 < supLB c M ∧ supLB c M / (2 + M) ≤ alphaAll c M ∧
    ∀ Tmax N, 2 ≤ N → AJ c N ≤ M → SN c N ≤ Tmax →
      supLB c M / (2 + M) ≤ alphaMix c Tmax M ∧
      alphaMix c Tmax M ≤ SN c N / (1 + SN c N) ∧ SN c N / (1 + SN c N) < 1 :=
  cor_3_5_proof hc hM

/-! ## Cor 3.6 (L283–294), delta kernel -/

theorem cor_3_6 {c : ℝ} (hc : ValidC c) (Q : ℕ → ℕ → Bool → ℝ) (hQ : ∀ j, IsLaw (Q j))
    (hTV : Tendsto (fun j => tvd c (Q j)) atTop (𝓝 0)) (hPic : ∀ j, PicardSolv (Q j)) :
    Tendsto (fun j => fdagNormSq (Q j)) atTop (𝓝 ⊤) :=
  cor_3_6_proof hc Q hQ hTV hPic

/-! ## Prop 3.7 (L315–319), delta kernel, κ = 1 -/

theorem prop_3_7 {c M : ℝ} (hc : ValidC c) (hM : 0 ≤ M) {q : ℕ → Bool → ℝ} (hq : IsLaw q)
    (hPic : PicardSolv q) (hnorm : fdagNormSq q ≤ ENNReal.ofReal (M ^ 2)) :
    riskP c (fdag q) - sInf {x | ∃ g : ℕ → ℝ, Memℓp g 2 ∧ ∑' k, g k ^ 2 ≤ M ^ 2 ∧
                                  x = riskP c g}
      ≤ 2 * (1 + M) ^ 2 * tvd c q :=
  prop_3_7_proof hc hM hq hPic hnorm

end Picard
