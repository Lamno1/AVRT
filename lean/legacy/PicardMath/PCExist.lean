/-
  PicardMath/PCExist.lean — existence of a minimizer of D on the partial-cancellation
  class 𝒜_pc(M) (used by Thm 5.4, Step 2; the paper cites Proposition 5.1 Step 2).

  Method: 𝒜_pc(M) ⊆ K := Π_n [0, d'_n] (compact by Tychonoff). On K, mass and D are
  continuous (dominated by the summable d'), the energy is lower semicontinuous (tsum of
  continuous ℝ≥0∞ terms), and positivity of the mass is automatic (energy(0) = ∞).
-/
import PicardMath.Cor57

open scoped BigOperators ENNReal
open Filter Topology Set

noncomputable section

namespace Picard

/-! ### Elementary facts about d -/

/-- `d'_n`: the exact-cancellation vector with the label-fidelity constraint `t_1 = 0`. -/
def dd (c : ℝ) (k : ℕ) : ℝ := if k = 0 then 0 else d c k

lemma d_nonneg {c : ℝ} (hc : ValidC c) (k : ℕ) : 0 ≤ d c k := by
  have := mP_bounds hc k; have := p_pos k; unfold d; nlinarith

lemma d_le_p {c : ℝ} (hc : ValidC c) (k : ℕ) : d c k ≤ p k := by
  have := mP_bounds hc k; have := p_pos k; unfold d; nlinarith

lemma dd_nonneg {c : ℝ} (hc : ValidC c) (k : ℕ) : 0 ≤ dd c k := by
  unfold dd; split_ifs; · exact le_rfl
  · exact d_nonneg hc k

lemma dd_le_p {c : ℝ} (hc : ValidC c) (k : ℕ) : dd c k ≤ p k := by
  unfold dd; split_ifs; · exact (p_pos k).le
  · exact d_le_p hc k

lemma dd_summable {c : ℝ} (hc : ValidC c) : Summable (dd c) :=
  Summable.of_nonneg_of_le (dd_nonneg hc) (dd_le_p hc) p_summable

lemma mass_dd {c : ℝ} (hc : ValidC c) : mass (dd c) = S c := by
  unfold mass S
  rw [(dd_summable hc).tsum_eq_zero_add]
  simp [dd]

/-- For n ≥ 2 (k ≥ 1), `p_n m_P(n) = -d_n`. -/
lemma p_mul_mP (c : ℝ) (k : ℕ) : p k * mP c k = -d c k := by unfold d; ring

/-! ### energy(0) = ∞, hence finite energy forces positive mass -/

lemma energy_zero_eq_top {c : ℝ} (hc : ValidC c) : energy c (fun _ => 0) = ⊤ := by
  by_contra h
  have hs := summable_mQ_sq_of_energy_lt_top (lt_top_iff_ne_top.mpr h)
  have h1 : Summable (fun n : ℕ => mQ c (fun _ => 0) (n + 1) ^ 2) :=
    (summable_nat_add_iff 1).mpr hs
  have hc0 : c ≠ 0 := ne_of_gt hc.1
  have h2 : Summable (fun n : ℕ => 1 / ((n + 3 : ℕ) : ℝ)) := by
    have := h1.mul_left (1 / c ^ 2)
    refine this.congr (fun n => ?_)
    have hp := p_pos (n + 1)
    have hx : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 2 := by positivity
    simp only [mQ, add_zero, mP, Nat.add_one_ne_zero, ite_false]
    rw [mul_div_cancel_left₀ _ (ne_of_gt hp), div_pow, Real.sq_sqrt hx]
    push_cast
    field_simp
    ring
  have h3 : Summable (fun n : ℕ => 1 / (n : ℝ)) := by
    refine (summable_nat_add_iff 3).mp ?_
    simpa using h2
  exact Real.not_summable_one_div_natCast h3

lemma mass_pos_of_energy_lt_top {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ}
    (ht : ∀ k, 0 ≤ t k) (hs : Summable t) (hE : energy c t < ⊤) : 0 < mass t := by
  rcases (mass_nonneg ht).lt_or_eq with h | h
  · exact h
  · exfalso
    have hz : t = fun _ => 0 := by
      funext k
      have := hs.le_tsum k (fun j _ => ht j)
      have : t k ≤ mass t := this
      linarith [ht k]
    rw [hz, energy_zero_eq_top hc] at hE
    exact lt_irrefl _ hE

/-! ### The compact box and the clamp map -/

def Kbox (c : ℝ) : Set (ℕ → ℝ) := Set.pi univ (fun k => Icc 0 (dd c k))

lemma isCompact_Kbox (c : ℝ) : IsCompact (Kbox c) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

def clamp (c : ℝ) (t : ℕ → ℝ) : ℕ → ℝ := fun k => max 0 (min (t k) (dd c k))

lemma clamp_eq_of_mem {c : ℝ} {t : ℕ → ℝ} (ht : t ∈ Kbox c) : clamp c t = t := by
  funext k
  have hk : t k ∈ Icc 0 (dd c k) := ht k (mem_univ k)
  simp [clamp, min_eq_left hk.2, max_eq_right hk.1]

lemma continuous_clamp_apply (c : ℝ) (k : ℕ) : Continuous (fun t : ℕ → ℝ => clamp c t k) := by
  unfold clamp; fun_prop

lemma clamp_bounds {c : ℝ} (hc : ValidC c) (t : ℕ → ℝ) (k : ℕ) :
    0 ≤ clamp c t k ∧ clamp c t k ≤ dd c k :=
  ⟨le_max_left _ _, max_le (dd_nonneg hc k) (min_le_right _ _)⟩

lemma continuous_mass_clamp {c : ℝ} (hc : ValidC c) :
    Continuous (fun t => mass (clamp c t)) :=
  continuous_tsum (fun k => continuous_clamp_apply c k) (dd_summable hc)
    (fun k t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (clamp_bounds hc t k).1]
      exact (clamp_bounds hc t k).2)

lemma continuous_H_clamp {c : ℝ} (hc : ValidC c) :
    Continuous (fun t => H c (clamp c t)) := by
  unfold H
  refine continuous_tsum (u := dd c) (fun k => ?_) (dd_summable hc) (fun k t => ?_)
  · exact ((continuous_clamp_apply c k).sub
      ((continuous_mass_clamp hc).mul continuous_const)).max continuous_const
  · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    have hm := mass_nonneg (fun j => (clamp_bounds hc t j).1)
    have ha := a_nonneg hc k
    exact max_le (by nlinarith [(clamp_bounds hc t k).2]) (dd_nonneg hc k)

lemma continuous_D_clamp {c : ℝ} (hc : ValidC c) :
    Continuous (fun t => D c (clamp c t)) := by
  unfold D
  refine (continuous_H_clamp hc).div (continuous_const.add (continuous_mass_clamp hc)) ?_
  intro t
  have := mass_nonneg (fun j => (clamp_bounds hc t j).1)
  linarith

lemma lsc_energy_clamp {c : ℝ} (hc : ValidC c) :
    LowerSemicontinuous (fun t => energy c (clamp c t)) := by
  unfold energy
  refine lowerSemicontinuous_tsum (fun k => ?_)
  apply Continuous.lowerSemicontinuous
  apply ENNReal.continuous_ofReal.comp
  unfold mQ
  apply Continuous.pow
  apply Continuous.div (continuous_const.add (continuous_clamp_apply c k))
    (continuous_const.add (continuous_clamp_apply c k))
  intro t
  exact ne_of_gt (add_pos_of_pos_of_nonneg (p_pos k) (clamp_bounds hc t k).1)

/-! ### energy(d') = 1 -/

lemma mQ_dd_zero {c : ℝ} (k : ℕ) (hk : k ≠ 0) : mQ c (dd c) k = 0 := by
  simp only [mQ, dd, hk, ite_false, p_mul_mP, neg_add_cancel, zero_div]

lemma energy_dd {c : ℝ} : energy c (dd c) = 1 := by
  unfold energy
  rw [tsum_eq_single 0 (fun k hk => by rw [mQ_dd_zero k hk]; simp)]
  have hp := p_pos 0
  simp only [mQ, dd, mP, ite_true, add_zero]
  rw [show p 0 * -1 / p 0 = -1 by field_simp]
  norm_num

/-! ### Existence of a minimizer on 𝒜_pc(M) -/

theorem pc_exists_min {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 ≤ M) (hT : S c ≤ Tmax) :
    ∃ t, FeasiblePC c Tmax M t ∧ ∀ s, FeasiblePC c Tmax M s → D c t ≤ D c s := by
  set F : Set (ℕ → ℝ) := Kbox c ∩ {t | mass (clamp c t) ≤ Tmax} ∩
    {t | energy c (clamp c t) ≤ ENNReal.ofReal (M ^ 2)} with hF
  have hFc : IsCompact F := by
    refine (isCompact_Kbox c).inter_right ?_ |>.inter_right ?_
    · exact isClosed_le (continuous_mass_clamp hc) continuous_const
    · exact (lsc_energy_clamp hc).isClosed_preimage _
  -- membership in F ↔ FeasiblePC
  have toF : ∀ s, FeasiblePC c Tmax M s → s ∈ F := by
    rintro s ⟨⟨hs0, _, hs1, _, hsT, hsE⟩, hsd⟩
    have hK : s ∈ Kbox c := by
      intro k _
      refine ⟨hs0 k, ?_⟩
      unfold dd; split_ifs with h
      · subst h; exact hs1.le
      · exact hsd k (Nat.one_le_iff_ne_zero.mpr h)
    rw [hF]; simp only [mem_inter_iff, mem_ofPred_eq, clamp_eq_of_mem hK]
    exact ⟨⟨hK, hsT⟩, hsE⟩
  have ofF : ∀ s ∈ F, FeasiblePC c Tmax M s := by
    rintro s ⟨⟨hK, hsT⟩, hsE⟩
    simp only [mem_ofPred_eq, clamp_eq_of_mem hK] at hsT hsE
    have h0 : ∀ k, 0 ≤ s k := fun k => (hK k (mem_univ k)).1
    have hle : ∀ k, s k ≤ dd c k := fun k => (hK k (mem_univ k)).2
    have hsum : Summable s := Summable.of_nonneg_of_le h0 hle (dd_summable hc)
    have hs1 : s 0 = 0 := le_antisymm (by simpa [dd] using hle 0) (h0 0)
    have hfin : energy c s < ⊤ := lt_of_le_of_lt hsE ENNReal.ofReal_lt_top
    refine ⟨⟨h0, hsum, hs1, mass_pos_of_energy_lt_top hc h0 hsum hfin, hsT, hsE⟩, ?_⟩
    intro k hk
    simpa [dd, Nat.one_le_iff_ne_zero.mp hk] using hle k
  -- d' is in F
  have hddF : dd c ∈ F := by
    apply toF
    refine ⟨⟨dd_nonneg hc, dd_summable hc, by simp [dd], ?_, ?_, ?_⟩, ?_⟩
    · exact mass_pos_of_energy_lt_top hc (dd_nonneg hc) (dd_summable hc)
        (by rw [energy_dd]; exact ENNReal.one_lt_top)
    · rw [mass_dd hc]; exact hT
    · rw [energy_dd]
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    · intro k hk; simp [dd, Nat.one_le_iff_ne_zero.mp hk]
  -- continuity of D on F
  have hcont : ContinuousOn (D c) F := by
    refine (continuous_D_clamp hc).continuousOn.congr (fun s hs => ?_)
    simp only [clamp_eq_of_mem hs.1.1]
  obtain ⟨x, hxF, hxmin⟩ := hFc.exists_isMinOn ⟨_, hddF⟩ hcont
  exact ⟨x, ofF x hxF, fun s hs => hxmin (toF s hs)⟩

end Picard
