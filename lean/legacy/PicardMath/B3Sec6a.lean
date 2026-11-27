/-
  PicardMath/B3Sec6a.lean — proofs of batch-3 statements (Section 6): `Dd_le_half_piMinus`,
  Prop 6.1, Prop 6.3 (both displays), Thm 6.4 and Thm 6.5.
  Statements are copied verbatim from StatementsB3.lean (as `<name>_proof`).
-/
import PicardMath.BasicB3
import PicardMath.B2Sec4

open scoped BigOperators ENNReal Topology
open Filter Set

noncomputable section

namespace Picard

/-! ### Baseline facts -/

lemma S_nonneg_b3 {c : ℝ} (hc : ValidC c) : 0 ≤ S c := by
  rw [← mass_dd hc]; exact mass_nonneg (dd_nonneg hc)

lemma S_lt_quarter {c : ℝ} (hc : ValidC c) : S c < 1 / 4 := by
  have hS := S_le hc
  have hr1 : 1 < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have : c / (2 * Real.sqrt 3) < 1 / 4 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [hc.1, hc.2]
  linarith

lemma dd_feasible {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 ≤ M) (hT : S c ≤ Tmax) :
    Feasible c Tmax M (dd c) := by
  refine ⟨dd_nonneg hc, dd_summable hc, by simp [dd], ?_, ?_, ?_⟩
  · exact mass_pos_of_energy_lt_top hc (dd_nonneg hc) (dd_summable hc)
      (by rw [energy_dd]; exact ENNReal.one_lt_top)
  · rw [mass_dd hc]; exact hT
  · rw [energy_dd, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)

lemma dTV_dd {c : ℝ} (hc : ValidC c) : dTV c (dd c) = Dd c :=
  lemma_4_4_item1_proof hc (dd_nonneg hc) (dd_summable hc)

lemma Dd_le_S {c : ℝ} (hc : ValidC c) : Dd c ≤ S c := by
  unfold Dd D
  rw [mass_dd hc]
  have h0 := S_nonneg_b3 hc
  have hH := H_dd_le hc
  have hH0 : 0 ≤ H c (dd c) := H_nonneg _
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma Dd_nonneg {c : ℝ} (hc : ValidC c) : 0 ≤ Dd c := by
  unfold Dd D; rw [mass_dd hc]
  exact div_nonneg (H_nonneg _) (by linarith [S_nonneg_b3 hc])

lemma Dd_lt_quarter {c : ℝ} (hc : ValidC c) : Dd c < 1 / 4 :=
  lt_of_le_of_lt (Dd_le_S hc) (S_lt_quarter hc)

lemma piMinus_sub_piPlus {c : ℝ} (hc : ValidC c) : 1 / 2 ≤ piMinus c - piPlus c := by
  have hs : Summable (fun k => b c k - a c k) := (b_summable hc).sub (a_summable hc)
  have h0 : ∀ k, 0 ≤ b c k - a c k := by
    intro k; unfold a b; have := mP_bounds hc k; have := p_pos k; nlinarith
  have h1 := hs.le_tsum 0 (fun k _ => h0 k)
  have hb0 : b c 0 - a c 0 = 1 / 2 := by unfold a b mP p; simp; norm_num
  have e : ∑' k, (b c k - a c k) = piMinus c - piPlus c := (b_summable hc).tsum_sub (a_summable hc)
  linarith

lemma piMinus_ge {c : ℝ} (hc : ValidC c) : 3 / 4 ≤ piMinus c := by
  have := piPlus_add_piMinus hc; have := piMinus_sub_piPlus hc; linarith

theorem Dd_le_half_piMinus_proof {c : ℝ} (hc : ValidC c) : Dd c ≤ piMinus c / 2 := by
  have := Dd_lt_quarter hc; have := piMinus_ge hc; linarith

/-- `H(t) ≥ T π_-`. -/
lemma H_ge_mass_piMinus {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k)
    (hs : Summable t) : mass t * piMinus c ≤ H c t := by
  set T := mass t
  have hT0 : 0 ≤ T := mass_nonneg ht
  have sa := a_summable hc
  have hz : ∑' k, (t k - T * a c k) = T - T * piPlus c := by
    rw [hs.tsum_sub (sa.mul_left T), tsum_mul_left]; rfl
  have hle : ∑' k, (t k - T * a c k) ≤ H c t :=
    (hs.sub (sa.mul_left T)).tsum_le_tsum (fun k => le_max_left _ _)
      (posterm_summable hc ht hs hT0)
  have hpm : T * piPlus c + T * piMinus c = T := by
    rw [← mul_add, piPlus_add_piMinus hc, mul_one]
  linarith

lemma betaPC_eq_of_optimal {c Tmax M : ℝ} {t : ℕ → ℝ} (hopt : IsOptimalPC c Tmax M t) :
    betaPC c Tmax M = dTV c t := by
  unfold betaPC
  exact (show IsLeast (dTV c '' {s | FeasiblePC c Tmax M s}) (dTV c t) from
    ⟨⟨t, hopt.1, rfl⟩, by rintro _ ⟨s, hs, rfl⟩; exact hopt.2 s hs⟩).csInf_eq

lemma alphaMix_le {c Tmax M : ℝ} {s : ℕ → ℝ} (hs : Feasible c Tmax M s) :
    alphaMix c Tmax M ≤ dTV c s :=
  csInf_le ⟨0, by rintro _ ⟨u, _, rfl⟩; exact dTV_nonneg c u⟩ ⟨s, hs, rfl⟩

lemma betaPC_le {c Tmax M : ℝ} {s : ℕ → ℝ} (hs : FeasiblePC c Tmax M s) :
    betaPC c Tmax M ≤ dTV c s :=
  csInf_le ⟨0, by rintro _ ⟨u, _, rfl⟩; exact dTV_nonneg c u⟩ ⟨s, hs, rfl⟩

/-- At an optimum, `α* = D(t*) ≤ D_d`. -/
lemma D_opt_le_Dd {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    {t : ℕ → ℝ} (hopt : IsOptimal c Tmax M t) : D c t ≤ Dd c := by
  have := hopt.2 (dd c) (dd_feasible hc hM.le hT)
  rwa [lemma_4_4_item1_proof hc hopt.1.1 hopt.1.2.1, dTV_dd hc] at this

/-! ### Prop 6.1 -/

/-- Prop 6.1(i): a strictly active mode of a global optimum is not over-cancelled. -/
lemma opt_active_le_d {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    {t : ℕ → ℝ} (hopt : IsOptimal c Tmax M t) {k : ℕ} (hk : 1 ≤ k)
    (hact : mass t * a c k < t k) : t k ≤ d c k := by
  have hαDd := D_opt_le_Dd hc hM hT hopt
  obtain ⟨⟨ht0, hts, ht1, hTpos, hTmax, hE⟩, hmin⟩ := hopt
  by_contra hcon
  push Not at hcon
  set T := mass t with hTdef
  have hk0 : k ≠ 0 := by omega
  have hdk := d_pos hc hk
  have hpm := piMinus_ge hc
  have hDq := Dd_lt_quarter hc
  have h1T : 0 < 1 + T := by linarith
  have hHlt : H c t < piMinus c * (1 + T) := by
    have : H c t / (1 + T) < piMinus c := by unfold D at hαDd; linarith
    rwa [div_lt_iff₀ h1T] at this
  set ε := min (t k - d c k) (t k - T * a c k) / 2 with hε
  have hm0 : 0 < min (t k - d c k) (t k - T * a c k) := lt_min (by linarith) (by linarith)
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hε1 : ε ≤ t k - d c k := by
    have := min_le_left (t k - d c k) (t k - T * a c k); rw [hε]; linarith
  have hε2 : ε ≤ t k - T * a c k := by
    have := min_le_right (t k - d c k) (t k - T * a c k); rw [hε]; linarith
  have htkT : t k ≤ T := coord_le_mass ht0 hts k
  obtain ⟨u, huk, hun⟩ : ∃ u : ℕ → ℝ, u k = t k - ε ∧ ∀ n, n ≠ k → u n = t n :=
    ⟨Function.update t k (t k - ε), by simp, fun n hn => by simp [hn]⟩
  obtain ⟨hus, hum⟩ := tsum_one_point (g := u) hts hun
  have hmu : mass u = T - ε := by
    have : ∑' n, u n = ∑' n, t n - ε := by rw [hum, huk]; ring
    exact this
  have hu0 : ∀ n, 0 ≤ u n := by
    intro n
    by_cases h : n = k
    · subst h; rw [huk]; linarith
    · rw [hun n h]; exact ht0 n
  have hTε : 0 < T - ε := by linarith
  -- energy does not increase
  have hEu : energy c u ≤ energy c t := by
    unfold energy
    refine ENNReal.tsum_le_tsum (fun n => ENNReal.ofReal_le_ofReal ?_)
    by_cases h : n = k
    · subst h
      show hfun c n (u n) ≤ hfun c n (t n)
      rw [huk]
      have hdown := hfun_down_decrease hc n hε0.le (show d c n ≤ t n - ε by linarith)
      have hpt : 0 < p n + t n := by linarith [p_pos n, ht0 n]
      have hrate : 0 ≤ (p n + d c n) / (p n + t n) ^ 2 * ((t n - d c n) / (p n + t n)) :=
        mul_nonneg (div_nonneg (by linarith [p_pos n, d_nonneg hc n]) (sq_nonneg _))
          (div_nonneg (by linarith) hpt.le)
      nlinarith
    · simp only [mQ, hun n h, le_refl]
  have hfeas : Feasible c Tmax M u :=
    ⟨hu0, hus, by rw [hun 0 (Ne.symm hk0)]; exact ht1, by rw [hmu]; exact hTε,
      by rw [hmu]; linarith, hEu.trans hE⟩
  -- H decreases by at least ε π_-
  have hs1 : Summable (fun n => max (t n - T * a c n) 0 + ε * a c n) :=
    (posterm_summable hc ht0 hts hTpos.le).add ((a_summable hc).mul_left ε)
  have hs2 : Summable (fun n => if n = k then ε else 0) :=
    summable_of_ne_finset_zero (s := {k}) (fun n hn => by
      simp only [Finset.mem_singleton] at hn; simp [hn])
  have hterm : ∀ n, max (u n - mass u * a c n) 0 ≤
      (max (t n - T * a c n) 0 + ε * a c n) - (if n = k then ε else 0) := by
    intro n
    rw [hmu]
    have han := a_nonneg hc n
    by_cases h : n = k
    · subst h
      rw [huk, if_pos rfl]
      have ha1 : a c n ≤ 1 := le_trans (a_le_p hc n) (by unfold p; exact pow_le_one₀ (by norm_num) (by norm_num))
      have hnn : 0 ≤ t n - ε - (T - ε) * a c n := by nlinarith
      rw [max_eq_left hnn, max_eq_left (by linarith)]; ring_nf; linarith
    · rw [hun n h, if_neg h, sub_zero]
      have := max_add_le_max_add (x := t n - T * a c n) (mul_nonneg hε0.le han)
      calc max (t n - (T - ε) * a c n) 0 = max (t n - T * a c n + ε * a c n) 0 := by ring_nf
        _ ≤ _ := this
  have hHu : H c u ≤ H c t - ε * piMinus c := by
    have hsum := (posterm_summable hc hu0 hus (by rw [hmu]; linarith)).tsum_le_tsum hterm
      (hs1.sub hs2)
    have heq : ∑' n, ((max (t n - T * a c n) 0 + ε * a c n) - (if n = k then ε else 0))
        = H c t + ε * piPlus c - ε := by
      rw [hs1.tsum_sub hs2, (posterm_summable hc ht0 hts hTpos.le).tsum_add
        ((a_summable hc).mul_left ε), tsum_mul_left, tsum_ite_eq]
      rfl
    have := piPlus_add_piMinus hc
    have hεpp : ε * piPlus c + ε * piMinus c = ε := by rw [← mul_add, this, mul_one]
    unfold H at hsum ⊢
    rw [heq] at hsum
    unfold H at hsum
    linarith
  -- D strictly decreases: contradiction
  have hDlt : D c u < D c t := by
    unfold D
    rw [hmu, div_lt_div_iff₀ (by linarith) h1T]
    have hH0 := H_nonneg (c := c) t
    calc H c u * (1 + T) ≤ (H c t - ε * piMinus c) * (1 + T) :=
          mul_le_mul_of_nonneg_right hHu h1T.le
      _ < H c t * (1 + (T - ε)) := by nlinarith
  have := hmin u hfeas
  rw [lemma_4_4_item1_proof hc ht0 hts, lemma_4_4_item1_proof hc hu0 hus] at this
  linarith

theorem prop_6_1_proof {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    {t : ℕ → ℝ} (hopt : IsOptimal c Tmax M t) :
    (∀ k, 1 ≤ k → mass t * a c k < t k → t k ≤ d c k) ∧
    (∀ k, 1 ≤ k → d c k < mass t * a c k → d c k < t k ∧ t k ≤ mass t * a c k) ∧
    (∀ k, 1 ≤ k → mass t * a c k ≤ d c k → t k ≤ d c k) ∧
    (∀ k, 1 ≤ k → (d c k < t k ↔ k ∈ overSet c t)) ∧
    Summable (fun k => max (t (k + 1) - d c (k + 1)) 0) ∧
    Summable (fun k => max (mass t * a c (k + 1) - d c (k + 1)) 0) ∧
    rExcess c t ≤ ∑' k, max (mass t * a c (k + 1) - d c (k + 1)) 0 := by
  have hi := fun k (hk : 1 ≤ k) (h : mass t * a c k < t k) => opt_active_le_d hc hM hT hopt hk h
  have hii : ∀ k, 1 ≤ k → d c k < mass t * a c k → d c k < t k ∧ t k ≤ mass t * a c k := by
    intro k hk h
    have h1 : d c k < t k := by
      by_contra hcon
      push Not at hcon
      have := thm_5_8_proof hc hM hT hopt k hk (by linarith)
      linarith
    refine ⟨h1, ?_⟩
    by_contra hcon
    push Not at hcon
    have := hi k hk hcon
    linarith
  have hiii : ∀ k, 1 ≤ k → mass t * a c k ≤ d c k → t k ≤ d c k := by
    intro k hk h
    by_cases ha : mass t * a c k < t k
    · exact hi k hk ha
    · push Not at ha; linarith
  have hiv : ∀ k, 1 ≤ k → (d c k < t k ↔ k ∈ overSet c t) := by
    intro k hk
    constructor
    · intro h
      refine ⟨hk, ?_⟩
      by_contra hcon
      push Not at hcon
      have := hiii k hk hcon
      linarith
    · intro h; exact (hii k h.1 h.2).1
  obtain ⟨ht0, hts, -, hTpos, -, -⟩ := hopt.1
  have hts1 : Summable (fun k => t (k + 1)) := (summable_nat_add_iff 1).mpr hts
  have hsa1 : Summable (fun k => a c (k + 1)) := (summable_nat_add_iff 1).mpr (a_summable hc)
  have hv : Summable (fun k => max (t (k + 1) - d c (k + 1)) 0) :=
    Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
      (fun k => max_le (by linarith [d_nonneg hc (k + 1)]) (ht0 _)) hts1
  have hvi : Summable (fun k => max (mass t * a c (k + 1) - d c (k + 1)) 0) :=
    Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
      (fun k => max_le (by linarith [d_nonneg hc (k + 1)])
        (mul_nonneg hTpos.le (a_nonneg hc _))) (hsa1.mul_left (mass t))
  refine ⟨hi, hii, hiii, hiv, hv, hvi, ?_⟩
  unfold rExcess
  refine hv.tsum_le_tsum (fun k => ?_) hvi
  by_cases h : d c (k + 1) < t (k + 1)
  · have hO := (hiv (k + 1) (by omega)).mp h
    have := (hii (k + 1) hO.1 hO.2).2
    exact max_le_max (by linarith) le_rfl
  · push Not at h
    rw [max_eq_right (by linarith)]; exact le_max_right _ _

/-! ### Prop 6.3 -/

/-- `Σ_k (t_k − d'_k)_+ = r` when `t_0 = 0`. -/
lemma rExcess_eq {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hs : Summable t)
    (h0 : t 0 = 0) :
    Summable (fun k => max (t k - dd c k) 0) ∧
      ∑' k, max (t k - dd c k) 0 = rExcess c t := by
  have hsm : Summable (fun k => max (t k - dd c k) 0) :=
    Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
      (fun k => max_le (by linarith [dd_nonneg hc k]) (ht k)) hs
  refine ⟨hsm, ?_⟩
  rw [hsm.tsum_eq_zero_add]
  simp [dd, h0, rExcess]

lemma rExcess_nonneg (c : ℝ) (t : ℕ → ℝ) : 0 ≤ rExcess c t :=
  tsum_nonneg (fun _ => le_max_right _ _)

lemma rExcess_le_mass {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k)
    (hs : Summable t) (h0 : t 0 = 0) : rExcess c t ≤ mass t := by
  obtain ⟨hsm, heq⟩ := rExcess_eq hc ht hs h0
  rw [← heq]
  exact hsm.tsum_le_tsum (fun k => max_le (by linarith [dd_nonneg hc k]) (ht k)) hs

theorem prop_6_3_proof {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    {t : ℕ → ℝ} (hopt : IsOptimal c Tmax M t) :
    0 < 1 + mass t - rExcess c t ∧
    0 < betaPC c Tmax M - alphaMix c Tmax M ∧
    betaPC c Tmax M - alphaMix c Tmax M ≤
      rExcess c t * (piPlus c + alphaMix c Tmax M) / (1 + mass t - rExcess c t) := by
  have hα := alphaMix_eq_of_optimal hopt
  obtain ⟨⟨ht0, hts, ht1, hTpos, hTmax, hE⟩, hmin⟩ := hopt
  set T := mass t with hTdef
  set r := rExcess c t with hr
  have hrT := rExcess_le_mass hc ht0 hts ht1
  have hr0 := rExcess_nonneg c t
  have hq : 0 < 1 + T - r := by linarith
  refine ⟨hq, by linarith [thm_5_4_proof hc hM hT], ?_⟩
  -- t' = min(t, d')
  obtain ⟨hsm, hreq⟩ := rExcess_eq hc ht0 hts ht1
  set t' : ℕ → ℝ := fun k => min (t k) (dd c k) with ht'
  have ht'0 : ∀ k, 0 ≤ t' k := fun k => le_min (ht0 k) (dd_nonneg hc k)
  have ht'eq : ∀ k, t' k = t k - max (t k - dd c k) 0 := by
    intro k; simp only [ht']
    rcases le_total (t k) (dd c k) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  have ht's : Summable t' := by
    have := hts.sub hsm; exact this.congr (fun k => (ht'eq k).symm)
  have hmass' : mass t' = T - r := by
    show ∑' k, t' k = T - r
    rw [tsum_congr ht'eq, hts.tsum_sub hsm, hreq]; rfl
  have hE' : energy c t' ≤ energy c t := by
    unfold energy
    refine ENNReal.tsum_le_tsum (fun n => ENNReal.ofReal_le_ofReal ?_)
    show hfun c n (t' n) ≤ hfun c n (t n)
    simp only [ht']
    rcases le_total (t n) (dd c n) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]
      by_cases hn : n = 0
      · subst hn; simp [dd, ht1]
      · simp only [dd, hn, if_false]; rw [hfun_d]; exact sq_nonneg _
  have hfin' : energy c t' < ⊤ := lt_of_le_of_lt (hE'.trans hE) ENNReal.ofReal_lt_top
  have hpc : FeasiblePC c Tmax M t' := by
    refine ⟨⟨ht'0, ht's, ?_, mass_pos_of_energy_lt_top hc ht'0 ht's hfin', ?_, hE'.trans hE⟩, ?_⟩
    · simp [ht', ht1, dd]
    · rw [hmass']; linarith
    · intro k hk
      have hk0 : k ≠ 0 := by omega
      show min (t k) (dd c k) ≤ d c k
      simp only [dd, hk0, if_false]
      exact min_le_right _ _
  have hβ : betaPC c Tmax M ≤ D c t' := by
    have := betaPC_le hpc; rwa [lemma_4_4_item1_proof hc ht'0 ht's] at this
  -- H(t') ≤ H(t) + r π_+
  have hH' : H c t' ≤ H c t + r * piPlus c := by
    unfold H
    rw [hmass']
    have hs1 := posterm_summable hc ht0 hts hTpos.le
    have hs2 : Summable (fun n => max (t n - T * a c n) 0 + r * a c n) :=
      hs1.add ((a_summable hc).mul_left r)
    have hle : ∀ n, max (t' n - (T - r) * a c n) 0 ≤ max (t n - T * a c n) 0 + r * a c n := by
      intro n
      have h1 : t' n ≤ t n := min_le_left _ _
      have h2 := max_add_le_max_add (x := t n - T * a c n) (mul_nonneg hr0 (a_nonneg hc n))
      calc max (t' n - (T - r) * a c n) 0 ≤ max (t n - T * a c n + r * a c n) 0 :=
            max_le_max (by linarith) le_rfl
        _ ≤ _ := h2
    calc ∑' n, max (t' n - (T - r) * a c n) 0
        ≤ ∑' n, (max (t n - T * a c n) 0 + r * a c n) :=
          (posterm_summable hc ht'0 ht's (by linarith)).tsum_le_tsum hle hs2
      _ = ∑' n, max (t n - T * a c n) 0 + r * piPlus c := by
          rw [hs1.tsum_add ((a_summable hc).mul_left r), tsum_mul_left]; rfl
  -- conclude
  have hDt : alphaMix c Tmax M = H c t / (1 + T) := by
    rw [hα, lemma_4_4_item1_proof hc ht0 hts]; rfl
  set α := alphaMix c Tmax M
  have h1T : 0 < 1 + T := by linarith
  have hHα : H c t = α * (1 + T) := by rw [hDt]; field_simp
  have hD' : D c t' ≤ (H c t + r * piPlus c) / (1 + T - r) := by
    unfold D; rw [hmass']
    rw [show 1 + (T - r) = 1 + T - r by ring]
    exact div_le_div_of_nonneg_right hH' hq.le
  have hfin : (H c t + r * piPlus c) / (1 + T - r) - α
      = r * (piPlus c + α) / (1 + T - r) := by
    rw [hHα]; field_simp; ring
  linarith

/-- Prop 6.3, second display. -/
lemma w_pos {c : ℝ} (hc : ValidC c) (k : ℕ) : 0 < w c k := by
  unfold w; linarith [p_pos k, d_nonneg hc k]

lemma hasDerivAt_hfun_b3 {c : ℝ} (k : ℕ) {y : ℝ} (hy : p k + y ≠ 0) :
    HasDerivAt (hfun c k) (2 * ((y - d c k) / (p k + y)) * (w c k / (p k + y) ^ 2)) y := by
  have h1 : HasDerivAt (fun y => (p k * mP c k + y) / (p k + y)) (w c k / (p k + y) ^ 2) y := by
    have := ((hasDerivAt_id' y).const_add (p k * mP c k)).div
      ((hasDerivAt_id' y).const_add (p k)) hy
    convert this using 1
    rw [p_mul_mP]; unfold w; ring
  have h2 := (hasDerivAt_pow 2 ((p k * mP c k + y) / (p k + y))).comp y h1
  have e : ((fun x : ℝ => x ^ 2) ∘ fun y => (p k * mP c k + y) / (p k + y)) = hfun c k := by
    funext y; rfl
  rw [e] at h2
  convert h2 using 1
  rw [p_mul_mP, show (2:ℕ) - 1 = 1 from rfl, pow_one]
  push_cast
  ring


lemma deriv_hfun_b3 {c : ℝ} (k : ℕ) {y : ℝ} (hy : p k + y ≠ 0) :
    deriv (hfun c k) y = 2 * ((y - d c k) / (p k + y)) * (w c k / (p k + y) ^ 2) :=
  (hasDerivAt_hfun_b3 k hy).deriv

theorem prop_6_3_kappa_proof {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    {t : ℕ → ℝ} (hopt : IsOptimal c Tmax M t) {κ : ℝ} (hκ : 0 < κ)
    (heq : ∀ k, 1 ≤ k → t k < mass t * a c k → deriv (hfun c k) (t k) = κ)
    (hnokink : ∀ k ∈ overSet c t, t k ≠ mass t * a c k)
    (hx : ∀ k ∈ overSet c t, (t k - d c k) / w c k < 1 / 2) :
    rExcess c t ≤ 27 / 16 * κ * ∑' k, (overSet c t).indicator (fun k => w c k ^ 2) k := by
  obtain ⟨-, hii, -, hiv, hv, -, -⟩ := prop_6_1_proof hc hM hT hopt
  have ht0 := hopt.1.1
  set O := overSet c t
  set f : ℕ → ℝ := O.indicator (fun k => w c k ^ 2) with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k => Set.indicator_nonneg (fun _ _ => sq_nonneg _) k
  have hfs : Summable f := by
    refine Summable.of_nonneg_of_le hf0 (fun k => ?_) (p_summable.mul_left 4)
    have hw : w c k ≤ 2 * p k := by unfold w; linarith [d_le_p hc k]
    have hw0 := w_pos hc k
    have hp1 : p k ≤ 1 := by unfold p; exact pow_le_one₀ (by norm_num) (by norm_num)
    calc f k ≤ w c k ^ 2 := Set.indicator_le_self' (fun _ _ => sq_nonneg _) k
      _ ≤ (2 * p k) ^ 2 := pow_le_pow_left₀ hw0.le hw 2
      _ ≤ 4 * p k := by nlinarith [p_pos k]
  have hf00 : f 0 = 0 := by
    simp only [hf]; exact Set.indicator_of_notMem (fun h => by have := h.1; omega) _
  have hshift : ∑' k, f k = ∑' k, f (k + 1) := by
    rw [hfs.tsum_eq_zero_add, hf00, zero_add]
  rw [hshift, ← tsum_mul_left]
  unfold rExcess
  refine hv.tsum_le_tsum (fun k => ?_) (((summable_nat_add_iff 1).mpr hfs).mul_left _)
  by_cases hO : k + 1 ∈ O
  · have hk1 : 1 ≤ k + 1 := by omega
    have ⟨hdt, htT⟩ := hii (k + 1) hO.1 hO.2
    have hlt : t (k + 1) < mass t * a c (k + 1) := lt_of_le_of_ne htT (hnokink _ hO)
    have hd := heq (k + 1) hk1 hlt
    have hpt : 0 < p (k + 1) + t (k + 1) := by linarith [p_pos (k + 1), ht0 (k + 1)]
    rw [deriv_hfun_b3 (k + 1) hpt.ne'] at hd
    have hw0 := w_pos hc (k + 1)
    have hxk := hx _ hO
    rw [div_lt_iff₀ hw0] at hxk
    have hfk : f (k + 1) = w c (k + 1) ^ 2 := Set.indicator_of_mem hO _
    rw [hfk, max_eq_left (by linarith)]
    -- t − d = κ (p+t)³ / (2 w)
    set y := t (k + 1)
    set P := p (k + 1) + y
    set W := w c (k + 1)
    have hPW : P = W + (y - d c (k + 1)) := by simp only [P, W, w]; ring
    have hkey : y - d c (k + 1) = κ * P ^ 3 / (2 * W) := by
      rw [← hd]; field_simp
    have hP : P ≤ 3 / 2 * W := by linarith
    have hP3 : P ^ 3 ≤ (3 / 2 * W) ^ 3 := pow_le_pow_left₀ hpt.le hP 3
    rw [hkey, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hP3 hκ.le]
  · have hk1 : 1 ≤ k + 1 := by omega
    have : ¬ d c (k + 1) < t (k + 1) := fun h => hO ((hiv _ hk1).mp h)
    push Not at this
    rw [max_eq_right (by linarith)]
    exact mul_nonneg (by positivity) (hf0 _)

/-! ### Thm 6.4 -/

lemma mass_le_Tbar {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    {t : ℕ → ℝ} (hopt : IsOptimal c Tmax M t) : mass t ≤ Tbar c := by
  have hαDd := D_opt_le_Dd hc hM hT hopt
  obtain ⟨⟨ht0, hts, -, hTpos, -, -⟩, -⟩ := hopt
  have hH := H_ge_mass_piMinus hc ht0 hts
  have hpm := piMinus_ge hc
  have hDq := Dd_lt_quarter hc
  unfold D at hαDd
  rw [div_le_iff₀ (by linarith)] at hαDd
  unfold Tbar
  rw [le_div_iff₀ (by linarith)]
  nlinarith

lemma u_nonneg {c : ℝ} (hc : ValidC c) (k : ℕ) : 0 ≤ u c k := by
  unfold u; linarith [(mP_bounds hc k).2]

lemma u_pos {c : ℝ} (hc : ValidC c) {k : ℕ} (hk : 1 ≤ k) : 0 < u c k := by
  unfold u; linarith [mP_neg hc hk]

lemma Phi_term_le {c τ : ℝ} (hc : ValidC c) (hτ : 0 < τ) (k : ℕ) :
    max ((1 - u c (k + 1)) / 2 - u c (k + 1) / τ) 0 ≤ 1 / 2 := by
  have := u_nonneg hc (k + 1)
  have : 0 ≤ u c (k + 1) / τ := div_nonneg this hτ.le
  exact max_le (by linarith) (by norm_num)

lemma Phi_summable {c τ : ℝ} (hc : ValidC c) (hτ : 0 < τ) :
    Summable (fun k => p (k + 1) * max ((1 - u c (k + 1)) / 2 - u c (k + 1) / τ) 0) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (p_pos _).le (le_max_right _ _))
    (fun k => by
      have := Phi_term_le hc hτ k
      have hp := p_pos (k + 1)
      calc p (k + 1) * max ((1 - u c (k + 1)) / 2 - u c (k + 1) / τ) 0 ≤ p (k + 1) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) hp.le
        _ = p (k + 1) := mul_one _)
    ((summable_nat_add_iff 1).mpr p_summable)

lemma Phi_nonneg {c τ : ℝ} : 0 ≤ Phi c τ := by
  unfold Phi
  exact tsum_nonneg (fun k => mul_nonneg (p_pos _).le (le_max_right _ _))

lemma Phi_mono {c τ τ' : ℝ} (hc : ValidC c) (hτ : 0 < τ) (hle : τ ≤ τ') :
    Phi c τ ≤ Phi c τ' := by
  unfold Phi
  refine (Phi_summable hc hτ).tsum_le_tsum (fun k => ?_) (Phi_summable hc (by linarith))
  refine mul_le_mul_of_nonneg_left (max_le_max ?_ le_rfl) (p_pos _).le
  have := div_le_div_of_nonneg_left (u_nonneg hc (k + 1)) hτ hle
  linarith

lemma excess_cap_eq {c T : ℝ} (hc : ValidC c) (hT : 0 < T) :
    ∑' k, max (T * a c (k + 1) - d c (k + 1)) 0 = T * Phi c T := by
  unfold Phi
  rw [← tsum_mul_left]
  refine tsum_congr (fun k => ?_)
  have hp := p_pos (k + 1)
  have e : T * a c (k + 1) - d c (k + 1)
      = (T * p (k + 1)) * ((1 - u c (k + 1)) / 2 - u c (k + 1) / T) := by
    unfold a d u; field_simp; ring
  rw [e, ← mul_assoc, mul_max_of_nonneg _ _ (by positivity), mul_zero]

lemma two_Phi_le_nu {c τ : ℝ} (hc : ValidC c) (hτ : 0 < τ) : 2 * Phi c τ ≤ nu c τ := by
  unfold Phi nu
  rw [← tsum_mul_left]
  have hsν : Summable (fun k => {j : ℕ | u c (j + 1) < τ / (2 + τ)}.indicator
      (fun j => p (j + 1)) k) :=
    Summable.of_nonneg_of_le
      (fun k => Set.indicator_nonneg (fun j _ => (p_pos (j + 1)).le) k)
      (fun k => by
        simp only [Set.indicator_apply]; split_ifs
        · exact le_rfl
        · exact (p_pos _).le)
      ((summable_nat_add_iff 1).mpr p_summable)
  refine ((Phi_summable hc hτ).mul_left 2).tsum_le_tsum (fun k => ?_) hsν
  have hp := p_pos (k + 1)
  simp only [Set.indicator_apply, Set.mem_setOf_eq]
  split_ifs with h
  · have := Phi_term_le hc hτ k
    nlinarith
  · push Not at h
    have hu := u_nonneg hc (k + 1)
    have h2 : τ ≤ u c (k + 1) * (2 + τ) := by rwa [div_le_iff₀ (by linarith)] at h
    have : (1 - u c (k + 1)) / 2 - u c (k + 1) / τ ≤ 0 := by
      rw [div_sub_div _ _ (by norm_num) hτ.ne', div_nonpos_iff]
      right; constructor
      · nlinarith
      · positivity
    rw [max_eq_right this]; simp

theorem thm_6_4_proof {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    {t : ℕ → ℝ} (hopt : IsOptimal c Tmax M t) :
    0 < mass t ∧ mass t ≤ Tbar c ∧
    0 < (betaPC c Tmax M - alphaMix c Tmax M) / alphaMix c Tmax M ∧
    (betaPC c Tmax M - alphaMix c Tmax M) / alphaMix c Tmax M ≤
      (1 + mass t) * Phi c (mass t) ∧
    (1 + mass t) * Phi c (mass t) ≤ (1 + Tbar c) * Phi c (Tbar c) ∧
    (1 + Tbar c) * Phi c (Tbar c) ≤ (1 + Tbar c) / 2 * nu c (Tbar c) := by
  have hTb := mass_le_Tbar hc hM hT hopt
  have hαDd := D_opt_le_Dd hc hM hT hopt
  obtain ⟨hq, hgap, hbound⟩ := prop_6_3_proof hc hM hT hopt
  obtain ⟨-, -, -, -, -, -, hrcap⟩ := prop_6_1_proof hc hM hT hopt
  have hα := alphaMix_eq_of_optimal hopt
  obtain ⟨⟨ht0, hts, ht1, hTpos, -, -⟩, -⟩ := hopt
  set T := mass t
  set α := alphaMix c Tmax M
  set β := betaPC c Tmax M
  have hH := H_ge_mass_piMinus hc ht0 hts
  have hpm := piMinus_ge hc
  have hαD : α = H c t / (1 + T) := by rw [hα, lemma_4_4_item1_proof hc ht0 hts]; rfl
  have h1T : 0 < 1 + T := by linarith
  have hαT : T * piMinus c ≤ α * (1 + T) := by rw [hαD]; field_simp; linarith
  have hα0 : 0 < α := by
    have : 0 < T * piMinus c := by positivity
    nlinarith
  have hTbar0 : 0 < Tbar c := lt_of_lt_of_le hTpos hTb
  refine ⟨hTpos, hTb, div_pos hgap hα0, ?_, ?_, ?_⟩
  · -- (β − α)/α ≤ (1+T) Φ(T)
    set r := rExcess c t
    have hr0 := rExcess_nonneg c t
    have hrT := rExcess_le_mass hc ht0 hts ht1
    have hrΦ : r ≤ T * Phi c T := by rw [← excess_cap_eq hc hTpos]; exact hrcap
    have hΦ0 : 0 ≤ Phi c T := Phi_nonneg
    have hpp : 0 ≤ piPlus c := tsum_nonneg (a_nonneg hc)
    have hπα : piPlus c + α ≤ piMinus c := by
      have := piMinus_sub_piPlus hc
      have hDq := Dd_lt_quarter hc
      have : α ≤ Dd c := by rw [hα, lemma_4_4_item1_proof hc ht0 hts]; exact hαDd
      linarith
    have h1 : β - α ≤ r * (piPlus c + α) := by
      refine hbound.trans ?_
      rw [div_le_iff₀ hq]
      have hx : 0 ≤ r * (piPlus c + α) := mul_nonneg hr0 (by linarith)
      have hq1 : 0 ≤ 1 + T - r - 1 := by linarith
      nlinarith [mul_nonneg hx hq1]
    have hgapr : β - α ≤ T * Phi c T * (piPlus c + α) :=
      h1.trans (mul_le_mul_of_nonneg_right hrΦ (by linarith))
    rw [div_le_iff₀ hα0]
    calc β - α ≤ T * Phi c T * (piPlus c + α) := hgapr
      _ ≤ T * Phi c T * piMinus c := mul_le_mul_of_nonneg_left hπα (mul_nonneg hTpos.le hΦ0)
      _ = Phi c T * (T * piMinus c) := by ring
      _ ≤ Phi c T * (α * (1 + T)) := mul_le_mul_of_nonneg_left hαT hΦ0
      _ = (1 + T) * Phi c T * α := by ring
  · exact mul_le_mul (by linarith) (Phi_mono hc hTpos hTb) Phi_nonneg (by linarith)
  · have := two_Phi_le_nu hc hTbar0
    have h1 : 0 ≤ 1 + Tbar c := by linarith
    nlinarith

/-! ### Thm 6.5 -/

/-- Modifying a summable sequence on a finite set. -/
lemma tsum_finset_modify {f g : ℕ → ℝ} (s : Finset ℕ) (hf : Summable f)
    (hg : ∀ k ∉ s, g k = f k) :
    Summable g ∧ ∑' k, g k = ∑' k, f k + ∑ k ∈ s, (g k - f k) := by
  have hd : ∀ k ∉ s, g k - f k = 0 := fun k hk => by rw [hg k hk, sub_self]
  have hsd : Summable (fun k => g k - f k) := summable_of_ne_finset_zero hd
  have hgs : Summable g := by simpa using hsd.add hf
  refine ⟨hgs, ?_⟩
  have h1 : ∑' k, (g k - f k) = ∑ k ∈ s, (g k - f k) := tsum_eq_sum hd
  have h2 : ∑' k, (g k - f k) = ∑' k, g k - ∑' k, f k := hgs.tsum_sub hf
  linarith

theorem thm_6_5_proof {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    {tpc : ℕ → ℝ} (hpc : IsOptimalPC c Tmax M tpc) (hTlt : mass tpc < Tmax)
    {I : Finset ℕ} (hI : ∀ k ∈ I, 1 ≤ k ∧ tpc k = d c k ∧ d c k < mass tpc * a c k)
    {j : ℕ} (hj1 : 1 ≤ j) (hjA : mass tpc * a c j < tpc j) (hjd : tpc j < d c j)
    {θ δ : ℝ} (hθ : 0 ≤ θ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ d c j - tpc j)
    (hδ : let e := ∑ k ∈ I, hfun c k (d c k + θ * w c k ^ 2) -
                    (M ^ 2 - (energy c tpc).toReal)
          (0 < e → hfun c j (tpc j) - hfun c j (tpc j + δ) = e) ∧ (e ≤ 0 → δ = 0))
    (hmass : mass tpc + θ * (∑ k ∈ I, w c k ^ 2) + δ ≤ Tmax)
    (hIin : let t' := fun k => tpc k + (if k ∈ I then θ * w c k ^ 2 else 0) +
                                 (if k = j then δ else 0)
            ∀ k ∈ I, t' k < mass t' * a c k)
    (hAin : let t' := fun k => tpc k + (if k ∈ I then θ * w c k ^ 2 else 0) +
                                 (if k = j then δ else 0)
            (∀ k, mass tpc * a c k < tpc k → mass t' * a c k < t' k) ∧
            (∀ k, k ∉ I → tpc k ≤ mass tpc * a c k → t' k ≤ mass t' * a c k)) :
    let W := ∑ k ∈ I, w c k ^ 2
    let aA := ∑' k, {k | mass tpc * a c k < tpc k}.indicator (a c) k
    let β := betaPC c Tmax M
    (θ * W * (aA + β) - δ * (1 - aA - β)) / (1 + mass tpc + θ * W + δ) ≤
      β - alphaMix c Tmax M := by
  intro W aA β
  have hβ := betaPC_eq_of_optimal hpc
  obtain ⟨⟨⟨ht0, hts, ht1, hTpos, hTmax, hE⟩, htd⟩, -⟩ := hpc
  set T := mass tpc with hTdef
  set t' : ℕ → ℝ := fun k => tpc k + (if k ∈ I then θ * w c k ^ 2 else 0) +
    (if k = j then δ else 0) with ht'
  have hIin' : ∀ k ∈ I, t' k < mass t' * a c k := hIin
  have hA1 : ∀ k, T * a c k < tpc k → mass t' * a c k < t' k := hAin.1
  have hA2 : ∀ k, k ∉ I → tpc k ≤ T * a c k → t' k ≤ mass t' * a c k := hAin.2
  have hjI : j ∉ I := fun h => by have := (hI j h).2.1; linarith
  have h0I : (0 : ℕ) ∉ I := fun h => by have := (hI 0 h).1; omega
  have hj0 : j ≠ 0 := by omega
  have hmod : ∀ k ∉ insert j I, t' k = tpc k := by
    intro k hk
    rw [Finset.mem_insert, not_or] at hk
    simp only [ht', hk.1, hk.2, if_false]; ring
  have ht'I : ∀ k ∈ I, t' k = d c k + θ * w c k ^ 2 := by
    intro k hk
    have hkj : k ≠ j := fun h => hjI (h ▸ hk)
    simp only [ht', hk, hkj, if_true, if_false, (hI k hk).2.1]; ring
  have ht'j : t' j = tpc j + δ := by simp only [ht', hjI, if_true, if_false]; ring
  -- mass
  obtain ⟨hs', hm'⟩ := tsum_finset_modify (insert j I) hts hmod
  have hW0 : 0 ≤ W := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hmass' : mass t' = T + θ * W + δ := by
    show ∑' k, t' k = T + θ * W + δ
    rw [hm', Finset.sum_insert hjI, ht'j]
    have : ∑ k ∈ I, (t' k - tpc k) = θ * W := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [ht'I k hk, (hI k hk).2.1]; ring
    rw [this]
    have hT' : ∑' k, tpc k = T := rfl
    rw [hT']; ring

  -- energy
  have hfin : energy c tpc < ⊤ := lt_of_le_of_lt hE ENNReal.ofReal_lt_top
  obtain ⟨hsq, hEt⟩ := energy_real hfin
  set E := ∑' k, mQ c tpc k ^ 2 with hEdef
  have hE0 : 0 ≤ E := tsum_nonneg (fun _ => sq_nonneg _)
  have hEreal : (energy c tpc).toReal = E := by rw [hEt, ENNReal.toReal_ofReal hE0]
  have hEM : E ≤ M ^ 2 := by
    rw [hEt] at hE; exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg M)).mp hE
  obtain ⟨hsq', hE'⟩ := tsum_finset_modify (f := fun k => mQ c tpc k ^ 2)
    (g := fun k => mQ c t' k ^ 2) (insert j I) hsq
    (fun k hk => by simp only [mQ, hmod k hk])
  have hE'eq : ∑' k, mQ c t' k ^ 2 = E + ∑ k ∈ I, hfun c k (d c k + θ * w c k ^ 2)
      - (hfun c j (tpc j) - hfun c j (tpc j + δ)) := by
    rw [hE', Finset.sum_insert hjI]
    have e1 : mQ c t' j ^ 2 - mQ c tpc j ^ 2 = hfun c j (tpc j + δ) - hfun c j (tpc j) := by
      show hfun c j (t' j) - hfun c j (tpc j) = _
      rw [ht'j]
    have e2 : ∑ k ∈ I, (mQ c t' k ^ 2 - mQ c tpc k ^ 2)
        = ∑ k ∈ I, hfun c k (d c k + θ * w c k ^ 2) := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      show hfun c k (t' k) - hfun c k (tpc k) = _
      rw [ht'I k hk, (hI k hk).2.1, hfun_d]; ring
    rw [e1, e2]; ring
  have hE'le : ∑' k, mQ c t' k ^ 2 ≤ M ^ 2 := by
    rw [hE'eq]
    obtain ⟨hpos, hnpos⟩ := hδ
    rw [hEreal] at hpos hnpos
    by_cases he : 0 < ∑ k ∈ I, hfun c k (d c k + θ * w c k ^ 2) - (M ^ 2 - E)
    · rw [hpos he]; linarith
    · push Not at he
      rw [hnpos he, add_zero, sub_self]; linarith
  -- feasibility
  have ht'0 : ∀ k, 0 ≤ t' k := by
    intro k
    simp only [ht']
    have h1 : 0 ≤ (if k ∈ I then θ * w c k ^ 2 else 0) := by
      split_ifs
      · exact mul_nonneg hθ (sq_nonneg _)
      · exact le_rfl
    have h2 : 0 ≤ (if k = j then δ else 0) := by split_ifs <;> linarith
    linarith [ht0 k]
  have hfeas : Feasible c Tmax M t' := by
    refine ⟨ht'0, hs', ?_, ?_, ?_, ?_⟩
    · rw [hmod 0 (by simp [Finset.mem_insert, h0I, Ne.symm hj0])]; exact ht1
    · rw [hmass']; have := mul_nonneg hθ hW0; linarith
    · rw [hmass']; exact hmass
    · rw [energy_eq_ofReal hsq']; exact ENNReal.ofReal_le_ofReal hE'le
  have hαle : alphaMix c Tmax M ≤ D c t' := by
    have := alphaMix_le hfeas; rwa [lemma_4_4_item1_proof hc ht'0 hs'] at this
  -- H(t') = H(tpc) − τ a_A + δ
  set τ := θ * W + δ with hτ
  set A : Set ℕ := {k | T * a c k < tpc k} with hA
  have hjA' : j ∈ A := hjA
  have hsA : Summable (fun k => A.indicator (a c) k) :=
    Summable.of_nonneg_of_le (fun k => Set.indicator_nonneg (fun k _ => a_nonneg hc k) k)
      (fun k => Set.indicator_le_self' (fun k _ => a_nonneg hc k) k) (a_summable hc)
  have hsj : Summable (fun k => if k = j then δ else 0) :=
    summable_of_ne_finset_zero (s := {j}) (fun n hn => by
      simp only [Finset.mem_singleton] at hn; simp [hn])
  have hs1 := posterm_summable hc ht0 hts hTpos.le
  have hterm : ∀ k, max (t' k - mass t' * a c k) 0 =
      max (tpc k - T * a c k) 0 - τ * A.indicator (a c) k + (if k = j then δ else 0) := by
    intro k
    by_cases hkA : k ∈ A
    · have hkA' : T * a c k < tpc k := hkA
      have hkI : k ∉ I := fun h => by have := (hI k h).2; linarith
      have hlt := hA1 k hkA'
      rw [hmass'] at hlt ⊢
      rw [max_eq_left (by linarith), max_eq_left (by linarith), Set.indicator_of_mem hkA]
      simp only [ht', hkI, if_false]
      ring
    · have hkA' : tpc k ≤ T * a c k := by
        have : ¬ T * a c k < tpc k := hkA
        linarith
      have hkj : k ≠ j := fun h => hkA (h ▸ hjA')
      rw [Set.indicator_of_notMem hkA, if_neg hkj,
        max_eq_right (by linarith : tpc k - T * a c k ≤ 0)]
      by_cases hkI : k ∈ I
      · have := hIin' k hkI
        rw [max_eq_right (by linarith)]; ring
      · have := hA2 k hkI hkA'
        rw [max_eq_right (by linarith)]; ring
  have hH' : H c t' = H c tpc - τ * aA + δ := by
    unfold H
    rw [tsum_congr hterm, (hs1.sub (hsA.mul_left τ)).tsum_add hsj,
      hs1.tsum_sub (hsA.mul_left τ), tsum_mul_left, tsum_ite_eq]
  -- conclusion
  have hβD : β = H c tpc / (1 + T) := by
    show betaPC c Tmax M = _
    rw [hβ, lemma_4_4_item1_proof hc ht0 hts]; rfl
  have h1T : 0 < 1 + T := by linarith
  have hden : 0 < 1 + T + θ * W + δ := by have := mul_nonneg hθ hW0; linarith
  have hHβ : H c tpc = β * (1 + T) := by rw [hβD]; field_simp
  have hDt' : D c t' = (H c tpc - τ * aA + δ) / (1 + T + θ * W + δ) := by
    unfold D; rw [hH', hmass']; ring_nf
  have key : (θ * W * (aA + β) - δ * (1 - aA - β)) / (1 + T + θ * W + δ) = β - D c t' := by
    rw [hDt', hHβ]
    field_simp
    ring
  rw [key]; linarith

end Picard
