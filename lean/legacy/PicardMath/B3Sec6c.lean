/-
  PicardMath/B3Sec6c.lean — proof of Proposition 6.2 (the minimal-mass program: existence,
  uniqueness, strict under-cancellation and the Lagrange condition). Statements copied
  verbatim from StatementsB3.lean (as `<name>_proof`). Follows paper_body.md L1530–1532,
  with the Lagrange condition obtained by an elementary exchange argument (moving mass
  between two modes at constant total mass) instead of a Lagrange-multiplier theorem.
-/
import PicardMath.B3Sec6b

open scoped BigOperators ENNReal Topology
open Filter Set

noncomputable section

namespace Picard

/-- Lowering one coordinate when there is energy slack strictly lowers the mass. -/
lemma slack_lower {c M : ℝ} {s : ℕ → ℝ} (hs : MassFeasible c M s)
    (hsum : Summable (fun k => mQ c s k ^ 2)) (hE : ∑' k, mQ c s k ^ 2 < M ^ 2)
    {k : ℕ} (hk : 0 < s k) :
    ∃ s', MassFeasible c M s' ∧ mass s' < mass s := by
  obtain ⟨hs0, hss, hs1, -⟩ := hs
  have hk0 : k ≠ 0 := by rintro rfl; rw [hs1] at hk; exact lt_irrefl _ hk
  set gap := M ^ 2 - ∑' k, mQ c s k ^ 2 with hgapdef
  have hgap : 0 < gap := by rw [hgapdef]; linarith
  obtain ⟨δ, hδ, hδh⟩ := Metric.continuousAt_iff.mp (continuousAt_hfun c k (hs0 k)) gap hgap
  set ε := min (δ / 2) (s k / 2) with hεdef
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε2 : ε < s k := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨u, huk, hun⟩ : ∃ u : ℕ → ℝ, u k = s k - ε ∧ ∀ n, n ≠ k → u n = s n :=
    ⟨Function.update s k (s k - ε), by simp, fun n hn => by simp [hn]⟩
  obtain ⟨hus, hum⟩ := tsum_one_point (g := u) hss hun
  obtain ⟨husq, huE⟩ := tsum_one_point (i := k) (f := fun n => mQ c s n ^ 2)
    (g := fun n => mQ c u n ^ 2) hsum (fun n hn => by simp only [mQ, hun n hn])
  have hclose : |hfun c k (s k - ε) - hfun c k (s k)| < gap := by
    have := hδh (x := s k - ε) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rwa [Real.dist_eq] at this
  refine ⟨u, ⟨fun n => ?_, hus, ?_, ?_⟩, ?_⟩
  · by_cases h : n = k
    · subst h; rw [huk]; linarith
    · rw [hun n h]; exact hs0 n
  · rw [hun 0 (Ne.symm hk0)]; exact hs1
  · rw [energy_eq_ofReal husq]; apply ENNReal.ofReal_le_ofReal
    rw [huE]
    have e1 : mQ c u k ^ 2 = hfun c k (s k - ε) := by
      show hfun c k (u k) = _; rw [huk]
    have e2 : mQ c s k ^ 2 = hfun c k (s k) := rfl
    rw [e1, e2]
    have := (abs_lt.mp hclose).2
    linarith
  · show ∑' n, u n < ∑' n, s n
    rw [hum, huk]; linarith

/-- Truncation at exact cancellation `min(s, d')`. -/
lemma min_dd_props {c M : ℝ} (hc : ValidC c) {s : ℕ → ℝ} (hs : MassFeasible c M s) :
    MassFeasible c M (fun n => min (s n) (dd c n)) ∧
    (∀ k, min (s k) (dd c k) ≤ dd c k) ∧
    Summable (fun n => max (s n - dd c n) 0) ∧
    mass (fun n => min (s n) (dd c n)) = mass s - ∑' n, max (s n - dd c n) 0 := by
  obtain ⟨hs0, hss, hs1, hE⟩ := hs
  have hsm : Summable (fun k => max (s k - dd c k) 0) :=
    Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
      (fun k => max_le (by linarith [dd_nonneg hc k]) (hs0 k)) hss
  have heq : ∀ k, min (s k) (dd c k) = s k - max (s k - dd c k) 0 := by
    intro k
    rcases le_total (s k) (dd c k) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  have hs's : Summable (fun n => min (s n) (dd c n)) :=
    (hss.sub hsm).congr (fun k => (heq k).symm)
  have hE' : energy c (fun n => min (s n) (dd c n)) ≤ energy c s := by
    unfold energy
    refine ENNReal.tsum_le_tsum (fun n => ENNReal.ofReal_le_ofReal ?_)
    show hfun c n (min (s n) (dd c n)) ≤ hfun c n (s n)
    rcases le_total (s n) (dd c n) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]
      by_cases hn : n = 0
      · subst hn; simp [dd, hs1]
      · simp only [dd, hn, if_false]; rw [hfun_d]; exact sq_nonneg _
  refine ⟨⟨fun k => le_min (hs0 k) (dd_nonneg hc k), hs's, ?_, hE'.trans hE⟩,
    fun k => min_le_right _ _, hsm, ?_⟩
  · simp [hs1, dd]
  · show ∑' k, min (s k) (dd c k) = ∑' k, s k - _
    rw [tsum_congr heq, hss.tsum_sub hsm]

lemma massmin_exists {c M : ℝ} (hc : ValidC c) (hM : 1 ≤ M) :
    ∃ tm, MassFeasible c M tm ∧ ∀ s, MassFeasible c M s → mass tm ≤ mass s := by
  set F : Set (ℕ → ℝ) := Kbox c ∩ {t | energy c (clamp c t) ≤ ENNReal.ofReal (M ^ 2)} with hF
  have hFc : IsCompact F :=
    (isCompact_Kbox c).inter_right ((lsc_energy_clamp hc).isClosed_preimage _)
  have toF : ∀ s, MassFeasible c M s → (∀ k, s k ≤ dd c k) → s ∈ F := by
    rintro s ⟨hs0, _, _, hsE⟩ hle
    have hK : s ∈ Kbox c := fun k _ => ⟨hs0 k, hle k⟩
    refine ⟨hK, ?_⟩
    show energy c (clamp c s) ≤ _
    rw [clamp_eq_of_mem hK]; exact hsE
  have ofF : ∀ s ∈ F, MassFeasible c M s := by
    rintro s ⟨hK, hsE⟩
    have hsE' : energy c s ≤ ENNReal.ofReal (M ^ 2) := by
      have : energy c (clamp c s) ≤ _ := hsE
      rwa [clamp_eq_of_mem hK] at this
    have h0 : ∀ k, 0 ≤ s k := fun k => (hK k (mem_univ k)).1
    have hle : ∀ k, s k ≤ dd c k := fun k => (hK k (mem_univ k)).2
    exact ⟨h0, Summable.of_nonneg_of_le h0 hle (dd_summable hc),
      le_antisymm (by simpa [dd] using hle 0) (h0 0), hsE'⟩
  have hddF : dd c ∈ F := by
    refine toF _ ⟨dd_nonneg hc, dd_summable hc, by simp [dd], ?_⟩ (fun _ => le_rfl)
    rw [energy_dd, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have hcont : ContinuousOn mass F := by
    refine (continuous_mass_clamp hc).continuousOn.congr (fun s hs => ?_)
    simp only [clamp_eq_of_mem hs.1]
  obtain ⟨x, hxF, hxmin⟩ := hFc.exists_isMinOn ⟨_, hddF⟩ hcont
  refine ⟨x, ofF x hxF, fun s hs => ?_⟩
  obtain ⟨hs'F, hs'le, hsm, hm⟩ := min_dd_props hc hs
  have h1 : mass x ≤ mass (fun n => min (s n) (dd c n)) := hxmin (toF _ hs'F hs'le)
  have h2 : 0 ≤ ∑' n, max (s n - dd c n) 0 := tsum_nonneg (fun _ => le_max_right _ _)
  linarith

/-- A mass minimizer lies below exact cancellation. -/
lemma massmin_le_dd {c M : ℝ} (hc : ValidC c) {tm : ℕ → ℝ}
    (hmin : MassFeasible c M tm ∧ ∀ s, MassFeasible c M s → mass tm ≤ mass s) :
    ∀ k, tm k ≤ dd c k := by
  intro k
  by_contra h
  push Not at h
  obtain ⟨hs'F, -, hsm, hm⟩ := min_dd_props hc hmin.1
  have hpos : 0 < ∑' n, max (tm n - dd c n) 0 :=
    lt_of_lt_of_le (lt_max_of_lt_left (by linarith : 0 < tm k - dd c k))
      (hsm.le_tsum k (fun _ _ => le_max_right _ _))
  have := hmin.2 _ hs'F
  linarith

lemma massmin_E {c M : ℝ} {tm : ℕ → ℝ} (h : MassFeasible c M tm) :
    Summable (fun k => mQ c tm k ^ 2) ∧ ∑' k, mQ c tm k ^ 2 ≤ M ^ 2 := by
  obtain ⟨hsq, hEt⟩ := energy_real (lt_of_le_of_lt h.2.2.2 ENNReal.ofReal_lt_top)
  refine ⟨hsq, ?_⟩
  have := h.2.2.2
  rw [hEt] at this
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg M)).mp this

/-- A mass minimizer (below d') lies in the region 𝒞 with `T_max = S`. -/
lemma massmin_region {c M : ℝ} (hc : ValidC c) {tm : ℕ → ℝ}
    (hmin : MassFeasible c M tm ∧ ∀ s, MassFeasible c M s → mass tm ≤ mass s) :
    tm ∈ regionC c (S c) M := by
  have hle := massmin_le_dd hc hmin
  obtain ⟨h0, hs, h1, hE⟩ := hmin.1
  refine ⟨h1, fun k hk => ⟨h0 k, ?_⟩, ?_, hE⟩
  · have := hle k
    simp only [dd, show k ≠ 0 by omega, if_false] at this
    rw [tbar_eq]; linarith [p_pos k, d_nonneg hc k]
  · rw [← mass_dd hc]; exact hs.tsum_le_tsum hle (dd_summable hc)

lemma exists_pos_coord {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hT : 0 < mass t) :
    ∃ k, 0 < t k := by
  by_contra h
  push Not at h
  have : mass t ≤ 0 := tsum_nonpos h
  linarith

theorem prop_6_2_proof {c M : ℝ} (hc : ValidC c) (hM : 1 < M) :
    ∃! tm : ℕ → ℝ, MassFeasible c M tm ∧ ∀ s, MassFeasible c M s → mass tm ≤ mass s := by
  obtain ⟨tm, h⟩ := massmin_exists hc hM.le
  refine ⟨tm, h, fun t' ht' => ?_⟩
  by_contra hne
  obtain ⟨hconv, hstrict, -, -⟩ :=
    thm_6_6_ii_proof (Tmax := S c) hc hM le_rfl (Dd_le_half_piMinus_proof hc)
  have hR := massmin_region hc h
  have hR' := massmin_region hc ht'
  set m := (1 / 2 : ℝ) • t' + (1 / 2 : ℝ) • tm with hm
  have hmR : m ∈ regionC c (S c) M := hconv hR' hR (by norm_num) (by norm_num) (by norm_num)
  have hlt := hstrict.2 hR' hR hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt
  rw [← hm] at hlt
  obtain ⟨hsq_m, hEm⟩ := energy_real (region_energy_lt_top hmR)
  obtain ⟨hsq1, hE1⟩ := massmin_E ht'.1
  obtain ⟨hsq2, hE2⟩ := massmin_E h.1
  rw [hEm, energy_eq_ofReal hsq1, energy_eq_ofReal hsq2,
    ENNReal.toReal_ofReal (tsum_nonneg (fun _ => sq_nonneg _)),
    ENNReal.toReal_ofReal (tsum_nonneg (fun _ => sq_nonneg _)),
    ENNReal.toReal_ofReal (tsum_nonneg (fun _ => sq_nonneg _))] at hlt
  have hmF := region_feasible hc hmR
  have hmMF : MassFeasible c M m := ⟨hmF.1, hmF.2.1, hmF.2.2.1, hmF.2.2.2.2.2⟩
  obtain ⟨k, hk⟩ := exists_pos_coord hmF.1 hmF.2.2.2.1
  obtain ⟨s', hs'F, hs'm⟩ := slack_lower hmMF hsq_m (by linarith) hk
  have hmm : mass m = (1 / 2) * mass t' + (1 / 2) * mass tm :=
    (mass_comb ht'.1.2.1 h.1.2.1 (1 / 2) (1 / 2)).2
  have := h.2 s' hs'F
  have := h.2 t' ht'.1
  have := ht'.2 tm h.1
  linarith

/-! ### Prop 6.2, structure -/

lemma hfun_d_sub_le {c : ℝ} (hc : ValidC c) (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hεd : ε ≤ d c k) :
    hfun c k (d c k - ε) ≤ ε ^ 2 / p k ^ 2 := by
  rw [hfun_eq]
  have hp := p_pos k
  rw [show d c k - ε - d c k = -ε by ring, div_pow, neg_sq]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (pow_le_pow_left₀ hp.le (by linarith) 2)

/-- If `φ` has a negative derivative at 0, then `φ ε < φ 0` for some small `ε > 0`. -/
lemma exists_pos_lt_of_hasDerivAt_neg {φ : ℝ → ℝ} {f' : ℝ} (h : HasDerivAt φ f' 0)
    (hf : f' < 0) {δ : ℝ} (hδ : 0 < δ) : ∃ ε, 0 < ε ∧ ε < δ ∧ φ ε < φ 0 := by
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (φ (0 + t) - φ 0) < 0 :=
    h.tendsto_slope_zero_right.eventually (eventually_lt_nhds hf)
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
  obtain ⟨ε, hε1, hε2⟩ := (h2.and h3).exists
  refine ⟨ε, hε2.1, hε2.2, ?_⟩
  rw [zero_add, smul_eq_mul] at hε1
  by_contra hcon
  push Not at hcon
  have : 0 ≤ ε⁻¹ * (φ ε - φ 0) := mul_nonneg (inv_nonneg.mpr hε2.1.le) (by linarith)
  linarith

theorem prop_6_2_structure_proof {c M : ℝ} (hc : ValidC c) (hM : 1 < M) {tm : ℕ → ℝ}
    (hmin : MassFeasible c M tm ∧ ∀ s, MassFeasible c M s → mass tm ≤ mass s) :
    (∀ k, 1 ≤ k → tm k < d c k) ∧
    ∃ lam : ℝ, 0 < lam ∧ ∀ k, 1 ≤ k → 0 < tm k → deriv (hfun c k) (tm k) = -1 / lam := by
  have hle := massmin_le_dd hc hmin
  have hle' : ∀ k, 1 ≤ k → tm k ≤ d c k := by
    intro k hk; have := hle k; simpa [dd, show k ≠ 0 by omega] using this
  obtain ⟨⟨ht0, hts, ht1, hE⟩, hmm⟩ := hmin
  have hMF : MassFeasible c M tm := ⟨ht0, hts, ht1, hE⟩
  obtain ⟨hsq, hEM⟩ := massmin_E hMF
  -- (a) strict under-cancellation
  have hA : ∀ k, 1 ≤ k → tm k < d c k := by
    intro k hk
    by_contra hcon
    have hkd : tm k = d c k := le_antisymm (hle' k hk) (not_lt.mp hcon)
    have hk0 : k ≠ 0 := by omega
    -- some other mode j ≥ 1 is strictly under-cancelled
    obtain ⟨j, hj1, hjd⟩ : ∃ j, 1 ≤ j ∧ tm j < d c j := by
      by_contra hno
      push Not at hno
      have htdd : tm = dd c := by
        funext n
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [dd, ht1]
        · simp only [dd, show n ≠ 0 by omega, if_false]
          exact le_antisymm (hle' n hn) (hno n hn)
      have hE1 : ∑' n, mQ c tm n ^ 2 = 1 := by
        have h1 := energy_dd (c := c)
        rw [← htdd, energy_eq_ofReal hsq] at h1
        exact (ENNReal.ofReal_eq_one.mp h1)
      obtain ⟨s', hs'F, hs'm⟩ := slack_lower hMF hsq (by nlinarith) (k := k)
        (by rw [hkd]; exact d_pos hc hk)
      have := hmm s' hs'F
      linarith
    have hjk : k ≠ j := by intro h; subst h; linarith
    have hj0 : j ≠ 0 := by omega
    have hpk := p_pos k
    have hpj := p_pos j
    have hdj := d_nonneg hc j
    set κ := (d c j - tm j) / (p j + d c j) ^ 2 with hκ
    have hκ0 : 0 < κ := div_pos (by linarith) (by positivity)
    obtain ⟨ε, hε, hε1, hε2, hε3, -, -⟩ := exists_small (x₁ := d c k) (x₂ := p k ^ 2 * κ)
      (x₃ := d c j - tm j) (x₄ := 1) (x₅ := 1) (d_pos hc hk) (by positivity) (by linarith)
      one_pos one_pos
    set η := ε ^ 2 / (p k ^ 2 * κ) with hη
    have hη0 : 0 ≤ η := by positivity
    have hηε : η < ε := by
      rw [hη, div_lt_iff₀ (by positivity)]; nlinarith
    obtain ⟨v, hvk, hvj, hvn⟩ : ∃ v : ℕ → ℝ, v k = tm k - ε ∧ v j = tm j + η ∧
        ∀ n, n ≠ k → n ≠ j → v n = tm n :=
      ⟨fun n => if n = k then tm k - ε else if n = j then tm j + η else tm n,
        by simp, by simp [hjk.symm], fun n h1 h2 => by simp [h1, h2]⟩
    obtain ⟨hvs, hvm⟩ := tsum_two_point (g := v) hjk hts hvn
    obtain ⟨hvsq, hvE⟩ := tsum_two_point (g := fun n => mQ c v n ^ 2) hjk hsq
      (fun n h1 h2 => by simp only [mQ, hvn n h1 h2])
    have hhk : mQ c v k ^ 2 - mQ c tm k ^ 2 ≤ ε ^ 2 / p k ^ 2 := by
      show hfun c k (v k) - hfun c k (tm k) ≤ _
      rw [hvk, hkd, hfun_d]
      have := hfun_d_sub_le hc k hε.le hε1.le
      linarith
    have hhj : mQ c v j ^ 2 - mQ c tm j ^ 2 ≤ -(ε ^ 2 / p k ^ 2) := by
      show hfun c j (v j) - hfun c j (tm j) ≤ _
      rw [hvj]
      have := hfun_decrease (c := c) j (ht0 j) hη0 (by linarith)
      have e : η * (d c j - tm j) / (p j + d c j) ^ 2 = ε ^ 2 / p k ^ 2 := by
        rw [hη, hκ]; field_simp
      linarith
    have hvF : MassFeasible c M v := by
      refine ⟨fun n => ?_, hvs, ?_, ?_⟩
      · by_cases h1 : n = k
        · subst h1; rw [hvk, hkd]; linarith
        · by_cases h2 : n = j
          · subst h2; rw [hvj]; linarith [ht0 n]
          · rw [hvn n h1 h2]; exact ht0 n
      · rw [hvn 0 (Ne.symm hk0) (Ne.symm hj0)]; exact ht1
      · rw [energy_eq_ofReal hvsq]; apply ENNReal.ofReal_le_ofReal
        rw [hvE]; linarith
    have := hmm v hvF
    have hmv : mass v = mass tm - ε + η := by
      show ∑' n, v n = ∑' n, tm n - ε + η
      rw [hvm, hvk, hvj]; ring
    linarith
  refine ⟨hA, ?_⟩
  -- (b) the Lagrange condition
  have hderiv_neg : ∀ k, 1 ≤ k → 0 ≤ tm k → deriv (hfun c k) (tm k) < 0 := by
    intro k hk h0
    have hpt : 0 < p k + tm k := by linarith [p_pos k]
    rw [deriv_hfun_b3 k hpt.ne']
    have h1 : (tm k - d c k) / (p k + tm k) < 0 := div_neg_of_neg_of_pos (by linarith [hA k hk]) hpt
    have h2 : 0 < w c k / (p k + tm k) ^ 2 := div_pos (w_pos hc k) (by positivity)
    nlinarith
  -- exchange: two positive modes have equal derivatives
  have hexch : ∀ a b, 1 ≤ a → 1 ≤ b → 0 < tm a → 0 < tm b →
      ¬ deriv (hfun c a) (tm a) < deriv (hfun c b) (tm b) := by
    intro a b ha hb hta htb hlt
    have hab : a ≠ b := by intro h; subst h; exact lt_irrefl _ hlt
    have hpa : p a + tm a ≠ 0 := by linarith [p_pos a]
    have hpb : p b + tm b ≠ 0 := by linarith [p_pos b]
    have hDa : HasDerivAt (fun e => hfun c a (tm a + e)) (deriv (hfun c a) (tm a)) 0 := by
      have h1 := hasDerivAt_hfun_b3 (c := c) a (y := tm a + 0) (by rw [add_zero]; exact hpa)
      have h2 := h1.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add (tm a))
      rw [deriv_hfun_b3 a hpa]
      convert h2 using 1 <;> first | rfl | simp
    have hDb : HasDerivAt (fun e => hfun c b (tm b - e)) (-deriv (hfun c b) (tm b)) 0 := by
      have h1 := hasDerivAt_hfun_b3 (c := c) b (y := tm b - 0) (by rw [sub_zero]; exact hpb)
      have h2 := h1.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_sub (tm b))
      rw [deriv_hfun_b3 b hpb]
      convert h2 using 1 <;> first | rfl | simp
    have hφ : HasDerivAt (fun e => hfun c a (tm a + e) + hfun c b (tm b - e))
        (deriv (hfun c a) (tm a) + -deriv (hfun c b) (tm b)) 0 := hDa.add hDb
    obtain ⟨ε, hε, hεb, hφε⟩ := exists_pos_lt_of_hasDerivAt_neg hφ (by linarith) htb
    simp only [add_zero, sub_zero] at hφε
    obtain ⟨v, hva, hvb, hvn⟩ : ∃ v : ℕ → ℝ, v a = tm a + ε ∧ v b = tm b - ε ∧
        ∀ n, n ≠ a → n ≠ b → v n = tm n :=
      ⟨fun n => if n = a then tm a + ε else if n = b then tm b - ε else tm n,
        by simp, by simp [hab.symm], fun n h1 h2 => by simp [h1, h2]⟩
    obtain ⟨hvs, hvm⟩ := tsum_two_point (g := v) hab hts hvn
    obtain ⟨hvsq, hvE⟩ := tsum_two_point (g := fun n => mQ c v n ^ 2) hab hsq
      (fun n h1 h2 => by simp only [mQ, hvn n h1 h2])
    have ea : mQ c v a ^ 2 = hfun c a (tm a + ε) := by show hfun c a (v a) = _; rw [hva]
    have eb : mQ c v b ^ 2 = hfun c b (tm b - ε) := by show hfun c b (v b) = _; rw [hvb]
    have ea' : mQ c tm a ^ 2 = hfun c a (tm a) := rfl
    have eb' : mQ c tm b ^ 2 = hfun c b (tm b) := rfl
    have hvE' : ∑' n, mQ c v n ^ 2 < M ^ 2 := by
      rw [hvE, ea, eb, ea', eb']; linarith
    have hv0 : ∀ n, 0 ≤ v n := by
      intro n
      by_cases h1 : n = a
      · subst h1; rw [hva]; linarith
      · by_cases h2 : n = b
        · subst h2; rw [hvb]; linarith
        · rw [hvn n h1 h2]; exact ht0 n
    have hvF : MassFeasible c M v := by
      refine ⟨hv0, hvs, ?_, ?_⟩
      · rw [hvn 0 (by omega) (by omega)]; exact ht1
      · rw [energy_eq_ofReal hvsq]; exact ENNReal.ofReal_le_ofReal hvE'.le
    obtain ⟨s', hs'F, hs'm⟩ := slack_lower hvF hvsq hvE' (k := a) (by rw [hva]; linarith)
    have hmv : mass v = mass tm := by
      show ∑' n, v n = ∑' n, tm n
      rw [hvm, hva, hvb]; ring
    have := hmm s' hs'F
    linarith
  by_cases hex : ∃ k0, 1 ≤ k0 ∧ 0 < tm k0
  · obtain ⟨k0, hk01, hk0p⟩ := hex
    set g0 := deriv (hfun c k0) (tm k0)
    have hg0 : g0 < 0 := hderiv_neg k0 hk01 hk0p.le
    refine ⟨-1 / g0, div_pos_of_neg_of_neg (by norm_num) hg0, fun k hk htk => ?_⟩
    have e : -1 / (-1 / g0) = g0 := by field_simp
    rw [e]
    rcases lt_trichotomy (deriv (hfun c k) (tm k)) g0 with h | h | h
    · exact absurd h (hexch k k0 hk hk01 htk hk0p)
    · exact h
    · exact absurd h (hexch k0 k hk01 hk hk0p htk)

  · push Not at hex
    exact ⟨1, one_pos, fun k hk htk => absurd htk (not_lt.mpr (hex k hk))⟩

end Picard
