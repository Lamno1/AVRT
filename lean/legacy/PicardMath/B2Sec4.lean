/-
  PicardMath/B2Sec4.lean — proofs of batch-2 Section 4 statements (Prop 4.1 items 1,2,3,5,
  Cor 4.3 items 1–3, Lemma 4.5 item 2) and the easy Section 5 items (Prop 5.1 items 1,3,
  Cor 5.9). Statements are copied verbatim from StatementsB2.lean.
-/
import PicardMath.BasicB2
import PicardMath.Thm56
import PicardMath.Thm58

open scoped BigOperators ENNReal Topology
open Filter Set

noncomputable section

namespace Picard

/-! ### Small helpers -/

lemma mQ_zero_of_t0 {c : ℝ} {t : ℕ → ℝ} (h0 : t 0 = 0) : mQ c t 0 = -1 := by
  have hp := p_pos 0
  simp only [mQ, h0, add_zero, mP, ↓reduceIte, mul_neg_one, neg_div]
  rw [div_self hp.ne']

lemma ofReal_sum_le_energy {c : ℝ} (t : ℕ → ℝ) (s : Finset ℕ) :
    ENNReal.ofReal (∑ k ∈ s, mQ c t k ^ 2) ≤ energy c t := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => sq_nonneg _)]
  exact ENNReal.sum_le_tsum s

lemma mP_of_pos {c : ℝ} {k : ℕ} (hk : 1 ≤ k) : mP c k = -c / Real.sqrt ((k : ℝ) + 2) := by
  have hk0 : k ≠ 0 := by omega
  simp [mP, hk0]

lemma mP_neg {c : ℝ} (hc : ValidC c) {k : ℕ} (hk : 1 ≤ k) : mP c k < 0 := by
  rw [mP_of_pos hk]
  exact div_neg_of_neg_of_pos (by linarith [hc.1]) (Real.sqrt_pos.mpr (by positivity))

lemma d_pos {c : ℝ} (hc : ValidC c) {k : ℕ} (hk : 1 ≤ k) : 0 < d c k := by
  have := mul_neg_of_pos_of_neg (p_pos k) (mP_neg hc hk)
  unfold d; linarith

/-! ### Prop 5.1 item 1 and Prop 4.1 item 5 (mass part) -/

theorem prop_5_1_item1_proof {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k)
    (hs : Summable t) (h0 : t 0 = 0) (hd : ∀ k, 1 ≤ k → t k ≤ d c k) : mass t ≤ S c := by
  have hds : Summable (fun k => d c (k + 1)) := (summable_nat_add_iff 1).mpr
    (Summable.of_nonneg_of_le (d_nonneg hc) (d_le_p hc) p_summable)
  unfold mass S
  rw [hs.tsum_eq_zero_add, h0, zero_add]
  exact ((summable_nat_add_iff 1).mpr hs).tsum_le_tsum (fun k => hd (k + 1) (by omega)) hds

theorem prop_4_1_item5_mass_proof {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k)
    (hs : Summable t) (h0 : t 0 = 0) (hTS : S c < mass t) :
    ∃ k, 1 ≤ k ∧ d c k < t k := by
  by_contra h
  push Not at h
  exact absurd (prop_5_1_item1_proof hc ht hs h0 (fun k hk => h k hk)) (not_le.mpr hTS)

/-! ### Prop 4.1 item 5 (coordinate regimes) -/

lemma g_strictMono {c : ℝ} (hc : ValidC c) (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    (x - d c k) / (p k + x) < (y - d c k) / (p k + y) := by
  have hp := p_pos k
  have hd := d_nonneg hc k
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos (sub_pos.mpr hxy) (add_pos_of_pos_of_nonneg hp hd)]

theorem prop_4_1_item5_proof {c : ℝ} (hc : ValidC c) (k : ℕ) (hk : 1 ≤ k) :
    (hfun c k 0 = mP c k ^ 2 ∧ mP c k ^ 2 = c ^ 2 / ((k : ℝ) + 2) ∧ mP c k < 0) ∧
    (∀ y, 0 < y → y < d c k →
      mP c k < (p k * mP c k + y) / (p k + y) ∧ (p k * mP c k + y) / (p k + y) < 0 ∧
      hfun c k y < mP c k ^ 2) ∧
    (hfun c k (d c k) = 0 ∧ (p k * mP c k + d c k) / (p k + d c k) = 0) ∧
    (∀ y, d c k < y → 0 < (p k * mP c k + y) / (p k + y)) ∧
    StrictAntiOn (hfun c k) (Icc 0 (d c k)) ∧
    StrictMonoOn (hfun c k) (Ici (d c k)) := by
  have hp := p_pos k
  have hneg := mP_neg hc hk
  have hpm := p_mul_mP c k
  have hd0 := d_nonneg hc k
  refine ⟨⟨?_, ?_, hneg⟩, ?_, ⟨hfun_d c k, ?_⟩, ?_, ?_, ?_⟩
  · unfold hfun; rw [add_zero, add_zero, mul_div_cancel_left₀ _ hp.ne']
  · rw [mP_of_pos hk, div_pow, Real.sq_sqrt (by positivity), neg_sq]
  · intro y hy hyd
    have hpy : 0 < p k + y := by linarith
    have h1 : mP c k < (p k * mP c k + y) / (p k + y) := by
      rw [lt_div_iff₀ hpy]; nlinarith
    have h2 : (p k * mP c k + y) / (p k + y) < 0 :=
      div_neg_of_neg_of_pos (by linarith) hpy
    refine ⟨h1, h2, ?_⟩
    unfold hfun
    nlinarith
  · rw [hpm, neg_add_cancel, zero_div]
  · intro y hy
    exact div_pos (by linarith) (by linarith)
  · intro x hx y hy hxy
    rw [hfun_eq, hfun_eq]
    have h1 := g_strictMono hc k hx.1 hxy
    have h2 : (y - d c k) / (p k + y) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hy.2]) (by linarith [hy.1])
    nlinarith
  · intro x hx y hy hxy
    have hx' : d c k ≤ x := hx
    rw [hfun_eq, hfun_eq]
    have h1 := g_strictMono hc k (by linarith) hxy
    have h2 : 0 ≤ (x - d c k) / (p k + x) :=
      div_nonneg (by linarith) (by linarith)
    nlinarith

/-! ### Lemma 4.5 item 2 -/

theorem lemma_4_5_item2_proof {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k)
    (hs : Summable t) (hT : 0 < mass t) (hN : energy c t < ⊤) :
    ∃ hfin : (activeSet c t).Finite,
      dTV c t = (∑ k ∈ hfin.toFinset, (t k - mass t * a c k)) / (1 + mass t) := by
  have hfin := lemma_4_5_item1_proof hc ht hT hN
  refine ⟨hfin, ?_⟩
  rw [lemma_4_4_item1_proof hc ht hs]
  unfold D H
  congr 1
  rw [tsum_eq_sum (s := hfin.toFinset) (fun k hk => ?_)]
  · refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Set.Finite.mem_toFinset] at hk
    exact max_eq_left (le_of_lt (sub_pos.mpr hk))
  · rw [Set.Finite.mem_toFinset] at hk
    have : t k ≤ mass t * a c k := by simpa [activeSet] using hk
    exact max_eq_right (sub_nonpos.mpr this)

/-! ### Cor 5.9 -/

theorem cor_5_9_proof {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    {t : ℕ → ℝ} (hopt : IsOptimal c Tmax M t) :
    ∃ J : ℕ, ∀ k, J ≤ k → d c k < t k ∧ t k < mass t * a c k := by
  obtain ⟨ht, hs, -, hTpos, -, hE⟩ := hopt.1
  obtain ⟨N, hN⟩ := lemma_4_5_eventually_proof hc ht hTpos (hE.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨N + 1, fun k hk => ?_⟩
  have h1 := hN k (by omega)
  exact ⟨thm_5_8_proof hc hM hT hopt k (by omega) h1, h1⟩

/-! ### Prop 5.1 item 3 -/

theorem prop_5_1_item3_proof {c Tmax M : ℝ} (hc : ValidC c) {N : ℕ} (hN : 2 ≤ N)
    {t : ℕ → ℝ} (ht : FeasiblePCN c Tmax M N t) :
    energy c t = ENNReal.ofReal (1 + ∑ k ∈ Finset.Ico 1 N, hfun c k (t k)) := by
  obtain ⟨⟨⟨-, -, h0, -, -, -⟩, -⟩, htail⟩ := ht
  have hz : ∀ k ∉ Finset.range N, ENNReal.ofReal (mQ c t k ^ 2) = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    have : mQ c t k = 0 := by
      simp only [mQ, htail k hk, p_mul_mP, neg_add_cancel, zero_div]
    simp [this]
  unfold energy
  rw [tsum_eq_sum hz, ← ENNReal.ofReal_sum_of_nonneg (fun k _ => sq_nonneg _),
    Finset.sum_range_eq_add_Ico _ (by omega : 0 < N), mQ_zero_of_t0 h0]
  congr 1
  rw [show ((-1 : ℝ)) ^ 2 = 1 by norm_num]
  rfl

/-! ### Cor 4.3 item 1 -/

theorem cor_4_3_item1_proof {c Tmax M : ℝ} (hc : ValidC c) (hM0 : 0 < M) (hM : M < 1) :
    ∀ t, ¬ Feasible c Tmax M t := by
  rintro t ⟨-, -, h0, -, -, hE⟩
  have h1 := (ofReal_sum_le_energy (c := c) t {0}).trans hE
  rw [Finset.sum_singleton, mQ_zero_of_t0 h0] at h1
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  nlinarith

/-! ### Prop 4.1 item 2 -/

theorem prop_4_1_item2_proof {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k)
    (hs : Summable t) :
    (InRange c t ↔ energy c t < ⊤) ∧
    (∀ f : ℕ → ℝ, (∀ k, qX t k * f k = muQ c t k) → f = mQ c t) ∧
    (energy c t < ⊤ → HasSum (fun k => mQ c t k ^ 2) (energy c t).toReal) := by
  have hT := mass_nonneg ht
  have h1 : (0 : ℝ) < 1 + mass t := by linarith
  have huniq : ∀ f : ℕ → ℝ, (∀ k, qX t k * f k = muQ c t k) → f = mQ c t := by
    intro f hf
    funext k
    have hpk : 0 < p k + t k := by linarith [p_pos k, ht k]
    have e : (p k + t k) * f k = p k * mP c k + t k := by
      have := hf k
      unfold qX muQ at this
      rwa [div_mul_eq_mul_div, div_left_inj' h1.ne'] at this
    unfold mQ
    rw [eq_div_iff hpk.ne', mul_comm]
    exact e
  have hnorm : ∀ x : ℝ, ‖x‖ ^ ((2 : ℝ≥0∞).toReal) = x ^ 2 := by
    intro x
    rw [show ((2 : ℝ≥0∞).toReal) = (2 : ℝ) by norm_num, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  refine ⟨⟨?_, ?_⟩, huniq, ?_⟩
  · rintro ⟨f, hf2, hf⟩
    have hfe := huniq f hf
    subst hfe
    have hsum : Summable (fun k => mQ c t k ^ 2) := by
      have := (memℓp_gen_iff (p := 2) (by norm_num)).mp hf2
      simpa only [hnorm] using this
    rw [energy_eq_ofReal hsum]
    exact ENNReal.ofReal_lt_top
  · intro hE
    refine ⟨mQ c t, ?_, fun k => ?_⟩
    · apply memℓp_gen
      simpa only [hnorm] using summable_mQ_sq_of_energy_lt_top hE
    · have hpk : 0 < p k + t k := by linarith [p_pos k, ht k]
      unfold qX muQ mQ
      field_simp
  · intro hE
    obtain ⟨hsum, heq⟩ := energy_real hE
    rw [heq, ENNReal.toReal_ofReal (tsum_nonneg fun _ => sq_nonneg _)]
    exact hsum.hasSum

/-! ### Prop 4.1 item 3 -/

theorem prop_4_1_item3_proof {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k)
    (hs : Summable t) (hT : 0 < mass t) :
    let T := mass t
    let α := T / (1 + T)
    dTV c t = (T * piMinus c + ∑' k, |t k - T * a c k|) / (2 * (1 + T)) ∧
    dTV c t = α * (1 - ∑' k, min (a c k) (t k / T)) ∧
    α * piMinus c ≤ dTV c t ∧ dTV c t ≤ α ∧
    (0 < ∑' k, min (a c k) (t k / T) → dTV c t < α) := by
  dsimp only
  have sa := a_summable hc
  have h1 : (0 : ℝ) < 1 + mass t := by linarith
  have hsabs : Summable (fun k => |t k - mass t * a c k|) :=
    (hs.sub (sa.mul_left (mass t))).abs
  have hpm := piPlus_add_piMinus hc
  have e1 : dTV c t = (mass t * piMinus c + ∑' k, |t k - mass t * a c k|) / (2 * (1 + mass t)) := by
    unfold dTV
    simp_rw [tv_term hc ht hs]
    rw [tsum_div_const, hsabs.tsum_add ((b_summable hc).mul_left (mass t)), tsum_mul_left]
    have hb : ∑' k, b c k = piMinus c := rfl
    rw [hb]
    field_simp
    ring
  have hmin : ∀ x y : ℝ, min x y = (x + y - |x - y|) / 2 := by
    intro x y
    rcases le_total x y with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  have hm : ∀ k, min (a c k) (t k / mass t)
      = (a c k + t k / mass t - |t k - mass t * a c k| / mass t) / 2 := by
    intro k
    rw [hmin, show a c k - t k / mass t = -(t k - mass t * a c k) / mass t by
      rw [neg_sub, sub_div, mul_div_cancel_left₀ _ hT.ne'], abs_div, abs_neg, abs_of_pos hT]
  have hst : Summable (fun k => t k / mass t) := hs.div_const _
  have hsum_min : ∑' k, min (a c k) (t k / mass t)
      = (piPlus c + 1 - (∑' k, |t k - mass t * a c k|) / mass t) / 2 := by
    simp_rw [hm]
    rw [tsum_div_const, (sa.add hst).tsum_sub (hsabs.div_const _), sa.tsum_add hst,
      tsum_div_const, tsum_div_const]
    have ha : ∑' k, a c k = piPlus c := rfl
    have htm : ∑' k, t k = mass t := rfl
    rw [ha, htm, div_self hT.ne']
  have e2 : dTV c t = mass t / (1 + mass t) * (1 - ∑' k, min (a c k) (t k / mass t)) := by
    rw [e1, hsum_min]
    have : piMinus c = 1 - piPlus c := by linarith
    rw [this]
    field_simp
    ring
  have hsm : Summable (fun k => min (a c k) (t k / mass t)) :=
    Summable.of_nonneg_of_le
      (fun k => le_min (a_nonneg hc k) (div_nonneg (ht k) hT.le)) (fun k => min_le_left _ _) sa
  have hmin0 : 0 ≤ ∑' k, min (a c k) (t k / mass t) :=
    tsum_nonneg (fun k => le_min (a_nonneg hc k) (div_nonneg (ht k) hT.le))
  have hminle : ∑' k, min (a c k) (t k / mass t) ≤ piPlus c :=
    hsm.tsum_le_tsum (fun k => min_le_left _ _) sa
  have hα : 0 < mass t / (1 + mass t) := div_pos hT h1
  refine ⟨e1, e2, ?_, ?_, ?_⟩
  · rw [e2]
    apply mul_le_mul_of_nonneg_left _ hα.le
    linarith
  · rw [e2]
    nlinarith
  · intro hpos
    rw [e2]
    nlinarith

/-! ### Prop 4.1 item 1 -/

lemma mass_mix {αR : ℝ × (ℕ → ℝ)} (h : HasSum αR.2 1) :
    mass (fun k => αR.1 / (1 - αR.1) * αR.2 k) = αR.1 / (1 - αR.1) := by
  unfold mass
  rw [(h.mul_left (αR.1 / (1 - αR.1))).tsum_eq, mul_one]

theorem prop_4_1_item1_proof {c πt : ℝ} (hc : ValidC c) (hπ : piPlus c ≤ πt) (hπ1 : πt < 1) :
    {k : ℕ | 1 / 4 ≤ a c k / p k} = {k | 1 ≤ k} ∧
    Set.BijOn (fun αR : ℝ × (ℕ → ℝ) => fun k => αR.1 / (1 - αR.1) * αR.2 k)
      {αR | MixAdm c πt αR} {t | AllocAdm c πt t} ∧
    (∀ αR, MixAdm c πt αR →
      mass (fun k => αR.1 / (1 - αR.1) * αR.2 k) = αR.1 / (1 - αR.1) ∧
      ∀ k y, mixLaw c αR k y = Qj c (fun k => αR.1 / (1 - αR.1) * αR.2 k) k y) ∧
    (πt = piPlus c → ∀ αR, ¬ MixAdm c πt αR) := by
  have hpp : piPlus c ≤ 1 / 2 := piPlus_le_half hc
  have h1π : 0 < 1 - πt := by linarith
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · ext k
    simp only [Set.mem_setOf_eq]
    have hp := p_pos k
    have hap : a c k / p k = (1 + mP c k) / 2 := by
      unfold a; field_simp
    rw [hap]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num [mP]
    · have hsq : 1 ≤ Real.sqrt ((k : ℝ) + 2) := by
        rw [Real.one_le_sqrt]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have : -1 / 2 ≤ mP c k := by
        rw [mP_of_pos (by omega), le_div_iff₀ (by linarith)]; nlinarith [hc.1, hc.2]
      exact ⟨fun _ => by omega, fun _ => by linarith⟩
  · -- MapsTo
    rintro ⟨α, R⟩ ⟨hα0, hα1, hR0, hR1, hRz, hprev⟩
    simp only at hα0 hα1 hR0 hR1 hRz hprev
    have hr : 0 < α / (1 - α) := div_pos hα0 (by linarith)
    have hmass := mass_mix (αR := (α, R)) hR1
    simp only at hmass
    refine ⟨fun k => mul_nonneg hr.le (hR0 k), (hR1.mul_left _).summable, by simp [hRz], ?_, ?_⟩
    · rw [hmass]; exact hr
    · rw [hmass]; unfold TmaxOf
      rw [div_le_div_iff₀ (by linarith) h1π]
      nlinarith
  · -- InjOn
    rintro ⟨α, R⟩ ⟨hα0, hα1, -, hR1, -, -⟩ ⟨α', R'⟩ ⟨hα0', hα1', -, hR1', -, -⟩ heq
    simp only at hα0 hα1 hR1 hα0' hα1' hR1' heq
    have hm1 := mass_mix (αR := (α, R)) hR1
    have hm2 := mass_mix (αR := (α', R')) hR1'
    simp only at hm1 hm2
    have hr : α / (1 - α) = α' / (1 - α') := by rw [← hm1, ← hm2, heq]
    rw [div_eq_div_iff (by linarith) (by linarith)] at hr
    have hαα : α = α' := by linarith
    subst hαα
    have hr0 : α / (1 - α) ≠ 0 := (div_pos hα0 (by linarith)).ne'
    ext1
    · rfl
    · funext k
      exact mul_left_cancel₀ hr0 (congrFun heq k)
  · -- SurjOn
    rintro t ⟨ht0, hs, htz, hT, hTmax⟩
    have h1T : (0 : ℝ) < 1 + mass t := by linarith
    refine ⟨(mass t / (1 + mass t), fun k => t k / mass t), ?_, ?_⟩
    · refine ⟨div_pos hT h1T, by rw [div_lt_one h1T]; linarith,
        fun k => div_nonneg (ht0 k) hT.le, ?_, by simp [htz], ?_⟩
      · have := hs.hasSum.div_const (mass t)
        simp only
        rwa [show ∑' k, t k = mass t from rfl, div_self hT.ne'] at this
      · simp only
        unfold TmaxOf at hTmax
        rw [le_div_iff₀ h1π] at hTmax
        rw [show (1 - mass t / (1 + mass t)) * piPlus c + mass t / (1 + mass t)
            = (piPlus c + mass t) / (1 + mass t) by field_simp; ring, div_le_iff₀ h1T]
        nlinarith
    · funext k
      simp only
      field_simp
      ring
  · -- mass and law
    rintro ⟨α, R⟩ ⟨hα0, hα1, -, hR1, -, -⟩
    simp only at hα0 hα1 hR1
    have hm := mass_mix (αR := (α, R)) hR1
    simp only at hm
    refine ⟨hm, fun k y => ?_⟩
    have h1α : (0 : ℝ) < 1 - α := by linarith
    unfold mixLaw Qj
    rw [hm]
    cases y <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> field_simp <;> ring
  · rintro heq αR ⟨hα0, -, -, -, -, hprev⟩
    rw [heq] at hprev
    nlinarith [mul_pos hα0 (by linarith : (0 : ℝ) < 1 - piPlus c)]

/-! ### Cor 4.3 items 2–3 -/

lemma feasible_one_eq_dd {c Tmax : ℝ} (hc : ValidC c) {t : ℕ → ℝ}
    (h : Feasible c Tmax 1 t) : t = dd c := by
  obtain ⟨ht, -, h0, -, -, hE⟩ := h
  funext k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [dd, h0]
  · have hk0 : k ≠ 0 := by omega
    have h2 := (ofReal_sum_le_energy (c := c) t {0, k}).trans hE
    rw [Finset.sum_pair (Ne.symm hk0), mQ_zero_of_t0 h0] at h2
    have h3 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h2
    have hsq : mQ c t k ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    have hq : mQ c t k = 0 := (pow_eq_zero_iff two_ne_zero).mp hsq
    unfold mQ at hq
    simp only [dd, hk0, if_false]
    rcases div_eq_zero_iff.mp hq with h | h
    · linarith [p_mul_mP c k]
    · linarith [p_pos k, ht k]

lemma feasible_dd_iff {c Tmax : ℝ} (hc : ValidC c) :
    Feasible c Tmax 1 (dd c) ↔ S c ≤ Tmax := by
  constructor
  · intro h
    have := h.2.2.2.2.1
    rwa [mass_dd hc] at this
  · intro hT
    refine ⟨dd_nonneg hc, dd_summable hc, by simp [dd], ?_, by rw [mass_dd hc]; exact hT, ?_⟩
    · exact mass_pos_of_energy_lt_top hc (dd_nonneg hc) (dd_summable hc)
        (by rw [energy_dd]; exact ENNReal.one_lt_top)
    · rw [energy_dd]; simp

theorem cor_4_3_item2_proof {c Tmax : ℝ} (hc : ValidC c) :
    (∀ t, Feasible c Tmax 1 t → t = dd c) ∧ (Feasible c Tmax 1 (dd c) ↔ S c ≤ Tmax) :=
  ⟨fun _ h => feasible_one_eq_dd hc h, feasible_dd_iff hc⟩

theorem cor_4_3_item3_proof {c Tmax : ℝ} (hc : ValidC c) :
    (S c ≤ Tmax →
      alphaMix c Tmax 1 =
        (S c * piMinus c + ∑' k, |dd c k - S c * a c k|) / (2 * (1 + S c)) ∧
      alphaMix c Tmax 1 =
        S c / (1 + S c) * (1 - ∑' k, min (a c (k + 1)) (d c (k + 1) / S c))) ∧
    (Tmax < S c → ∀ t, ¬ Feasible c Tmax 1 t) := by
  have hS : 0 < S c := by
    rw [← mass_dd hc]
    exact mass_pos_of_energy_lt_top hc (dd_nonneg hc) (dd_summable hc)
      (by rw [energy_dd]; exact ENNReal.one_lt_top)
  constructor
  · intro hT
    have hfe := (feasible_dd_iff hc).mpr hT
    have halpha : alphaMix c Tmax 1 = dTV c (dd c) :=
      alphaMix_eq_of_optimal ⟨hfe, fun s hs => by rw [feasible_one_eq_dd hc hs]⟩
    have h3 := prop_4_1_item3_proof hc (dd_nonneg hc) (dd_summable hc)
      (by rw [mass_dd hc]; exact hS)
    dsimp only at h3
    obtain ⟨e1, e2, -⟩ := h3
    rw [mass_dd hc] at e1 e2
    have hsm : Summable (fun k => min (a c k) (dd c k / S c)) :=
      Summable.of_nonneg_of_le
        (fun k => le_min (a_nonneg hc k) (div_nonneg (dd_nonneg hc k) hS.le))
        (fun k => min_le_left _ _) (a_summable hc)
    have ha0 : a c 0 = 0 := by simp [a, mP]
    have hshift : ∑' k, min (a c k) (dd c k / S c)
        = ∑' k, min (a c (k + 1)) (d c (k + 1) / S c) := by
      rw [hsm.tsum_eq_zero_add]
      simp [dd, ha0]
    rw [hshift] at e2
    exact ⟨halpha.trans e1, halpha.trans e2⟩
  · intro hlt t ht
    have := feasible_one_eq_dd hc ht
    subst this
    have := ht.2.2.2.2.1
    rw [mass_dd hc] at this
    linarith

end Picard
