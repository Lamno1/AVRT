/-
  PicardMath/B4Sec3c.lean — Batch 4: Cor 3.2, Prop 3.4, Cor 3.5, Cor 3.6, Prop 3.7.
-/
import PicardMath.BasicB4
import PicardMath.B4Sec3a
import PicardMath.B4Sec3b
import PicardMath.B2Sec5a
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

open scoped BigOperators ENNReal Topology
open Filter Set

noncomputable section

namespace Picard

/-! ## Lemma: fdag of Qj equals mQ -/

lemma fdag_Qj_tN {c : ℝ} (hc : ValidC c) {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    fdag (Qj c (tN c N)) k = mQ c (tN c N) k := by
  unfold fdag
  have hX : lawX (Qj c (tN c N)) k ≠ 0 := by
    rw [lawX_Qj]
    have hp : 0 < p k := p_pos k
    have ht : 0 ≤ tN c N k := by
      unfold tN; split_ifs with h <;> [exact d_nonneg hc k; exact le_rfl]
    have hS : 0 ≤ mass (tN c N) := by
      rw [mass_tN hc]; exact (SN_pos hc hN).le
    have : 0 < (p k + tN c N k) / (1 + mass (tN c N)) :=
      div_pos (by linarith) (by linarith)
    exact this.ne'
  rw [if_neg hX, lawMu_Qj, lawX_Qj]
  unfold mQ
  have h_den : 1 + mass (tN c N) ≠ 0 := by
    have hS : 0 ≤ mass (tN c N) := by rw [mass_tN hc]; exact (SN_pos hc hN).le
    linarith
  have h_pk : p k + tN c N k ≠ 0 := by
    have hp : 0 < p k := p_pos k
    have ht : 0 ≤ tN c N k := by unfold tN; split_ifs with h <;> [exact d_nonneg hc k; exact le_rfl]
    linarith
  calc (p k * mP c k + tN c N k) / (1 + mass (tN c N)) /
       ((p k + tN c N k) / (1 + mass (tN c N)))
    _ = ((p k * mP c k + tN c N k) / (1 + mass (tN c N))) * ((1 + mass (tN c N)) / (p k + tN c N k)) := by
        rw [div_eq_mul_inv, inv_div]
    _ = (p k * mP c k + tN c N k) * ((1 + mass (tN c N))⁻¹ * (1 + mass (tN c N))) / (p k + tN c N k) := by
        ring
    _ = (p k * mP c k + tN c N k) * 1 / (p k + tN c N k) := by
        rw [inv_mul_cancel₀ h_den]
    _ = (p k * mP c k + tN c N k) / (p k + tN c N k) := by
        rw [mul_one]

lemma fdagNormSq_Qj_tN {c : ℝ} (hc : ValidC c) {N : ℕ} (hN : 2 ≤ N) :
    fdagNormSq (Qj c (tN c N)) =
      ENNReal.ofReal (1 + c ^ 2 * ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) + 1)) := by
  unfold fdagNormSq
  have heq : (fun k => ENNReal.ofReal (fdag (Qj c (tN c N)) k ^ 2)) =
      (fun k => ENNReal.ofReal (mQ c (tN c N) k ^ 2)) := by
    funext k; rw [fdag_Qj_tN hc hN]
  rw [heq]
  exact (prop_3_1_item3_proof hc hN).2.2.2.1

lemma tendsto_dTV_tN {c : ℝ} (hc : ValidC c) :
    Tendsto (fun N => dTV c (tN c N)) atTop (𝓝 0) := by
  have h_bound : ∀ᶠ N in atTop, 0 ≤ dTV c (tN c N) ∧ dTV c (tN c N) ≤ alphaN c N := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact ⟨dTV_nonneg c (tN c N), (prop_3_1_item4_proof hc).1 N hN |>.2⟩
  have h_alpha := (prop_3_1_item2_proof hc).2.2.2.2.1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_alpha ?_ ?_
  · filter_upwards [h_bound] with N hN; exact hN.1
  · filter_upwards [h_bound] with N hN; exact hN.2

lemma tendsto_fdagNormSq_tN {c : ℝ} (hc : ValidC c) :
    Tendsto (fun N => fdagNormSq (Qj c (tN c N))) atTop (𝓝 ⊤) := by
  have htend : Tendsto (fun N => ∑ k ∈ Finset.range N, mP c k ^ 2) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k => sq_nonneg (mP c k))).mp (not_summable_mP_sq hc)
  have heq : ∀ᶠ N in atTop, fdagNormSq (Qj c (tN c N)) = ENNReal.ofReal (∑ k ∈ Finset.range N, mP c k ^ 2) := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [fdagNormSq_Qj_tN hc hN, sum_mP_sq_eq c (by omega)]
  have htop : Tendsto (fun N => ENNReal.ofReal (∑ k ∈ Finset.range N, mP c k ^ 2)) atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp htend
  exact (tendsto_congr' heq).mpr htop

lemma tN_feasible {c Tmax M : ℝ} (hc : ValidC c) {N : ℕ} (hN : 2 ≤ N)
    (hAJ : AJ c N ≤ M) (hSN : SN c N ≤ Tmax) : Feasible c Tmax M (tN c N) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; unfold tN; split_ifs with h <;> [exact d_nonneg hc k; exact le_rfl]
  · exact summable_tN hc N
  · unfold tN; split_ifs with h
    · omega
    · rfl
  · rw [mass_tN hc]; exact SN_pos hc hN
  · rw [mass_tN hc]; exact hSN
  · have hE := (prop_3_1_item3_proof hc hN).2.2.2.1
    rw [hE, ← sum_mP_sq_eq c (by omega)]
    exact ENNReal.ofReal_le_ofReal (by
      have heqAJ := AJ_eq c (by omega : 1 ≤ N)
      have hAJ_le : Real.sqrt (∑ k ∈ Finset.range N, mP c k ^ 2) ≤ M := by rwa [← heqAJ]
      have hpos : 0 ≤ ∑ k ∈ Finset.range N, mP c k ^ 2 :=
        Finset.sum_nonneg (fun k _ => sq_nonneg _)
      have hM_nonneg : 0 ≤ M := le_trans (Real.sqrt_nonneg _) hAJ_le
      calc ∑ k ∈ Finset.range N, mP c k ^ 2
          = (Real.sqrt (∑ k ∈ Finset.range N, mP c k ^ 2)) ^ 2 := (Real.sq_sqrt hpos).symm
        _ ≤ M ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hM_nonneg]; exact hAJ_le))

lemma supLB_pos {c M : ℝ} (hc : ValidC c) (hM : 0 ≤ M) : 0 < supLB c M := by
  have hns : ¬ Summable (fun k => mP c k ^ 2) := not_summable_mP_sq hc
  have htend := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k => sq_nonneg (mP c k))).mp hns
  obtain ⟨J0, hJ0⟩ := eventually_atTop.mp (htend.eventually_gt_atTop (M ^ 2))
  set J := J0 + 2
  have hJ := hJ0 J (by omega)
  have hAJ : M < AJ c J := by
    rw [AJ_eq c (by omega)]
    exact (Real.lt_sqrt hM).mpr hJ
  have hxpos : 0 < (1 / 2 : ℝ) ^ J * max (AJ c J - M) 0 :=
    mul_pos (by positivity) (lt_max_of_lt_left (by linarith))
  set X : Set ℝ := {x : ℝ | ∃ J : ℕ, 2 ≤ J ∧ x = (1 / 2 : ℝ) ^ J * max (AJ c J - M) 0}
  have hddE : energy c (dd c) ≤ ENNReal.ofReal ((max 1 M) ^ 2) := by
    rw [energy_dd, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by
      have : (1 : ℝ) ≤ max 1 M := le_max_left 1 M
      nlinarith)
  have hbdd : BddAbove X := by
    refine ⟨(1 + c / Real.sqrt 3) * mass (dd c) + 1, fun x hx => ?_⟩
    rcases hx with ⟨J', hJ', rfl⟩
    have hM_nonneg' : (0 : ℝ) ≤ max 1 M := le_trans (by linarith : (0 : ℝ) ≤ 1) (le_max_left 1 M)
    have hJ'_ge_1 : 1 ≤ J' := by omega
    have hAJ' := tau_elem_le hc hM_nonneg' (dd_nonneg hc) (dd_summable hc) (by simp [dd]) hddE hJ'_ge_1
    have hcomp : max (AJ c J' - M) 0 ≤ max (AJ c J' - max 1 M) 0 + 1 := by
      rcases le_total (AJ c J' - M) 0 with h0 | h0
      · rw [max_eq_right h0]; positivity
      · rw [max_eq_left h0]
        have : AJ c J' - M ≤ AJ c J' - max 1 M + 1 := by
          rcases le_total 1 M with hm | hm
          · rw [max_eq_right hm]; linarith
          · rw [max_eq_left hm]; linarith
        have : AJ c J' - max 1 M ≤ max (AJ c J' - max 1 M) 0 := le_max_left _ _
        linarith
    calc (1 / 2 : ℝ) ^ J' * max (AJ c J' - M) 0
        ≤ (1 / 2 : ℝ) ^ J' * (max (AJ c J' - max 1 M) 0 + 1) := mul_le_mul_of_nonneg_left hcomp (by positivity)
      _ = (1 / 2 : ℝ) ^ J' * max (AJ c J' - max 1 M) 0 + (1 / 2 : ℝ) ^ J' * 1 := by ring
      _ ≤ (1 + c / Real.sqrt 3) * mass (dd c) + 1 := by
          have hpow : (1 / 2 : ℝ) ^ J' ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
          nlinarith
  have hle : (1 / 2 : ℝ) ^ J * max (AJ c J - M) 0 ≤ sSup X :=
    le_csSup hbdd ⟨J, by omega, rfl⟩
  unfold supLB
  exact lt_of_lt_of_le hxpos hle

/-! ## Ball residual and finite-coordinate estimates -/

lemma sq_summable_of_memlp {f : ℕ → ℝ} (hf : Memℓp f 2) :
    Summable (fun k => f k ^ 2) := by
  have h := (memℓp_gen_iff (p := 2) (by norm_num)).mp hf
  simpa [Real.rpow_two, Real.norm_eq_abs] using h

lemma abs_le_of_sq_tsum_le {f : ℕ → ℝ} (hs : Summable (fun k => f k ^ 2))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∑' k, f k ^ 2 ≤ M ^ 2) (k : ℕ) : |f k| ≤ M := by
  have h := hs.sum_le_tsum {k} (fun i _ => sq_nonneg (f i))
  simp only [Finset.sum_singleton] at h
  exact (sq_le_sq₀ (abs_nonneg _) hM).mp (by simpa using h.trans hb)

lemma fdag_sq_summable {q : ℕ → Bool → ℝ} {M : ℝ}
    (hb : fdagNormSq q ≤ ENNReal.ofReal (M ^ 2)) : Summable (fun k => fdag q k ^ 2) := by
  have h : (∑' k, ((Real.toNNReal (fdag q k ^ 2) : NNReal) : ℝ≥0∞)) ≠ ⊤ := by
    simpa [fdagNormSq, ENNReal.ofReal] using
      (lt_of_le_of_lt hb ENNReal.ofReal_lt_top).ne
  have hs := NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp h)
  exact hs.congr (fun k => by simp [Real.coe_toNNReal _ (sq_nonneg _)])

lemma fdag_sq_tsum_le {q : ℕ → Bool → ℝ} {M : ℝ}
    (hb : fdagNormSq q ≤ ENNReal.ofReal (M ^ 2)) : ∑' k, fdag q k ^ 2 ≤ M ^ 2 := by
  have hs := fdag_sq_summable hb
  unfold fdagNormSq at hb
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => sq_nonneg _) hs] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg M)).mp hb

lemma residual_sq_summable {c M : ℝ} (hc : ValidC c) (hM : 0 ≤ M)
    {f : ℕ → ℝ} (hf : Memℓp f 2) (hb : ∑' k, f k ^ 2 ≤ M ^ 2) :
    Summable (fun k => (p k * mP c k - p k * f k) ^ 2) := by
  have hs := sq_summable_of_memlp hf
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_)
    (p_summable.mul_right ((1 + M) ^ 2))
  have hp := p_pos k
  have hp1 : p k ≤ 1 := by
    simpa [tsum_p] using p_summable.sum_le_tsum {k} (fun i _ => (p_pos i).le)
  have hm := mP_bounds hc k
  have hfk := abs_le_of_sq_tsum_le hs hM hb k
  have hdiff : |mP c k - f k| ≤ 1 + M := by
    calc |mP c k - f k| ≤ |mP c k| + |f k| := abs_sub _ _
      _ ≤ 1 + M := by rw [abs_of_nonpos hm.2]; linarith
  have hsquare : (mP c k - f k) ^ 2 ≤ (1 + M) ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hdiff
  calc (p k * mP c k - p k * f k) ^ 2 = p k ^ 2 * (mP c k - f k) ^ 2 := by ring
    _ ≤ p k ^ 2 * (1 + M) ^ 2 := mul_le_mul_of_nonneg_left hsquare (sq_nonneg _)
    _ ≤ p k * (1 + M) ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

lemma finite_norm_eq (f : ℕ → ℝ) (J : ℕ) :
    ‖(WithLp.toLp 2 (fun i : Fin J => f i) : EuclideanSpace ℝ (Fin J))‖ =
      Real.sqrt (∑ k ∈ Finset.range J, f k ^ 2) := by
  simp only [EuclideanSpace.norm_eq, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun k => f k ^ 2) J

lemma finite_norm_le {f : ℕ → ℝ} (hs : Summable (fun k => f k ^ 2))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∑' k, f k ^ 2 ≤ M ^ 2) (J : ℕ) :
    ‖(WithLp.toLp 2 (fun i : Fin J => f i) : EuclideanSpace ℝ (Fin J))‖ ≤ M := by
  rw [finite_norm_eq]
  exact (Real.sqrt_le_left hM).mpr
    ((hs.sum_le_tsum (Finset.range J) (fun k _ => sq_nonneg _)).trans hb)

lemma residual_finite_lower {c M : ℝ} (hM : 0 ≤ M) {f : ℕ → ℝ}
    (hs : Summable (fun k => f k ^ 2)) (hb : ∑' k, f k ^ 2 ≤ M ^ 2)
    (hr : Summable (fun k => (p k * mP c k - p k * f k) ^ 2))
    {J : ℕ} (hJ : 1 ≤ J) :
    (1 / 2 : ℝ) ^ J * max (AJ c J - M) 0 ≤
      Real.sqrt (∑' k, (p k * mP c k - p k * f k) ^ 2) := by
  let R := Real.sqrt (∑' k, (p k * mP c k - p k * f k) ^ 2)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = ∑' k, (p k * mP c k - p k * f k) ^ 2 :=
    Real.sq_sqrt (tsum_nonneg (fun k => sq_nonneg _))
  let v : EuclideanSpace ℝ (Fin J) := WithLp.toLp 2 (fun i => mP c i - f i)
  have hv2 : ‖v‖ ^ 2 ≤ (2 ^ J * R) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin J, (v i) ^ 2
        ≤ ∑ i : Fin J, ((2 : ℝ) ^ J) ^ 2 * (p i * mP c i - p i * f i) ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          have hi := two_pow_mul_p_ge i.isLt
          have ha : |mP c i - f i| ≤ (2 : ℝ) ^ J * |p i * mP c i - p i * f i| := by
            rw [← mul_sub, abs_mul, abs_of_pos (p_pos i)]
            nlinarith [abs_nonneg (mP c i - f i)]
          have hh := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ (2 : ℝ) ^ J *
            |p i * mP c i - p i * f i|)).mpr ha
          simpa [v, mul_pow] using hh
      _ = ((2 : ℝ) ^ J) ^ 2 * ∑ k ∈ Finset.range J, (p k * mP c k - p k * f k) ^ 2 := by
          rw [← Finset.mul_sum]; congr 1; exact Fin.sum_univ_eq_sum_range (fun k => (p k * mP c k - p k * f k) ^ 2) J
      _ ≤ ((2 : ℝ) ^ J) ^ 2 * R ^ 2 := by
          rw [hR2]
          exact mul_le_mul_of_nonneg_left
            (hr.sum_le_tsum _ (fun k _ => sq_nonneg _)) (sq_nonneg _)
      _ = (2 ^ J * R) ^ 2 := by ring
  have hv : ‖v‖ ≤ 2 ^ J * R := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hv2
  have htri : AJ c J ≤ M + 2 ^ J * R := by
    have ht := norm_add_le (WithLp.toLp 2 (fun i : Fin J => f i) : EuclideanSpace ℝ (Fin J)) v
    have heq : (WithLp.toLp 2 (fun i : Fin J => f i) : EuclideanSpace ℝ (Fin J)) + v =
        WithLp.toLp 2 (fun i : Fin J => mP c i) := by ext i; simp [v]
    rw [heq, finite_norm_eq, ← AJ_eq c hJ] at ht
    exact ht.trans (add_le_add (finite_norm_le hs hM hb J) hv)
  have hm : max (AJ c J - M) 0 ≤ 2 ^ J * R := max_le (by linarith) (by positivity)
  have he : (1 / 2 : ℝ) ^ J * 2 ^ J = 1 := by rw [← mul_pow]; norm_num
  calc (1 / 2 : ℝ) ^ J * max (AJ c J - M) 0 ≤ (1 / 2 : ℝ) ^ J * (2 ^ J * R) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = R := by rw [← mul_assoc, he, one_mul]

lemma residual_values_nonempty (c M : ℝ) :
    {x | ∃ f : ℕ → ℝ, Memℓp f 2 ∧ ∑' k, f k ^ 2 ≤ M ^ 2 ∧
      x = Real.sqrt (∑' k, (p k * mP c k - p k * f k) ^ 2)}.Nonempty := by
  refine ⟨_, (fun _ => 0), ?_, ?_, rfl⟩
  · exact zero_memℓp
  · simpa using sq_nonneg M

lemma supLB_le_deltaM {c M : ℝ} (hc : ValidC c) (hM : 0 ≤ M) : supLB c M ≤ deltaM c M := by
  unfold deltaM
  apply le_csInf (residual_values_nonempty c M)
  rintro x ⟨f, hf, hb, rfl⟩
  unfold supLB
  refine csSup_le ?_ ?_
  · exact ⟨_, 2, le_rfl, rfl⟩
  · rintro y ⟨J, hJ, rfl⟩
    exact residual_finite_lower hM (sq_summable_of_memlp hf) hb
      (residual_sq_summable hc hM hf hb) (by omega)

lemma deltaM_pos {c M : ℝ} (hc : ValidC c) (hM : 0 ≤ M) : 0 < deltaM c M :=
  (supLB_pos hc hM).trans_le (supLB_le_deltaM hc hM)

lemma residual_ge_deltaM {c M : ℝ} {f : ℕ → ℝ} (hf : Memℓp f 2)
    (hb : ∑' k, f k ^ 2 ≤ M ^ 2) :
    deltaM c M ≤ Real.sqrt (∑' k, (p k * mP c k - p k * f k) ^ 2) := by
  unfold deltaM
  refine csInf_le ?_ ⟨f, hf, hb, rfl⟩
  refine ⟨0, ?_⟩
  rintro x ⟨g, hg, hgb, rfl⟩
  exact Real.sqrt_nonneg _

lemma alphaAll_values_nonempty (c M : ℝ) :
    {x | ∃ q, IsLaw q ∧ PicardSolv q ∧ fdagNormSq q ≤ ENNReal.ofReal (M ^ 2) ∧ x = tvd c q}.Nonempty := by
  let q : ℕ → Bool → ℝ := fun k _ => p k / 2
  have hq : IsLaw q := by
    refine ⟨fun k _ => div_nonneg (p_pos k).le (by norm_num), ?_⟩
    convert p_summable.hasSum using 1 <;> simp [q, tsum_p]
  have hsolv : PicardSolv q := by
    refine ⟨fun _ => 0, zero_memℓp, ?_⟩
    intro k; simp [lawMu, q]
  have hdag : ∀ k, fdag q k = 0 := by intro k; simp [fdag, lawMu, q]
  refine ⟨tvd c q, q, hq, hsolv, ?_, rfl⟩
  simp [fdagNormSq, hdag]

lemma lawX_nonneg {q : ℕ → Bool → ℝ} (hq : IsLaw q) (k : ℕ) : 0 ≤ lawX q k :=
  add_nonneg (hq.1 k true) (hq.1 k false)

lemma lawX_mul_fdag {q : ℕ → Bool → ℝ} (hq : IsLaw q) (k : ℕ) :
    lawX q k * fdag q k = lawMu q k := by
  by_cases h : lawX q k = 0
  · have h0 := hq.1 k true
    have h1 := hq.1 k false
    have hm : lawMu q k = 0 := by unfold lawX at h; unfold lawMu; linarith
    simp [fdag, h, hm]
  · simp [fdag, h, mul_div_cancel₀ _ h]

lemma marginal_tv_bound {c : ℝ} (hc : ValidC c) {q : ℕ → Bool → ℝ}
    (hq : IsLaw q) (k : ℕ) : |p k - lawX q k| ≤ tvd c q := by
  classical
  let e := fun i => p i - lawX q i
  let d := fun i => |Pj c i true - q i true| + |Pj c i false - q i false|
  have he : Summable e := p_summable.sub hq.2.summable
  have hd : Summable d := tvd_summable hc hq
  have hsum : ∑' i, e i = 0 := by
    dsimp [e, lawX]
    rw [Summable.tsum_sub p_summable hq.2.summable, tsum_p, hq.2.tsum_eq]; norm_num
  have heb : ∀ i, |e i| ≤ d i := by
    intro i
    have hh := abs_add_le (Pj c i true - q i true) (Pj c i false - q i false)
    have hp : Pj c i true + Pj c i false = p i := a_add_b c i
    dsimp [e, lawX, d]
    convert hh using 2 <;> congr 1 <;> linarith
  have he_rest : Summable (fun i => if i = k then 0 else e i) := by
    refine (he.indicator {i | i ≠ k}).congr (fun i => ?_)
    by_cases hi : i = k <;> simp [hi]
  have hd_rest : Summable (fun i => if i = k then 0 else d i) := by
    refine (hd.indicator {i | i ≠ k}).congr (fun i => ?_)
    by_cases hi : i = k <;> simp [hi]
  have heq := he.tsum_eq_add_tsum_ite k
  have hdq := hd.tsum_eq_add_tsum_ite k
  have habs : |∑' i, if i = k then 0 else e i| ≤ ∑' i, if i = k then 0 else d i := by
    calc |∑' i, if i = k then 0 else e i| ≤ ∑' i, |if i = k then 0 else e i| :=
        norm_tsum_le_tsum_norm he_rest.norm
      _ ≤ ∑' i, if i = k then 0 else d i := by
        apply Summable.tsum_le_tsum _ he_rest.abs hd_rest
        intro i; split_ifs <;> simp_all [heb]
  have heabs : |e k| ≤ ∑' i, if i = k then 0 else d i := by
    have hr : (∑' i, if i = k then 0 else e i) = -e k := by linarith
    simpa [hr] using habs
  have hb := heb k
  change |e k| ≤ (1 / 2) * ∑' i, d i
  linarith

lemma fdag_memlp {q : ℕ → Bool → ℝ} {M : ℝ}
    (hb : fdagNormSq q ≤ ENNReal.ofReal (M ^ 2)) : Memℓp (fdag q) 2 := by
  apply (memℓp_gen_iff (p := 2) (by norm_num)).mpr
  simpa [Real.rpow_two, Real.norm_eq_abs] using fdag_sq_summable hb

lemma residual_tv_upper {c M : ℝ} (hc : ValidC c) (hM : 0 ≤ M)
    {q : ℕ → Bool → ℝ} (hq : IsLaw q)
    (hb : fdagNormSq q ≤ ENNReal.ofReal (M ^ 2)) :
    Real.sqrt (∑' k, (p k * mP c k - p k * fdag q k) ^ 2) ≤ (2 + M) * tvd c q := by
  let d := fun k => |Pj c k true - q k true| + |Pj c k false - q k false|
  have hd : Summable d := tvd_summable hc hq
  have hTV : 0 ≤ tvd c q := tvd_nonneg c q
  have hds : ∑' k, d k = 2 * tvd c q := by unfold tvd; dsimp [d]; ring
  have hmu : ∀ k, |p k * mP c k - lawMu q k| ≤ d k := by
    intro k
    have hh := abs_sub (a c k - q k true) (b c k - q k false)
    have heq : p k * mP c k - lawMu q k = (a c k - q k true) - (b c k - q k false) := by
      unfold a b lawMu; ring
    rw [heq]
    exact hh
  have hfn := fdag_sq_tsum_le hb
  have hfs := fdag_sq_summable hb
  have hfinite : ∀ J : ℕ,
      ‖(WithLp.toLp 2 (fun i : Fin J => p i * mP c i - p i * fdag q i) :
        EuclideanSpace ℝ (Fin J))‖ ≤ (2 + M) * tvd c q := by
    intro J
    let u : EuclideanSpace ℝ (Fin J) := WithLp.toLp 2 (fun i => p i * mP c i - lawMu q i)
    let v : EuclideanSpace ℝ (Fin J) := WithLp.toLp 2 (fun i => (p i - lawX q i) * fdag q i)
    have hu : ‖u‖ ≤ 2 * tvd c q := by
      rw [show u = WithLp.toLp 2 (fun i : Fin J => p i * mP c i - lawMu q i) from rfl,
        finite_norm_eq (fun k => p k * mP c k - lawMu q k) J]
      apply (Real.sqrt_le_left (by positivity)).mpr
      have ha : (∑ k ∈ Finset.range J, |p k * mP c k - lawMu q k|) ≤ 2 * tvd c q := by
        calc ∑ k ∈ Finset.range J, |p k * mP c k - lawMu q k|
            ≤ ∑ k ∈ Finset.range J, d k := Finset.sum_le_sum (fun k _ => hmu k)
          _ ≤ ∑' k, d k := hd.sum_le_tsum _ (fun k _ => by dsimp [d]; positivity)
          _ = 2 * tvd c q := hds
      calc ∑ k ∈ Finset.range J, (p k * mP c k - lawMu q k) ^ 2
          ≤ (∑ k ∈ Finset.range J, |p k * mP c k - lawMu q k|) ^ 2 := by
            simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
              (s := Finset.range J) (fun k _ => abs_nonneg (p k * mP c k - lawMu q k))
        _ ≤ (2 * tvd c q) ^ 2 := (sq_le_sq₀ (Finset.sum_nonneg (fun k _ => abs_nonneg _)) (by positivity)).mpr ha
    have hv : ‖v‖ ≤ M * tvd c q := by
      rw [show v = WithLp.toLp 2 (fun i : Fin J => (p i - lawX q i) * fdag q i) from rfl,
        finite_norm_eq (fun k => (p k - lawX q k) * fdag q k) J]
      apply (Real.sqrt_le_left (by positivity)).mpr
      calc ∑ k ∈ Finset.range J, ((p k - lawX q k) * fdag q k) ^ 2
          ≤ ∑ k ∈ Finset.range J, tvd c q ^ 2 * fdag q k ^ 2 := by
            apply Finset.sum_le_sum
            intro k _
            have hh : (p k - lawX q k) ^ 2 ≤ tvd c q ^ 2 := by
              simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hTV).mpr (marginal_tv_bound hc hq k)
            simpa only [mul_pow] using mul_le_mul_of_nonneg_right hh (sq_nonneg (fdag q k))
        _ = tvd c q ^ 2 * ∑ k ∈ Finset.range J, fdag q k ^ 2 := by rw [Finset.mul_sum]
        _ ≤ tvd c q ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_left
          ((hfs.sum_le_tsum _ (fun k _ => sq_nonneg _)).trans hfn) (sq_nonneg _)
        _ = (M * tvd c q) ^ 2 := by ring
    have heq : u - v = WithLp.toLp 2 (fun i : Fin J => p i * mP c i - p i * fdag q i) := by
      ext i
      change (p i * mP c i - lawMu q i) - (p i - lawX q i) * fdag q i = _
      have hh := lawX_mul_fdag hq i
      dsimp
      nlinarith
    have hh := norm_sub_le u v
    rw [heq] at hh
    nlinarith
  have hr := residual_sq_summable hc hM (fdag_memlp hb) hfn
  apply (Real.sqrt_le_left (by positivity)).mpr
  apply le_of_tendsto hr.hasSum.tendsto_sum_nat
  filter_upwards [] with J
  have hh := hfinite J
  have hh2 := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ (2 + M) * tvd c q)).mpr hh
  rw [finite_norm_eq (fun k => p k * mP c k - p k * fdag q k) J,
    Real.sq_sqrt (Finset.sum_nonneg (fun k _ => sq_nonneg _))] at hh2
  exact hh2

lemma tvd_ge_deltaM {c M : ℝ} (hc : ValidC c) (hM : 0 ≤ M)
    {q : ℕ → Bool → ℝ} (hq : IsLaw q) (hb : fdagNormSq q ≤ ENNReal.ofReal (M ^ 2)) :
    deltaM c M / (2 + M) ≤ tvd c q := by
  rw [div_le_iff₀ (by linarith : 0 < 2 + M)]
  have h := (residual_ge_deltaM (fdag_memlp hb) (fdag_sq_tsum_le hb)).trans
    (residual_tv_upper hc hM hq hb)
  nlinarith

lemma alphaAll_ge_deltaM {c M : ℝ} (hc : ValidC c) (hM : 0 ≤ M) :
    deltaM c M / (2 + M) ≤ alphaAll c M := by
  unfold alphaAll
  apply le_csInf (alphaAll_values_nonempty c M)
  rintro x ⟨q, hq, hsolv, hb, rfl⟩
  exact tvd_ge_deltaM hc hM hq hb

lemma Qj_isLaw {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ}
    (ht : ∀ k, 0 ≤ t k) (hs : Summable t) : IsLaw (Qj c t) := by
  have hT := mass_nonneg ht
  have hden : 0 < 1 + mass t := by linarith
  refine ⟨?_, ?_⟩
  · intro k y
    cases y
    · rw [Qj_false]; exact div_nonneg (b_nonneg hc k) hden.le
    · rw [Qj_true]; exact div_nonneg (add_nonneg (a_nonneg hc k) (ht k)) hden.le
  · have hh : HasSum (fun k => (p k + t k) / (1 + mass t)) 1 := by
      convert (p_summable.hasSum.add hs.hasSum).div_const (1 + mass t) using 1
      simp only [tsum_p]
      exact (div_self hden.ne').symm
    convert hh using 1
    ext k
    rw [Qj_true, Qj_false, ← add_div]
    congr 1
    have hh := a_add_b c k
    linarith

lemma fdag_Qj {c : ℝ} {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (k : ℕ) :
    fdag (Qj c t) k = mQ c t k := by
  have hT := mass_nonneg ht
  have hden : 1 + mass t ≠ 0 := by linarith
  have hpk : p k + t k ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg (p_pos k) (ht k))
  have hX : lawX (Qj c t) k ≠ 0 := by rw [lawX_Qj]; exact div_ne_zero hpk hden
  rw [fdag, if_neg hX, lawMu_Qj, lawX_Qj]
  unfold mQ
  field_simp

lemma fdagNormSq_Qj {c : ℝ} {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) :
    fdagNormSq (Qj c t) = energy c t := by
  unfold fdagNormSq energy
  simp_rw [fdag_Qj ht]

lemma harmonic_tail_identity {N : ℕ} (hN : 2 ≤ N) :
    (∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) + 1)) = (harmonic (N + 1) : ℝ) - 3 / 2 := by
  induction N, hN using Nat.le_induction with
  | base => norm_num [harmonic, Finset.sum_range_succ]
  | succ N hN ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ N + 1), ih, harmonic_succ (N + 1)]
    push_cast
    simp only [Nat.cast_add, Nat.cast_one, one_div]
    ring

lemma norm_growth_asymptotic {c : ℝ} (hc : ValidC c) :
    Tendsto (fun N : ℕ => (1 + c ^ 2 * ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) + 1)) /
      (c ^ 2 * Real.log N)) atTop (𝓝 1) := by
  have hcast : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    obtain ⟨n, hn⟩ := exists_nat_gt b
    filter_upwards [eventually_ge_atTop n] with N hN
    have hh : (n : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hinv : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hcast
  have hnum : Tendsto (fun N : ℕ => 1 + c ^ 2 *
      ((harmonic N : ℝ) - Real.log N + ((N : ℝ) + 1)⁻¹ - 3 / 2)) atTop
      (𝓝 (1 + c ^ 2 * (Real.eulerMascheroniConstant - 3 / 2))) := by
    convert tendsto_const_nhds.add
      (tendsto_const_nhds.mul ((Real.tendsto_harmonic_sub_log.add hinv).sub tendsto_const_nhds)) using 1 <;> simp
  have hden : Tendsto (fun N : ℕ => c ^ 2 * Real.log N) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (sq_pos_of_pos hc.1)
  have hratio := hnum.div_atTop hden
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hfinal := hone.add hratio
  have heq : ∀ᶠ N : ℕ in atTop,
      (1 : ℝ) + (1 + c ^ 2 * ((harmonic N : ℝ) - Real.log N + ((N : ℝ) + 1)⁻¹ - 3 / 2)) /
        (c ^ 2 * Real.log N) =
      (1 + c ^ 2 * ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) + 1)) / (c ^ 2 * Real.log N) := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [harmonic_tail_identity hN, harmonic_succ]
    push_cast
    have hc0 : c ≠ 0 := hc.1.ne'
    have hNreal : (1 : ℝ) < N := by
      have hh : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hlog : Real.log (N : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hNreal)
    field_simp [hc0, hlog]
    <;> ring
  simpa only [add_zero] using hfinal.congr' heq

theorem cor_3_2_proof {c : ℝ} (hc : ValidC c) :
    (∀ N, 2 ≤ N → fdagNormSq (Qj c (tN c N)) =
        ENNReal.ofReal (1 + c ^ 2 * ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) + 1))) ∧
    Tendsto (fun N : ℕ => (1 + c ^ 2 * ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) + 1)) /
        (c ^ 2 * Real.log N)) atTop (𝓝 1) ∧
    Tendsto (fun N => dTV c (tN c N)) atTop (𝓝 0) ∧
    Tendsto (fun N => fdagNormSq (Qj c (tN c N))) atTop (𝓝 ⊤) ∧
    ∀ M, 1 < M → 0 < alphaAll c M := by
  refine ⟨fun N hN => fdagNormSq_Qj_tN hc hN, ?_, tendsto_dTV_tN hc, tendsto_fdagNormSq_tN hc, ?_⟩
  · exact norm_growth_asymptotic hc
  · intro M hM
    exact (div_pos (deltaM_pos hc (by linarith)) (by linarith)).trans_le
      (alphaAll_ge_deltaM hc (by linarith))

theorem prop_3_4_proof {c M : ℝ} (hc : ValidC c) (hM : 0 ≤ M) :
    0 < deltaM c M ∧
    (∀ q, IsLaw q → PicardSolv q → fdagNormSq q ≤ ENNReal.ofReal (M ^ 2) →
      deltaM c M / (2 + M) ≤ tvd c q) ∧
    deltaM c M / (2 + M) ≤ alphaAll c M := by
  exact ⟨deltaM_pos hc hM, fun q hq _ hb => tvd_ge_deltaM hc hM hq hb,
    alphaAll_ge_deltaM hc hM⟩

theorem cor_3_5_proof {c M : ℝ} (hc : ValidC c) (hM : 0 ≤ M) :
    0 < supLB c M ∧ supLB c M / (2 + M) ≤ alphaAll c M ∧
    ∀ Tmax N, 2 ≤ N → AJ c N ≤ M → SN c N ≤ Tmax →
      supLB c M / (2 + M) ≤ alphaMix c Tmax M ∧
      alphaMix c Tmax M ≤ SN c N / (1 + SN c N) ∧ SN c N / (1 + SN c N) < 1 := by
  have hden : 0 < 2 + M := by linarith
  have hlb : supLB c M / (2 + M) ≤ deltaM c M / (2 + M) :=
    div_le_div_of_nonneg_right (supLB_le_deltaM hc hM) hden.le
  refine ⟨supLB_pos hc hM, hlb.trans (alphaAll_ge_deltaM hc hM), ?_⟩
  intro Tmax N hN hAJ hSN
  have hfeas := tN_feasible hc hN hAJ hSN
  have hne : (dTV c '' {t | Feasible c Tmax M t}).Nonempty := ⟨_, Set.mem_image_of_mem _ hfeas⟩
  have hbelow : BddBelow (dTV c '' {t | Feasible c Tmax M t}) := by
    refine ⟨0, ?_⟩
    rintro x ⟨t, ht, rfl⟩
    exact dTV_nonneg c t
  have hlow : deltaM c M / (2 + M) ≤ alphaMix c Tmax M := by
    unfold alphaMix
    apply le_csInf hne
    rintro x ⟨t, ht, rfl⟩
    have hh := tvd_ge_deltaM hc hM (Qj_isLaw hc ht.1 ht.2.1)
      (show fdagNormSq (Qj c t) ≤ ENNReal.ofReal (M ^ 2) by
        rw [fdagNormSq_Qj ht.1]; exact ht.2.2.2.2.2)
    exact hh
  refine ⟨hlb.trans hlow, ?_, ?_⟩
  · have hupper : alphaMix c Tmax M ≤ dTV c (tN c N) :=
      csInf_le hbelow (Set.mem_image_of_mem _ hfeas)
    exact hupper.trans ((prop_3_1_item4_proof hc).1 N hN).2
  · exact (div_lt_one (by linarith [SN_pos hc hN])).mpr (by linarith)

theorem cor_3_6_proof {c : ℝ} (hc : ValidC c) (Q : ℕ → ℕ → Bool → ℝ) (hQ : ∀ j, IsLaw (Q j))
    (hTV : Tendsto (fun j => tvd c (Q j)) atTop (𝓝 0)) (hPic : ∀ j, PicardSolv (Q j)) :
    Tendsto (fun j => fdagNormSq (Q j)) atTop (𝓝 ⊤) := by
  apply ENNReal.tendsto_nhds_top_iff_nat.mpr
  intro n
  let M : ℝ := Real.sqrt (n : ℝ)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hM2 : M ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hsmall : ∀ᶠ j in atTop, tvd c (Q j) < deltaM c M / (2 + M) :=
    hTV.eventually (gt_mem_nhds (div_pos (deltaM_pos hc hM) (by linarith)))
  filter_upwards [hsmall] with j hj
  by_contra h
  have hb : fdagNormSq (Q j) ≤ ENNReal.ofReal (M ^ 2) := by
    rw [hM2, ENNReal.ofReal_natCast]
    exact le_of_not_gt h
  exact (not_lt_of_ge (tvd_ge_deltaM hc hM (hQ j) hb)) hj

lemma square_loss_bound {M x : ℝ} (hM : 0 ≤ M) (hx : |x| ≤ M) :
    (1 - x) ^ 2 ≤ (1 + M) ^ 2 ∧ (1 + x) ^ 2 ≤ (1 + M) ^ 2 := by
  have hminus : |1 - x| ≤ 1 + M := by
    calc |1 - x| ≤ |(1 : ℝ)| + |x| := abs_sub _ _
      _ ≤ 1 + M := by norm_num; exact hx
  have hplus : |1 + x| ≤ 1 + M := by
    calc |1 + x| ≤ |(1 : ℝ)| + |x| := abs_add_le _ _
      _ ≤ 1 + M := by norm_num; exact hx
  constructor
  · simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hminus
  · simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hplus

lemma riskP_summable_of_bounded {c M : ℝ} (hc : ValidC c) (hM : 0 ≤ M)
    {f : ℕ → ℝ} (hf : ∀ k, |f k| ≤ M) :
    Summable (fun k => a c k * (1 - f k) ^ 2 + b c k * (1 + f k) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun k => by
    exact add_nonneg (mul_nonneg (a_nonneg hc k) (sq_nonneg _))
      (mul_nonneg (b_nonneg hc k) (sq_nonneg _))) (fun k => ?_)
      (p_summable.mul_right ((1 + M) ^ 2))
  have hh := square_loss_bound hM (hf k)
  have h1 := mul_le_mul_of_nonneg_left hh.1 (a_nonneg hc k)
  have h2 := mul_le_mul_of_nonneg_left hh.2 (b_nonneg hc k)
  calc a c k * (1 - f k) ^ 2 + b c k * (1 + f k) ^ 2
      ≤ a c k * (1 + M) ^ 2 + b c k * (1 + M) ^ 2 := add_le_add h1 h2
    _ = p k * (1 + M) ^ 2 := by rw [← add_mul, a_add_b]

lemma q_loss_min {q : ℕ → Bool → ℝ} (hq : IsLaw q) (k : ℕ) (x : ℝ) :
    q k true * (1 - fdag q k) ^ 2 + q k false * (1 + fdag q k) ^ 2 ≤
      q k true * (1 - x) ^ 2 + q k false * (1 + x) ^ 2 := by
  have hidentity :
      (q k true * (1 - x) ^ 2 + q k false * (1 + x) ^ 2) -
      (q k true * (1 - fdag q k) ^ 2 + q k false * (1 + fdag q k) ^ 2) =
      lawX q k * (x - fdag q k) ^ 2 +
        2 * (lawX q k * fdag q k - lawMu q k) * (x - fdag q k) := by
    unfold lawX lawMu; ring
  rw [lawX_mul_fdag hq k, sub_self, mul_zero, zero_mul, add_zero] at hidentity
  have hh := mul_nonneg (lawX_nonneg hq k) (sq_nonneg (x - fdag q k))
  linarith

lemma bounded_loss_difference {C A u v : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ C)
    (hv0 : 0 ≤ v) (hv : v ≤ C) : A * (u - v) ≤ |A| * C := by
  calc A * (u - v) ≤ |A * (u - v)| := le_abs_self _
    _ = |A| * |u - v| := abs_mul _ _
    _ ≤ |A| * C := mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)

lemma riskP_comparison {c M : ℝ} (hc : ValidC c) (hM : 0 ≤ M)
    {q : ℕ → Bool → ℝ} (hq : IsLaw q) (hb : fdagNormSq q ≤ ENNReal.ofReal (M ^ 2))
    {g : ℕ → ℝ} (hg : Memℓp g 2) (hgn : ∑' k, g k ^ 2 ≤ M ^ 2) :
    riskP c (fdag q) ≤ riskP c g + 2 * (1 + M) ^ 2 * tvd c q := by
  have hfb : ∀ k, |fdag q k| ≤ M :=
    abs_le_of_sq_tsum_le (fdag_sq_summable hb) hM (fdag_sq_tsum_le hb)
  have hgb : ∀ k, |g k| ≤ M := abs_le_of_sq_tsum_le (sq_summable_of_memlp hg) hM hgn
  have hrf := riskP_summable_of_bounded hc hM hfb
  have hrg := riskP_summable_of_bounded hc hM hgb
  let d := fun k => |Pj c k true - q k true| + |Pj c k false - q k false|
  have hd : Summable d := tvd_summable hc hq
  have hpoint : ∀ k,
      a c k * (1 - fdag q k) ^ 2 + b c k * (1 + fdag q k) ^ 2 ≤
      (a c k * (1 - g k) ^ 2 + b c k * (1 + g k) ^ 2) + (1 + M) ^ 2 * d k := by
    intro k
    have hf := square_loss_bound hM (hfb k)
    have hgg := square_loss_bound hM (hgb k)
    have h1 := bounded_loss_difference (A := a c k - q k true)
      (sq_nonneg (1 - fdag q k)) hf.1 (sq_nonneg (1 - g k)) hgg.1
    have h2 := bounded_loss_difference (A := b c k - q k false)
      (sq_nonneg (1 + fdag q k)) hf.2 (sq_nonneg (1 + g k)) hgg.2
    have hqmin := q_loss_min hq k (g k)
    dsimp [d, Pj]
    nlinarith
  have hh := Summable.tsum_le_tsum hpoint hrf (hrg.add (hd.mul_left ((1 + M) ^ 2)))
  rw [Summable.tsum_add hrg (hd.mul_left ((1 + M) ^ 2)), tsum_mul_left] at hh
  have heq : ∑' k, d k = 2 * tvd c q := by unfold tvd; dsimp [d]; ring
  rw [heq] at hh
  unfold riskP
  nlinarith

theorem prop_3_7_proof {c M : ℝ} (hc : ValidC c) (hM : 0 ≤ M) {q : ℕ → Bool → ℝ} (hq : IsLaw q)
    (hPic : PicardSolv q) (hnorm : fdagNormSq q ≤ ENNReal.ofReal (M ^ 2)) :
    riskP c (fdag q) - sInf {x | ∃ g : ℕ → ℝ, Memℓp g 2 ∧ ∑' k, g k ^ 2 ≤ M ^ 2 ∧
                                  x = riskP c g}
      ≤ 2 * (1 + M) ^ 2 * tvd c q := by
  have hne : {x | ∃ g : ℕ → ℝ, Memℓp g 2 ∧ ∑' k, g k ^ 2 ≤ M ^ 2 ∧
      x = riskP c g}.Nonempty := by
    refine ⟨_, (fun _ => 0), zero_memℓp, ?_, rfl⟩
    simpa using sq_nonneg M
  have hle : riskP c (fdag q) - 2 * (1 + M) ^ 2 * tvd c q ≤
      sInf {x | ∃ g : ℕ → ℝ, Memℓp g 2 ∧ ∑' k, g k ^ 2 ≤ M ^ 2 ∧ x = riskP c g} := by
    apply le_csInf hne
    rintro x ⟨g, hg, hgn, rfl⟩
    have hh := riskP_comparison hc hM hq hnorm hg hgn
    linarith
  linarith

end Picard
