/-
  PicardMath/B2Sec5c.lean — proof of Proposition 5.10 (i)–(iii) (batch 2).

  (iii) uses the TV triangle inequality of the paper (Step 6), in the coordinate form
  `dTV_le_of_removal`: removing nonnegative mass δ = T − T' from an allocation raises
  d_TV by at most δ/(1+T).
-/
import PicardMath.B2Sec5b

open scoped BigOperators ENNReal Topology
open Filter Set

noncomputable section

namespace Picard

/-! ### (i) non-emptiness, compactness, attainment -/

lemma dd_CN {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 ≤ M) (hT : S c ≤ Tmax) {N : ℕ}
    (hN : 1 ≤ N) : CN c Tmax M N (dd c) :=
  ⟨(dd_feasiblePC hc hM hT).1, fun k hk => by simp [dd, show k ≠ 0 by omega]⟩

lemma S_nonneg {c : ℝ} (hc : ValidC c) : 0 ≤ S c := by
  rw [← mass_dd hc]; exact mass_nonneg (dd_nonneg hc)

lemma d_summable {c : ℝ} (hc : ValidC c) : Summable (d c) :=
  Summable.of_nonneg_of_le (d_nonneg hc) (d_le_p hc) p_summable

/-- The box bounding `C_N`. -/
def boxN (c Tmax : ℝ) (N : ℕ) (k : ℕ) : ℝ := if k < N then Tmax else d c k

lemma boxN_summable {c : ℝ} (hc : ValidC c) (Tmax : ℝ) (N : ℕ) : Summable (boxN c Tmax N) := by
  refine (summable_nat_add_iff N).mp ?_
  refine ((summable_nat_add_iff N).mpr (d_summable hc)).congr (fun k => ?_)
  simp [boxN]

lemma CN_box {c Tmax M : ℝ} {N : ℕ} {t : ℕ → ℝ} (ht : CN c Tmax M N t) (k : ℕ) :
    0 ≤ t k ∧ t k ≤ boxN c Tmax N k := by
  obtain ⟨⟨h0, hs, -, -, hT, -⟩, htail⟩ := ht
  refine ⟨h0 k, ?_⟩
  unfold boxN; split_ifs with h
  · exact le_trans (coord_le_mass h0 hs k) hT
  · exact le_of_eq (htail k (not_lt.mp h))

lemma CN_limit {c Tmax M : ℝ} (hc : ValidC c) {N : ℕ} (u : ℕ → ℕ → ℝ)
    (hu : ∀ j, CN c Tmax M N (u j)) :
    ∃ t : ℕ → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ CN c Tmax M N t ∧
      Tendsto (fun j => D c (u (φ j))) atTop (𝓝 (D c t)) ∧
      (∀ j, Summable (fun k => |u (φ j) k - t k|)) ∧
      Tendsto (fun j => ∑' k, |u (φ j) k - t k|) atTop (𝓝 0) := by
  obtain ⟨t, φ, hφ, htF, hcoord, hD, hsum, hl1⟩ :=
    box_limit_feasible hc (boxN_summable hc Tmax N) u (fun j k => CN_box (hu j) k)
      (fun j => (hu j).1)
  refine ⟨t, φ, hφ, ⟨htF, fun k hk => ?_⟩, hD, hsum, hl1⟩
  exact tendsto_nhds_unique (hcoord k)
    (by simp only [(hu _).2 k hk]; exact tendsto_const_nhds)

theorem prop_5_10_i_proof {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    {N : ℕ} (hN : 1 ≤ N) :
    (∃ t, CN c Tmax M N t) ∧ L1SeqCompact {t | CN c Tmax M N t} ∧
    ∃ t, CN c Tmax M N t ∧ dTV c t = gammaN c Tmax M N := by
  refine ⟨⟨dd c, dd_CN hc hM.le hT hN⟩, fun u hu => ?_, ?_⟩
  · obtain ⟨t, φ, hφ, ht, -, hsum, hl1⟩ := CN_limit hc u hu
    exact ⟨t, ht, φ, hφ, hsum, hl1⟩
  · obtain ⟨v, -, hv_lim, hv_mem⟩ := exists_seq_tendsto_sInf (S := dTV c '' {t | CN c Tmax M N t})
      ⟨_, dd c, dd_CN hc hM.le hT hN, rfl⟩ (dTV_bddBelow c _)
    choose u hu huv using hv_mem
    obtain ⟨t, φ, hφ, ht, hD, -, -⟩ := CN_limit hc u hu
    refine ⟨t, ht, ?_⟩
    rw [lemma_4_4_item1_proof hc ht.1.1 ht.1.2.1]
    refine tendsto_nhds_unique hD ?_
    have : Tendsto (fun j => v (φ j)) atTop (𝓝 (gammaN c Tmax M N)) :=
      hv_lim.comp hφ.tendsto_atTop
    refine this.congr (fun j => ?_)
    rw [← huv (φ j), lemma_4_4_item1_proof hc (hu _).1.1 (hu _).1.2.1]

/-! ### (ii) strict gap -/

lemma alphaMix_le_gammaN {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    {N : ℕ} (hN : 1 ≤ N) : alphaMix c Tmax M ≤ gammaN c Tmax M N :=
  csInf_le_csInf (dTV_bddBelow c _) ⟨_, dd c, dd_CN hc hM.le hT hN, rfl⟩
    (image_mono (fun s hs => hs.1))

theorem prop_5_10_ii_proof {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    {N : ℕ} (hN : 1 ≤ N) : alphaMix c Tmax M < gammaN c Tmax M N := by
  refine lt_of_le_of_ne (alphaMix_le_gammaN hc hM hT hN) (fun heq => ?_)
  obtain ⟨-, -, t, ht, htv⟩ := prop_5_10_i_proof hc hM hT hN
  have hopt : IsOptimal c Tmax M t := by
    refine ⟨ht.1, fun s hs => ?_⟩
    rw [htv, ← heq]
    exact csInf_le (dTV_bddBelow c _) ⟨s, hs, rfl⟩
  obtain ⟨J, hJ⟩ := cor_5_9_proof hc hM hT hopt
  have h1 := (hJ (max J N) (le_max_left _ _)).1
  rw [ht.2 _ (le_max_right _ _)] at h1
  exact lt_irrefl _ h1

/-! ### (iii) tail completion -/

/-- Coordinate TV triangle inequality. -/
lemma coord_tri {A B x y T Ts : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hy : 0 ≤ y) (hyx : y ≤ x)
    (hTs : 0 ≤ Ts) (hTT : Ts ≤ T) :
    (|y - Ts * A| + Ts * B) / (1 + Ts) ≤ (|x - T * A| + T * B) / (1 + T) +
      ((x - y) / (1 + T) + (A + y) * (T - Ts) / ((1 + T) * (1 + Ts))) := by
  have hU : 0 < 1 + T := by linarith
  have hV : 0 < 1 + Ts := by linarith
  have e1 : |y - Ts * A| / (1 + Ts) = |(A + y) / (1 + Ts) - A| := by
    rw [show (A + y) / (1 + Ts) - A = (y - Ts * A) / (1 + Ts) by field_simp; ring, abs_div,
      abs_of_pos hV]
  have e2 : |x - T * A| / (1 + T) = |(A + x) / (1 + T) - A| := by
    rw [show (A + x) / (1 + T) - A = (x - T * A) / (1 + T) by field_simp; ring, abs_div,
      abs_of_pos hU]
  have h3 : |(A + y) / (1 + Ts) - A| ≤ |(A + y) / (1 + Ts) - (A + x) / (1 + T)|
      + |(A + x) / (1 + T) - A| := abs_sub_le _ _ _
  have e4 : (A + y) / (1 + Ts) - (A + x) / (1 + T)
      = (A + y) * (T - Ts) / ((1 + T) * (1 + Ts)) - (x - y) / (1 + T) := by
    field_simp; ring
  have hP : 0 ≤ (A + y) * (T - Ts) / ((1 + T) * (1 + Ts)) := by
    apply div_nonneg _ (by positivity); nlinarith
  have hQ : 0 ≤ (x - y) / (1 + T) := div_nonneg (by linarith) hU.le
  have h5 : |(A + y) / (1 + Ts) - (A + x) / (1 + T)|
      ≤ (x - y) / (1 + T) + (A + y) * (T - Ts) / ((1 + T) * (1 + Ts)) := by
    rw [e4, abs_le]; constructor <;> linarith
  have h6 : Ts * B / (1 + Ts) ≤ T * B / (1 + T) := by
    rw [div_le_div_iff₀ hV hU]; nlinarith [mul_nonneg hB (sub_nonneg.mpr hTT)]
  rw [add_div, add_div, e1, e2]
  linarith

lemma dTV_eq_tsum {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hs : Summable t) :
    dTV c t = (1 / 2) * ∑' k, (|t k - mass t * a c k| + mass t * b c k) / (1 + mass t) := by
  unfold dTV; simp_rw [tv_term hc ht hs]

lemma tv_summable {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ} (hs : Summable t) :
    Summable (fun k => (|t k - mass t * a c k| + mass t * b c k) / (1 + mass t)) :=
  (((hs.sub ((a_summable hc).mul_left _)).abs).add ((b_summable hc).mul_left _)).div_const _

/-- Removing nonnegative mass raises d_TV by at most `(T − T')/(1+T)` (paper Step 6). -/
lemma dTV_le_of_removal {c : ℝ} (hc : ValidC c) {t s : ℕ → ℝ} (ht0 : ∀ k, 0 ≤ t k)
    (hts : Summable t) (hs0 : ∀ k, 0 ≤ s k) (hss : Summable s) (hle : ∀ k, s k ≤ t k) :
    dTV c s ≤ dTV c t + (mass t - mass s) / (1 + mass t) := by
  set T := mass t
  set Ts := mass s
  have hTs0 : 0 ≤ Ts := mass_nonneg hs0
  have hTT : Ts ≤ T := hss.tsum_le_tsum hle hts
  have hU : 0 < 1 + T := by linarith
  have hV : 0 < 1 + Ts := by linarith
  set δ := T - Ts
  have hδ : 0 ≤ δ := by simp only [δ]; linarith
  set e : ℕ → ℝ := fun k => (t k - s k) / (1 + T) + (a c k + s k) * δ / ((1 + T) * (1 + Ts))
  have he : Summable e :=
    ((hts.sub hss).div_const _).add ((((a_summable hc).add hss).mul_right δ).div_const _)
  have hsum_e : ∑' k, e k = δ / (1 + T) + (piPlus c + Ts) * δ / ((1 + T) * (1 + Ts)) := by
    simp only [e]
    rw [((hts.sub hss).div_const _).tsum_add ((((a_summable hc).add hss).mul_right δ).div_const _),
      tsum_div_const, tsum_div_const, hts.tsum_sub hss, tsum_mul_right,
      (a_summable hc).tsum_add hss]
    rfl
  have hpi : piPlus c ≤ 1 / 2 := piPlus_le_half hc
  have hsum_e_le : ∑' k, e k ≤ 2 * (δ / (1 + T)) := by
    rw [hsum_e]
    have : (piPlus c + Ts) * δ / ((1 + T) * (1 + Ts)) ≤ δ / (1 + T) := by
      rw [div_le_div_iff₀ (by positivity) hU]
      have : (piPlus c + Ts) * δ ≤ (1 + Ts) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ
      nlinarith
    linarith
  rw [dTV_eq_tsum hc hs0 hss, dTV_eq_tsum hc ht0 hts]
  have hpt : ∀ k, (|s k - Ts * a c k| + Ts * b c k) / (1 + Ts)
      ≤ (|t k - T * a c k| + T * b c k) / (1 + T) + e k := fun k =>
    coord_tri (a_nonneg hc k) (b_nonneg hc k) (hs0 k) (hle k) hTs0 hTT
  have h1 := (tv_summable hc hss).tsum_le_tsum hpt ((tv_summable hc hts).add he)
  rw [(tv_summable hc hts).tsum_add he] at h1
  have : δ / (1 + T) = (T - Ts) / (1 + T) := rfl
  rw [← this]
  linarith

lemma tsum_p_shift (N : ℕ) : ∑' k, p (k + N) = (1 / 2 : ℝ) ^ N := by
  have : (fun k => p (k + N)) = fun k => (1 / 2 : ℝ) ^ (N + 1) * (1 / 2) ^ k := by
    funext k; unfold p; rw [← pow_add]; ring_nf
  rw [this, tsum_mul_left, tsum_geometric_two]
  rw [pow_succ]; ring

lemma a_le_half_p {c : ℝ} (hc : ValidC c) (k : ℕ) : a c k ≤ p k / 2 := by
  have := mP_bounds hc k; have := p_pos k; unfold a; nlinarith

theorem prop_5_10_iii_proof {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    {t : ℕ → ℝ} (hopt : IsOptimal c Tmax M t) :
    ∃ J : ℕ, ∀ N, J ≤ N →
      Summable (fun k => t (k + N) - d c (k + N)) ∧
      0 < gammaN c Tmax M N - alphaMix c Tmax M ∧
      gammaN c Tmax M N - alphaMix c Tmax M ≤
        (∑' k, (t (k + N) - d c (k + N))) / (1 + mass t) ∧
      (∑' k, (t (k + N) - d c (k + N))) / (1 + mass t) ≤ Tmax * (1 / 2) ^ (N + 1) := by
  obtain ⟨J0, hJ0⟩ := cor_5_9_proof hc hM hT hopt
  obtain ⟨⟨ht0, hts, ht1, hTpos, hTmax, hE⟩, hmin⟩ := hopt
  set T := mass t
  refine ⟨max J0 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNJ : J0 ≤ N := le_trans (le_max_left _ _) hN
  have hts' : Summable (fun k => t (k + N)) := (summable_nat_add_iff N).mpr hts
  have hds' : Summable (fun k => d c (k + N)) := (summable_nat_add_iff N).mpr (d_summable hc)
  have hsum : Summable (fun k => t (k + N) - d c (k + N)) := hts'.sub hds'
  set δ := ∑' k, (t (k + N) - d c (k + N)) with hδdef
  have hδ0 : 0 ≤ δ := tsum_nonneg (fun k => by
    linarith [(hJ0 (k + N) (by omega)).1])
  -- the tail completion
  set tN : ℕ → ℝ := fun k => if k < N then t k else d c k with htN
  have htN0 : ∀ k, 0 ≤ tN k := fun k => by
    simp only [tN]; split_ifs
    · exact ht0 k
    · exact d_nonneg hc k
  have htNs : Summable tN := by
    refine (summable_nat_add_iff N).mp (hds'.congr (fun k => ?_))
    simp [tN]
  have htNle : ∀ k, tN k ≤ t k := fun k => by
    simp only [tN]; split_ifs with h
    · exact le_rfl
    · exact (hJ0 k (by omega)).1.le
  have hmassN : mass tN = T - δ := by
    have h1 := Summable.sum_add_tsum_nat_add N hts
    have h2 := Summable.sum_add_tsum_nat_add N htNs
    have e1 : ∑ i ∈ Finset.range N, tN i = ∑ i ∈ Finset.range N, t i :=
      Finset.sum_congr rfl (fun i hi => by simp [tN, Finset.mem_range.mp hi])
    have e2 : ∑' i, tN (i + N) = ∑' i, d c (i + N) := by
      congr 1; funext i; simp [tN]
    unfold mass
    rw [← h2, e1, e2]
    change _ = ∑' k, t k - δ
    rw [← h1, hδdef, hts'.tsum_sub hds']
    ring
  have hEN : energy c tN ≤ energy c t := by
    unfold energy
    refine ENNReal.tsum_le_tsum (fun k => ?_)
    by_cases h : k < N
    · simp [mQ, tN, h]
    · have : mQ c tN k = 0 := by
        simp only [mQ, tN, if_neg h, p_mul_mP, neg_add_cancel, zero_div]
      rw [this]; simp
  have hENle : energy c tN ≤ ENNReal.ofReal (M ^ 2) := le_trans hEN hE
  have hCN : CN c Tmax M N tN := by
    refine ⟨⟨htN0, htNs, by simp [tN, show 0 < N by omega, ht1],
      mass_pos_of_energy_lt_top hc htN0 htNs (lt_of_le_of_lt hENle ENNReal.ofReal_lt_top),
      by rw [hmassN]; linarith, hENle⟩, fun k hk => by simp [tN, not_lt.mpr hk]⟩
  have hgap := dTV_le_of_removal hc ht0 hts htN0 htNs htNle
  rw [hmassN, show T - (T - δ) = δ by ring] at hgap
  have hγ : gammaN c Tmax M N ≤ dTV c tN := csInf_le (dTV_bddBelow c _) ⟨tN, hCN, rfl⟩
  have hα : alphaMix c Tmax M = dTV c t :=
    alphaMix_eq_of_optimal ⟨⟨ht0, hts, ht1, hTpos, hTmax, hE⟩, hmin⟩
  refine ⟨hsum, by linarith [prop_5_10_ii_proof hc hM hT hN1], by rw [hα]; linarith, ?_⟩
  -- the geometric bound
  have hδle : δ ≤ T * (1 / 2) ^ (N + 1) := by
    calc δ ≤ ∑' k, T * (p (k + N) / 2) := by
          refine hsum.tsum_le_tsum (fun k => ?_) ((hts'.mul_left 0).add
            ((((summable_nat_add_iff N).mpr p_summable).div_const 2).mul_left T) |>.congr
            (fun k => by ring))
          have h := hJ0 (k + N) (by omega)
          have := mul_le_mul_of_nonneg_left (a_le_half_p hc (k + N)) hTpos.le
          linarith [d_nonneg hc (k + N)]
      _ = T * (1 / 2) ^ (N + 1) := by
          rw [tsum_mul_left, tsum_div_const, tsum_p_shift, pow_succ]; ring
  have hTpow : T * (1 / 2 : ℝ) ^ (N + 1) ≤ Tmax * (1 / 2) ^ (N + 1) :=
    mul_le_mul_of_nonneg_right hTmax (by positivity)
  calc δ / (1 + T) ≤ δ := div_le_self hδ0 (by linarith)
    _ ≤ Tmax * (1 / 2) ^ (N + 1) := le_trans hδle hTpow

end Picard
