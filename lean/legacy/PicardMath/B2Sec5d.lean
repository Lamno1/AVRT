/-
  PicardMath/B2Sec5d.lean — proof of Theorem 5.11 (marginal-energy equalization and the
  quadratic tail law), following paper_body.md L1363–1384.

  Step 1 (equalization) is the paper's two-coordinate transfer argument, closed by
  Cor 5.7 exactly as in Thm 5.8. Step 2 uses the identity
  `κ = h_n'(t_n) = 2 p_n (1 − m_n)(p_n m_n + t_n)/(p_n + t_n)^3`, which turns every ratio of
  the statement into an explicit expression in `q_n = m_Q(n) → 0` and `m_n = m_P(n) → 0`.
  Step 3 (tail sums) is the generic lemma `tail_ratio`.
-/
import PicardMath.B2Sec5c

open scoped BigOperators ENNReal Topology
open Filter Set

noncomputable section

namespace Picard

/-! ### Step 1: equalization -/

/-- If two strictly inactive coordinates of an optimizer had different marginal energies,
    moving mass from the larger to the smaller would lower the energy at equal D. -/
lemma deriv_le_of_inactive {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    {t : ℕ → ℝ} (hopt : IsOptimal c Tmax M t) {j k : ℕ} (hj1 : 1 ≤ j) (hk1 : 1 ≤ k)
    (hjk : j ≠ k) (hj : t j < mass t * a c j) (hk : t k < mass t * a c k) :
    deriv (hfun c j) (t j) ≤ deriv (hfun c k) (t k) := by
  by_contra hlt
  push Not at hlt
  have hopt' := hopt
  obtain ⟨⟨ht0, hts, ht1, hTpos, hTmax, hE⟩, hmin⟩ := hopt
  have hdj : d c j < t j := thm_5_8_proof hc hM hT hopt' j hj1 hj
  have hpj := p_pos j
  have hpk := p_pos k
  have htj : 0 < t j := lt_of_le_of_lt (d_nonneg hc j) hdj
  -- φ(ε) = h_j(t_j − ε) + h_k(t_k + ε) has derivative h_k' − h_j' < 0 at 0
  have hDj : HasDerivAt (fun ε : ℝ => hfun c j (t j - ε)) (deriv (hfun c j) (t j) * (-1)) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ => t j - ε) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub (t j)
    have h2 : HasDerivAt (hfun c j) (deriv (hfun c j) (t j)) (t j - 0) := by
      rw [sub_zero]
      exact (hasDerivAt_hfun c j (by linarith)).differentiableAt.hasDerivAt
    exact h2.comp 0 h1
  have hDk : HasDerivAt (fun ε : ℝ => hfun c k (t k + ε)) (deriv (hfun c k) (t k) * 1) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ => t k + ε) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (t k)
    have h2 : HasDerivAt (hfun c k) (deriv (hfun c k) (t k)) (t k + 0) := by
      rw [add_zero]
      exact (hasDerivAt_hfun c k (by linarith [ht0 k])).differentiableAt.hasDerivAt
    exact h2.comp 0 h1
  have hφ := (hDj.add hDk).tendsto_slope_zero_right
  have hneg : deriv (hfun c j) (t j) * (-1) + deriv (hfun c k) (t k) * 1 < 0 := by linarith
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < t j ∧ ε < mass t * a c k - t k ∧
      ε⁻¹ • ((hfun c j (t j - (0 + ε)) + hfun c k (t k + (0 + ε)))
        - (hfun c j (t j - 0) + hfun c k (t k + 0))) < 0 := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < t j := nhdsWithin_le_nhds (gt_mem_nhds htj)
    have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < mass t * a c k - t k :=
      nhdsWithin_le_nhds (gt_mem_nhds (by linarith))
    have h4 := hφ.eventually (gt_mem_nhds hneg)
    exact h1.and (h2.and (h3.and h4))
  obtain ⟨ε, hε, hεj, hεk, hslope⟩ := hev.exists
  simp only [zero_add, sub_zero, add_zero, smul_eq_mul] at hslope
  have hΔ : hfun c j (t j - ε) + hfun c k (t k + ε) < hfun c j (t j) + hfun c k (t k) := by
    have := (mul_neg_iff.mp hslope)
    rcases this with ⟨_, h⟩ | ⟨h, _⟩
    · linarith
    · exact absurd h (not_lt.mpr (inv_pos.mpr hε).le)
  -- the transfer u = t − ε e_j + ε e_k
  obtain ⟨u, huj, huk, hun⟩ : ∃ u : ℕ → ℝ, u j = t j - ε ∧ u k = t k + ε ∧
      ∀ n, n ≠ j → n ≠ k → u n = t n :=
    ⟨fun n => if n = j then t j - ε else if n = k then t k + ε else t n,
      by simp, by simp [hjk.symm], fun n h1 h2 => by simp [h1, h2]⟩
  obtain ⟨hus, hum⟩ := tsum_two_point (g := u) hjk hts hun
  have hmu : mass u = mass t := by
    unfold mass at *; rw [hum, huj, huk]; ring
  have hu0 : ∀ n, 0 ≤ u n := by
    intro n
    by_cases h1 : n = j
    · subst h1; rw [huj]; linarith
    · by_cases h2 : n = k
      · subst h2; rw [huk]; linarith [ht0 n]
      · rw [hun n h1 h2]; exact ht0 n
  have hfin : energy c t < ⊤ := lt_of_le_of_lt hE ENNReal.ofReal_lt_top
  obtain ⟨hsq, hEt⟩ := energy_real hfin
  obtain ⟨hsqu, hEu⟩ := tsum_two_point (g := fun n => mQ c u n ^ 2) hjk hsq
    (fun n h1 h2 => by simp only [mQ, hun n h1 h2])
  have hE_lt : ∑' n, mQ c u n ^ 2 < ∑' n, mQ c t n ^ 2 := by
    rw [hEu]
    have e1 : mQ c u j ^ 2 = hfun c j (t j - ε) := by simp only [mQ, hfun, huj]
    have e2 : mQ c t j ^ 2 = hfun c j (t j) := rfl
    have e3 : mQ c u k ^ 2 = hfun c k (t k + ε) := by simp only [mQ, hfun, huk]
    have e4 : mQ c t k ^ 2 = hfun c k (t k) := rfl
    rw [e1, e2, e3, e4]; linarith
  have hEu_le : energy c u ≤ ENNReal.ofReal (M ^ 2) := by
    refine le_trans ?_ hE
    rw [energy_eq_ofReal hsqu, hEt]
    exact ENNReal.ofReal_le_ofReal hE_lt.le
  have hj0 : j ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  have hfeas : Feasible c Tmax M u :=
    ⟨hu0, hus, by rw [hun 0 (Ne.symm hj0) (Ne.symm hk0)]; exact ht1,
      by rw [hmu]; exact hTpos, by rw [hmu]; exact hTmax, hEu_le⟩
  have hHu : H c u ≤ H c t := by
    unfold H
    rw [hmu]
    refine (posterm_summable hc hu0 hus hTpos.le).tsum_le_tsum (fun n => ?_)
      (posterm_summable hc ht0 hts hTpos.le)
    by_cases h1 : n = j
    · subst h1; rw [huj]; exact max_le_max (by linarith) le_rfl
    · by_cases h2 : n = k
      · subst h2; rw [huk, max_eq_right (by linarith)]; exact le_max_right _ _
      · rw [hun n h1 h2]
  have hDu : dTV c u ≤ dTV c t := by
    rw [lemma_4_4_item1_proof hc hu0 hus, lemma_4_4_item1_proof hc ht0 hts]
    unfold D; rw [hmu]
    exact div_le_div_of_nonneg_right hHu (by linarith)
  have huopt : IsOptimal c Tmax M u := ⟨hfeas, fun s hs => le_trans hDu (hmin s hs)⟩
  have hsatu := cor_5_7_proof hc huopt
  have hsat := cor_5_7_proof hc hopt'
  rw [energy_eq_ofReal hsqu] at hsatu
  rw [hEt] at hsat
  have hnn_u : 0 ≤ ∑' n, mQ c u n ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
  have hnn_t : 0 ≤ ∑' n, mQ c t n ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
  have hM2 : (0 : ℝ) ≤ M ^ 2 := sq_nonneg _
  have e_u := (ENNReal.ofReal_eq_ofReal_iff hnn_u hM2).mp hsatu
  have e_t := (ENNReal.ofReal_eq_ofReal_iff hnn_t hM2).mp hsat
  linarith

/-! ### Step 3: generic tail-sum lemma -/

lemma tail_ratio {x : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hx : Tendsto (fun k => x k / (C * (1 / 4 : ℝ) ^ (k + 1))) atTop (𝓝 1)) :
    Tendsto (fun N => (∑' k, x (k + N)) / (C / 3 * (1 / 4 : ℝ) ^ N)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop] at hx ⊢
  intro ε hε
  set e := min (ε / 2) (1 / 2) with he
  have he0 : 0 < e := lt_min (by linarith) (by norm_num)
  have he1 : e ≤ 1 / 2 := min_le_right _ _
  have he2 : e ≤ ε / 2 := min_le_left _ _
  obtain ⟨K, hK⟩ := hx e he0
  refine ⟨K, fun N hN => ?_⟩
  have hg : ∀ k, 0 < C * (1 / 4 : ℝ) ^ (k + 1) := fun k => by positivity
  have hb : ∀ k, K ≤ k → (1 - e) * (C * (1 / 4 : ℝ) ^ (k + 1)) ≤ x k ∧
      x k ≤ (1 + e) * (C * (1 / 4 : ℝ) ^ (k + 1)) := by
    intro k hk
    have h := hK k hk
    rw [Real.dist_eq, abs_lt] at h
    have h1 : x k / (C * (1 / 4 : ℝ) ^ (k + 1)) < 1 + e := by linarith [h.2]
    have h2 : 1 - e < x k / (C * (1 / 4 : ℝ) ^ (k + 1)) := by linarith [h.1]
    rw [div_lt_iff₀ (hg k)] at h1
    rw [lt_div_iff₀ (hg k)] at h2
    exact ⟨h2.le, h1.le⟩
  have hgeo : HasSum (fun k => C * (1 / 4 : ℝ) ^ (k + N + 1)) (C / 3 * (1 / 4 : ℝ) ^ N) := by
    have h := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (C * (1 / 4 : ℝ) ^ (N + 1))
    convert h using 1
    · funext k; rw [show k + N + 1 = (N + 1) + k by ring, pow_add]; ring
    · rw [pow_succ]; norm_num; ring
  have hgs := hgeo.summable
  have hxs : Summable (fun k => x (k + N)) := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (hgs.mul_left (1 + e))
    · have := (hb (k + N) (by omega)).1
      have := hg (k + N)
      nlinarith
    · exact (hb (k + N) (by omega)).2
  have hlo : (1 - e) * (C / 3 * (1 / 4 : ℝ) ^ N) ≤ ∑' k, x (k + N) := by
    rw [← hgeo.tsum_eq, ← tsum_mul_left]
    exact (hgs.mul_left _).tsum_le_tsum (fun k => (hb (k + N) (by omega)).1) hxs
  have hhi : ∑' k, x (k + N) ≤ (1 + e) * (C / 3 * (1 / 4 : ℝ) ^ N) := by
    rw [← hgeo.tsum_eq, ← tsum_mul_left]
    exact hxs.tsum_le_tsum (fun k => (hb (k + N) (by omega)).2) (hgs.mul_left _)
  have hG : 0 < C / 3 * (1 / 4 : ℝ) ^ N := by positivity
  rw [Real.dist_eq, abs_lt]
  constructor
  · have : 1 - e ≤ (∑' k, x (k + N)) / (C / 3 * (1 / 4 : ℝ) ^ N) := by
      rw [le_div_iff₀ hG]; exact hlo
    linarith
  · have : (∑' k, x (k + N)) / (C / 3 * (1 / 4 : ℝ) ^ N) ≤ 1 + e := by
      rw [div_le_iff₀ hG]; exact hhi
    linarith

/-! ### Step 2: coordinate asymptotics -/

lemma tendsto_mQ_zero {c : ℝ} {t : ℕ → ℝ} (hE : energy c t < ⊤) :
    Tendsto (mQ c t) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_abs_mQ_lt hE hε)
  exact ⟨N, fun k hk => by simpa [Real.dist_eq] using hN k hk⟩

lemma quarter_pow_eq (k : ℕ) : (1 / 4 : ℝ) ^ (k + 1) = p k ^ 2 := by
  unfold p; rw [← pow_mul, mul_comm, pow_mul]; norm_num

theorem thm_5_11_proof {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    {t : ℕ → ℝ} (hopt : IsOptimal c Tmax M t) :
    ∃ κ : ℝ, 0 < κ ∧
      (∀ k, 1 ≤ k → t k < mass t * a c k → deriv (hfun c k) (t k) = κ) ∧
      Tendsto (fun k => (t k - d c k) / (κ / 2 * w c k ^ 2)) atTop (𝓝 1) ∧
      Tendsto (fun k => (t k - d c k) / (κ / 2 * (1 / 4 : ℝ) ^ (k + 1))) atTop (𝓝 1) ∧
      Tendsto (fun k => mQ c t k / (κ / 2 * (1 / 2 : ℝ) ^ (k + 1))) atTop (𝓝 1) ∧
      Tendsto (fun k => hfun c k (t k) / (κ ^ 2 / 4 * (1 / 4 : ℝ) ^ (k + 1))) atTop (𝓝 1) ∧
      Tendsto (fun N => (∑' k, hfun c (k + N) (t (k + N))) / (κ ^ 2 / 12 * (1 / 4 : ℝ) ^ N))
        atTop (𝓝 1) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ N in atTop,
        0 < gammaN c Tmax M N - alphaMix c Tmax M ∧
        gammaN c Tmax M N - alphaMix c Tmax M ≤
          (κ / (6 * (1 + mass t)) + ε N) * (1 / 4 : ℝ) ^ N := by
  have hopt' := hopt
  obtain ⟨J0, hJ0⟩ := cor_5_9_proof hc hM hT hopt
  obtain ⟨⟨ht0, hts, ht1, hTpos, hTmax, hE⟩, hmin⟩ := hopt
  set T := mass t
  set J := max J0 1 with hJdef
  have hJ1 : 1 ≤ J := le_max_right _ _
  have hJJ0 : J0 ≤ J := le_max_left _ _
  set κ := deriv (hfun c J) (t J) with hκdef
  have hκ : 0 < κ := deriv_hfun_pos hc J (hJ0 J hJJ0).1
  -- equalization
  have heq : ∀ k, 1 ≤ k → t k < T * a c k → deriv (hfun c k) (t k) = κ := by
    intro k hk hkin
    by_cases hkJ : k = J
    · rw [hkJ]
    have hJin := (hJ0 J hJJ0).2
    exact le_antisymm (deriv_le_of_inactive hc hM hT hopt' hk hJ1 hkJ hkin hJin)
      (deriv_le_of_inactive hc hM hT hopt' hJ1 hk (Ne.symm hkJ) hJin hkin)
  -- the explicit marginal energy on the deep tail
  have hfin : energy c t < ⊤ := lt_of_le_of_lt hE ENNReal.ofReal_lt_top
  have hq : Tendsto (mQ c t) atTop (𝓝 0) := tendsto_mQ_zero hfin
  have hm : Tendsto (mP c) atTop (𝓝 0) := tendsto_mP_zero c
  -- the basic identities, valid for k ≥ J
  have hbase : ∀ k, J ≤ k →
      κ = 2 * p k * (1 - mP c k) * (p k * mP c k + t k) / (p k + t k) ^ 3 ∧
      0 < p k * mP c k + t k ∧ 0 < 1 - mP c k ∧ 0 < p k + t k := by
    intro k hk
    have hdk := (hJ0 k (le_trans hJJ0 hk)).1
    have hp := p_pos k
    have hmb := mP_bounds hc k
    have hpt : 0 < p k + t k := by linarith [ht0 k]
    refine ⟨?_, by rw [p_mul_mP]; linarith, by linarith, hpt⟩
    rw [← heq k (le_trans hJ1 hk) (hJ0 k (le_trans hJJ0 hk)).2, deriv_hfun c k hpt]
  -- each ratio as an explicit function of q = m_Q, m = m_P
  have r3 : ∀ k, J ≤ k → (t k - d c k) / (κ / 2 * w c k ^ 2) = 1 / (1 - mQ c t k) ^ 3 := by
    intro k hk
    obtain ⟨hκk, h1, h2, h3⟩ := hbase k hk
    have hp := p_pos k
    rw [hκk]
    unfold w mQ d
    have e1 : t k - -(p k * mP c k) = p k * mP c k + t k := by ring
    have e2 : p k + -(p k * mP c k) = p k * (1 - mP c k) := by ring
    have e3 : 1 - (p k * mP c k + t k) / (p k + t k) = p k * (1 - mP c k) / (p k + t k) := by
      field_simp; ring
    rw [e1, e2, e3]
    field_simp
  have r4 : ∀ k, J ≤ k → (t k - d c k) / (κ / 2 * (1 / 4 : ℝ) ^ (k + 1))
      = (1 - mP c k) ^ 2 / (1 - mQ c t k) ^ 3 := by
    intro k hk
    obtain ⟨hκk, h1, h2, h3⟩ := hbase k hk
    have hp := p_pos k
    rw [hκk, quarter_pow_eq]
    unfold mQ d
    have e1 : t k - -(p k * mP c k) = p k * mP c k + t k := by ring
    have e3 : 1 - (p k * mP c k + t k) / (p k + t k) = p k * (1 - mP c k) / (p k + t k) := by
      field_simp; ring
    rw [e1, e3]
    field_simp
  have r5 : ∀ k, J ≤ k → mQ c t k / (κ / 2 * (1 / 2 : ℝ) ^ (k + 1))
      = (1 - mP c k) / (1 - mQ c t k) ^ 2 := by
    intro k hk
    obtain ⟨hκk, h1, h2, h3⟩ := hbase k hk
    have hp := p_pos k
    rw [hκk, show (1 / 2 : ℝ) ^ (k + 1) = p k from rfl]
    unfold mQ
    have e3 : 1 - (p k * mP c k + t k) / (p k + t k) = p k * (1 - mP c k) / (p k + t k) := by
      field_simp; ring
    rw [e3]
    field_simp
  have r6 : ∀ k, J ≤ k → hfun c k (t k) / (κ ^ 2 / 4 * (1 / 4 : ℝ) ^ (k + 1))
      = ((1 - mP c k) / (1 - mQ c t k) ^ 2) ^ 2 := by
    intro k hk
    rw [← r5 k hk]
    have : hfun c k (t k) = mQ c t k ^ 2 := rfl
    rw [this, quarter_pow_eq, show (1 / 2 : ℝ) ^ (k + 1) = p k from rfl]
    obtain ⟨-, -, -, -⟩ := hbase k hk
    have hp := p_pos k
    rw [div_pow]; congr 1; ring
  -- the limits
  have L3 : Tendsto (fun k => 1 / (1 - mQ c t k) ^ 3) atTop (𝓝 1) := by
    have := (((tendsto_const_nhds (x := (1 : ℝ))).sub hq).pow 3).inv₀ (by norm_num)
    simpa using this
  have L4 : Tendsto (fun k => (1 - mP c k) ^ 2 / (1 - mQ c t k) ^ 3) atTop (𝓝 1) := by
    have := (((tendsto_const_nhds (x := (1 : ℝ))).sub hm).pow 2).div
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hq).pow 3) (by norm_num)
    rw [show ((1 : ℝ) - 0) ^ 2 / (1 - 0) ^ 3 = 1 by norm_num] at this
    exact this
  have L5 : Tendsto (fun k => (1 - mP c k) / (1 - mQ c t k) ^ 2) atTop (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hm).div
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hq).pow 2) (by norm_num)
    rw [show ((1 : ℝ) - 0) / (1 - 0) ^ 2 = 1 by norm_num] at this
    exact this
  have L6 : Tendsto (fun k => ((1 - mP c k) / (1 - mQ c t k) ^ 2) ^ 2) atTop (𝓝 1) := by
    simpa using L5.pow 2
  have ev : ∀ᶠ k in atTop, J ≤ k := eventually_ge_atTop J
  have T3 : Tendsto (fun k => (t k - d c k) / (κ / 2 * w c k ^ 2)) atTop (𝓝 1) :=
    L3.congr' (by filter_upwards [ev] with k hk; exact (r3 k hk).symm)
  have T4 : Tendsto (fun k => (t k - d c k) / (κ / 2 * (1 / 4 : ℝ) ^ (k + 1))) atTop (𝓝 1) :=
    L4.congr' (by filter_upwards [ev] with k hk; exact (r4 k hk).symm)
  have T5 : Tendsto (fun k => mQ c t k / (κ / 2 * (1 / 2 : ℝ) ^ (k + 1))) atTop (𝓝 1) :=
    L5.congr' (by filter_upwards [ev] with k hk; exact (r5 k hk).symm)
  have T6 : Tendsto (fun k => hfun c k (t k) / (κ ^ 2 / 4 * (1 / 4 : ℝ) ^ (k + 1))) atTop
      (𝓝 1) :=
    L6.congr' (by filter_upwards [ev] with k hk; exact (r6 k hk).symm)
  have T7 := tail_ratio (x := fun k => hfun c k (t k)) (by positivity) T6
  have T7' : Tendsto (fun N => (∑' k, hfun c (k + N) (t (k + N))) / (κ ^ 2 / 12 * (1 / 4 : ℝ) ^ N))
      atTop (𝓝 1) :=
    T7.congr (fun N => by rw [show κ ^ 2 / 4 / 3 = κ ^ 2 / 12 by ring])
  -- the gap
  have TΔ := tail_ratio (x := fun k => t k - d c k) (by positivity) T4
  obtain ⟨J1, hJ1⟩ := prop_5_10_iii_proof hc hM hT hopt'
  set ε : ℕ → ℝ := fun N =>
    (∑' k, (t (k + N) - d c (k + N))) / ((1 + T) * (1 / 4 : ℝ) ^ N) - κ / (6 * (1 + T))
  have hT1 : 0 < 1 + T := by linarith
  have hε : Tendsto ε atTop (𝓝 0) := by
    have h := (TΔ.sub_const 1).const_mul (κ / (6 * (1 + T)))
    rw [sub_self, mul_zero] at h
    refine h.congr (fun N => ?_)
    simp only [ε]
    have h4 : (0 : ℝ) < (1 / 4) ^ N := by positivity
    field_simp
    ring
  refine ⟨κ, hκ, heq, T3, T4, T5, T6, T7', ε, hε, ?_⟩
  filter_upwards [eventually_ge_atTop J1] with N hN
  obtain ⟨-, hgap0, hgap1, -⟩ := hJ1 N hN
  refine ⟨hgap0, le_of_le_of_eq hgap1 ?_⟩
  simp only [ε]
  have hTT : mass t = T := rfl
  rw [hTT, add_sub_cancel]
  generalize (∑' k, (t (k + N) - d c (k + N))) = δ
  have h4 : (0 : ℝ) < (1 / 4) ^ N := by positivity
  field_simp

end Picard
