import PicardMath.H0.ValueFunction

/-! Endpoint behaviour of α* and the divergence consequence of ρ > 0.

* `energy_le_one_eq_dd`: an admissible allocation with energy ≤ 1 is `dd`.
* lower end: α*(1) = D(dd) and α* is continuous at 1 within the domain.
* upper end: α* takes values below any η > 0 on the domain (both when 𝒩(0) < ∞,
  via ε·dd, and when 𝒩(0) = ∞, via tail-only allocations).
* `energy_zero_eq_top_of_rho_pos`: ρ > 0 forces Σ u² = ∞. -/
open scoped BigOperators ENNReal
open Filter Topology Set
noncomputable section
namespace Picard.H0.Model
variable (P : Model)

lemma hfun_zero_zero : P.hfun 0 0 = 1 := by
  rw [P.hfun_zero, P.u_zero]; norm_num

/-- **Step 1.** `𝒩(t) ≤ 1` (with `t ≥ 0`, `t 0 = 0`) forces `t = dd`. -/
theorem energy_le_one_eq_dd {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (htz : t 0 = 0)
    (hE : P.energy t ≤ 1) : t = P.dd := by
  funext k
  by_cases hk : k = 0
  · subst hk; simp [dd, htz]
  · have h2 : ENNReal.ofReal (P.hfun 0 (t 0)) + ENNReal.ofReal (P.hfun k (t k))
        ≤ P.energy t := by
      unfold energy
      have := ENNReal.sum_le_tsum (f := fun j => ENNReal.ofReal (P.hfun j (t j))) {0, k}
      rwa [Finset.sum_pair (Ne.symm hk)] at this
    rw [htz, P.hfun_zero_zero, ENNReal.ofReal_one] at h2
    have h3 : (1 : ℝ≥0∞) + ENNReal.ofReal (P.hfun k (t k)) ≤ 1 + 0 := by
      rw [add_zero]; exact h2.trans hE
    have h4 : ENNReal.ofReal (P.hfun k (t k)) = 0 :=
      nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp h3)
    have h5 : P.hfun k (t k) = 0 :=
      le_antisymm (ENNReal.ofReal_eq_zero.mp h4) (P.hfun_nonneg k _)
    have hp := P.p_pos k
    have hpt : P.p k + t k ≠ 0 := by linarith [ht k]
    unfold hfun at h5
    have h6 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h5
    rw [div_eq_zero_iff] at h6
    rcases h6 with h6 | h6
    · simp only [dd, hk, if_false]; linarith
    · exact absurd h6 hpt

lemma energy_zero_gt_one : 1 < P.energy 0 := by
  have h2 : ENNReal.ofReal (P.hfun 0 0) + ENNReal.ofReal (P.hfun 1 0) ≤ P.energy 0 := by
    unfold energy
    have := ENNReal.sum_le_tsum (f := fun j => ENNReal.ofReal (P.hfun j ((0 : ℕ → ℝ) j)))
      {0, 1}
    rwa [Finset.sum_pair (by norm_num)] at this
  rw [P.hfun_zero_zero, ENNReal.ofReal_one, P.hfun_zero] at h2
  have hu := P.u_pos 1
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (P.u 1 ^ 2) := ENNReal.ofReal_pos.mpr (by positivity)
  exact lt_of_lt_of_le (ENNReal.lt_add_right ENNReal.one_ne_top hpos.ne') h2

lemma one_mem_Dom : (1 : ℝ) ∈ P.Dom :=
  ⟨le_rfl, by rw [one_pow, ENNReal.ofReal_one]; exact P.energy_zero_gt_one⟩

/-- At `M = 1` the only feasible allocation is `dd`, so it is optimal. -/
lemma dd_optimal_one {Tmax : ℝ} (hT : P.S ≤ Tmax) : P.IsOptimal Tmax 1 P.dd := by
  refine ⟨P.dd_feasible le_rfl hT, fun s hs => ?_⟩
  have hE : P.energy s ≤ 1 := by
    have := hs.2.2.2.2.2; rwa [one_pow, ENNReal.ofReal_one] at this
  rw [P.energy_le_one_eq_dd hs.1 hs.2.2.1 hE]

/-- **Step 2 (lower end).** α*(1) = D(dd). -/
theorem alphaMix_one {Tmax : ℝ} (hT : P.S ≤ Tmax) : P.alphaMix Tmax 1 = P.D P.dd :=
  P.alphaMix_eq_D_of_optimal (P.dd_optimal_one hT)

/-- **Step 2 (lower end).** α*(M) → D(dd) as M → 1 within the domain. -/
theorem alphaMix_tendsto_one {Tmax : ℝ} (hT : P.S ≤ Tmax) :
    Tendsto (fun M => P.alphaMix Tmax M) (𝓝[P.Dom] 1) (𝓝 (P.D P.dd)) := by
  have h : Tendsto (fun M => P.alphaMix Tmax M) (𝓝[P.Dom] 1) (𝓝 (P.alphaMix Tmax 1)) :=
    P.alphaMix_continuousOn hT 1 P.one_mem_Dom
  rwa [P.alphaMix_one hT] at h

lemma D_le_mass {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hs : Summable t) : P.D t ≤ mass t := by
  unfold D
  have hT := mass_nonneg ht
  rw [div_le_iff₀ (by linarith)]
  nlinarith [P.H_le_mass ht hs]

/-- Tail-only allocation: `0` on modes `0..N`, exact cancellation beyond. -/
def tail (N : ℕ) : ℕ → ℝ := fun k => if k ≤ N then 0 else P.dd k

lemma tail_nonneg (N k : ℕ) : 0 ≤ P.tail N k := by
  unfold tail; split_ifs
  · exact le_rfl
  · exact P.dd_nonneg k

lemma tail_le (N k : ℕ) : P.tail N k ≤ P.dd k := by
  unfold tail; split_ifs
  · exact P.dd_nonneg k
  · exact le_rfl

lemma tail_summable (N : ℕ) : Summable (P.tail N) :=
  Summable.of_nonneg_of_le (P.tail_nonneg N) (P.tail_le N) P.dd_summable

lemma tail_mass_pos (N : ℕ) : 0 < mass (P.tail N) := by
  have h := (P.tail_summable N).le_tsum (N+1) (fun k _ => P.tail_nonneg N k)
  have : P.tail N (N+1) = P.d (N+1) := by simp [tail, dd]
  rw [this] at h
  exact lt_of_lt_of_le (P.d_pos _) h

lemma tail_mass_le (N : ℕ) : mass (P.tail N) ≤ P.S :=
  (P.tail_summable N).tsum_le_tsum (P.tail_le N) P.dd_summable

lemma exists_tail_mass_lt {η : ℝ} (hη : 0 < η) : ∃ N, mass (P.tail N) < η := by
  set head : ℕ → ℝ → ℝ := fun _ _ => 0
  have hsplit : ∀ N, mass (P.tail N) = P.S - ∑ k ∈ Finset.range (N+1), P.dd k := by
    intro N
    set hd : ℕ → ℝ := fun k => if k ≤ N then P.dd k else 0
    have hsum : ∀ k, P.tail N k + hd k = P.dd k := fun k => by
      simp only [tail, hd]; split_ifs <;> ring
    have hds : Summable hd := Summable.of_nonneg_of_le
      (fun k => by simp only [hd]; split_ifs; exact P.dd_nonneg k; exact le_rfl)
      (fun k => by simp only [hd]; split_ifs; exact le_rfl; exact P.dd_nonneg k) P.dd_summable
    have htot : mass (P.tail N) + ∑' k, hd k = P.S := by
      unfold mass S mass
      rw [← (P.tail_summable N).tsum_add hds]; simp_rw [hsum]
    have hhd : ∑' k, hd k = ∑ k ∈ Finset.range (N+1), P.dd k := by
      rw [tsum_eq_sum (s := Finset.range (N+1))]
      · exact Finset.sum_congr rfl (fun k hk => by
          simp only [hd, Finset.mem_range] at hk ⊢; rw [if_pos (by omega)])
      · intro k hk; simp only [hd, Finset.mem_range] at hk ⊢; rw [if_neg (by omega)]
    linarith
  have hlim : Tendsto (fun n => ∑ k ∈ Finset.range n, P.dd k) atTop (𝓝 P.S) :=
    P.dd_summable.hasSum.tendsto_sum_nat
  obtain ⟨n0, hn0⟩ := (hlim.eventually (lt_mem_nhds (a := P.S - η) (by linarith))).exists_forall_of_atTop
  refine ⟨n0, ?_⟩
  rw [hsplit]
  have := hn0 (n0 + 1) (by omega)
  linarith

lemma tail_energy_lt_top (N : ℕ) : P.energy (P.tail N) < ⊤ := by
  unfold energy
  rw [tsum_eq_sum (s := Finset.range (N+1))]
  · exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)
  · intro k hk
    simp only [Finset.mem_range] at hk
    have hk0 : k ≠ 0 := by omega
    have : P.tail N k = P.d k := by simp [tail, dd, hk0, show ¬ k ≤ N by omega]
    rw [this, P.hfun_d, ENNReal.ofReal_zero]

/-- **Step 3 (upper end).** α* takes values below any `η > 0` on the domain. -/
theorem exists_dom_alphaMix_lt {Tmax : ℝ} (hT : P.S ≤ Tmax) {η : ℝ} (hη : 0 < η) :
    ∃ M ∈ P.Dom, P.alphaMix Tmax M < η := by
  have hS := P.S_pos
  by_cases hinf : P.energy 0 = ⊤
  · -- 𝒩(0) = ∞: tail-only allocations
    obtain ⟨N, hN⟩ := P.exists_tail_mass_lt hη
    set q := P.tail N
    set e := (P.energy q).toReal
    have he : P.energy q = ENNReal.ofReal e :=
      (ENNReal.ofReal_toReal (P.tail_energy_lt_top N).ne).symm
    have he0 : 0 ≤ e := ENNReal.toReal_nonneg
    set M := max 1 (Real.sqrt e)
    have hM1 : 1 ≤ M := le_max_left _ _
    have hMe : e ≤ M ^ 2 := by
      have h1 : Real.sqrt e ≤ M := le_max_right _ _
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg e) h1 2
      rwa [Real.sq_sqrt he0] at h2
    have hMD : M ∈ P.Dom := ⟨hM1, by rw [hinf]; exact ENNReal.ofReal_lt_top⟩
    have hF : P.Feasible Tmax M q :=
      ⟨P.tail_nonneg N, P.tail_summable N, by simp [q, tail], P.tail_mass_pos N,
        (P.tail_mass_le N).trans hT, by rw [he]; exact ENNReal.ofReal_le_ofReal hMe⟩
    refine ⟨M, hMD, ?_⟩
    calc P.alphaMix Tmax M ≤ P.D q := P.alphaMix_le_D hF
      _ ≤ mass q := P.D_le_mass (P.tail_nonneg N) (P.tail_summable N)
      _ < η := hN
  · -- 𝒩(0) < ∞: ε·dd with strictly smaller energy
    have hfin : P.energy 0 < ⊤ := lt_top_iff_ne_top.mpr hinf
    set ε := min (1/2) (η / (2 * P.S))
    have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hη (by linarith))
    have hε1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hεS : ε * P.S < η := by
      have h := min_le_right (1/2 : ℝ) (η / (2 * P.S))
      calc ε * P.S ≤ η / (2 * P.S) * P.S := by nlinarith
        _ = η / 2 := by field_simp
        _ < η := by linarith
    have hq : P.pull 0 ε = fun k => ε * P.dd k := by
      funext k; simp [pull]
    have hlt : P.energy (P.pull 0 ε) < P.energy 0 :=
      P.energy_pull_lt (fun _ => le_rfl) rfl ⟨1, by simp [dd, (P.d_pos 1).ne]⟩ hfin hε0 hε1
    rw [hq] at hlt
    set q : ℕ → ℝ := fun k => ε * P.dd k
    set e := (P.energy q).toReal
    have he : P.energy q = ENNReal.ofReal e :=
      (ENNReal.ofReal_toReal (hlt.trans hfin).ne).symm
    have he1 : 1 ≤ e := by
      have h0 : ENNReal.ofReal (P.hfun 0 (q 0)) ≤ P.energy q :=
        ENNReal.le_tsum (f := fun j => ENNReal.ofReal (P.hfun j (q j))) 0
      have hq0 : q 0 = 0 := by simp [q, dd]
      rw [hq0, P.hfun_zero_zero, ENNReal.ofReal_one, he] at h0
      exact (ENNReal.one_le_ofReal).mp h0
    set M := Real.sqrt e
    have hM1 : 1 ≤ M := by rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt he1
    have hMe : M ^ 2 = e := Real.sq_sqrt (by linarith)
    have hm : mass q = ε * P.S := by unfold mass S mass; rw [tsum_mul_left]
    have hMD : M ∈ P.Dom := ⟨hM1, by rw [hMe, ← he]; exact hlt⟩
    have hF : P.Feasible Tmax M q :=
      ⟨fun k => mul_nonneg hε0.le (P.dd_nonneg k), P.dd_summable.mul_left ε,
        by simp [q, dd], by rw [hm]; positivity, by rw [hm]; nlinarith,
        by rw [hMe, he]⟩
    refine ⟨M, hMD, ?_⟩
    calc P.alphaMix Tmax M ≤ P.D q := P.alphaMix_le_D hF
      _ ≤ mass q := P.D_le_mass hF.1 hF.2.1
      _ = ε * P.S := hm
      _ < η := hεS

/-- **Step 4.** ρ > 0 forces Σ u² = ∞, i.e. 𝒩(0) = ∞. -/
theorem energy_zero_eq_top_of_rho_pos (hρ : 0 < P.rho) : P.energy 0 = ⊤ := by
  apply P.energy_zero_eq_top_of_divergent
  intro hs
  set c := P.rho / (2 + P.rho)
  have hc : 0 < c := div_pos hρ (by linarith)
  have hlow : ∀ k, c ≤ P.u (k+1) := by
    intro k
    have h1 := P.rho_le_ratio k
    unfold ratio at h1
    rw [le_div_iff₀ (P.a_pos (by omega))] at h1
    have hp := P.p_pos (k+1)
    have h2 : P.rho * (1 - P.u (k+1)) ≤ 2 * P.u (k+1) := by
      unfold a d at h1
      by_contra hn; push Not at hn
      nlinarith
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hsq : ∀ k, c ^ 2 ≤ P.u (k+1) ^ 2 := fun k => pow_le_pow_left₀ hc.le (hlow k) 2
  obtain ⟨k, hk⟩ := (hs.tendsto_atTop_zero.eventually
    (gt_mem_nhds (a := c ^ 2) (by positivity))).exists
  linarith [hsq k]

end Picard.H0.Model
