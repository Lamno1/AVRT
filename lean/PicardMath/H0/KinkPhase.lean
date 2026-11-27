import PicardMath.H0.Threshold
import PicardMath.H0.Inactive

/-! B2′: the kink-only phase just below the threshold M_c, for EVERY optimizer.

Hypothesis `0 < ρ < min(S, ρ_∞)` is encoded as `0 < ρ`, `ρ < S` and the eventual gap
`∃ γ > 0, ∃ N, ∀ n ≥ N, ρ + γ ≤ r_{n+1}`, which is exactly `ρ < liminf r_n` read in the
extended reals (so the case r_n → ∞ is included, where Mathlib's real `liminf` is junk).

No implicit function theorem: the energy is compensated by an explicit second
coordinate, as in L6 (`quadratic_compensation`). No uniqueness: the contradiction runs
along a subsequence given by Lemma C. -/
open scoped BigOperators ENNReal
open Filter Topology Set
set_option maxHeartbeats 1000000
noncomputable section
namespace Picard.H0.Model
variable (P : Model)

lemma d_le_p (k : ℕ) : P.d k ≤ P.p k := by
  unfold d; nlinarith [P.p_pos k, P.u_le_one k]

/-- Raising an over-cancelled coordinate by ε costs at most `4ε(x − d + ε)/p²` energy. -/
lemma hfun_up_over (k : ℕ) {x ε : ℝ} (hdx : P.d k ≤ x) (hε : 0 ≤ ε) :
    P.hfun k (x + ε) ≤ P.hfun k x + 4 * ε * (x - P.d k + ε) / P.p k ^ 2 := by
  have hp := P.p_pos k
  have hd := P.d_pos k
  have hdp := P.d_le_p k
  set p := P.p k
  set d := P.d k
  have hq0 : 0 < p + x := by linarith
  have hq1 : 0 < p + (x + ε) := by linarith
  set g0 := (x - d) / (p + x) with hg0
  set g1 := (x + ε - d) / (p + (x + ε)) with hg1
  have e0 : P.hfun k x = g0 ^ 2 := rfl
  have e1 : P.hfun k (x + ε) = g1 ^ 2 := rfl
  have hg0n : 0 ≤ g0 := div_nonneg (by linarith) hq0.le
  have hg1n : 0 ≤ g1 := div_nonneg (by linarith) hq1.le
  have hg0b : g0 ≤ (x - d) / p := div_le_div_of_nonneg_left (by linarith) hp (by linarith)
  have hg1b : g1 ≤ (x + ε - d) / p := div_le_div_of_nonneg_left (by linarith) hp (by linarith)
  have hdiff : g1 - g0 ≤ 2 * ε / p := by
    rw [hg0, hg1, div_sub_div _ _ hq1.ne' hq0.ne']
    have key : (x + ε - d) * (p + x) - (p + (x + ε)) * (x - d) = ε * (p + d) := by ring
    rw [key, div_le_div_iff₀ (by positivity) hp]
    have h2 : (p + d) * p ≤ 2 * ((p + (x + ε)) * (p + x)) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hε]
  have hsum : g1 + g0 ≤ (2 * (x - d) + ε) / p := by
    calc g1 + g0 ≤ (x + ε - d) / p + (x - d) / p := add_le_add hg1b hg0b
      _ = (2 * (x - d) + ε) / p := by ring
  have hprod : (g1 - g0) * (g1 + g0) ≤ (2 * ε / p) * ((2 * (x - d) + ε) / p) :=
    mul_le_mul hdiff hsum (by linarith) (by positivity)
  have hlast : (2 * ε / p) * ((2 * (x - d) + ε) / p) ≤ 4 * ε * (x - d + ε) / p ^ 2 := by
    rw [div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  rw [e0, e1]
  nlinarith [hprod, hlast]

/-- Compensation for a strictly inactive, over-cancelled coordinate `j`: raise `j` by ε
(it stays strictly inactive) and an under-cancelled donor `k` by η = cε to repay the
energy. If `8θ(1+T)(p_k+d_k)² < H p_j² (d_k − t_k)` with `t_j − d_j ≤ θ`, then D drops. -/
theorem over_inactive_compensation {Tmax M : ℝ} {t : ℕ → ℝ}
    (htF : P.Feasible Tmax M t) (hslack : mass t < Tmax)
    {j k : ℕ} (hj0 : j ≠ 0) (hk0 : k ≠ 0) (hdj : P.d j ≤ t j)
    (hji : t j < mass t * P.a j) (hkd : t k < P.d k)
    {θ : ℝ} (hθ : 0 < θ) (hΔ : t j - P.d j ≤ θ)
    (hcond : 8 * θ * (1 + mass t) * (P.p k + P.d k) ^ 2 <
      P.H t * P.p j ^ 2 * (P.d k - t k)) :
    ∃ w, P.Feasible Tmax M w ∧ P.D w < P.D t := by
  obtain ⟨ht0, hts, ht1, hTpos, _, hE⟩ := htF
  have hfin : P.energy t < ⊤ := lt_of_le_of_lt hE ENNReal.ofReal_lt_top
  obtain ⟨hsq, hEt⟩ := P.energy_real hfin
  have hH := P.H_pos ht0 hts hTpos
  have hjk : j ≠ k := by intro h; rw [h] at hdj; linarith
  have hpj := P.p_pos j
  have hpk := P.p_pos k
  have hdk := P.d_pos k
  have htk := ht0 k
  set T := mass t with hTdef
  have hT1 : (0 : ℝ) < 1 + T := by linarith
  set κ := (P.d k - t k) / (P.p k + P.d k) ^ 2 with hκ
  have hκpos : 0 < κ := div_pos (by linarith) (by positivity)
  set c := 8 * θ / (P.p j ^ 2 * κ) with hc
  have hcpos : 0 < c := div_pos (by linarith) (by positivity)
  have hcκ : c * κ = 8 * θ / P.p j ^ 2 := by
    rw [hc]; field_simp
  -- c (1 + T) < H
  have hgk : 0 < P.d k - t k := by linarith
  have hcT : c * (1 + T) < P.H t := by
    have hden : 0 < P.p j ^ 2 * (P.d k - t k) := by positivity
    have e : c * (1 + T) =
        8 * θ * (1 + T) * (P.p k + P.d k) ^ 2 / (P.p j ^ 2 * (P.d k - t k)) := by
      rw [hc, hκ]; field_simp
    rw [e, div_lt_iff₀ hden]
    have : P.H t * P.p j ^ 2 * (P.d k - t k) = P.H t * (P.p j ^ 2 * (P.d k - t k)) := by ring
    linarith
  obtain ⟨ε, hε, hε1, hε2, hε3, hε4, -⟩ := exists_small (x₁ := θ)
    (x₂ := T * P.a j - t j) (x₃ := (P.d k - t k) / c) (x₄ := (Tmax - T) / (1 + c))
    (x₅ := 1) hθ (by linarith) (div_pos (by linarith) hcpos)
    (div_pos (by linarith) (by linarith)) one_pos
  set η := c * ε with hηdef
  have hη : 0 < η := mul_pos hcpos hε
  have hηk : η ≤ P.d k - t k := by
    have := (lt_div_iff₀ hcpos).mp hε3; rw [hηdef]; linarith [mul_comm c ε]
  have hεη : ε + η < Tmax - T := by
    have := (lt_div_iff₀ (by linarith : (0:ℝ) < 1 + c)).mp hε4
    rw [hηdef]; nlinarith
  obtain ⟨w, hwj, hwk, hwn⟩ : ∃ w : ℕ → ℝ, w j = t j + ε ∧ w k = t k + η ∧
      ∀ n, n ≠ j → n ≠ k → w n = t n :=
    ⟨fun n => if n = j then t j + ε else if n = k then t k + η else t n,
      by simp, by simp [hjk.symm], fun n h1 h2 => by simp [h1, h2]⟩
  obtain ⟨hws, hwm⟩ := tsum_two_point (g := w) hjk hts hwn
  have hmw : mass w = T + ε + η := by
    rw [hTdef]; unfold mass; rw [hwm, hwj, hwk]; ring
  have hw0 : ∀ n, 0 ≤ w n := by
    intro n
    by_cases h1 : n = j
    · subst h1; rw [hwj]; linarith [ht0 n]
    · by_cases h2 : n = k
      · subst h2; rw [hwk]; linarith
      · rw [hwn n h1 h2]; exact ht0 n
  have hEw : P.energy w ≤ ENNReal.ofReal (M ^ 2) := by
    obtain ⟨hsqw, hEw⟩ := tsum_two_point (g := fun n => P.hfun n (w n)) hjk hsq
      (fun n h1 h2 => by simp only [hwn n h1 h2])
    refine le_trans ?_ hE
    rw [P.energy_eq_ofReal hsqw, hEw, hEt]
    apply ENNReal.ofReal_le_ofReal
    rw [hwj, hwk]
    have hjb := P.hfun_up_over j hdj hε.le
    have hkb := P.hfun_decrease k htk hη.le (by linarith)
    have hjb' : 4 * ε * (t j - P.d j + ε) / P.p j ^ 2 ≤ ε * (8 * θ / P.p j ^ 2) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
      nlinarith
    have hkb' : η * (P.d k - t k) / (P.p k + P.d k) ^ 2 = ε * (8 * θ / P.p j ^ 2) := by
      rw [mul_div_assoc, ← hκ, hηdef, mul_comm c ε, mul_assoc, hcκ]
    linarith
  have hfeas : P.Feasible Tmax M w :=
    ⟨hw0, hws, by rw [hwn 0 (Ne.symm hj0) (Ne.symm hk0)]; exact ht1,
      by rw [hmw]; linarith, by rw [hmw]; linarith, hEw⟩
  refine ⟨w, hfeas, ?_⟩
  have st := P.posterm_summable ht0 hts hTpos.le
  have sk : Summable (fun n => if n = k then η else (0 : ℝ)) :=
    summable_of_ne_finset_zero (s := {k}) (fun n hn => by
      rw [Finset.mem_singleton] at hn; simp [hn])
  have hpt : ∀ n, max (w n - (T + ε + η) * P.a n) 0
      ≤ max (t n - T * P.a n) 0 + (if n = k then η else 0) := by
    intro n
    have han := P.a_nonneg n
    by_cases h1 : n = j
    · subst h1
      rw [hwj, ite_eq_right hjk, add_zero, max_eq_right (by nlinarith)]
      exact le_max_right _ _
    · by_cases h2 : n = k
      · subst h2
        rw [hwk, ite_eq_left rfl]
        calc max (t n + η - (T + ε + η) * P.a n) 0
            ≤ max (t n - T * P.a n + η) 0 := max_le_max (by nlinarith) le_rfl
          _ ≤ _ := max_add_le_max_add hη.le
      · rw [hwn n h1 h2, ite_eq_right h2, add_zero]
        exact max_le_max (by nlinarith) le_rfl
  have hHw : P.H w ≤ P.H t + η := by
    unfold H
    rw [hmw]
    calc ∑' n, max (w n - (T + ε + η) * P.a n) 0
        ≤ ∑' n, (max (t n - T * P.a n) 0 + if n = k then η else 0) :=
          (P.posterm_summable hw0 hws (by linarith)).tsum_le_tsum hpt (st.add sk)
      _ = ∑' n, max (t n - T * P.a n) 0 + η := by
          rw [st.tsum_add sk, tsum_ite_eq]
  unfold D
  rw [hmw]
  have hηT : η * (1 + T) < P.H t * ε := by
    rw [hηdef]; nlinarith [mul_lt_mul_of_pos_right hcT hε]
  calc P.H w / (1 + (T + ε + η)) ≤ (P.H t + η) / (1 + (T + ε + η)) :=
        div_le_div_of_nonneg_right hHw (by linarith)
    _ < P.H t / (1 + T) := by
        rw [div_lt_div_iff₀ (by linarith) hT1]; nlinarith

/-! ### Data-only preliminaries for B2′ -/

/-- A uniform gap above ρ among the ratios: every ratio strictly above ρ is ≥ ρ + γ'. -/
lemma exists_ratio_gap {γ : ℝ} (hγ : 0 < γ) {N : ℕ}
    (hN : ∀ n ≥ N, P.rho + γ ≤ P.ratio (n+1)) :
    ∃ γ' > 0, ∀ n, P.rho < P.ratio (n+1) → P.rho + γ' ≤ P.ratio (n+1) := by
  set F := (Finset.range N).filter (fun n => P.rho < P.ratio (n+1))
  by_cases hF : F.Nonempty
  · set m := F.inf' hF (fun n => P.ratio (n+1) - P.rho)
    have hm : 0 < m := (Finset.lt_inf'_iff hF).mpr (fun n hn => by
      simp only [F, Finset.mem_filter] at hn; linarith [hn.2])
    refine ⟨min γ m, lt_min hγ hm, fun n hn => ?_⟩
    by_cases hnN : N ≤ n
    · linarith [hN n hnN, min_le_left γ m]
    · have hmem : n ∈ F := by
        simp only [F, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hn⟩
      have := Finset.inf'_le (fun n => P.ratio (n+1) - P.rho) hmem
      linarith [min_le_right γ m]
  · refine ⟨γ, hγ, fun n hn => ?_⟩
    by_cases hnN : N ≤ n
    · exact hN n hnN
    · exfalso; apply hF
      exact ⟨n, by simp only [F, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hn⟩⟩

lemma exists_pmin (N : ℕ) : ∃ pm > 0, ∀ n < N, pm ≤ P.p n := by
  by_cases hN : (Finset.range N).Nonempty
  · refine ⟨(Finset.range N).inf' hN P.p,
      (Finset.lt_inf'_iff hN).mpr (fun n _ => P.p_pos n), fun n hn => ?_⟩
    exact Finset.inf'_le P.p (Finset.mem_range.mpr hn)
  · refine ⟨1, one_pos, fun n hn => ?_⟩
    exact absurd ⟨n, Finset.mem_range.mpr hn⟩ hN

lemma p_le_one (k : ℕ) : P.p k ≤ 1 := by
  have := P.p_sum.summable.le_tsum k (fun j _ => (P.p_pos j).le)
  rwa [P.p_sum.tsum_eq] at this

lemma a_le_one (k : ℕ) : P.a k ≤ 1 := by
  linarith [P.a_add_b k, P.b_nonneg k, P.p_le_one k]

lemma abs_mass_sub_le {x y : ℕ → ℝ} (hx : Summable x) (hy : Summable y) :
    |mass x - mass y| ≤ ∑' n, |x n - y n| := by
  unfold mass
  rw [← hx.tsum_sub hy]
  have h := norm_tsum_le_tsum_norm ((hx.sub hy).abs.congr fun n => (Real.norm_eq_abs _).symm)
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using h

lemma abs_coord_le {x y : ℕ → ℝ} (hx : Summable x) (hy : Summable y) (i : ℕ) :
    |x i - y i| ≤ ∑' n, |x n - y n| :=
  (hx.sub hy).abs.le_tsum i (fun n _ => abs_nonneg _)

/-! ### B2′ -/

/-- **B2′ (kink-only phase).** Assume `S ≤ Tmax`, `0 < ρ < S` and the eventual ratio gap
(`ρ < ρ_∞`). Let `M_c > 1` be the threshold, `α*(M_c) = π₋ρ/(1+ρ)`. Then there is
`δ > 0` such that for every `M ∈ (M_c − δ, M_c)` with `M > 1` and EVERY optimizer `t`
at `M`:
* over-cancellation occurs exactly on `R = {k ≠ 0 : r_k = ρ}`;
* no mode is strictly TV-inactive;
* every mode of `R` sits exactly at its kink, `t_k = T a_k`. -/
theorem kink_phase {Tmax : ℝ} (hT : P.S ≤ Tmax) (hρ0 : 0 < P.rho) (hρS : P.rho < P.S)
    (hgap : ∃ γ > 0, ∃ N, ∀ n ≥ N, P.rho + γ ≤ P.ratio (n+1))
    {Mc : ℝ} (hMc1 : 1 < Mc)
    (hMcv : P.alphaMix Tmax Mc = P.piMinus * P.rho / (1 + P.rho)) :
    ∃ δ > 0, ∀ M (t : ℕ → ℝ), 1 < M → Mc - δ < M → M < Mc → P.IsOptimal Tmax M t →
      (∀ k, k ≠ 0 → (P.d k < t k ↔ P.ratio k = P.rho)) ∧
      (∀ k, ¬ t k < mass t * P.a k) ∧
      (∀ k, k ≠ 0 → P.ratio k = P.rho → t k = mass t * P.a k) := by
  -- the threshold and its properties (Mc is the threshold by uniqueness)
  obtain ⟨M0, hM01, hM0v, huniq, hphase⟩ := P.threshold hT hρ0 hρS
  have hMcM0 : Mc = M0 := huniq Mc hMc1.le hMcv
  subst hMcM0
  have hinf := P.energy_zero_eq_top_of_rho_pos hρ0
  have hdom : ∀ M, 1 ≤ M → M ∈ P.Dom := fun M h =>
    ⟨h, by rw [hinf]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨γ, hγ, N, hN⟩ := hgap
  obtain ⟨γ', hγ', hgap'⟩ := P.exists_ratio_gap hγ hN
  obtain ⟨pm, hpm, hpmle⟩ := P.exists_pmin (N + 1)
  set θ := min (min γ γ') (P.S - P.rho) with hθdef
  have hθ : 0 < θ := lt_min (lt_min hγ hγ') (by linarith)
  have hθγ : θ ≤ γ := (min_le_left _ _).trans (min_le_left _ _)
  have hθγ' : θ ≤ γ' := (min_le_left _ _).trans (min_le_right _ _)
  have hθS : θ ≤ P.S - P.rho := min_le_right _ _
  have hpi := P.piMinus_pos
  have hS := P.S_pos
  -- main claim
  have hclaim : ∃ δ > 0, ∀ M (t : ℕ → ℝ), 1 < M → Mc - δ < M → M < Mc →
      P.IsOptimal Tmax M t → mass t < P.rho + θ ∧ ∀ j, ¬ t j < mass t * P.a j := by
    by_contra hcon
    push Not at hcon
    have hseq : ∀ k : ℕ, ∃ M, ∃ t : ℕ → ℝ, 1 < M ∧ Mc - 1 / ((k : ℝ) + 1) < M ∧ M < Mc ∧
        P.IsOptimal Tmax M t ∧ (mass t < P.rho + θ → ∃ j, t j < mass t * P.a j) :=
      fun k => hcon (1 / ((k : ℝ) + 1)) (by positivity)
    choose Ms t hM1 hMlo hMhi hopt hbad using hseq
    have hMlim : Tendsto Ms atTop (𝓝 Mc) := by
      have h1 : Tendsto (fun k : ℕ => Mc - 1 / ((k : ℝ) + 1)) atTop (𝓝 (Mc - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      rw [sub_zero] at h1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
        (fun k => (hMlo k).le) (fun k => (hMhi k).le)
    obtain ⟨ts, φ, hφ, htsopt, hl1⟩ := P.optimizer_subseq_l1 hT (hdom Mc hMc1.le)
      hMlim (fun k => hdom _ (hM1 k).le) hopt
    -- limit facts at Mc
    have hmts : mass ts = P.rho := ((hphase Mc ts hMc1 htsopt).2.2) rfl
    have hnoover : ¬ ∃ k, k ≠ 0 ∧ P.d k < ts k := (hphase Mc ts hMc1 htsopt).2.1 le_rfl
    have htsne : ∃ i, ts i ≠ P.dd i := by
      by_contra hall; push Not at hall
      have hts_eq : ts = P.dd := funext hall
      have hsat := P.saturation htsopt
      rw [hts_eq, P.dd_energy] at hsat
      have h1 : (1 : ℝ) = Mc ^ 2 := by
        have := (ENNReal.ofReal_eq_ofReal_iff zero_le_one (sq_nonneg Mc)).mp
          (by rw [ENNReal.ofReal_one]; exact hsat)
        exact this
      nlinarith
    obtain ⟨i, hi⟩ := htsne
    have hi0 : i ≠ 0 := by
      rintro rfl; exact hi (by simp [dd, htsopt.1.2.2.1])
    have hddi : P.dd i = P.d i := by simp [dd, hi0]
    have hti : ts i < P.d i := by
      rcases lt_or_gt_of_ne (show ts i ≠ P.d i by rwa [← hddi]) with h | h
      · exact h
      · exact absurd ⟨i, hi0, h⟩ hnoover
    set g := P.d i - ts i with hg
    have hg0 : 0 < g := by linarith
    set Q := (P.p i + P.d i) ^ 2 with hQ
    have hQ0 : 0 < Q := pow_pos (by linarith [P.p_pos i, P.d_pos i]) 2
    set ζ := P.piMinus * P.rho * pm ^ 2 * g / (16 * (1 + P.S) * Q) with hζ
    have hζ0 : 0 < ζ := div_pos (mul_pos (mul_pos (mul_pos hpi hρ0) (pow_pos hpm 2)) hg0)
      (mul_pos (mul_pos (by norm_num) (by linarith)) hQ0)
    -- convergence along the subsequence
    have hmass : Tendsto (fun k => mass (t (φ k))) atTop (𝓝 P.rho) := by
      rw [← hmts, tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hl1
      rw [Real.norm_eq_abs]
      exact abs_mass_sub_le (hopt (φ k)).1.2.1 htsopt.1.2.1
    have hev1 := hmass.eventually (gt_mem_nhds (a := P.rho + min θ ζ)
      (by linarith [lt_min hθ hζ0]))
    have hev2 := hl1.eventually (gt_mem_nhds (a := g / 2) (by linarith))
    obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
    -- the bad optimizer x at level Ms (φ k)
    set x := t (φ k) with hx
    have hxopt := hopt (φ k)
    have hxM := hM1 (φ k)
    set T := mass x with hTdef
    have hTθ : T < P.rho + θ := lt_of_lt_of_le hk1 (by linarith [min_le_left θ ζ])
    have hTζ : T < P.rho + ζ := lt_of_lt_of_le hk1 (by linarith [min_le_right θ ζ])
    obtain ⟨j, hj⟩ := hbad (φ k) hTθ
    have hj0 : j ≠ 0 := by
      rintro rfl
      have := hj; rw [hxopt.1.2.2.1, P.a_zero, mul_zero] at this; exact lt_irrefl _ this
    have hdj : P.d j < x j := P.inactive_over hxM hT hxopt hj0 hj
    have hratio : P.ratio j < T := (P.sign_rule_ratio hxM hT hxopt hj0).mp hdj
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have hρr := P.rho_le_ratio n
    have hTρ : P.rho < T := lt_of_le_of_lt hρr hratio
    have hnN : n < N := by
      by_contra h; push Not at h
      have := hN n h; linarith
    have hpj : pm ≤ P.p (n+1) := hpmle (n+1) (by omega)
    -- Δ_j ≤ T − ρ
    have haj := P.a_pos (show n + 1 ≠ 0 by omega)
    have hdeq : P.d (n+1) = P.ratio (n+1) * P.a (n+1) := by
      unfold ratio; field_simp
    have hΔ : x (n+1) - P.d (n+1) ≤ T - P.rho := by
      have h1 : x (n+1) - P.d (n+1) < P.a (n+1) * (T - P.ratio (n+1)) := by
        rw [hdeq] at hdj ⊢; nlinarith
      have h2 : P.a (n+1) * (T - P.ratio (n+1)) ≤ P.a (n+1) * (T - P.rho) :=
        mul_le_mul_of_nonneg_left (by linarith) haj.le
      have h3 : P.a (n+1) * (T - P.rho) ≤ T - P.rho := by
        have := P.a_le_one (n+1); nlinarith
      linarith
    -- the donor at x
    have hxi : |x i - ts i| < g / 2 := lt_of_le_of_lt
      (abs_coord_le (hopt (φ k)).1.2.1 htsopt.1.2.1 i) hk2
    have hxi' : g / 2 < P.d i - x i := by
      have := (abs_lt.mp hxi).2; linarith
    have hxid : x i < P.d i := by linarith
    -- the size condition
    have hTS : T ≤ P.S := by linarith
    have hH : P.piMinus * P.rho ≤ P.H x := by
      have := P.H_ge hxopt.1.1 hxopt.1.2.1
      nlinarith
    have hcond : 8 * (T - P.rho) * (1 + T) * Q < P.H x * P.p (n+1) ^ 2 * (P.d i - x i) := by
      have hL1 : 8 * (T - P.rho) * (1 + T) * Q ≤ 8 * (T - P.rho) * (1 + P.S) * Q := by
        have : 0 ≤ 8 * (T - P.rho) * Q :=
          mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hQ0.le
        nlinarith
      have hL2 : 8 * (T - P.rho) * (1 + P.S) * Q < 8 * ζ * (1 + P.S) * Q := by
        have : 0 < 8 * (1 + P.S) * Q := by positivity
        nlinarith
      have hL3 : 8 * ζ * (1 + P.S) * Q = P.piMinus * P.rho * pm ^ 2 * (g / 2) := by
        rw [hζ]; field_simp; ring
      have hR : P.piMinus * P.rho * pm ^ 2 * (g / 2) ≤
          P.H x * P.p (n+1) ^ 2 * (P.d i - x i) := by
        have hpm2 : pm ^ 2 ≤ P.p (n+1) ^ 2 := pow_le_pow_left₀ hpm.le hpj 2
        have h1 : P.piMinus * P.rho * pm ^ 2 ≤ P.H x * P.p (n+1) ^ 2 :=
          mul_le_mul hH hpm2 (sq_nonneg _) (P.H_nonneg x)
        exact mul_le_mul h1 hxi'.le (by linarith) (mul_nonneg (P.H_nonneg x) (sq_nonneg _))
      linarith
    obtain ⟨w, hwF, hwD⟩ := P.over_inactive_compensation hxopt.1 (by linarith)
      (show n + 1 ≠ 0 by omega) hi0 hdj.le hj hxid (by linarith) hΔ hcond
    have := hxopt.2 w hwF
    linarith
  obtain ⟨δ, hδ, hδprop⟩ := hclaim
  refine ⟨δ, hδ, fun M t hM hlo hhi hopt => ?_⟩
  obtain ⟨hTθ, hnoinact⟩ := hδprop M t hM hlo hhi hopt
  have hover := (hphase M t hM hopt).1 hhi
  have hTρ : P.rho < mass t := (P.over_iff_rho_lt_mass hM hT hopt).mp hover
  have hOR : ∀ k, k ≠ 0 → (P.d k < t k ↔ P.ratio k = P.rho) := by
    intro k hk
    rw [P.sign_rule_ratio hM hT hopt hk]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have hρr := P.rho_le_ratio n
    constructor
    · intro h
      by_contra hne
      have hlt : P.rho < P.ratio (n+1) := lt_of_le_of_ne hρr (Ne.symm hne)
      have := hgap' n hlt
      linarith
    · intro h; rw [h]; exact hTρ
  refine ⟨hOR, hnoinact, fun k hk hr => ?_⟩
  have hdk : P.d k < t k := (hOR k hk).mpr hr
  have hcap := ((P.sign_rule hM hT hopt hk).2 ((P.sign_rule hM hT hopt hk).1.mp hdk)).2
  exact le_antisymm hcap (not_lt.mp (hnoinact k))

end Picard.H0.Model
