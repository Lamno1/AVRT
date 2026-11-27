import PicardMath.H0.Perturbation
/-! L4: an active coordinate of an optimizer never over-cancels. -/
open scoped BigOperators ENNReal
open Filter Topology Set
noncomputable section
namespace Picard.H0.Model
lemma opt_active_le_d (P : Model) {Tmax M : ℝ} (hM : 1 < M) (hT : P.S ≤ Tmax)
    {t : ℕ → ℝ} (hopt : P.IsOptimal Tmax M t) {k : ℕ} (hk : 1 ≤ k)
    (hact : mass t * P.a k < t k) : t k ≤ P.d k := by
  have hDpi := P.opt_D_lt_piMinus hM.le hT hopt
  obtain ⟨⟨ht0, hts, ht1, hTpos, hTmax, hE⟩, hmin⟩ := hopt
  by_contra hcon
  push Not at hcon
  set T := mass t with hTdef
  have hk0 : k ≠ 0 := by omega
  have hdk := P.d_pos k
  have h1T : 0 < 1 + T := by linarith
  have hHlt : P.H t < P.piMinus * (1 + T) := by
    have : P.H t / (1 + T) < P.piMinus := by unfold D at hDpi; exact hDpi
    rwa [div_lt_iff₀ h1T] at this
  set ε := min (t k - P.d k) (t k - T * P.a k) / 2 with hε
  have hm0 : 0 < min (t k - P.d k) (t k - T * P.a k) := lt_min (by linarith) (by linarith)
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hε1 : ε ≤ t k - P.d k := by
    have := min_le_left (t k - P.d k) (t k - T * P.a k); rw [hε]; linarith
  have hε2 : ε ≤ t k - T * P.a k := by
    have := min_le_right (t k - P.d k) (t k - T * P.a k); rw [hε]; linarith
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
  have hEu : P.energy u ≤ P.energy t := by
    unfold energy
    refine ENNReal.tsum_le_tsum (fun n => ENNReal.ofReal_le_ofReal ?_)
    by_cases h : n = k
    · subst h
      show P.hfun n (u n) ≤ P.hfun n (t n)
      rw [huk]
      have hdown := P.hfun_down_decrease n hε0.le (show P.d n ≤ t n - ε by linarith)
      have hpt : 0 < P.p n + t n := by linarith [P.p_pos n, ht0 n]
      have hrate : 0 ≤ (P.p n + P.d n) / (P.p n + t n) ^ 2 * ((t n - P.d n) / (P.p n + t n)) :=
        mul_nonneg (div_nonneg (by linarith [P.p_pos n, (P.d_pos n).le]) (sq_nonneg _))
          (div_nonneg (by linarith) hpt.le)
      nlinarith
    · simp only [hun n h, le_refl]
  have hfeas : P.Feasible Tmax M u :=
    ⟨hu0, hus, by rw [hun 0 (Ne.symm hk0)]; exact ht1, by rw [hmu]; exact hTε,
      by rw [hmu]; linarith, hEu.trans hE⟩
  -- H decreases by at least ε π_-
  have hs1 : Summable (fun n => max (t n - T * P.a n) 0 + ε * P.a n) :=
    (P.posterm_summable ht0 hts hTpos.le).add ((P.a_summable).mul_left ε)
  have hs2 : Summable (fun n => if n = k then ε else 0) :=
    summable_of_ne_finset_zero (s := {k}) (fun n hn => by
      simp only [Finset.mem_singleton] at hn; simp [hn])
  have hterm : ∀ n, max (u n - mass u * P.a n) 0 ≤
      (max (t n - T * P.a n) 0 + ε * P.a n) - (if n = k then ε else 0) := by
    intro n
    rw [hmu]
    have han := P.a_nonneg n
    by_cases h : n = k
    · subst h
      rw [huk, ite_eq_left rfl]
      have ha1 : P.a n ≤ 1 := by
        have h := P.a_summable.le_tsum n (fun k _ => P.a_nonneg k)
        rw [P.sum_a] at h
        linarith [P.piMinus_pos]
      have hnn : 0 ≤ t n - ε - (T - ε) * P.a n := by nlinarith
      rw [max_eq_left hnn, max_eq_left (by linarith)]; ring_nf; linarith
    · rw [hun n h, ite_eq_right h, sub_zero]
      have := max_add_le_max_add (x := t n - T * P.a n) (mul_nonneg hε0.le han)
      calc max (t n - (T - ε) * P.a n) 0 = max (t n - T * P.a n + ε * P.a n) 0 := by ring_nf
        _ ≤ _ := this
  have hHu : P.H u ≤ P.H t - ε * P.piMinus := by
    have hsum := (P.posterm_summable hu0 hus (by rw [hmu]; linarith)).tsum_le_tsum hterm
      (hs1.sub hs2)
    have heq : ∑' n, ((max (t n - T * P.a n) 0 + ε * P.a n) - (if n = k then ε else 0))
        = P.H t + ε * (1 - P.piMinus) - ε := by
      rw [hs1.tsum_sub hs2, (P.posterm_summable ht0 hts hTpos.le).tsum_add
        ((P.a_summable).mul_left ε), tsum_mul_left, P.sum_a, tsum_ite_eq]
      rfl
    have := P.sum_a
    have hεpp : ε * (1 - P.piMinus) + ε * P.piMinus = ε := by ring
    unfold H at hsum ⊢
    rw [heq] at hsum
    unfold H at hsum
    linarith
  -- D strictly decreases: contradiction
  have hDlt : P.D u < P.D t := by
    unfold D
    rw [hmu, div_lt_div_iff₀ (by linarith) h1T]
    have hH0 := P.H_nonneg t
    calc P.H u * (1 + T) ≤ (P.H t - ε * P.piMinus) * (1 + T) :=
          mul_le_mul_of_nonneg_right hHu h1T.le
      _ < P.H t * (1 + (T - ε)) := by nlinarith
  have := hmin u hfeas
  linarith

end Picard.H0.Model

