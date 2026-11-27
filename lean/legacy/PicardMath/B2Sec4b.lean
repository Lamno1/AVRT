/-
  PicardMath/B2Sec4b.lean — proofs of Lemma 4.4 items 2, 4(a), 4(b) (batch 2).

  Items 2 and 4(a) are proved directly by dominated convergence of the coordinate
  difference quotients of H along e_j (the paper's route through the Clarke subdifferential,
  item 3, is not needed for the coordinate-direction statements formalized here).
-/
import PicardMath.B2Sec5a

open scoped BigOperators ENNReal Topology
open Filter Set

noncomputable section

namespace Picard

/-! ### Derivatives of the coordinate energy `h_n` -/

lemma hasDerivAt_hfun (c : ℝ) (k : ℕ) {y : ℝ} (hy : 0 < p k + y) :
    HasDerivAt (hfun c k)
      (2 * p k * (1 - mP c k) * (p k * mP c k + y) / (p k + y) ^ 3) y := by
  have h1 : HasDerivAt (fun y => p k * mP c k + y) 1 y := by
    simpa using (hasDerivAt_id y).const_add (p k * mP c k)
  have h2 : HasDerivAt (fun y => p k + y) 1 y := by
    simpa using (hasDerivAt_id y).const_add (p k)
  have h3 := (h1.div h2 hy.ne').pow 2
  unfold hfun
  convert h3 using 1
  have hne : p k + y ≠ 0 := hy.ne'
  simp only [Pi.div_apply]
  norm_num
  field_simp

lemma deriv_hfun (c : ℝ) (k : ℕ) {y : ℝ} (hy : 0 < p k + y) :
    deriv (hfun c k) y = 2 * p k * (1 - mP c k) * (p k * mP c k + y) / (p k + y) ^ 3 :=
  (hasDerivAt_hfun c k hy).deriv

lemma deriv_hfun_pos {c : ℝ} (hc : ValidC c) (k : ℕ) {y : ℝ} (hy : d c k < y) :
    0 < deriv (hfun c k) y := by
  have hp := p_pos k
  have hd := d_nonneg hc k
  have hm := mP_bounds hc k
  have hpy : 0 < p k + y := by linarith
  rw [deriv_hfun c k hpy, p_mul_mP]
  have : 0 < 1 - mP c k := by linarith
  exact div_pos (mul_pos (mul_pos (mul_pos two_pos hp) this) (by linarith)) (pow_pos hpy 3)

lemma tendsto_mP_zero (c : ℝ) : Tendsto (mP c) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_abs_mP_lt c hε)
  exact ⟨N, fun k hk => by simpa [Real.dist_eq] using hN k hk⟩

theorem lemma_4_4_item4b_proof {c : ℝ} (hc : ValidC c) :
    Tendsto (fun k => d c k / a c k) atTop (𝓝 0) ∧
    ∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, d c k < T * a c k ∧
      ∀ y, d c k < y → 0 < deriv (hfun c k) y := by
  refine ⟨?_, fun T hT => ?_⟩
  · have hm := tendsto_mP_zero c
    have hlim : Tendsto (fun k => -2 * mP c k / (1 + mP c k)) atTop (𝓝 0) := by
      have := (hm.const_mul (-2)).div ((tendsto_const_nhds (x := (1 : ℝ))).add hm) (by norm_num)
      rwa [mul_zero, zero_div] at this
    refine hlim.congr' ?_
    filter_upwards [eventually_abs_mP_lt c (by norm_num : (0 : ℝ) < 1 / 2)] with k hk
    have hp := p_pos k
    have h1 : 0 < 1 + mP c k := by rw [abs_lt] at hk; linarith
    unfold d a
    field_simp
  · filter_upwards [eventually_d_lt hc hT] with k hk
    exact ⟨hk, fun y hy => deriv_hfun_pos hc k hy⟩

/-! ### Coordinate bumps and the difference quotients of H -/

/-- Mass of a coordinate bump. -/
lemma bump_summable_mass {t : ℕ → ℝ} (hs : Summable t) (j : ℕ) (s : ℝ) :
    Summable (fun k => t k + if k = j then s else 0) ∧
    mass (fun k => t k + if k = j then s else 0) = mass t + s := by
  have h1 : Summable (fun k => if k = j then s else (0 : ℝ)) :=
    summable_of_ne_finset_zero (s := {j})
      (fun k hk => by rw [Finset.mem_singleton] at hk; simp [hk])
  refine ⟨hs.add h1, ?_⟩
  unfold mass
  rw [hs.tsum_add h1, tsum_ite_eq]

lemma summable_max_zero {x : ℕ → ℝ} (hx : Summable x) : Summable (fun k => max (x k) 0) := by
  refine Summable.of_norm_bounded hx.abs (fun k => ?_)
  rw [Real.norm_eq_abs]
  rcases le_total (x k) 0 with h | h
  · rw [max_eq_right h]; simp
  · rw [max_eq_left h]

/-- Rewriting the bumped summand as `z + s β`. -/
lemma bump_term (t : ℕ → ℝ) (A T : ℝ) (j k : ℕ) (s : ℝ) :
    t k + (if k = j then s else 0) - (T + s) * A
      = (t k - T * A) + s * ((if k = j then 1 else 0) - A) := by
  split_ifs <;> ring

/-- Two-sided limit of the difference quotient of `max(·,0)` off the kink. -/
lemma slope_max_tendsto {z β : ℝ} (hz : z ≠ 0) :
    Tendsto (fun s : ℝ => (max (z + s * β) 0 - max z 0) / s) (𝓝[≠] 0)
      (𝓝 (if 0 < z then β else 0)) := by
  have hev : ∀ᶠ s : ℝ in 𝓝 0, (0 < z → 0 < z + s * β) ∧ (z < 0 → z + s * β < 0) := by
    have hc : Tendsto (fun s : ℝ => z + s * β) (𝓝 0) (𝓝 z) := by
      have : Tendsto (fun s : ℝ => z + s * β) (𝓝 0) (𝓝 (z + 0 * β)) :=
        tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)
      simpa using this
    rcases lt_or_gt_of_ne hz with h | h
    · filter_upwards [hc.eventually (gt_mem_nhds h)] with s hs
      exact ⟨fun h' => absurd h' (not_lt.mpr h.le), fun _ => hs⟩
    · filter_upwards [hc.eventually (lt_mem_nhds h)] with s hs
      exact ⟨fun _ => hs, fun h' => absurd h' (not_lt.mpr h.le)⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with s hs hs0
  have hs0' : s ≠ 0 := hs0
  split_ifs with h
  · rw [max_eq_left (hs.1 h).le, max_eq_left h.le]; field_simp; ring
  · have h' : z < 0 := lt_of_le_of_ne (not_lt.mp h) hz
    rw [max_eq_right (hs.2 h').le, max_eq_right h'.le]; simp

/-- One-sided (right) version, allowing the kink `z = 0` when `β ≤ 0`. -/
lemma slope_max_tendsto_right {z β : ℝ} (hz : z ≠ 0 ∨ β ≤ 0) :
    Tendsto (fun s : ℝ => (max (z + s * β) 0 - max z 0) / s) (𝓝[>] 0)
      (𝓝 (if 0 < z then β else 0)) := by
  rcases hz with hz | hβ
  · exact (slope_max_tendsto hz).mono_left
      (nhdsWithin_mono _ (fun s (hs : 0 < s) => ne_of_gt hs))
  · by_cases hz : z = 0
    · subst hz
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      rw [max_eq_right (by nlinarith), max_self]; simp
    · exact (slope_max_tendsto hz).mono_left
        (nhdsWithin_mono _ (fun s (hs : 0 < s) => ne_of_gt hs))

/-- The difference quotient of `s ↦ H(t + s e_j)` at 0 as a series, and its limit by
    dominated convergence, along any filter `l ≤ 𝓝[≠] 0`. -/
lemma H_bump_slope {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ} (hs : Summable t) (j : ℕ)
    {l : Filter ℝ} (hl : l ≤ 𝓝[≠] 0) (L : ℕ → ℝ)
    (hL : ∀ k, Tendsto (fun s : ℝ =>
      (max ((t k - mass t * a c k) + s * ((if k = j then 1 else 0) - a c k)) 0
        - max (t k - mass t * a c k) 0) / s) l (𝓝 (L k))) :
    Tendsto (fun s : ℝ => (H c (fun k => t k + if k = j then s else 0) - H c t) / s) l
      (𝓝 (∑' k, L k)) := by
  set T := mass t
  set β : ℕ → ℝ := fun k => (if k = j then 1 else 0) - a c k
  set z : ℕ → ℝ := fun k => t k - T * a c k
  have sa := a_summable hc
  have hz : Summable z := hs.sub (sa.mul_left T)
  have h1 : Summable (fun k => if k = j then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {j})
      (fun k hk => by rw [Finset.mem_singleton] at hk; simp [hk])
  have hβ : Summable β := h1.sub sa
  have hbound : Summable (fun k => (if k = j then (1 : ℝ) else 0) + a c k) := h1.add sa
  have hH : ∀ s : ℝ, s ≠ 0 →
      (H c (fun k => t k + if k = j then s else 0) - H c t) / s
        = ∑' k, (max (z k + s * β k) 0 - max (z k) 0) / s := by
    intro s hs0
    obtain ⟨-, hm⟩ := bump_summable_mass hs j s
    have e1 : H c (fun k => t k + if k = j then s else 0) = ∑' k, max (z k + s * β k) 0 := by
      unfold H; rw [hm]
      congr 1; funext k; rw [bump_term]
    have s1 : Summable (fun k => max (z k + s * β k) 0) :=
      summable_max_zero (hz.add (hβ.mul_left s))
    have s2 : Summable (fun k => max (z k) 0) := summable_max_zero hz
    have e2 : H c t = ∑' k, max (z k) 0 := rfl
    rw [e1, e2, tsum_div_const, ← s1.tsum_sub s2]
  have hev : ∀ᶠ s in l, s ≠ 0 := hl self_mem_nhdsWithin
  refine Tendsto.congr' (f₁ := fun s => ∑' k, (max (z k + s * β k) 0 - max (z k) 0) / s) ?_ ?_
  · filter_upwards [hev] with s hs0
    exact (hH s hs0).symm
  · refine tendsto_tsum_of_dominated_convergence hbound (fun k => hL k) ?_
    filter_upwards [hev] with s hs0 k
    rw [Real.norm_eq_abs, abs_div]
    rw [div_le_iff₀ (abs_pos.mpr hs0)]
    calc |max (z k + s * β k) 0 - max (z k) 0| ≤ |z k + s * β k - z k| :=
          abs_max_sub_max_le_abs _ _ _
      _ = |s| * |β k| := by rw [add_sub_cancel_left, abs_mul]
      _ ≤ |s| * ((if k = j then 1 else 0) + a c k) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have ha := a_nonneg hc k
          simp only [β]
          split_ifs <;> rw [abs_le] <;> constructor <;> linarith
      _ = ((if k = j then 1 else 0) + a c k) * |s| := by ring

/-- The sum of the limiting coordinate slopes. -/
lemma sum_slopes {c : ℝ} (hc : ValidC c) (t : ℕ → ℝ) (j : ℕ) :
    ∑' k, (if 0 < t k - mass t * a c k then (if k = j then (1 : ℝ) else 0) - a c k else 0)
      = (activeSet c t).indicator (fun _ => (1 : ℝ)) j -
          ∑' n, (activeSet c t).indicator (a c) n := by
  have sa := a_summable hc
  have hI : Summable ((activeSet c t).indicator (a c)) :=
    Summable.of_nonneg_of_le (fun k => Set.indicator_nonneg (fun k _ => a_nonneg hc k) k)
      (fun k => Set.indicator_le_self' (fun k _ => a_nonneg hc k) k) sa
  have h1 : Summable (fun k => (activeSet c t).indicator (fun k => if k = j then (1 : ℝ) else 0) k) :=
    summable_of_ne_finset_zero (s := {j})
      (fun k hk => by
        rw [Finset.mem_singleton] at hk
        simp [Set.indicator, hk])
  have heq : (fun k => if 0 < t k - mass t * a c k then (if k = j then (1 : ℝ) else 0) - a c k
      else 0) = fun k => (activeSet c t).indicator (fun k => if k = j then (1 : ℝ) else 0) k
        - (activeSet c t).indicator (a c) k := by
    funext k
    by_cases h : k ∈ activeSet c t
    · have h' : 0 < t k - mass t * a c k := by
        simp only [activeSet, mem_setOf_eq] at h; linarith
      rw [if_pos h', Set.indicator_of_mem h, Set.indicator_of_mem h]
    · have h' : ¬ 0 < t k - mass t * a c k := by
        simp only [activeSet, mem_setOf_eq, not_lt] at h; linarith
      rw [if_neg h', Set.indicator_of_notMem h, Set.indicator_of_notMem h, sub_zero]
  rw [heq, h1.tsum_sub hI]
  congr 1
  rw [tsum_eq_single j (fun k hk => by simp [Set.indicator, hk])]
  by_cases h : j ∈ activeSet c t
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

/-- From the slope of H to the derivative of D = H/(1+T). -/
lemma D_bump_eq {c : ℝ} {t : ℕ → ℝ} (hs : Summable t) (j : ℕ) :
    (fun s : ℝ => D c (fun k => t k + if k = j then s else 0))
      = fun s => H c (fun k => t k + if k = j then s else 0) / (1 + mass t + s) := by
  funext s
  unfold D
  rw [(bump_summable_mass hs j s).2, add_assoc]

lemma H_bump_zero (c : ℝ) (t : ℕ → ℝ) (j : ℕ) :
    H c (fun k => t k + if k = j then (0 : ℝ) else 0) = H c t := by
  congr 1; funext k; split_ifs <;> simp

theorem lemma_4_4_item2_proof {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k)
    (hs : Summable t) (hbp : ∀ k, 1 ≤ k → t k ≠ mass t * a c k) (j : ℕ) (hj : 1 ≤ j) :
    HasDerivAt (fun s : ℝ => D c (fun k => t k + if k = j then s else 0))
      (((1 + mass t) * ((activeSet c t).indicator (fun _ => (1 : ℝ)) j -
          ∑' n, (activeSet c t).indicator (a c) n) - H c t) / (1 + mass t) ^ 2) 0 := by
  set T := mass t
  have hT := mass_nonneg ht
  have ha0 : a c 0 = 0 := by simp [a, mP]
  -- the limits of the coordinate slopes
  have hL : ∀ k, Tendsto (fun s : ℝ =>
      (max ((t k - T * a c k) + s * ((if k = j then 1 else 0) - a c k)) 0
        - max (t k - T * a c k) 0) / s) (𝓝[≠] 0)
      (𝓝 (if 0 < t k - T * a c k then (if k = j then (1 : ℝ) else 0) - a c k else 0)) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hj0 : (0 : ℕ) ≠ j := by omega
      simp only [ha0, mul_zero, sub_zero, if_neg hj0, add_zero]
      split_ifs <;> exact tendsto_const_nhds.congr (fun s => by simp)
    · exact slope_max_tendsto (sub_ne_zero.mpr (hbp k hk))
  have hHd : HasDerivAt (fun s : ℝ => H c (fun k => t k + if k = j then s else 0))
      ((activeSet c t).indicator (fun _ => (1 : ℝ)) j -
          ∑' n, (activeSet c t).indicator (a c) n) 0 := by
    rw [hasDerivAt_iff_tendsto_slope, ← sum_slopes hc t j]
    have := H_bump_slope hc hs j le_rfl _ hL
    refine this.congr (fun s => ?_)
    rw [slope_def_field, H_bump_zero, sub_zero]
  have hden : HasDerivAt (fun s : ℝ => 1 + T + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 + T)
  have hq := hHd.div hden (by simp; linarith)
  rw [D_bump_eq hs j]
  convert hq using 1
  rw [H_bump_zero]; simp; ring

theorem lemma_4_4_item4a_proof {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k)
    (hs : Summable t) (j : ℕ) (hj : t j < mass t * a c j) :
    HasDerivWithinAt (fun s : ℝ => D c (fun k => t k + if k = j then s else 0))
      ((-(1 + mass t) * (∑' n, (activeSet c t).indicator (a c) n) - H c t) /
        (1 + mass t) ^ 2) (Ici 0) 0 ∧
    (-(1 + mass t) * (∑' n, (activeSet c t).indicator (a c) n) - H c t) / (1 + mass t) ^ 2
      ≤ -H c t / (1 + mass t) ^ 2 ∧
    -H c t / (1 + mass t) ^ 2 < 0 := by
  set T := mass t
  have hT := mass_nonneg ht
  have hTpos : 0 < T := by
    by_contra h
    have : T = 0 := le_antisymm (not_lt.mp h) hT
    rw [this, zero_mul] at hj; linarith [ht j]
  have hjI : j ∉ activeSet c t := by simp only [activeSet, mem_setOf_eq, not_lt]; exact hj.le
  have hL : ∀ k, Tendsto (fun s : ℝ =>
      (max ((t k - T * a c k) + s * ((if k = j then 1 else 0) - a c k)) 0
        - max (t k - T * a c k) 0) / s) (𝓝[>] 0)
      (𝓝 (if 0 < t k - T * a c k then (if k = j then (1 : ℝ) else 0) - a c k else 0)) := by
    intro k
    apply slope_max_tendsto_right
    by_cases hk : k = j
    · subst hk; left; linarith
    · right; rw [if_neg hk]; linarith [a_nonneg hc k]
  have hSI : 0 ≤ ∑' n, (activeSet c t).indicator (a c) n :=
    tsum_nonneg (fun k => Set.indicator_nonneg (fun k _ => a_nonneg hc k) k)
  have hHd : HasDerivWithinAt (fun s : ℝ => H c (fun k => t k + if k = j then s else 0))
      (-∑' n, (activeSet c t).indicator (a c) n) (Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hval : -∑' n, (activeSet c t).indicator (a c) n
        = (activeSet c t).indicator (fun _ => (1 : ℝ)) j -
          ∑' n, (activeSet c t).indicator (a c) n := by
      rw [Set.indicator_of_notMem hjI]; ring
    rw [hval, ← sum_slopes hc t j]
    have hl : 𝓝[Ici (0 : ℝ) \ {0}] 0 = 𝓝[>] 0 := by
      congr 1; ext x; simp [lt_iff_le_and_ne, eq_comm]
    rw [hl]
    have := H_bump_slope hc hs j
      (nhdsWithin_mono _ (fun s (hs : 0 < s) => ne_of_gt hs)) _ hL
    refine this.congr (fun s => ?_)
    rw [slope_def_field, H_bump_zero, sub_zero]
  have hden : HasDerivWithinAt (fun s : ℝ => 1 + T + s) 1 (Ici 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add (1 + T)).hasDerivWithinAt
  have hq := hHd.div hden (by simp; linarith)
  have hH := H_pos hc ht hs hTpos
  refine ⟨?_, ?_, ?_⟩
  · rw [D_bump_eq hs j]
    convert hq using 1
    rw [H_bump_zero]; simp; ring
  · apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  · apply div_neg_of_neg_of_pos (by linarith) (by positivity)

end Picard
