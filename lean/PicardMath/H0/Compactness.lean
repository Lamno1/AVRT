import PicardMath.H0.Existence
import Mathlib.Analysis.Normed.Group.Tannery

/-! Lemma 1 (sequential lower semicontinuity) and Lemma 2 (no mass escape, ℓ¹
convergence).

Lemma 1 is stated for VARYING norm caps `Ms k → M` and assumes nothing about the
optimal value, so that it can be used for A2 without circularity. The values are
controlled by an arbitrary bound `D (t k) ≤ b k` with `b k → β`. -/
open scoped BigOperators ENNReal
open Filter Topology Set
noncomputable section
namespace Picard.H0.Model
variable (P : Model)

/-- **Lemma 1** (with the equality clause that drives Lemma 2). -/
theorem seq_lsc {Tmax M β : ℝ} {Ms : ℕ → ℝ} {t : ℕ → ℕ → ℝ} {b : ℕ → ℝ}
    (hMs : Tendsto Ms atTop (𝓝 M)) (hF : ∀ k, P.Feasible Tmax (Ms k) (t k))
    (hb : Tendsto b atTop (𝓝 β)) (hDb : ∀ k, P.D (t k) ≤ b k)
    (hE : ENNReal.ofReal (M ^ 2) < P.energy 0) :
    ∃ (ts : ℕ → ℝ) (L : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ n, Tendsto (fun k => t (φ k) n) atTop (𝓝 (ts n))) ∧
      Tendsto (fun k => mass (t (φ k))) atTop (𝓝 L) ∧
      P.Feasible Tmax M ts ∧ mass ts ≤ L ∧ P.D ts ≤ β ∧
      (β ≤ P.D ts → mass ts = L) := by
  have hTmax0 : 0 ≤ Tmax := le_trans (mass_nonneg (hF 0).1) (hF 0).2.2.2.2.1
  set K : Set ((ℕ → ℝ) × ℝ) := (Set.pi univ fun _ => Icc 0 Tmax) ×ˢ Icc 0 Tmax
  have hK : IsCompact K := (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc
  have hmemK : ∀ k, (t k, mass (t k)) ∈ K := by
    intro k
    obtain ⟨h0, hs, -, -, hT', -⟩ := hF k
    exact ⟨fun n _ => ⟨h0 n, le_trans (coord_le_mass h0 hs n) hT'⟩, mass_nonneg h0, hT'⟩
  obtain ⟨⟨ts, L⟩, hmem, φ, hφ, hlim⟩ := hK.tendsto_subseq hmemK
  have hcoord : ∀ n, Tendsto (fun k => t (φ k) n) atTop (𝓝 (ts n)) := fun n =>
    ((continuous_apply n).tendsto ts).comp ((continuous_fst.tendsto _).comp hlim)
  have hmassL : Tendsto (fun k => mass (t (φ k))) atTop (𝓝 L) :=
    (continuous_snd.tendsto _).comp hlim
  have hL0 : 0 ≤ L := hmem.2.1
  have hLT : L ≤ Tmax := hmem.2.2
  have hbφ : Tendsto (fun k => b (φ k)) atTop (𝓝 β) := hb.comp hφ.tendsto_atTop
  have hMφ : Tendsto (fun k => Ms (φ k)) atTop (𝓝 M) := hMs.comp hφ.tendsto_atTop
  -- the limit is feasible at M
  have hts0 : ∀ n, 0 ≤ ts n := fun n => (hmem.1 n (mem_univ n)).1
  have hpart : ∀ N, ∑ n ∈ Finset.range N, ts n ≤ L := by
    intro N
    have hlimN : Tendsto (fun k => ∑ n ∈ Finset.range N, t (φ k) n) atTop
        (𝓝 (∑ n ∈ Finset.range N, ts n)) := tendsto_finsetSum _ (fun n _ => hcoord n)
    refine le_of_tendsto_of_tendsto' hlimN hmassL (fun k => ?_)
    exact (hF (φ k)).2.1.sum_le_tsum _ (fun n _ => (hF (φ k)).1 n)
  have htss : Summable ts := summable_of_sum_range_le hts0 hpart
  have hmass_le : mass ts ≤ L := Real.tsum_le_of_sum_range_le hts0 hpart
  have hts_zero : ts 0 = 0 :=
    tendsto_nhds_unique (hcoord 0) (by simp only [(hF _).2.2.1]; exact tendsto_const_nhds)
  have henergy : P.energy ts ≤ ENNReal.ofReal (M ^ 2) := by
    unfold energy
    refine ENNReal.tsum_le_of_sum_range_le (fun N => ?_)
    have hcont : ∀ n, Tendsto (fun k => ENNReal.ofReal (P.hfun n (t (φ k) n))) atTop
        (𝓝 (ENNReal.ofReal (P.hfun n (ts n)))) := fun n =>
      (ENNReal.continuous_ofReal.tendsto _).comp
        ((P.continuousAt_hfun n (hts0 n)).tendsto.comp (hcoord n))
    have hcap : Tendsto (fun k => ENNReal.ofReal (Ms (φ k) ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (M ^ 2))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (hMφ.pow 2)
    refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ (fun n _ => hcont n)) hcap
      (fun k => ?_)
    exact le_trans (ENNReal.sum_le_tsum _) (hF (φ k)).2.2.2.2.2
  have hTs : 0 < mass ts :=
    P.mass_pos_of_energy_lt_energy_zero hts0 htss (lt_of_le_of_lt henergy hE)
  have hfeas : P.Feasible Tmax M ts :=
    ⟨hts0, htss, hts_zero, hTs, le_trans hmass_le hLT, henergy⟩
  -- β (1 + L) ≥ H_L(t*) + (L − T*)
  set T := mass ts with hTdef
  set s := L - T with hsdef
  have hs0 : 0 ≤ s := by linarith
  have sa := P.a_summable
  have hHb : ∀ k, P.H (t k) ≤ b k * (1 + mass (t k)) := by
    intro k
    have h1 : 0 < 1 + mass (t k) := by linarith [mass_nonneg (hF k).1]
    have := hDb k
    unfold D at this
    rwa [div_le_iff₀ h1] at this
  have hlimR : Tendsto (fun k => b (φ k) * (1 + mass (t (φ k)))) atTop (𝓝 (β * (1 + L))) :=
    hbφ.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hmassL)
  set zs : ℕ → ℝ := fun n => ts n - L * P.a n
  have szs : Summable zs := htss.sub (sa.mul_left L)
  have spL : Summable (fun n => max (zs n) 0) :=
    Summable.of_nonneg_of_le (fun n => le_max_right _ _)
      (fun n => max_le (by simp only [zs]; nlinarith [P.a_nonneg n]) (hts0 n)) htss
  set HL := ∑' n, max (zs n) 0
  have hGN : ∀ N, L - L * (1 - P.piMinus) + ∑ n ∈ Finset.range N, (max (zs n) 0 - zs n)
      ≤ β * (1 + L) := by
    intro N
    have hlimG : Tendsto (fun k => mass (t (φ k)) - mass (t (φ k)) * (1 - P.piMinus)
        + ∑ n ∈ Finset.range N, (max (t (φ k) n - mass (t (φ k)) * P.a n) 0
            - (t (φ k) n - mass (t (φ k)) * P.a n))) atTop
        (𝓝 (L - L * (1 - P.piMinus) + ∑ n ∈ Finset.range N, (max (zs n) 0 - zs n))) := by
      refine (hmassL.sub (hmassL.mul tendsto_const_nhds)).add
        (tendsto_finsetSum _ (fun n _ => ?_))
      have hzn : Tendsto (fun k => t (φ k) n - mass (t (φ k)) * P.a n) atTop
          (𝓝 (zs n)) := (hcoord n).sub (hmassL.mul tendsto_const_nhds)
      exact (hzn.max tendsto_const_nhds).sub hzn
    exact le_of_tendsto_of_tendsto' hlimG hlimR
      (fun k => (P.H_ge_partial (hF (φ k)).1 (hF (φ k)).2.1 N).trans (hHb (φ k)))
  have hw : Summable (fun n => max (zs n) 0 - zs n) := spL.sub szs
  have hsum_w : ∑' n, (max (zs n) 0 - zs n) = HL - (T - L * (1 - P.piMinus)) := by
    rw [spL.tsum_sub szs, htss.tsum_sub (sa.mul_left L), tsum_mul_left, P.sum_a]; rfl
  have hstep3 : HL + (L - T) ≤ β * (1 + L) := by
    have hlimN := hw.hasSum.tendsto_sum_nat
    have := le_of_tendsto' (tendsto_const_nhds.add hlimN) hGN
    rw [hsum_w] at this; linarith
  -- non-escape
  set AI := ∑' n, (if ts n > T * P.a n then P.a n else 0) with hAI
  have sAI : Summable (fun n => if ts n > T * P.a n then P.a n else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> simp [P.a_nonneg n])
      (fun n => by split_ifs <;> simp [P.a_nonneg n]) sa
  have hAI1 : AI ≤ 1 / 2 := by
    have : AI ≤ ∑' n, P.a n :=
      sAI.tsum_le_tsum (fun n => by split_ifs <;> simp [P.a_nonneg n]) sa
    linarith [P.sum_a_le_half]
  have hAI0 : 0 ≤ AI := tsum_nonneg (fun n => by split_ifs <;> simp [P.a_nonneg n])
  have spT := P.posterm_summable hts0 htss hTs.le
  have hHT : P.H ts ≤ T - T * AI := by
    have h := spT.tsum_le_tsum
      (g := fun n => ts n - T * (if ts n > T * P.a n then P.a n else 0))
      (fun n => by
        split_ifs with h
        · rw [max_eq_left (by linarith)]
        · rw [max_eq_right (by push Not at h; linarith)]
          simp; exact hts0 n)
      (htss.sub (sAI.mul_left T))
    rw [htss.tsum_sub (sAI.mul_left T), tsum_mul_left] at h
    exact h
  have hHL : P.H ts - s * AI ≤ HL := by
    have h := (spT.sub (sAI.mul_left s)).tsum_le_tsum (g := fun n => max (zs n) 0)
      (fun n => by
        have han := P.a_nonneg n
        simp only [zs]
        split_ifs with h
        · rw [max_eq_left (by linarith)]
          exact le_trans (by rw [hsdef]; nlinarith) (le_max_left _ _)
        · rw [max_eq_right (by push Not at h; linarith)]
          simp)
      spL
    rw [spT.tsum_sub (sAI.mul_left s), tsum_mul_left] at h
    unfold H; exact h
  have hT1 : 0 < 1 + T := by linarith
  -- key inequality: H(t*) ≤ β(1+T) − s(1 − β − AI)
  have hkey : P.H ts ≤ β * (1 + T) - s * (1 - β - AI) := by
    have : L = T + s := by rw [hsdef]; ring
    rw [this] at hstep3; nlinarith
  have hDle : P.D ts ≤ β := by
    unfold D
    rw [div_le_iff₀ hT1]
    by_cases hβ : β < 1 - AI
    · have : 0 ≤ s * (1 - β - AI) := mul_nonneg hs0 (by linarith)
      linarith
    · push Not at hβ
      have hβ0 : 0 < β := by linarith
      nlinarith
  refine ⟨ts, L, φ, hφ, hcoord, hmassL, hfeas, hmass_le, hDle, fun hge => ?_⟩
  unfold D at hge
  rw [le_div_iff₀ hT1] at hge
  by_cases hβ : β < 1 - AI
  · have hpos : 0 < 1 - β - AI := by linarith
    have : s * (1 - β - AI) ≤ 0 := by linarith
    have hs' : s ≤ 0 := by
      by_contra h; push Not at h; nlinarith [mul_pos h hpos]
    linarith
  · push Not at hβ
    have hβ0 : 0 < β := by linarith
    exfalso; nlinarith

/-- **Lemma 2** (Scheffé for series): coordinatewise convergence of nonnegative
summable sequences together with convergence of their sums gives ℓ¹ convergence. -/
theorem l1_of_coord_mass {x : ℕ → ℕ → ℝ} {y : ℕ → ℝ} (hx0 : ∀ k n, 0 ≤ x k n)
    (hxs : ∀ k, Summable (x k)) (hy0 : ∀ n, 0 ≤ y n) (hys : Summable y)
    (hc : ∀ n, Tendsto (fun k => x k n) atTop (𝓝 (y n)))
    (hm : Tendsto (fun k => mass (x k)) atTop (𝓝 (mass y))) :
    Tendsto (fun k => ∑' n, |x k n - y n|) atTop (𝓝 0) := by
  have hmin_s : ∀ k, Summable (fun n => min (x k n) (y n)) := fun k =>
    Summable.of_nonneg_of_le (fun n => le_min (hx0 k n) (hy0 n)) (fun n => min_le_right _ _) hys
  have hid : ∀ k, ∑' n, |x k n - y n| = mass (x k) + mass y - 2 * ∑' n, min (x k n) (y n) := by
    intro k
    have e : ∀ n, |x k n - y n| = x k n + y n - 2 * min (x k n) (y n) := by
      intro n; rcases le_total (x k n) (y n) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
    simp_rw [e]
    rw [((hxs k).add hys).tsum_sub ((hmin_s k).mul_left 2), (hxs k).tsum_add hys,
      tsum_mul_left]; rfl
  have hmin : Tendsto (fun k => ∑' n, min (x k n) (y n)) atTop (𝓝 (∑' n, y n)) := by
    have := tendsto_tsum_of_dominated_convergence (f := fun k n => min (x k n) (y n))
      (g := fun n => min (y n) (y n)) (bound := y) hys
      (fun n => (hc n).min tendsto_const_nhds)
      (Eventually.of_forall fun k n => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hx0 k n) (hy0 n))]
        exact min_le_right _ _)
    simpa only [min_self] using this
  simp_rw [hid]
  have h := (hm.add (tendsto_const_nhds (x := mass y))).sub (hmin.const_mul 2)
  have h0 : mass y + mass y - 2 * ∑' n, y n = 0 := by unfold mass; ring
  rw [h0] at h
  exact h

end Picard.H0.Model
