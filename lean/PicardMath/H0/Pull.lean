import PicardMath.H0.Existence
import Mathlib.Analysis.SpecificLimits.Basic

/-! Lemma 3 (pull toward exact cancellation).

The pull goes toward `P.dd` (with `dd 0 = 0`), never toward `P.d`. No convexity of
the energy and no Theorem 6.6 is used: each coordinate moves toward its own zero of
g_k(x) = (x − d_k)/(p_k + x), which is increasing. -/
open scoped BigOperators ENNReal
open Filter Topology Set
noncomputable section
namespace Picard.H0.Model
variable (P : Model)

/-- `pull t λ = (1 − λ) t + λ dd`. -/
def pull (t : ℕ → ℝ) (l : ℝ) : ℕ → ℝ := fun k => (1 - l) * t k + l * P.dd k

lemma mass_pull {t : ℕ → ℝ} (hs : Summable t) (l : ℝ) :
    mass (P.pull t l) = (1 - l) * mass t + l * P.S := by
  unfold pull mass S mass
  rw [(hs.mul_left _).tsum_add (P.dd_summable.mul_left _), tsum_mul_left, tsum_mul_left]

/-- One coordinate: moving x toward d_k does not increase the energy term, and
strictly decreases it when x ≠ d_k and λ > 0. -/
lemma hfun_toward_le (k : ℕ) {x l : ℝ} (hx : 0 ≤ x) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    P.hfun k ((1 - l) * x + l * P.d k) ≤ P.hfun k x ∧
      (0 < l → x ≠ P.d k → P.hfun k ((1 - l) * x + l * P.d k) < P.hfun k x) := by
  have hp := P.p_pos k
  have hd := P.d_pos k
  set y := (1 - l) * x + l * P.d k with hy
  have hy0 : 0 ≤ y := by nlinarith
  have hpy : 0 < P.p k + y := by linarith
  have hpx : 0 < P.p k + x := by linarith
  have hyd : y - P.d k = (1 - l) * (x - P.d k) := by rw [hy]; ring
  have habs : |y - P.d k| = (1 - l) * |x - P.d k| := by
    rw [hyd, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - l)]
  have e1 : P.hfun k y = (|y - P.d k| / (P.p k + y)) ^ 2 := by
    unfold hfun; rw [← sq_abs, abs_div, abs_of_pos hpy]
  have e2 : P.hfun k x = (|x - P.d k| / (P.p k + x)) ^ 2 := by
    unfold hfun; rw [← sq_abs, abs_div, abs_of_pos hpx]
  have hgap : (P.p k + y) - (1 - l) * (P.p k + x) = l * (P.p k + P.d k) := by rw [hy]; ring
  have hA := abs_nonneg (x - P.d k)
  have hle : |y - P.d k| / (P.p k + y) ≤ |x - P.d k| / (P.p k + x) := by
    rw [habs, div_le_div_iff₀ hpy hpx]
    nlinarith [mul_nonneg hA (mul_nonneg hl0 (by linarith : (0:ℝ) ≤ P.p k + P.d k))]
  refine ⟨by rw [e1, e2]; exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hpy.le) hle 2,
    fun hl hxd => ?_⟩
  have hA' : 0 < |x - P.d k| := abs_pos.mpr (sub_ne_zero.mpr hxd)
  have hlt : |y - P.d k| / (P.p k + y) < |x - P.d k| / (P.p k + x) := by
    rw [habs, div_lt_div_iff₀ hpy hpx]
    nlinarith [mul_pos hA' (mul_pos hl (by linarith : (0:ℝ) < P.p k + P.d k))]
  rw [e1, e2]
  exact pow_lt_pow_left₀ hlt (div_nonneg (abs_nonneg _) hpy.le) (by norm_num)

lemma pull_coord_hfun_le {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (htz : t 0 = 0)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (k : ℕ) :
    P.hfun k (P.pull t l k) ≤ P.hfun k (t k) := by
  by_cases hk : k = 0
  · subst hk; simp [pull, dd, htz]
  · have : P.pull t l k = (1 - l) * t k + l * P.d k := by simp [pull, dd, hk]
    rw [this]; exact (P.hfun_toward_le k (ht k) hl0 hl1).1

/-- **Lemma 3** (weak form): pulling toward `dd` never increases the energy. -/
theorem energy_pull_le {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (htz : t 0 = 0)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    P.energy (P.pull t l) ≤ P.energy t := by
  unfold energy
  exact ENNReal.tsum_le_tsum fun k =>
    ENNReal.ofReal_le_ofReal (P.pull_coord_hfun_le ht htz hl0 hl1 k)

/-- **Lemma 3** (strict form): if `t ≠ dd` and `𝒩(t) < ∞`, the pull strictly lowers
the energy for every `λ ∈ (0, 1]`. -/
theorem energy_pull_lt {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (htz : t 0 = 0)
    (hne : ∃ k, t k ≠ P.dd k) (hfin : P.energy t < ⊤)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) :
    P.energy (P.pull t l) < P.energy t := by
  obtain ⟨k, hk⟩ := hne
  have hk0 : k ≠ 0 := by rintro rfl; exact hk (by simp [dd, htz])
  have hddk : P.dd k = P.d k := by simp [dd, hk0]
  have hpk : P.pull t l k = (1 - l) * t k + l * P.d k := by simp [pull, hddk]
  have hstrict : P.hfun k (P.pull t l k) < P.hfun k (t k) := by
    rw [hpk]; exact (P.hfun_toward_le k (ht k) hl0.le hl1).2 hl0 (by rwa [← hddk])
  unfold energy
  refine ENNReal.tsum_lt_tsum (i := k) ?_ (fun j => ENNReal.ofReal_le_ofReal
    (P.pull_coord_hfun_le ht htz hl0.le hl1 j)) ?_
  · exact ne_top_of_le_ne_top hfin.ne (P.energy_pull_le ht htz hl0.le hl1)
  · exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (P.hfun_nonneg k _) hstrict)).mpr
      hstrict

/-- The pulled allocation is feasible at any cap whose square dominates its energy. -/
lemma pull_feasible {Tmax M' : ℝ} {t : ℕ → ℝ} (hT : P.S ≤ Tmax)
    (ht : ∀ k, 0 ≤ t k) (hs : Summable t) (htz : t 0 = 0) (hTpos : 0 < mass t)
    (hTmax : mass t ≤ Tmax) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hE : P.energy (P.pull t l) ≤ ENNReal.ofReal (M' ^ 2)) :
    P.Feasible Tmax M' (P.pull t l) := by
  have hS := P.S_pos
  refine ⟨fun k => by unfold pull; nlinarith [ht k, P.dd_nonneg k],
    (hs.mul_left _).add (P.dd_summable.mul_left _), by simp [pull, dd, htz], ?_, ?_, hE⟩
  · rw [P.mass_pull hs]
    rcases hl0.lt_or_eq with h | h
    · nlinarith
    · rw [← h]; linarith
  · rw [P.mass_pull hs]; nlinarith

/-- |H(pull t λ) − H(t)| ≤ 2λ(S + T) for λ ∈ [0, 1]. -/
lemma H_pull_close {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hs : Summable t) (htz : t 0 = 0)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    |P.H (P.pull t l) - P.H t| ≤ 2 * l * (P.S + mass t) := by
  have hq0 : ∀ k, 0 ≤ P.pull t l k := fun k => by unfold pull; nlinarith [ht k, P.dd_nonneg k]
  have hqs : Summable (P.pull t l) := (hs.mul_left _).add (P.dd_summable.mul_left _)
  set T := mass t
  set Tq := mass (P.pull t l)
  have hTq : Tq = (1 - l) * T + l * P.S := P.mass_pull hs l
  have sp := P.pos_summable hq0 hqs
  have st := P.pos_summable ht hs
  set f : ℕ → ℝ := fun n => max (P.pull t l n - Tq * P.a n) 0 - max (t n - T * P.a n) 0
  set g : ℕ → ℝ := fun n => l * (P.dd n + t n) + l * (P.S + T) * P.a n
  have hT0 := mass_nonneg ht
  have hS0 := P.S_pos
  have hfg : ∀ n, |f n| ≤ g n := by
    intro n
    have h1 := abs_max_sub_max_le_abs (P.pull t l n - Tq * P.a n) (t n - T * P.a n) 0
    have hdiff : (P.pull t l n - Tq * P.a n) - (t n - T * P.a n)
        = l * (P.dd n - t n) - l * (P.S - T) * P.a n := by
      simp only [pull, hTq]; ring
    rw [hdiff] at h1
    have ha := P.a_nonneg n
    have hd := P.dd_nonneg n
    have htn := ht n
    have e1 : |l * (P.dd n - t n)| ≤ l * (P.dd n + t n) := by
      rw [abs_mul, abs_of_nonneg hl0]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) hl0
    have e2 : |l * (P.S - T) * P.a n| ≤ l * (P.S + T) * P.a n := by
      rw [abs_mul, abs_mul, abs_of_nonneg hl0, abs_of_nonneg ha]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) hl0) ha
    exact h1.trans ((abs_sub _ _).trans (by simp only [g]; linarith))
  have hgs : Summable g :=
    ((P.dd_summable.add hs).mul_left l).add (P.a_summable.mul_left (l * (P.S + T)))
  have hfs : Summable (fun n => ‖f n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => by
      rw [Real.norm_eq_abs]; exact hfg n) hgs
  have hsum_g : ∑' n, g n = l * (P.S + T) + l * (P.S + T) * ∑' n, P.a n := by
    simp only [g]
    rw [((P.dd_summable.add hs).mul_left l).tsum_add (P.a_summable.mul_left _),
      tsum_mul_left, tsum_mul_left, P.dd_summable.tsum_add hs]; rfl
  have hHdiff : P.H (P.pull t l) - P.H t = ∑' n, f n := by
    unfold H; rw [sp.tsum_sub st]
  rw [hHdiff]
  have h1 : |∑' n, f n| ≤ ∑' n, |f n| := by
    have := norm_tsum_le_tsum_norm hfs
    simpa only [Real.norm_eq_abs] using this
  have h2 : ∑' n, |f n| ≤ ∑' n, g n :=
    (hfs.congr fun n => Real.norm_eq_abs _).tsum_le_tsum hfg hgs
  have h3 := P.sum_a_le_half
  have h4 : 0 ≤ l * (P.S + T) := mul_nonneg hl0 (by linarith)
  rw [hsum_g] at h2
  nlinarith

/-- D is continuous along the pull at λ = 0 (sequential form, λ_k = 1/(k+2)). -/
theorem D_pull_tendsto {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hs : Summable t) (htz : t 0 = 0) :
    Tendsto (fun k : ℕ => P.D (P.pull t (1 / ((k : ℝ) + 2)))) atTop (𝓝 (P.D t)) := by
  set lk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
  have hl0 : ∀ k, 0 ≤ lk k := fun k => by simp only [lk]; positivity
  have hl1 : ∀ k, lk k ≤ 1 := fun k => by
    simp only [lk]; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hlim : Tendsto lk atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun k : ℕ => 1 / (((k + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      this.comp (tendsto_add_atTop_nat 1)
    exact h2.congr (fun k => by simp only [lk]; push_cast; ring)
  set T := mass t
  have hmass : Tendsto (fun k => mass (P.pull t (lk k))) atTop (𝓝 T) := by
    have : Tendsto (fun k => (1 - lk k) * T + lk k * P.S) atTop (𝓝 ((1 - 0) * T + 0 * P.S)) :=
      ((tendsto_const_nhds.sub hlim).mul tendsto_const_nhds).add
        (hlim.mul tendsto_const_nhds)
    simp only [sub_zero, one_mul, zero_mul, add_zero] at this
    exact this.congr (fun k => (P.mass_pull hs (lk k)).symm)
  have hH : Tendsto (fun k => P.H (P.pull t (lk k))) atTop (𝓝 (P.H t)) := by
    have hb : Tendsto (fun k => 2 * lk k * (P.S + T)) atTop (𝓝 0) := by
      have := ((hlim.const_mul 2).mul_const (P.S + T)); simpa using this
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hb
    rw [Real.norm_eq_abs]; exact P.H_pull_close ht hs htz (hl0 k) (hl1 k)
  have hden : (1 + T) ≠ 0 := by linarith [mass_nonneg ht]
  exact hH.div ((tendsto_const_nhds (x := (1:ℝ))).add hmass) hden

end Picard.H0.Model
