import PicardMath.H0R.Relaxed

/-! One-sided energy derivatives along summable affine directions. -/

open Filter Topology Set
open scoped ENNReal

noncomputable section

namespace Picard.H0.Model

variable (P : Model)

def ridgeCoord (lam U : ℝ) (t : ℕ → ℝ) (k : ℕ) : ℝ :=
  (t k - P.d k) / (P.p k + t k + lam * (1 + U))

def energyAtReal (lam U : ℝ) (t : ℕ → ℝ) : ℝ :=
  ∑' k, P.ridgeCoord lam U t k ^ 2

def ridgeSlope (lam U : ℝ) (t v : ℕ → ℝ) (V : ℝ) (k : ℕ) : ℝ :=
  let f := P.ridgeCoord lam U t k
  2 * f * ((1 - f) * v k - f * lam * V) / (P.p k + t k + lam * (1 + U))

private lemma denom_ge {lam U : ℝ} (hl : 0 < lam) (hU : 0 ≤ U) {t : ℕ → ℝ}
    (ht : ∀ k, 0 ≤ t k) (k : ℕ) : lam ≤ P.p k + t k + lam * (1 + U) := by
  nlinarith [(P.p_pos k).le, ht k, mul_nonneg hl.le hU]

private lemma ridgeCoord_le {lam U : ℝ} (hl : 0 < lam) (hU : 0 ≤ U)
    {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (k : ℕ) :
    |P.ridgeCoord lam U t k| ≤ 1 ∧
      |P.ridgeCoord lam U t k| ≤ (t k + P.d k) / lam := by
  have hd := P.denom_ge hl hU ht k
  have hd0 := hl.trans_le hd
  have hdp : P.d k ≤ P.p k := mul_le_of_le_one_right (P.p_pos k).le (P.u_le_one k)
  rw [ridgeCoord, abs_div, abs_of_pos hd0]
  constructor
  · rw [div_le_one hd0]
    apply abs_le.mpr
    constructor <;> nlinarith [ht k, (P.d_pos k).le, mul_nonneg hl.le hU]
  · exact (div_le_div_of_nonneg_left (abs_nonneg _) hl hd).trans
      (div_le_div_of_nonneg_right
        (abs_le.mpr ⟨by linarith [ht k], by linarith [(P.d_pos k).le]⟩) hl.le)

lemma summable_ridgeCoord_sq {lam U : ℝ} (hl : 0 < lam) (hU : 0 ≤ U)
    {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hs : Summable t) :
    Summable (fun k => P.ridgeCoord lam U t k ^ 2) := by
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_)
    ((hs.add P.summable_dR).div_const lam)
  have h := P.ridgeCoord_le hl hU ht k
  rw [← sq_abs, pow_two]
  exact (mul_le_of_le_one_left (abs_nonneg _) h.1).trans h.2

lemma energyAt_eq_ofReal {lam U : ℝ} (hl : 0 < lam) (hU : 0 ≤ U)
    {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hs : Summable t) :
    P.energyAt lam U t = ENNReal.ofReal (P.energyAtReal lam U t) :=
  (ENNReal.ofReal_tsum_of_nonneg (fun k => sq_nonneg (P.ridgeCoord lam U t k))
    (P.summable_ridgeCoord_sq hl hU ht hs)).symm

lemma energyAtReal_slope {lam U V : ℝ} (hl : 0 < lam) (hU : 0 ≤ U)
    {t v : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hs : Summable t) (hv : Summable v)
    (hpath : ∀ᶠ e : ℝ in 𝓝[>] 0, (∀ k, 0 ≤ t k + e * v k) ∧ 0 ≤ U + e * V) :
    Tendsto (fun e : ℝ =>
      (P.energyAtReal lam (U + e * V) (fun k => t k + e * v k) - P.energyAtReal lam U t) / e)
      (𝓝[>] 0) (𝓝 (∑' k, P.ridgeSlope lam U t v V k)) := by
  let f (e : ℝ) (k : ℕ) := P.ridgeCoord lam (U + e * V) (fun n => t n + e * v n) k
  let q (e : ℝ) (k : ℕ) := P.p k + (t k + e * v k) + lam * (1 + (U + e * V))
  let g (e : ℝ) (k : ℕ) :=
    (f e k + f 0 k) * ((1 - f 0 k) * v k - f 0 k * lam * V) / q e k
  have hf0 (k : ℕ) : f 0 k = P.ridgeCoord lam U t k := by simp [f]
  have hq0 (k : ℕ) : 0 < q 0 k := hl.trans_le (by simpa [q] using P.denom_ge hl hU ht k)
  have hcont (k : ℕ) : ContinuousAt (f · k) 0 := by
    change ContinuousAt (fun e : ℝ => (t k + e * v k - P.d k) / q e k) 0
    refine ContinuousAt.div (by fun_prop) ?_ (hq0 k).ne'
    dsimp [q]
    fun_prop
  have hlim (k : ℕ) : Tendsto (g · k) (𝓝[>] 0) (𝓝 (P.ridgeSlope lam U t v V k)) := by
    have hq : ContinuousAt (q · k) 0 := by
      dsimp [q]
      fun_prop
    have hc : ContinuousAt (g · k) 0 :=
      ((hcont k).add continuousAt_const |>.mul continuousAt_const).div hq (hq0 k).ne'
    have h0 : g 0 k = P.ridgeSlope lam U t v V k := by
      simp only [g, hf0, q, zero_mul, add_zero, ridgeSlope, two_mul]
    rw [← h0]
    exact hc.continuousWithinAt.tendsto
  have hgBound : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ k,
      ‖g e k‖ ≤ 2 * (2 * |v k| + (t k + P.d k) * |V|) / lam := by
    filter_upwards [hpath] with e he k
    have hq := P.denom_ge hl he.2 he.1 k
    have hp := P.ridgeCoord_le hl he.2 he.1 k
    have hf := P.ridgeCoord_le hl hU ht k
    have hsum : |f e k + f 0 k| ≤ 2 :=
      (abs_add_le _ _).trans (by rw [hf0]; exact add_le_add hp.1 hf.1 |>.trans (by norm_num))
    have hsub : |1 - f 0 k| ≤ 2 := by
      refine (abs_sub _ _).trans ?_
      rw [hf0, abs_one]
      linarith [hf.1]
    have hV : |f 0 k * lam * V| ≤ (t k + P.d k) * |V| := by
      rw [abs_mul, abs_mul, abs_of_pos hl, hf0]
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hl).mp hf.2) (abs_nonneg _)
    have hlin : |(1 - f 0 k) * v k - f 0 k * lam * V| ≤
        2 * |v k| + (t k + P.d k) * |V| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hsub (abs_nonneg _)) hV
    rw [Real.norm_eq_abs]
    unfold g
    rw [abs_div, abs_mul, abs_of_pos (hl.trans_le hq)]
    exact (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hl hq).trans
      (div_le_div_of_nonneg_right (mul_le_mul hsum hlin (abs_nonneg _) (by norm_num)) hl.le)
  have hb : Summable (fun k => 2 * (2 * |v k| + (t k + P.d k) * |V|) / lam) :=
    ((hv.abs.mul_left 2 |>.add ((hs.add P.summable_dR).mul_right |V|)).mul_left 2).div_const lam
  refine (tendsto_tsum_of_dominated_convergence hb hlim hgBound).congr' ?_
  filter_upwards [hpath, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with e he he0
  have hu := hs.add (hv.mul_left e)
  have h1 := P.summable_ridgeCoord_sq hl he.2 he.1 hu
  have h0 := P.summable_ridgeCoord_sq hl hU ht hs
  unfold energyAtReal
  rw [← h1.tsum_sub h0, ← tsum_div_const]
  apply tsum_congr
  intro k
  have hq := (hl.trans_le (P.denom_ge hl he.2 he.1 k)).ne'
  have hq' := (hl.trans_le (P.denom_ge hl hU ht k)).ne'
  have he' : e ≠ 0 := ne_of_gt he0
  unfold g
  rw [hf0]
  unfold f q ridgeCoord
  field_simp [hq, hq', he']
  ring

lemma energyAtReal_tendsto {lam U V : ℝ} (hl : 0 < lam) (hU : 0 ≤ U)
    {t v : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hs : Summable t) (hv : Summable v)
    (hpath : ∀ᶠ e : ℝ in 𝓝[>] 0, (∀ k, 0 ≤ t k + e * v k) ∧ 0 ≤ U + e * V) :
    Tendsto (fun e : ℝ => P.energyAtReal lam (U + e * V) (fun k => t k + e * v k))
      (𝓝[>] 0) (𝓝 (P.energyAtReal lam U t)) := by
  have h := P.energyAtReal_slope hl hU ht hs hv hpath
  have he : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim := (h.mul he).add (tendsto_const_nhds (x := P.energyAtReal lam U t))
  simp only [mul_zero, zero_add] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with e he
  rw [div_mul_cancel₀ _ (ne_of_gt he)]
  ring

lemma energyAtReal_eventually_lt {lam U V : ℝ} (hl : 0 < lam) (hU : 0 ≤ U)
    {t v : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hs : Summable t) (hv : Summable v)
    (hpath : ∀ᶠ e : ℝ in 𝓝[>] 0, (∀ k, 0 ≤ t k + e * v k) ∧ 0 ≤ U + e * V)
    (hneg : (∑' k, P.ridgeSlope lam U t v V k) < 0) :
    ∀ᶠ e : ℝ in 𝓝[>] 0,
      P.energyAtReal lam (U + e * V) (fun k => t k + e * v k) < P.energyAtReal lam U t := by
  filter_upwards [(P.energyAtReal_slope hl hU ht hs hv hpath).eventually (Iio_mem_nhds hneg),
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with e h he
  have hh := mul_neg_of_neg_of_pos h (show 0 < e from he)
  rw [div_mul_cancel₀ _ (ne_of_gt he)] at hh
  exact sub_neg.mp hh

end Picard.H0.Model
