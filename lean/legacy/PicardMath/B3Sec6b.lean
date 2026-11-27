/-
  PicardMath/B3Sec6b.lean — proof of Theorem 6.6 (hidden quasiconvexity, uniqueness of the
  optimal intervention, Dinkelbach characterization). Statements copied verbatim from
  StatementsB3.lean (as `<name>_proof`). Follows paper_body.md L1630–1648.
-/
import PicardMath.B3Sec6a

open scoped BigOperators ENNReal Topology
open Filter Set

noncomputable section

namespace Picard

/-! ### Coordinate facts -/

lemma tbar_eq (c : ℝ) (k : ℕ) : tbar c k = (p k + 3 * d c k) / 2 := by unfold tbar; ring

lemma tbar_nonneg {c : ℝ} (hc : ValidC c) (k : ℕ) : 0 ≤ tbar c k := by
  rw [tbar_eq]; linarith [p_pos k, d_nonneg hc k]

lemma tbar_le {c : ℝ} (hc : ValidC c) (k : ℕ) : tbar c k ≤ 2 * p k := by
  rw [tbar_eq]; linarith [p_pos k, d_le_p hc k]

lemma mQ_eq' (c : ℝ) (t : ℕ → ℝ) (k : ℕ) : mQ c t k = (t k - d c k) / (p k + t k) := by
  unfold mQ; rw [p_mul_mP]; ring

lemma mQ_lt_third_iff {c : ℝ} {t : ℕ → ℝ} {k : ℕ} (ht : 0 ≤ t k) :
    mQ c t k < 1 / 3 ↔ 2 * t k < p k + 3 * d c k := by
  rw [mQ_eq', div_lt_iff₀ (by linarith [p_pos k])]
  constructor <;> intro h <;> linarith

/-- Each `h_n` is strictly convex on `[0, t̄_n]` (paper L1636). -/
lemma hfun_strictConvexOn_icc {c : ℝ} (hc : ValidC c) (k : ℕ) :
    StrictConvexOn ℝ (Icc 0 (tbar c k)) (hfun c k) := by
  have hp := p_pos k
  have hd := d_nonneg hc k
  have hw := w_pos hc k
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Icc _ _)
  · intro x hx; exact (continuousAt_hfun c k hx.1).continuousWithinAt
  · rw [interior_Icc]
    have hφ : StrictMonoOn (fun y => (y - d c k) / (p k + y) ^ 3) (Ioo 0 (tbar c k)) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      · intro x hx
        have : 0 < p k + x := by linarith [hx.1]
        apply ContinuousAt.continuousWithinAt
        apply ContinuousAt.div (by fun_prop) (by fun_prop)
        positivity
      · intro x hx
        rw [interior_Ioo] at hx
        have hpx : 0 < p k + x := by linarith [hx.1]
        have h1 : HasDerivAt (fun y => y - d c k) 1 x := (hasDerivAt_id' x).sub_const (d c k)
        have h2 : HasDerivAt (fun y => (p k + y) ^ 3) ((3 : ℕ) * (p k + x) ^ (3 - 1) * 1) x :=
          (hasDerivAt_pow 3 (p k + x)).comp x ((hasDerivAt_id' x).const_add (p k))
        have hder : HasDerivAt (fun y => (y - d c k) / (p k + y) ^ 3)
            ((1 * (p k + x) ^ 3 - (x - d c k) * ((3 : ℕ) * (p k + x) ^ (3 - 1) * 1)) /
              ((p k + x) ^ 3) ^ 2) x := h1.div h2 (by positivity)
        rw [hder.deriv]
        have h3 : 2 * x < p k + 3 * d c k := by have := hx.2; rw [tbar_eq] at this; linarith
        rw [show (3 : ℕ) - 1 = 2 from rfl]
        push_cast
        have e : (1 * (p k + x) ^ 3 - (x - d c k) * (3 * (p k + x) ^ 2 * 1)) / ((p k + x) ^ 3) ^ 2
            = (p k + 3 * d c k - 2 * x) / (p k + x) ^ 4 := by
          field_simp; ring
        rw [e]
        exact div_pos (by linarith) (by positivity)
    intro x hx y hy hxy
    have hpx : p k + x ≠ 0 := by linarith [hx.1]
    have hpy : p k + y ≠ 0 := by linarith [hy.1]
    rw [deriv_hfun_b3 k hpx, deriv_hfun_b3 k hpy]
    have := hφ hx hy hxy
    have e : ∀ z, p k + z ≠ 0 → 2 * ((z - d c k) / (p k + z)) * (w c k / (p k + z) ^ 2)
        = 2 * w c k * ((z - d c k) / (p k + z) ^ 3) := by
      intro z hz; field_simp
    rw [e x hpx, e y hpy]
    exact mul_lt_mul_of_pos_left this (by positivity)

/-! ### The region 𝒞 -/

lemma mem_regionC {c Tmax M : ℝ} {t : ℕ → ℝ} :
    t ∈ regionC c Tmax M ↔ t 0 = 0 ∧ (∀ k, 1 ≤ k → 0 ≤ t k ∧ t k ≤ tbar c k) ∧
      mass t ≤ Tmax ∧ energy c t ≤ ENNReal.ofReal (M ^ 2) := Iff.rfl

lemma region_mem_Icc {c Tmax M : ℝ} (hc : ValidC c) {t : ℕ → ℝ}
    (h : t ∈ regionC c Tmax M) (k : ℕ) : t k ∈ Icc 0 (tbar c k) := by
  rw [mem_regionC] at h
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [h.1]; exact ⟨le_rfl, tbar_nonneg hc 0⟩
  · exact h.2.1 k hk

lemma region_nonneg {c Tmax M : ℝ} (hc : ValidC c) {t : ℕ → ℝ}
    (h : t ∈ regionC c Tmax M) (k : ℕ) : 0 ≤ t k := (region_mem_Icc hc h k).1

lemma region_summable {c Tmax M : ℝ} (hc : ValidC c) {t : ℕ → ℝ}
    (h : t ∈ regionC c Tmax M) : Summable t :=
  Summable.of_nonneg_of_le (region_nonneg hc h)
    (fun k => (region_mem_Icc hc h k).2.trans (tbar_le hc k)) (p_summable.mul_left 2)

lemma region_energy_lt_top {c Tmax M : ℝ} {t : ℕ → ℝ} (h : t ∈ regionC c Tmax M) :
    energy c t < ⊤ := by
  rw [mem_regionC] at h; exact lt_of_le_of_lt h.2.2.2 ENNReal.ofReal_lt_top

lemma region_feasible {c Tmax M : ℝ} (hc : ValidC c) {t : ℕ → ℝ}
    (h : t ∈ regionC c Tmax M) : Feasible c Tmax M t := by
  have h0 := region_nonneg hc h
  have hs := region_summable hc h
  have hE := region_energy_lt_top h
  rw [mem_regionC] at h
  exact ⟨h0, hs, h.1, mass_pos_of_energy_lt_top hc h0 hs hE, h.2.2.1, h.2.2.2⟩

lemma region_E_le {c Tmax M : ℝ} {t : ℕ → ℝ} (h : t ∈ regionC c Tmax M) :
    ∑' k, mQ c t k ^ 2 ≤ M ^ 2 := by
  obtain ⟨-, hEt⟩ := energy_real (region_energy_lt_top h)
  rw [mem_regionC] at h
  have := h.2.2.2
  rw [hEt] at this
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg M)).mp this

lemma comb_apply (μ₁ μ₂ : ℝ) (s t : ℕ → ℝ) (k : ℕ) :
    (μ₁ • s + μ₂ • t) k = μ₁ * s k + μ₂ * t k := rfl

lemma mass_comb {s t : ℕ → ℝ} (hs : Summable s) (ht : Summable t) (μ₁ μ₂ : ℝ) :
    Summable (μ₁ • s + μ₂ • t) ∧ mass (μ₁ • s + μ₂ • t) = μ₁ * mass s + μ₂ * mass t := by
  have h1 : Summable (fun k => μ₁ * s k + μ₂ * t k) := (hs.mul_left μ₁).add (ht.mul_left μ₂)
  refine ⟨h1, ?_⟩
  show ∑' k, (μ₁ * s k + μ₂ * t k) = _
  rw [(hs.mul_left μ₁).tsum_add (ht.mul_left μ₂), tsum_mul_left, tsum_mul_left]; rfl

/-- Energy along a convex combination (convexity of 𝒩 on 𝒞), with summability. -/
lemma energy_comb {c Tmax M : ℝ} (hc : ValidC c) {s t : ℕ → ℝ} (hs : s ∈ regionC c Tmax M)
    (ht : t ∈ regionC c Tmax M) {μ₁ μ₂ : ℝ} (h1 : 0 ≤ μ₁) (h2 : 0 ≤ μ₂) (h12 : μ₁ + μ₂ = 1) :
    Summable (fun k => mQ c (μ₁ • s + μ₂ • t) k ^ 2) ∧
    (∀ k, mQ c (μ₁ • s + μ₂ • t) k ^ 2 ≤ μ₁ * mQ c s k ^ 2 + μ₂ * mQ c t k ^ 2) ∧
    ∑' k, mQ c (μ₁ • s + μ₂ • t) k ^ 2 ≤
      μ₁ * ∑' k, mQ c s k ^ 2 + μ₂ * ∑' k, mQ c t k ^ 2 := by
  obtain ⟨hsq_s, -⟩ := energy_real (region_energy_lt_top hs)
  obtain ⟨hsq_t, -⟩ := energy_real (region_energy_lt_top ht)
  have hle : ∀ k, mQ c (μ₁ • s + μ₂ • t) k ^ 2 ≤ μ₁ * mQ c s k ^ 2 + μ₂ * mQ c t k ^ 2 := by
    intro k
    have := (hfun_strictConvexOn_icc hc k).convexOn.2 (region_mem_Icc hc hs k)
      (region_mem_Icc hc ht k) h1 h2 h12
    simp only [smul_eq_mul] at this
    exact this
  have hsum : Summable (fun k => μ₁ * mQ c s k ^ 2 + μ₂ * mQ c t k ^ 2) :=
    (hsq_s.mul_left μ₁).add (hsq_t.mul_left μ₂)
  have hz : Summable (fun k => mQ c (μ₁ • s + μ₂ • t) k ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle hsum
  refine ⟨hz, hle, ?_⟩
  calc _ ≤ ∑' k, (μ₁ * mQ c s k ^ 2 + μ₂ * mQ c t k ^ 2) := hz.tsum_le_tsum hle hsum
    _ = _ := by rw [(hsq_s.mul_left μ₁).tsum_add (hsq_t.mul_left μ₂), tsum_mul_left,
      tsum_mul_left]

lemma regionC_convex {c Tmax M : ℝ} (hc : ValidC c) : Convex ℝ (regionC c Tmax M) := by
  intro s hs t ht μ₁ μ₂ h1 h2 h12
  have hss := region_summable hc hs
  have hts := region_summable hc ht
  obtain ⟨hzs, hEz, hEle⟩ := energy_comb hc hs ht h1 h2 h12
  have hEs := region_E_le hs
  have hEt := region_E_le ht
  obtain ⟨-, hm⟩ := mass_comb hss hts μ₁ μ₂
  rw [mem_regionC] at hs ht ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [comb_apply, hs.1, ht.1]; ring
  · intro k hk
    obtain ⟨a1, a2⟩ := hs.2.1 k hk
    obtain ⟨b1, b2⟩ := ht.2.1 k hk
    rw [comb_apply]
    constructor
    · positivity
    · nlinarith
  · rw [hm]
    have := mul_le_mul_of_nonneg_left hs.2.2.1 h1
    have := mul_le_mul_of_nonneg_left ht.2.2.1 h2
    have : μ₁ * Tmax + μ₂ * Tmax = Tmax := by rw [← add_mul, h12, one_mul]
    linarith
  · rw [energy_eq_ofReal hzs]
    apply ENNReal.ofReal_le_ofReal
    nlinarith

/-- Convexity of `H` along a convex combination. -/
lemma H_comb {c : ℝ} (hc : ValidC c) {s t : ℕ → ℝ} (hs0 : ∀ k, 0 ≤ s k) (hss : Summable s)
    (ht0 : ∀ k, 0 ≤ t k) (hts : Summable t) {μ₁ μ₂ : ℝ} (h1 : 0 ≤ μ₁) (h2 : 0 ≤ μ₂) :
    H c (μ₁ • s + μ₂ • t) ≤ μ₁ * H c s + μ₂ * H c t := by
  obtain ⟨hzs, hm⟩ := mass_comb hss hts μ₁ μ₂
  have hz0 : ∀ k, 0 ≤ (μ₁ • s + μ₂ • t) k := fun k => by
    rw [comb_apply]; have := hs0 k; have := ht0 k; positivity
  have hzT : 0 ≤ mass (μ₁ • s + μ₂ • t) := mass_nonneg hz0
  have hps := posterm_summable hc hs0 hss (mass_nonneg hs0)
  have hpt := posterm_summable hc ht0 hts (mass_nonneg ht0)
  have hle : ∀ k, max ((μ₁ • s + μ₂ • t) k - mass (μ₁ • s + μ₂ • t) * a c k) 0 ≤
      μ₁ * max (s k - mass s * a c k) 0 + μ₂ * max (t k - mass t * a c k) 0 := by
    intro k
    rw [comb_apply, hm]
    apply max_le
    · have e : μ₁ * s k + μ₂ * t k - (μ₁ * mass s + μ₂ * mass t) * a c k
          = μ₁ * (s k - mass s * a c k) + μ₂ * (t k - mass t * a c k) := by ring
      rw [e]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) h2)
    · exact add_nonneg (mul_nonneg h1 (le_max_right _ _)) (mul_nonneg h2 (le_max_right _ _))
  unfold H
  calc _ ≤ ∑' k, (μ₁ * max (s k - mass s * a c k) 0 + μ₂ * max (t k - mass t * a c k) 0) :=
        (posterm_summable hc hz0 hzs hzT).tsum_le_tsum hle
          ((hps.mul_left μ₁).add (hpt.mul_left μ₂))
    _ = _ := by rw [(hps.mul_left μ₁).tsum_add (hpt.mul_left μ₂), tsum_mul_left, tsum_mul_left]

/-- The Dinkelbach function `φ(z) = H(z) − b(1+T(z))` is convex along segments. -/
lemma phi_comb {c : ℝ} (hc : ValidC c) {s t : ℕ → ℝ} (hs0 : ∀ k, 0 ≤ s k) (hss : Summable s)
    (ht0 : ∀ k, 0 ≤ t k) (hts : Summable t) {μ₁ μ₂ : ℝ} (h1 : 0 ≤ μ₁) (h2 : 0 ≤ μ₂)
    (h12 : μ₁ + μ₂ = 1) (b : ℝ) :
    H c (μ₁ • s + μ₂ • t) - b * (1 + mass (μ₁ • s + μ₂ • t)) ≤
      μ₁ * (H c s - b * (1 + mass s)) + μ₂ * (H c t - b * (1 + mass t)) := by
  have := H_comb hc hs0 hss ht0 hts h1 h2
  obtain ⟨-, hm⟩ := mass_comb hss hts μ₁ μ₂
  rw [hm]
  have e : μ₁ * (H c s - b * (1 + mass s)) + μ₂ * (H c t - b * (1 + mass t))
      = μ₁ * H c s + μ₂ * H c t - b * (1 + (μ₁ * mass s + μ₂ * mass t)) := by
    rw [show μ₂ = 1 - μ₁ by linarith]; ring
  rw [e]; linarith

lemma D_le_iff {c : ℝ} {t : ℕ → ℝ} (ht : 0 ≤ mass t) (r : ℝ) :
    D c t ≤ r ↔ H c t - r * (1 + mass t) ≤ 0 := by
  unfold D; rw [div_le_iff₀ (by linarith)]; constructor <;> intro h <;> linarith

lemma D_lt_iff {c : ℝ} {t : ℕ → ℝ} (ht : 0 ≤ mass t) (r : ℝ) :
    D c t < r ↔ H c t - r * (1 + mass t) < 0 := by
  unfold D; rw [div_lt_iff₀ (by linarith)]; constructor <;> intro h <;> linarith

/-! ### Thm 6.6 -/

theorem thm_6_6_i_proof {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    (hDd : Dd c ≤ piMinus c / 2) {t : ℕ → ℝ} (hopt : IsOptimal c Tmax M t) :
    t ∈ regionC c Tmax M ∧ ∀ k, mQ c t k < 1 / 3 := by
  have hTb := mass_le_Tbar hc hM hT hopt
  have hact := fun k (hk : 1 ≤ k) (h : mass t * a c k < t k) => opt_active_le_d hc hM hT hopt hk h
  obtain ⟨⟨ht0, hts, ht1, hTpos, hTmax, hE⟩, -⟩ := hopt
  have hpm := piMinus_ge hc
  have hDq := Dd_lt_quarter hc
  have hT1 : mass t ≤ 1 := by
    refine hTb.trans ?_
    unfold Tbar
    rw [div_le_one (by linarith)]; linarith
  -- key: 2 t_k < p_k + 3 d_k for every k
  have key : ∀ k, 2 * t k < p k + 3 * d c k := by
    intro k
    have hp := p_pos k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [ht1]; linarith [d_nonneg hc 0]
    · by_cases h : mass t * a c k < t k
      · have := hact k hk h; linarith [d_pos hc hk]
      · push Not at h
        have ha : a c k ≤ p k * (1 - u c k) / 2 := by unfold a u; ring_nf; rfl
        have hdk : d c k = p k * u c k := by unfold d u; ring
        have hu := u_pos hc hk
        have haa := a_nonneg hc k
        have : mass t * a c k ≤ a c k := by nlinarith
        rw [hdk]; nlinarith
  refine ⟨?_, fun k => (mQ_lt_third_iff (ht0 k)).mpr (key k)⟩
  refine ⟨ht1, fun k _ => ⟨ht0 k, ?_⟩, hTmax, hE⟩
  rw [tbar_eq]; linarith [key k]

theorem thm_6_6_ii_proof {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    (hDd : Dd c ≤ piMinus c / 2) :
    Convex ℝ (regionC c Tmax M) ∧
    StrictConvexOn ℝ (regionC c Tmax M) (fun t => (energy c t).toReal) ∧
    QuasiconvexOn ℝ (regionC c Tmax M) (D c) ∧
    ∀ t ∈ regionC c Tmax M,
      (∃ ε > 0, ∀ s ∈ regionC c Tmax M, ∑' k, |s k - t k| < ε → D c t ≤ D c s) →
      ∀ s ∈ regionC c Tmax M, D c t ≤ D c s := by
  have hconv := regionC_convex (Tmax := Tmax) (M := M) hc
  refine ⟨hconv, ⟨hconv, ?_⟩, ?_, ?_⟩
  · -- strict convexity of the energy
    intro s hs t ht hst μ₁ μ₂ h1 h2 h12
    obtain ⟨hzs, hle, -⟩ := energy_comb hc hs ht h1.le h2.le h12
    obtain ⟨hsq_s, hEs⟩ := energy_real (region_energy_lt_top hs)
    obtain ⟨hsq_t, hEt⟩ := energy_real (region_energy_lt_top ht)
    obtain ⟨k, hk⟩ : ∃ k, s k ≠ t k := by
      by_contra hno; push Not at hno; exact hst (funext hno)
    have hlt : mQ c (μ₁ • s + μ₂ • t) k ^ 2 < μ₁ * mQ c s k ^ 2 + μ₂ * mQ c t k ^ 2 := by
      have := (hfun_strictConvexOn_icc hc k).2 (region_mem_Icc hc hs k) (region_mem_Icc hc ht k)
        hk h1 h2 h12
      simp only [smul_eq_mul] at this
      exact this
    have hsum : Summable (fun k => μ₁ * mQ c s k ^ 2 + μ₂ * mQ c t k ^ 2) :=
      (hsq_s.mul_left μ₁).add (hsq_t.mul_left μ₂)
    have hstrict := Summable.tsum_lt_tsum hle hlt hzs hsum
    rw [(hsq_s.mul_left μ₁).tsum_add (hsq_t.mul_left μ₂), tsum_mul_left, tsum_mul_left]
      at hstrict
    simp only [smul_eq_mul]
    rw [energy_eq_ofReal hzs, hEs, hEt,
      ENNReal.toReal_ofReal (tsum_nonneg (fun _ => sq_nonneg _)),
      ENNReal.toReal_ofReal (tsum_nonneg (fun _ => sq_nonneg _)),
      ENNReal.toReal_ofReal (tsum_nonneg (fun _ => sq_nonneg _))]
    exact hstrict
  · -- quasiconvexity of D
    intro r s hs t ht μ₁ μ₂ h1 h2 h12
    obtain ⟨hsR, hsr⟩ := hs
    obtain ⟨htR, htr⟩ := ht
    refine ⟨hconv hsR htR h1 h2 h12, ?_⟩
    have hs0 := region_nonneg hc hsR
    have ht0 := region_nonneg hc htR
    have hzR := hconv hsR htR h1 h2 h12
    rw [D_le_iff (mass_nonneg (region_nonneg hc hzR))]
    rw [D_le_iff (mass_nonneg hs0)] at hsr
    rw [D_le_iff (mass_nonneg ht0)] at htr
    have := phi_comb hc hs0 (region_summable hc hsR) ht0 (region_summable hc htR) h1 h2 h12 r
    have e1 := mul_le_mul_of_nonneg_left hsr h1
    have e2 := mul_le_mul_of_nonneg_left htr h2
    linarith
  · -- local minimizers are global
    intro t ht ⟨ε, hε, hloc⟩ s hs
    by_contra hcon
    push Not at hcon
    have hs0 := region_nonneg hc hs
    have ht0 := region_nonneg hc ht
    have hss := region_summable hc hs
    have hts := region_summable hc ht
    set b := D c t
    set L := ∑' k, |s k - t k| with hL
    have hLs : Summable (fun k => |s k - t k|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
        (fun k => abs_le.mpr ⟨by linarith [hs0 k, ht0 k], by linarith [hs0 k, ht0 k]⟩)
        (hss.add hts)

    have hL0 : 0 ≤ L := tsum_nonneg (fun _ => abs_nonneg _)
    set lam := min (1 / 2) (ε / (2 * (L + 1))) with hlam
    have hlam0 : 0 < lam := lt_min (by norm_num) (by positivity)
    have hlam1 : lam ≤ 1 / 2 := min_le_left _ _
    have hlam2 : lam ≤ ε / (2 * (L + 1)) := min_le_right _ _
    set z := lam • s + (1 - lam) • t with hz
    have hzR : z ∈ regionC c Tmax M := hconv hs ht hlam0.le (by linarith) (by ring)
    have hzt : ∀ k, |z k - t k| = lam * |s k - t k| := by
      intro k
      rw [hz, comb_apply, show lam * s k + (1 - lam) * t k - t k = lam * (s k - t k) by ring,
        abs_mul, abs_of_pos hlam0]
    have hdist : ∑' k, |z k - t k| < ε := by
      rw [tsum_congr hzt, tsum_mul_left]
      have hLε : lam * L ≤ ε / (2 * (L + 1)) * L := mul_le_mul_of_nonneg_right hlam2 hL0
      have : ε / (2 * (L + 1)) * L < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
      linarith
    have hbz := hloc z hzR hdist
    -- but D(z) < D(t)
    have hsb : H c s - b * (1 + mass s) < 0 := (D_lt_iff (mass_nonneg hs0) b).mp hcon
    have htb : H c t - b * (1 + mass t) = 0 := by
      show H c t - H c t / (1 + mass t) * (1 + mass t) = 0
      have : 0 < 1 + mass t := by linarith [mass_nonneg ht0]
      field_simp; ring
    have hφ := phi_comb (μ₁ := lam) (μ₂ := 1 - lam) hc hs0 hss ht0 hts hlam0.le (by linarith)
      (by ring) b

    rw [htb, mul_zero, add_zero] at hφ
    have hzlt : H c z - b * (1 + mass z) < 0 := by
      have := mul_neg_of_pos_of_neg hlam0 hsb; linarith
    have := (D_lt_iff (mass_nonneg (region_nonneg hc hzR)) b).mpr hzlt
    linarith

theorem thm_6_6_iii_proof {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    (hDd : Dd c ≤ piMinus c / 2) :
    ∃! t, IsOptimal c Tmax M t := by
  obtain ⟨t, ht, -⟩ := thm_5_6_item1_proof hc ⟨dd c, dd_feasible hc hM.le hT⟩
  refine ⟨t, ht, fun t' ht' => ?_⟩
  by_contra hne
  obtain ⟨hconv, hstrict, hqc, -⟩ := thm_6_6_ii_proof hc hM hT hDd
  have hR := (thm_6_6_i_proof hc hM hT hDd ht).1
  have hR' := (thm_6_6_i_proof hc hM hT hDd ht').1
  have hαt := alphaMix_eq_of_optimal ht
  have hαt' := alphaMix_eq_of_optimal ht'
  set α := alphaMix c Tmax M
  have hDt : D c t ≤ α := by rw [hαt, lemma_4_4_item1_proof hc ht.1.1 ht.1.2.1]
  have hDt' : D c t' ≤ α := by rw [hαt', lemma_4_4_item1_proof hc ht'.1.1 ht'.1.2.1]
  set m := (1 / 2 : ℝ) • t' + (1 / 2 : ℝ) • t with hm
  have hmQ := hqc α ⟨hR', hDt'⟩ ⟨hR, hDt⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  obtain ⟨hmR, hmD⟩ := hmQ
  have hmF := region_feasible hc hmR
  have hmopt : IsOptimal c Tmax M m := by
    refine ⟨hmF, fun s hs => ?_⟩
    rw [lemma_4_4_item1_proof hc hmF.1 hmF.2.1]
    calc D c m ≤ α := hmD
      _ ≤ dTV c s := alphaMix_le hs
  have hEm := cor_5_7_proof hc hmopt
  have hEt := cor_5_7_proof hc ht
  have hEt' := cor_5_7_proof hc ht'
  have hlt := hstrict.2 hR' hR hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt
  rw [← hm, hEm, hEt, hEt', ENNReal.toReal_ofReal (sq_nonneg M)] at hlt
  linarith

lemma Fdink_bdd {c Tmax M : ℝ} (hc : ValidC c) (α : ℝ) :
    BddBelow ((fun t => H c t - α * (1 + mass t)) '' regionC c Tmax M) := by
  refine ⟨-(|α| * (1 + Tmax)), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have hT0 := mass_nonneg (region_nonneg hc ht)
  have hTm : mass t ≤ Tmax := ((mem_regionC).mp ht).2.2.1
  have hH := H_nonneg (c := c) t
  have h1 : α * (1 + mass t) ≤ |α| * (1 + mass t) :=
    mul_le_mul_of_nonneg_right (le_abs_self α) (by linarith)
  have h2 : |α| * (1 + mass t) ≤ |α| * (1 + Tmax) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg α)
  simp only
  linarith

theorem thm_6_6_iv_proof {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax)
    (hDd : Dd c ≤ piMinus c / 2) {t : ℕ → ℝ} (hopt : IsOptimal c Tmax M t) :
    Antitone (Fdink c Tmax M) ∧
    Fdink c Tmax M (alphaMix c Tmax M) = 0 ∧
    (∀ α, Fdink c Tmax M α = 0 → α = alphaMix c Tmax M) ∧
    ∀ s ∈ regionC c Tmax M,
      H c t - alphaMix c Tmax M * (1 + mass t) ≤ H c s - alphaMix c Tmax M * (1 + mass s) := by
  have htR := (thm_6_6_i_proof hc hM hT hDd hopt).1
  have hα := alphaMix_eq_of_optimal hopt
  obtain ⟨⟨ht0, hts, ht1, hTpos, hTmax, hE⟩, hmin⟩ := hopt
  set α' := alphaMix c Tmax M
  have h1T : 0 < 1 + mass t := by linarith
  have hαD : α' = H c t / (1 + mass t) := by rw [hα, lemma_4_4_item1_proof hc ht0 hts]; rfl
  have ht_zero : H c t - α' * (1 + mass t) = 0 := by rw [hαD]; field_simp; ring
  have hs_ge : ∀ s ∈ regionC c Tmax M, 0 ≤ H c s - α' * (1 + mass s) := by
    intro s hs
    have hsF := region_feasible hc hs
    have h1 := alphaMix_le hsF
    rw [lemma_4_4_item1_proof hc hsF.1 hsF.2.1] at h1
    unfold D at h1

    rw [le_div_iff₀ (by linarith [mass_nonneg hsF.1])] at h1
    linarith
  have hne : ∀ β : ℝ, ((fun t => H c t - β * (1 + mass t)) '' regionC c Tmax M).Nonempty :=
    fun β => ⟨_, t, htR, rfl⟩
  have hF0 : Fdink c Tmax M α' = 0 := by
    unfold Fdink
    refine (show IsLeast ((fun t => H c t - α' * (1 + mass t)) '' regionC c Tmax M) 0 from
      ⟨⟨t, htR, ht_zero⟩, ?_⟩).csInf_eq
    rintro _ ⟨s, hs, rfl⟩
    exact hs_ge s hs
  refine ⟨?_, hF0, ?_, fun s hs => by rw [ht_zero]; exact hs_ge s hs⟩
  · intro β β' hle
    unfold Fdink
    refine le_csInf (hne β) ?_
    rintro _ ⟨s, hs, rfl⟩
    refine csInf_le_of_le (Fdink_bdd hc β') ⟨s, hs, rfl⟩ ?_
    have := mass_nonneg (region_nonneg hc hs)
    simp only
    nlinarith
  · intro β hβ
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · -- β < α*: F(β) ≥ α* − β > 0
      have : α' - β ≤ Fdink c Tmax M β := by
        unfold Fdink
        refine le_csInf (hne β) ?_
        rintro _ ⟨s, hs, rfl⟩
        have h0 := hs_ge s hs
        have := mass_nonneg (region_nonneg hc hs)
        simp only
        nlinarith
      linarith
    · -- β > α*: F(β) ≤ (α* − β)(1+T*) < 0
      have : Fdink c Tmax M β ≤ H c t - β * (1 + mass t) := by
        unfold Fdink
        exact csInf_le (Fdink_bdd hc β) ⟨t, htR, rfl⟩
      nlinarith

end Picard
