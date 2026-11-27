import PicardMath.H0.Compactness
import PicardMath.H0.Pull
import PicardMath.H0.ValueCriterion

/-! A2: the optimal value M ↦ α*(M) = `alphaMix Tmax M` is strictly decreasing and
continuous on the existence domain {M | 1 ≤ M, M² < 𝒩(0)}.

Route (no Theorem 6.6): strict decrease from L5 `saturation`; right continuity
from Lemma 1 `seq_lsc`; left continuity from Lemma 3 (`energy_pull_lt`,
`D_pull_tendsto`). The two endpoint limits are not part of this file. -/
open scoped BigOperators ENNReal
open Filter Topology Set
noncomputable section
namespace Picard.H0.Model
variable (P : Model)

/-- The existence domain of L1′. -/
def Dom : Set ℝ := {M | 1 ≤ M ∧ ENNReal.ofReal (M ^ 2) < P.energy 0}

lemma alphaMix_eq_D_of_optimal {Tmax M : ℝ} {t : ℕ → ℝ} (hopt : P.IsOptimal Tmax M t) :
    P.alphaMix Tmax M = P.D t := by
  rw [P.alphaMix_eq_of_optimal hopt, P.dTV_eq_D hopt.1.1 hopt.1.2.1]

lemma alphaMix_le_D {Tmax M : ℝ} {t : ℕ → ℝ} (hF : P.Feasible Tmax M t) :
    P.alphaMix Tmax M ≤ P.D t := by
  have hbdd : BddBelow (P.dTV '' {s | P.Feasible Tmax M s}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [P.dTV_eq_D hs.1 hs.2.1]; exact P.D_nonneg hs.1
  have := csInf_le hbdd ⟨t, hF, rfl⟩
  rwa [P.dTV_eq_D hF.1 hF.2.1] at this

lemma ofReal_sq_mono {M₁ M₂ : ℝ} (h0 : 0 ≤ M₁) (h : M₁ ≤ M₂) :
    ENNReal.ofReal (M₁ ^ 2) ≤ ENNReal.ofReal (M₂ ^ 2) :=
  ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h0 h 2)

/-- **A2 (i)**: strictly decreasing on the domain. -/
theorem alphaMix_strictAntiOn {Tmax : ℝ} (hT : P.S ≤ Tmax) :
    StrictAntiOn (fun M => P.alphaMix Tmax M) P.Dom := by
  intro M₁ h₁ M₂ h₂ h12
  obtain ⟨t₁, ht₁⟩ := P.exists_optimal h₁.1 hT h₁.2
  obtain ⟨t₂, ht₂⟩ := P.exists_optimal h₂.1 hT h₂.2
  simp only
  rw [P.alphaMix_eq_D_of_optimal ht₁, P.alphaMix_eq_D_of_optimal ht₂]
  have hM0 : 0 ≤ M₁ := by linarith [h₁.1]
  have hF : P.Feasible Tmax M₂ t₁ := by
    obtain ⟨a, b, c, d, e, f⟩ := ht₁.1
    exact ⟨a, b, c, d, e, f.trans (ofReal_sq_mono hM0 h12.le)⟩
  have hle := ht₂.2 t₁ hF
  rcases hle.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have hopt₂ : P.IsOptimal Tmax M₂ t₁ := ⟨hF, fun s hs => heq ▸ ht₂.2 s hs⟩
    have e1 := P.saturation ht₁
    have e2 := P.saturation hopt₂
    rw [e1] at e2
    have := (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp e2
    nlinarith

/-- Right continuity in ε–δ form. -/
lemma alphaMix_right {Tmax M : ℝ} (hT : P.S ≤ Tmax) (hM : M ∈ P.Dom) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ a ∈ P.Dom, M ≤ a → a < M + δ →
      P.alphaMix Tmax M - ε < P.alphaMix Tmax a := by
  by_contra hcon
  push Not at hcon
  have hseq : ∀ k : ℕ, ∃ a ∈ P.Dom, M ≤ a ∧ a < M + 1 / ((k : ℝ) + 1) ∧
      P.alphaMix Tmax a ≤ P.alphaMix Tmax M - ε := fun k =>
    hcon (1 / ((k : ℝ) + 1)) (by positivity)
  choose a ha hMa haM hval using hseq
  have halim : Tendsto a atTop (𝓝 M) := by
    have h1 : Tendsto (fun k : ℕ => M + 1 / ((k : ℝ) + 1)) atTop (𝓝 (M + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 hMa
      (fun k => (haM k).le)
  have hopt : ∀ k, ∃ t, P.IsOptimal Tmax (a k) t := fun k =>
    P.exists_optimal (ha k).1 hT (ha k).2
  choose t ht using hopt
  obtain ⟨ts, -, -, -, -, -, hfeas, -, hD, -⟩ :=
    P.seq_lsc (Ms := a) (t := t) (b := fun _ => P.alphaMix Tmax M - ε) halim
      (fun k => (ht k).1) tendsto_const_nhds
      (fun k => by rw [← P.alphaMix_eq_D_of_optimal (ht k)]; exact hval k) hM.2
  have := P.alphaMix_le_D hfeas
  linarith

/-- Left continuity in ε–δ form. -/
lemma alphaMix_left {Tmax M : ℝ} (hT : P.S ≤ Tmax) (hM : M ∈ P.Dom) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ a ∈ P.Dom, M - δ < a → a ≤ M →
      P.alphaMix Tmax a < P.alphaMix Tmax M + ε := by
  obtain ⟨t, ht⟩ := P.exists_optimal hM.1 hT hM.2
  have hF0 := ht.1
  obtain ⟨ht0, hts, htz, hTpos, hTmax, hE⟩ := hF0
  rw [P.alphaMix_eq_D_of_optimal ht]
  have hev := (P.D_pull_tendsto ht0 hts htz).eventually (gt_mem_nhds (a := P.D t + ε)
    (by linarith))
  obtain ⟨k, hk⟩ := hev.exists
  set l : ℝ := 1 / ((k : ℝ) + 2)
  have hl0 : 0 < l := by positivity
  have hl1 : l ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  set q := P.pull t l
  have hM0 : 0 < M := by linarith [hM.1]
  by_cases hdd : ∃ j, t j ≠ P.dd j
  · -- strict energy slack
    have hsat := P.saturation ht
    have hlt : P.energy q < ENNReal.ofReal (M ^ 2) := by
      rw [← hsat]
      exact P.energy_pull_lt ht0 htz hdd (by rw [hsat]; exact ENNReal.ofReal_lt_top) hl0 hl1
    set e := (P.energy q).toReal
    have hqfin : P.energy q ≠ ⊤ := ne_top_of_lt (hlt.trans ENNReal.ofReal_lt_top)
    have he : P.energy q = ENNReal.ofReal e := (ENNReal.ofReal_toReal hqfin).symm
    have he0 : 0 ≤ e := ENNReal.toReal_nonneg
    have heM : e < M ^ 2 := by
      rw [he] at hlt; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt
    refine ⟨(M ^ 2 - e) / (2 * M), div_pos (by linarith) (by linarith), ?_⟩
    intro b hb hb1 _
    have hδM : (M ^ 2 - e) / (2 * M) ≤ M := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hb0 : 0 ≤ M - (M ^ 2 - e) / (2 * M) := by linarith
    have hsq : e ≤ b ^ 2 := by
      have h1 : (M - (M ^ 2 - e) / (2 * M)) ^ 2 ≤ b ^ 2 :=
        pow_le_pow_left₀ hb0 hb1.le 2
      have h3 : (M - (M ^ 2 - e) / (2 * M)) ^ 2 =
          M ^ 2 - (M ^ 2 - e) + ((M ^ 2 - e) / (2 * M)) ^ 2 := by
        field_simp; ring
      linarith [sq_nonneg ((M ^ 2 - e) / (2 * M))]
    have hF : P.Feasible Tmax b q :=
      P.pull_feasible hT ht0 hts htz hTpos hTmax hl0.le hl1
        (by rw [he]; exact ENNReal.ofReal_le_ofReal hsq)
    exact lt_of_le_of_lt (P.alphaMix_le_D hF) hk
  · -- t = dd: then q = dd, which has energy 1 ≤ b² for every b ≥ 1
    push Not at hdd
    refine ⟨1, one_pos, fun b hb _ _ => ?_⟩
    have hqdd : q = P.dd := by
      funext j; simp only [q, pull, hdd j]; ring
    have hF : P.Feasible Tmax b q := by
      rw [hqdd]; exact P.dd_feasible hb.1 hT
    exact lt_of_le_of_lt (P.alphaMix_le_D hF) hk

/-- **A2 (ii)**: continuous on the domain. -/
theorem alphaMix_continuousOn {Tmax : ℝ} (hT : P.S ≤ Tmax) :
    ContinuousOn (fun M => P.alphaMix Tmax M) P.Dom := by
  rw [Metric.continuousOn_iff]
  intro M hM ε hε
  obtain ⟨δ₁, hδ₁, hR⟩ := P.alphaMix_right hT hM hε
  obtain ⟨δ₂, hδ₂, hL⟩ := P.alphaMix_left hT hM hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun a ha hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hanti := P.alphaMix_strictAntiOn hT
  rw [abs_lt] at hdist ⊢
  rcases le_or_gt M a with h | h
  · have h1 := hR a ha h (by linarith [min_le_left δ₁ δ₂])
    have h2 : P.alphaMix Tmax a ≤ P.alphaMix Tmax M := by
      rcases h.lt_or_eq with h' | h'
      · exact (hanti hM ha h').le
      · rw [h']
    constructor <;> linarith
  · have h1 := hL a ha (by linarith [min_le_right δ₁ δ₂]) h.le
    have h2 := (hanti ha hM h).le
    constructor <;> linarith

/-- **A2** for (H₀): under `Σ u² = ∞` the domain is all of `[1, ∞)`. -/
theorem dom_of_divergent (hdiv : ¬ Summable (fun k => P.u (k+1) ^ 2)) {M : ℝ}
    (hM : 1 ≤ M) : M ∈ P.Dom :=
  ⟨hM, by rw [P.energy_zero_eq_top_of_divergent hdiv]; exact ENNReal.ofReal_lt_top⟩

end Picard.H0.Model
