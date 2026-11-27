import PicardMath.H0R.Compactness
import PicardMath.H0U.Uniqueness

/-! Convergence to the unregularized problem as the ridge level decreases to zero. -/

open Filter Topology Set
open scoped ENNReal

noncomputable section

namespace Picard.H0.Model

variable (P : Model)

lemma alphaMix_lt_piMinus {Tmax M : ℝ} (hM : 1 ≤ M) (hT : P.S ≤ Tmax) :
    P.alphaMix Tmax M < P.piMinus :=
  (P.alphaMix_le_D (P.dd_feasible hM hT)).trans_lt
    (P.D_dd_le.trans_lt (P.S_div_lt_half_piMinus.trans (half_lt_self P.piMinus_pos)))

private lemma ridge_subseq_zero {Tmax M : ℝ} (hdiv : P.energy 0 = ⊤)
    {lams : ℕ → ℝ} (hl : Tendsto lams atTop (𝓝 0))
    {t : ℕ → ℕ → ℝ} (hF : ∀ j, P.FeasibleR (lams j) Tmax M (t j)) :
    ∃ (ts : ℕ → ℝ) (U : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ n, Tendsto (fun j => t (φ j) n) atTop (𝓝 (ts n))) ∧
      Tendsto (fun j => mass (t (φ j))) atTop (𝓝 U) ∧
      P.Feasible Tmax M ts ∧ mass ts ≤ U ∧
      Tendsto (fun j => P.D (t (φ j))) atTop (𝓝 (P.DAt U ts)) := by
  obtain ⟨ts, U, φ, hφ, hc, hm, hn, hs, hz, hmass, hU⟩ := P.ridge_coord_subseq hF
  have hU0 := (mass_nonneg hn).trans hmass
  have hE := P.energyAt_le_of_coord le_rfl hU0 hn (hl.comp hφ.tendsto_atTop) hm hc
    (fun j => (hF (φ j)).2.2.2.2)
  rw [P.energyAt_zero] at hE
  have hpos := P.mass_pos_of_energy_lt_energy_zero hn hs
    (hE.trans_lt (by rw [hdiv]; exact ENNReal.ofReal_lt_top))
  exact ⟨ts, U, φ, hφ, hc, hm, ⟨hn, hs, hz, hpos, hmass.trans hU, hE⟩, hmass,
    P.D_tendsto_DAt hU0 (fun j => hF (φ j)) hm hc⟩

private lemma exists_ridge_approx {lam Tmax M b : ℝ} (hl : 0 < lam) (hM : 1 ≤ M)
    (hT : P.S ≤ Tmax) (hb : P.alphaR lam Tmax M < b) :
    ∃ t, P.FeasibleR lam Tmax M t ∧ P.D t < b := by
  have hd := P.feasible_to_ridge hl.le (P.dd_feasible hM hT)
  obtain ⟨_, ⟨t, ht, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
    (s := P.D '' {t | P.FeasibleR lam Tmax M t}) ⟨P.D P.dd, P.dd, hd, rfl⟩ hb
  exact ⟨t, ht, hlt⟩

theorem alphaR_tendsto_alphaMix {Tmax M : ℝ} (hM : 1 ≤ M) (hT : P.S ≤ Tmax)
    (hdiv : P.energy 0 = ⊤) :
    Tendsto (fun lam => P.alphaR lam Tmax M) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (P.alphaMix Tmax M)) := by
  apply Filter.tendsto_of_seq_tendsto
  intro lams hl
  have ⟨hl0, hlpos⟩ := tendsto_nhdsWithin_iff.mp hl
  apply tendsto_order.2
  constructor
  · intro a ha
    by_contra h
    have hbad : ∃ᶠ j in atTop, lams j ∈ Ioi 0 ∧ P.alphaR (lams j) Tmax M ≤ a :=
      hlpos.and_frequently ((not_eventually.mp h).mono (fun _ hn => le_of_not_gt hn))
    obtain ⟨φ, hφ, hseq⟩ := extraction_of_frequently_atTop hbad
    obtain ⟨b, hab, hb⟩ := exists_between ha
    have hx (j : ℕ) : ∃ t, P.FeasibleR (lams (φ j)) Tmax M t ∧ P.D t < b :=
      P.exists_ridge_approx (hseq j).1 hM hT ((hseq j).2.trans_lt hab)
    choose t hF hD using hx
    obtain ⟨ts, U, ψ, -, -, -, hFs, hmass, hDs⟩ :=
      P.ridge_subseq_zero hdiv (hl0.comp hφ.tendsto_atTop) hF
    have hlim := le_of_tendsto' hDs (fun j => (hD (ψ j)).le)
    have hπ := hlim.trans_lt (hb.trans (P.alphaMix_lt_piMinus hM hT))
    exact (not_lt_of_ge (P.alphaMix_le_D hFs))
      ((P.DAt_ge_D hFs.1 hFs.2.1 hmass hπ).1.trans_lt (hlim.trans_lt hb))
  · intro a ha
    exact hlpos.mono (fun _ h => (P.alphaR_le_alphaMix h hT hM).trans_lt ha)

theorem nearOptimizerR_tendsto_l1 {Tmax M : ℝ} (hM : 1 ≤ M) (hT : P.S ≤ Tmax)
    (hdiv : P.energy 0 = ⊤)
    {lams : ℕ → ℝ} (hlam : ∀ j, 0 < lams j) (hlam0 : Tendsto lams atTop (𝓝 0))
    {t : ℕ → ℕ → ℝ} (ht : ∀ j, P.FeasibleR (lams j) Tmax M (t j))
    {err : ℕ → ℝ} (herr : Tendsto err atTop (𝓝 0))
    (hbound : ∀ j, P.D (t j) ≤ P.alphaR (lams j) Tmax M + err j)
    {ts : ℕ → ℝ} (hts : P.IsOptimal Tmax M ts) :
    Tendsto (fun j => ∑' n, |t j n - ts n|) atTop (𝓝 0) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  have hF (j : ℕ) := ht (ns j)
  obtain ⟨v, U, φ, hφ, hc, hm, hv, hmass, hD⟩ :=
    P.ridge_subseq_zero hdiv (hlam0.comp hns) hF
  have hval (j : ℕ) : P.D (t j) ≤ P.alphaMix Tmax M + err j :=
    (hbound j).trans (add_le_add_left (P.alphaR_le_alphaMix (hlam j) hT hM) _)
  have hlimUpper : Tendsto (fun j => P.alphaMix Tmax M + err (ns (φ j))) atTop
      (𝓝 (P.alphaMix Tmax M)) := by
    simpa only [add_zero, Function.comp_def] using
      (tendsto_const_nhds (x := P.alphaMix Tmax M)).add
        (herr.comp (hns.comp hφ.tendsto_atTop))
  have hlim : P.DAt U v ≤ P.alphaMix Tmax M :=
    le_of_tendsto_of_tendsto' hD hlimUpper (fun j => hval (ns (φ j)))
  have hcompare := P.DAt_ge_D hv.1 hv.2.1 hmass (hlim.trans_lt (P.alphaMix_lt_piMinus hM hT))
  have hmin := P.alphaMix_le_D hv
  have hmU := hcompare.2 (hlim.trans hmin)
  have hopt : P.IsOptimal Tmax M v :=
    ⟨hv, fun _ hw => hcompare.1.trans (hlim.trans (P.alphaMix_le_D hw))⟩
  have hl1 := l1_of_coord_mass (fun j => (hF (φ j)).1) (fun j => (hF (φ j)).2.1)
    hv.1 hv.2.1 hc (hmU.symm ▸ hm)
  rw [P.optimal_unique hM hT hopt hts] at hl1
  exact ⟨φ, hl1⟩

theorem optimizerR_tendsto_l1 {Tmax M : ℝ} (hM : 1 ≤ M) (hT : P.S ≤ Tmax)
    (hdiv : P.energy 0 = ⊤)
    {lams : ℕ → ℝ} (hlam : ∀ j, 0 < lams j) (hlam0 : Tendsto lams atTop (𝓝 0))
    {t : ℕ → ℕ → ℝ} (ht : ∀ j, P.IsOptimalR (lams j) Tmax M (t j))
    {ts : ℕ → ℝ} (hts : P.IsOptimal Tmax M ts) :
    Tendsto (fun j => ∑' n, |t j n - ts n|) atTop (𝓝 0) := by
  refine P.nearOptimizerR_tendsto_l1 hM hT hdiv hlam hlam0 (fun j => (ht j).1)
    (err := fun _ => 0) tendsto_const_nhds (fun j => ?_) hts
  rw [add_zero, alphaR]
  exact le_csInf ⟨P.D (t j), t j, (ht j).1, rfl⟩ (by
    rintro _ ⟨s, hs, rfl⟩
    exact (ht j).2 s hs)

end Picard.H0.Model
