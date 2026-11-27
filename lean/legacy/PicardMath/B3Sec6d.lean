/-
  PicardMath/B3Sec6d.lean — proof of Theorem 6.7 (small-budget expansion
  α*(M) = D_d − K √(M²−1) + O(M²−1)). Statement copied verbatim from StatementsB3.lean
  (as `thm_6_7_proof`). Follows paper_body.md L1660–1690.
  Bookkeeping differences: Cauchy–Schwarz is applied in its termwise (AM–GM) form;
  the uniform classification margin δ₀ is obtained from u_n → 0 plus a finite minimum.
-/
import PicardMath.B3Sec6a
import PicardMath.B3Sec6b

open scoped BigOperators ENNReal Topology
open Filter Set

noncomputable section

namespace Picard

/-! ### Auxiliary quantities -/

/-- `a_{A₀} = Σ_{A₀} a_n`. -/
def aA0 (c : ℝ) : ℝ := ∑' k, (A0 c).indicator (a c) k

/-- `ĝ_n = (1{n ∈ A₀} − a_{A₀} − D_d)` for n ≥ 2 and 0 at n = 1; `G = ĝ/(1+S)`. -/
def ghat (c : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else (A0 c).indicator (fun _ => (1 : ℝ)) k - aA0 c - Dd c

/-- `Q = Σ ĝ_n² w_n² = ((1+S) K)²`. -/
def Qc (c : ℝ) : ℝ := ∑' k, ghat c k ^ 2 * w c k ^ 2

/-- The linearised numerator `L(t) = Σ_{A₀} (t_n − T a_n)`. -/
def Lsum (c : ℝ) (t : ℕ → ℝ) : ℝ := ∑' k, (A0 c).indicator (fun k => t k - mass t * a c k) k

lemma S_pos {c : ℝ} (hc : ValidC c) : 0 < S c := by
  obtain ⟨h1, h2, -, -⟩ := step1_facts hc
  linarith [d_pos hc (le_refl 1)]

lemma one_mem_A0 {c : ℝ} (hc : ValidC c) : 1 ∈ A0 c :=
  ⟨le_rfl, by have := (step1_facts hc).1; linarith⟩

lemma A0_finite {c : ℝ} (hc : ValidC c) : (A0 c).Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_d_lt hc (S_pos hc))
  refine (Set.finite_lt_nat N).subset (fun k hk => ?_)
  by_contra h
  have hge : N ≤ k := not_lt.mp h
  have := hN k hge
  exact absurd hk.2 (not_lt.mpr this.le)

lemma w_le_two_p {c : ℝ} (hc : ValidC c) (k : ℕ) : w c k ≤ 2 * p k := by
  unfold w; linarith [d_le_p hc k]

lemma p_le_one (k : ℕ) : p k ≤ 1 := by unfold p; exact pow_le_one₀ (by norm_num) (by norm_num)

lemma w_sq_summable {c : ℝ} (hc : ValidC c) : Summable (fun k => w c k ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_) (p_summable.mul_left 4)
  have := w_le_two_p hc k
  have := w_pos hc k
  have := p_le_one k
  have := p_pos k
  nlinarith

lemma piPlus_le_quarter {c : ℝ} (hc : ValidC c) : piPlus c ≤ 1 / 4 := by
  have := piPlus_add_piMinus hc; have := piMinus_ge hc; linarith

lemma aA0_nonneg {c : ℝ} (hc : ValidC c) : 0 ≤ aA0 c :=
  tsum_nonneg (fun k => Set.indicator_nonneg (fun k _ => a_nonneg hc k) k)

lemma ind_a_summable {c : ℝ} (hc : ValidC c) : Summable (fun k => (A0 c).indicator (a c) k) :=
  Summable.of_nonneg_of_le (fun k => Set.indicator_nonneg (fun k _ => a_nonneg hc k) k)
    (fun k => Set.indicator_le_self' (fun k _ => a_nonneg hc k) k) (a_summable hc)

lemma aA0_le {c : ℝ} (hc : ValidC c) : aA0 c ≤ 1 / 4 := by
  have : aA0 c ≤ piPlus c :=
    (ind_a_summable hc).tsum_le_tsum (fun k => Set.indicator_le_self' (fun k _ => a_nonneg hc k) k)
      (a_summable hc)
  linarith [piPlus_le_quarter hc]

lemma ghat_abs_le {c : ℝ} (hc : ValidC c) (k : ℕ) : |ghat c k| ≤ 1 := by
  unfold ghat
  split_ifs
  · simp
  · have h1 := aA0_nonneg hc
    have h2 := aA0_le hc
    have h3 := Dd_nonneg hc
    have h4 := Dd_lt_quarter hc
    have h5 : (A0 c).indicator (fun _ => (1 : ℝ)) k ∈ Icc (0 : ℝ) 1 := by
      by_cases hk : k ∈ A0 c
      · rw [Set.indicator_of_mem hk]; exact ⟨by norm_num, by norm_num⟩
      · rw [Set.indicator_of_notMem hk]; exact ⟨by norm_num, by norm_num⟩
    rw [abs_le]; constructor <;> linarith [h5.1, h5.2]

lemma ghat_sq_w_sq_le {c : ℝ} (hc : ValidC c) (k : ℕ) : ghat c k ^ 2 * w c k ^ 2 ≤ w c k ^ 2 := by
  have h := ghat_abs_le hc k
  have : ghat c k ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (ghat c k)]
  nlinarith [sq_nonneg (w c k)]

lemma Q_summable {c : ℝ} (hc : ValidC c) : Summable (fun k => ghat c k ^ 2 * w c k ^ 2) :=
  Summable.of_nonneg_of_le (fun k => by positivity) (ghat_sq_w_sq_le hc) (w_sq_summable hc)

lemma ghat_one_pos {c : ℝ} (hc : ValidC c) : 0 < ghat c 1 := by
  unfold ghat
  rw [if_neg one_ne_zero, Set.indicator_of_mem (one_mem_A0 hc)]
  linarith [aA0_le hc, Dd_lt_quarter hc]

lemma Q_pos {c : ℝ} (hc : ValidC c) : 0 < Qc c := by
  have h1 : 0 < ghat c 1 ^ 2 * w c 1 ^ 2 := by
    have := ghat_one_pos hc; have := w_pos hc 1; positivity
  exact lt_of_lt_of_le h1 ((Q_summable hc).le_tsum 1 (fun k _ => by positivity))

lemma term_le_Q {c : ℝ} (hc : ValidC c) (k : ℕ) : ghat c k ^ 2 * w c k ^ 2 ≤ Qc c :=
  (Q_summable hc).le_tsum k (fun j _ => by positivity)

/-- `K = √Q/(1+S)`. -/
lemma Kconst_eq {c : ℝ} (hc : ValidC c) (hnoeq : ∀ k, 1 ≤ k → d c k ≠ S c * a c k) :
    Kconst c = 1 / (1 + S c) * Real.sqrt (Qc c) := by
  unfold Kconst
  simp only
  congr 2
  have hsA : Summable (fun k => (A0 c).indicator (fun k => w c k ^ 2) k) :=
    Summable.of_nonneg_of_le (fun k => Set.indicator_nonneg (fun _ _ => sq_nonneg _) k)
      (fun k => Set.indicator_le_self' (fun _ _ => sq_nonneg _) k) (w_sq_summable hc)
  have hsI : Summable (fun k => (I0 c).indicator (fun k => w c k ^ 2) k) :=
    Summable.of_nonneg_of_le (fun k => Set.indicator_nonneg (fun _ _ => sq_nonneg _) k)
      (fun k => Set.indicator_le_self' (fun _ _ => sq_nonneg _) k) (w_sq_summable hc)
  rw [← tsum_mul_left, ← tsum_mul_left, ← (hsA.mul_left _).tsum_add (hsI.mul_left _)]
  unfold Qc
  refine tsum_congr (fun k => ?_)
  unfold ghat
  rw [show ∑' k, (A0 c).indicator (a c) k = aA0 c from rfl]
  split_ifs with h0
  · subst h0
    rw [Set.indicator_of_notMem (fun h => by have := h.1; omega),
      Set.indicator_of_notMem (fun h => by have := h.1; omega)]
    ring
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr h0
    by_cases hA : k ∈ A0 c
    · have hI : k ∉ I0 c := fun h => by have := h.2; have := hA.2; linarith
      rw [Set.indicator_of_mem hA, Set.indicator_of_mem hA, Set.indicator_of_notMem hI]
      ring
    · have hI : k ∈ I0 c := by
        refine ⟨hk, ?_⟩
        rcases lt_trichotomy (d c k) (S c * a c k) with h | h | h
        · exact h
        · exact absurd h (hnoeq k hk)
        · exact absurd ⟨hk, h⟩ hA
      rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem hA, Set.indicator_of_mem hI]
      ring

/-! ### The linearised numerator -/

lemma ind_summable_of_finite {c : ℝ} (hc : ValidC c) (f : ℕ → ℝ) :
    Summable (fun k => (A0 c).indicator f k) := by
  refine summable_of_ne_finset_zero (s := (A0_finite hc).toFinset) (fun k hk => ?_)
  rw [Set.Finite.mem_toFinset] at hk
  exact Set.indicator_of_notMem hk _

lemma Lsum_eq {c : ℝ} (hc : ValidC c) (t : ℕ → ℝ) :
    Lsum c t = ∑' k, (A0 c).indicator t k - mass t * aA0 c := by
  unfold Lsum aA0
  have e : ∀ k, (A0 c).indicator (fun k => t k - mass t * a c k) k
      = (A0 c).indicator t k - mass t * (A0 c).indicator (a c) k := by
    intro k
    by_cases hk : k ∈ A0 c
    · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk, Set.indicator_of_mem hk]
    · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk, Set.indicator_of_notMem hk]
      ring
  rw [tsum_congr e, (ind_summable_of_finite hc t).tsum_sub
    ((ind_summable_of_finite hc (a c)).mul_left _), tsum_mul_left]

lemma Lsum_le_H {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hs : Summable t) :
    Lsum c t ≤ H c t := by
  unfold Lsum H
  refine (ind_summable_of_finite hc _).tsum_le_tsum (fun k => ?_)
    (posterm_summable hc ht hs (mass_nonneg ht))
  by_cases hk : k ∈ A0 c
  · rw [Set.indicator_of_mem hk]; exact le_max_left _ _
  · rw [Set.indicator_of_notMem hk]; exact le_max_right _ _

lemma H_eq_Lsum {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hs : Summable t)
    (hA : ∀ k ∈ A0 c, mass t * a c k ≤ t k) (hI : ∀ k ∉ A0 c, t k ≤ mass t * a c k) :
    H c t = Lsum c t := by
  unfold Lsum H
  refine tsum_congr (fun k => ?_)
  by_cases h : k ∈ A0 c
  · rw [Set.indicator_of_mem h, max_eq_left (by linarith [hA k h])]
  · rw [Set.indicator_of_notMem h, max_eq_right (by linarith [hI k h])]

lemma H_dd_eq_Lsum {c : ℝ} (hc : ValidC c) (hnoeq : ∀ k, 1 ≤ k → d c k ≠ S c * a c k) :
    H c (dd c) = Lsum c (dd c) := by
  apply H_eq_Lsum hc (dd_nonneg hc) (dd_summable hc)
  · intro k hk
    rw [mass_dd hc]
    simp only [dd, show k ≠ 0 by have := hk.1; omega, if_false]
    exact hk.2.le
  · intro k hk
    rw [mass_dd hc]
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp only [dd, if_true]
      exact mul_nonneg (S_nonneg_b3 hc) (a_nonneg hc 0)
    · simp only [dd, show k ≠ 0 by omega, if_false]
      by_contra h
      have hle : S c * a c k ≤ d c k := not_le.mp h |>.le
      exact hk ⟨hk1, lt_of_le_of_ne hle (Ne.symm (hnoeq k hk1))⟩

lemma Dd_mul {c : ℝ} (hc : ValidC c) (hnoeq : ∀ k, 1 ≤ k → d c k ≠ S c * a c k) :
    Dd c * (1 + S c) = Lsum c (dd c) := by
  unfold Dd D
  rw [mass_dd hc, H_dd_eq_Lsum hc hnoeq]
  have := S_nonneg_b3 hc
  field_simp

/-- The exact identity `L(t)/(1+T) − D_d = Σ ĝ_n (t_n − d'_n)/(1+T)`. -/
lemma Lsum_div_sub {c : ℝ} (hc : ValidC c) (hnoeq : ∀ k, 1 ≤ k → d c k ≠ S c * a c k)
    {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hs : Summable t) (h0 : t 0 = 0) :
    Summable (fun k => ghat c k * (t k - dd c k)) ∧
    Lsum c t / (1 + mass t) - Dd c = (∑' k, ghat c k * (t k - dd c k)) / (1 + mass t) := by
  have hΔ : Summable (fun k => t k - dd c k) := hs.sub (dd_summable hc)
  have hg : ∀ k, ghat c k * (t k - dd c k) =
      (A0 c).indicator t k - (A0 c).indicator (dd c) k - (aA0 c + Dd c) * (t k - dd c k) := by
    intro k
    unfold ghat
    split_ifs with hk
    · subst hk
      have h0a : 0 ∉ A0 c := fun h => by have := h.1; omega
      have h0t : (A0 c).indicator t 0 = 0 := Set.indicator_of_notMem h0a t
      have h0d : (A0 c).indicator (dd c) 0 = 0 := Set.indicator_of_notMem h0a (dd c)
      have h0dd : dd c 0 = 0 := by simp [dd]
      rw [h0t, h0d, h0, h0dd]
      ring
    · by_cases hkA : k ∈ A0 c
      · rw [Set.indicator_of_mem hkA, Set.indicator_of_mem hkA, Set.indicator_of_mem hkA]
        ring
      · rw [Set.indicator_of_notMem hkA, Set.indicator_of_notMem hkA, Set.indicator_of_notMem hkA]
        ring
  have hs1 := ind_summable_of_finite hc t
  have hs2 := ind_summable_of_finite hc (dd c)
  have hsum : Summable (fun k => ghat c k * (t k - dd c k)) :=
    ((hs1.sub hs2).sub (hΔ.mul_left _)).congr (fun k => (hg k).symm)
  refine ⟨hsum, ?_⟩
  have e1 : ∑' k, ghat c k * (t k - dd c k) = ∑' k, (A0 c).indicator t k
      - ∑' k, (A0 c).indicator (dd c) k - (aA0 c + Dd c) * (mass t - S c) := by
    rw [tsum_congr hg, (hs1.sub hs2).tsum_sub (hΔ.mul_left _), hs1.tsum_sub hs2, tsum_mul_left,
      hs.tsum_sub (dd_summable hc), ← mass_dd hc]
    rfl
  have e2 := Dd_mul hc hnoeq
  rw [Lsum_eq hc, mass_dd hc] at e2
  have e3 := Lsum_eq hc t
  have hT : 0 < 1 + mass t := by linarith [mass_nonneg ht]
  rw [e1, e3]
  field_simp
  linarith

/-! ### Uniform classification margin -/

lemma margin {c : ℝ} (hc : ValidC c) (hnoeq : ∀ k, 1 ≤ k → d c k ≠ S c * a c k) :
    ∃ δ₀ > 0, ∀ k, 1 ≤ k → δ₀ * p k ≤ |d c k - S c * a c k| := by
  have hS := S_pos hc
  have hS1 : S c < 1 := (step1_facts hc).2.2.1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_abs_mP_lt c (show 0 < S c / 8 by positivity))
  set f : ℕ → ℝ := fun k => |d c k - S c * a c k| / p k with hf
  have hfpos : ∀ k, 1 ≤ k → 0 < f k := by
    intro k hk
    exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (hnoeq k hk))) (p_pos k)
  obtain ⟨k0, hk0, hk0min⟩ := (Finset.Icc 1 (N + 1)).exists_min_image f
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hk01 : 1 ≤ k0 := (Finset.mem_Icc.mp hk0).1
  refine ⟨min (S c / 4) (f k0), lt_min (by positivity) (hfpos k0 hk01), fun k hk => ?_⟩
  have hp := p_pos k
  by_cases hkN : k ≤ N + 1
  · have h1 := hk0min k (Finset.mem_Icc.mpr ⟨hk, hkN⟩)
    have h2 : min (S c / 4) (f k0) ≤ f k := (min_le_right _ _).trans h1
    have : f k * p k = |d c k - S c * a c k| := by rw [hf]; field_simp
    rw [← this]
    exact mul_le_mul_of_nonneg_right h2 hp.le
  · push Not at hkN
    have hm := hN k (by omega)
    rw [abs_lt] at hm
    have hda : S c * a c k - d c k = p k * (S c * (1 + mP c k) / 2 + mP c k) := by
      unfold a d; ring
    have hlow : S c / 4 ≤ S c * (1 + mP c k) / 2 + mP c k := by nlinarith [hm.1, hm.2]
    have : S c / 4 * p k ≤ S c * a c k - d c k := by rw [hda]; nlinarith
    calc min (S c / 4) (f k0) * p k ≤ S c / 4 * p k :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le
      _ ≤ S c * a c k - d c k := this
      _ ≤ |d c k - S c * a c k| := by rw [abs_sub_comm]; exact le_abs_self _


/-! ### Lower bound -/

/-- AM–GM form of Cauchy–Schwarz, one term. -/
lemma amgm_term {g w q lam : ℝ} (hlam : 0 < lam) :
    -(lam / 2) * (g ^ 2 * w ^ 2) - q ^ 2 / (2 * lam) ≤ g * (q * w) := by
  have key : -(lam / 2) * (g ^ 2 * w ^ 2) - q ^ 2 / (2 * lam) - g * (q * w)
      = -((lam * (g * w) + q) ^ 2) / (2 * lam) := by field_simp; ring
  have : -((lam * (g * w) + q) ^ 2) / (2 * lam) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (lam * (g * w) + q)]) (by positivity)
  linarith

set_option maxHeartbeats 800000

lemma lower_bound {c Tmax M : ℝ} (hc : ValidC c) (hnoeq : ∀ k, 1 ≤ k → d c k ≠ S c * a c k)
    {t : ℕ → ℝ} (ht : Feasible c Tmax M t) (hM : 1 < M)
    (he : Real.sqrt (M ^ 2 - 1) ≤ 1 / 2) :
    Dd c - Kconst c * Real.sqrt (M ^ 2 - 1)
      - Kconst c * (4 + 2 * ∑' k, w c k ^ 2) * (M ^ 2 - 1) ≤ D c t := by
  obtain ⟨ht0, hts, ht1, hTpos, -, hEn⟩ := ht
  set E := M ^ 2 - 1 with hEdef
  have hE0 : 0 < E := by rw [hEdef]; nlinarith
  set e := Real.sqrt E with hedef
  have he0 : 0 < e := Real.sqrt_pos.mpr hE0
  have hee : e ^ 2 = E := Real.sq_sqrt hE0.le
  obtain ⟨hsq, hEt⟩ := energy_real (lt_of_le_of_lt hEn ENNReal.ofReal_lt_top)
  have hEM : ∑' k, mQ c t k ^ 2 ≤ M ^ 2 := by
    rw [hEt] at hEn; exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg M)).mp hEn
  have hm0 : mQ c t 0 = -1 := mQ_zero_of_t0 ht1
  -- z_k = y_k² for k ≥ 1, 0 at k = 0
  set z : ℕ → ℝ := fun k => if k = 0 then 0 else mQ c t k ^ 2 with hz
  have hz0 : ∀ k, 0 ≤ z k := fun k => by simp only [hz]; split_ifs <;> positivity
  have hzs : Summable z :=
    Summable.of_nonneg_of_le hz0 (fun k => by
      simp only [hz]; split_ifs
      · positivity
      · exact le_rfl) hsq
  have hzsum : ∑' k, z k ≤ E := by
    have h1 := hsq.tsum_eq_zero_add
    have h2 := hzs.tsum_eq_zero_add
    have h3 : ∑' k, z (k + 1) = ∑' k, mQ c t (k + 1) ^ 2 := tsum_congr (fun k => by
      have : k + 1 ≠ 0 := Nat.succ_ne_zero k
      simp [hz, this])
    rw [h2, h3]
    simp only [hz, ite_true, zero_add]
    rw [hm0] at h1
    rw [hEdef]; linarith
  have hzk : ∀ k, z k ≤ E := fun k => (hzs.le_tsum k (fun j _ => hz0 j)).trans hzsum
  have hy : ∀ k, 1 ≤ k → |mQ c t k| ≤ e := by
    intro k hk
    apply Real.abs_le_sqrt
    have := hzk k
    simpa [hz, show k ≠ 0 by omega] using this
  set Q := Qc c
  have hQ := Q_pos hc
  set K' := Real.sqrt Q with hK'
  have hK'0 : 0 < K' := Real.sqrt_pos.mpr hQ
  have hK'sq : K' ^ 2 = Q := Real.sq_sqrt hQ.le
  have h1e : 0 < 1 - e := by linarith
  set r := e / (1 - e) with hr
  have hr0 : 0 < r := div_pos he0 h1e
  set lam := r / K' with hlam
  have hlam0 : 0 < lam := div_pos hr0 hK'0
  -- Δ = t − d' and its relation with y
  have hΔrel : ∀ k, 1 ≤ k → (t k - dd c k) * (1 - mQ c t k) = mQ c t k * w c k := by
    intro k hk
    have hpt : 0 < p k + t k := by linarith [p_pos k, ht0 k]
    simp only [dd, show k ≠ 0 by omega, if_false]
    rw [mQ_eq']
    unfold w
    field_simp
    ring
  have hqbound : ∀ k, 1 ≤ k → ((t k - dd c k) / w c k) ^ 2 ≤ z k / (1 - e) ^ 2 := by
    intro k hk
    have hw := w_pos hc k
    have hyk := hy k hk
    have hy1 : 1 - e ≤ 1 - mQ c t k := by linarith [le_abs_self (mQ c t k)]
    have hqy : (t k - dd c k) / w c k * (1 - mQ c t k) = mQ c t k := by
      rw [div_mul_eq_mul_div, hΔrel k hk]; field_simp
    have hzk' : z k = mQ c t k ^ 2 := by simp [hz, show k ≠ 0 by omega]
    rw [hzk', le_div_iff₀ (by positivity)]
    have : ((t k - dd c k) / w c k * (1 - e)) ^ 2
        ≤ ((t k - dd c k) / w c k * (1 - mQ c t k)) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1e.le hy1 2) (sq_nonneg _)
    rw [hqy] at this
    nlinarith
  -- termwise lower bound on ĝ Δ
  have hterm : ∀ k, -(lam / 2) * (ghat c k ^ 2 * w c k ^ 2) - z k / (2 * lam * (1 - e) ^ 2)
      ≤ ghat c k * (t k - dd c k) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [ghat, hz, dd, ht1]
    · have hw := w_pos hc k
      have h1 := amgm_term (g := ghat c k) (w := w c k) (q := (t k - dd c k) / w c k) hlam0
      have h2 : (t k - dd c k) / w c k * w c k = t k - dd c k := by field_simp
      rw [h2] at h1
      have h3 : ((t k - dd c k) / w c k) ^ 2 / (2 * lam) ≤ z k / (2 * lam * (1 - e) ^ 2) := by
        rw [show z k / (2 * lam * (1 - e) ^ 2) = z k / (1 - e) ^ 2 / (2 * lam) by
          field_simp]
        exact div_le_div_of_nonneg_right (hqbound k hk) (by positivity)
      linarith
  obtain ⟨hgs, hident⟩ := Lsum_div_sub hc hnoeq ht0 hts ht1
  have hQs := Q_summable hc
  have hsumlow : -(r * K') ≤ ∑' k, ghat c k * (t k - dd c k) := by
    have hs1 : Summable (fun k => -(lam / 2) * (ghat c k ^ 2 * w c k ^ 2)
        - z k / (2 * lam * (1 - e) ^ 2)) :=
      (hQs.mul_left _).sub (hzs.div_const _)
    have h := hs1.tsum_le_tsum hterm hgs
    rw [(hQs.mul_left _).tsum_sub (hzs.div_const _), tsum_mul_left, tsum_div_const] at h
    have h2 : (∑' k, z k) / (2 * lam * (1 - e) ^ 2) ≤ E / (2 * lam * (1 - e) ^ 2) :=
      div_le_div_of_nonneg_right hzsum (by positivity)
    have h3 : (lam / 2) * Q + E / (2 * lam * (1 - e) ^ 2) = r * K' := by
      rw [hlam, ← hK'sq, ← hee, hr]
      field_simp
      ring
    change -(lam / 2) * Q - _ ≤ _ at h
    linarith
  -- |T − S| ≤ e (W₂ + 1)
  set W2 := ∑' k, w c k ^ 2 with hW2
  have hW20 : 0 ≤ W2 := tsum_nonneg (fun _ => sq_nonneg _)
  have hΔs : Summable (fun k => t k - dd c k) := hts.sub (dd_summable hc)
  have hΔabs : ∀ k, |t k - dd c k| ≤ e * w c k ^ 2 + z k / e := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [show t 0 = 0 from ht1, dd, sub_self, abs_zero, hz, ite_true]
      positivity
    · have hw := w_pos hc k
      have hyk := hy k hk
      have hy1 : 1 - e ≤ 1 - mQ c t k := by linarith [le_abs_self (mQ c t k)]
      have hzk' : z k = mQ c t k ^ 2 := by simp [hz, show k ≠ 0 by omega]
      -- |Δ| (1 − y) = |y| w, and 1 − y ≥ 1/2
      have habs : |t k - dd c k| * (1 - mQ c t k) = |mQ c t k| * w c k := by
        have := congrArg abs (hΔrel k hk)
        rwa [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 1 - mQ c t k),
          abs_of_pos hw] at this
      have hhalf : 1 / 2 ≤ 1 - mQ c t k := by linarith
      have h1 : |t k - dd c k| ≤ 2 * (|mQ c t k| * w c k) := by
        nlinarith [abs_nonneg (t k - dd c k)]
      have h2 : 2 * (|mQ c t k| * w c k) ≤ e * w c k ^ 2 + mQ c t k ^ 2 / e := by
        rw [← sq_abs (mQ c t k)]
        have : e * w c k ^ 2 + |mQ c t k| ^ 2 / e - 2 * (|mQ c t k| * w c k)
            = (e * w c k - |mQ c t k|) ^ 2 / e := by field_simp; ring
        have : 0 ≤ (e * w c k - |mQ c t k|) ^ 2 / e := by positivity
        linarith
      rw [hzk']; linarith
  have hbs : Summable (fun k => e * w c k ^ 2 + z k / e) :=
    ((w_sq_summable hc).mul_left e).add (hzs.div_const e)
  have hbsum : ∑' k, (e * w c k ^ 2 + z k / e) ≤ e * (W2 + 1) := by
    rw [((w_sq_summable hc).mul_left e).tsum_add (hzs.div_const e), tsum_mul_left,
      tsum_div_const]
    have : (∑' k, z k) / e ≤ E / e := div_le_div_of_nonneg_right hzsum he0.le
    have hEe : E / e = e := by rw [← hee]; field_simp
    rw [← hW2]
    linarith
  have hTS : |mass t - S c| ≤ e * (W2 + 1) := by
    have hTSeq : mass t - S c = ∑' k, (t k - dd c k) := by
      rw [hts.tsum_sub (dd_summable hc), ← mass_dd hc]; rfl
    rw [hTSeq, abs_le]
    constructor
    · have := hbs.neg.tsum_le_tsum (fun k => by linarith [neg_abs_le (t k - dd c k), hΔabs k]) hΔs
      rw [tsum_neg] at this; linarith
    · have := hΔs.tsum_le_tsum (fun k => (le_abs_self _).trans (hΔabs k)) hbs
      linarith
  -- assemble
  have hT0 : 0 ≤ mass t := mass_nonneg ht0
  have hS0 := S_nonneg_b3 hc
  have hK : Kconst c = K' / (1 + S c) := by rw [Kconst_eq hc hnoeq]; ring
  have hD : Lsum c t / (1 + mass t) ≤ D c t := by
    unfold D; exact div_le_div_of_nonneg_right (Lsum_le_H hc ht0 hts) (by linarith)
  have hratio : (1 + S c) / (1 + mass t) ≤ 1 + e * (W2 + 1) := by
    rw [div_le_iff₀ (by linarith)]
    have := (abs_le.mp hTS).1
    nlinarith [mul_nonneg (mul_nonneg he0.le (by linarith : (0 : ℝ) ≤ W2 + 1)) hT0]
  have hrle : r ≤ e + 2 * E := by
    rw [hr, div_le_iff₀ h1e, ← hee]; nlinarith
  have hK0 : 0 ≤ Kconst c := by rw [hK]; positivity
  have step1 : Dd c - r * K' / (1 + mass t) ≤ D c t := by
    have := hident
    have h2 : -(r * K') / (1 + mass t) ≤ (∑' k, ghat c k * (t k - dd c k)) / (1 + mass t) :=
      div_le_div_of_nonneg_right hsumlow (by linarith)
    rw [neg_div] at h2
    linarith
  have step2 : r * K' / (1 + mass t) = Kconst c * r * ((1 + S c) / (1 + mass t)) := by
    rw [hK]; field_simp
  have step3 : Kconst c * r * ((1 + S c) / (1 + mass t)) ≤
      Kconst c * ((e + 2 * E) * (1 + e * (W2 + 1))) := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hK0
    exact mul_le_mul hrle hratio (by positivity) (by positivity)
  have step4 : (e + 2 * E) * (1 + e * (W2 + 1)) ≤ e + (4 + 2 * W2) * E := by
    rw [← hee]
    have : e * (W2 + 1) ≤ (W2 + 1) / 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * e ^ 2)]
  have step5 := mul_le_mul_of_nonneg_left step4 hK0
  have : Real.sqrt (M ^ 2 - 1) = e := hedef.symm
  linarith


/-! ### Upper bound -/

lemma upper_bound {c Tmax : ℝ} (hc : ValidC c) (hnoeq : ∀ k, 1 ≤ k → d c k ≠ S c * a c k)
    (hT : S c < Tmax) :
    ∃ ε₂ > 0, ∀ M, 1 < M → Real.sqrt (M ^ 2 - 1) ≤ ε₂ →
      alphaMix c Tmax M ≤ Dd c - Kconst c * Real.sqrt (M ^ 2 - 1)
        + 3 * Kconst c * (M ^ 2 - 1) := by
  obtain ⟨δ₀, hδ₀, hmarg⟩ := margin hc hnoeq
  refine ⟨min (1 / 2) (min (δ₀ / 8) ((Tmax - S c) / 4)),
    lt_min (by norm_num) (lt_min (by positivity) (by linarith)), fun M hM he => ?_⟩
  have he1 : Real.sqrt (M ^ 2 - 1) ≤ 1 / 2 := he.trans (min_le_left _ _)
  have he2 : Real.sqrt (M ^ 2 - 1) ≤ δ₀ / 8 := he.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he3 : Real.sqrt (M ^ 2 - 1) ≤ (Tmax - S c) / 4 :=
    he.trans ((min_le_right _ _).trans (min_le_right _ _))
  set E := M ^ 2 - 1 with hEdef
  have hE0 : 0 < E := by rw [hEdef]; nlinarith
  set e := Real.sqrt E with hedef
  have he0 : 0 < e := Real.sqrt_pos.mpr hE0
  have hee : e ^ 2 = E := Real.sq_sqrt hE0.le
  set Q := Qc c
  have hQ := Q_pos hc
  set K' := Real.sqrt Q with hK'
  have hK'0 : 0 < K' := Real.sqrt_pos.mpr hQ
  have hK'sq : K' ^ 2 = Q := Real.sq_sqrt hQ.le
  set s := e / (1 + e) with hs
  have hs0 : 0 < s := by positivity
  have hse : s ≤ e := by rw [hs, div_le_iff₀ (by positivity)]; nlinarith
  have hs1 : s < 1 := by rw [hs, div_lt_one (by positivity)]; linarith
  have hsfrac : s / (1 - s) = e := by rw [hs]; field_simp; ring
  have hslow : e - E ≤ s := by
    rw [hs, le_div_iff₀ (by positivity), ← hee]; nlinarith [sq_nonneg e]
  -- the allocation
  set Δ : ℕ → ℝ := fun k => -(s * ghat c k * w c k ^ 2 / K') with hΔ
  set t : ℕ → ℝ := fun k => dd c k + Δ k with htdef
  have hgw : ∀ k, |ghat c k * w c k| ≤ K' := fun k =>
    Real.abs_le_sqrt (by rw [mul_pow]; exact term_le_Q hc k)
  have hΔabs : ∀ k, |Δ k| = s * (|ghat c k * w c k| / K') * w c k := by
    intro k
    have hw := w_pos hc k
    simp only [hΔ, abs_neg, abs_div, abs_mul, abs_of_pos hs0, abs_of_pos hK'0,
      abs_of_pos (pow_pos hw 2), abs_of_pos hw]
    ring
  have hβ : ∀ k, |ghat c k * w c k| / K' ≤ 1 := fun k => by
    rw [div_le_one hK'0]; exact hgw k
  have hΔle : ∀ k, |Δ k| ≤ 2 * s * p k := by
    intro k
    rw [hΔabs k]
    have hw := w_pos hc k
    have h1 : s * (|ghat c k * w c k| / K') * w c k ≤ s * 1 * w c k := by
      apply mul_le_mul_of_nonneg_right _ hw.le
      exact mul_le_mul_of_nonneg_left (hβ k) hs0.le
    have := w_le_two_p hc k
    nlinarith
  have hΔs : Summable Δ :=
    Summable.of_norm_bounded (g := fun k => 2 * s * p k) (p_summable.mul_left _)
      (fun k => by rw [Real.norm_eq_abs]; exact hΔle k)
  have hts : Summable t := (dd_summable hc).add hΔs
  have hΔ0 : Δ 0 = 0 := by simp [hΔ, ghat]
  have ht0' : t 0 = 0 := by simp [htdef, hΔ0, dd]
  -- mass
  set σ := ∑' k, Δ k with hσ
  have hmass : mass t = S c + σ := by
    show ∑' k, (dd c k + Δ k) = _
    rw [(dd_summable hc).tsum_add hΔs, ← mass_dd hc]; rfl
  have hσle : |σ| ≤ 2 * s := by
    rw [abs_le]
    have hb : Summable (fun k => 2 * s * p k) := p_summable.mul_left _
    have hsum : ∑' k, 2 * s * p k = 2 * s := by rw [tsum_mul_left, tsum_p, mul_one]
    constructor
    · have := hb.neg.tsum_le_tsum (fun k => by linarith [neg_abs_le (Δ k), hΔle k]) hΔs
      rw [tsum_neg, hsum] at this; linarith
    · have := hΔs.tsum_le_tsum (fun k => (le_abs_self _).trans (hΔle k)) hb
      rw [hsum] at this; linarith
  have hσ1 := (abs_le.mp hσle).1
  have hσ2 := (abs_le.mp hσle).2
  have hS0 := S_nonneg_b3 hc
  -- sign of Δ off A₀
  have hΔnonneg : ∀ k, k ∉ A0 c → 0 ≤ Δ k := by
    intro k hk
    have hg : ghat c k ≤ 0 := by
      unfold ghat
      split_ifs
      · exact le_rfl
      · rw [Set.indicator_of_notMem hk]; linarith [aA0_nonneg hc, Dd_nonneg hc]
    simp only [hΔ]
    have : 0 ≤ s * (-ghat c k) * w c k ^ 2 / K' := by
      have := neg_nonneg.mpr hg; positivity
    have e : -(s * ghat c k * w c k ^ 2 / K') = s * (-ghat c k) * w c k ^ 2 / K' := by ring
    rw [e]; exact this
  -- margins on A₀
  have hA_marg : ∀ k ∈ A0 c, δ₀ * p k ≤ d c k - S c * a c k := by
    intro k hk
    have := hmarg k hk.1
    rwa [abs_of_pos (by linarith [hk.2])] at this
  have hI_marg : ∀ k, 1 ≤ k → k ∉ A0 c → δ₀ * p k ≤ S c * a c k - d c k := by
    intro k hk hA
    have hlt : d c k < S c * a c k := by
      rcases lt_trichotomy (d c k) (S c * a c k) with h | h | h
      · exact h
      · exact absurd h (hnoeq k hk)
      · exact absurd ⟨hk, h⟩ hA
    have := hmarg k hk
    rwa [abs_of_neg (by linarith), neg_sub] at this
  have hsδ : 4 * s ≤ δ₀ := by linarith
  -- nonnegativity
  have ht0 : ∀ k, 0 ≤ t k := by
    intro k
    simp only [htdef]
    by_cases hk : k ∈ A0 c
    · have h1 := hA_marg k hk
      have h2 := hΔle k
      have hdk : dd c k = d c k := by simp [dd, show k ≠ 0 by have := hk.1; omega]
      have hSa : 0 ≤ S c * a c k := mul_nonneg hS0 (a_nonneg hc k)
      rw [hdk]
      have := neg_abs_le (Δ k)
      nlinarith [p_pos k]
    · linarith [dd_nonneg hc k, hΔnonneg k hk]
  -- classification preserved
  have hTnn : 0 ≤ mass t := mass_nonneg ht0
  have hclassA : ∀ k ∈ A0 c, mass t * a c k ≤ t k := by
    intro k hk
    have h1 := hA_marg k hk
    have h2 := hΔle k
    have hdk : dd c k = d c k := by simp [dd, show k ≠ 0 by have := hk.1; omega]
    have hak := a_le_p hc k
    have ha0 := a_nonneg hc k
    simp only [htdef]
    rw [hmass, hdk]
    have := neg_abs_le (Δ k)
    nlinarith [p_pos k, mul_le_mul_of_nonneg_right hσ2 ha0]
  have hclassI : ∀ k ∉ A0 c, t k ≤ mass t * a c k := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [ht0']; exact mul_nonneg hTnn (a_nonneg hc 0)
    · have h1 := hI_marg k hk1 hk
      have h2 := hΔle k
      have hdk : dd c k = d c k := by simp [dd, show k ≠ 0 by omega]
      have hak := a_le_p hc k
      have ha0 := a_nonneg hc k
      simp only [htdef]
      rw [hmass, hdk]
      have := le_abs_self (Δ k)
      nlinarith [p_pos k, mul_le_mul_of_nonneg_right hσ1 ha0]
  -- energy
  have hmQ : ∀ k, mQ c t k ^ 2 ≤ (if k = 0 then 1 else 0) + E * (ghat c k ^ 2 * w c k ^ 2 / Q) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [mQ_zero_of_t0 ht0']; simp [ghat]
    · have hw := w_pos hc k
      have hdk : dd c k = d c k := by simp [dd, show k ≠ 0 by omega]
      rw [if_neg (by omega), zero_add]
      have hβk := hβ k
      set β := |ghat c k * w c k| / K' with hβdef
      have hden : w c k * (1 - s) ≤ w c k + Δ k := by
        have := neg_abs_le (Δ k); rw [hΔabs k] at this
        nlinarith [mul_le_mul_of_nonneg_left hβk (mul_nonneg hs0.le hw.le)]
      have hden0 : 0 < w c k * (1 - s) := mul_pos hw (by linarith)
      have hmq : mQ c t k = Δ k / (w c k + Δ k) := by
        rw [mQ_eq']; simp only [htdef, hdk]; unfold w; ring_nf
      have habs : |mQ c t k| ≤ e * β := by
        rw [hmq, abs_div]
        have hden_pos : 0 < w c k + Δ k := lt_of_lt_of_le hden0 hden
        rw [abs_of_pos hden_pos, div_le_iff₀ hden_pos]
        have h1 : |Δ k| ≤ e * β * (w c k * (1 - s)) := by
          rw [hΔabs k, ← hsfrac]
          have : s * β * w c k = s / (1 - s) * β * (w c k * (1 - s)) := by field_simp
          rw [this]
        have h2 : e * β * (w c k * (1 - s)) ≤ e * β * (w c k + Δ k) :=
          mul_le_mul_of_nonneg_left hden (mul_nonneg he0.le (by positivity))
        linarith
      have hβsq : β ^ 2 = ghat c k ^ 2 * w c k ^ 2 / Q := by
        rw [hβdef, div_pow, sq_abs, hK'sq, mul_pow]
      calc mQ c t k ^ 2 = |mQ c t k| ^ 2 := (sq_abs _).symm
        _ ≤ (e * β) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = E * (ghat c k ^ 2 * w c k ^ 2 / Q) := by rw [mul_pow, hee, hβsq]
  have hbs : Summable (fun k => (if k = 0 then (1 : ℝ) else 0) + E * (ghat c k ^ 2 * w c k ^ 2 / Q)) :=
    (summable_of_ne_finset_zero (s := {0}) (fun k hk => by
      simp only [Finset.mem_singleton] at hk; simp [hk])).add
      (((Q_summable hc).div_const Q).mul_left E)
  have hbsum : ∑' k, ((if k = 0 then (1 : ℝ) else 0) + E * (ghat c k ^ 2 * w c k ^ 2 / Q)) = M ^ 2 := by
    rw [(summable_of_ne_finset_zero (s := {0}) (fun k hk => by
      simp only [Finset.mem_singleton] at hk; simp [hk])).tsum_add
      (((Q_summable hc).div_const Q).mul_left E), tsum_ite_eq, tsum_mul_left, tsum_div_const]
    change 1 + E * (Q / Q) = M ^ 2
    rw [div_self hQ.ne', hEdef]; ring
  have hsqt : Summable (fun k => mQ c t k ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hmQ hbs
  have hEt : ∑' k, mQ c t k ^ 2 ≤ M ^ 2 := by
    rw [← hbsum]; exact hsqt.tsum_le_tsum hmQ hbs
  have henergy : energy c t ≤ ENNReal.ofReal (M ^ 2) := by
    rw [energy_eq_ofReal hsqt]; exact ENNReal.ofReal_le_ofReal hEt
  have hfeas : Feasible c Tmax M t := by
    refine ⟨ht0, hts, ht0', mass_pos_of_energy_lt_top hc ht0 hts
      (lt_of_le_of_lt henergy ENNReal.ofReal_lt_top), ?_, henergy⟩
    rw [hmass]; linarith
  -- value
  have hHL := H_eq_Lsum hc ht0 hts hclassA hclassI
  obtain ⟨-, hident⟩ := Lsum_div_sub hc hnoeq ht0 hts ht0'
  have hgΔ : ∑' k, ghat c k * (t k - dd c k) = -(s * K') := by
    have e1 : ∀ k, ghat c k * (t k - dd c k) = -(s / K') * (ghat c k ^ 2 * w c k ^ 2) := by
      intro k; simp only [htdef, hΔ]; field_simp; ring
    rw [tsum_congr e1, tsum_mul_left]
    change -(s / K') * Q = _
    rw [← hK'sq]; field_simp
  have hDt : D c t = Dd c - s * K' / (1 + mass t) := by
    unfold D; rw [hHL]
    have := hident; rw [hgΔ] at this
    rw [neg_div] at this; linarith
  have hαle : alphaMix c Tmax M ≤ D c t := by
    have := alphaMix_le hfeas; rwa [lemma_4_4_item1_proof hc ht0 hts] at this
  have hK : Kconst c = K' / (1 + S c) := by rw [Kconst_eq hc hnoeq]; ring
  have hK0 : 0 ≤ Kconst c := by rw [hK]; positivity
  have hratio : 1 - 2 * s ≤ (1 + S c) / (1 + mass t) := by
    rw [le_div_iff₀ (by linarith), hmass]; nlinarith
  have hval : s * K' / (1 + mass t) = Kconst c * s * ((1 + S c) / (1 + mass t)) := by
    rw [hK]; field_simp
  have h1 : Kconst c * s * (1 - 2 * s) ≤ s * K' / (1 + mass t) := by
    rw [hval]; exact mul_le_mul_of_nonneg_left hratio (by positivity)
  have hs2 : s ^ 2 ≤ E := by rw [← hee]; exact pow_le_pow_left₀ hs0.le hse 2
  have h2 : Kconst c * e - 3 * Kconst c * E ≤ Kconst c * s * (1 - 2 * s) := by
    have : e - 3 * E ≤ s * (1 - 2 * s) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hK0]
  have he_eq : e = Real.sqrt (M ^ 2 - 1) := hedef
  rw [← he_eq] at *
  linarith

/-! ### Thm 6.7 -/

theorem thm_6_7_proof {c Tmax : ℝ} (hc : ValidC c) (hT : S c < Tmax)
    (hnoeq : ∀ k, 1 ≤ k → d c k ≠ S c * a c k) :
    (A0 c).Finite ∧ 0 < Kconst c ∧
    ∃ C δ : ℝ, 0 < δ ∧ ∀ M, 1 < M → M < 1 + δ →
      |alphaMix c Tmax M - (Dd c - Kconst c * Real.sqrt (M ^ 2 - 1))| ≤ C * (M ^ 2 - 1) := by
  have hKpos : 0 < Kconst c := by
    rw [Kconst_eq hc hnoeq]
    have hQ : 0 < Qc c := Q_pos hc
    have hS : 0 ≤ S c := S_nonneg_b3 hc
    have : 0 < Real.sqrt (Qc c) := Real.sqrt_pos.mpr hQ
    positivity
  refine ⟨A0_finite hc, hKpos, ?_⟩
  obtain ⟨ε₂, hε₂, hub⟩ := upper_bound hc hnoeq hT
  set ε0 := min (1 / 2) ε₂ with hε0
  have hε00 : 0 < ε0 := lt_min (by norm_num) hε₂
  set C₁ := Kconst c * (4 + 2 * ∑' k, w c k ^ 2)
  refine ⟨max C₁ (3 * Kconst c), min 1 (ε0 ^ 2 / 3), lt_min one_pos (by positivity),
    fun M hM1 hM2 => ?_⟩
  have hδ1 : M - 1 < 1 := lt_of_lt_of_le (by linarith) (min_le_left _ _)
  have hδ2 : M - 1 < ε0 ^ 2 / 3 := lt_of_lt_of_le (by linarith) (min_le_right _ _)
  have hE : M ^ 2 - 1 < ε0 ^ 2 := by nlinarith
  have hE0 : 0 < M ^ 2 - 1 := by nlinarith
  have he : Real.sqrt (M ^ 2 - 1) ≤ ε0 := by
    rw [Real.sqrt_le_left hε00.le]; exact hE.le
  have he1 : Real.sqrt (M ^ 2 - 1) ≤ 1 / 2 := he.trans (min_le_left _ _)
  have he2 : Real.sqrt (M ^ 2 - 1) ≤ ε₂ := he.trans (min_le_right _ _)
  have hup := hub M hM1 he2
  have hne : (dTV c '' {t | Feasible c Tmax M t}).Nonempty :=
    ⟨_, dd c, dd_feasible hc hM1.le hT.le, rfl⟩
  have hlow : Dd c - Kconst c * Real.sqrt (M ^ 2 - 1) - C₁ * (M ^ 2 - 1) ≤ alphaMix c Tmax M := by
    unfold alphaMix
    refine le_csInf hne ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [lemma_4_4_item1_proof hc ht.1 ht.2.1]
    exact lower_bound hc hnoeq ht hM1 he1
  have hc1 : C₁ * (M ^ 2 - 1) ≤ max C₁ (3 * Kconst c) * (M ^ 2 - 1) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hE0.le
  have hc2 : 3 * Kconst c * (M ^ 2 - 1) ≤ max C₁ (3 * Kconst c) * (M ^ 2 - 1) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hE0.le
  rw [abs_le]; constructor <;> linarith

end Picard
