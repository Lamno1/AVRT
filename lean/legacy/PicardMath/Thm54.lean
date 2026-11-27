/-
  PicardMath/Thm54.lean — proof of Theorem 5.4 (α*_mix < β_pc).

  Follows paper_body.md L889–991:
    Step 1: t = d' is not optimal in 𝒜_pc(M) (move ε off mode n = 2).
    Step 2: a pc-minimizer t* (exists by PCExist) has t*_j = d_j on some strictly
            inactive mode j (raising t_j to d_j would lower D).
    Steps 3–4: over-cancel j by ε and pay the energy on an under-cancelled mode k.
  Deviation from the paper (same conclusion, different bookkeeping): Cases A/B are
  merged into one perturbation t* + ε e_j + η e_k with η = ε²/(κ p_j²),
  κ = (d_k − t_k)/(p_k + d_k)², using the exact algebraic bound
  h_k(t+η) ≤ h_k(t) − κη instead of a Taylor expansion.
-/
import PicardMath.PCExist

open scoped BigOperators ENNReal
open Filter Topology Set

noncomputable section

namespace Picard

/-! ### Small general lemmas -/

lemma tsum_one_point {f g : ℕ → ℝ} {i : ℕ} (hf : Summable f)
    (hg : ∀ k, k ≠ i → g k = f k) :
    Summable g ∧ ∑' k, g k = ∑' k, f k + (g i - f i) := by
  obtain ⟨h1, h2⟩ := tsum_two_point (i := i) (j := i + 1) (by omega) hf
    (fun k hk _ => hg k hk)
  refine ⟨h1, ?_⟩
  rw [h2, hg (i + 1) (by omega)]; ring

lemma max_add_le_max_add {x y : ℝ} (hy : 0 ≤ y) : max (x + y) 0 ≤ max x 0 + y := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, zero_add]; exact max_le (by linarith) hy
  · rw [max_eq_left h]; exact max_le le_rfl (by linarith)

lemma posterm_summable {c : ℝ} (hc : ValidC c) {s : ℕ → ℝ} (h0 : ∀ n, 0 ≤ s n)
    (hs : Summable s) {m : ℝ} (hm : 0 ≤ m) :
    Summable (fun n => max (s n - m * a c n) 0) :=
  Summable.of_nonneg_of_le (fun n => le_max_right _ _)
    (fun n => max_le (by nlinarith [a_nonneg hc n]) (h0 n)) hs

lemma H_nonneg {c : ℝ} (t : ℕ → ℝ) : 0 ≤ H c t := tsum_nonneg (fun _ => le_max_right _ _)

/-- `H(t) ≥ T π_- > 0` (paper L1163–1166). -/
lemma H_pos {c : ℝ} (hc : ValidC c) {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hs : Summable t)
    (hT : 0 < mass t) : 0 < H c t := by
  set T := mass t
  have sa := a_summable hc
  have hz : ∑' k, (t k - T * a c k) = T - T * piPlus c := by
    rw [hs.tsum_sub (sa.mul_left T), tsum_mul_left]; rfl
  have hle : ∑' k, (t k - T * a c k) ≤ H c t :=
    (hs.sub (sa.mul_left T)).tsum_le_tsum (fun k => le_max_left _ _)
      (posterm_summable hc ht hs hT.le)
  have hpiM : 1 / 2 ≤ piMinus c := by
    have hb0 : b c 0 = p 0 := by unfold b mP; rw [if_pos rfl]; ring
    have := (b_summable hc).le_tsum 0 (fun k _ => b_nonneg hc k)
    have hp0 : p 0 = 1 / 2 := by unfold p; norm_num
    unfold piMinus; linarith
  have hpm : T * piPlus c + T * piMinus c = T := by
    rw [← mul_add, piPlus_add_piMinus hc, mul_one]
  nlinarith

lemma piMinus_ge_half {c : ℝ} (hc : ValidC c) : 1 / 2 ≤ piMinus c := by
  have hb0 : b c 0 = p 0 := by unfold b mP; rw [if_pos rfl]; ring
  have := (b_summable hc).le_tsum 0 (fun k _ => b_nonneg hc k)
  have hp0 : p 0 = 1 / 2 := by unfold p; norm_num
  unfold piMinus; linarith

lemma dTV_nonneg (c : ℝ) (t : ℕ → ℝ) : 0 ≤ dTV c t := by
  unfold dTV
  exact mul_nonneg (by norm_num) (tsum_nonneg (fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)))

/-- For n ≥ 2: `h_n(y) = ((y − d_n)/(p_n + y))²`. -/
lemma hfun_eq {c : ℝ} (k : ℕ) (y : ℝ) : hfun c k y = ((y - d c k) / (p k + y)) ^ 2 := by
  unfold hfun; rw [p_mul_mP]; ring_nf

lemma hfun_d (c : ℝ) (k : ℕ) : hfun c k (d c k) = 0 := by
  rw [hfun_eq]; simp

lemma hfun_d_add_le {c : ℝ} (hc : ValidC c) (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    hfun c k (d c k + ε) ≤ ε ^ 2 / p k ^ 2 := by
  rw [hfun_eq]
  have hp := p_pos k
  have hd := d_nonneg hc k
  rw [show d c k + ε - d c k = ε by ring, div_pow]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (pow_le_pow_left₀ hp.le (by linarith) 2)

/-- Exact decrease of the coordinate energy below exact cancellation:
    `h_k(t + η) ≤ h_k(t) − η (d_k − t)/(p_k + d_k)²` for `0 ≤ t`, `0 ≤ η`, `t + η ≤ d_k`. -/
lemma hfun_decrease {c : ℝ} (k : ℕ) {t η : ℝ} (ht : 0 ≤ t) (hη : 0 ≤ η)
    (hle : t + η ≤ d c k) :
    hfun c k (t + η) ≤ hfun c k t - η * (d c k - t) / (p k + d c k) ^ 2 := by
  rw [hfun_eq, hfun_eq]
  have hp := p_pos k
  set A := d c k - t with hA
  have hP1 : 0 < p k + t := by linarith
  have hP2 : 0 < p k + (t + η) := by linarith
  have e1 : ((t + η - d c k) / (p k + (t + η))) ^ 2 = (A - η) ^ 2 / (p k + (t + η)) ^ 2 := by
    rw [div_pow]; congr 1; ring
  have e2 : ((t - d c k) / (p k + t)) ^ 2 = A ^ 2 / (p k + t) ^ 2 := by
    rw [div_pow]; congr 1; ring
  rw [e1, e2]
  have h1 : A ^ 2 / (p k + (t + η)) ^ 2 ≤ A ^ 2 / (p k + t) ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_left₀ hP1.le (by linarith) 2)
  have h2 : η * A / (p k + d c k) ^ 2 ≤ η * A / (p k + (t + η)) ^ 2 :=
    div_le_div_of_nonneg_left (by nlinarith) (by positivity)
      (pow_le_pow_left₀ hP2.le (by linarith) 2)
  have h3 : (A - η) ^ 2 / (p k + (t + η)) ^ 2
      = A ^ 2 / (p k + (t + η)) ^ 2 - η * (2 * A - η) / (p k + (t + η)) ^ 2 := by
    field_simp; ring
  have h4 : η * A / (p k + (t + η)) ^ 2 ≤ η * (2 * A - η) / (p k + (t + η)) ^ 2 :=
    div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
  linarith

/-- d_n / a_n → 0: eventually `d_k < T a_k` (paper L913–916). -/
lemma eventually_d_lt {c : ℝ} (hc : ValidC c) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ k in atTop, d c k < T * a c k := by
  have hδ : 0 < min (1 / 2) (T / 4) := lt_min (by norm_num) (by linarith)
  filter_upwards [eventually_abs_mP_lt c hδ] with k hk
  have hp := p_pos k
  have hb := mP_bounds hc k
  rw [abs_lt] at hk
  have h1 : -mP c k < T / 4 := by linarith [hk.1, min_le_right (1 / 2 : ℝ) (T / 4)]
  have h2 : -mP c k < 1 / 2 := by linarith [hk.1, min_le_left (1 / 2 : ℝ) (T / 4)]
  have hd : d c k = p k * (-mP c k) := by unfold d; ring
  have ha : p k / 4 ≤ a c k := by unfold a; nlinarith
  have e1 : p k * (-mP c k) < p k * (T / 4) := mul_lt_mul_of_pos_left h1 hp
  have e2 : T * (p k / 4) ≤ T * a c k := mul_le_mul_of_nonneg_left ha hT.le
  rw [hd]; linarith

/-- Energy as a real series, for finite-energy allocations. -/
lemma energy_real {c : ℝ} {t : ℕ → ℝ} (hE : energy c t < ⊤) :
    Summable (fun k => mQ c t k ^ 2) ∧ energy c t = ENNReal.ofReal (∑' k, mQ c t k ^ 2) :=
  ⟨summable_mQ_sq_of_energy_lt_top hE,
    energy_eq_ofReal (summable_mQ_sq_of_energy_lt_top hE)⟩

/-! ### Step 1: t = d' is not optimal in 𝒜_pc(M) -/

lemma S_le {c : ℝ} (hc : ValidC c) : S c ≤ c / (2 * Real.sqrt 3) := by
  have hr : 0 < Real.sqrt 3 := by positivity
  have hsum1 : Summable (fun k => p (k + 1)) := (summable_nat_add_iff 1).mpr p_summable
  have htail : ∑' k, p (k + 1) = 1 / 2 := by
    have h := p_summable.tsum_eq_zero_add
    rw [tsum_p] at h
    have hp0 : p 0 = 1 / 2 := by unfold p; norm_num
    linarith
  have hds : Summable (fun k => d c (k + 1)) := (summable_nat_add_iff 1).mpr
    (Summable.of_nonneg_of_le (d_nonneg hc) (d_le_p hc) p_summable)
  have hle : ∀ k, d c (k + 1) ≤ c / Real.sqrt 3 * p (k + 1) := by
    intro k
    have hp := p_pos (k + 1)
    have hs3 : Real.sqrt 3 ≤ Real.sqrt (((k + 1 : ℕ) : ℝ) + 2) :=
      Real.sqrt_le_sqrt (by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    unfold d mP
    rw [if_neg (Nat.succ_ne_zero k)]
    rw [show -(p (k + 1) * (-c / Real.sqrt (((k + 1 : ℕ) : ℝ) + 2)))
        = c * p (k + 1) / Real.sqrt (((k + 1 : ℕ) : ℝ) + 2) by ring]
    rw [show c / Real.sqrt 3 * p (k + 1) = c * p (k + 1) / Real.sqrt 3 by ring]
    exact div_le_div_of_nonneg_left (by nlinarith [hc.1]) hr hs3
  unfold S
  calc ∑' k, d c (k + 1) ≤ ∑' k, c / Real.sqrt 3 * p (k + 1) :=
        hds.tsum_le_tsum hle (hsum1.mul_left _)
    _ = c / Real.sqrt 3 * (1 / 2) := by rw [tsum_mul_left, htail]
    _ = c / (2 * Real.sqrt 3) := by field_simp

lemma H_dd_le {c : ℝ} (hc : ValidC c) : H c (dd c) ≤ S c := by
  rw [← mass_dd hc]
  unfold H
  exact (posterm_summable hc (dd_nonneg hc) (dd_summable hc) (mass_nonneg (dd_nonneg hc))).tsum_le_tsum
    (fun k => max_le (by nlinarith [a_nonneg hc k, mass_nonneg (dd_nonneg hc)]) (dd_nonneg hc k))
    (dd_summable hc)

/-- Numerical facts of the explicit baseline used in Step 1 (paper L893, L897–900). -/
lemma step1_facts {c : ℝ} (hc : ValidC c) :
    0 < d c 1 - S c * a c 1 ∧ d c 1 ≤ S c ∧ S c < 1 ∧ d c 1 ≤ 1 / 4 := by
  have hr0 : 0 < Real.sqrt 3 := by positivity
  have hmP1 : mP c 1 = -c / Real.sqrt 3 := by simp [mP]; norm_num
  have hp1 : p 1 = 1 / 4 := by unfold p; norm_num
  have hd1 : d c 1 = c / (4 * Real.sqrt 3) := by unfold d; rw [hmP1, hp1]; field_simp
  have ha1 : a c 1 = (1 - c / Real.sqrt 3) / 8 := by unfold a; rw [hmP1, hp1]; ring
  have hS := S_le hc
  have hS0 : 0 ≤ S c := by rw [← mass_dd hc]; exact mass_nonneg (dd_nonneg hc)
  have hc0 := hc.1
  have hcr0 : 0 < c / Real.sqrt 3 := div_pos hc0 hr0
  have ha1le : a c 1 ≤ 1 / 8 := by rw [ha1]; linarith
  have ha1nn := a_nonneg hc 1
  have hSa : S c * a c 1 ≤ c / (2 * Real.sqrt 3) * (1 / 8) :=
    mul_le_mul hS ha1le ha1nn (by positivity)
  have hlt : c / (2 * Real.sqrt 3) * (1 / 8) < c / (4 * Real.sqrt 3) := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hdS : d c 1 ≤ S c := by
    unfold S
    exact ((summable_nat_add_iff 1).mpr
      (Summable.of_nonneg_of_le (d_nonneg hc) (d_le_p hc) p_summable)).le_tsum 0
      (fun k _ => d_nonneg hc (k + 1))
  have hr1 : 1 < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hS1 : c / (2 * Real.sqrt 3) < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith [hc.2]
  refine ⟨by rw [hd1]; linarith, hdS, by linarith, ?_⟩
  have := d_le_p hc 1; rw [hp1] at this; exact this

/-- Step 1 (paper L892–906): `D(d' − ε e_2) < D(d')` for a feasible pc allocation. -/
theorem pc_step1 {c Tmax M : ℝ} (hc : ValidC c) (hM : 1 < M) (hT : S c ≤ Tmax) :
    ∃ u, FeasiblePC c Tmax M u ∧ D c u < D c (dd c) := by
  obtain ⟨hg, hdS, hS1, hd14⟩ := step1_facts hc
  have hS0 : 0 ≤ S c := by rw [← mass_dd hc]; exact mass_nonneg (dd_nonneg hc)
  have hp1 := p_pos 1
  have hM2 : 0 < M ^ 2 - 1 := by nlinarith
  -- choice of ε (opaque)
  obtain ⟨ε, hε, hεg, hεp1, hεp2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < d c 1 - S c * a c 1 ∧
      ε ≤ p 1 ∧ ε ≤ p 1 * (M ^ 2 - 1) := by
    refine ⟨min ((d c 1 - S c * a c 1) / 2) (p 1 * min 1 (M ^ 2 - 1)), ?_, ?_, ?_, ?_⟩
    · exact lt_min (by linarith) (mul_pos hp1 (lt_min one_pos hM2))
    · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · refine le_trans (min_le_right _ _) ?_
      nlinarith [min_le_left (1 : ℝ) (M ^ 2 - 1)]
    · refine le_trans (min_le_right _ _) ?_
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) hp1.le
  have hSa : 0 ≤ S c * a c 1 := mul_nonneg hS0 (a_nonneg hc 1)
  have hεd : ε < d c 1 := by linarith
  -- the allocation u = d' − ε e_2 (opaque)
  obtain ⟨u, hu1, huk⟩ : ∃ u : ℕ → ℝ, u 1 = d c 1 - ε ∧ ∀ k, k ≠ 1 → u k = dd c k :=
    ⟨fun k => dd c k - (if k = 1 then ε else 0), by simp [dd], fun k hk => by simp [hk]⟩
  have hu0 : ∀ k, 0 ≤ u k := by
    intro k
    by_cases h : k = 1
    · subst h; rw [hu1]; linarith
    · rw [huk k h]; exact dd_nonneg hc k
  obtain ⟨hus, hmass'⟩ := tsum_one_point (g := u) (i := 1) (dd_summable hc) huk
  have hmass : mass u = S c - ε := by
    have h := mass_dd hc
    unfold mass at h ⊢
    rw [hmass', hu1, h]
    simp only [dd, one_ne_zero, if_false]
    ring
  -- energy: 𝒩(u) = 1 + h_2(d_2 − ε) ≤ 1 + (ε/p_2)² ≤ M²
  have hsq_dd : Summable (fun k => mQ c (dd c) k ^ 2) :=
    summable_of_ne_finset_zero (s := {0}) (fun k hk => by
      rw [Finset.mem_singleton] at hk; rw [mQ_dd_zero k hk]; ring)
  have hE_dd : ∑' k, mQ c (dd c) k ^ 2 = 1 := by
    rw [tsum_eq_single 0 (fun k hk => by rw [mQ_dd_zero k hk]; ring)]
    have hp := p_pos 0
    simp only [mQ, dd, mP, if_true, add_zero]
    rw [show p 0 * -1 / p 0 = -1 by field_simp]; norm_num
  obtain ⟨hsq_u, hE_u⟩ := tsum_one_point (g := fun k => mQ c u k ^ 2) (i := 1) hsq_dd
    (fun k hk => by simp only [mQ, huk k hk])
  have hEu : energy c u ≤ ENNReal.ofReal (M ^ 2) := by
    rw [energy_eq_ofReal hsq_u, hE_u, hE_dd]
    apply ENNReal.ofReal_le_ofReal
    have e1 : mQ c u 1 ^ 2 = hfun c 1 (d c 1 - ε) := by simp only [mQ, hfun, hu1]
    have e0 : mQ c (dd c) 1 ^ 2 = 0 := by rw [mQ_dd_zero 1 one_ne_zero]; ring
    rw [e1, e0, hfun_eq]
    have hden : p 1 ≤ p 1 + (d c 1 - ε) := by linarith
    have hq : ((d c 1 - ε - d c 1) / (p 1 + (d c 1 - ε))) ^ 2 ≤ (ε / p 1) ^ 2 := by
      rw [show d c 1 - ε - d c 1 = -ε by ring, neg_div, neg_sq]
      exact pow_le_pow_left₀ (div_nonneg hε.le (by linarith))
        (div_le_div_of_nonneg_left hε.le hp1 hden) 2
    have h1 : ε / p 1 ≤ 1 := by rw [div_le_one hp1]; exact hεp1
    have h2 : ε / p 1 ≤ M ^ 2 - 1 := by rw [div_le_iff₀ hp1]; linarith
    have h0 : 0 ≤ ε / p 1 := div_nonneg hε.le hp1.le
    nlinarith
  have hfeas : FeasiblePC c Tmax M u := by
    refine ⟨⟨hu0, hus, ?_, ?_, ?_, hEu⟩, ?_⟩
    · rw [huk 0 (by norm_num)]; simp [dd]
    · rw [hmass]; linarith
    · rw [hmass]; linarith
    · intro k hk
      by_cases h : k = 1
      · subst h; rw [hu1]; linarith
      · rw [huk k h]; simp [dd, Nat.one_le_iff_ne_zero.mp hk]
  refine ⟨u, hfeas, ?_⟩
  -- H(u) ≤ H(d') + ε π_+ − ε  (paper L894–896)
  have sa := a_summable hc
  have sdd := posterm_summable hc (dd_nonneg hc) (dd_summable hc) hS0
  have s1 : Summable (fun k => if k = 1 then ε else (0 : ℝ)) :=
    summable_of_ne_finset_zero (s := {1})
      (fun k hk => by rw [Finset.mem_singleton] at hk; simp [hk])
  have hpt : ∀ k, max (u k - (S c - ε) * a c k) 0
      ≤ max (dd c k - S c * a c k) 0 + ε * a c k - (if k = 1 then ε else 0) := by
    intro k
    have hak := a_nonneg hc k
    by_cases h : k = 1
    · subst h
      rw [hu1, if_pos rfl, show dd c 1 = d c 1 by simp [dd]]
      rw [max_eq_left (by nlinarith), max_eq_left (by linarith)]
      ring_nf; linarith
    · rw [huk k h, if_neg h, sub_zero]
      calc max (dd c k - (S c - ε) * a c k) 0
          = max (dd c k - S c * a c k + ε * a c k) 0 := by ring_nf
        _ ≤ _ := max_add_le_max_add (mul_nonneg hε.le hak)
  have hHu : H c u ≤ H c (dd c) + ε * piPlus c - ε := by
    unfold H
    rw [hmass, mass_dd hc]
    have hsu : Summable (fun k => max (u k - (S c - ε) * a c k) 0) :=
      posterm_summable hc hu0 hus (by linarith)
    calc ∑' k, max (u k - (S c - ε) * a c k) 0
        ≤ ∑' k, (max (dd c k - S c * a c k) 0 + ε * a c k - (if k = 1 then ε else 0)) :=
          hsu.tsum_le_tsum hpt ((sdd.add (sa.mul_left ε)).sub s1)
      _ = ∑' k, max (dd c k - S c * a c k) 0 + ε * piPlus c - ε := by
          rw [(sdd.add (sa.mul_left ε)).tsum_sub s1, sdd.tsum_add (sa.mul_left ε),
            tsum_mul_left, tsum_ite_eq]
          rfl
  -- D(u) < D(d')  (paper L897–900)
  have hpm := piPlus_add_piMinus hc
  have hpiM := piMinus_ge_half hc
  have hHdd := H_dd_le hc
  have hHn := H_nonneg (c := c) (dd c)
  have key : H c (dd c) < piMinus c * (1 + S c) := by nlinarith
  have hpp : piPlus c = 1 - piMinus c := by linarith
  rw [hpp] at hHu
  have h1 := mul_le_mul_of_nonneg_right hHu (by linarith : (0 : ℝ) ≤ 1 + S c)
  have h2 := mul_pos hε (sub_pos.mpr key)
  unfold D
  rw [hmass, mass_dd hc, div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

end Picard
