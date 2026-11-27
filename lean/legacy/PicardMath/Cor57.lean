/-
  PicardMath/Cor57.lean — proof of Corollary 5.7 (norm saturation), following the paper
  (paper_body.md L1159–1198), with the citation gap found by Agent A closed: the strictly
  inactive mode j is taken from `lemma_4_5_eventually_proof` (every mode beyond N is
  strictly inactive), not from finiteness of the active set alone.
-/
import PicardMath.Lemma44
import PicardMath.Lemma45

open scoped BigOperators ENNReal
open Filter Topology

noncomputable section

namespace Picard

/-- Changing a summable sequence at two indices. -/
lemma tsum_two_point {f g : ℕ → ℝ} {i j : ℕ} (hij : i ≠ j) (hf : Summable f)
    (hg : ∀ k, k ≠ i → k ≠ j → g k = f k) :
    Summable g ∧ ∑' k, g k = ∑' k, f k + (g i - f i) + (g j - f j) := by
  have hd : ∀ k ∉ ({i, j} : Finset ℕ), g k - f k = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [hg k hk.1 hk.2, sub_self]
  have hsd : Summable (fun k => g k - f k) := summable_of_ne_finset_zero hd
  have hgs : Summable g := by simpa using hsd.add hf
  refine ⟨hgs, ?_⟩
  have h1 : ∑' k, (g k - f k) = (g i - f i) + (g j - f j) := by
    rw [tsum_eq_sum hd, Finset.sum_pair hij]
  have h2 : ∑' k, (g k - f k) = ∑' k, g k - ∑' k, f k := hgs.tsum_sub hf
  linarith

lemma energy_eq_ofReal {c : ℝ} {t : ℕ → ℝ} (hs : Summable (fun k => mQ c t k ^ 2)) :
    energy c t = ENNReal.ofReal (∑' k, mQ c t k ^ 2) := by
  unfold energy
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k => sq_nonneg _) hs]

/-- Coordinate energy `h_n(y) = ((p_n m_P(n) + y)/(p_n + y))²`. -/
def hfun (c : ℝ) (k : ℕ) (y : ℝ) : ℝ := ((p k * mP c k + y) / (p k + y)) ^ 2

lemma continuousAt_hfun (c : ℝ) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ContinuousAt (hfun c k) x := by
  have hp := p_pos k
  unfold hfun
  apply ContinuousAt.pow
  apply ContinuousAt.div (by fun_prop) (by fun_prop)
  linarith

theorem cor_5_7_proof {c Tmax M : ℝ} (hc : ValidC c) {t : ℕ → ℝ}
    (hopt : IsOptimal c Tmax M t) :
    energy c t = ENNReal.ofReal (M ^ 2) := by
  obtain ⟨⟨ht, hs, ht0, hT, hTmax, hE⟩, hmin⟩ := hopt
  by_contra hne
  have hlt : energy c t < ENNReal.ofReal (M ^ 2) := lt_of_le_of_ne hE hne
  have hfin : energy c t < ⊤ := hlt.trans ENNReal.ofReal_lt_top
  have hsq := summable_mQ_sq_of_energy_lt_top hfin
  set T := mass t with hTdef
  set E := ∑' k, mQ c t k ^ 2 with hEdef
  have hEM : E < M ^ 2 := by
    rw [energy_eq_ofReal hsq] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp hlt).1
  have sa := a_summable hc
  -- Step 1: some mode i is TV-active (L1163–1169)
  have ha0 : a c 0 = 0 := by simp [a, mP]
  have hpiM : 0 < piMinus c := by
    have hb0 : b c 0 = p 0 := by unfold b mP; rw [if_pos rfl]; ring
    have hle : b c 0 ≤ piMinus c :=
      (b_summable hc).le_tsum 0 (fun k _ => b_nonneg hc k)
    linarith [p_pos 0]
  obtain ⟨i, hi⟩ : ∃ i, T * a c i < t i := by
    by_contra hcon
    push Not at hcon
    have hz : ∑' k, (t k - T * a c k) = T - T * piPlus c := by
      rw [hs.tsum_sub (sa.mul_left T), tsum_mul_left]; rfl
    have hle : ∑' k, (t k - T * a c k) ≤ 0 :=
      tsum_nonpos (fun k => by linarith [hcon k])
    have hpm : T * piPlus c + T * piMinus c = T := by
      rw [← mul_add, piPlus_add_piMinus hc, mul_one]
    linarith [mul_pos hT hpiM]
  have hi0 : i ≠ 0 := by
    rintro rfl; rw [ha0, ht0, mul_zero] at hi; exact lt_irrefl _ hi
  -- Step 2: a strictly inactive mode j ≠ i, j ≥ 2 (Lemma 4.5, eventual form)
  obtain ⟨N, hN⟩ := lemma_4_5_eventually_proof hc ht hT hfin
  set j := N + i + 1 with hjdef
  have hij : i ≠ j := by omega
  have hj0 : j ≠ 0 := by omega
  have hj : t j < T * a c j := hN j (by omega)
  set ε0 := min (t i - T * a c i) (T * a c j - t j)
  have hε0 : 0 < ε0 := lt_min (by linarith) (by linarith)
  -- Step 3: choose ε small enough for the energy (continuity, L1190–1196)
  set Δ : ℝ → ℝ := fun ε =>
    (hfun c i (t i - ε) - hfun c i (t i)) + (hfun c j (t j + ε) - hfun c j (t j))
  have hci : Tendsto (fun ε : ℝ => hfun c i (t i - ε)) (𝓝 0) (𝓝 (hfun c i (t i))) := by
    have h1 : Tendsto (fun ε : ℝ => t i - ε) (𝓝 0) (𝓝 (t i)) := by
      simpa using (tendsto_const_nhds (x := t i)).sub (tendsto_id (x := 𝓝 (0 : ℝ)))
    exact (continuousAt_hfun c i (ht i)).tendsto.comp h1
  have hcj : Tendsto (fun ε : ℝ => hfun c j (t j + ε)) (𝓝 0) (𝓝 (hfun c j (t j))) := by
    have h1 : Tendsto (fun ε : ℝ => t j + ε) (𝓝 0) (𝓝 (t j)) := by
      simpa using (tendsto_const_nhds (x := t j)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
    exact (continuousAt_hfun c j (ht j)).tendsto.comp h1
  have hΔ : Tendsto Δ (𝓝 0) (𝓝 0) := by
    simpa [Δ] using (hci.sub (tendsto_const_nhds (x := hfun c i (t i)))).add
      (hcj.sub (tendsto_const_nhds (x := hfun c j (t j))))
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < ε0 ∧ Δ ε < M ^ 2 - E := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < ε0 := nhdsWithin_le_nhds (gt_mem_nhds hε0)
    have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Δ ε < M ^ 2 - E :=
      nhdsWithin_le_nhds (hΔ.eventually (gt_mem_nhds (by linarith)))
    exact h1.and (h2.and h3)
  obtain ⟨ε, hε, hεε0, hεΔ⟩ := hev.exists
  have hε1 : ε < t i - T * a c i := lt_of_lt_of_le hεε0 (min_le_left _ _)
  have hε2 : ε < T * a c j - t j := lt_of_lt_of_le hεε0 (min_le_right _ _)
  -- Step 4: the mass-preserving transfer u = t − ε e_i + ε e_j (L1173–1189)
  set u : ℕ → ℝ := fun k => t k - (if k = i then ε else 0) + (if k = j then ε else 0)
    with hudef
  have hui : u i = t i - ε := by simp [u, hij]
  have huj : u j = t j + ε := by simp [u, hij.symm]
  have huk : ∀ k, k ≠ i → k ≠ j → u k = t k := by
    intro k h1 h2; simp [u, h1, h2]
  have hai := mul_nonneg hT.le (a_nonneg hc i)
  have hu_nonneg : ∀ k, 0 ≤ u k := by
    intro k
    by_cases h1 : k = i
    · subst h1; rw [hui]; linarith
    · by_cases h2 : k = j
      · subst h2; rw [huj]; linarith [ht j]
      · rw [huk k h1 h2]; exact ht k
  obtain ⟨hus, hmass'⟩ := tsum_two_point (g := u) hij hs huk
  have hmass : mass u = T := by
    change ∑' k, u k = T
    rw [hmass', hui, huj]; simp only [T, mass]; ring
  have hu0 : u 0 = 0 := by rw [huk 0 (Ne.symm hi0) (Ne.symm hj0), ht0]
  -- H(u) = H(t) − ε
  have spos : Summable (fun k => max (t k - T * a c k) 0) :=
    Summable.of_nonneg_of_le (fun k => le_max_right _ _)
      (fun k => max_le (by linarith [mul_nonneg hT.le (a_nonneg hc k)]) (ht k)) hs
  have hH : H c u = H c t - ε := by
    obtain ⟨_, h⟩ := tsum_two_point (g := fun k => max (u k - mass u * a c k) 0) hij spos
      (fun k h1 h2 => by simp only [hmass, huk k h1 h2])
    change ∑' k, max (u k - mass u * a c k) 0 = ∑' k, max (t k - T * a c k) 0 - ε
    rw [h, hmass, hui, huj, max_eq_left (by linarith : (0:ℝ) ≤ t i - ε - T * a c i),
      max_eq_left (by linarith : (0:ℝ) ≤ t i - T * a c i),
      max_eq_right (by linarith : t j + ε - T * a c j ≤ 0),
      max_eq_right (by linarith : t j - T * a c j ≤ 0)]
    ring
  -- energy(u) = E + Δ ε < M²
  have hEu : energy c u ≤ ENNReal.ofReal (M ^ 2) := by
    obtain ⟨hsu, h⟩ := tsum_two_point (g := fun k => mQ c u k ^ 2) hij hsq
      (fun k h1 h2 => by simp only [mQ, huk k h1 h2])
    rw [energy_eq_ofReal hsu, h]
    apply ENNReal.ofReal_le_ofReal
    have : (mQ c u i ^ 2 - mQ c t i ^ 2) + (mQ c u j ^ 2 - mQ c t j ^ 2) = Δ ε := by
      simp only [Δ, hfun, mQ, hui, huj]
    linarith
  have hfeas : Feasible c Tmax M u :=
    ⟨hu_nonneg, hus, hu0, by rw [hmass]; exact hT, by rw [hmass]; exact hTmax, hEu⟩
  -- Step 5: strict decrease of d_TV contradicts optimality
  have hcmp := hmin u hfeas
  rw [lemma_4_4_item1_proof hc ht hs, lemma_4_4_item1_proof hc hu_nonneg hus] at hcmp
  unfold D at hcmp
  rw [hH, hmass] at hcmp
  have h1T : (0 : ℝ) < 1 + T := by linarith
  rw [div_le_div_iff_of_pos_right h1T] at hcmp
  linarith

end Picard
