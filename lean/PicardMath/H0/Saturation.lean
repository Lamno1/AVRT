import PicardMath.H0.Active
/-! L5: unconditional norm saturation, including the case with no inactive modes. -/
open scoped BigOperators ENNReal
open Filter Topology Set
noncomputable section
namespace Picard.H0.Model
theorem saturation (P : Model) {Tmax M : ℝ} {t : ℕ → ℝ}
    (hopt : P.IsOptimal Tmax M t) :
    P.energy t = ENNReal.ofReal (M ^ 2) := by
  obtain ⟨⟨ht, hs, ht0, hT, hTmax, hE⟩, hmin⟩ := hopt
  by_contra hne
  have hlt : P.energy t < ENNReal.ofReal (M ^ 2) := lt_of_le_of_ne hE hne
  have hfin : P.energy t < ⊤ := hlt.trans ENNReal.ofReal_lt_top
  obtain ⟨hsq, _⟩ := P.energy_real hfin
  set T := mass t with hTdef
  set E := ∑' k, P.hfun k (t k) with hEdef
  have hEM : E < M ^ 2 := by
    rw [P.energy_eq_ofReal hsq] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp hlt).1
  have sa := P.a_summable
  -- Step 1: some mode i is TV-active (L1163–1169)
  have ha0 := P.a_zero
  have hpiM := P.piMinus_pos
  obtain ⟨i, hi⟩ : ∃ i, T * P.a i < t i := by
    by_contra hcon
    push Not at hcon
    have hz : ∑' k, (t k - T * P.a k) = T - T * (1 - P.piMinus) := by
      rw [hs.tsum_sub (sa.mul_left T), tsum_mul_left, P.sum_a]; rfl
    have hle : ∑' k, (t k - T * P.a k) ≤ 0 :=
      tsum_nonpos (fun k => by linarith [hcon k])
    have hpm : T * (1 - P.piMinus) + T * P.piMinus = T := by ring
    linarith [mul_pos hT hpiM]
  have hi0 : i ≠ 0 := by
    rintro rfl; rw [ha0, ht0, mul_zero] at hi; exact lt_irrefl _ hi
  by_cases hin : ∃ j, t j < T * P.a j
  · obtain ⟨j, hj⟩ := hin
    have hij : i ≠ j := by rintro rfl; linarith
    have hj0 : j ≠ 0 := by rintro rfl; rw [ha0, ht0, mul_zero] at hj; linarith
    set ε0 := min (t i - T * P.a i) (T * P.a j - t j)
    have hε0 : 0 < ε0 := lt_min (by linarith) (by linarith)
    -- Step 3: choose ε small enough for the energy (continuity, L1190–1196)
    set Δ : ℝ → ℝ := fun ε =>
      (P.hfun i (t i - ε) - P.hfun i (t i)) + (P.hfun j (t j + ε) - P.hfun j (t j))
    have hci : Tendsto (fun ε : ℝ => P.hfun i (t i - ε)) (𝓝 0) (𝓝 (P.hfun i (t i))) := by
      have h1 : Tendsto (fun ε : ℝ => t i - ε) (𝓝 0) (𝓝 (t i)) := by
        simpa using (tendsto_const_nhds (x := t i)).sub (tendsto_id (x := 𝓝 (0 : ℝ)))
      exact (P.continuousAt_hfun i (ht i)).tendsto.comp h1
    have hcj : Tendsto (fun ε : ℝ => P.hfun j (t j + ε)) (𝓝 0) (𝓝 (P.hfun j (t j))) := by
      have h1 : Tendsto (fun ε : ℝ => t j + ε) (𝓝 0) (𝓝 (t j)) := by
        simpa using (tendsto_const_nhds (x := t j)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
      exact (P.continuousAt_hfun j (ht j)).tendsto.comp h1
    have hΔ : Tendsto Δ (𝓝 0) (𝓝 0) := by
      simpa [Δ] using (hci.sub (tendsto_const_nhds (x := P.hfun i (t i)))).add
        (hcj.sub (tendsto_const_nhds (x := P.hfun j (t j))))
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < ε0 ∧ Δ ε < M ^ 2 - E := by
      have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
      have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < ε0 := nhdsWithin_le_nhds (gt_mem_nhds hε0)
      have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Δ ε < M ^ 2 - E :=
        nhdsWithin_le_nhds (hΔ.eventually (gt_mem_nhds (by linarith)))
      exact h1.and (h2.and h3)
    obtain ⟨ε, hε, hεε0, hεΔ⟩ := hev.exists
    have hε1 : ε < t i - T * P.a i := lt_of_lt_of_le hεε0 (min_le_left _ _)
    have hε2 : ε < T * P.a j - t j := lt_of_lt_of_le hεε0 (min_le_right _ _)
    -- Step 4: the mass-preserving transfer u = t − ε e_i + ε e_j (L1173–1189)
    set u : ℕ → ℝ := fun k => t k - (if k = i then ε else 0) + (if k = j then ε else 0)
      with hudef
    have hui : u i = t i - ε := by simp [u, hij]
    have huj : u j = t j + ε := by simp [u, hij.symm]
    have huk : ∀ k, k ≠ i → k ≠ j → u k = t k := by
      intro k h1 h2; simp [u, h1, h2]
    have hai := mul_nonneg hT.le (P.a_nonneg i)
    have hu_nonneg : ∀ k, 0 ≤ u k := by
      intro k
      by_cases h1 : k = i
      · subst h1; rw [hui]; linarith
      · by_cases h2 : k = j
        · subst h2; rw [huj]; linarith [ht k]
        · rw [huk k h1 h2]; exact ht k
    obtain ⟨hus, hmass'⟩ := tsum_two_point (g := u) hij hs huk
    have hmass : mass u = T := by
      change ∑' k, u k = T
      rw [hmass', hui, huj]; simp only [T, mass]; ring
    have hu0 : u 0 = 0 := by rw [huk 0 (Ne.symm hi0) (Ne.symm hj0), ht0]
    -- H(u) = H(t) − ε
    have spos : Summable (fun k => max (t k - T * P.a k) 0) :=
      Summable.of_nonneg_of_le (fun k => le_max_right _ _)
        (fun k => max_le (by linarith [mul_nonneg hT.le (P.a_nonneg k)]) (ht k)) hs
    have hH : P.H u = P.H t - ε := by
      obtain ⟨_, h⟩ := tsum_two_point (g := fun k => max (u k - mass u * P.a k) 0) hij spos
        (fun k h1 h2 => by simp only [hmass, huk k h1 h2])
      change ∑' k, max (u k - mass u * P.a k) 0 = ∑' k, max (t k - T * P.a k) 0 - ε
      rw [h, hmass, hui, huj, max_eq_left (by linarith : (0:ℝ) ≤ t i - ε - T * P.a i),
        max_eq_left (by linarith : (0:ℝ) ≤ t i - T * P.a i),
        max_eq_right (by linarith : t j + ε - T * P.a j ≤ 0),
        max_eq_right (by linarith : t j - T * P.a j ≤ 0)]
      ring
    -- energy(u) = E + Δ ε < M²
    have hEu : P.energy u ≤ ENNReal.ofReal (M ^ 2) := by
      obtain ⟨hsu, h⟩ := tsum_two_point (g := fun k => P.hfun k (u k)) hij hsq
        (fun k h1 h2 => by simp only [huk k h1 h2])
      rw [P.energy_eq_ofReal hsu, h]
      apply ENNReal.ofReal_le_ofReal
      have : (P.hfun i (u i) - P.hfun i (t i)) + (P.hfun j (u j) - P.hfun j (t j)) = Δ ε := by
        simp only [Δ, hui, huj]
      linarith
    have hfeas : P.Feasible Tmax M u :=
      ⟨hu_nonneg, hus, hu0, by rw [hmass]; exact hT, by rw [hmass]; exact hTmax, hEu⟩
    -- Step 5: strict decrease of d_TV contradicts optimality
    have hcmp := hmin u hfeas
    unfold D at hcmp
    rw [hH, hmass] at hcmp
    have h1T : (0 : ℝ) < 1 + T := by linarith
    rw [div_le_div_iff_of_pos_right h1T] at hcmp
    linarith
  
  · push Not at hin
    have hH : P.H t = T * P.piMinus := by
      have hL : P.L t = 0 := by
        unfold L
        have hz : ∀ k, max (mass t * P.a k - t k) 0 = 0 := fun k =>
          max_eq_right (by linarith [hin k])
        simp only [hz, tsum_zero]
      rw [P.H_eq_mass_piMinus_add_L ht hs, hL, add_zero]
    set Δ : ℝ → ℝ := fun ε => P.hfun i (t i - ε) - P.hfun i (t i)
    have hc : Tendsto Δ (𝓝 0) (𝓝 0) := by
      have harg : Tendsto (fun ε : ℝ => t i - ε) (𝓝 0) (𝓝 (t i)) := by
        simpa using tendsto_const_nhds.sub (tendsto_id (x := 𝓝 (0 : ℝ)))
      simpa [Δ] using ((P.continuousAt_hfun i (ht i)).tendsto.comp harg).sub
        (tendsto_const_nhds (x := P.hfun i (t i)))
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 < ε ∧ ε < t i - T * P.a i ∧ ε < T ∧ Δ ε < M^2 - E := by
      have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
      have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < t i - T * P.a i :=
        nhdsWithin_le_nhds (gt_mem_nhds (by linarith))
      have hmass : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < T :=
        nhdsWithin_le_nhds (gt_mem_nhds hT)
      have henergy : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Δ ε < M^2 - E :=
        nhdsWithin_le_nhds (hc.eventually (gt_mem_nhds (by linarith)))
      exact hpos.and (hsmall.and (hmass.and henergy))
    obtain ⟨ε, hε, hεi, hεT, hεE⟩ := hev.exists
    let u := Function.update t i (t i - ε)
    have hui : u i = t i - ε := by simp [u]
    have hun : ∀ n, n ≠ i → u n = t n := by intro n hn; simp [u, hn]
    obtain ⟨hus, hum⟩ := tsum_one_point hs hun
    have hmu : mass u = T - ε := by unfold mass; rw [hum, hui]; change T + _ = _; ring
    have hu_nonneg : ∀ n, 0 ≤ u n := by
      intro n; by_cases hn : n = i
      · subst hn; rw [hui]; nlinarith [P.a_nonneg n]
      · rw [hun n hn]; exact ht n
    have huact : ∀ n, mass u * P.a n ≤ u n := by
      intro n; rw [hmu]
      by_cases hn : n = i
      · subst hn; rw [hui]; nlinarith [P.a_nonneg n]
      · rw [hun n hn]; nlinarith [P.a_nonneg n, hin n]
    have hHu : P.H u = (T - ε) * P.piMinus := by
      have hLu : P.L u = 0 := by
        unfold L
        have hz : ∀ n, max (mass u * P.a n - u n) 0 = 0 := fun n =>
          max_eq_right (by linarith [huact n])
        simp only [hz, tsum_zero]
      rw [P.H_eq_mass_piMinus_add_L hu_nonneg hus, hLu, add_zero, hmu]
    have hEu : P.energy u ≤ ENNReal.ofReal (M^2) := by
      obtain ⟨hsu, heu⟩ := tsum_one_point (g := fun n => P.hfun n (u n)) hsq
        (fun n hn => by rw [hun n hn])
      rw [P.energy_eq_ofReal hsu, heu, hui]
      apply ENNReal.ofReal_le_ofReal
      change E + Δ ε ≤ M^2
      linarith
    have hfeas : P.Feasible Tmax M u :=
      ⟨hu_nonneg, hus, by rw [hun 0 (Ne.symm hi0), ht0],
       by rw [hmu]; linarith, by rw [hmu]; linarith, hEu⟩
    have hcmp := hmin u hfeas
    unfold D at hcmp
    rw [hHu, hH, hmu] at hcmp
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at hcmp
    nlinarith [mul_pos hε P.piMinus_pos]

end Picard.H0.Model
