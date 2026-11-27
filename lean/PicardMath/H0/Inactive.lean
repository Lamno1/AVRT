import PicardMath.H0.Saturation
/-! L6: strictly inactive coordinates over-cancel, by finite perturbations. -/
open scoped BigOperators ENNReal
open Filter Topology Set
set_option maxHeartbeats 1000000
noncomputable section
namespace Picard.H0.Model
theorem inactive_over_of_exists_over (P : Model) {Tmax M : ℝ}
    {t : ℕ → ℝ} (hopt : P.IsOptimal Tmax M t) (hex : ∃ k, k ≠ 0 ∧ P.d k < t k) :
    ∀ j, 1 ≤ j → t j < mass t * P.a j → P.d j < t j := by
  intro j hj1 hjin
  obtain ⟨⟨ht0, hts, ht1, hTpos, hTmax, hE⟩, hmin⟩ := hopt
  have hopt' : P.IsOptimal Tmax M t := ⟨⟨ht0, hts, ht1, hTpos, hTmax, hE⟩, hmin⟩
  have hj0 : j ≠ 0 := by omega
  by_contra hcon
  push Not at hcon   -- t j ≤ P.d j
  obtain ⟨k, hk0, hkd⟩ := hex
  have hjk : j ≠ k := by intro h; rw [h] at hcon; linarith
  have hfin : P.energy t < ⊤ := lt_of_le_of_lt hE ENNReal.ofReal_lt_top
  obtain ⟨hsq, hEt⟩ := P.energy_real hfin
  have hsat := P.saturation hopt'
  have hpj := P.p_pos j
  have hpk := P.p_pos k
  have hdk := P.d_pos k
  -- the rate λ at mode k
  set lam := (P.p k + P.d k) / (P.p k + t k) ^ 2 * ((t k - P.d k) / (P.p k + t k)) with hlam
  have hlam0 : 0 < lam := by
    have h1 : 0 < P.p k + t k := by linarith
    rw [hlam]; exact mul_pos (by positivity) (div_pos (by linarith) h1)
  -- choice of ε (Step 2: ε < min{T a_j − t_j, t_k − d_k}, plus the energy condition)
  obtain ⟨ε, hε, hε1, hε2, hε3, -, -⟩ := exists_small (x₁ := mass t * P.a j - t j)
    (x₂ := t k - P.d k) (x₃ := lam * P.p j ^ 2) (x₄ := 1) (x₅ := 1)
    (by linarith) (by linarith) (by positivity) one_pos one_pos
  -- the transfer t̃ = t + ε e_j − ε e_k
  obtain ⟨u, huj, huk, hun⟩ : ∃ u : ℕ → ℝ, u j = t j + ε ∧ u k = t k - ε ∧
      ∀ n, n ≠ j → n ≠ k → u n = t n :=
    ⟨fun n => if n = j then t j + ε else if n = k then t k - ε else t n,
      by simp, by simp [hjk.symm], fun n h1 h2 => by simp [h1, h2]⟩
  obtain ⟨hus, hum⟩ := tsum_two_point (g := u) hjk hts hun
  have hmu : mass u = mass t := by
    unfold mass at *; rw [hum, huj, huk]; ring
  have hu0 : ∀ n, 0 ≤ u n := by
    intro n
    by_cases h1 : n = j
    · subst h1; rw [huj]; linarith [ht0 n]
    · by_cases h2 : n = k
      · subst h2; rw [huk]; linarith
      · rw [hun n h1 h2]; exact ht0 n
  -- Step 4: strict energy decrease
  obtain ⟨hsqu, hEu⟩ := tsum_two_point (g := fun n => P.hfun n (u n)) hjk hsq
    (fun n h1 h2 => by simp only [hun n h1 h2])
  have hΔ : (P.hfun j (u j) - P.hfun j (t j)) + (P.hfun k (u k) - P.hfun k (t k)) < 0 := by
    rw [huj, huk]
    have hup := P.hfun_up_le j (ht0 j) hcon hε.le
    have hdown := P.hfun_down_decrease k hε.le (show P.d k ≤ t k - ε by linarith)
    have hq : ε ^ 2 / P.p j ^ 2 < ε * lam := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    rw [← hlam] at hdown
    linarith
  have hE_lt : ∑' n, P.hfun n (u n) < ∑' n, P.hfun n (t n) := by rw [hEu]; linarith
  have hEu_le : P.energy u ≤ ENNReal.ofReal (M ^ 2) := by
    refine le_trans ?_ hE
    rw [P.energy_eq_ofReal hsqu, hEt]
    exact ENNReal.ofReal_le_ofReal hE_lt.le
  have hfeas : P.Feasible Tmax M u :=
    ⟨hu0, hus, by rw [hun 0 (Ne.symm hj0) (Ne.symm hk0)]; exact ht1,
      by rw [hmu]; exact hTpos, by rw [hmu]; exact hTmax, hEu_le⟩
  -- Step 3: D does not increase
  have hHu : P.H u ≤ P.H t := by
    unfold H
    rw [hmu]
    refine (P.posterm_summable hu0 hus hTpos.le).tsum_le_tsum (fun n => ?_)
      (P.posterm_summable ht0 hts hTpos.le)
    by_cases h1 : n = j
    · subst h1; rw [huj, max_eq_right (by linarith)]; exact le_max_right _ _
    · by_cases h2 : n = k
      · subst h2; rw [huk]; exact max_le_max (by linarith) le_rfl
      · rw [hun n h1 h2]
  have hDu : P.D u ≤ P.D t := by
    unfold D; rw [hmu]
    exact div_le_div_of_nonneg_right hHu (by linarith)
  -- Step 5: t̃ is optimal, so Cor 5.7 forces 𝒩(t̃) = M², contradicting 𝒩(t̃) < 𝒩(t*) = M²
  have huopt : P.IsOptimal Tmax M u := ⟨hfeas, fun s hs => le_trans hDu (hmin s hs)⟩
  have hsatu := P.saturation huopt
  rw [P.energy_eq_ofReal hsqu] at hsatu
  rw [hEt] at hsat
  have hnn_u : 0 ≤ ∑' n, P.hfun n (u n) := tsum_nonneg (fun _ => sq_nonneg _)
  have hnn_t : 0 ≤ ∑' n, P.hfun n (t n) := tsum_nonneg (fun _ => sq_nonneg _)
  have hM2 : (0 : ℝ) ≤ M ^ 2 := sq_nonneg _
  have e_u := (ENNReal.ofReal_eq_ofReal_iff hnn_u hM2).mp hsatu
  have e_t := (ENNReal.ofReal_eq_ofReal_iff hnn_t hM2).mp hsat
  linarith

theorem quadratic_compensation (P : Model) {Tmax M : ℝ} (hT : P.S ≤ Tmax) {t : ℕ → ℝ}
    (htpc : P.Feasible Tmax M t) (hTS : mass t < P.S)
    {j k : ℕ} (hj0 : j ≠ 0) (hk0 : k ≠ 0) (htj : t j = P.d j)
    (hdj : P.d j < mass t * P.a j) (hkd : t k < P.d k) :
    ∃ w, P.Feasible Tmax M w ∧ P.D w < P.D t := by
  obtain ⟨ht0, hts, ht1, hTpos, _, hE⟩ := htpc
  have hfin : P.energy t < ⊤ := lt_of_le_of_lt hE ENNReal.ofReal_lt_top
  obtain ⟨hsq, hEt⟩ := P.energy_real hfin
  have hH := P.H_pos ht0 hts hTpos
  have hjk : j ≠ k := by intro h; rw [h] at htj; linarith
  have hpj := P.p_pos j
  have hpk := P.p_pos k
  have hdk := P.d_pos k
  have htk := ht0 k
  obtain ⟨κ, hκpos, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ κ = (P.d k - t k) / (P.p k + P.d k) ^ 2 :=
    ⟨_, div_pos (by linarith) (by positivity), rfl⟩
  have hqpos : 0 < κ * P.p j ^ 2 := by positivity
  have hT1 : (0 : ℝ) < 1 + mass t := by linarith
  obtain ⟨ε, hε, hε1, hε2, hε3, hε4, hε5⟩ := exists_small (x₁ := mass t * P.a j - P.d j)
    (x₂ := P.d k - t k) (x₃ := κ * P.p j ^ 2) (x₄ := (P.S - mass t) / 2)
    (x₅ := P.H t * (κ * P.p j ^ 2) / (1 + mass t))
    (by linarith) (by linarith) hqpos (by linarith) (by positivity)
  have hε5' : ε * (1 + mass t) < P.H t * (κ * P.p j ^ 2) := (lt_div_iff₀ hT1).mp hε5
  obtain ⟨η, hη, hηε, hηH, hcancel⟩ : ∃ η : ℝ, 0 < η ∧ η < ε ∧
      η * (1 + mass t) < P.H t * ε ∧ κ * η = ε ^ 2 / P.p j ^ 2 := by
    refine ⟨ε ^ 2 / (κ * P.p j ^ 2), by positivity, ?_, ?_, ?_⟩
    · rw [div_lt_iff₀ hqpos]; nlinarith
    · rw [div_mul_eq_mul_div, div_lt_iff₀ hqpos]; nlinarith
    · field_simp
  obtain ⟨w, hwj, hwk, hwn⟩ : ∃ w : ℕ → ℝ, w j = P.d j + ε ∧ w k = t k + η ∧
      ∀ n, n ≠ j → n ≠ k → w n = t n :=
    ⟨fun n => if n = j then P.d j + ε else if n = k then t k + η else t n,
      by simp, by simp [hjk.symm], fun n h1 h2 => by simp [h1, h2]⟩
  obtain ⟨hws, hwm⟩ := tsum_two_point (g := w) hjk hts hwn
  have hmw : mass w = mass t + ε + η := by
    unfold mass at *; rw [hwm, hwj, hwk, htj]; ring
  have hw0 : ∀ n, 0 ≤ w n := by
    intro n
    by_cases h1 : n = j
    · subst h1; rw [hwj]; linarith [P.d_pos n]
    · by_cases h2 : n = k
      · subst h2; rw [hwk]; linarith
      · rw [hwn n h1 h2]; exact ht0 n
  have hEw : P.energy w ≤ ENNReal.ofReal (M ^ 2) := by
    obtain ⟨hsqw, hEw⟩ := tsum_two_point (g := fun n => P.hfun n (w n)) hjk hsq
      (fun n h1 h2 => by simp only [hwn n h1 h2])
    refine le_trans ?_ hE
    rw [P.energy_eq_ofReal hsqw, hEw, hEt]
    apply ENNReal.ofReal_le_ofReal
    rw [hwj, hwk, htj, P.hfun_d]
    have hjb := P.hfun_up_le j (P.d_pos j).le le_rfl hε.le
    rw [P.hfun_d] at hjb
    have hkb := P.hfun_decrease k htk hη.le (by linarith)
    have hc2 : η * (P.d k - t k) / (P.p k + P.d k) ^ 2 = ε ^ 2 / P.p j ^ 2 := by
      rw [mul_div_assoc, ← hκ, mul_comm, hcancel]
    linarith
  have hfeas : P.Feasible Tmax M w :=
    ⟨hw0, hws, by rw [hwn 0 (Ne.symm hj0) (Ne.symm hk0)]; exact ht1,
      by rw [hmw]; linarith, by rw [hmw]; linarith, hEw⟩
  refine ⟨w, hfeas, ?_⟩
  have st := P.posterm_summable ht0 hts hTpos.le
  have sk : Summable (fun n => if n = k then η else (0 : ℝ)) :=
    summable_of_ne_finset_zero (s := {k}) (fun n hn => by
      rw [Finset.mem_singleton] at hn; simp [hn])
  have hpt : ∀ n, max (w n - (mass t + ε + η) * P.a n) 0
      ≤ max (t n - mass t * P.a n) 0 + (if n = k then η else 0) := by
    intro n
    have han := P.a_nonneg n
    by_cases h1 : n = j
    · subst h1
      rw [hwj, ite_eq_right hjk, add_zero, max_eq_right (by nlinarith)]
      exact le_max_right _ _
    · by_cases h2 : n = k
      · subst h2
        rw [hwk, ite_eq_left rfl]
        calc max (t n + η - (mass t + ε + η) * P.a n) 0
            ≤ max (t n - mass t * P.a n + η) 0 := max_le_max (by nlinarith) le_rfl
          _ ≤ _ := max_add_le_max_add hη.le
      · rw [hwn n h1 h2, ite_eq_right h2, add_zero]
        exact max_le_max (by nlinarith) le_rfl
  have hHw : P.H w ≤ P.H t + η := by
    unfold H
    rw [hmw]
    calc ∑' n, max (w n - (mass t + ε + η) * P.a n) 0
        ≤ ∑' n, (max (t n - mass t * P.a n) 0 + if n = k then η else 0) :=
          (P.posterm_summable hw0 hws (by linarith)).tsum_le_tsum hpt (st.add sk)
      _ = ∑' n, max (t n - mass t * P.a n) 0 + η := by
          rw [st.tsum_add sk, tsum_ite_eq]
  unfold D
  rw [hmw]
  calc P.H w / (1 + (mass t + ε + η)) ≤ (P.H t + η) / (1 + (mass t + ε + η)) :=
        div_le_div_of_nonneg_right hHw (by linarith)
    _ < P.H t / (1 + mass t) := by
        rw [div_lt_div_iff₀ (by linarith) hT1]; nlinarith


lemma inactive_raise (P : Model) {Tmax M : ℝ} {t : ℕ → ℝ}
    (ht : P.Feasible Tmax M t) (hslack : mass t < Tmax)
    {j : ℕ} (hj : j ≠ 0) (hjd : t j < P.d j) (hji : t j < mass t * P.a j) :
    ∃ u, P.Feasible Tmax M u ∧ P.D u < P.D t := by
  obtain ⟨htn, hts, ht0, hT, hTmax, hE⟩ := ht
  obtain ⟨ε, hε, hεd, hεi, hεT, _, _⟩ := exists_small
    (x₁ := P.d j - t j) (x₂ := mass t * P.a j - t j) (x₃ := Tmax - mass t)
    (x₄ := 1) (x₅ := 1) (by linarith) (by linarith) (by linarith) one_pos one_pos
  let u := Function.update t j (t j + ε)
  have huj : u j = t j + ε := by simp [u]
  have hun : ∀ n, n ≠ j → u n = t n := by intro n hn; simp [u, hn]
  obtain ⟨hus, hum⟩ := tsum_one_point hts hun
  have hmu : mass u = mass t + ε := by unfold mass at *; rw [hum, huj]; ring
  have hun0 : ∀ n, 0 ≤ u n := by
    intro n; by_cases hn : n = j
    · subst hn; rw [huj]; linarith [htn n]
    · rw [hun n hn]; exact htn n
  have hEu : P.energy u ≤ P.energy t := by
    unfold energy
    apply ENNReal.tsum_le_tsum
    intro n; apply ENNReal.ofReal_le_ofReal
    by_cases hn : n = j
    · subst hn; rw [huj]
      have hd := P.hfun_decrease n (htn n) hε.le (by linarith)
      have hp : 0 ≤ ε * (P.d n - t n) / (P.p n + P.d n)^2 := by positivity
      linarith
    · rw [hun n hn]
  have hfeas : P.Feasible Tmax M u :=
    ⟨hun0, hus, by rw [hun 0 (Ne.symm hj), ht0],
     by rw [hmu]; linarith, by rw [hmu]; linarith, hEu.trans hE⟩
  refine ⟨u, hfeas, ?_⟩
  have hHu : P.H u ≤ P.H t := by
    apply (P.pos_summable hun0 hus).tsum_le_tsum _ (P.pos_summable htn hts)
    intro n; rw [hmu]
    by_cases hn : n = j
    · subst hn; rw [huj, max_eq_right (by nlinarith [P.a_nonneg n])]
      exact le_max_right _ _
    · rw [hun n hn]; exact max_le_max (by nlinarith [P.a_nonneg n]) le_rfl
  have hH := P.H_pos htn hts hT
  unfold D; rw [hmu]
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right hHu (by linarith))
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos hH hε]

/-- L6, including the case where no coordinate initially over-cancels.
The latter case uses mass slack and exact quadratic energy compensation. -/
theorem inactive_over (P : Model) {Tmax M : ℝ} (hM : 1 < M) (hT : P.S ≤ Tmax)
    {t : ℕ → ℝ} (hopt : P.IsOptimal Tmax M t) {j : ℕ} (hj : j ≠ 0)
    (hji : t j < mass t * P.a j) : P.d j < t j := by
  by_cases hex : ∃ k, k ≠ 0 ∧ P.d k < t k
  · exact P.inactive_over_of_exists_over hopt hex j (by omega) hji
  by_contra hcon
  push Not at hcon hex
  have hle : ∀ k, t k ≤ P.dd k := by
    intro k; by_cases hk : k = 0
    · subst hk; simp [dd, hopt.1.2.2.1]
    · simpa [dd, hk] using hex k hk
  have hne : t ≠ P.dd := by
    intro heq
    have hs := P.saturation hopt
    rw [heq, P.dd_energy] at hs
    have he := (ENNReal.ofReal_eq_ofReal_iff (show (0:ℝ) ≤ 1 by norm_num) (sq_nonneg M)).mp
      (show ENNReal.ofReal (1:ℝ) = ENNReal.ofReal (M^2) by simpa using hs)
    nlinarith
  obtain ⟨k, hk⟩ : ∃ k, t k < P.dd k := by
    by_contra hn; push Not at hn
    exact hne (funext fun k => le_antisymm (hle k) (hn k))
  have hTS : mass t < P.S := hopt.1.2.1.tsum_lt_tsum hle hk P.dd_summable
  by_cases hjd : t j < P.d j
  · obtain ⟨u, hu, hDu⟩ := P.inactive_raise hopt.1 (hTS.trans_le hT) hj hjd hji
    exact (not_lt_of_ge (hopt.2 u hu)) hDu
  have hjd : t j = P.d j := le_antisymm hcon (le_of_not_gt hjd)
  have hk0 : k ≠ 0 := by
    rintro rfl; simp [dd, hopt.1.2.2.1] at hk
  have hkd : t k < P.d k := by simpa [dd, hk0] using hk
  obtain ⟨u, hu, hDu⟩ := P.quadratic_compensation hT hopt.1 hTS hj hk0 hjd
    (by simpa [hjd] using hji) hkd
  exact (not_lt_of_ge (hopt.2 u hu)) hDu

end Picard.H0.Model
