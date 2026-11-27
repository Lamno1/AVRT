import PicardMath.H0R.Existence

/-! Equalization and the fixed-ridge kink tail. -/

open Filter Topology

noncomputable section

namespace Picard.H0.Model

variable (P : Model)

open Classical in
/-- The derivative threshold in Theorem 10.7. -/
def ridgeGamma (t : ℕ → ℝ) (κA κI : ℝ) : ℝ :=
  if ∃ k, t k < mass t * P.a k then min (-κA) (κI / max 1 (mass t / 2)) else -κA

lemma ridgeGrad_eq_of_same_class {lam Tmax M : ℝ} (hl : 0 < lam) (hM : 1 ≤ M)
    (hT : P.S ≤ Tmax) (hP : P.RidgeInfeasible lam M) {t : ℕ → ℝ}
    (ht : P.IsOptimalR lam Tmax M t) {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0)
    (hclass : (mass t * P.a i < t i ∧ mass t * P.a j < t j) ∨
      (t i < mass t * P.a i ∧ t j < mass t * P.a j)) :
    P.ridgeGrad lam (mass t) t i = P.ridgeGrad lam (mass t) t j := by
  by_cases hij : i = j
  · rw [hij]
  have ho := P.isOptimalRelaxed_of_optimalR hl hM hT ht
  have hm := P.mass_pos_of_ridgeInfeasible hP ht.1
  rcases hclass with ⟨hai, haj⟩ | ⟨hii, hij'⟩
  · have hti := (mul_nonneg hm.le (P.a_nonneg i)).trans_lt hai
    have htj := (mul_nonneg hm.le (P.a_nonneg j)).trans_lt haj
    exact le_antisymm (P.relaxed_grad_le_of_transfer hl hP ho hi hj hij hti (Or.inl hai))
      (P.relaxed_grad_le_of_transfer hl hP ho hj hi (Ne.symm hij) htj (Or.inl haj))
  · have hti := (P.d_pos i).trans (P.inactiveR_over hl hM hT hP ht hi hii)
    have htj := (P.d_pos j).trans (P.inactiveR_over hl hM hT hP ht hj hij')
    exact le_antisymm
      (P.relaxed_grad_le_of_transfer hl hP ho hi hj hij hti (Or.inr ⟨hii.le, hij'⟩))
      (P.relaxed_grad_le_of_transfer hl hP ho hj hi (Ne.symm hij) htj (Or.inr ⟨hij'.le, hii⟩))

lemma ridgeGrad_abs_le {lam U : ℝ} (hl : 0 < lam) (hU : 0 ≤ U)
    {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (k : ℕ) :
    |P.ridgeGrad lam U t k| ≤ 4 * |t k - P.d k| / (lam * (1 + U)) ^ 2 := by
  let q := P.p k + t k + lam * (1 + U)
  let L := lam * (1 + U)
  have hL : 0 < L := by dsimp [L]; positivity
  have hqL : L ≤ q := by dsimp [q, L]; linarith [P.p_pos k, ht k]
  have hq := hL.trans_le hqL
  have hd : P.d k ≤ P.p k := mul_le_of_le_one_right (P.p_pos k).le (P.u_le_one k)
  have h1 : |1 - P.ridgeCoord lam U t k| ≤ 2 := by
    have hf : |P.ridgeCoord lam U t k| ≤ 1 := by
      change |(t k - P.d k) / q| ≤ 1
      rw [abs_div, abs_of_pos hq, div_le_one hq]
      apply abs_le.mpr
      dsimp [q]
      constructor <;> linarith [P.p_pos k, P.d_pos k, ht k]
    exact (abs_sub _ _).trans (by rw [abs_one]; linarith)
  unfold ridgeGrad
  change |2 * P.ridgeCoord lam U t k * (1 - P.ridgeCoord lam U t k) / q| ≤ _
  rw [abs_div, abs_of_pos hq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hf : |P.ridgeCoord lam U t k| = |t k - P.d k| / q := by
    change |(t k - P.d k) / q| = _
    rw [abs_div, abs_of_pos hq]
  calc
    _ ≤ (2 * |P.ridgeCoord lam U t k| * 2) / q := by
      apply div_le_div_of_nonneg_right _ hq.le
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 4 * |t k - P.d k| / q ^ 2 := by rw [hf]; field_simp [hq.ne']; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hL.le hqL 2)

theorem kink_tailR_quantitative {lam Tmax M : ℝ} (hlam : 0 < lam) (hM : 1 ≤ M)
    (hT : P.S ≤ Tmax)
    (hP : P.RidgeInfeasible lam M) {t : ℕ → ℝ} (ht : P.IsOptimalR lam Tmax M t) :
    ∃ κA κI : ℝ, κA < 0 ∧ 0 < κI ∧
      (∀ k, mass t * P.a k < t k → P.ridgeGrad lam (mass t) t k = κA) ∧
      (∀ k, t k < mass t * P.a k → P.ridgeGrad lam (mass t) t k = κI) ∧
      let γ := P.ridgeGamma t κA κI
      0 < γ ∧ ∀ k, P.p k < (lam * (1 + mass t)) ^ 2 * γ / 4 →
        t k = mass t * P.a k := by
  classical
  have hm := P.mass_pos_of_ridgeInfeasible hP ht.1
  let U := mass t
  let L := lam * (1 + U)
  let B := max 1 (U / 2)
  have hL : 0 < L := by dsimp [L, U]; positivity
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨i, hi⟩ := P.exists_strictActiveR ht.1.1 ht.1.2.1 hm
  have hi0 : i ≠ 0 := by rintro rfl; simp [P.a_zero, ht.1.2.2.1] at hi
  let ga := P.ridgeGrad lam U t i
  have hga : ga < 0 := (P.ridgeGrad_sign hlam hm.le ht.1.1 i).1.mpr
    (P.activeR_lt_d hlam hM hT hP ht hi0 hi)
  have hI : ∃ ci > 0, ∀ k, k ≠ 0 → t k < U * P.a k →
      P.ridgeGrad lam U t k = ci := by
    by_cases h : ∃ j, j ≠ 0 ∧ t j < U * P.a j
    · obtain ⟨j, hj, hjI⟩ := h
      refine ⟨P.ridgeGrad lam U t j, (P.ridgeGrad_sign hlam hm.le ht.1.1 j).2.1.mpr
        (P.inactiveR_over hlam hM hT hP ht hj hjI), fun k hk hkI => ?_⟩
      exact P.ridgeGrad_eq_of_same_class hlam hM hT hP ht hk hj (Or.inr ⟨hkI, hjI⟩)
    · exact ⟨1, zero_lt_one, fun k hk hkI => False.elim (h ⟨k, hk, hkI⟩)⟩
  obtain ⟨ci, hci, hiEq⟩ := hI
  have hactive (k : ℕ) (hka : U * P.a k < t k) : P.ridgeGrad lam U t k = ga := by
    have hk : k ≠ 0 := by rintro rfl; simp [U, P.a_zero, ht.1.2.2.1] at hka
    exact P.ridgeGrad_eq_of_same_class hlam hM hT hP ht hk hi0 (Or.inl ⟨hka, hi⟩)
  have hinactive (k : ℕ) (hki : t k < U * P.a k) : P.ridgeGrad lam U t k = ci := by
    have hk : k ≠ 0 := by rintro rfl; simp [U, P.a_zero, ht.1.2.2.1] at hki
    exact hiEq k hk hki
  let γ := P.ridgeGamma t ga ci
  have hγ : 0 < γ := by
    dsimp [γ, ridgeGamma]
    split_ifs
    · exact lt_min (neg_pos.mpr hga) (div_pos hci hB)
    · exact neg_pos.mpr hga
  have hγA : γ ≤ -ga := by
    dsimp [γ, ridgeGamma]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  refine ⟨ga, ci, hga, hci, hactive, hinactive, hγ, fun k hp => ?_⟩
  change P.p k < L ^ 2 * γ / 4 at hp
  by_cases hk : k = 0
  · subst k
    simp [P.a_zero, ht.1.2.2.1]
  by_contra heq
  have hdp : P.d k ≤ P.p k := mul_le_of_le_one_right (P.p_pos k).le (P.u_le_one k)
  have hgrad := P.ridgeGrad_abs_le hlam hm.le ht.1.1 k
  change |P.ridgeGrad lam U t k| ≤ 4 * |t k - P.d k| / L ^ 2 at hgrad
  rcases lt_or_gt_of_ne heq with hki | hka
  · have hkd := P.inactiveR_over hlam hM hT hP ht hk hki
    have ha : P.a k ≤ P.p k / 2 := by
      unfold Model.a
      nlinarith [mul_nonneg (P.p_pos k).le (P.u_pos k).le]
    have htk : t k ≤ P.p k * B := by
      calc
        t k ≤ U * P.a k := hki.le
        _ ≤ U * (P.p k / 2) := mul_le_mul_of_nonneg_left ha hm.le
        _ = P.p k * (U / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (P.p_pos k).le
    have hbd : ci ≤ 4 * (P.p k * B) / L ^ 2 := by
      rw [hiEq k hk hki, abs_of_pos hci, abs_of_pos (sub_pos.mpr hkd)] at hgrad
      exact hgrad.trans (div_le_div_of_nonneg_right (by linarith [P.d_pos k]) (sq_nonneg _))
    have hγI : γ ≤ ci / B := by
      dsimp [γ, ridgeGamma]
      rw [ite_eq_left (show ∃ j, t j < mass t * P.a j from ⟨k, hki⟩)]
      exact min_le_right _ _
    have hγB : γ * B ≤ ci := (le_div_iff₀ hB).mp hγI
    have hlt : 4 * (P.p k * B) / L ^ 2 < ci := by
      apply (div_lt_iff₀ (by positivity : 0 < L ^ 2)).mpr
      nlinarith [mul_lt_mul_of_pos_right hp hB,
        mul_le_mul_of_nonneg_left hγB (sq_nonneg L)]
    exact (not_lt_of_ge hbd) hlt
  · have hkd := P.activeR_lt_d hlam hM hT hP ht hk hka
    rw [hactive k hka, abs_of_neg hga, abs_of_neg (sub_neg.mpr hkd), neg_sub] at hgrad
    have hbd : -ga ≤ 4 * P.p k / L ^ 2 :=
      hgrad.trans (div_le_div_of_nonneg_right (by linarith [ht.1.1 k]) (sq_nonneg _))
    have hlt : 4 * P.p k / L ^ 2 < -ga := by
      apply (div_lt_iff₀ (by positivity : 0 < L ^ 2)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hγA (sq_nonneg L)]
    exact (not_lt_of_ge hbd) hlt

theorem kink_tailR {lam Tmax M : ℝ} (hlam : 0 < lam) (hM : 1 ≤ M) (hT : P.S ≤ Tmax)
    (hP : P.RidgeInfeasible lam M) {t : ℕ → ℝ} (ht : P.IsOptimalR lam Tmax M t) :
    ∃ θ > 0, ∀ k, k ≠ 0 → P.p k < θ → t k = mass t * P.a k := by
  obtain ⟨κA, κI, -, -, -, -, h⟩ := P.kink_tailR_quantitative hlam hM hT hP ht
  dsimp only at h
  obtain ⟨hγ, htail⟩ := h
  have hm := mass_nonneg ht.1.1
  exact ⟨_, by positivity, fun k _ hk => htail k hk⟩

theorem kink_tailR_finite {lam Tmax M : ℝ} (hlam : 0 < lam) (hM : 1 ≤ M) (hT : P.S ≤ Tmax)
    (hP : P.RidgeInfeasible lam M) {t : ℕ → ℝ} (ht : P.IsOptimalR lam Tmax M t) :
    {k | t k ≠ mass t * P.a k}.Finite := by
  obtain ⟨θ, hθ, htail⟩ := P.kink_tailR hlam hM hT hP ht
  have hlim : Tendsto P.p atTop (nhds 0) := P.p_sum.summable.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds hθ))
  apply (Set.finite_le_nat N).subset
  intro k hk
  change k ≤ N
  by_contra! hNk
  have hk0 : k ≠ 0 := by omega
  exact hk (htail k hk0 (hN k hNk.le))

theorem kink_tailR_card_bound {lam Tmax M : ℝ} (hlam : 0 < lam) (hM : 1 ≤ M)
    (hT : P.S ≤ Tmax) (hP : P.RidgeInfeasible lam M) {t : ℕ → ℝ}
    (ht : P.IsOptimalR lam Tmax M t) :
    ∃ κA κI : ℝ, κA < 0 ∧ 0 < κI ∧
      (∀ k, mass t * P.a k < t k → P.ridgeGrad lam (mass t) t k = κA) ∧
      (∀ k, t k < mass t * P.a k → P.ridgeGrad lam (mass t) t k = κI) ∧
      let γ := P.ridgeGamma t κA κI
      ∀ s : Finset ℕ, (∀ k ∈ s, t k ≠ mass t * P.a k) →
        (s.card : ℝ) ≤ 4 / ((lam * (1 + mass t)) ^ 2 * γ) := by
  classical
  obtain ⟨κA, κI, hA, hI, heqA, heqI, h⟩ := P.kink_tailR_quantitative hlam hM hT hP ht
  refine ⟨κA, κI, hA, hI, heqA, heqI, ?_⟩
  dsimp only at h ⊢
  obtain ⟨hγ, htail⟩ := h
  intro s hs
  let γ := P.ridgeGamma t κA κI
  let A := (lam * (1 + mass t)) ^ 2 * γ
  have hm := mass_nonneg ht.1.1
  have hA0 : 0 < A := by
    exact mul_pos (pow_pos (mul_pos hlam (by linarith)) _) hγ
  have hsum : (∑ k ∈ s, A / 4) ≤ 1 := calc
    _ ≤ ∑ k ∈ s, P.p k := Finset.sum_le_sum (fun k hk => le_of_not_gt
      (fun hlt => hs k hk (htail k hlt)))
    _ ≤ _ := P.p_sum.tsum_eq ▸ P.p_sum.summable.sum_le_tsum s (fun k _ => (P.p_pos k).le)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  change (s.card : ℝ) ≤ 4 / A
  exact (le_div_iff₀ hA0).mpr (by linarith)

end Picard.H0.Model
