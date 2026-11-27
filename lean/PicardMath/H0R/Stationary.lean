import PicardMath.H0R.Descent

/-! Fixed-total-mass perturbations at relaxed minimizers. -/

open Filter Topology Set
open scoped ENNReal

noncomputable section

namespace Picard.H0.Model

variable (P : Model)

def ridgeGrad (lam U : ℝ) (t : ℕ → ℝ) (k : ℕ) : ℝ :=
  let f := P.ridgeCoord lam U t k
  2 * f * (1 - f) / (P.p k + t k + lam * (1 + U))

lemma ridgeGrad_sign {lam U : ℝ} (hl : 0 < lam) (hU : 0 ≤ U)
    {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (k : ℕ) :
    (P.ridgeGrad lam U t k < 0 ↔ t k < P.d k) ∧
    (0 < P.ridgeGrad lam U t k ↔ P.d k < t k) ∧
    (P.ridgeGrad lam U t k = 0 ↔ t k = P.d k) := by
  let q := P.p k + t k + lam * (1 + U)
  have hq : 0 < q := by dsimp [q]; positivity [P.p_pos k, ht k]
  have h1 : 0 < 1 - P.ridgeCoord lam U t k := by
    unfold ridgeCoord
    change 0 < 1 - (t k - P.d k) / q
    rw [sub_pos, div_lt_one hq]
    dsimp [q]
    nlinarith [P.p_pos k, P.d_pos k, mul_nonneg hl.le hU]
  have h : P.ridgeGrad lam U t k = (t k - P.d k) *
      (2 * (1 - P.ridgeCoord lam U t k) / q ^ 2) := by
    unfold ridgeGrad
    have hf : P.ridgeCoord lam U t k = (t k - P.d k) / q := rfl
    change 2 * P.ridgeCoord lam U t k * (1 - P.ridgeCoord lam U t k) / q = _
    rw [hf]
    field_simp [hq.ne']
  have hc : 0 < 2 * (1 - P.ridgeCoord lam U t k) / q ^ 2 := by positivity
  rw [h]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [zero_mul, sub_neg] using
      (mul_lt_mul_iff_left₀ hc (b := t k - P.d k) (c := (0 : ℝ)))
  · simpa only [zero_mul, sub_pos] using
      (mul_lt_mul_iff_left₀ hc (b := (0 : ℝ)) (c := t k - P.d k))
  · simp [hc.ne', sub_eq_zero]

lemma ridgeSlope_fixed_mass (lam U : ℝ) (t v : ℕ → ℝ) (k : ℕ) :
    P.ridgeSlope lam U t v 0 k = P.ridgeGrad lam U t k * v k := by
  simp only [ridgeSlope, ridgeGrad, mul_zero, sub_zero]
  ring

lemma relaxed_active_le_d {lam Tmax M U : ℝ} (hl : 0 < lam)
    (hP : P.RidgeInfeasible lam M) {t : ℕ → ℝ}
    (hopt : P.IsOptimalRelaxed lam Tmax M t U) {k : ℕ}
    (hact : U * P.a k < t k) : t k ≤ P.d k := by
  by_contra! hkd
  obtain ⟨ht, hs, hz, hm, hcap, -⟩ := hopt.1
  have hU := (P.relaxed_mass_pos hP hopt.1).le
  have hk : k ≠ 0 := by
    rintro rfl
    simp [P.a_zero, hz] at hact
  let v : ℕ → ℝ := fun n => if n = k then -1 else 0
  have hv : Summable v := (hasSum_ite_eq k (-1 : ℝ)).summable
  have hvsum : (∑' n, v n) = -1 := (hasSum_ite_eq k (-1 : ℝ)).tsum_eq
  have hpath : ∀ᶠ e : ℝ in 𝓝[>] 0,
      (∀ n, 0 ≤ t n + e * v n) ∧ t 0 + e * v 0 = 0 ∧
      mass (fun n => t n + e * v n) ≤ U + e * 0 ∧ U + e * 0 ≤ Tmax ∧
      P.DAt (U + e * 0) (fun n => t n + e * v n) ≤ P.DAt U t := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
      nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hact))] with e he hemax
    have he0 : 0 < e := he
    have hen : ∀ n, 0 ≤ t n + e * v n := by
      intro n
      by_cases hnk : n = k
      · subst n
        simp only [v, ite_true, mul_neg, mul_one]
        linarith [mul_nonneg hU (P.a_nonneg k), show e < t k - U * P.a k from hemax]
      · simpa [v, hnk] using ht n
    have hme : mass (fun n => t n + e * v n) = mass t - e := by
      rw [mass, hs.tsum_add (hv.mul_left e), tsum_mul_left, hvsum]
      simp [mass, sub_eq_add_neg]
    simp only [mul_zero, add_zero]
    refine ⟨hen, by simp [v, hk.symm, hz], by rw [hme]; linarith, hcap, ?_⟩
    apply P.DAt_nonincreasing hU ht hen
    intro n
    by_cases hnk : n = k
    · subst n
      simp only [v, ite_true, mul_neg, mul_one]
      rw [max_eq_right (by linarith [show e < t k - U * P.a k from hemax])]
      exact le_max_right _ _
    · simp [v, hnk]
  have h := P.relaxed_slope_nonneg hl hP hopt hv hpath
  simp_rw [P.ridgeSlope_fixed_mass, v, mul_ite, mul_zero] at h
  rw [tsum_ite_eq] at h
  have hg := (P.ridgeGrad_sign hl hU ht k).2.1.mpr hkd
  linarith

lemma exists_strictActiveR {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hs : Summable t)
    (hT : 0 < mass t) : ∃ k, mass t * P.a k < t k := by
  by_contra! h
  have hH : P.H t = 0 := by
    unfold H
    have hzero (k : ℕ) : max (t k - mass t * P.a k) 0 = 0 :=
      max_eq_right (sub_nonpos.mpr (h k))
    simp only [hzero, tsum_zero]
  exact (P.H_pos ht hs hT).ne' hH

lemma relaxed_grad_le_of_transfer {lam Tmax M U : ℝ} (hl : 0 < lam)
    (hP : P.RidgeInfeasible lam M) {t : ℕ → ℝ}
    (hopt : P.IsOptimalRelaxed lam Tmax M t U) {i j : ℕ}
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) (hti : 0 < t i)
    (hshape : U * P.a i < t i ∨ (t i ≤ U * P.a i ∧ t j < U * P.a j)) :
    P.ridgeGrad lam U t i ≤ P.ridgeGrad lam U t j := by
  obtain ⟨ht, hs, hz, hm, hcap, -⟩ := hopt.1
  have hU := (P.relaxed_mass_pos hP hopt.1).le
  let vi : ℕ → ℝ := fun n => if n = i then 1 else 0
  let vj : ℕ → ℝ := fun n => if n = j then 1 else 0
  let v : ℕ → ℝ := fun n => vj n - vi n
  have hvi : Summable vi := (hasSum_ite_eq i (1 : ℝ)).summable
  have hvj : Summable vj := (hasSum_ite_eq j (1 : ℝ)).summable
  have hv : Summable v := hvj.sub hvi
  have hvsum : (∑' n, v n) = 0 := by
    unfold v
    rw [hvj.tsum_sub hvi]
    simp [vi, vj, tsum_ite_eq]
  have hvi' : v i = -1 := by simp [v, vi, vj, hij]
  have hvj' : v j = 1 := by simp [v, vi, vj, hij.symm]
  have hvn (n : ℕ) (hni : n ≠ i) (hnj : n ≠ j) : v n = 0 := by
    simp [v, vi, vj, hni, hnj]
  obtain ⟨δ, hδ, hsmall⟩ :
      ∃ δ > 0, ∀ e, 0 < e → e < δ → e < t i ∧
        (U * P.a i < t i - e ∨ (t i ≤ U * P.a i ∧ t j + e < U * P.a j)) := by
    rcases hshape with h | ⟨h1, h2⟩
    · refine ⟨min (t i) (t i - U * P.a i), lt_min hti (sub_pos.mpr h), ?_⟩
      intro e _ he
      exact ⟨he.trans_le (min_le_left _ _), Or.inl (by
        linarith [he.trans_le (min_le_right (t i) (t i - U * P.a i))])⟩
    · refine ⟨min (t i) (U * P.a j - t j), lt_min hti (sub_pos.mpr h2), ?_⟩
      intro e _ he
      exact ⟨he.trans_le (min_le_left _ _), Or.inr ⟨h1, by
        linarith [he.trans_le (min_le_right (t i) (U * P.a j - t j))]⟩⟩
  have hpath : ∀ᶠ e : ℝ in 𝓝[>] 0,
      (∀ n, 0 ≤ t n + e * v n) ∧ t 0 + e * v 0 = 0 ∧
      mass (fun n => t n + e * v n) ≤ U + e * 0 ∧ U + e * 0 ≤ Tmax ∧
      P.DAt (U + e * 0) (fun n => t n + e * v n) ≤ P.DAt U t := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
      nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with e he heδ
    have he0 : 0 < e := he
    obtain ⟨heit, hcase⟩ := hsmall e he0 heδ
    let u : ℕ → ℝ := fun n => t n + e * v n
    have hui : u i = t i - e := by simp [u, hvi', sub_eq_add_neg]
    have huj : u j = t j + e := by simp [u, hvj']
    have hun (n : ℕ) (hni : n ≠ i) (hnj : n ≠ j) : u n = t n := by
      simp [u, hvn n hni hnj]
    have hu (n : ℕ) : 0 ≤ u n := by
      by_cases hni : n = i
      · subst n
        rw [hui]
        linarith
      by_cases hnj : n = j
      · subst n
        rw [huj]
        exact add_nonneg (ht j) he0.le
      rw [hun n hni hnj]
      exact ht n
    have hmass : mass u = mass t := by
      unfold u mass
      rw [hs.tsum_add (hv.mul_left e), tsum_mul_left, hvsum, mul_zero, add_zero]
    simp only [mul_zero, add_zero]
    refine ⟨hu, (hun 0 hi.symm hj.symm).trans hz, hmass ▸ hm, hcap, ?_⟩
    rcases hcase with ha | ⟨hiI, hjI⟩
    · apply P.DAt_nonincreasing hU ht hu
      intro n
      by_cases hni : n = i
      · subst n
        rw [hui, max_eq_right (sub_nonpos.mpr ha.le)]
        exact le_max_right _ _
      by_cases hnj : n = j
      · subst n
        rw [huj]
        exact max_le_max_right _ (by linarith)
      rw [hun n hni hnj]
    · let f : ℕ → ℝ := fun n => max (U * P.a n - t n) 0
      let g : ℕ → ℝ := fun n => max (U * P.a n - u n) 0
      have hf : Summable f := Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
        (fun n => max_le (sub_le_self _ (ht n)) (mul_nonneg hU (P.a_nonneg n)))
        (P.a_summable.mul_left U)
      have hfg := (tsum_two_point (g := g) hij hf
        (fun n hni hnj => by simp [g, f, hun n hni hnj])).2
      have hgi : g i - f i = e := by
        dsimp [g, f]
        rw [hui, max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
      have hgj : g j - f j = -e := by
        dsimp [g, f]
        rw [huj, max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
      rw [hgi, hgj, add_assoc, add_neg_cancel, add_zero] at hfg
      change (U * P.piMinus + ∑' n, g n) / (1 + U) ≤ (U * P.piMinus + ∑' n, f n) / (1 + U)
      rw [hfg]
  have h := P.relaxed_slope_nonneg hl hP hopt hv hpath
  have hsum (k : ℕ) :
      Summable (fun n => if n = k then P.ridgeGrad lam U t n else 0) :=
    summable_of_ne_finset_zero (s := {k}) (fun n hn => ite_eq_right (by simpa using hn))
  simp_rw [P.ridgeSlope_fixed_mass, v, vi, vj, mul_sub, mul_ite, mul_one, mul_zero] at h
  rw [(hsum j).tsum_sub (hsum i), tsum_ite_eq, tsum_ite_eq] at h
  linarith

lemma relaxed_ge_d_of_escape {lam Tmax M U : ℝ} (hl : 0 < lam)
    (hP : P.RidgeInfeasible lam M) {t : ℕ → ℝ}
    (hopt : P.IsOptimalRelaxed lam Tmax M t U) (hesc : mass t < U) {k : ℕ} (hk : k ≠ 0) :
    P.d k ≤ t k := by
  by_contra! hkd
  obtain ⟨ht, hs, hz, -, hcap, -⟩ := hopt.1
  have hU := (P.relaxed_mass_pos hP hopt.1).le
  let v : ℕ → ℝ := fun n => if n = k then 1 else 0
  have hv : Summable v := (hasSum_ite_eq k (1 : ℝ)).summable
  have hvsum : (∑' n, v n) = 1 := (hasSum_ite_eq k (1 : ℝ)).tsum_eq
  have hpath : ∀ᶠ e : ℝ in 𝓝[>] 0,
      (∀ n, 0 ≤ t n + e * v n) ∧ t 0 + e * v 0 = 0 ∧
      mass (fun n => t n + e * v n) ≤ U + e * 0 ∧ U + e * 0 ≤ Tmax ∧
      P.DAt (U + e * 0) (fun n => t n + e * v n) ≤ P.DAt U t := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
      nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hesc))] with e he hemax
    have he0 : 0 < e := he
    have hv0 (n : ℕ) : 0 ≤ v n := by dsimp [v]; split_ifs <;> norm_num
    have hu (n : ℕ) : 0 ≤ t n + e * v n := add_nonneg (ht n) (mul_nonneg he0.le (hv0 n))
    have hm : mass (fun n => t n + e * v n) = mass t + e := by
      rw [mass, hs.tsum_add (hv.mul_left e), tsum_mul_left, hvsum, mul_one]
      rfl
    simp only [mul_zero, add_zero]
    refine ⟨hu, by simp [v, hk.symm, hz], by rw [hm]; linarith [show e < U - mass t from hemax],
      hcap, ?_⟩
    exact P.DAt_nonincreasing hU ht hu (fun n => max_le_max_right _
      (by linarith [mul_nonneg he0.le (hv0 n)]))
  have h := P.relaxed_slope_nonneg hl hP hopt hv hpath
  simp_rw [P.ridgeSlope_fixed_mass, v, mul_ite, mul_zero, mul_one] at h
  rw [tsum_ite_eq] at h
  exact (not_lt_of_ge h) ((P.ridgeGrad_sign hl hU ht k).1.mpr hkd)

lemma relaxed_ge_d_of_active_eq {lam Tmax M U : ℝ} (hl : 0 < lam)
    (hP : P.RidgeInfeasible lam M) {t : ℕ → ℝ}
    (hopt : P.IsOptimalRelaxed lam Tmax M t U) {i : ℕ} (hi : i ≠ 0)
    (hia : U * P.a i < t i) (hid : t i = P.d i) {k : ℕ} (hk : k ≠ 0) :
    P.d k ≤ t k := by
  by_contra! hkd
  have hU := (P.relaxed_mass_pos hP hopt.1).le
  have hik : i ≠ k := by rintro rfl; exact hkd.ne hid
  have hti := (mul_nonneg hU (P.a_nonneg i)).trans_lt hia
  have hgrad := P.relaxed_grad_le_of_transfer hl hP hopt hi hk hik hti (Or.inl hia)
  rw [(P.ridgeGrad_sign hl hU hopt.1.1 i).2.2.mpr hid] at hgrad
  exact (not_lt_of_ge hgrad) ((P.ridgeGrad_sign hl hU hopt.1.1 k).1.mpr hkd)

end Picard.H0.Model
