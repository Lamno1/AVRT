import PicardMath.H0R.Stationary

/-! Exclusion of the remaining escaped-mass configuration in Appendix C. -/

open Filter Topology Set
open scoped ENNReal

noncomputable section

namespace Picard.H0.Model

variable (P : Model)

private lemma mass_excess_bound {U r α : ℝ} (hU : 0 ≤ U) (hr : r ≤ U - P.S)
    (ha : α ≤ P.S / (1 + P.S)) (hbelow : U * P.piMinus / (1 + U) ≤ α) :
    r ≤ (5 / 12) * (P.piMinus - α) * (1 + U) := by
  let S := P.S
  let b := P.piMinus - α
  let b₀ := (1 + S ^ 2) / (2 * (1 + S))
  let U₀ := 2 * S / (1 + S ^ 2)
  have hS : 0 < S := P.S_pos
  have hb₀ : 0 < b₀ := by dsimp [b₀]; positivity
  have hb : b₀ ≤ b := by
    dsimp [b, b₀]
    rw [div_le_iff₀ (by positivity)]
    have ha' := (le_div_iff₀ (show 0 < 1 + S by positivity)).mp ha
    have hp : (1 + S) / 2 ≤ P.piMinus := by
      rw [P.piMinus_eq]
      dsimp [S]
      linarith [P.p_pos 0]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 1 + S by positivity)]
  have hUb : U * b ≤ α := by
    have h := (div_le_iff₀ (show 0 < 1 + U by positivity)).mp hbelow
    dsimp [b]
    linarith
  have hUb₀ : U * b₀ ≤ α := (mul_le_mul_of_nonneg_left hb hU).trans hUb
  have hu : U ≤ U₀ := by
    have h₀ : U₀ * b₀ = S / (1 + S) := by
      dsimp [U₀, b₀]
      field_simp
    apply (mul_le_mul_iff_left₀ hb₀).mp
    exact hUb₀.trans (ha.trans_eq h₀.symm)
  have hu₀ : 0 ≤ U₀ := by dsimp [U₀]; positivity
  have hmono : (U - S) / (1 + U) ≤ (U₀ - S) / (1 + U₀) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1 + S by positivity)]
  have hrat : (U₀ - S) / (1 + U₀) = b₀ * (2 * S * (1 - S) / (1 + S ^ 2)) := by
    dsimp [U₀, b₀]
    field_simp
    ring
  have hnum : 2 * S * (1 - S) / (1 + S ^ 2) ≤ (5 / 12 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (29 * S - 12)]
  have hlast : (U₀ - S) / (1 + U₀) ≤ (5 / 12) * b := by
    rw [hrat]
    calc
      _ ≤ b₀ * (5 / 12) := mul_le_mul_of_nonneg_left hnum hb₀.le
      _ ≤ _ := by nlinarith
  have hfinal := (div_le_div_of_nonneg_right hr (show 0 ≤ 1 + U by positivity)).trans
    (hmono.trans hlast)
  exact (div_le_iff₀ (show 0 < 1 + U by positivity)).mp hfinal

private lemma ridge_excess_energy_bounds {lam U M : ℝ} (hl : 0 < lam) (hU : 0 ≤ U)
    (hU1 : U < 1) (hM : 1 ≤ M) {t : ℕ → ℝ} (ht : ∀ n, 0 ≤ t n)
    (hs : Summable t) (hz : t 0 = 0) (hE : P.energyAtReal lam U t = M ^ 2)
    (hge : ∀ k, k ≠ 0 → P.dd k ≤ t k)
    (hact : ∀ k, U * P.a k < t k → t k = P.d k) :
    let f := P.ridgeCoord lam U t
    let excess : ℕ → ℝ := fun k => t k - P.dd k
    let q : ℕ → ℝ := fun k => P.p k + t k + lam * (1 + U)
    let E := P.energyAtReal lam U t - f 0 ^ 2
    let cost : ℕ → ℝ := fun k => 2 * f k ^ 2 * lam / q k
    let gain : ℕ → ℝ := fun k => P.ridgeGrad lam U t k * excess k
    0 < E ∧ Summable cost ∧ Summable gain ∧
      (∑' k, cost k) * (1 + U) ≤ 3 * E ∧ (4 / 3) * E ≤ ∑' k, gain k := by
  dsimp only
  let f := P.ridgeCoord lam U t
  let x : ℕ → ℝ := fun k => t k - P.dd k
  let q : ℕ → ℝ := fun k => P.p k + t k + lam * (1 + U)
  let e : ℕ → ℝ := fun k => if k = 0 then 0 else f k ^ 2
  let cost : ℕ → ℝ := fun k => 2 * f k ^ 2 * lam / q k
  let gain : ℕ → ℝ := fun k => P.ridgeGrad lam U t k * x k
  have hq (k : ℕ) : 0 < q k := by dsimp [q]; positivity [P.p_pos k, ht k]
  have hqL (k : ℕ) : lam * (1 + U) ≤ q k := by dsimp [q]; linarith [P.p_pos k, ht k]
  have hf := P.summable_ridgeCoord_sq hl hU ht hs
  have he : Summable e := (tsum_one_point (g := e) (i := 0) hf
    (fun k hk => ite_eq_right hk)).1
  have hesum : ∑' k, e k = P.energyAtReal lam U t - f 0 ^ 2 := by
    rw [(tsum_one_point (g := e) (i := 0) hf (fun k hk => ite_eq_right hk)).2]
    simp [e, energyAtReal, f, sub_eq_add_neg]
  have hf0 : f 0 = -(P.p 0 / q 0) := by
    simp [f, q, ridgeCoord, d, P.u_zero, hz, neg_div]
  let a := P.p 0 / q 0
  have ha : 0 < a := div_pos (P.p_pos 0) (hq 0)
  have ha1 : a < 1 := by
    dsimp [a]
    rw [div_lt_one (hq 0)]
    dsimp [q]
    linarith [mul_pos hl (show 0 < 1 + U by positivity), ht 0]
  have hEpos : 0 < P.energyAtReal lam U t - f 0 ^ 2 := by
    rw [hE, hf0, neg_sq]
    nlinarith [mul_pos (sub_pos.mpr ha1) (show 0 < 1 + a by positivity),
      mul_nonneg (sub_nonneg.mpr hM) (show 0 ≤ M + 1 by linarith)]
  have hcost (k : ℕ) : 0 ≤ cost k ∧ cost k ≤ 2 * f k ^ 2 := by
    refine ⟨by dsimp [cost]; positivity [hq k], ?_⟩
    dsimp [cost]
    rw [div_le_iff₀ (hq k)]
    have h := (hqL k).trans' (show lam ≤ lam * (1 + U) by nlinarith [mul_nonneg hl.le hU])
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hcosts : Summable cost := Summable.of_nonneg_of_le (fun k => (hcost k).1)
    (fun k => (hcost k).2) (hf.mul_left 2)
  have hscaled : ∀ k, (1 + U) * cost k ≤
      2 * e k + (if k = 0 then 2 * a ^ 2 * (1 - a) else 0) := by
    intro k
    by_cases hk : k = 0
    · subst k
      simp only [e, ite_true, mul_zero, zero_add, cost, hf0, neg_sq]
      have hq0 : q 0 = P.p 0 + lam * (1 + U) := by simp [q, hz]
      have haeq : 1 - a = lam * (1 + U) / q 0 := by
        dsimp [a]
        field_simp [(hq 0).ne']
        linarith [hq0]
      rw [haeq]
      dsimp only [a]
      ring_nf
      exact le_rfl
    · simp only [e, hk, ite_false, add_zero, cost]
      rw [← mul_div_assoc, div_le_iff₀ (hq k)]
      calc
        _ = (2 * f k ^ 2) * (lam * (1 + U)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hqL k) (by positivity)
  have hcost' : (∑' k, cost k) * (1 + U) ≤ 3 * (P.energyAtReal lam U t - f 0 ^ 2) := by
    have haS := (hasSum_ite_eq 0 (2 * a ^ 2 * (1 - a))).summable
    have h := (hcosts.mul_left (1 + U)).tsum_le_tsum hscaled ((he.mul_left 2).add haS)
    rw [tsum_mul_left, (he.mul_left 2).tsum_add haS, tsum_mul_left, hesum, tsum_ite_eq] at h
    have haa : 2 * a ^ 2 * (1 - a) ≤ 1 - a ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg (1 - a)) (show 0 ≤ 2 * a + 1 by positivity)]
    have hbudget : 1 - a ^ 2 ≤ P.energyAtReal lam U t - f 0 ^ 2 := by
      rw [hE, hf0, neg_sq]
      nlinarith [mul_nonneg (sub_nonneg.mpr hM) (show 0 ≤ M + 1 by linarith)]
    linarith
  have hgain (k : ℕ) : (4 / 3 : ℝ) * e k ≤ gain k ∧ gain k ≤ 2 * e k := by
    by_cases hk : k = 0
    · subst k
      simp [gain, x, e, hz, dd]
    have hx : x k = t k - P.d k := by simp [x, dd, hk]
    have hf' : f k = x k / q k := by rw [hx]; rfl
    have hg : gain k = 2 * f k ^ 2 * (1 - f k) := by
      change (2 * f k * (1 - f k) / q k) * x k = _
      rw [hf']
      field_simp [(hq k).ne']
    have hf0 : 0 ≤ f k := by
      rw [hf']
      exact div_nonneg (sub_nonneg.mpr (hge k hk)) (hq k).le
    have hf13 : f k ≤ 1 / 3 := by
      by_cases h : U * P.a k < t k
      · simp [f, ridgeCoord, hact k h]
      · have htP : t k ≤ P.p k / 2 := by
          have haP : P.a k ≤ P.p k / 2 := by
            unfold Model.a
            nlinarith [mul_nonneg (P.p_pos k).le (P.u_pos k).le]
          exact (le_of_not_gt h).trans ((mul_le_of_le_one_left (P.a_nonneg k) hU1.le).trans haP)
        change (t k - P.d k) / q k ≤ 1 / 3
        rw [div_le_iff₀ (hq k)]
        dsimp [q]
        linarith [P.d_pos k, mul_nonneg hl.le (show 0 ≤ 1 + U by positivity)]
    simp only [e, hk, ite_false, hg]
    constructor <;> nlinarith [mul_nonneg (sq_nonneg (f k)) hf0,
      mul_nonneg (sq_nonneg (f k)) (sub_nonneg.mpr hf13)]
  have hgs : Summable gain := Summable.of_nonneg_of_le
    (fun k => (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3) (by
      dsimp [e]; split_ifs <;> positivity)).trans (hgain k).1)
    (fun k => (hgain k).2) (he.mul_left 2)
  refine ⟨hEpos, hcosts, hgs, hcost', ?_⟩
  have h := (he.mul_left (4 / 3 : ℝ)).tsum_le_tsum (fun k => (hgain k).1) hgs
  rwa [tsum_mul_left, hesum] at h

lemma relaxed_exclude_source {lam Tmax M U : ℝ} (hl : 0 < lam) (hM : 1 ≤ M)
    (hT : P.S ≤ Tmax) (hP : P.RidgeInfeasible lam M) {t : ℕ → ℝ}
    (hopt : P.IsOptimalRelaxed lam Tmax M t U)
    (hge : ∀ k, k ≠ 0 → P.d k ≤ t k)
    (hsource : mass t < U ∨ ∃ i, U * P.a i < t i ∧ t i = P.d i) : False := by
  obtain ⟨ht, hs, hz, hm, hcap, -⟩ := hopt.1
  have hU := P.relaxed_mass_pos hP hopt.1
  have hU1 := IsOptimalRelaxed.mass_lt_one P hl.le hM hT hopt
  have hact (k : ℕ) (h : U * P.a k < t k) : t k = P.d k := by
    have hk : k ≠ 0 := by rintro rfl; simp [P.a_zero, hz] at h
    exact le_antisymm (P.relaxed_active_le_d hl hP hopt h) (hge k hk)
  have heq := P.saturationRelaxed hl hP hopt
  rw [P.energyAt_eq_ofReal hl hU.le ht hs] at heq
  have hE := (ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg (fun k => sq_nonneg (P.ridgeCoord lam U t k))) (sq_nonneg M)).mp heq
  let f := P.ridgeCoord lam U t
  let x : ℕ → ℝ := fun k => t k - P.dd k
  let q : ℕ → ℝ := fun k => P.p k + t k + lam * (1 + U)
  let c : ℕ → ℝ := fun k => 2 * f k ^ 2 * lam / q k
  let g : ℕ → ℝ := fun k => P.ridgeGrad lam U t k * x k
  let E := P.energyAtReal lam U t - f 0 ^ 2
  obtain ⟨hEpos, hcs, hgs, hC, hG⟩ :
      0 < E ∧ Summable c ∧ Summable g ∧
        (∑' k, c k) * (1 + U) ≤ 3 * E ∧ (4 / 3) * E ≤ ∑' k, g k :=
    P.ridge_excess_energy_bounds hl hU.le hU1 hM ht hs hz hE
      (fun k hk => by simpa [dd, hk] using hge k hk) hact
  let r := ∑' k, x k
  let α := P.DAt U t
  let b := P.piMinus - α
  let C := ∑' k, c k
  let G := ∑' k, g k
  have hx : Summable x := hs.sub P.dd_summable
  have hx0 : x 0 = 0 := by simp [x, dd, hz]
  have hxnon (k : ℕ) : 0 ≤ x k := by
    by_cases hk : k = 0
    · simp [hk, hx0]
    · simpa [x, dd, hk] using sub_nonneg.mpr (hge k hk)
  have hr : r = mass t - P.S := hs.tsum_sub P.dd_summable
  have hr0 : 0 ≤ r := tsum_nonneg hxnon
  have halpha : α ≤ P.S / (1 + P.S) := by
    have h := hopt.2 P.dd P.S
      (P.feasibleRelaxed_of_feasibleR (P.feasible_to_ridge hl.le (P.dd_feasible hM hT)))
    change P.DAt U t ≤ P.DAt (mass P.dd) P.dd at h
    rw [P.DAt_mass P.dd_nonneg P.dd_summable] at h
    exact h.trans P.D_dd_le
  have hb : 0 < b := sub_pos.mpr
    (halpha.trans_lt (P.S_div_lt_half_piMinus.trans (half_lt_self P.piMinus_pos)))
  have hb1 : b ≤ 1 := by
    have hπ : P.piMinus ≤ 1 := by rw [← sub_nonneg, ← P.sum_a]; exact tsum_nonneg P.a_nonneg
    have hα : 0 ≤ α := (by positivity [P.piMinus_pos] : 0 ≤ U * P.piMinus / (1 + U)).trans
      (P.DAt_ge_mass_prior U hU.le)
    dsimp [b]
    linarith
  have hC0 : 0 ≤ C := tsum_nonneg (fun k => by dsimp [c, q]; positivity [P.p_pos k, ht k])
  have hrB : r ≤ (5 / 12) * b * (1 + U) :=
    P.mass_excess_bound hU.le (hr.trans_le (sub_le_sub_right hm _)) halpha
      (P.DAt_ge_mass_prior U hU.le)
  have hCG : C * (r / b) < G := by
    have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hb).mpr (by
      calc r ≤ (5 / 12) * b * (1 + U) := hrB
           _ = (5 / 12) * (1 + U) * b := by ring)) hC0
    change C * (1 + U) ≤ 3 * E at hC
    change (4 / 3) * E ≤ G at hG
    nlinarith
  have hrdiv : r ≤ r / b := by
    apply (le_div_iff₀ hb).mpr
    exact mul_le_of_le_one_right hr0 hb1
  obtain ⟨R, hR, hRcost⟩ : ∃ R, r / b < R ∧ C * R < G := by
    by_cases hzero : C = 0
    · refine ⟨r / b + 1, by linarith, ?_⟩
      rw [hzero, zero_mul]
      simpa [hzero] using hCG
    · have hpos := lt_of_le_of_ne hC0 (Ne.symm hzero)
      have hbound : r / b < G / C := (lt_div_iff₀ hpos).mpr (by simpa [mul_comm] using hCG)
      obtain ⟨R, hR, hRc⟩ := exists_between hbound
      exact ⟨R, hR, by simpa [mul_comm] using (lt_div_iff₀ hpos).mp hRc⟩
  have hRr : r < R := hrdiv.trans_lt hR
  have hR0 : 0 < R := hr0.trans_lt hRr
  have hRb : r < b * R := by linarith [(div_lt_iff₀ hb).mp hR]
  -- If there is no escaped mass, use a strictly active coordinate at exact cancellation.
  let source : Option ℕ := if h : mass t < U then none
    else some (Classical.choose (hsource.resolve_left h))
  let s : ℕ → ℝ := fun k => if source = some k then R - r else 0
  have hsupp : source = none ∧ mass t < U ∨
      ∃ i, source = some i ∧ U * P.a i < t i ∧ t i = P.d i := by
    by_cases h : mass t < U
    · exact Or.inl ⟨by simp [source, h], h⟩
    · exact Or.inr ⟨_, by simp [source, h], Classical.choose_spec (hsource.resolve_left h)⟩
  have hs0 : s 0 = 0 := by
    rcases hsupp with ⟨h, -⟩ | ⟨i, hi, hia, -⟩
    · simp [s, h]
    · have hi0 : i ≠ 0 := by rintro rfl; simp [P.a_zero, hz] at hia
      simp [s, hi, hi0]
  have hss : Summable s := by
    rcases hsupp with ⟨h, -⟩ | ⟨i, hi, -, -⟩
    · simp [s, h]
    · have h : s = fun k => if k = i then R - r else 0 := by
        funext k
        simp [s, hi, eq_comm]
      rw [h]
      exact (hasSum_ite_eq i (R - r)).summable
  have hgrad (k : ℕ) : P.ridgeGrad lam U t k * s k = 0 := by
    by_cases hk : source = some k
    · have hkd : t k = P.d k := by
        rcases hsupp with ⟨h, -⟩ | ⟨i, hi, -, hd⟩
        · simp [h] at hk
        · have hki : i = k := Option.some.inj (hi.symm.trans hk)
          exact hki ▸ hd
      rw [(P.ridgeGrad_sign hl hU.le ht k).2.2.mpr hkd, zero_mul]
    · simp [s, hk]
  let v : ℕ → ℝ := fun k => -x k - s k
  have hv : Summable v := hx.neg.sub hss
  have hslope (k : ℕ) : P.ridgeSlope lam U t v (-R) k = R * c k - g k := by
    have hh := hgrad k
    simp only [ridgeGrad] at hh
    dsimp [ridgeSlope, v, g, c, ridgeGrad, f, q]
    rw [← sub_eq_zero]
    convert congrArg Neg.neg hh using 1 <;> ring
  have hneg : (∑' k, P.ridgeSlope lam U t v (-R) k) < 0 := by
    simp_rw [hslope]
    rw [(hcs.mul_left R).tsum_sub hgs, tsum_mul_left]
    change R * C - G < 0
    linarith
  have hex : ∀ᶠ e : ℝ in 𝓝[>] 0,
      0 < e ∧ e < 1 ∧ 0 ≤ U - e * R ∧
      ((source = none → e * (R - r) < U - mass t) ∧
        ∀ i, source = some i → U * P.a i < t i - e * (R - r)) := by
    have hsmall : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e < 1 ∧ 0 ≤ U - e * R := by
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
        nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)),
        nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hU hR0))] with e he h1 h2
      exact ⟨he, h1, sub_nonneg.mpr ((lt_div_iff₀ hR0).mp h2).le⟩
    rcases hsupp with ⟨h, hm⟩ | ⟨i, hi, hia, -⟩
    · filter_upwards [hsmall, nhdsWithin_le_nhds
        (Iio_mem_nhds (div_pos (sub_pos.mpr hm) (sub_pos.mpr hRr)))] with e he hδ
      exact ⟨he.1, he.2.1, he.2.2, fun _ => (lt_div_iff₀ (sub_pos.mpr hRr)).mp hδ,
        fun i hi => by simp [h] at hi⟩
    · filter_upwards [hsmall, nhdsWithin_le_nhds
        (Iio_mem_nhds (div_pos (sub_pos.mpr hia) (sub_pos.mpr hRr)))] with e he hδ
      have hh := (lt_div_iff₀ (sub_pos.mpr hRr)).mp hδ
      refine ⟨he.1, he.2.1, he.2.2, fun h => by simp [hi] at h, fun j hj => ?_⟩
      have hij : i = j := Option.some.inj (hi.symm.trans hj)
      subst j
      linarith
  have hpath : ∀ᶠ e : ℝ in 𝓝[>] 0,
      (∀ k, 0 ≤ t k + e * v k) ∧ t 0 + e * v 0 = 0 ∧
      mass (fun k => t k + e * v k) ≤ U + e * (-R) ∧ U + e * (-R) ≤ Tmax ∧
      P.DAt (U + e * (-R)) (fun k => t k + e * v k) ≤ P.DAt U t := by
    filter_upwards [hex] with e he
    obtain ⟨he0, he1, hU', hecase⟩ := he
    let u : ℕ → ℝ := fun k => t k + e * v k
    let W := U - e * R
    have heqW : U + e * (-R) = W := by dsimp [W]; ring
    have hW : W ≤ U := sub_le_self _ (mul_nonneg he0.le hR0.le)
    have hxe (k : ℕ) : 0 ≤ t k - e * x k := by
      dsimp [x]
      have h := mul_nonneg (sub_nonneg.mpr he1.le) (ht k)
      nlinarith [mul_nonneg he0.le (P.dd_nonneg k)]
    have hu : ∀ k, 0 ≤ u k := by
      intro k
      by_cases hk : source = some k
      · have hka : U * P.a k < t k := by
          rcases hsupp with ⟨h, -⟩ | ⟨i, hi, ha, -⟩
          · simp [h] at hk
          · exact Option.some.inj (hi.symm.trans hk) ▸ ha
        have hk0 : k ≠ 0 := by rintro rfl; simp [P.a_zero, hz] at hka
        have hxk : x k = 0 := by simp [x, dd, hk0, hact k hka]
        have he' := hecase.2 k hk
        have hpos := (mul_nonneg hU.le (P.a_nonneg k)).trans he'.le
        change 0 ≤ t k + e * v k
        simp only [v, hxk, neg_zero, zero_sub, s, hk, ite_true]
        linarith
      · simpa [u, v, s, hk, sub_eq_add_neg] using hxe k
    have hus := hs.add (hv.mul_left e)
    have hmass : mass u ≤ W := by
      have hh : mass u = mass t - e * (r + ∑' k, s k) := by
        unfold u mass
        rw [hs.tsum_add (hv.mul_left e), tsum_mul_left, hx.neg.tsum_sub hss, tsum_neg]
        change mass t + e * (-r - ∑' k, s k) = mass t - e * (r + ∑' k, s k)
        ring
      rw [hh]
      rcases hsupp with ⟨h, -⟩ | ⟨i, hi, -, -⟩
      · have hδ := hecase.1 h
        simp only [s, h, reduceCtorEq, ite_false, tsum_zero, add_zero]
        dsimp [W]
        nlinarith
      · have hh : (∑' k, s k) = R - r := by
          simp only [s, hi, Option.some.injEq, tsum_ite_eq']
        rw [hh]
        dsimp [W]
        linarith [show e * (r + (R - r)) = e * R by ring]
    have hdiff (k : ℕ) :
        max (W * P.a k - u k) 0 ≤ max (U * P.a k - t k) 0 + e * x k := by
      by_cases hk : source = some k
      · have hka : U * P.a k < t k := by
          rcases hsupp with ⟨h, -⟩ | ⟨i, hi, ha, -⟩
          · simp [h] at hk
          · exact Option.some.inj (hi.symm.trans hk) ▸ ha
        have hk0 : k ≠ 0 := by rintro rfl; simp [P.a_zero, hz] at hka
        have hxk : x k = 0 := by simp [x, dd, hk0, hact k hka]
        have he' := hecase.2 k hk
        rw [show u k = t k - e * (R - r) by simp only [u, v, s, hk, hxk, ite_true]; ring]
        rw [max_eq_right (by linarith [mul_le_mul_of_nonneg_right hW (P.a_nonneg k)])]
        exact add_nonneg (le_max_right _ _) (mul_nonneg he0.le (hxnon k))
      · rw [show u k = t k - e * x k by simp [u, v, s, hk, sub_eq_add_neg]]
        refine (max_le_max_right _ ?_).trans (max_add_le_max_add (mul_nonneg he0.le (hxnon k)))
        linarith [mul_le_mul_of_nonneg_right hW (P.a_nonneg k)]
    have hsum {z : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hn : ∀ k, 0 ≤ z k) :
        Summable (fun k => max (B * P.a k - z k) 0) :=
      Summable.of_nonneg_of_le (fun k => le_max_right _ _)
        (fun k => max_le (sub_le_self _ (hn k)) (mul_nonneg hB (P.a_nonneg k)))
        (P.a_summable.mul_left B)
    have hL := (hsum hU' hu).tsum_le_tsum hdiff ((hsum hU.le ht).add (hx.mul_left e))
    rw [(hsum hU.le ht).tsum_add (hx.mul_left e), tsum_mul_left] at hL
    have hB : U * P.piMinus + (∑' k, max (U * P.a k - t k) 0) = α * (1 + U) := by
      dsimp [α, DAt]
      rw [div_mul_cancel₀ _ (by linarith : 1 + U ≠ 0)]
    have hobj : P.DAt W u ≤ α := by
      unfold DAt
      apply (div_le_iff₀ (by linarith : 0 < 1 + W)).mpr
      have hh := mul_nonneg he0.le (sub_nonneg.mpr hRb.le)
      dsimp [b, W] at hh ⊢
      nlinarith
    rw [heqW]
    exact ⟨hu, by simp [v, hx0, hs0, hz], hmass, hW.trans hcap, hobj⟩
  exact (not_lt_of_ge (P.relaxed_slope_nonneg hl hP hopt hv hpath)) hneg

end Picard.H0.Model
