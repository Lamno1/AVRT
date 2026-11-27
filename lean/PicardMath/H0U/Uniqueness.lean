import PicardMath.H0.Threshold

/-! Uniqueness and full-sequence continuity for the diagonal coordinate program. -/

open scoped BigOperators ENNReal
open Filter Topology
noncomputable section

namespace Picard.H0.Model
variable (P : Model)

/-- The class prior in terms of the anchor and the exact-cancellation mass. -/
lemma piMinus_eq : P.piMinus = (1 + P.p 0 + P.S) / 2 := by
  have hterm (k : ℕ) : P.b k = (P.p k + P.dd k + (if k = 0 then P.p 0 else 0)) / 2 := by
    by_cases hk : k = 0
    · subst k
      simp only [b, dd, P.u_zero, ite_true]
      ring
    · simp only [b, dd, d, hk, ite_false]
      ring
  have hs : Summable (fun k : ℕ => if k = 0 then P.p 0 else 0) := (hasSum_ite_eq 0 (P.p 0)).summable
  unfold piMinus
  simp_rw [hterm]
  rw [tsum_div_const, (P.p_sum.summable.add P.dd_summable).tsum_add hs,
    P.p_sum.summable.tsum_add P.dd_summable, P.p_sum.tsum_eq, tsum_ite_eq]
  change (1 + P.S + P.p 0) / 2 = _
  ring

lemma D_dd_le : P.D P.dd ≤ P.S / (1 + P.S) :=
  div_le_div_of_nonneg_right (P.H_le_mass P.dd_nonneg P.dd_summable)
    (by change 0 <= 1 + P.S; linarith [P.S_pos])

lemma S_div_lt_half_piMinus : P.S / (1 + P.S) < P.piMinus / 2 := by
  have h : P.S / (1 + P.S) ≤ (1 + P.S) / 4 := by
    rw [div_le_iff₀ (by linarith [P.S_pos])]
    nlinarith [sq_nonneg (1 - P.S)]
  rw [P.piMinus_eq]
  linarith [P.p_pos 0]

lemma opt_mass_lt_one {Tmax M : ℝ} (hM : 1 ≤ M) (hT : P.S ≤ Tmax)
    {t : ℕ → ℝ} (ht : P.IsOptimal Tmax M t) : mass t < 1 := by
  by_contra! hm
  have hlo : P.piMinus / 2 ≤ P.D t := by
    rw [D, le_div_iff₀ (by linarith)]
    have h := P.H_ge ht.1.1 ht.1.2.1
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) P.piMinus_pos.le]
  exact (not_lt_of_ge hlo)
    ((ht.2 _ (P.dd_feasible hM hT)).trans (P.D_dd_le) |>.trans_lt P.S_div_lt_half_piMinus)

lemma opt_lt_tbar {Tmax M : ℝ} (hM : 1 < M) (hT : P.S ≤ Tmax)
    {t : ℕ → ℝ} (ht : P.IsOptimal Tmax M t) {k : ℕ} (hk : k ≠ 0) :
    t k < (P.p k + 3 * P.d k) / 2 := by
  by_cases ha : mass t * P.a k < t k
  · have hd := P.opt_active_le_d hM hT ht (by omega : 1 ≤ k) ha
    linarith [P.p_pos k, P.d_pos k]
  · have hm := mul_lt_mul_of_pos_right (P.opt_mass_lt_one hM.le hT ht) (P.a_pos hk)
    have hab : P.a k ≤ P.p k / 2 := by
      unfold a
      nlinarith [mul_pos (P.p_pos k) (P.u_pos k)]
    simp only [not_lt] at ha
    linarith [P.d_pos k]

/-- Strict midpoint inequality on the interval where the coordinate energy is convex. -/
lemma hfun_mid_lt (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxb : x ≤ (P.p k + 3 * P.d k) / 2) (hyb : y ≤ (P.p k + 3 * P.d k) / 2)
    (hne : x ≠ y) :
    P.hfun k ((x + y) / 2) < (P.hfun k x + P.hfun k y) / 2 := by
  let a := P.p k + x
  let b := P.p k + y
  let c := P.p k + P.d k
  let m := (a + b) / 2
  let z := (a - b) / 2
  have ha : 0 < a := by dsimp [a]; linarith [P.p_pos k]
  have hb : 0 < b := by dsimp [b]; linarith [P.p_pos k]
  have hc : 0 < c := by dsimp [c]; linarith [P.p_pos k, P.d_pos k]
  have hm : 0 < m := by dsimp [m]; linarith
  have hz : z ≠ 0 := by
    intro he
    apply hne
    dsimp [z, a, b] at he
    linarith
  have hbound : 0 ≤ 3 * c - 2 * m := by dsimp [c, m, a, b]; linarith
  have hprod : m ^ 2 - z ^ 2 = a * b := by dsimp [m, z]; ring
  have hgap :
      ((a - c) / a) ^ 2 / 2 + ((b - c) / b) ^ 2 / 2 - ((m - c) / m) ^ 2 =
      c * z ^ 2 * ((m ^ 2 - z ^ 2) * (3 * c - 2 * m) + 2 * c * z ^ 2) /
        (a ^ 2 * b ^ 2 * m ^ 2) := by
    field_simp [ha.ne', hb.ne', hm.ne']
    dsimp [m, z]
    ring
  have hpositive : 0 < ((a - c) / a) ^ 2 / 2 + ((b - c) / b) ^ 2 / 2 -
      ((m - c) / m) ^ 2 := by
    rw [hgap, hprod]
    exact div_pos
      (mul_pos (mul_pos hc (sq_pos_of_ne_zero hz))
        (add_pos_of_nonneg_of_pos (mul_nonneg (mul_pos ha hb).le hbound) (by positivity)))
      (by positivity)
  have hax : a - c = x - P.d k := by dsimp [a, c]; ring
  have hby : b - c = y - P.d k := by dsimp [b, c]; ring
  have hmx : m - c = (x + y) / 2 - P.d k := by dsimp [m, a, b, c]; ring
  have hmd : m = P.p k + (x + y) / 2 := by dsimp [m, a, b]; ring
  rw [hax, hby, hmx, hmd] at hpositive
  unfold hfun
  linarith

lemma hfun_mid_le (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxb : x ≤ (P.p k + 3 * P.d k) / 2) (hyb : y ≤ (P.p k + 3 * P.d k) / 2) :
    P.hfun k ((x + y) / 2) ≤ (P.hfun k x + P.hfun k y) / 2 := by
  by_cases h : x = y
  · subst y
    rw [show (x + x) / 2 = x by ring]
    linarith
  · exact (P.hfun_mid_lt k hx hy hxb hyb h).le

private lemma mass_mid {t v : ℕ → ℝ} (ht : Summable t) (hv : Summable v) :
    mass (fun k => (t k + v k) / 2) = (mass t + mass v) / 2 := by
  unfold mass
  rw [tsum_div_const, ht.tsum_add hv]

lemma H_mid_le {t v : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hv : ∀ k, 0 ≤ v k)
    (hts : Summable t) (hvs : Summable v) :
    P.H (fun k => (t k + v k) / 2) ≤ (P.H t + P.H v) / 2 := by
  have hsm := (hts.add hvs).div_const (2 : ℝ)
  have htm := P.pos_summable ht hts
  have hvm := P.pos_summable hv hvs
  have hmid := P.pos_summable (fun k => by linarith [ht k, hv k]) hsm
  unfold H
  rw [← htm.tsum_add hvm, ← tsum_div_const]
  refine hmid.tsum_le_tsum (fun k => ?_) ((htm.add hvm).div_const 2)
  rw [mass_mid hts hvs]
  apply max_le
  · linarith [le_max_left (t k - mass t * P.a k) 0,
      le_max_left (v k - mass v * P.a k) 0]
  · linarith [le_max_right (t k - mass t * P.a k) 0,
      le_max_right (v k - mass v * P.a k) 0]

/-- Finite ENNReal energy gives summable real coordinate energies. -/
lemma summable_hfun_of_energy_ne_top {t : ℕ → ℝ} (ht : P.energy t ≠ ⊤) :
    Summable (fun k => P.hfun k (t k)) :=
  (P.energy_real (lt_top_iff_ne_top.mpr ht)).1

lemma energy_mid_lt {Tmax M : ℝ} {t v : ℕ → ℝ} (ht : P.Feasible Tmax M t)
    (hv : P.Feasible Tmax M v)
    (htb : ∀ k, k ≠ 0 → t k ≤ (P.p k + 3 * P.d k) / 2)
    (hvb : ∀ k, k ≠ 0 → v k ≤ (P.p k + 3 * P.d k) / 2) (hne : t ≠ v) :
    P.energy (fun k => (t k + v k) / 2) < ENNReal.ofReal (M ^ 2) := by
  have hst := P.summable_hfun_of_energy_ne_top
    (ht.2.2.2.2.2.trans_lt ENNReal.ofReal_lt_top).ne
  have hsv := P.summable_hfun_of_energy_ne_top
    (hv.2.2.2.2.2.trans_lt ENNReal.ofReal_lt_top).ne
  have hle (k : ℕ) :
      P.hfun k ((t k + v k) / 2) ≤ (P.hfun k (t k) + P.hfun k (v k)) / 2 := by
    by_cases hk : k = 0
    · subst k
      simp only [ht.2.2.1, hv.2.2.1, add_zero, zero_div]
      linarith
    · exact P.hfun_mid_le k (ht.1 k) (hv.1 k) (htb k hk) (hvb k hk)
  obtain ⟨k, hk⟩ : ∃ k, t k ≠ v k := by
    by_contra! h
    exact hne (funext h)
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hk (ht.2.2.1.trans hv.2.2.1.symm)
  have hstrict := P.hfun_mid_lt k (ht.1 k) (hv.1 k) (htb k hk0) (hvb k hk0) hk
  have hsavg := (hst.add hsv).div_const (2 : ℝ)
  have hn (j : ℕ) : 0 ≤ P.hfun j ((t j + v j) / 2) := P.hfun_nonneg j _
  have hsum := Summable.tsum_lt_tsum_of_nonneg hn hle hstrict hsavg
  rw [tsum_div_const, hst.tsum_add hsv] at hsum
  have hEt := ht.2.2.2.2.2
  have hEv := hv.2.2.2.2.2
  rw [P.energy_eq_ofReal hst, ENNReal.ofReal_le_ofReal_iff (sq_nonneg M)] at hEt
  rw [P.energy_eq_ofReal hsv, ENNReal.ofReal_le_ofReal_iff (sq_nonneg M)] at hEv
  rw [P.energy_eq_ofReal (Summable.of_nonneg_of_le hn hle hsavg)]
  have hnSum : 0 <= (∑' j, P.hfun j ((t j + v j) / 2)) := tsum_nonneg hn
  exact ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨by linarith, by linarith⟩

/-- At most one optimizer, including the endpoint budget and budgets with no optimizer. -/
theorem optimal_unique {Tmax M : ℝ} (hM : 1 ≤ M) (hT : P.S ≤ Tmax)
    {t t' : ℕ → ℝ} (ht : P.IsOptimal Tmax M t) (ht' : P.IsOptimal Tmax M t') :
    t = t' := by
  rcases hM.lt_or_eq with hM | rfl
  · by_contra hne
    let s : ℕ → ℝ := fun k => (t k + t' k) / 2
    have hms : mass s = (mass t + mass t') / 2 := mass_mid ht.1.2.1 ht'.1.2.1
    have htpos := ht.1.2.2.2.1
    have ht'pos := ht'.1.2.2.2.1
    have hspos : 0 < mass s := by rw [hms]; linarith
    have hE : P.energy s < ENNReal.ofReal (M ^ 2) :=
      P.energy_mid_lt ht.1 ht'.1 (fun k hk => (P.opt_lt_tbar hM hT ht hk).le)
        (fun k hk => (P.opt_lt_tbar hM hT ht' hk).le) hne
    have hs : P.Feasible Tmax M s := ⟨fun k => by dsimp [s]; linarith [ht.1.1 k, ht'.1.1 k],
      (ht.1.2.1.add ht'.1.2.1).div_const 2, by simp [s, ht.1.2.2.1, ht'.1.2.2.1],
      hspos, by rw [hms]; linarith [ht.1.2.2.2.2.1, ht'.1.2.2.2.2.1], hE.le⟩
    have hval := le_antisymm (ht.2 _ ht'.1) (ht'.2 _ ht.1)
    have hHt : P.H t = P.D t * (1 + mass t) :=
      (div_eq_iff (by linarith : 1 + mass t ≠ 0)).mp rfl
    have hHt' : P.H t' = P.D t * (1 + mass t') := by
      rw [hval]
      exact (div_eq_iff (by linarith : 1 + mass t' ≠ 0)).mp rfl
    have hH : P.H s ≤ (P.H t + P.H t') / 2 :=
      P.H_mid_le ht.1.1 ht'.1.1 ht.1.2.1 ht'.1.2.1
    have hD : P.D s ≤ P.D t := by
      rw [D, div_le_iff₀ (by linarith), hms]
      rw [hHt, hHt'] at hH
      linarith
    exact hE.ne (P.saturation ⟨hs, fun v hv => hD.trans (ht.2 v hv)⟩)
  · have hone {v : ℕ → ℝ} (hv : P.Feasible Tmax 1 v) : v = P.dd := by
      apply P.energy_le_one_eq_dd hv.1 hv.2.2.1
      simpa using hv.2.2.2.2.2
    exact (hone ht.1).trans (hone ht'.1).symm

/-- Every optimizer sequence along budgets converging in the domain converges in ℓ¹. -/
theorem optimizer_tendsto_l1 {Tmax M : ℝ} (hT : P.S ≤ Tmax) (hM : M ∈ P.Dom)
    {Ms : ℕ → ℝ} (hMs : Tendsto Ms atTop (nhds M)) (hMsD : ∀ k, Ms k ∈ P.Dom)
    {t : ℕ → ℕ → ℝ} (ht : ∀ k, P.IsOptimal Tmax (Ms k) (t k))
    {ts : ℕ → ℝ} (hts : P.IsOptimal Tmax M ts) :
    Tendsto (fun k => ∑' n, |t k n - ts n|) atTop (nhds 0) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨v, ms, -, hv, hconv⟩ := P.optimizer_subseq_l1 hT hM (hMs.comp hns)
    (fun k => hMsD (ns k)) (fun k => ht (ns k))
  rw [P.optimal_unique hM.1 hT hv hts] at hconv
  exact ⟨ms, hconv⟩

end Picard.H0.Model
