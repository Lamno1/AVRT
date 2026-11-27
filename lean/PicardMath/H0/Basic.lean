import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

/-! General diagonal data for DICHOTOMY_A_20261113, independent of the
geometric/square-root baseline in `Picard.Basic`. Index k is paper mode k+1.
No convergence of u to zero is assumed. -/
open scoped BigOperators ENNReal
noncomputable section
namespace Picard.H0
/-- Same infinite-sum definition as Picard.mass, independent of the baseline. -/
def mass (t : ℕ → ℝ) : ℝ := ∑' k, t k
lemma mass_nonneg {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) : 0 ≤ mass t := tsum_nonneg ht


structure Model where
  p : ℕ → ℝ
  u : ℕ → ℝ
  p_pos : ∀ k, 0 < p k
  p_sum : HasSum p 1
  u_zero : u 0 = 1
  u_pos : ∀ k, 0 < u k
  u_lt : ∀ k, k ≠ 0 → u k < 1

/-- The additional spectral assumptions of (H₀); the elementary results below
hold already for `Model`. M>1 and the mass cap are hypotheses of theorems. -/
structure Spectral (P : Model) : Prop where
  uniform_bound : ∃ umax : ℝ, umax < 1 ∧ ∀ k, k ≠ 0 → P.u k ≤ umax
  divergent : ¬ Summable (fun k => P.u (k+1) ^ 2)

namespace Model
variable (P : Model)
def a (k : ℕ) : ℝ := P.p k * (1 - P.u k) / 2
def b (k : ℕ) : ℝ := P.p k * (1 + P.u k) / 2
def d (k : ℕ) : ℝ := P.p k * P.u k
def dd (k : ℕ) : ℝ := if k = 0 then 0 else P.d k
def S : ℝ := mass P.dd
def piMinus : ℝ := ∑' k, P.b k
def hfun (k : ℕ) (x : ℝ) : ℝ := ((x - P.d k) / (P.p k + x)) ^ 2
def energy (t : ℕ → ℝ) : ℝ≥0∞ := ∑' k, ENNReal.ofReal (P.hfun k (t k))
def H (t : ℕ → ℝ) : ℝ := ∑' k, max (t k - mass t * P.a k) 0
def L (t : ℕ → ℝ) : ℝ := ∑' k, max (mass t * P.a k - t k) 0
def D (t : ℕ → ℝ) : ℝ := P.H t / (1 + mass t)
def dTV (t : ℕ → ℝ) : ℝ := (1/2) * ∑' k,
  (|P.a k - (P.a k + t k)/(1 + mass t)| +
   |P.b k - P.b k/(1 + mass t)|)
def Feasible (Tmax M : ℝ) (t : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ t k) ∧ Summable t ∧ t 0 = 0 ∧ 0 < mass t ∧ mass t ≤ Tmax ∧
  P.energy t ≤ ENNReal.ofReal (M^2)
def IsOptimal (Tmax M : ℝ) (t : ℕ → ℝ) : Prop :=
  P.Feasible Tmax M t ∧ ∀ s, P.Feasible Tmax M s → P.D t ≤ P.D s
def alphaMix (Tmax M : ℝ) : ℝ := sInf (P.dTV '' {t | P.Feasible Tmax M t})
def ratio (k : ℕ) : ℝ := P.d k / P.a k
def rho : ℝ := sInf (Set.range (fun k => P.ratio (k+1)))

lemma u_le_one (k : ℕ) : P.u k ≤ 1 := by
  by_cases h : k = 0
  · simp [h, P.u_zero]
  · exact (P.u_lt k h).le
lemma a_nonneg (k : ℕ) : 0 ≤ P.a k := by
  unfold a; exact div_nonneg (mul_nonneg (P.p_pos k).le (by linarith [P.u_le_one k])) (by norm_num)
lemma a_pos {k : ℕ} (hk : k ≠ 0) : 0 < P.a k := by
  unfold a; exact div_pos (mul_pos (P.p_pos k) (by linarith [P.u_lt k hk])) (by norm_num)
lemma a_zero : P.a 0 = 0 := by simp [a, P.u_zero]
lemma d_pos (k : ℕ) : 0 < P.d k := mul_pos (P.p_pos k) (P.u_pos k)
lemma b_nonneg (k : ℕ) : 0 ≤ P.b k := by unfold b; have := P.p_pos k; have := P.u_pos k; positivity
lemma a_add_b (k : ℕ) : P.a k + P.b k = P.p k := by unfold a b; ring
lemma a_summable : Summable P.a :=
  Summable.of_nonneg_of_le P.a_nonneg
    (fun k => by linarith [P.a_add_b k, P.b_nonneg k]) P.p_sum.summable
lemma b_summable : Summable P.b :=
  Summable.of_nonneg_of_le P.b_nonneg
    (fun k => by linarith [P.a_add_b k, P.a_nonneg k]) P.p_sum.summable
lemma sum_a : (∑' k, P.a k) = 1 - P.piMinus := by
  have h := P.a_summable.tsum_add P.b_summable
  simp_rw [P.a_add_b] at h
  rw [P.p_sum.tsum_eq] at h
  unfold piMinus; linarith
lemma piMinus_pos : 0 < P.piMinus := by
  have h := P.b_summable.le_tsum 0 (fun k _ => P.b_nonneg k)
  have hb : P.b 0 = P.p 0 := by simp only [b, P.u_zero]; ring
  change P.b 0 ≤ P.piMinus at h
  rw [hb] at h; linarith [P.p_pos 0]
lemma piMinus_gt_half : 1/2 < P.piMinus := by
  -- Strictness is supplied by mode zero.
  have hs := (P.b_summable.sub (P.p_sum.summable.div_const 2)).le_tsum 0
    (fun k _ => by unfold b; nlinarith [mul_pos (P.p_pos k) (P.u_pos k)])
  rw [P.b_summable.tsum_sub (P.p_sum.summable.div_const 2), tsum_div_const,
    P.p_sum.tsum_eq] at hs
  have hb : P.b 0 = P.p 0 := by simp only [b, P.u_zero]; ring
  unfold piMinus; rw [hb] at hs; linarith [P.p_pos 0]
lemma dd_nonneg (k : ℕ) : 0 ≤ P.dd k := by
  unfold dd; split_ifs <;> first | exact le_rfl | exact (P.d_pos k).le
lemma dd_summable : Summable P.dd :=
  Summable.of_nonneg_of_le P.dd_nonneg (fun k => by
    unfold dd; split_ifs
    · exact (P.p_pos k).le
    · unfold d; nlinarith [P.u_le_one k, P.p_pos k]) P.p_sum.summable
lemma S_pos : 0 < P.S := by
  have h := P.dd_summable.le_tsum 1 (fun k _ => P.dd_nonneg k)
  have hd : P.dd 1 = P.d 1 := by simp [dd]
  change P.dd 1 ≤ P.S at h
  rw [hd] at h; linarith [P.d_pos 1]
lemma S_lt_one : P.S < 1 := by
  have h := (P.p_sum.summable.sub P.dd_summable).le_tsum 0 (fun k _ => by
    unfold dd; split_ifs
    · simpa using (P.p_pos k).le
    · unfold d; nlinarith [P.u_le_one k, P.p_pos k])
  rw [P.p_sum.summable.tsum_sub P.dd_summable, P.p_sum.tsum_eq] at h
  change P.p 0 - P.dd 0 ≤ 1 - mass P.dd at h
  have hz : P.dd 0 = 0 := by simp [dd]
  rw [hz] at h
  change mass P.dd < 1
  linarith [P.p_pos 0]
lemma pos_summable {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hs : Summable t) :
    Summable (fun k => max (t k - mass t * P.a k) 0) :=
  Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
    (fun k => max_le (by nlinarith [mass_nonneg ht, P.a_nonneg k]) (ht k)) hs
lemma neg_summable {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) :
    Summable (fun k => max (mass t * P.a k - t k) 0) :=
  Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
    (fun k => max_le (by linarith [ht k]) (mul_nonneg (mass_nonneg ht) (P.a_nonneg k)))
    (P.a_summable.mul_left (mass t))

/-- The identity is for actual convergent infinite sums, not truncated proxies. -/
theorem H_eq_mass_piMinus_add_L {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hs : Summable t) :
    P.H t = mass t * P.piMinus + P.L t := by
  have h := (P.pos_summable ht hs).tsum_sub (P.neg_summable ht)
  have he : ∀ x : ℝ, max x 0 - max (-x) 0 = x := by
    intro x; rcases le_total x 0 with hx | hx
    · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
    · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
  have hz : ∀ k, max (t k - mass t * P.a k) 0 - max (mass t * P.a k - t k) 0 =
      t k - mass t * P.a k := fun k => by
    simpa only [neg_sub] using he (t k - mass t * P.a k)
  simp_rw [hz] at h
  rw [hs.tsum_sub (P.a_summable.mul_left (mass t)), tsum_mul_left, P.sum_a] at h
  change mass t - mass t * (1 - P.piMinus) = P.H t - P.L t at h
  linarith
lemma H_ge {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hs : Summable t) :
    mass t * P.piMinus ≤ P.H t := by
  rw [P.H_eq_mass_piMinus_add_L ht hs]
  have : 0 ≤ P.L t := tsum_nonneg (fun _ => le_max_right _ _)
  linarith
lemma H_pos {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hs : Summable t) (hT : 0 < mass t) :
    0 < P.H t := lt_of_lt_of_le (mul_pos hT P.piMinus_pos) (P.H_ge ht hs)
lemma H_le_mass {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hs : Summable t) : P.H t ≤ mass t :=
  (P.pos_summable ht hs).tsum_le_tsum
    (fun k => max_le (by nlinarith [mass_nonneg ht, P.a_nonneg k]) (ht k)) hs


theorem dTV_eq_D {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hs : Summable t) :
    P.dTV t = P.D t := by
  have hT := mass_nonneg ht
  have h1 : (0 : ℝ) < 1 + mass t := by linarith
  have sz := hs.sub (P.a_summable.mul_left (mass t))
  have spos := P.pos_summable ht hs
  have sTb := P.b_summable.mul_left (mass t)
  have he : ∀ k, |P.a k - (P.a k + t k)/(1 + mass t)| +
      |P.b k - P.b k/(1 + mass t)| =
      (|t k - mass t * P.a k| + mass t * P.b k)/(1 + mass t) := by
    intro k
    have e1 : P.a k - (P.a k + t k)/(1 + mass t) =
        -(t k - mass t * P.a k)/(1 + mass t) := by field_simp; ring
    have e2 : P.b k - P.b k/(1 + mass t) =
        mass t * P.b k/(1 + mass t) := by field_simp; ring
    rw [e1, e2, abs_div, abs_div, abs_neg, abs_of_pos h1,
      abs_of_nonneg (mul_nonneg hT (P.b_nonneg k)), add_div]
  have habs : ∀ x : ℝ, |x| = 2 * max x 0 - x := by
    intro x; rcases le_total x 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h]; ring
    · rw [abs_of_nonneg h, max_eq_left h]; ring
  have hz : (∑' (k : ℕ), (t k - mass t * P.a k)) = mass t - mass t * (1 - P.piMinus) := by
    rw [hs.tsum_sub (P.a_summable.mul_left (mass t)), tsum_mul_left, P.sum_a]; rfl
  have ha : (∑' k, |t k - mass t * P.a k|) = 2 * P.H t - mass t * P.piMinus := by
    simp_rw [habs]
    rw [(spos.mul_left 2).tsum_sub sz, tsum_mul_left, hz]
    change 2 * P.H t - (mass t - mass t * (1 - P.piMinus)) = _
    ring
  unfold dTV D
  simp_rw [he]
  rw [tsum_div_const, sz.abs.tsum_add sTb, ha, tsum_mul_left]
  change (1/2) * ((2 * P.H t - mass t * P.piMinus + mass t * P.piMinus) /
      (1 + mass t)) = _
  ring

lemma optimal_iff_dTV {Tmax M : ℝ} {t : ℕ → ℝ} :
    P.IsOptimal Tmax M t ↔ P.Feasible Tmax M t ∧
      ∀ s, P.Feasible Tmax M s → P.dTV t ≤ P.dTV s := by
  constructor <;> rintro ⟨ht, hmin⟩ <;> refine ⟨ht, ?_⟩ <;> intro s hs
  · rw [P.dTV_eq_D ht.1 ht.2.1, P.dTV_eq_D hs.1 hs.2.1]; exact hmin s hs
  · rw [← P.dTV_eq_D ht.1 ht.2.1, ← P.dTV_eq_D hs.1 hs.2.1]; exact hmin s hs

end Model
end Picard.H0
