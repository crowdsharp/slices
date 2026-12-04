import Goldbach.RankinCertificates
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Convergent exponential/Ein series and explicit truncation bounds.
Ein is defined by its positive power series; no prime-distribution estimate
or correctness of a floating/fixed-point evaluator is assumed. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace RankinSeries

def expTerm (x : ℝ) (n : ℕ) : ℝ := x^n / (n.factorial : ℝ)
def expPartial (x : ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, expTerm x k
def einTerm (x : ℝ) (n : ℕ) : ℝ := expTerm x (n+1)/(n+1 : ℕ)
def ein (x : ℝ) : ℝ := ∑' n : ℕ, einTerm x n
/-- The first n positive-degree terms (degrees 1 through n). -/
def einPartial (x : ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, einTerm x k

theorem expTerm_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ expTerm x n := by
  unfold expTerm
  positivity

theorem expTerm_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (n : ℕ) :
    expTerm x n ≤ expTerm y n := by
  unfold expTerm
  gcongr

theorem expTerm_succ (x : ℝ) (n : ℕ) :
    expTerm x (n+1) = expTerm x n*x/(n+1 : ℕ) := by
  simp only [expTerm, pow_succ, Nat.factorial_succ, Nat.cast_mul]
  ring

theorem expTerm_succ_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : x ≤ (n+1 : ℕ)) :
    expTerm x (n+1) ≤ expTerm x n := by
  rw [expTerm_succ]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (n+1 : ℕ))).mpr
  exact mul_le_mul_of_nonneg_left hn (expTerm_nonneg hx n)

theorem expPartial_succ (x : ℝ) (n : ℕ) :
    expPartial x (n+1) = 1+∑ k ∈ Finset.range n, expTerm x (k+1) := by
  rw [expPartial, Finset.sum_range_succ']
  simp only [expTerm, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  ring

theorem exp_eq_tsum (x : ℝ) : Real.exp x = ∑' n : ℕ, expTerm x n := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rfl

theorem exp_tail_le_two {x : ℝ} (hx : 0 ≤ x) (n : ℕ)
    (hsmall : x/(n+1 : ℕ) ≤ (1 : ℝ)/2) :
    Real.exp x-expPartial x n ≤ 2*expTerm x n := by
  have hc : ‖(x : ℂ)‖ / (n.succ : ℝ) ≤ (1 : ℝ)/2 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx] using hsmall
  have hb := Complex.exp_bound' hc
  have hr : |Real.exp x-∑ k ∈ Finset.range n, x^k/(k.factorial : ℝ)| ≤
      |x|^n/(n.factorial : ℝ)*2 := by
    convert hb using 2 <;> norm_cast
  rw [abs_of_nonneg hx] at hr
  exact (le_abs_self _).trans (by simpa only [expPartial, expTerm, mul_comm] using hr)

theorem einTerm_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ einTerm x n :=
  div_nonneg (expTerm_nonneg hx _) (Nat.cast_nonneg _)

theorem einTerm_le_expTerm {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    einTerm x n ≤ expTerm x (n+1) := by
  unfold einTerm
  apply div_le_self (expTerm_nonneg hx _)
  exact_mod_cast (show 1 ≤ n+1 by omega)

theorem ein_summable {x : ℝ} (hx : 0 ≤ x) : Summable (einTerm x) := by
  apply Summable.of_nonneg_of_le (einTerm_nonneg hx) (einTerm_le_expTerm hx)
  exact (Real.summable_pow_div_factorial x).comp_injective Nat.succ_injective

theorem einPartial_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : einPartial x n ≤ ein x :=
  (ein_summable hx).sum_le_tsum _ (fun k _ => einTerm_nonneg hx k)

theorem ein_tail_le_exp_tail {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ein x-einPartial x n ≤ Real.exp x-expPartial x (n+1) := by
  have he := (ein_summable hx).sum_add_tsum_nat_add n
  have hxsum := Real.summable_pow_div_factorial x
  have hp := hxsum.sum_add_tsum_nat_add (n+1)
  have hi : Function.Injective (fun i : ℕ => i+n) := fun _ _ h => Nat.add_right_cancel h
  have hj : Function.Injective (fun i : ℕ => i+(n+1)) := fun _ _ h => Nat.add_right_cancel h
  have ht := ((ein_summable hx).comp_injective hi).tsum_le_tsum
    (g := fun i => expTerm x (i+(n+1)))
    (fun i => by simpa only [Nat.add_assoc] using einTerm_le_expTerm hx (i+n))
    (hxsum.comp_injective hj)
  change expPartial x (n+1) + (∑' i : ℕ, expTerm x (i+(n+1))) =
    ∑' i : ℕ, expTerm x i at hp
  rw [← exp_eq_tsum] at hp
  simp only [Function.comp_apply] at ht
  change einPartial x n + _ = ein x at he
  change expPartial x (n+1) + _ = Real.exp x at hp
  linarith

/-- The 34-term evaluator's mathematical remainder, valid throughout [0,4]. -/
theorem ein_34_enclosure {x : ℝ} (hx : 0 ≤ x) (hx4 : x ≤ 4) :
    einPartial x 34 ≤ ein x ∧ ein x ≤ einPartial x 34+2*expTerm x 34 := by
  refine ⟨einPartial_le hx 34, ?_⟩
  have ht := ein_tail_le_exp_tail hx 34
  have hb := exp_tail_le_two hx 35 (by norm_num; linarith)
  have hm := expTerm_succ_le hx 34 (by norm_num; linarith)
  linarith

theorem ein_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : ein x ≤ ein y := by
  apply (ein_summable hx).tsum_le_tsum _ (ein_summable (hx.trans hxy))
  intro n
  exact div_le_div_of_nonneg_right (expTerm_mono hx hxy (n+1)) (Nat.cast_nonneg _)

/-- Real enclosure for every input in an interval contained in [0,4]. -/
theorem ein_interval_enclosure {a b x : ℝ} (ha : 0 ≤ a) (hb : b ≤ 4)
    (hax : a ≤ x) (hxb : x ≤ b) :
    einPartial a 34 ≤ ein x ∧ ein x ≤ einPartial b 34+2*expTerm b 34 := by
  exact ⟨(einPartial_le ha 34).trans (ein_mono ha hax),
    (ein_mono (ha.trans hax) hxb).trans (ein_34_enclosure (ha.trans (hax.trans hxb)) hb).2⟩

/-- The evaluator's extra two units are safe once its finite recurrence
endpoints have been justified; their validity remains an explicit premise. -/
theorem ein_rounded_enclosure {s L U T : ℤ} (hs : 0 < s) {a b x : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 4) (hax : a ≤ x) (hxb : x ≤ b)
    (hL : (L : ℝ)/(s : ℝ) ≤ einPartial a 34)
    (hU : einPartial b 34 ≤ (U : ℝ)/(s : ℝ))
    (hT : expTerm b 34 ≤ (T : ℝ)/(s : ℝ)) :
    (L : ℝ)/(s : ℝ) ≤ ein x ∧ ein x ≤ ((U+2*T+2 : ℤ) : ℝ)/(s : ℝ) := by
  have he := ein_interval_enclosure ha hb hax hxb
  refine ⟨hL.trans he.1, ?_⟩
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hpad : (0 : ℝ) ≤ 2/(s : ℝ) := div_nonneg (by norm_num) hsR.le
  push_cast
  simp only [add_div, mul_div_assoc]
  linarith

end RankinSeries
end Goldbach
