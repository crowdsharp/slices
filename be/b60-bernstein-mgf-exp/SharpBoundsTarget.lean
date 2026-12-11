import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Core Bernstein exponential bound: `exp x - 1 - x ≤ C * x^2 / (1 - x / 3)` on `[0, 3)` (`C = 1/2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x : ℝ, 0 ≤ x → x < 3 →
    Real.exp x - 1 - x ≤ C * x ^ 2 / (1 - x / 3)

end SharpBounds

namespace SharpBounds

private theorem factorial_majorant (n : ℕ) : (2 : ℝ) * 3^n ≤ (n+2).factorial := by
  induction n with
  | zero => norm_num [Nat.factorial]
  | succ n ih =>
    rw [show n+1+2 = (n+2)+1 by omega, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hn : (3 : ℝ) ≤ ((n+2+1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ n+2+1 by omega)
    calc
      _ = 3 * (2 * (3 : ℝ)^n) := by ring
      _ ≤ ((n+2+1 : ℕ) : ℝ) * ((n+2).factorial : ℝ) :=
        mul_le_mul hn ih (by positivity) (by positivity)

theorem target_bound : target_pred (1/2 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro x hx h3
  have hratio : 0 ≤ x/3 := by positivity
  have hlt : x/3 < 1 := by linarith
  let f : ℕ → ℝ := fun n => x^n / n.factorial
  have hf : Summable f := Real.summable_pow_div_factorial x
  have ht : (∑' n : ℕ, f n) = Real.exp x := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp x).tsum_eq
  have hs := hf.sum_add_tsum_nat_add 2
  rw [ht] at hs
  have he : (∑ n ∈ Finset.range 2, f n) = 1 + x := by norm_num [f, Finset.sum_range_succ]
  rw [he] at hs
  have htail : Summable (fun n : ℕ => f (n+2)) :=
    (summable_nat_add_iff 2).2 hf
  have hgeo : Summable (fun n : ℕ => ((1/2 : ℝ)*x^2) * (x/3)^n) :=
    (summable_geometric_of_lt_one hratio hlt).mul_left _
  have hmajor (n : ℕ) : f (n+2) ≤ ((1/2 : ℝ)*x^2) * (x/3)^n := by
    unfold f
    calc
      _ ≤ x^(n+2) / (2 * (3 : ℝ)^n) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (factorial_majorant n)
      _ = _ := by rw [pow_add, div_pow]; field_simp <;> ring
  have htail_le := Summable.tsum_le_tsum hmajor htail hgeo
  rw [tsum_mul_left, tsum_geometric_of_lt_one hratio hlt] at htail_le
  rw [← hs, div_eq_mul_inv]
  linarith only [htail_le]

end SharpBounds

#print axioms SharpBounds.target_bound
