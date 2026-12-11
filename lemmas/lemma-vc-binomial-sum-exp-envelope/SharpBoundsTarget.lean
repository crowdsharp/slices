import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Binomial Prefix Sum Exponential Envelope ∑_{k≤d} C(n, k) (d/n)^k ≤ e^d (`lemma-vc-binomial-sum-exp-envelope`): Classical VC sample-complexity polynomial envelope ∑_{k=0}^d C(n, k) ≤ (e n / d)^d for all 1 ≤ d ≤ n via (1 + d/n)^n ≤ e^d. -/
def lemma_vc_binomial_sum_exp_envelope_spec : Prop :=
  ∀ (n d : ℕ),
    1 ≤ d → d ≤ n →
    ((d : ℝ) ^ d) * (∑ k ∈ Finset.range (d + 1), (Nat.choose n k : ℝ)) ≤
      Real.exp (d : ℝ) * ((n : ℝ) ^ d)

theorem target_lemma : lemma_vc_binomial_sum_exp_envelope_spec := by
  intro n d hd hdn
  have hn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  let r := (d:ℝ)/n
  have hr : 0≤r := by dsimp [r]; positivity
  have hr1 : r≤1 := (div_le_one hn).mpr (by exact_mod_cast hdn)
  have hcut : r^d * (∑ k ∈ Finset.range (d+1),(n.choose k:ℝ)) ≤ (r+1)^n := by
    rw [Finset.mul_sum,add_pow]
    simp only [one_pow,mul_one]
    calc
      _ ≤ ∑ k ∈ Finset.range (d+1),r^k*(n.choose k:ℝ) := Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr hr1 (by have := Finset.mem_range.mp hk; omega)) (by positivity))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)
  have he := hcut.trans (pow_le_pow_left₀ (by linarith : 0≤r+1) (Real.add_one_le_exp r) n)
  rw [←Real.exp_nat_mul] at he
  have hid : (n:ℝ)*r=d := by dsimp [r]; field_simp
  rw [hid] at he
  dsimp [r] at he
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (pow_pos hn _)] at he
  exact he

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
