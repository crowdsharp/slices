import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Sum > 0 -/
noncomputable def lemma_w16_binom_sq_k3_pos_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < ∑ k ∈ Finset.range (n + 1), ((k : ℝ) ^ 3) * (((Nat.choose n k) : ℝ) ^ 2)

theorem target_lemma : lemma_w16_binom_sq_k3_pos_spec := by
  intro n hn
  have h := Finset.single_le_sum (s:=Finset.range (n+1)) (f:=fun k : ℕ => (k:ℝ)^3 * ((n.choose k:ℕ):ℝ)^2)
    (fun k _ => by positivity) (a:=n) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  simp only [Nat.choose_self,Nat.cast_one,one_pow,mul_one] at h
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  exact lt_of_lt_of_le (pow_pos hn' 3) h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
