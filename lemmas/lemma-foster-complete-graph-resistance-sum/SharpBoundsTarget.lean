import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Foster's Identity on Complete Graphs K_n (C(n, 2) Edges × Effective Resistance 2/n = n − 1) (`lemma-foster-complete-graph-resistance-sum`): Proves that across all n(n − 1)/2 edges of K_n, uniform effective resistance R_eff(e) = 2/n (since L(K_n) = n I − J acts as n I on 1^⊥ and ‖e_u − e_v‖₂² = 2) sums identically to n − 1. -/
def lemma_foster_complete_graph_resistance_sum_spec : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (((n * (n - 1) / 2 : ℕ) : ℝ)) * (2 / (n : ℝ)) = (n : ℝ) - 1

theorem target_lemma : lemma_foster_complete_graph_resistance_sum_spec := by
  intro n hn
  have dvd : 2 ∣ n*(n-1) := by
    rcases Nat.mod_two_eq_zero_or_one n with h|h
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _
    · have hd : (n-1)%2=0 := by omega
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hd) _
  have e := congrArg (fun i : ℕ => (i:ℝ)) (Nat.div_mul_cancel dvd)
  push_cast [Nat.cast_sub (by omega : 1≤n)] at e
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  calc
    _ = (((n*(n-1)/2:ℕ):ℝ)*2)/(n:ℝ) := by ring
    _ = _ := by rw [e]; field_simp

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
