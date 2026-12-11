import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- dim RM(3, m) ≥ 1 -/
noncomputable def lemma_w13_rm_dim_r3_ge_1_spec : Prop :=
  ∀ n : ℕ, 1 ≤ (∑ i ∈ Finset.range (3 + 1), ((Nat.choose n i) : ℝ))

theorem target_lemma : lemma_w13_rm_dim_r3_ge_1_spec := by
  intro n
  have h := Finset.single_le_sum (s:=Finset.range (3+1)) (f:=fun i => (n.choose i:ℝ))
    (fun i _ => Nat.cast_nonneg _) (show 0 ∈ Finset.range (3+1) by decide)
  simp only [Nat.choose_zero_right,Nat.cast_one] at h
  exact h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
