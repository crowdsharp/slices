import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals

namespace CrowdSharp.Lemmas

/-- LCM-Sum Lower Bound ∑_{k≤n} lcm(k, n) ≥ n. -/
noncomputable def lemma_w8_lcm_sum_ge_n_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ ∑ k ∈ Finset.Icc 1 n, Nat.lcm k n

theorem target_lemma : lemma_w8_lcm_sum_ge_n_spec := by
  intro n hn
  have h := Finset.single_le_sum (s:=Finset.Icc 1 n) (f:=fun k:ℕ => Nat.lcm k n)
    (fun k _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hn,le_rfl⟩)
  simpa using h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
