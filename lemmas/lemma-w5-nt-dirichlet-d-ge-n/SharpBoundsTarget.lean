import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

namespace CrowdSharp.Lemmas

/-- Dirichlet Divisor Summatory Lower Bound D(N) ≥ N. -/
noncomputable def lemma_w5_nt_dirichlet_d_ge_n_spec : Prop :=
  ∀ N : ℕ, N ≤ ∑ k ∈ Finset.Icc 1 N, N / k

theorem target_lemma : lemma_w5_nt_dirichlet_d_ge_n_spec := by
  intro N
  by_cases hN : 1 ≤ N
  · have h := Finset.single_le_sum (f := fun k => N / k)
      (fun k _ => Nat.zero_le (N/k)) (Finset.mem_Icc.mpr ⟨le_rfl,hN⟩)
    simpa only [Nat.div_one] using h
  · exact (show N = 0 by omega).symm ▸ Nat.zero_le _

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
