import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Degenerate 1-Error Quantum Hamming Bound ((1 + 3n) · 2^k ≤ 2^n Forcing n ≥ 5 for k = 1) (`lemma-quantum-hamming-1error-packing-bound`): In an n-qubit Hilbert space of dimension 2^n, 1 identity plus 3n single-qubit Pauli {X_j, Y_j, Z_j} orthogonal syndrome subspaces of dimension 2^k require (1 + 3n) 2^k ≤ 2^n, which fails for n ∈ {1,2,3,4} at k = 1 and hits exact equality (1 + 15)·2 = 32 = 2⁵ at n = 5! -/
def lemma_quantum_hamming_1error_packing_bound_spec : Prop :=
  (∀ (n k : ℕ), 1 ≤ k → (1 + 3 * n) * (2 ^ k) ≤ 2 ^ n → 5 ≤ n) ∧
  ((1 + 3 * 5) * (2 ^ 1) = 2 ^ 5)

theorem target_lemma : lemma_quantum_hamming_1error_packing_bound_spec := by
  refine ⟨?_,by decide⟩
  intro n k hk h
  by_contra! small
  have h2 : 2≤2^k := le_trans (by decide : 2≤2^1) (Nat.pow_le_pow_right (by decide) hk)
  have e := (Nat.mul_le_mul_left (1+3*n) h2).trans h
  interval_cases n <;> norm_num at e

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
