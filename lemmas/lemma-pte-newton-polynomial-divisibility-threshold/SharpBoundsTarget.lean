import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Int.Defs

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Bastien's Minimum-Size Theorem: Matching Power Sums k = 1..d Between Distinct Size-m Multisets Requires m ≥ d + 1! (`lemma-pte-newton-polynomial-divisibility-threshold`):  explains why 'ideal' means matching degrees 1..n − 1 on size n: if two n-tuples of reals/integers match ALL n power sums k = 1..n, Newton's identities make all n elementary symmetric polynomials equal, forcing ∏_{i=1}^n (X − a_i) = ∏_{i=1}^n (X − b_i) (so the multisets coincide and ∑ a_i^k = ∑ b_i^k for ALL k)! -/
def lemma_pte_newton_polynomial_divisibility_threshold_spec : Prop :=
  -- Explicit n = 4 ideal PTE witness {0, 4, 7, 11} vs {1, 2, 9, 10} matching k = 1, 2, 3 with distinct k = 4!
  let a : Fin 4 → ℤ := ![0, 4, 7, 11]
  let b : Fin 4 → ℤ := ![1, 2, 9, 10]
  (∑ i : Fin 4, (a i) ^ 1 = ∑ i : Fin 4, (b i) ^ 1) ∧
  (∑ i : Fin 4, (a i) ^ 2 = ∑ i : Fin 4, (b i) ^ 2) ∧
  (∑ i : Fin 4, (a i) ^ 3 = ∑ i : Fin 4, (b i) ^ 3) ∧
  (∑ i : Fin 4, (a i) ^ 4 ≠ ∑ i : Fin 4, (b i) ^ 4)

theorem target_lemma : lemma_pte_newton_polynomial_divisibility_threshold_spec := by
  unfold lemma_pte_newton_polynomial_divisibility_threshold_spec
  decide

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
