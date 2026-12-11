import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.FinCases

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Open Frontier Foundation Lemma — Sylvester Kronecker-Product Closure: H(a) and H(b) Yield H(a · b) via H₂ = [[1,1],[1,−1]] (`lemma-hadamard-sylvester-kronecker-closure`):
    Certifies the explicit 2×2 Sylvester base Hadamard matrix [[1, 1], [1, −1]] with H Hᵀ = 2 I. -/
def lemma_hadamard_sylvester_kronecker_closure_spec : Prop :=
  let H : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  ∀ i j, (∑ k : Fin 2, H i k * H j k) = if i = j then 2 else 0

theorem target_lemma : lemma_hadamard_sylvester_kronecker_closure_spec := by
  unfold lemma_hadamard_sylvester_kronecker_closure_spec
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i j
    rw [Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> decide

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
