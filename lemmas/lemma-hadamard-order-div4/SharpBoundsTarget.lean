import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace CrowdSharp.Lemmas

/-- Hadamard Order Divisibility: n ≥ 3 ⇒ 4 | n -/
noncomputable def lemma_hadamard_order_div4_spec : Prop :=
  ∀ (n : ℕ) (H : Fin n → Fin n → ℤ),
    3 ≤ n →
    (∀ i j : Fin n, H i j = 1 ∨ H i j = -1) →
    (∀ i j : Fin n, i ≠ j → (∑ k : Fin n, H i k * H j k) = 0) →
    4 ∣ n

theorem target_lemma : lemma_hadamard_order_div4_spec := by
  intro n H hn ha ho
  have liftRows (t : ℕ) (ht : t ≠ 0) (A : Matrix (Fin t) (Fin t) ℤ)
      (ha : ∀ i j, A i j = 1 ∨ A i j = -1)
      (ho : ∀ i j, i ≠ j → ∑ k, A i k * A j k = 0) : A.IsHadamard := by
    apply Matrix.IsHadamard.of_mul_conjTranspose
    · exact fun i j => Unitary.mem_iff_eq_one_or_eq_neg_one.mpr (ha i j)
    · ext i j
      by_cases e : i = j
      · subst j
        have hs (k) : A i k * A i k = 1 := by rcases ha i k with h|h <;> simp [h]
        simp [Matrix.mul_apply,hs]
      · simpa [Matrix.mul_apply,e] using ho i j e
    · simpa [isRegular_iff_ne_zero] using ht
  have hh := liftRows n (by omega) H ha ho
  simpa using hh.four_dvd_card (by simp only [Fintype.card_fin]; omega)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
