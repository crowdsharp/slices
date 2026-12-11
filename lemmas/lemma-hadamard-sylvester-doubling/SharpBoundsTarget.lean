import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace CrowdSharp.Lemmas

/-- Sylvester Doubling: Hadamard H_n ⇒ Hadamard H_{2n} -/
noncomputable def lemma_hadamard_sylvester_doubling_spec : Prop :=
  ∀ (n : ℕ) (H : Fin n → Fin n → ℤ),
    (∀ i j, H i j = 1 ∨ H i j = -1) →
    (∀ i j, i ≠ j → (∑ k : Fin n, H i k * H j k) = 0) →
    ∃ K : Fin (2 * n) → Fin (2 * n) → ℤ,
      (∀ i j, K i j = 1 ∨ K i j = -1) ∧
      (∀ i j, i ≠ j → (∑ k : Fin (2 * n), K i k * K j k) = 0)

theorem target_lemma : lemma_hadamard_sylvester_doubling_spec := by
  intro n H ha ho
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
  by_cases hn : n = 0
  · subst n
    exact ⟨fun _ _ => 1, fun _ _ => Or.inl rfl,fun i => Fin.elim0 i⟩
  let B : Matrix (Fin 2) (Fin 2) ℤ := !![1,1;1,-1]
  have hb := liftRows 2 (by decide) B
    (by intro i j; fin_cases i <;> fin_cases j <;> decide)
    (by intro i j; fin_cases i <;> fin_cases j <;> decide)
  let e : Fin 2 × Fin n ≃ Fin (2*n) := finProdFinEquiv
  let K := Matrix.reindex e e (Matrix.kronecker B H)
  have hk : K.IsHadamard := (hb.kronecker (liftRows n hn H ha ho)).reindex e e
  refine ⟨K,fun i j => Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hk.apply_mem i j),?_⟩
  intro i j hij
  simpa [Matrix.mul_apply,hij] using congr($hk.mul_conjTranspose i j)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
