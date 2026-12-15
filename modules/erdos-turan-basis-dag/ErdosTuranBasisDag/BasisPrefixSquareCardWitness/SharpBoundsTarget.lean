import ErdosTuranBasisDag.Specs
import Mathlib.Data.Finset.Prod

open scoped Classical

namespace ErdosTuranBasisDag.BasisPrefixSquareCardWitness


theorem basis_prefix_square_card_ok : ErdosTuranBasisDag.Specs.BasisPrefixSquareCardWitnessSpec := by
  classical
  intro A hA N
  have witnesses (n : ℕ) : ∃ a b, a ∈ A ∧ b ∈ A ∧ a + b = n := by
    obtain ⟨a, ha, b, hb, hsum⟩ := hA n
    exact ⟨a, b, ha, hb, hsum⟩
  choose a b ha hb hsum using witnesses
  let P := (Finset.Icc 0 N).filter fun j => j ∈ A
  have hCard : (Finset.Icc 0 N).card ≤ (P ×ˢ P).card := by
    apply Finset.card_le_card_of_injOn (fun n => (a n, b n))
    · intro n hn
      have hn' := (Finset.mem_Icc.mp hn).2
      have s := hsum n
      simp [P, hb n, ha n, show a n ≤ N by omega, show b n ≤ N by omega]
    · intro n _ j _ h
      have e := congrArg (fun p : ℕ × ℕ => p.1 + p.2) h
      exact (hsum n).symm.trans (e.trans (hsum j))
  simpa [P, Finset.card_product, pow_two] using hCard

end ErdosTuranBasisDag.BasisPrefixSquareCardWitness
