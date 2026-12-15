import EffectiveAbcDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace EffectiveAbcDag.CoprimeRadicalMultiplicativityAdapter

private theorem radical_mul {a b : ℕ} (h : Nat.Coprime a b) :
    Specs.natRad (a * b) = Specs.natRad a * Specs.natRad b := by
  simp only [Specs.natRad, h.primeFactors_mul]
  exact Finset.prod_union h.disjoint_primeFactors

theorem coprime_radical_mult_ok : Specs.CoprimeRadicalMultiplicativityAdapterSpec := by
  intro a b c ha hb hsum hgcd
  have hab : Nat.Coprime a b := hgcd
  have hac : Nat.Coprime a c := by
    rw [← hsum, add_comm]
    exact Nat.coprime_add_self_right.mpr hab
  have hbc : Nat.Coprime b c := by
    rw [← hsum]
    exact Nat.coprime_add_self_right.mpr hab.symm
  refine ⟨?_, ?_⟩
  · exact Finset.one_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  · rw [radical_mul (hac.mul_left hbc), radical_mul hab]

end EffectiveAbcDag.CoprimeRadicalMultiplicativityAdapter
