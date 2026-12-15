import ErdosMollinWalshDag.Specs

open scoped Classical

namespace ErdosMollinWalshDag.PairwiseCoprimeOddTripleAdapter


theorem pairwise_coprime_emw_ok : ErdosMollinWalshDag.Specs.PairwiseCoprimeOddTripleAdapterSpec := by
  intro n hn
  have adjacent (a : ℕ) : Nat.Coprime a (a + 1) :=
    by simpa [Nat.add_comm] using Nat.coprime_add_self_right.mpr (Nat.coprime_one_right a)
  refine ⟨adjacent n, adjacent (n+1), ?_⟩
  rw [Nat.add_comm n 2, Nat.coprime_add_self_right, Nat.coprime_two_right]
  exact ⟨n / 2, by omega⟩

end ErdosMollinWalshDag.PairwiseCoprimeOddTripleAdapter
