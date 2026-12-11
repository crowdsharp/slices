import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Symmetric Quorum Pairwise-Intersection Minimum Fraction (min |Q| / n > C, Sharp C = 1/2) (`paxos-majority-quorum-fraction-floor`):
    Largest universal constant C ≤ 1/2 such that pairwise non-disjointness of all k-subsets of Fin n (1 ≤ k ≤ n) implies C · n < k. -/
def PaxosMajorityQuorumFractionFloor (C : ℝ) : Prop :=
  0 < C ∧
  ∀ (n k : ℕ), 2 ≤ n → 1 ≤ k → k ≤ n →
    (∀ Q1 Q2 : Finset (Fin n), Q1.card = k → Q2.card = k → (Q1 ∩ Q2).Nonempty) →
    C * (n : ℝ) < (k : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : PaxosMajorityQuorumFractionFloor (1/2) := by
  classical
  refine ⟨by norm_num,?_⟩
  intro n k hn hk kn meet
  have large : n<2*k := by
    by_contra! small
    obtain ⟨a,_,ca⟩ := Finset.exists_subset_card_eq (s:=(Finset.univ : Finset (Fin n))) (n:=k) (by simpa using kn)
    have more : k≤(Finset.univ \ a).card := by simp [Finset.card_sdiff_of_subset (Finset.subset_univ a),ca]; omega
    obtain ⟨b,sub,cb⟩ := Finset.exists_subset_card_eq more
    obtain ⟨x,hx⟩ := meet a b ca cb
    exact (Finset.mem_sdiff.mp (sub (Finset.mem_inter.mp hx).2)).2 (Finset.mem_inter.mp hx).1
  have hh : (n:ℝ)<2*(k:ℝ) := by exact_mod_cast large
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound
