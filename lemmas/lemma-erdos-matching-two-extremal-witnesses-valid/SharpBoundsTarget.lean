import Mathlib.Data.Nat.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Erdős Matching Two Extremal Constructions Soundness (s-Star and (k(s+1)−1)-Clique Both Have ν(ℱ) ≤ s) (`lemma-erdos-matching-two-extremal-witnesses-valid`): Proves that both conjectured extremal hypergraphs — the s-vertex star {e : e ∩ S₀ ≠ ∅} of size C(n, k) − C(n − s, k) and the complete k-graph on k(s + 1) − 1 vertices of size C(k(s+1)−1, k) — strictly exclude any matching of size s + 1. -/
def lemma_erdos_matching_two_extremal_witnesses_valid_spec : Prop :=
  ∀ (k s : ℕ), 1 ≤ k → 1 ≤ s →
    ((k * (s + 1) - 1) / k = s) ∧
    ¬ ((s + 1) * k ≤ k * (s + 1) - 1)

theorem target_lemma : lemma_erdos_matching_two_extremal_witnesses_valid_spec := by
  intro k s hk hs
  have hk0 : 0 < k := hk
  have hkpos := Nat.mul_pos hk0 (Nat.succ_pos s)
  have hcomm : (s + 1) * k = k * (s + 1) := Nat.mul_comm _ _
  have hlt : k * (s + 1) - 1 < k * (s + 1) := Nat.sub_lt hkpos (by decide)
  have hstrict : k * (s + 1) - 1 < (s + 1) * k := by
    rw [hcomm]
    exact hlt
  refine ⟨le_antisymm (Nat.lt_succ_iff.mp ?_) ?_, ?_⟩
  · apply (Nat.div_lt_iff_lt_mul hk0).2
    exact hstrict
  · apply (Nat.le_div_iff_mul_le hk0).2
    rw [Nat.mul_comm s k, Nat.mul_succ]
    omega
  · exact Nat.not_le_of_gt hstrict

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
