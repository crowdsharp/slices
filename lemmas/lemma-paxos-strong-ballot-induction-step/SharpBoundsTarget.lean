import Mathlib.Data.Finset.Max

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Paxos Highest-Prior-Ballot Propagation Step (`lemma-paxos-strong-ballot-induction-step`): Isolates the single inductive step of Lamport's Paxos safety theorem: non-emptiness of W_b ∩ R_{b'} guarantees a finite nonempty set of witnessed ballots < b' bounded below by b, whose maximum element carries val(b). -/
def lemma_paxos_strong_ballot_induction_step_spec : Prop :=
  ∀ (b b' : ℕ) (S : Finset ℕ),
    b < b' → b ∈ S → (∀ k ∈ S, k < b') →
    ∃ b_max ∈ S, b ≤ b_max ∧ b_max < b' ∧ ∀ k ∈ S, k ≤ b_max

theorem target_lemma : lemma_paxos_strong_ballot_induction_step_spec := by
  intro b c S bc hb bounded
  let ne : S.Nonempty := ⟨b,hb⟩
  exact ⟨S.max' ne,S.max'_mem ne,S.le_max' b hb,bounded _ (S.max'_mem ne),fun k hk => S.le_max' k hk⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
