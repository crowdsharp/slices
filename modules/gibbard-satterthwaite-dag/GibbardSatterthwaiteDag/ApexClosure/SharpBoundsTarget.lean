import GibbardSatterthwaiteDag.Specs
import GibbardSatterthwaiteDag.SingleVoterUnanimityAdapter
import GibbardSatterthwaiteDag.TwoVoterDictatorshipWitness
import GibbardSatterthwaiteDag.VoterCoalescenceInductionWitness
import GibbardSatterthwaiteDag.ReductionGate

open scoped Classical

namespace SharpBounds

def prefersOver {m : ℕ} (r : Equiv.Perm (Fin m)) (a b : Fin m) : Prop :=
  r b < r a

def isStrategyProof {n m : ℕ} (f : (Fin n → Equiv.Perm (Fin m)) → Fin m) : Prop :=
  ∀ (P : Fin n → Equiv.Perm (Fin m)) (i : Fin n) (r' : Equiv.Perm (Fin m)),
    ¬ prefersOver (P i) (f (Function.update P i r')) (f P)

def target_conjecture : Prop :=
  ∀ (n m : ℕ), 1 ≤ n → 3 ≤ m →
    ∀ f : (Fin n → Equiv.Perm (Fin m)) → Fin m,
      Function.Surjective f →
      isStrategyProof f →
      ∃ d : Fin n, ∀ (P : Fin n → Equiv.Perm (Fin m)) (a : Fin m),
        a ≠ f P → prefersOver (P d) (f P) a

open GibbardSatterthwaiteDag in
theorem target_theorem : target_conjecture :=
  ReductionGate.reduction_gate_ok
    SingleVoterUnanimityAdapter.single_voter_unanimity_ok
    TwoVoterDictatorshipWitness.two_voter_dictatorship_ok
    VoterCoalescenceInductionWitness.voter_coalescence_induction_ok

#print axioms target_theorem

end SharpBounds
