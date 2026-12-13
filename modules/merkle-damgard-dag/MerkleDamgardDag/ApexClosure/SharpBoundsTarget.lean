import MerkleDamgardDag.Specs
import MerkleDamgardDag.LengthMismatchCollisionAdapter
import MerkleDamgardDag.ChainSnocStepAdapter
import MerkleDamgardDag.EqualLengthCollisionWitness
import MerkleDamgardDag.ReductionGate

open scoped Classical

namespace SharpBounds

def mdChain {D B : Type} (f : D → B → D) (iv : D) : List B → D :=
  MerkleDamgardDag.Specs.mdChain f iv

def mdStrengthened {D : Type} (f : D → ℕ → D) (iv : D) (msg : List ℕ) : D :=
  f (mdChain f iv msg) msg.length

def target_conjecture : Prop :=
  ∀ {D : Type} (f : D → ℕ → D) (iv : D) (m1 m2 : List ℕ),
    m1 ≠ m2 →
    mdStrengthened f iv m1 = mdStrengthened f iv m2 →
    ∃ (h1 h2 : D) (b1 b2 : ℕ),
      (h1 ≠ h2 ∨ b1 ≠ b2) ∧ f h1 b1 = f h2 b2

theorem target_theorem : target_conjecture :=
  @MerkleDamgardDag.ReductionGate.reduction_gate_ok
    MerkleDamgardDag.LengthMismatchCollisionAdapter.length_mismatch_collision_ok
    MerkleDamgardDag.ChainSnocStepAdapter.chain_snoc_step_ok
    MerkleDamgardDag.EqualLengthCollisionWitness.equal_length_collision_ok

#print axioms target_theorem

end SharpBounds
