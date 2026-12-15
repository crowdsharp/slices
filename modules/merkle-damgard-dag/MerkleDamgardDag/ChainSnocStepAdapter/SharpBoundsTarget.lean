import MerkleDamgardDag.Specs
namespace MerkleDamgardDag.ChainSnocStepAdapter
open MerkleDamgardDag.Specs
theorem chain_snoc_step_ok : ChainSnocStepAdapterSpec := by
  intro D B f iv xs b
  induction xs generalizing iv with
  | nil => rfl
  | cons x xs ih => exact ih (f iv x)
#print axioms chain_snoc_step_ok
end MerkleDamgardDag.ChainSnocStepAdapter
