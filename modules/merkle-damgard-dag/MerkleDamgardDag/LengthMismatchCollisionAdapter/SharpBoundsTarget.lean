import MerkleDamgardDag.Specs
namespace MerkleDamgardDag.LengthMismatchCollisionAdapter
open MerkleDamgardDag.Specs
theorem length_mismatch_collision_ok : LengthMismatchCollisionAdapterSpec := by
  intro D f iv m₁ m₂ hlength hh
  exact ⟨mdChain f iv m₁, mdChain f iv m₂, m₁.length, m₂.length, Or.inr hlength, hh⟩
#print axioms length_mismatch_collision_ok
end MerkleDamgardDag.LengthMismatchCollisionAdapter
