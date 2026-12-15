import GardamKaplanskyDag.Specs
import GardamKaplanskyDag.HWGroupAdapter
import GardamKaplanskyDag.HWTorsionFreeGate
import GardamKaplanskyDag.Gardam21UnitWitness
import GardamKaplanskyDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∃ (G : Type) (_ : Group G),
    (∀ g : G, g ≠ 1 → ∀ n : ℕ, 1 ≤ n → g ^ n ≠ 1) ∧
    ∃ (S T : Finset G),
      2 ≤ S.card ∧ S.card ≤ 21 ∧
      ∀ h : G,
        (((S.product T).filter (fun p : G × G => p.1 * p.2 = h)).card % 2 =
          if h = 1 then 1 else 0)

theorem target_theorem : target_conjecture :=
  GardamKaplanskyDag.ReductionGate.reduction_gate_ok
    GardamKaplanskyDag.HWGroupAdapter.hw_group_axioms_ok
    GardamKaplanskyDag.HWTorsionFreeGate.hw_torsion_free_ok
    GardamKaplanskyDag.Gardam21UnitWitness.gardam_21_unit_witness_ok

#print axioms target_theorem

end SharpBounds
