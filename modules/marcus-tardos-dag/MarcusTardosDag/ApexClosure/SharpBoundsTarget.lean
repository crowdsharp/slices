import MarcusTardosDag.Specs
import MarcusTardosDag.BlockContractionAdapter
import MarcusTardosDag.WideTallPigeonholeWitness
import MarcusTardosDag.NarrowBlockDecompositionAdapter
import MarcusTardosDag.ReductionGate

open scoped Classical

namespace SharpBounds

def avoidsPerm {n k : ℕ} (A : Fin n → Fin n → Bool) (π : Equiv.Perm (Fin k)) : Prop :=
  ¬ ∃ (r c : Fin k → Fin n),
    StrictMono r ∧ StrictMono c ∧
    ∀ i : Fin k, A (r i) (c (π i)) = true

def target_conjecture : Prop :=
  ∀ (k : ℕ), 1 ≤ k →
    ∀ (π : Equiv.Perm (Fin k)) (n : ℕ) (A : Fin n → Fin n → Bool),
      avoidsPerm A π →
      (Finset.univ.filter (fun p : Fin n × Fin n => A p.1 p.2 = true)).card ≤
        2 * (k ^ 4) * Nat.choose (k ^ 2) k * n

theorem target_theorem : target_conjecture :=
  MarcusTardosDag.ReductionGate.reduction_gate_ok
    MarcusTardosDag.BlockContractionAdapter.block_contraction_ok
    MarcusTardosDag.WideTallPigeonholeWitness.wide_tall_pigeonhole_ok
    MarcusTardosDag.NarrowBlockDecompositionAdapter.narrow_block_decomp_ok

#print axioms target_theorem

end SharpBounds
