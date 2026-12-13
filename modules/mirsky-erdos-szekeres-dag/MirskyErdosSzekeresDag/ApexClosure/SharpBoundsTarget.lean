import MirskyErdosSzekeresDag.Specs
import MirskyErdosSzekeresDag.MirskyLongestChainColoringWitness
import MirskyErdosSzekeresDag.ProductFinPigeonholeCollisionAdapter
import MirskyErdosSzekeresDag.ErdosSzekeresMonotoneSubsequenceWitness
import MirskyErdosSzekeresDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  (∀ (n L : ℕ) (ltP : Fin n → Fin n → Bool),
    (∀ u : Fin n, ltP u u = false) →
    (∀ u v w : Fin n, ltP u v = true → ltP v w = true → ltP u w = true) →
    (¬ ∃ c : Fin (L + 1) → Fin n, ∀ i j : Fin (L + 1), i < j → ltP (c i) (c j) = true) →
    ∃ col : Fin n → Fin L, ∀ u v : Fin n, ltP u v = true → col u ≠ col v) ∧
  (∀ (r s : ℕ) (a : Fin (r * s + 1) → ℤ),
    Function.Injective a →
    (∃ f : Fin (r + 1) → Fin (r * s + 1), StrictMono f ∧ StrictMono (a ∘ f)) ∨
    (∃ g : Fin (s + 1) → Fin (r * s + 1), StrictMono g ∧ StrictAnti (a ∘ g)))

example : target_conjecture = MirskyErdosSzekeresDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
MirskyErdosSzekeresDag.ReductionGate.reduction_gate_ok
    MirskyErdosSzekeresDag.MirskyLongestChainColoringWitness.mirsky_chain_coloring_ok
    MirskyErdosSzekeresDag.ErdosSzekeresMonotoneSubsequenceWitness.erdos_szekeres_mono_ok

end SharpBounds
