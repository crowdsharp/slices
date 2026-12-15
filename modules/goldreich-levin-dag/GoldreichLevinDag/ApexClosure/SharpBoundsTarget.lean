import GoldreichLevinDag.Specs
import GoldreichLevinDag.WalshCharacterOrthogonalityAdapter
import GoldreichLevinDag.BooleanParsevalWitness
import GoldreichLevinDag.HeavySpectrumMarkovAdapter
import GoldreichLevinDag.ReductionGate

open scoped Classical

namespace SharpBounds

noncomputable def walshCoeff {n : ℕ} (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  (1 / (2 ^ n : ℝ)) * Finset.univ.sum (fun r : Fin n → Bool =>
    g r * (if ((Finset.univ.filter (fun i : Fin n => x i && r i)).card % 2 = 1) then (-1 : ℝ) else 1))

def target_conjecture : Prop :=
  ∀ (n : ℕ) (g : (Fin n → Bool) → ℝ) (ε : ℝ),
    0 < ε →
    (∀ r : Fin n → Bool, |g r| ≤ 1) →
    ((Finset.univ.filter (fun x : Fin n → Bool => 2 * ε ≤ |walshCoeff g x|)).card : ℝ) ≤
      1 / (4 * ε ^ 2)

theorem target_theorem : target_conjecture :=
  GoldreichLevinDag.ReductionGate.reduction_gate_ok
    GoldreichLevinDag.WalshCharacterOrthogonalityAdapter.walsh_orthogonality_ok
    GoldreichLevinDag.BooleanParsevalWitness.boolean_parseval_ok
    GoldreichLevinDag.HeavySpectrumMarkovAdapter.heavy_spectrum_markov_ok

#print axioms target_theorem

end SharpBounds
