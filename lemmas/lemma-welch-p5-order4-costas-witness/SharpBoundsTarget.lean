import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Int.Defs

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Welch Primitive-Root Order-4 Costas Array Witness (p = 5, g = 2 Yields All C(4, 2) = 6 Distinct Vectors) (`lemma-welch-p5-order4-costas-witness`): Certifies the Welch logarithmic Costas construction π(x) = (2^x mod 5) − 1 on Fin 4 ([0, 1, 3, 2]), achieving all 6 distinct displacement vectors. -/
def lemma_welch_p5_order4_costas_witness_spec : Prop :=
  ∃ π : Fin 4 → Fin 4,
    Function.Bijective π ∧
    ((Finset.univ.filter (fun ij : Fin 4 × Fin 4 => ij.1 < ij.2)).image
      (fun ij => (ij.2.val - ij.1.val, (π ij.2 : ℤ) - (π ij.1 : ℤ)))).card = 6

theorem target_lemma : lemma_welch_p5_order4_costas_witness_spec := by
  let p : Fin 4 → Fin 4 := fun i => match i.val with
    | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2
  refine ⟨p,⟨?_,?_⟩,?_⟩ <;> decide

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
