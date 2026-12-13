import Mathlib.Analysis.Real.Sqrt
import BorsukDim4PartitionDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace BorsukDim4PartitionDag.RegularFourSimplexFivePiecesLowerWitness


theorem regular_4simplex_borsuk_ok : BorsukDim4PartitionDag.Specs.RegularFourSimplexFivePiecesLowerWitnessSpec := by
  let b := Real.sqrt (1 / 2 : ℝ)
  let t := (1 + Real.sqrt 5) / 4
  let v : Fin 5 → Fin 4 → ℝ :=
    ![![b,0,0,0], ![0,b,0,0], ![0,0,b,0], ![0,0,0,b], ![b*t,b*t,b*t,b*t]]
  have hb : b ^ 2 = 1 / 2 := Real.sq_sqrt (by positivity)
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have ht : 4 * t ^ 2 - 2 * t = 1 := by dsimp [t]; nlinarith only [h5]
  have hv (i j : Fin 5) (hne : i ≠ j) :
      (∑ a : Fin 4, ((v i a - v j a) ^ 2)) = 1 := by
    fin_cases i <;> fin_cases j <;>
      first | exact (hne rfl).elim |
        (simp [v, Fin.sum_univ_succ]; nlinarith only [hb, ht, congrArg (· * b ^ 2) ht,
          congrArg (· * t ^ 2) hb, congrArg (· * t) hb])
  refine ⟨v, hv, ?_⟩
  rintro ⟨r, part, hr0, hr1, h⟩
  have hf : ¬ Function.Injective (fun i => part (v i)) := by
    intro hi
    have hc := Fintype.card_le_of_injective _ hi
    simp at hc
  obtain ⟨i, j, hpart, he⟩ := Function.not_injective_iff.mp hf
  have hh := h i j hpart
  rw [hv i j he] at hh
  nlinarith only [hh, mul_pos (sub_pos.mpr hr1) (by linarith only [hr0] : 0 < 1 + r)]

end BorsukDim4PartitionDag.RegularFourSimplexFivePiecesLowerWitness
