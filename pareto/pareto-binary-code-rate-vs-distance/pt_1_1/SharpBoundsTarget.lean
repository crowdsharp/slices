import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Binary Error-Correcting Code Relative Distance δ = d/n vs. Rate R = (log₂ M)/n (`pareto-binary-code-rate-vs-distance`):
    2D constructive rate vs. relative minimum Hamming distance Pareto frontier for binary block codes (1 ≤ n ≤ 32). -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧
  ∃ (n M d : ℕ) (code : Fin M → Fin n → Bool),
    1 ≤ n ∧ n ≤ 32 ∧ 2 ≤ M ∧ 1 ≤ d ∧
    (∀ i j : Fin M, i ≠ j →
      d ≤ ((Finset.univ.filter (fun k : Fin n => code i k ≠ code j k)).card)) ∧
    x ≤ (d : ℝ) / (n : ℝ) ∧
    y ≤ (Real.log (M : ℝ) / Real.log 2) / (n : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (1) (1) := by
  let code (i : Fin 2) (_ : Fin 1) := decide (i=1)
  refine ⟨zero_lt_one,zero_lt_one,1,2,1,code,by decide,by decide,by decide,by decide,?_,by norm_num,?_⟩
  · decide +kernel
  · norm_num [div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
