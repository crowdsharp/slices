import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-turan-c4-vertex-edge`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: C_4-Free Extremal Graph Frontier: Vertices n vs. Edge Ratio e / n^(3/2) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  4 ≤ x ∧ 0 < y ∧ ∃ (n : ℕ) (adj : Fin n → Fin n → Bool), 4 ≤ n ∧ x ≤ (n : ℝ) ∧ (∀ u, adj u u = false) ∧ (∀ u v, adj u v = adj v u) ∧ (¬ ∃ a b c d : Fin n, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ adj a b = true ∧ adj b c = true ∧ adj c d = true ∧ adj d a = true) ∧ 2 * y * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ ((Finset.univ.filter (fun p : Fin n × Fin n => adj p.1 p.2 = true)).card : ℝ)

/-- Adjacency masks for the orthogonal polarity graph of PG(2,5).
    Vertices are (1,a,b), (0,1,a), and (0,0,1), in that order, with coordinates
    in ascending order. Distinct vertices are adjacent when their dot product
    is zero modulo five. -/
private def polarityMasks : Fin 31 → ℕ :=
  ![2113929216, 50872848, 37884032, 42213632, 35719234,
    1106247680, 537989392, 135531012, 269631560, 68690050,
    1073772544, 270795920, 545784900, 71370248, 151127298,
    1074724864, 138453072, 69255428, 553683080, 276861442,
    1073742816, 75630640, 285286436, 136843304, 541343778,
    1073741855, 539107841, 8470657, 4720897, 84152385,
    34636833]

private def polarityAdj (u v : Fin 31) : Bool :=
  (polarityMasks u).testBit v.val

private theorem polarity_loopless : ∀ u, polarityAdj u u = false := by
  decide +kernel

private theorem polarity_symmetric : ∀ u v, polarityAdj u v = polarityAdj v u := by
  decide +kernel

private def commonNeighbors (u v : Fin 31) : Finset (Fin 31) :=
  Finset.univ.filter (fun w => polarityAdj u w = true ∧ polarityAdj v w = true)

private theorem commonNeighbors_small (u v : Fin 31) (h : u ≠ v) :
    (commonNeighbors u v).card ≤ 1 := by
  revert v
  fin_cases u <;> decide +kernel

private theorem polarity_no_cycle :
    ¬ ∃ a b c d : Fin 31, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
      c ≠ d ∧ polarityAdj a b = true ∧ polarityAdj b c = true ∧
      polarityAdj c d = true ∧ polarityAdj d a = true := by
  rintro ⟨a, b, c, d, _, hac, _, _, hbd, _, hab, hbc, hcd, hda⟩
  have hb : b ∈ commonNeighbors a c :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, (polarity_symmetric c b).trans hbc⟩
  have hd : d ∈ commonNeighbors a c :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (polarity_symmetric a d).trans hda, hcd⟩
  exact hbd ((Finset.card_le_one.1 (commonNeighbors_small a c hac)) b hb d hd)

private theorem polarity_card :
    (Finset.univ.filter (fun p : Fin 31 × Fin 31 => polarityAdj p.1 p.2 = true)).card = 180 := by
  decide +kernel

theorem target_point : pareto_pred (31) (13/25) := by
  refine ⟨by norm_num, by norm_num, 31, polarityAdj, by decide, by norm_num,
    polarity_loopless, polarity_symmetric, polarity_no_cycle, ?_⟩
  rw [polarity_card]
  change 2 * (13 / 25 : ℝ) * (31 : ℝ) ^ ((3 : ℝ) / 2) ≤ 180
  have he : ((3 : ℝ) / 2) = 1 + 1 / 2 := by norm_num
  rw [he, Real.rpow_add (by norm_num : (0 : ℝ) < 31), Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hs : √(31 : ℝ) ≤ 223/40 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  calc
    2 * (13 / 25 : ℝ) * (31 * √(31 : ℝ)) ≤ 2 * (13 / 25 : ℝ) * (31 * (223 / 40)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by norm_num)) (by norm_num)
    _ ≤ 180 := by norm_num

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
