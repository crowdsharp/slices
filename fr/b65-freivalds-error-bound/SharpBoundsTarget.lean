import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fr/b65-freivalds-error-bound/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Core 1D Freivalds witness: for any `a ≠ 0`, `b : ℝ`, at most 1 of `r ∈ {0, 1}` solves `a*r + b = 0`, giving probability `≤ C` (`C = 1/2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a b : ℝ, a ≠ 0 →
    ((((Finset.univ : Finset (Fin 2)).filter (fun r : Fin 2 => a * (r.1 : ℝ) + b = 0)).card : ℝ) / 2) ≤ C

theorem target_bound : target_pred (1/2) := by
  classical
  refine ⟨by norm_num, fun a b ha => ?_⟩
  have hcard : ((Finset.univ : Finset (Fin 2)).filter
    (fun r : Fin 2 => a * (r.val : ℝ) + b = 0)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro r hr s hs
    have hmul : a * (r.val : ℝ) = a * (s.val : ℝ) := by
      linarith only [(Finset.mem_filter.mp hr).2, (Finset.mem_filter.mp hs).2]
    apply Fin.ext
    exact_mod_cast (mul_left_cancel₀ ha hmul)
  have hR : (↑((Finset.univ : Finset (Fin 2)).filter
    (fun r : Fin 2 => a * (r.val : ℝ) + b = 0)).card : ℝ) ≤ 1 := by exact_mod_cast hcard
  linarith only [hR]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
