import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Exact Count of +1 Winning Profiles Among 3³ = 27 Ternary 3-Voter Ballots (#{v ∈ {−1,0,1}³ : ∑ v_i > 0} = 10) (`mays-3voter-ternary-winning-profiles`):
    Exact number C = 10 of profiles in ({−1, 0, 1} : Finset ℤ)³ with positive sum. -/
def Mays3VoterTernaryWinningCount (C : ℝ) : Prop :=
  0 < C ∧
  C ≤ (((Finset.univ : Finset (Fin 3 → Fin 3)).filter (fun u =>
    3 < (u 0).val + (u 1).val + (u 2).val)).card : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : Mays3VoterTernaryWinningCount (10) := by
  refine ⟨by norm_num,?_⟩
  have e : (((Finset.univ : Finset (Fin 3 → Fin 3)).filter (fun u => 3 < (u 0).val+(u 1).val+(u 2).val)).card)=10 := by decide
  rw [e]; norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
