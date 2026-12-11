import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — May's Odd-Electorate Strict-Majority Win Quota (Winning Yes-Votes k ≥ C · (2m + 1) → 1/2) (`mays-odd-jury-majority-quota-ratio`):
    Largest universal constant C ≤ 1/2 such that ∑_{i=1}^{2m+1} v_i > 0 (for v_i ∈ {±1}) implies #{i : v_i = 1} > C · (2m + 1) for all m ∈ ℕ. -/
def MaysOddJuryMajorityQuotaFloor (C : ℝ) : Prop :=
  0 < C ∧
  ∀ (m : ℕ) (v : Fin (2 * m + 1) → ℤ),
    (∀ i : Fin (2 * m + 1), v i = 1 ∨ v i = -1) →
    0 < (∑ i : Fin (2 * m + 1), v i) →
    C * ((2 * m + 1 : ℕ) : ℝ) <
      ((Finset.univ.filter (fun i : Fin (2 * m + 1) => v i = 1)).card : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : MaysOddJuryMajorityQuotaFloor (1/2) := by
  refine ⟨by norm_num,?_⟩
  intro m v valid wins
  have term (i) : v i = (if v i=1 then (2:ℤ) else 0)-1 := by
    rcases valid i with h|h <;> simp [h]
  conv at wins => enter [2,2,i]; rw [term i]
  rw [Finset.sum_sub_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const] at wins
  simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at wins
  have realwin : (0:ℝ)<((Finset.univ.filter (fun i => v i=1)).card:ℝ)*2-((2*m+1:ℕ):ℝ) := by exact_mod_cast wins
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound
