import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Ladder Graph Spanning Trees τ(L_16) (ladder P_16 □ K₂). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((2 + Real.sqrt 3) ^ 16 - (2 - Real.sqrt 3) ^ 16) / (2 * Real.sqrt 3)

end SharpBounds

namespace SharpBounds
private theorem evalConjugate (z : ℝ) (hz : z^2 = 3) :
    (2 + z)^16 = 708158977 + 408855776*z := by
  have step (u v : ℝ) : (u+v*z)*(2+z) = (2*u+3*v)+(u+2*v)*z := by
    linear_combination v * hz
  have h0 : (2 + z)^0 = 1 + 0*z := by ring
  have h1 : (2 + z)^1 = 2 + 1*z := by
    rw [pow_succ, h0, step]
    ring
  have h2 : (2 + z)^2 = 7 + 4*z := by
    rw [pow_succ, h1, step]
    ring
  have h3 : (2 + z)^3 = 26 + 15*z := by
    rw [pow_succ, h2, step]
    ring
  have h4 : (2 + z)^4 = 97 + 56*z := by
    rw [pow_succ, h3, step]
    ring
  have h5 : (2 + z)^5 = 362 + 209*z := by
    rw [pow_succ, h4, step]
    ring
  have h6 : (2 + z)^6 = 1351 + 780*z := by
    rw [pow_succ, h5, step]
    ring
  have h7 : (2 + z)^7 = 5042 + 2911*z := by
    rw [pow_succ, h6, step]
    ring
  have h8 : (2 + z)^8 = 18817 + 10864*z := by
    rw [pow_succ, h7, step]
    ring
  have h9 : (2 + z)^9 = 70226 + 40545*z := by
    rw [pow_succ, h8, step]
    ring
  have h10 : (2 + z)^10 = 262087 + 151316*z := by
    rw [pow_succ, h9, step]
    ring
  have h11 : (2 + z)^11 = 978122 + 564719*z := by
    rw [pow_succ, h10, step]
    ring
  have h12 : (2 + z)^12 = 3650401 + 2107560*z := by
    rw [pow_succ, h11, step]
    ring
  have h13 : (2 + z)^13 = 13623482 + 7865521*z := by
    rw [pow_succ, h12, step]
    ring
  have h14 : (2 + z)^14 = 50843527 + 29354524*z := by
    rw [pow_succ, h13, step]
    ring
  have h15 : (2 + z)^15 = 189750626 + 109552575*z := by
    rw [pow_succ, h14, step]
    ring
  have h16 : (2 + z)^16 = 708158977 + 408855776*z := by
    rw [pow_succ, h15, step]
    ring
  exact h16

private theorem count_le : (408855776 : ℝ) ≤ ((2 + Real.sqrt 3)^16 -
    (2 - Real.sqrt 3)^16) / (2 * Real.sqrt 3) := by
  have h : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hp := evalConjugate _ h
  have hm := evalConjugate (-Real.sqrt 3) (by simpa only [neg_sq] using h)
  apply le_of_eq
  apply (eq_div_iff (by positivity)).2
  rw [sub_eq_add_neg (2 : ℝ) (Real.sqrt 3), hp, hm]
  ring

theorem target_bound : target_pred (408855776) := count_le
end SharpBounds

#print axioms SharpBounds.target_bound
