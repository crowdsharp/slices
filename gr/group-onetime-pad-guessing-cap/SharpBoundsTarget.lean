import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Group One-Time-Pad Uniform Bit-Guessing Probability Ceiling (Pr[A(m_b · Z) = b] ≤ 1/2) (`group-onetime-pad-guessing-cap`):
    Smallest universal constant C ≥ 1/2 upper-bounding the IND-CPA guessing success probability of a multiplicative one-time pad on any finite group G. -/
def GroupOneTimePadGuessingCapBound (C : ℝ) : Prop :=
  0 < C ∧
  ∀ {G : Type} [Fintype G] [Nonempty G] [Group G] (A : G → Bool) (m0 m1 : G),
    (1 / (2 * (Fintype.card G : ℝ))) *
      (((Finset.univ.filter (fun z : G => A (m0 * z) = false)).card +
        (Finset.univ.filter (fun z : G => A (m1 * z) = true)).card : ℕ) : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : GroupOneTimePadGuessingCapBound (1/2) := by
  classical
  refine ⟨by norm_num,?_⟩
  intro G _ _ _ A m0 m1
  have cnt (c : Bool) (m : G) : (Finset.univ.filter (fun z => A (m*z)=c)).card=(Finset.univ.filter (fun z => A z=c)).card := by
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
    exact Equiv.sum_comp (Equiv.mulLeft m) (fun z => if A z=c then (1:ℕ) else 0)
  have total := Finset.card_filter_add_card_filter_not (s:=(Finset.univ:Finset G)) (fun z => A z=false)
  simp only [Bool.not_eq_false,Finset.card_univ] at total
  rw [cnt,cnt,total]
  have nz : (Fintype.card G:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp <;> norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
