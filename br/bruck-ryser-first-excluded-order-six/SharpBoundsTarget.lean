import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Bruck–Ryser Non-Sum-of-Two-Squares Obstruction: Smallest Arithmetic Non-Prime-Power Excluded Order (q = C = 6) (`bruck-ryser-first-excluded-order-six`):
    Exact order C = 6 where x^2 + y^2 = C * z^2 admits no non-zero integer solution (Bruck-Ryser q = 6 obstruction). -/
def BruckRyserFirstExcludedOrderSixBound (C : ℝ) : Prop :=
  C ≤ 6 ∧
  ∃ q : ℕ, q = 6 ∧ C ≤ (q : ℝ) ∧
    ∀ x y z : ℤ, x ^ 2 + y ^ 2 = (q : ℤ) * (z ^ 2) → x = 0 ∧ y = 0 ∧ z = 0

end SharpBounds

namespace SharpBounds

private theorem zeroSix (b : ℕ) (x y z : ℤ) (hb : z.natAbs = b)
    (eqn : x^2 + y^2 = 6*z^2) : x=0 ∧ y=0 ∧ z=0 := by
  induction b using Nat.strong_induction_on generalizing x y z with
  | ind b ih =>
    by_cases hz : z = 0
    · subst z
      simp only [zero_pow (by decide : 2 ≠ 0),mul_zero] at eqn
      exact ⟨by nlinarith [sq_nonneg y,sq_nonneg x],by nlinarith [sq_nonneg x,sq_nonneg y],rfl⟩
    have hmod := congrArg (fun a : ℤ => (a : ZMod 3)) eqn
    push_cast at hmod
    have char : (6 : ZMod 3) = 0 := by decide
    rw [char, zero_mul] at hmod
    have sq3 : ∀ a b : ZMod 3, a^2+b^2=0 → a=0 ∧ b=0 := by decide
    obtain ⟨hx, hy⟩ := sq3 _ _ hmod
    obtain ⟨a, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp hx
    obtain ⟨c, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y 3).mp hy
    change (3*a)^2+(3*c)^2=6*z^2 at eqn
    have hdiv : 2*z^2 = 3*(a^2+c^2) := by nlinarith only [eqn]
    have hc := congrArg (fun t : ℤ => (t : ZMod 3)) hdiv
    push_cast at hc
    have force : ∀ t s : ZMod 3, 2*t^2 = 3*s → t=0 := by decide
    obtain ⟨d,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 3).mp (force _ _ hc)
    have hs : d.natAbs < b := by
      rw [← hb,Int.natAbs_mul]
      have hp : d.natAbs ≠ 0 := by
        intro hd
        exact hz (by simp [Int.natAbs_eq_zero.mp hd])
      change d.natAbs < 3*d.natAbs
      omega
    change (3*a)^2+(3*c)^2=6*(3*d)^2 at eqn
    have smaller : a^2+c^2=6*d^2 := by nlinarith only [eqn]
    obtain ⟨rfl,rfl,rfl⟩ := ih d.natAbs hs a c d rfl smaller
    simp

theorem target_bound : BruckRyserFirstExcludedOrderSixBound (6) := by
  refine ⟨le_rfl,6,rfl,by norm_num,?_⟩
  intro x y z h
  exact zeroSix z.natAbs x y z rfl h
end SharpBounds

#print axioms SharpBounds.target_bound
