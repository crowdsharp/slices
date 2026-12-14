import PillaiExponentialDag.Specs
import Mathlib.Basic.Finite.Prod
import Mathlib.Tactic.Ring.RingNF

namespace PillaiExponentialDag.SquaresDifferenceSliceFiniteEliminator

theorem squares_diff_pillai_ok : Specs.SquaresDifferenceSliceFiniteEliminatorSpec := by
  intro c hc
  refine (Set.Finite.prod (Set.finite_le_nat c)
    (Set.Finite.prod (Set.finite_le_nat c)
      (Set.Finite.prod (Set.finite_le_nat 2) (Set.finite_le_nat 2)))).subset ?_
  rintro ⟨a,b,x,y⟩ ⟨h,rfl,rfl⟩
  have he : a^2=b^2+c := h.2.2.2.2
  have hab : b<a := by
    by_contra! hle
    have hpow := Nat.pow_le_pow_left hle 2
    omega
  have hDiff : (a-b)*(a+b)=c := by
    rw [Nat.sub_mul]
    have hleft : a*(a+b)=a^2+a*b := by ring
    have hright : b*(a+b)=b^2+a*b := by ring
    rw [hleft,hright]
    omega
  have hCB : a+b ≤ c := calc
    a+b = 1*(a+b) := (one_mul _).symm
    _ ≤ (a-b)*(a+b) := Nat.mul_le_mul_right _ (by omega)
    _ = c := hDiff
  change a ≤ c ∧ b ≤ c ∧ (2 : ℕ) ≤ 2 ∧ (2 : ℕ) ≤ 2
  exact ⟨by omega, by omega, le_rfl, le_rfl⟩

end PillaiExponentialDag.SquaresDifferenceSliceFiniteEliminator
