import RaoBlackwellDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace RaoBlackwellDag.ZeroMassFiberAdapter


theorem zero_mass_fiber_ok : RaoBlackwellDag.Specs.ZeroMassFiberAdapterSpec := by
  classical
  intro Om Sig _ _ p delta S hp
  constructor
  · intro x y hxy
    unfold Specs.fiberCondMean
    rw [hxy]
  · intro s
    let fib : Finset Om := Finset.univ.filter (fun y : Om => S y = s)
    let mass : ℝ := fib.sum p
    let total : ℝ := fib.sum (fun y => delta y * p y)
    change (∑ y ∈ fib, Specs.fiberCondMean p delta S y * p y) = total
    have hmean (y : Om) (hy : y ∈ fib) :
        Specs.fiberCondMean p delta S y = if mass = 0 then 0 else total / mass := by
      have hSy := (Finset.mem_filter.mp hy).2
      unfold Specs.fiberCondMean
      rw [hSy]
    calc
      _ = ∑ y ∈ fib, (if mass = 0 then 0 else total / mass) * p y :=
        Finset.sum_congr rfl fun y hy => by rw [hmean y hy]
      _ = (if mass = 0 then 0 else total / mass) * mass := (Finset.mul_sum _ _ _).symm
      _ = total := by
        by_cases hm : mass = 0
        · have hz (y : Om) (hy : y ∈ fib) : p y = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hp x)).1 hm y hy
          have htotal : total = 0 := Finset.sum_eq_zero fun y hy => by rw [hz y hy, mul_zero]
          simp [hm, htotal]
        · rw [ite_eq_right hm, div_mul_cancel₀ _ hm]

end RaoBlackwellDag.ZeroMassFiberAdapter
