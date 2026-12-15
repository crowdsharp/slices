import LinnikQuadraticApDag.Specs
import Mathlib.Order.Interval.Finset.Nat

namespace LinnikQuadraticApDag.SmallModuliLinnikShard12

private theorem table :
    ∀ q ∈ Finset.Icc 2 12, ∀ r ∈ Finset.range q, Nat.gcd r q = 1 →
      ∃ p ∈ Finset.range 60, Nat.Prime p ∧ p % q = r ∧ 9 * p ≤ 7 * q ^ 2 := by
  decide

theorem small_moduli_linnik_12_ok : Specs.SmallModuliLinnikShard12Spec := by
  intro q r hq hq12 _ hr hg
  obtain ⟨p, _, hp, hmod, hbound⟩ := table q (Finset.mem_Icc.mpr ⟨hq, hq12⟩)
    r (Finset.mem_range.mpr hr) hg
  refine ⟨p, hp, hmod.trans (Nat.mod_eq_of_lt hr).symm, ?_⟩
  have hcast : (9 : ℝ) * p ≤ 7 * (q : ℝ)^2 := by exact_mod_cast hbound
  linarith only [hcast, sq_nonneg (q : ℝ)]

end LinnikQuadraticApDag.SmallModuliLinnikShard12
