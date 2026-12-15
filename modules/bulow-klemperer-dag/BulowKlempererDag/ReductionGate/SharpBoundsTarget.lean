import BulowKlempererDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace BulowKlempererDag.ReductionGate

theorem reduction_gate_ok : BulowKlempererDag.Specs.ReductionGateSpec := by
  classical
  intro convex split tower N m hN _ φ p hp hsum hmean
  let lastPayoff (prof : Fin (N + 1) → Fin m) :=
    (Finset.univ.image (fun i => φ (prof i))).max'
      (Finset.image_nonempty.mpr ⟨⟨0, Nat.zero_lt_succ N⟩, Finset.mem_univ _⟩)
  let oldPayoff (prof : Fin N → Fin m) :=
    (Finset.univ.image (fun i => φ (prof i))).max'
      (Finset.image_nonempty.mpr ⟨⟨0, hN⟩, Finset.mem_univ _⟩)
  change (∑ prof : Fin N → Fin m, (∏ i, p (prof i)) * max 0 (oldPayoff prof)) ≤
    ∑ prof : Fin (N + 1) → Fin m, (∏ i, p (prof i)) * lastPayoff prof
  rw [tower N m p lastPayoff]
  refine Finset.sum_le_sum (fun prof _ =>
    mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg (fun i _ => hp (prof i))))
  have hlast (t : Fin m) : lastPayoff (Fin.snoc prof t) = max (oldPayoff prof) (φ t) := by
    simpa only [lastPayoff, oldPayoff, Fin.snoc_castSucc, Fin.snoc_last] using
      split N m hN φ (Fin.snoc prof t)
  simp only [hlast]
  exact convex m φ p (oldPayoff prof) hp hsum hmean

end BulowKlempererDag.ReductionGate
