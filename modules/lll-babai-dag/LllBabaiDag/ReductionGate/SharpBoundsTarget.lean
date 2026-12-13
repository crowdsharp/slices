import LllBabaiDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

namespace LllBabaiDag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := by
  intro decay top floor n b bstar μ hn horth hsize hexpand hlov z hz
  obtain ⟨m, coeff, hm, hcoords⟩ := top n b bstar μ z hsize hexpand hz
  have hnorm : 0 ≤ ∑ c : Fin n, (bstar m c) ^ 2 :=
    Finset.sum_nonneg fun c _ => sq_nonneg (bstar m c)
  have hfloor := floor n bstar coeff m horth
  simp only [← hcoords] at hfloor
  have hvec : (∑ c : Fin n, (bstar m c) ^ 2) ≤
      ∑ c : Fin n, (∑ i : Fin n, (z i : ℝ) * b i c) ^ 2 := calc
    _ = 1 * (∑ c : Fin n, (bstar m c) ^ 2) := (one_mul _).symm
    _ ≤ (coeff m) ^ 2 * (∑ c : Fin n, (bstar m c) ^ 2) :=
      mul_le_mul_of_nonneg_right hm hnorm
    _ ≤ _ := hfloor
  exact (decay n b bstar μ hn hsize hexpand hlov m).trans
    (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
      hvec hnorm (pow_nonneg (by norm_num) _))

end LllBabaiDag.ReductionGate

#print axioms LllBabaiDag.ReductionGate.reduction_gate_ok
