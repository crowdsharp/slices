import GrahamPollakDag.Specs
namespace GrahamPollakDag.ReductionGate
open GrahamPollakDag.Specs
theorem reduction_gate_ok : ReductionGateSpec := by
  intro quadratic kernel positive n m hn A B hpartition
  by_contra! hmn
  classical
  let M : Fin (m + 1) → Fin n → ℝ :=
    Fin.cases (fun _ => 1) (fun r u => if u ∈ A r then 1 else 0)
  obtain ⟨x, hx, hkernel⟩ := kernel (m + 1) n M (by omega)
  have hsum : (∑ u : Fin n, x u) = 0 := by
    simpa [M] using hkernel 0
  have hpart (r : Fin m) : (∑ u ∈ A r, x u) = 0 := by
    have h := hkernel r.succ
    simp only [M, Fin.cases_succ, ite_mul, one_mul, zero_mul] at h
    rw [← Finset.sum_filter] at h
    simpa using h
  have hm_zero : (∑ r : Fin m, (∑ u ∈ A r, x u) * (∑ v ∈ B r, x v)) = 0 :=
    Finset.sum_eq_zero (fun r _ => by rw [hpart r, zero_mul])
  have h := quadratic n m A B hpartition x
  rw [hsum, zero_pow (by decide), hm_zero, mul_zero, add_zero] at h
  exact (ne_of_gt (positive n x hx)) h.symm
#print axioms reduction_gate_ok
end GrahamPollakDag.ReductionGate
