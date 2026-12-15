import MissingMoore57Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open scoped Classical

namespace MissingMoore57Dag.MooreVertexCountQuadraticIdentityWitness


theorem moore_vertex_count_d2_plus_1_ok : MissingMoore57Dag.Specs.MooreVertexCountQuadraticIdentityWitnessSpec := by
  intro n d adj hn h
  classical
  obtain ⟨hdiag, hsym, hdeg, htrue, hfalse⟩ := h
  let u : Fin n := ⟨0, by omega⟩
  let b (v w : Fin n) : ℕ := if adj v w = true then 1 else 0
  have hrow (v : Fin n) : (∑ w : Fin n, b v w) = d := by
    simpa [b] using hdeg v
  have hproduct (v w : Fin n) :
      b u w * b w v = if adj u w = true ∧ adj v w = true then 1 else 0 := by
    simp only [b, hsym w v]
    split <;> split <;> simp_all
  let c (v : Fin n) := (∑ w : Fin n, b u w * b w v) + b u v
  have hcommon (v : Fin n) :
      (∑ w : Fin n, b u w * b w v) =
        (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card := by
    simp [hproduct]
  have hentry (v : Fin n) : c v = if v = u then d else 1 := by
    by_cases hv : v = u
    · subst v
      simp only [c, hcommon, b, hdiag, Bool.false_eq_true, ite_false, add_zero, ite_true,
        and_self, eq_self]
      exact hdeg u
    · have huv : u ≠ v := Ne.symm hv
      by_cases hadj : adj u v = true
      · rw [show c v = _ + b u v from rfl, hcommon, htrue u v huv hadj]
        simp [b, hadj, hv]
      · rw [show c v = _ + b u v from rfl, hcommon,
          hfalse u v huv (Bool.eq_false_iff.mpr hadj)]
        simp [b, hadj, hv]
  have htotal : (∑ v : Fin n, c v) = d * d + d := by
    change (∑ v : Fin n, ((∑ w : Fin n, b u w * b w v) + b u v)) = _
    rw [Finset.sum_add_distrib, hrow]
    congr 1
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hrow, ← Finset.sum_mul, hrow]
  have hexact : (∑ v : Fin n, c v) = (n - 1) + d := by
    rw [← Finset.sum_erase_add _ c (Finset.mem_univ u)]
    simp only [hentry]
    have hall : ∀ v ∈ (Finset.univ : Finset (Fin n)).erase u, (if v = u then d else 1) = (1 : ℕ) :=
      fun _ hv => ite_eq_right (Finset.mem_erase.mp hv).1
    rw [Finset.sum_congr rfl hall]
    simp [Finset.card_erase_of_mem (Finset.mem_univ u)]
  rw [htotal] at hexact
  rw [pow_two]
  omega

end MissingMoore57Dag.MooreVertexCountQuadraticIdentityWitness
