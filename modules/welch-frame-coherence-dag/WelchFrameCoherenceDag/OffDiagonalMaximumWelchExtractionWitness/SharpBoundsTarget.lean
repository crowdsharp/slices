import WelchFrameCoherenceDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace WelchFrameCoherenceDag.OffDiagonalMaximumWelchExtractionWitness

/- Adapts the off-diagonal extraction from the albenweeks lemma #5809. -/
theorem off_diag_welch_max_ok : Specs.OffDiagonalMaximumWelchExtractionWitnessSpec := by
  classical
  intro d N F hd hN diag bound
  have nd : (d:ℝ) < N := by exact_mod_cast hN
  have dp : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have np : 1<(N:ℝ) := by exact_mod_cast (show 1<N by omega)
  let q : ℝ := ((N:ℝ)-d)/(d*((N:ℝ)-1))
  by_contra! fail
  have row (i : Fin N) : ∑ j, F i j < 1+((N:ℝ)-1)*q := by
    let t := (Finset.univ : Finset (Fin N)).erase i
    have hcard : (t.card:ℝ) = (N:ℝ)-1 := by
      simp [t,Finset.card_erase_of_mem,Nat.cast_sub (by omega : 1 ≤ N)]
    have ne : t.Nonempty := Finset.card_pos.mp (by exact_mod_cast (show (0:ℝ)<t.card by linarith))
    have hh : (∑ j∈t,F i j) < ∑ _j∈t,q :=
      Finset.sum_lt_sum_of_nonempty ne (fun j hj => fail i j (Finset.ne_of_mem_erase hj).symm)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),diag]
    simpa [Finset.sum_const,nsmul_eq_mul,t,Nat.cast_sub (by omega : 1 ≤ N)] using add_lt_add_left hh 1
  have un : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  have total := Finset.sum_lt_sum_of_nonempty un (fun i _ => row i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  have eq : (N:ℝ)*(1+(N-1)*q)=N^2/d := by
    dsimp [q]
    field_simp [ne_of_gt dp,ne_of_gt (sub_pos.mpr np)]
    ring
  linarith

#print axioms off_diag_welch_max_ok
end WelchFrameCoherenceDag.OffDiagonalMaximumWelchExtractionWitness
