import MaysTheoremDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace MaysTheoremDag.PositiveMajorityWitness
open MaysTheoremDag.Specs
theorem positive_majority_ok : PositiveMajorityWitnessSpec := by
  intro n v hv hpositive
  have reduce (m : ℕ) : ∀ (w : Fin n → ℤ), IsTernaryProfile w → (∑ i : Fin n, w i) = (m : ℤ) →
      ∃ u : Fin n → ℤ, IsTernaryProfile u ∧ (∑ i : Fin n, u i) = 0 ∧
        (∀ i : Fin n, u i ≤ w i) ∧ (m ≠ 0 → ∃ i : Fin n, u i < w i) := by
    induction m with
    | zero =>
      intro w hw hsum
      exact ⟨w, hw, hsum, fun _ => le_rfl, fun h => False.elim (h rfl)⟩
    | succ m ih =>
      intro w hw hsum
      have hex : ∃ i : Fin n, 0 < w i := by
        apply Classical.byContradiction
        intro h
        have hnonpos : (∑ j : Fin n, w j) ≤ 0 :=
          Finset.sum_nonpos (fun j _ => le_of_not_gt (fun hlt => h ⟨j, hlt⟩))
        omega
      obtain ⟨i, hi⟩ := hex
      have hi' : w i = 1 := by
        have h := hw i
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        omega
      let z := Function.update w i 0
      have hz : IsTernaryProfile z := by
        intro j
        by_cases hj : j = i
        · subst j
          simp [z]
        · simpa [z, Function.update_of_ne hj] using hw j
      have hsumz : (∑ j : Fin n, z j) = (m : ℤ) := by
        change (∑ j : Fin n, Function.update w i 0 j) = _
        rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase, zero_add]
        have h := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
        omega
      obtain ⟨u, hu, hzero, hule, _⟩ := ih z hz hsumz
      have hzw (j : Fin n) : z j ≤ w j := by
        by_cases hj : j = i
        · subst j
          simp [z, hi']
        · simp [z, Function.update_of_ne hj]
      have hzlt : z i < w i := by simp [z, hi']
      exact ⟨u, hu, hzero, fun j => (hule j).trans (hzw j), fun _ => ⟨i, (hule i).trans_lt hzlt⟩⟩
  let m := (∑ i : Fin n, v i).toNat
  have hm : (m : ℤ) = ∑ i : Fin n, v i := Int.toNat_of_nonneg hpositive.le
  obtain ⟨u, hu, hzero, hle, hlt⟩ := reduce m v hv hm.symm
  exact ⟨u, hu, hzero, hle, hlt (by omega)⟩
#print axioms positive_majority_ok
end MaysTheoremDag.PositiveMajorityWitness
