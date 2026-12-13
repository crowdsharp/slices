import LeviHadwigerIlluminationDag.Specs
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

open scoped Classical

namespace LeviHadwigerIlluminationDag.AxisParallelBoxTwoPowDEliminator


theorem axis_box_2pow_d_cover_ok : LeviHadwigerIlluminationDag.Specs.AxisParallelBoxTwoPowDEliminatorSpec := by
  intro d a b _ hab K
  have hK : K = Set.univ.pi (fun j => Set.Icc (a j) (b j)) := by
    ext x
    constructor
    · intro hx
      apply Set.mem_univ_pi.mpr
      intro j
      exact hx j
    · intro hx j
      exact Set.mem_univ_pi.mp hx j
  have hInt : interior K = Set.univ.pi (fun j => Set.Ioo (a j) (b j)) := by
    rw [hK, interior_pi_set (Set.finite_univ)]
    simp only [interior_Icc]
  let S := Fin d → Bool
  have hsize : Fintype.card S = 2 ^ d := by simp [S]
  let E := (Fintype.equivFinOfCardEq hsize).symm
  let t : Fin (2^d) → Fin d → ℝ :=
    fun i j => if E i j then (b j-a j)/3 else -(b j-a j)/3
  refine ⟨2^d,t,le_rfl,?_⟩
  intro x hx
  let mask : S := fun j => decide ((a j + b j)/2 < x j)
  refine ⟨E.symm mask, ?_⟩
  rw [hInt]
  apply Set.mem_univ_pi.mpr
  intro j
  have hbox : a j ≤ x j ∧ x j ≤ b j := hx j
  have hwidth := hab j
  change x j - (if E (E.symm mask) j then (b j-a j)/3 else -(b j-a j)/3) ∈ Set.Ioo (a j) (b j)
  rw [E.apply_symm_apply]
  by_cases h : (a j+b j)/2 < x j
  · simp only [mask, decide_eq_true_eq, ite_eq_left h, Set.mem_Ioo]
    constructor <;> linarith [hbox.1,hbox.2]
  · simp only [mask, decide_eq_true_eq, ite_eq_right h, Set.mem_Ioo]
    constructor <;> linarith [hbox.1,hbox.2]

end LeviHadwigerIlluminationDag.AxisParallelBoxTwoPowDEliminator
