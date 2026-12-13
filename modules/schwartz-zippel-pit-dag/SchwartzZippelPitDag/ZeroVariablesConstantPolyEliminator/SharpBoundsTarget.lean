import SchwartzZippelPitDag.Specs
import Mathlib.Algebra.MvPolynomial.Equiv

open scoped Classical

namespace SchwartzZippelPitDag.ZeroVariablesConstantPolyEliminator


theorem zero_vars_sz_ok : SchwartzZippelPitDag.Specs.ZeroVariablesConstantPolyEliminatorSpec := by
  classical
  intro d P S hP
  have hconst : ∃ a : ℝ, P = MvPolynomial.C a := by
    let e := MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)
    exact ⟨e P, by simpa only [e, MvPolynomial.isEmptyRingEquiv_symm_apply] using (e.symm_apply_apply P).symm⟩
  obtain ⟨a, rfl⟩ := hconst
  have ha : a ≠ 0 := by
    intro h
    exact hP (by simp [h])
  simp [ha]

end SchwartzZippelPitDag.ZeroVariablesConstantPolyEliminator
