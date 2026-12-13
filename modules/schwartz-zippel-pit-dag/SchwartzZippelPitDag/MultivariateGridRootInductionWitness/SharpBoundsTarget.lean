import SchwartzZippelPitDag.Specs
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Tactic.FieldSimp

open scoped Classical

namespace SchwartzZippelPitDag.MultivariateGridRootInductionWitness


theorem multivar_sz_ind_ok : SchwartzZippelPitDag.Specs.MultivariateGridRootInductionWitnessSpec := by
  classical
  intro n d P S hP hdeg hS
  cases n with
  | zero =>
    let e := MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)
    have hconst : P = MvPolynomial.C (e P) := by
      simpa only [e, MvPolynomial.isEmptyRingEquiv_symm_apply] using (e.symm_apply_apply P).symm
    have ha : e P ≠ 0 := by
      intro h
      exact hP (hconst.trans (by rw [h, map_zero]))
    rw [hconst]
    simp only [MvPolynomial.eval_C, ha, Finset.filter_false, Finset.card_empty, Nat.zero_le]
  | succ n =>
    let A := (Finset.univ : Finset (Fin (n + 1) → {x // x ∈ S})).filter
      (fun s => MvPolynomial.eval (fun i => (s i).val) P = 0)
    let B := (Fintype.piFinset (fun _ : Fin (n + 1) => S)).filter
      (fun s => MvPolynomial.eval s P = 0)
    have hcard : A.card = B.card := by
      apply Finset.card_bij (fun s _ i => (s i).val)
      · intro s hs
        exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => (s i).property),
          (Finset.mem_filter.mp hs).2⟩
      · intro s _ t _ he
        exact funext (fun i => Subtype.ext (congrFun he i))
      · intro s hs
        have h := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hs).1
        let t (i : Fin (n + 1)) : {x // x ∈ S} := ⟨s i, h i⟩
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩, rfl⟩
    have hc : 0 < (S.card : ℚ≥0) := by exact_mod_cast hS
    have h := MvPolynomial.schwartz_zippel_totalDegree hP S
    change (B.card : ℚ≥0) / (S.card : ℚ≥0)^(n+1) ≤ (P.totalDegree : ℚ≥0) / S.card at h
    have h' := (div_le_iff₀ (pow_pos hc _)).mp h
    have hz : (B.card : ℚ≥0) ≤ (P.totalDegree : ℚ≥0) * (S.card : ℚ≥0)^n := by
      refine h'.trans_eq ?_
      rw [pow_succ]
      field_simp [hc.ne']
    have hn : B.card ≤ P.totalDegree * S.card^n := by exact_mod_cast hz
    change A.card ≤ d * S.card^n
    rw [hcard]
    exact hn.trans (Nat.mul_le_mul_right _ hdeg)

end SchwartzZippelPitDag.MultivariateGridRootInductionWitness
