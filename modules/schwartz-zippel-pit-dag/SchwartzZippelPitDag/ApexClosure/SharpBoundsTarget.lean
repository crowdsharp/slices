import SchwartzZippelPitDag.Specs
import SchwartzZippelPitDag.ZeroVariablesConstantPolyEliminator
import SchwartzZippelPitDag.UnivariateRealFinsetRootCapWitness
import SchwartzZippelPitDag.MultivariateGridRootInductionWitness
import SchwartzZippelPitDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n d : ℕ) (P : MvPolynomial (Fin n) ℝ) (S : Finset ℝ),
    P ≠ 0 → P.totalDegree ≤ d → 1 ≤ S.card →
    ((Finset.univ.filter (fun s : Fin n → {x // x ∈ S} =>
      MvPolynomial.eval (fun i => (s i).val) P = 0)).card) ≤ d * (S.card ^ (n - 1))

example : target_conjecture = SchwartzZippelPitDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  SchwartzZippelPitDag.ReductionGate.reduction_gate_ok
    SchwartzZippelPitDag.ZeroVariablesConstantPolyEliminator.zero_vars_sz_ok
    SchwartzZippelPitDag.UnivariateRealFinsetRootCapWitness.univariate_root_cap_ok
    SchwartzZippelPitDag.MultivariateGridRootInductionWitness.multivar_sz_ind_ok

end SharpBounds
