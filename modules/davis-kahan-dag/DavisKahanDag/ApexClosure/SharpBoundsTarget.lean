import DavisKahanDag.Specs
import DavisKahanDag.GershgorinMaxEntryWitness
import DavisKahanDag.OrthogonalResidualSplitAdapter
import DavisKahanDag.ResidualNormBoundWitness
import DavisKahanDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  (∀ (n : ℕ) (A : Fin n → Fin n → ℝ) (v : Fin n → ℝ) (lam : ℝ),
    (∃ i : Fin n, v i ≠ 0) →
    (∀ i : Fin n, (∑ j : Fin n, A i j * v j) = lam * v i) →
    ∃ i : Fin n, |lam - A i i| ≤ ∑ j ∈ Finset.univ.erase i, |A i j|) ∧
  (∀ (n : ℕ) (A E : Fin n → Fin n → ℝ) (u u_hat : Fin n → ℝ) (lam1 lam_hat γ : ℝ),
    0 < γ →
    (∑ i : Fin n, (u i) ^ 2 = 1) →
    (∑ i : Fin n, (u_hat i) ^ 2 = 1) →
    (∀ i : Fin n, (∑ j : Fin n, A i j * u j) = lam1 * u i) →
    (∀ i : Fin n, (∑ j : Fin n, (A i j + E i j) * u_hat j) = lam_hat * u_hat i) →
    |lam_hat - lam1| ≤ (Real.sqrt (∑ i : Fin n, (∑ j : Fin n, E i j * u_hat j) ^ 2)) →
    (∀ w : Fin n → ℝ, (∑ i : Fin n, w i * u i = 0) →
      (γ ^ 2) * (∑ i : Fin n, (w i) ^ 2) ≤ ∑ i : Fin n, ((∑ j : Fin n, A i j * w j) - lam1 * w i) ^ 2) →
    (1 - (∑ i : Fin n, u_hat i * u i) ^ 2) * (γ ^ 2) ≤
      4 * (∑ i : Fin n, (∑ j : Fin n, E i j * u_hat j) ^ 2))

example : target_conjecture = DavisKahanDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  DavisKahanDag.ReductionGate.reduction_gate_ok
    DavisKahanDag.GershgorinMaxEntryWitness.gershgorin_max_entry_ok
    DavisKahanDag.OrthogonalResidualSplitAdapter.orthogonal_residual_split_ok
    DavisKahanDag.ResidualNormBoundWitness.residual_norm_bound_ok

end SharpBounds
