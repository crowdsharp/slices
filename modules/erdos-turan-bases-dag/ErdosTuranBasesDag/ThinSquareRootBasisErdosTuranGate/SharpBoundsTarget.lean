import ErdosTuranBasesDag.Specs

open scoped Classical

namespace ErdosTuranBasesDag.ThinSquareRootBasisErdosTuranGate


theorem thin_basis_et28_gate_ok : ErdosTuranBasesDag.Specs.ThinSquareRootBasisErdosTuranGateSpec := by
  intro hSmall _ hDense hThin A hA B
  by_cases hB : B ≤ 1
  · exact hSmall A hA B hB
  by_cases hLarge : ∃ K : ℕ, 1 ≤ K ∧ ∀ N : ℕ,
      (((Finset.range (N + 1)).filter (fun a => A a = true)).card) ^ 2 ≤ K * (2 * N + 1)
  · exact hThin A hA hLarge B (by omega)
  · apply hDense A _ B
    intro K
    by_contra hK
    push_neg at hK
    apply hLarge
    refine ⟨max 1 K, by omega, fun N => (hK N).trans ?_⟩
    exact Nat.mul_le_mul_right _ (le_max_right 1 K)

end ErdosTuranBasesDag.ThinSquareRootBasisErdosTuranGate
