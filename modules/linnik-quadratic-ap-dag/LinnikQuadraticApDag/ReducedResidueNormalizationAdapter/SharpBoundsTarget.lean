import LinnikQuadraticApDag.Specs

namespace LinnikQuadraticApDag.ReducedResidueNormalizationAdapter

theorem reduced_residue_norm_linnik_ok : Specs.ReducedResidueNormalizationAdapterSpec := by
  intro q a hq hgcd
  have hr : Nat.gcd (a % q) q = 1 := by
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact hgcd
  have hne : a % q ≠ 0 := by
    intro hz
    simp [hz] at hr
    omega
  exact ⟨by omega, Nat.mod_lt _ (by omega), hr, Nat.mod_mod _ _⟩

end LinnikQuadraticApDag.ReducedResidueNormalizationAdapter
