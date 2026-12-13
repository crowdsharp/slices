import KummerVandiverDag.Specs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Tactic.Ring

open scoped Classical

namespace KummerVandiverDag.PrimeThreeIntegerSubalgebraPidEliminator


theorem p3_kummer_vandiver_pid_ok : KummerVandiverDag.Specs.PrimeThreeIntegerSubalgebraPidEliminatorSpec := by
  unfold KummerVandiverDag.Specs.PrimeThreeIntegerSubalgebraPidEliminatorSpec
  have hcos : 2 * Real.cos (2 * Real.pi / 3) = (-1 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  rw [hcos]
  have hbot : Algebra.adjoin ℤ ({(-1 : ℝ)} : Set ℝ) = ⊥ := by
    apply le_antisymm _ bot_le
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    change (-1 : ℝ) ∈ (⊥ : Subalgebra ℤ ℝ)
    rw [Algebra.mem_bot]
    exact ⟨-1, by simp⟩
  rw [hbot]
  let e := Algebra.botEquivOfInjective (R := ℤ) (A := ℝ)
    (show Function.Injective (algebraMap ℤ ℝ) from Int.cast_injective)
  let : IsPrincipalIdealRing (⊥ : Subalgebra ℤ ℝ) :=
    IsPrincipalIdealRing.of_surjective e.symm.toRingHom e.symm.surjective
  intro I
  infer_instance

end KummerVandiverDag.PrimeThreeIntegerSubalgebraPidEliminator
