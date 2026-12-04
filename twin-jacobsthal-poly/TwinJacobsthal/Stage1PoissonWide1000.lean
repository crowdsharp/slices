import TwinJacobsthal.Stage1PoissonWide1000Page961
import TwinJacobsthal.Stage1PoissonWide1000Page1089
import TwinJacobsthal.Stage1PoissonWide1000Page1217
import TwinJacobsthal.Stage1PoissonWide1000Page1345
import TwinJacobsthal.Stage1PoissonWide1000Page1473
import TwinJacobsthal.Stage1PoissonWide1000Page1601
import TwinJacobsthal.Stage1PoissonWide1000Page1729
import TwinJacobsthal.Stage1PoissonWide1000Page1857
import TwinJacobsthal.Stage1PoissonWide1000Page1985

namespace TwinJacobsthal.Stage1.PoissonWide1000

open TwinJacobsthal.Stage1.Poisson1000At256
open private envelope_checked tail_checked recurrence_checked from TwinJacobsthal.Stage1PoissonHeight1000At256

noncomputable section

private theorem new_step (j : ℕ) (hj : j ≤ 2048) (hp : 960 < j) : step j := by
  by_cases h : j < 1089
  · exact check_961 j (by omega) (by omega)
  by_cases h : j < 1217
  · exact check_1089 j (by omega) (by omega)
  by_cases h : j < 1345
  · exact check_1217 j (by omega) (by omega)
  by_cases h : j < 1473
  · exact check_1345 j (by omega) (by omega)
  by_cases h : j < 1601
  · exact check_1473 j (by omega) (by omega)
  by_cases h : j < 1729
  · exact check_1601 j (by omega) (by omega)
  by_cases h : j < 1857
  · exact check_1729 j (by omega) (by omega)
  by_cases h : j < 1985
  · exact check_1857 j (by omega) (by omega)
  exact check_1985 j (by omega) (by omega)

private theorem prefix_check (j : ℕ) (hj : j ≤ 2048) (hp : 0 < j) : step j :=
  poisson_extension_recurrence recurrence_checked (fun j a b => new_step j a b) j hj hp

theorem mass_sound {z u : ℝ} {k : ℕ} (hz : 19 ≤ z) (hHeight : 1000 ≤ Real.log z)
    (hHigh : Real.log z ≤ 6000) (hk : (k:ℝ) < u*256) (hTop : k ≤ 2048) :
    ((mass k):ℝ)/poissonMassScale ≤ stratumSmoothMass z (z^u) := by
  rw [poisson_fixed_prefix_eq (by decide +kernel) (fun j hj hp => (prefix_check j hj hp).2) k hTop]
  exact poisson_fixed_mass_sound hz hHeight hHigh (by decide +kernel) hk hTop
    (by decide +kernel) (fun j hj => (tail_checked j hj).1) (fun j hj => (tail_checked j hj).2)
    envelope_checked (by decide +kernel) (fun j hj hp => (prefix_check j hj hp).1)

end
end TwinJacobsthal.Stage1.PoissonWide1000
