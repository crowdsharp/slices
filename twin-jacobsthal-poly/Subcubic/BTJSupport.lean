import Subcubic.BT210Support
import BrunTitchmarsh.MobiusDeletion
import BrunTitchmarsh.SelbergEta
import BrunTitchmarsh.SelbergOptimization
import BrunTitchmarsh.SieveWeights

/-! Pass93 compatibility names for the native Brun–Titchmarsh proofs. -/
namespace Subcubic.Wheel210.BT
open Finset ArithmeticFunction
noncomputable alias selbergJ := BrunTitchmarsh.selbergJ
end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset ArithmeticFunction
theorem selbergJ_eq_reciprocal_totient {D : Finset ℕ} (hsq : ∀ n ∈ D, Squarefree n) :
    selbergJ D = ∑ n ∈ D, (1 : ℝ) / n.totient := by
  apply BrunTitchmarsh.selbergJ_eq_reciprocal_totient <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset ArithmeticFunction
theorem density_delete_prime {Q p : ℕ} (hQ : 0 < Q) (hp : p.Prime) (hcop : ¬p ∣ Q) :
    density (Q * p) = density Q * (1 - 1 / (p : ℝ)) := by
  apply BrunTitchmarsh.density_delete_prime <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset ArithmeticFunction
noncomputable alias selbergEta := BrunTitchmarsh.selbergEta
end Subcubic.Wheel210.BT
