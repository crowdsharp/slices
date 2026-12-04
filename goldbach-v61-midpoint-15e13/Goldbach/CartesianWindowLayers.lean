import Goldbach.JWeightCartesianTransfer
import Goldbach.HigherOrderJ0Layers

/-! Exact identification of ordered box sums with the existing Cartesian
cofactor layers. These identities do not assert any smoothness of J0. -/
set_option Elab.async false
open scoped BigOperators
open MeasureTheory Set
noncomputable section
namespace Goldbach
namespace WindowTensor
open Cartesian

def cofactorKernel (W : ℝ) (f : ℝ → ℝ) (xs : List ℝ) : ℝ := f (W/xs.prod)

theorem cofactor_box_pair (B : Finset ℕ) (v : ℕ → ℝ) (W : ℝ) (f : ℝ → ℝ) :
    discrete B v 2 (cofactorKernel W f) []/2 =
      pairCartesian B v (fun p q => f (W/((p : ℝ)*q))) := by
  simp only [discrete, cofactorKernel, List.prod_cons, List.prod_nil, mul_one,
    Finset.mul_sum, pairCartesian]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  rw [mul_comm (q : ℝ) p]
  ring

theorem cofactor_box_triple (B : Finset ℕ) (v : ℕ → ℝ) (W : ℝ) (f : ℝ → ℝ) :
    discrete B v 3 (cofactorKernel W f) []/6 =
      tripleCartesian B v (fun p q r => f (W/((p : ℝ)*q*r))) := by
  simp only [discrete, cofactorKernel, List.prod_cons, List.prod_nil, mul_one,
    Finset.mul_sum, tripleCartesian]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r _
  rw [show (r : ℝ)*(q*p) = (p : ℝ)*q*r by ring]
  ring

theorem cofactor_box_quad (B : Finset ℕ) (v : ℕ → ℝ) (W : ℝ) (f : ℝ → ℝ) :
    discrete B v 4 (cofactorKernel W f) []/24 =
      quadCartesian B v (fun p q r s => f (W/((p : ℝ)*q*r*s))) := by
  simp only [discrete, cofactorKernel, List.prod_cons, List.prod_nil, mul_one,
    Finset.mul_sum, quadCartesian, sum4]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  rw [show (s : ℝ)*(r*(q*p)) = (p : ℝ)*q*r*s by ring]
  ring

end WindowTensor
namespace ArithmeticSupports
open WindowTensor

theorem jBox_J0_pair (z U W : ℝ) :
    jDiscreteBox z U 2 (cofactorKernel W J0Inclusive)/2 = j0PairCartesian (primeJWindow z U) W :=
  cofactor_box_pair _ _ _ _

theorem jBox_J0_triple (z U W : ℝ) :
    jDiscreteBox z U 3 (cofactorKernel W J0Inclusive)/6 = j0TripleCartesian (primeJWindow z U) W :=
  cofactor_box_triple _ _ _ _

theorem jBox_J0_quad (z U W : ℝ) :
    jDiscreteBox z U 4 (cofactorKernel W J0Inclusive)/24 = j0QuadCartesian (primeJWindow z U) W :=
  cofactor_box_quad _ _ _ _

/-- The nested model has the same coordinate order as the finite pair sum. -/
theorem jModelBox_cofactor_pair (z U W : ℝ) (f : ℝ → ℝ) :
    jModelBox z U 2 (cofactorKernel W f) =
      ∫ p in z..U, (∫ q in z..U, f (W/(p*q))*jDensity q)*jDensity p := by
  unfold jModelBox
  simp only [model, cofactorKernel, List.prod_cons, List.prod_nil, mul_one]
  apply intervalIntegral.integral_congr
  intro p _
  dsimp only
  congr 1
  apply intervalIntegral.integral_congr
  intro q _
  dsimp only
  rw [mul_comm q p]

end ArithmeticSupports
end Goldbach
