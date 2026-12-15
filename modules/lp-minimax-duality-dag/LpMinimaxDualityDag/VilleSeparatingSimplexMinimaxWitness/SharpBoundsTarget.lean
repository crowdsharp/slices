import LpMinimaxDualityDag.Specs
import Mathlib.Topology.Sion
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

open scoped Classical

namespace LpMinimaxDualityDag.VilleSeparatingSimplexMinimaxWitness


private def payoffLinear {ι : Type*} [Fintype ι] (a : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i * a i
  map_add' x y := by simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem continuous_payoff {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    Continuous (payoffLinear a) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
theorem ville_simplex_minimax_ok : LpMinimaxDualityDag.Specs.VilleSeparatingSimplexMinimaxWitnessSpec := by
  classical
  intro m n A hm hn
  let i0 : Fin m := ⟨0, by omega⟩
  let j0 : Fin n := ⟨0, by omega⟩
  let X := stdSimplex ℝ (Fin n)
  let Y := stdSimplex ℝ (Fin m)
  let f (q : Fin n → ℝ) (p : Fin m → ℝ) := ∑ i, p i * ∑ j, A i j * q j
  have hX : Convex ℝ X := convex_stdSimplex ℝ _
  have hY : Convex ℝ Y := convex_stdSimplex ℝ _
  have hx (p : Fin m → ℝ) : (fun q => f q p) = payoffLinear (fun j => ∑ i, p i * A i j) := by
    funext q
    simp only [f, payoffLinear, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ac_rfl
  have hy (q : Fin n → ℝ) : f q = payoffLinear (fun i => ∑ j, A i j * q j) := rfl
  obtain ⟨q, hq, p, hp, hs⟩ := Sion.exists_isSaddlePointOn (f := f)
    ⟨_, ite_eq_mem_stdSimplex ℝ j0⟩ hX (isCompact_stdSimplex ℝ _)
    (fun p _ => by rw [hx]; exact (continuous_payoff _).lowerSemicontinuous.lowerSemicontinuousOn X)
    (fun p _ => by rw [hx]; exact ((payoffLinear _).convexOn hX).quasiconvexOn)
    hY ⟨_, ite_eq_mem_stdSimplex ℝ i0⟩ (isCompact_stdSimplex ℝ _)
    (fun q _ => by rw [hy]; exact (continuous_payoff _).upperSemicontinuous.upperSemicontinuousOn Y)
    (fun q _ => by rw [hy]; exact ((payoffLinear _).concaveOn hY).quasiconcaveOn)
  refine ⟨p, q, f q p, hp.1, hp.2, hq.1, hq.2, ?_, ?_⟩
  · intro j
    have hj := hs (fun k => if j = k then 1 else 0) (ite_eq_mem_stdSimplex ℝ j) p hp
    simpa [f, mul_ite, eq_comm (a := j)] using hj
  · intro i
    have hi := hs q hq (fun k => if i = k then 1 else 0) (ite_eq_mem_stdSimplex ℝ i)
    simpa [f, ite_mul, eq_comm (a := i)] using hi

end LpMinimaxDualityDag.VilleSeparatingSimplexMinimaxWitness
