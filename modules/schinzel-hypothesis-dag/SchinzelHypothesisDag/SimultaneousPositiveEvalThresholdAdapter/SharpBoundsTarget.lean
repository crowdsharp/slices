import SchinzelHypothesisDag.Specs
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Archimedean

open scoped Classical

namespace SchinzelHypothesisDag.SimultaneousPositiveEvalThresholdAdapter


theorem simul_pos_eval_schinzel_ok : SchinzelHypothesisDag.Specs.SimultaneousPositiveEvalThresholdAdapterSpec := by
  intro k f hf
  classical
  have oneThreshold (i : Fin k) : ∃ N : ℕ, ∀ n ≥ N, 2 ≤ (f i).eval (n : ℤ) := by
    let p := (f i).map (Int.castRingHom ℚ)
    have hp : p.natDegree = (f i).natDegree :=
      Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)) (f i)
    have hl : p.leadingCoeff = ((f i).leadingCoeff : ℚ) :=
      Polynomial.leadingCoeff_map_of_injective (f := Int.castRingHom ℚ) (Int.cast_injective (α := ℚ)) (f i)
    have ht : Filter.Tendsto p.eval Filter.atTop Filter.atTop :=
      Polynomial.tendsto_atTop_of_leadingCoeff_nonneg
        (Polynomial.natDegree_pos_iff_degree_pos.mp (hp.symm ▸ (hf i).1)) (by rw [hl]; exact_mod_cast (hf i).2.le)
    have hz : Filter.Tendsto (fun n : ℕ => p.eval (n : ℚ)) Filter.atTop Filter.atTop :=
      ht.comp tendsto_natCast_atTop_atTop
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((Filter.tendsto_atTop.1 hz) (2 : ℚ))
    refine ⟨N, fun n hn => ?_⟩
    have hq := hN n hn
    change (2 : ℚ) ≤ ((f i).map (Int.castRingHom ℚ)).eval (n : ℚ) at hq
    have harg : (Int.castRingHom ℚ) (n : ℤ) = (n : ℚ) := by simp
    rw [← harg, Polynomial.eval_map_apply] at hq
    change (2 : ℚ) ≤ (((f i).eval (n : ℤ) : ℤ) : ℚ) at hq
    exact_mod_cast hq
  choose N hN using oneThreshold
  refine ⟨Finset.univ.sup N, fun n hn i => ?_⟩
  exact hN i n ((Finset.le_sup (f := N) (Finset.mem_univ i)).trans hn)

end SchinzelHypothesisDag.SimultaneousPositiveEvalThresholdAdapter
