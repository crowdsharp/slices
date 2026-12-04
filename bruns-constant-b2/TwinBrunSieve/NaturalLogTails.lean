import TwinBrunSieve.LogTailCalculus

namespace TwinBrunSieve
open Set Filter
open scoped BigOperators Topology

theorem logTailWeight_nat_nonneg (k n : ℕ) : 0 ≤ logTailWeight k (n : ℝ) := by
  unfold logTailWeight
  positivity

theorem logTailWeight_nat_summable (k : ℕ) : Summable (fun n : ℕ => logTailWeight k (n : ℝ)) := by
  simpa only [logTailWeight,abs_of_nonneg (Real.log_natCast_nonneg _)] using
    log_power_div_square_summable k

theorem shifted_tsum_le_primitive {f Q : ℝ → ℝ} {N : ℕ}
    (hfs : Summable (fun n : ℕ => f (n : ℝ)))
    (hf : AntitoneOn f (Ici (N : ℝ)))
    (hQ : ∀ x, (N : ℝ) ≤ x → 0 ≤ Q x)
    (hd : ∀ x, (N : ℝ) ≤ x → HasDerivAt Q (-f x) x) :
    (∑' i : ℕ, f (i+(N+1) : ℕ)) ≤ Q (N : ℝ) := by
  have hs : Summable (fun i : ℕ => f (i+(N+1) : ℕ)) :=
    hfs.comp_injective (by intro i j h; change i+(N+1)=j+(N+1) at h; omega)
  apply le_of_tendsto' hs.hasSum.tendsto_sum_nat
  intro m
  have h := decreasing_sum_le_primitive hf hQ hd m
  convert h using 1
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  push_cast
  ring

end TwinBrunSieve
