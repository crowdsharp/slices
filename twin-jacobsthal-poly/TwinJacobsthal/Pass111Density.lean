import TwinJacobsthal.Pass110Normalization

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass111
open Goldbach.LogDP
open TwinJacobsthal.Pass110
noncomputable section

/-- The reciprocal-density increments telescope over the actual ordered
prime support. The statement also holds for arbitrary integers >= 5. -/
theorem inverse_density_sum (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 5 ≤ p) :
    (∑ p ∈ Q, (2/((p:ℝ)-2))/Goldbach.LogDP.sieveDensity (before Q p)) =
      1/Goldbach.LogDP.sieveDensity Q - 1 := by
  induction Q using Finset.induction_on_max with
  | h0 => simp [Goldbach.LogDP.sieveDensity]
  | step p Q hmax ih =>
    have hp : p ∉ Q := fun h => Nat.lt_irrefl _ (hmax p h)
    have hq : ∀ r ∈ Q, 5 ≤ r := fun r hr => hQ r (Finset.mem_insert_of_mem hr)
    have hp5 := hQ p (Finset.mem_insert_self p Q)
    have hpR : (5:ℝ) ≤ p := by exact_mod_cast hp5
    have hp0 : (p:ℝ) ≠ 0 := by linarith
    have hp2 : (p:ℝ)-2 ≠ 0 := by linarith
    have hd0 := (Goldbach.LogDP.sieveDensity_pos
      (fun r hr => by have := hq r hr; omega)).ne'
    have hf0 := (density_factor_pos (p:=p) (by omega)).ne'
    rw [sum_before_insert (fun S r => (2/((r:ℝ)-2))/Goldbach.LogDP.sieveDensity S) hmax,
      ih hq, sieveDensity_insert hp]
    field_simp [hp0,hp2,hd0,hf0]
    ring

end
end TwinJacobsthal.Pass111
