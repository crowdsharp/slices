import GronwallLyapunovDag.Specs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace GronwallLyapunovDag.QuadraticLyapunovDecayWitness


theorem quad_lyapunov_decay_ok : GronwallLyapunovDag.Specs.QuadraticLyapunovDecayWitnessSpec := by
  intro d A P α β γ x hα hαβ hγ hγβ hnorm hdecay hupdate k
  let N (v : Fin d → ℝ) := ∑ i : Fin d, (v i)^2
  let V (v : Fin d → ℝ) := ∑ i : Fin d, ∑ j : Fin d, v i * P i j * v j
  let rate := 1 - γ / β
  have hβ : 0 < β := hα.trans_le hαβ
  have hrate : 0 ≤ rate := sub_nonneg.mpr ((div_le_one hβ).mpr hγβ)
  have hcontract (t : ℕ) : V (x (t+1)) ≤ rate * V (x t) := by
    have hstep := hdecay (x t)
    change V (fun i => ∑ j : Fin d, A i j * x t j) - V (x t) ≤ -γ * N (x t) at hstep
    rw [show (fun i => ∑ j : Fin d, A i j * x t j) = x (t+1) from
      funext fun i => (hupdate t i).symm] at hstep
    have hupper : V (x t) ≤ β * N (x t) := (hnorm (x t)).2
    have hs := mul_le_mul_of_nonneg_left hupper (div_nonneg hγ.le hβ.le)
    rw [← mul_assoc, div_mul_cancel₀ _ hβ.ne'] at hs
    dsimp only [rate]
    nlinarith only [hstep,hs]
  have hiter (t : ℕ) : V (x t) ≤ rate^t * V (x 0) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', mul_assoc]
      exact (hcontract t).trans (mul_le_mul_of_nonneg_left ih hrate)
  have hbound : α * N (x k) ≤ rate^k * (β * N (x 0)) :=
    ((hnorm (x k)).1.trans (hiter k)).trans
      (mul_le_mul_of_nonneg_left (hnorm (x 0)).2 (pow_nonneg hrate _))
  change N (x k) ≤ (β / α) * rate^k * N (x 0)
  calc
    _ ≤ (rate^k * (β * N (x 0))) / α :=
      (le_div_iff₀ hα).mpr (by simpa only [mul_comm (N (x k)) α] using hbound)
    _ = _ := by ring

end GronwallLyapunovDag.QuadraticLyapunovDecayWitness
