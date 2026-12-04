import TwinJacobsthal.Pass103Constant
import TwinJacobsthal.Pass103Delay
import TwinJacobsthal.Pass103Monotone
import TwinJacobsthal.Pass103Model

namespace TwinJacobsthal.Pass103
open Pass102.J0Mesh Set
noncomputable section

def coefficient := Real.exp (-2*Real.eulerMascheroniConstant)/2

theorem model_increases {C : ℝ} (hC : 0<C) : StrictMonoOn (model C) (Icc 0 5) := by
  apply increasing_of_delay
  · exact ((state_cont C 4).mul (continuous_id.pow 2)).continuousOn
  · intro a ha b hb hab
    simp only [model,state_initial _ _ ha.2,state_initial _ _ hb.2]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hab ha.1 (by decide)) hC
  · intro u hu
    have H := (state_deriv (C:=C) hu).mul ((hasDerivAt_id u).pow 2)
    convert H using 1
    dsimp [model]
    field_simp [show u≠0 by linarith [hu.1]]
    <;> ring

/-- Every node encloses the constructed continuous solution with the exact
Euler normalization. No analytical premise about that solution is required. -/
theorem model_nodes (i : ℕ) (hi : i≤10240) :
    (lower i:ℝ)/scale ≤ model coefficient ((i:ℝ)/grid) ∧
    model coefficient ((i:ℝ)/grid) ≤ (upper i:ℝ)/scale := by
  apply delay_enclosure (model coefficient) (state coefficient 4) (fun _ _ => rfl)
  · intro u hu
    rw [state_initial _ _ hu.2]
    exact initial_coefficient
  · exact (model_increases (C:=coefficient) (div_pos (Real.exp_pos _) (by norm_num))).monotoneOn
  · exact (state_cont _ _).continuousOn
  · exact fun _ h => state_deriv h
  · exact hi

theorem model_cell {i : ℕ} (hi : i<10240) {u : ℝ}
    (hl : (i:ℝ)/grid ≤ u) (hu : u ≤ ((i:ℝ)+1)/grid) :
    (lower i:ℝ)/scale ≤ model coefficient u ∧ model coefficient u ≤ (upper (i+1):ℝ)/scale := by
  have H := (model_increases (C:=coefficient) (div_pos (Real.exp_pos _) (by norm_num))).monotoneOn
  have A := (model_nodes i hi.le).1
  have B := (model_nodes (i+1) hi).2
  rw [Nat.cast_add_one] at B
  have hg : 0<(grid:ℝ) := by norm_num [grid]
  have h0 : 0 ≤ (i:ℝ)/grid := by positivity
  have h5 : ((i:ℝ)+1)/grid≤5 := (div_le_iff₀ hg).mpr (by
    norm_num [grid]; exact_mod_cast hi)
  exact ⟨A.trans (H ⟨h0,hl.trans (hu.trans h5)⟩ ⟨h0.trans hl,hu.trans h5⟩ hl),
    (H ⟨h0.trans hl,hu.trans h5⟩ ⟨h0.trans (hl.trans hu),h5⟩ hu).trans B⟩

theorem model_at_five :
    (990754497732950/1000000000000000:ℝ) ≤ model coefficient 5 ∧
    model coefficient 5 ≤ 995971813752400/1000000000000000 := by
  have H := model_nodes (5*grid) (by decide)
  rw [fifth_endpoint.1,fifth_endpoint.2] at H
  norm_num [grid,scale] at H ⊢
  exact H

end
end TwinJacobsthal.Pass103
