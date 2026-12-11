import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Binary Code Rate vs. Relative Distance (δ = d/n, R = log₂|C|/n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  0 < x ∧ x ≤ 1 ∧ 0 < y ∧ y ≤ 1 ∧ ∃ (n d : ℕ) (C : Finset (Fin n → Bool)), 1 ≤ n ∧ 2 ≤ C.card ∧ x ≤ (d : ℝ) / (n : ℝ) ∧ y ≤ Real.log (C.card : ℝ) / ((n : ℝ) * Real.log 2) ∧ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ (Finset.univ.filter (fun i => u i ≠ v i)).card

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

theorem target_point : pareto_pred (1 : ℝ) (1 : ℝ) := by
  let z : Fin 1 → Bool := fun _ => false
  let o : Fin 1 → Bool := fun _ => true
  have hzo : z ≠ o := by
    intro he
    have h := congrFun he (0:Fin 1)
    change false = true at h
    exact Bool.noConfusion h
  let C : Finset (Fin 1 → Bool) := {z,o}
  have hc : C.card=2 := by simp [C,hzo]
  refine ⟨by norm_num,le_rfl,by norm_num,le_rfl,1,1,C,le_rfl,by simp [hc],by norm_num,?_,?_⟩
  · rw [hc]
    norm_num only [Nat.cast_ofNat,Nat.cast_one,one_mul]
    rw [div_self (Real.log_pos (by norm_num)).ne']
  · intro u hu v hv huv
    have hn : u 0 ≠ v 0 := by
      intro h
      apply huv
      funext i
      have he : i = 0 := Subsingleton.elim _ _
      simpa only [he] using h
    exact Finset.card_pos.mpr ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
