import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Turing Machine States n vs. Busy Beaver Steps BB(n) (n = 1..5) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 0 ≤ y ∧
  ∃ (n steps : ℕ) (δ : Fin (n + 1) → Bool → Option (Fin (n + 1)) × Bool × Bool),
    ((n + 1 : ℕ) : ℝ) ≤ x ∧ (10 : ℝ) ^ y ≤ (steps : ℝ) ∧
    let step := fun cfg : Option (Fin (n + 1)) × List Bool × Bool × List Bool =>
      match cfg.1 with
      | none => cfg
      | some q =>
        let (q', b', dir) := δ q cfg.2.2.1
        if dir then
          (match cfg.2.2.2 with | [] => (q', b' :: cfg.2.1, false, []) | r :: rs => (q', b' :: cfg.2.1, r, rs))
        else
          (match cfg.2.1 with | [] => (q', [], false, b' :: cfg.2.2.2) | l :: ls => (q', ls, l, b' :: cfg.2.2.2))
    (step^[steps] (some (0 : Fin (n + 1)), [], false, [])).1 = none ∧
    ∀ k < steps, (step^[k] (some (0 : Fin (n + 1)), [], false, [])).1 ≠ none

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

theorem target_point : pareto_pred 1 0 := by
  refine ⟨by norm_num, by norm_num, 0, 1, fun _ _ => (none, true, true), by norm_num,
    by norm_num, rfl, ?_⟩
  intro k hk
  have he : k = 0 := by omega
  subst k
  simp

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
