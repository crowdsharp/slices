import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-capset-dim-density`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Cap Set Dimension vs. Exponential Base (n, r_3(F_3^n)^{1/n}) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 1 < y ∧ ∃ (n : ℕ) (A : Finset (Fin n → ZMod 3)), 1 ≤ n ∧ x ≤ (n : ℝ) ∧ y ^ n ≤ (A.card : ℝ) ∧ ∀ u ∈ A, ∀ v ∈ A, ∀ w ∈ A, u + v + w = 0 → u = v ∧ v = w

theorem target_point : pareto_pred (9) (2) := by
  let bit (b : Bool) : ZMod 3 := if b then 1 else 0
  have bit_injective : Function.Injective bit := by
    intro b c
    cases b <;> cases c <;> decide +kernel
  let embed : (Fin 9 → Bool) ↪ (Fin 9 → ZMod 3) :=
    ⟨fun v i => bit (v i), by
      intro u v h
      funext i
      exact bit_injective (congrFun h i)⟩
  let A := (Finset.univ : Finset (Fin 9 → Bool)).map embed
  refine ⟨by norm_num, by norm_num, 9, A, by decide, by norm_num, ?_, ?_⟩
  · have card_eq : A.card = 512 := by
      simp only [A, Finset.card_map, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool, Nat.reducePow]
    rw [card_eq]
    norm_num
  · have bit_eq (a b c : Bool) : bit a + bit b + bit c = 0 → a = b ∧ b = c := by
      cases a <;> cases b <;> cases c <;> decide +kernel
    intro u hu v hv w hw hsum
    obtain ⟨u', _, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v', _, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨w', _, rfl⟩ := Finset.mem_map.mp hw
    have h (i : Fin 9) := bit_eq (u' i) (v' i) (w' i) (congrFun hsum i)
    exact ⟨funext fun i => congrArg bit (h i).1, funext fun i => congrArg bit (h i).2⟩

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
