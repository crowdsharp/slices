import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-ramsey-s-t-envelope`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Off-Diagonal Ramsey Frontier: Clique Size s vs. R(s, t) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  3 ≤ x ∧ 3 ≤ y ∧ ∃ (s N : ℕ), 3 ≤ s ∧ x ≤ (s : ℝ) ∧ (N : ℝ) ≤ y ∧ ∀ adj : Fin N → Fin N → Bool, (∀ i, adj i i = false) → (∀ i j, adj i j = adj j i) → (∃ S : Finset (Fin N), S.card = s ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → adj u v = true) ∨ (∃ T : Finset (Fin N), T.card = 3 ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → adj u v = false)

private theorem ramseySix (red : Fin 6 → Fin 6 → Bool) :
    (∃ a b c : Fin 6, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ red a b = true ∧ red b c = true ∧ red a c = true) ∨
    (∃ a b c : Fin 6, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ red a b = false ∧ red b c = false ∧ red a c = false) := by
  have hthree : ∀ f : Fin 5 → Bool,
      ∃ i j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ f i = f j ∧ f j = f k := by decide
  obtain ⟨i, j, k, hij, hik, hjk, h₁, h₂⟩ := hthree (fun i => red 0 i.succ)
  let a := i.succ
  let b := j.succ
  let c := k.succ
  have hab : a ≠ b := fun h => hij (Fin.succ_inj.mp h)
  have hac : a ≠ c := fun h => hik (Fin.succ_inj.mp h)
  have hbc : b ≠ c := fun h => hjk (Fin.succ_inj.mp h)
  have h0a : 0 ≠ a := Ne.symm (Fin.succ_ne_zero _)
  have h0b : 0 ≠ b := Ne.symm (Fin.succ_ne_zero _)
  have h0c : 0 ≠ c := Ne.symm (Fin.succ_ne_zero _)
  change red 0 a = red 0 b at h₁
  change red 0 b = red 0 c at h₂
  cases ha : red 0 a with
  | false =>
    have hb : red 0 b = false := h₁.symm.trans ha
    have hc : red 0 c = false := h₂.symm.trans hb
    by_cases hAB : red a b = false
    · exact Or.inr ⟨0, a, b, h0a, h0b, hab, ha, hAB, hb⟩
    by_cases hBC : red b c = false
    · exact Or.inr ⟨0, b, c, h0b, h0c, hbc, hb, hBC, hc⟩
    by_cases hAC : red a c = false
    · exact Or.inr ⟨0, a, c, h0a, h0c, hac, ha, hAC, hc⟩
    exact Or.inl ⟨a, b, c, hab, hac, hbc, by simpa using hAB,
      by simpa using hBC, by simpa using hAC⟩
  | true =>
    have hb : red 0 b = true := h₁.symm.trans ha
    have hc : red 0 c = true := h₂.symm.trans hb
    by_cases hAB : red a b = true
    · exact Or.inl ⟨0, a, b, h0a, h0b, hab, ha, hAB, hb⟩
    by_cases hBC : red b c = true
    · exact Or.inl ⟨0, b, c, h0b, h0c, hbc, hb, hBC, hc⟩
    by_cases hAC : red a c = true
    · exact Or.inl ⟨0, a, c, h0a, h0c, hac, ha, hAC, hc⟩
    exact Or.inr ⟨a, b, c, hab, hac, hbc, by simpa using hAB,
      by simpa using hBC, by simpa using hAC⟩

private theorem coloredTriple (adj : Fin 6 → Fin 6 → Bool) (hc : ∀ u v, adj u v = adj v u)
    {color : Bool} {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hAB : adj a b = color) (hBC : adj b c = color) (hAC : adj a c = color) :
    ∃ S : Finset (Fin 6), S.card = 3 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → adj u v = color := by
  refine ⟨{a,b,c}, ?_, ?_⟩
  · have h₁ : a ∉ ({b,c} : Finset (Fin 6)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, hab, hac, not_false_eq_true, and_self]
    have h₂ : b ∉ ({c} : Finset (Fin 6)) := by simpa only [Finset.mem_singleton] using hbc
    rw [Finset.card_insert_of_notMem h₁, Finset.card_insert_of_notMem h₂, Finset.card_singleton]
  · intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    all_goals first | exact (huv rfl).elim | assumption | rw [hc]; assumption

theorem target_point : pareto_pred (3) (6) := by
  refine ⟨by norm_num, by norm_num, 3, 6, by decide, le_rfl, le_rfl, ?_⟩
  intro adj _ hs
  rcases ramseySix adj with ⟨a,b,c,hab,hac,hbc,hAB,hBC,hAC⟩ | ⟨a,b,c,hab,hac,hbc,hAB,hBC,hAC⟩
  · exact Or.inl (coloredTriple adj hs hab hac hbc hAB hBC hAC)
  · exact Or.inr (coloredTriple adj hs hab hac hbc hAB hBC hAC)

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
