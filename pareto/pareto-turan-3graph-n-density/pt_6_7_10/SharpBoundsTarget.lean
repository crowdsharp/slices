import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Turán 3-Graph Density Frontier: Vertices n vs. ex(n, K_4^(3)) / C(n, 3) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  4 ≤ x ∧ 0 < y ∧ y < 1 ∧ ∃ (n : ℕ) (H : Finset (Finset (Fin n))), 4 ≤ n ∧ x ≤ (n : ℝ) ∧ (∀ e ∈ H, e.card = 3) ∧ (¬ ∃ Q : Finset (Fin n), Q.card = 4 ∧ ∀ e : Finset (Fin n), e ⊆ Q → e.card = 3 → e ∈ H) ∧ y * (Nat.choose n 3 : ℝ) ≤ (H.card : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

private def triples : Finset (Finset (Fin 6)) := {{0, 1, 2}, {0, 1, 3}, {0, 2, 4}, {0, 2, 5}, {0, 3, 4}, {0, 3, 5}, {0, 4, 5}, {1, 2, 4}, {1, 2, 5}, {1, 3, 4}, {1, 3, 5}, {1, 4, 5}, {2, 3, 4}, {2, 3, 5}}

private def missingTriples : Finset (Finset (Fin 6)) := {{0, 1, 4}, {0, 1, 5}, {0, 2, 3}, {1, 2, 3}, {2, 4, 5}, {3, 4, 5}}

private theorem missing_in_every_four (q : Finset (Fin 6)) (hq : q.card = 4) :
    ∃ e ∈ missingTriples, e ⊆ q := by
  have checked : ∀ q : Finset (Fin 6), q.card = 4 → ∃ e ∈ missingTriples, e ⊆ q := by
    decide
  exact checked q hq

theorem target_point : pareto_pred (6) (7 / 10) := by
  refine ⟨by norm_num, by norm_num, by norm_num, 6, triples, by decide, by norm_num,
    ?_, ?_, ?_⟩
  · decide
  · rintro ⟨q, hq, hfull⟩
    obtain ⟨e, he, hsub⟩ := missing_in_every_four q hq
    have checked : ∀ e ∈ missingTriples, e.card = 3 ∧ e ∉ triples := by decide
    exact (checked e he).2 (hfull e hsub (checked e he).1)
  · have hcard : triples.card = 14 := by decide
    have hchoose : Nat.choose 6 3 = 20 := by decide
    rw [hcard, hchoose]
    norm_num

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
