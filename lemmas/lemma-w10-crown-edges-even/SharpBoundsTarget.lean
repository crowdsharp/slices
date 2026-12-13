import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Crown Graph Edge Count Is Always Even. -/
noncomputable def lemma_w10_crown_edges_even_spec : Prop :=
  ∀ n : ℕ, 2 ∣ n * (n - 1)

theorem target_lemma : lemma_w10_crown_edges_even_spec := by
  intro n
  by_cases h : n % 2 = 0
  · obtain ⟨m, hm⟩ : 2 ∣ n := Nat.dvd_of_mod_eq_zero h
    refine ⟨m*(n-1), ?_⟩
    calc
      n*(n-1) = (2*m)*(n-1) := congrArg (fun t => t*(n-1)) hm
      _ = 2*(m*(n-1)) := Nat.mul_assoc _ _ _
  · obtain ⟨m, hm⟩ : 2 ∣ n - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    refine ⟨n*m, ?_⟩
    rw [hm]
    ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
