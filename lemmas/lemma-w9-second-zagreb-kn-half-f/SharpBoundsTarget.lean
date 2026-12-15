import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Complete-Graph Identity M₂(K_n) = F(K_n) / 2. -/
noncomputable def lemma_w9_second_zagreb_kn_half_f_spec : Prop :=
  ∀ n : ℕ, 2 * ((n * (n - 1) ^ 3) / 2) = n * (n - 1) ^ 3

theorem target_lemma : lemma_w9_second_zagreb_kn_half_f_spec := by
  intro n
  apply Nat.mul_div_cancel'
  by_cases h : n % 2 = 0
  · obtain ⟨m, hm⟩ : 2 ∣ n := Nat.dvd_of_mod_eq_zero h
    refine ⟨m * (n-1)^3, ?_⟩
    calc
      n*(n-1)^3 = (2*m)*(n-1)^3 := congrArg (fun t => t*(n-1)^3) hm
      _ = _ := by ring
  · obtain ⟨m, hm⟩ : 2 ∣ n - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    refine ⟨n*m*(n-1)^2, ?_⟩
    calc
      n*(n-1)^3 = n*(n-1)*(n-1)^2 := by ring
      _ = n*(2*m)*(n-1)^2 := congrArg (fun t => n*t*(n-1)^2) hm
      _ = _ := by ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
