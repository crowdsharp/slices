import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- Ternary Fuss–Catalan Positivity C_n^(3) ≥ 1. -/
noncomputable def lemma_w6_fuss_catalan_3ary_pos_spec : Prop :=
  ∀ n : ℕ, 1 ≤ Nat.choose (3 * n) n / (2 * n + 1)

theorem target_lemma : lemma_w6_fuss_catalan_3ary_pos_spec := by
  intro n
  cases n with
  | zero => decide
  | succ j =>
    let n := j+1
    apply (Nat.le_div_iff_mul_le (by omega)).2
    rw [Nat.one_mul]
    calc
      _ = (2*n+1).choose (2*n) := (Nat.choose_succ_self_right _).symm
      _ ≤ (3*n).choose (2*n) := Nat.choose_le_choose _ (by dsimp [n]; omega)
      _ = _ := Nat.choose_symm_of_eq_add (by dsimp [n]; omega)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
