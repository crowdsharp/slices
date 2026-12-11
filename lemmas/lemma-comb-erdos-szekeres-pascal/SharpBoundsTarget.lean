import Mathlib.Data.Nat.Choose.Basic


namespace CrowdSharp.Lemmas

/-- Erdős–Szekeres Pascal Recurrence C(a+b, a) = C(a+b-1, a-1) + C(a+b-1, a). -/
noncomputable def lemma_comb_erdos_szekeres_pascal_spec : Prop :=
  ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.choose (a + b) a = Nat.choose (a + b - 1) (a - 1) + Nat.choose (a + b - 1) a

theorem target_lemma : lemma_comb_erdos_szekeres_pascal_spec := by
  intro a b ha hb
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  have h : a.succ+b = (a+b)+1 := by omega
  rw [h,Nat.choose_succ_succ]
  simp

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
