import ChvatalSankoffLcsDag.Specs

namespace ChvatalSankoffLcsDag.SuperadditiveConcatenationLcsAdapter
open Specs
open scoped List

private theorem tail_sublist {a c : Bool} {zs xs : List Bool} (h : c :: zs <+ a :: xs) :
    zs <+ xs := by
  rcases List.sublist_cons_iff.mp h with hskip | ⟨t, hEq, ht⟩
  · exact List.sublist_of_cons_sublist hskip
  · exact (List.cons.inj hEq).2.symm ▸ ht

private theorem common_sublist_le :
    ∀ (xs ys zs : List Bool), zs <+ xs → zs <+ ys → zs.length ≤ binLcsLen xs ys
  | [], ys, zs, hx, _ => by
    have hz := List.eq_nil_of_sublist_nil hx
    subst zs
    simp [binLcsLen]
  | a :: xs, [], zs, _, hy => by
    have hz := List.eq_nil_of_sublist_nil hy
    subst zs
    simp [binLcsLen]
  | a :: xs, b :: ys, zs, hx, hy => by
    by_cases hab : a = b
    · rw [binLcsLen, ite_eq_left hab]
      cases zs with
      | nil => exact Nat.zero_le _
      | cons c zs =>
        exact Nat.succ_le_succ
          (common_sublist_le xs ys zs (tail_sublist hx) (tail_sublist hy))
    · rw [binLcsLen, ite_eq_right hab]
      rcases List.sublist_cons_iff.mp hx with hskip | ⟨tx, htx, _⟩
      · exact (common_sublist_le xs (b :: ys) zs hskip hy).trans (le_max_left _ _)
      · rcases List.sublist_cons_iff.mp hy with hskip | ⟨ty, hty, _⟩
        · exact (common_sublist_le (a :: xs) ys zs hx hskip).trans (le_max_right _ _)
        · exact (hab (List.cons.inj (htx.symm.trans hty)).1).elim
termination_by xs ys _ => xs.length + ys.length
decreasing_by all_goals simp_wf <;> omega

private theorem attaining_sublist (xs ys : List Bool) :
    ∃ zs : List Bool, zs <+ xs ∧ zs <+ ys ∧ zs.length = binLcsLen xs ys := by
  cases xs with
  | nil =>
    exact ⟨[], List.nil_sublist _, List.nil_sublist _, by simp [binLcsLen]⟩
  | cons a xs =>
    cases ys with
    | nil =>
      exact ⟨[], List.nil_sublist _, List.nil_sublist _, by simp [binLcsLen]⟩
    | cons b ys =>
      by_cases hab : a = b
      · subst b
        obtain ⟨zs, hx, hy, hlength⟩ := attaining_sublist xs ys
        exact ⟨a :: zs, hx.cons_cons a, hy.cons_cons a,
          by rw [binLcsLen, ite_eq_left rfl, List.length_cons, hlength]⟩
      · by_cases hmax : binLcsLen (a :: xs) ys ≤ binLcsLen xs (b :: ys)
        · obtain ⟨zs, hx, hy, hlength⟩ := attaining_sublist xs (b :: ys)
          exact ⟨zs, hx.cons a, hy, by rw [binLcsLen, ite_eq_right hab, max_eq_left hmax, hlength]⟩
        · obtain ⟨zs, hx, hy, hlength⟩ := attaining_sublist (a :: xs) ys
          exact ⟨zs, hx, hy.cons b, by
            rw [binLcsLen, ite_eq_right hab, max_eq_right (le_of_not_ge hmax), hlength]⟩
termination_by xs.length + ys.length
decreasing_by all_goals simp_wf <;> omega

theorem bin_lcs_superadditive_ok : SuperadditiveConcatenationLcsAdapterSpec := by
  intro xs₁ ys₁ xs₂ ys₂
  obtain ⟨z₁, hx₁, hy₁, hz₁⟩ := attaining_sublist xs₁ ys₁
  obtain ⟨z₂, hx₂, hy₂, hz₂⟩ := attaining_sublist xs₂ ys₂
  simpa only [List.length_append, hz₁, hz₂] using
    common_sublist_le (xs₁ ++ xs₂) (ys₁ ++ ys₂) (z₁ ++ z₂) (hx₁.append hx₂) (hy₁.append hy₂)

#print axioms bin_lcs_superadditive_ok
end ChvatalSankoffLcsDag.SuperadditiveConcatenationLcsAdapter
