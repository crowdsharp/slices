import TwinJacobsthal.CRTCounting
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace TwinJacobsthal
open scoped BigOperators

/-- Translation permutes canonical residues, so every fixed position sees exactly
|A| allowed translations in one period. -/
theorem translated_residue_count {m : ℕ} (hm : 0 < m) (A : Finset ℕ)
    (hA : ∀ a ∈ A, a < m) (x : ℕ) :
    ((Finset.univ : Finset (Fin m)).filter (fun a => (a.val+x)%m ∈ A)).card = A.card := by
  let f : Fin m → Fin m := fun a => ⟨(a.val+x)%m, Nat.mod_lt _ hm⟩
  have hi : Function.Injective f := by
    intro a b he
    apply Fin.ext
    have he' : Nat.ModEq m (a.val+x) (b.val+x) := congrArg Fin.val he
    have hh := Nat.ModEq.add_right_cancel' x he'
    simpa [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using hh
  have hs := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,rfl⟩
  apply Finset.card_bij (fun a _ => (a.val+x)%m)
  · intro a ha
    exact (Finset.mem_filter.mp ha).2
  · intro a ha b hb he
    exact hi (Fin.ext he)
  · intro b hb
    obtain ⟨a,ha⟩ := hs.2 ⟨b,hA b hb⟩
    have he : (a.val+x)%m = b := congrArg Fin.val ha
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [he] using hb⟩,he⟩

/-- Exact first moment for an arbitrary finite set of positions, with no
independence assumption between positions. -/
theorem translated_survivor_sum {m : ℕ} (hm : 0 < m) (A T : Finset ℕ)
    (hA : ∀ a ∈ A, a < m) :
    (∑ a : Fin m, (T.filter (fun x => (a.val+x)%m ∈ A)).card) = T.card*A.card := by
  calc
    _ = ∑ x ∈ T, ((Finset.univ : Finset (Fin m)).filter
        (fun a => (a.val+x)%m ∈ A)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
    _ = T.card*A.card := by
      simp_rw [translated_residue_count hm A hA]
      simp

/-- A strict first-moment inequality gives an integral bound on the number of
survivors for at least one translation. -/
theorem exists_translation_survivors_le {m b : ℕ} (hm : 0 < m) (A T : Finset ℕ)
    (hA : ∀ a ∈ A, a < m) (hb : T.card*A.card < m*(b+1)) :
    ∃ a : ℕ, a < m ∧ (T.filter (fun x => (a+x)%m ∈ A)).card ≤ b := by
  by_contra hn
  have hh : ∀ a : Fin m, b+1 ≤ (T.filter (fun x => (a.val+x)%m ∈ A)).card := by
    intro a
    by_contra h
    exact hn ⟨a.val,a.isLt,by omega⟩
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m)))
    (fun a _ => hh a)
  rw [translated_survivor_sum hm A T hA] at hsum
  have hle : m*(b+1) ≤ T.card*A.card := by simpa using hsum
  omega

end TwinJacobsthal
