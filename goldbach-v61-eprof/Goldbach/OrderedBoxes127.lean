import Goldbach.SimplexCounts126
import Goldbach.SimplexCover124
import Mathlib.Data.Finset.Card

namespace Goldbach.Audit5C
private theorem rows_nodup {A B : Type} (rows : List A) (f : A → List B) (key : B → A)
    (hr : rows.Nodup) (hf : ∀ a ∈ rows, (f a).Nodup)
    (hk : ∀ a b, b ∈ f a → key b = a) : (rows.flatMap f).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨hf,hr.imp ?_⟩
  intro a a' haa b hb b' hb' he
  apply haa
  simpa only [hk a b hb, hk a' b' hb'] using congrArg key he

theorem indices_nodup : indices.Nodup := by
  unfold indices
  apply rows_nodup _ _ Prod.fst List.nodup_range
  · intro i _
    apply rows_nodup _ _ (fun p => p.2.1-i) List.nodup_range
    · intro u _
      apply List.pairwise_map.mpr
      apply List.nodup_range.imp
      intro v w h e
      exact h (by simpa using congrArg (fun p : Nat × Nat × Nat => p.2.2) e)
    · intro u p h
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
      simp
  · intro i p h
    obtain ⟨u,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
    rfl

/-- The real loop guards select exactly 6,528 distinct rational-grid boxes. -/
theorem distinct_box_count : indices.toFinset.card = 6528 := by
  rw [List.toFinset_card_of_nodup indices_nodup, box_count]

theorem index_iff_admitted {i j k : ℕ} : (i,j,k) ∈ indices.toFinset ↔ admitted i j k := by
  rw [List.mem_toFinset, mem_indices, admitted_iff]

theorem point_in_enumerated_box {x y z : ℝ} (hx : 5/34 ≤ x) (hxy : x ≤ y)
    (hyz : y ≤ z) (hs : x+y+2*z ≤ 1) :
    (cell x,cell y,cell z) ∈ indices.toFinset := by
  exact index_iff_admitted.mpr (cover hx hxy hyz hs).1

end Goldbach.Audit5C
