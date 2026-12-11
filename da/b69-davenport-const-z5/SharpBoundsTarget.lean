import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under da/b69-davenport-const-z5/ (exclude .lake/) -/


namespace SharpBounds

/-- Davenport constant `D(ZMod 5) = 5`: every `a : Fin 5 → ZMod 5` has a nonempty zero-sum subset (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a : Fin 5 → ZMod 5,
    ∃ S : Finset (Fin 5), S.Nonempty ∧ (((∑ i ∈ S, a i).val) : ℝ) ≤ C

theorem target_bound : target_pred (0) := by
  intro a
  let f (k : ℕ) : ZMod 5 := if hk : k < 5 then a ⟨k,hk⟩ else 0
  let p (k : Fin 6) : ZMod 5 := ∑ i ∈ Finset.range k.val, f i
  obtain ⟨i,j,hlt,hp⟩ : ∃ i j : Fin 6, i < j ∧ p i = p j := by
    obtain ⟨i,j,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt p (by
      simp only [ZMod.card, Fintype.card_fin]; decide)
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨i,j,h,he⟩
    · exact ⟨j,i,h,he.symm⟩
  change i.val < j.val at hlt
  let S := (Finset.univ : Finset (Fin 5)).filter (fun k => i.val ≤ k.val ∧ k.val < j.val)
  have hj : j.val ≤ 5 := Nat.le_of_lt_succ j.isLt
  have hmap : S.map Fin.valEmbedding = Finset.Ico i.val j.val := by
    ext k
    rw [Finset.mem_map, Finset.mem_Ico]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (Finset.mem_filter.mp hx).2
    · intro hk
      exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
  have hne : S.Nonempty :=
    ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl,hlt⟩⟩
  have hzero : ∑ k ∈ S, a k = 0 := by
    calc
      _ = ∑ k ∈ S, f k.val := Finset.sum_congr rfl (fun k _ => by simp only [f, dif_pos k.isLt])
      _ = ∑ k ∈ S.map Fin.valEmbedding, f k := by rw [Finset.sum_map]; rfl
      _ = p j - p i := by rw [hmap, Finset.sum_Ico_eq_sub f hlt.le]
      _ = 0 := by rw [hp, sub_self]
  exact ⟨S, hne, by simp only [hzero, ZMod.val_zero, Nat.cast_zero, le_refl]⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
