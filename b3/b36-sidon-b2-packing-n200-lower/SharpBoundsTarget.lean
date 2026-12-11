/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/si/b36-sidon-b2-packing-n200-lower/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Dedup
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Maximum Sidon B₂ Set Cardinality |S| ≥ C Inside [1, 200] (`exists S subseteq [1, 200] Sidon (a + b = c + d, a<=b, c<=d -> a=c, b=d), |S| >= C  (greedy 14, Singer optimal 16)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 200 ∧ (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≤ b ∧ c ≤ d ∧ a + b = c + d → a = c ∧ b = d) ∧ C ≤ (S.card : ℝ)

private def sortedPairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | x :: xs => (x::xs).map (fun y => (x,y)) ++ sortedPairs xs

private theorem sortedPairMem {a b : ℕ} (l : List ℕ) (hl : l.Pairwise (· < ·))
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≤ b) : (a,b) ∈ sortedPairs l := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp hl
    rw [sortedPairs,List.mem_append]
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact Or.inl (List.mem_map.mpr ⟨b,hb,rfl⟩)
    · have hxb : x < b := (hh a ha').trans_le hab
      exact Or.inr (ih ht ha' ((List.mem_cons.mp hb).resolve_left (ne_of_gt hxb)))

private def marks : List ℕ := [1,2,5,12,27,33,57,69,77,116,118,135,151,164,169,178]

private def sidonSet : Finset ℕ := marks.toFinset

set_option maxRecDepth 4096 in
private theorem sumInjective :
    Set.InjOn (fun p : ℕ×ℕ => p.1+p.2) {p | p ∈ sortedPairs marks} := by
  have hP : (sortedPairs marks).Nodup := by decide
  apply (List.nodup_map_iff_inj_on hP).1
  decide

theorem target_bound : target_pred (16) := by
  have hB : ∀ a ∈ marks, 1 ≤ a ∧ a ≤ 200 := by decide
  have hS : marks.Pairwise (· < ·) := by decide
  have hC : sidonSet.card = 16 := by decide
  refine ⟨sidonSet, ?_, ?_, by rw [hC]; norm_num⟩
  · intro a ha
    exact Finset.mem_Icc.mpr (hB a (List.mem_toFinset.mp ha))
  · intro a ha b hb c hc d hd h
    obtain ⟨hab,hcd,he⟩ := h
    have h₁ := sortedPairMem marks hS (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have h₂ := sortedPairMem marks hS (List.mem_toFinset.mp hc) (List.mem_toFinset.mp hd) hcd
    exact Prod.mk.inj (sumInjective h₁ h₂ he)

#print axioms target_bound

end SharpBounds
