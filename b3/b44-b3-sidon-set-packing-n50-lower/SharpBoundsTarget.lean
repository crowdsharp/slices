/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/b3/b44-b3-sidon-set-packing-n50-lower/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Dedup
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Exact Maximum B₃-Sidon Set Cardinality max{|S| : S ⊆ [1, 50], All 3-Term Sums Distinct} ≥ C (`max{|S| : S subseteq [1, 50], a+b+c = d+e+f (ordered) => (a,b,c)=(d,e,f)} >= C  (5 -> sharp 6)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 50 ∧ (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, ∀ e ∈ S, ∀ f ∈ S, a ≤ b → b ≤ c → d ≤ e → e ≤ f → a + b + c = d + e + f → a = d ∧ b = e ∧ c = f) ∧ C ≤ ((S.card : ℕ) : ℝ)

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

private def sortedTriples : List ℕ → List (ℕ × ℕ × ℕ)
  | [] => []
  | x :: xs => (sortedPairs (x::xs)).map (fun p => (x,p)) ++ sortedTriples xs

private theorem sortedTripleMem {a b c : ℕ} (l : List ℕ) (hl : l.Pairwise (· < ·))
    (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) (hab : a ≤ b) (hbc : b ≤ c) :
    (a,b,c) ∈ sortedTriples l := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp hl
    rw [sortedTriples,List.mem_append]
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact Or.inl (List.mem_map.mpr ⟨(b,c),sortedPairMem _ hl hb hc hbc,rfl⟩)
    · have hxb : x < b := (hh a ha').trans_le hab
      exact Or.inr (ih ht ha' ((List.mem_cons.mp hb).resolve_left (ne_of_gt hxb))
        ((List.mem_cons.mp hc).resolve_left (ne_of_gt (hxb.trans_le hbc))))

private def marks : List ℕ := [1,2,5,17,40,50]

private def sidonSet : Finset ℕ := marks.toFinset

private theorem sumInjective :
    Set.InjOn (fun p : ℕ×ℕ×ℕ => p.1+p.2.1+p.2.2) {p | p ∈ sortedTriples marks} := by
  have hT : (sortedTriples marks).Nodup := by decide
  apply (List.nodup_map_iff_inj_on hT).1
  decide

theorem target_bound : target_pred (6) := by
  have hB : ∀ a ∈ marks, 1 ≤ a ∧ a ≤ 50 := by decide
  have hS : marks.Pairwise (· < ·) := by decide
  have hC : sidonSet.card = 6 := by decide
  refine ⟨sidonSet, ?_, ?_, by rw [hC]; norm_num⟩
  · intro a ha
    exact Finset.mem_Icc.mpr (hB a (List.mem_toFinset.mp ha))
  · intro a ha b hb c hc d hd e he f hf hab hbc hde hef h
    have h₁ := sortedTripleMem marks hS (List.mem_toFinset.mp ha)
      (List.mem_toFinset.mp hb) (List.mem_toFinset.mp hc) hab hbc
    have h₂ := sortedTripleMem marks hS (List.mem_toFinset.mp hd)
      (List.mem_toFinset.mp he) (List.mem_toFinset.mp hf) hde hef
    obtain ⟨had,hbf⟩ := Prod.mk.inj (sumInjective h₁ h₂ h)
    obtain ⟨hbe,hcf⟩ := Prod.mk.inj hbf
    exact ⟨had,hbe,hcf⟩

#print axioms target_bound

end SharpBounds
