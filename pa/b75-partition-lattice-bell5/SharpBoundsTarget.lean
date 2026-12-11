import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

set_option maxRecDepth 4096

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pa/b75-partition-lattice-bell5/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Bell number `B₅ = 1 + 15 + 25 + 10 + 1 = 52 ≥ C` (size of partition lattice `Π₅`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let eqs := (Finset.univ : Finset (Fin 5 → Fin 5 → Bool)).filter
    (fun R => (∀ i, R i i = true) ∧ (∀ i j, R i j = R j i) ∧ (∀ i j k, R i j = true → R j k = true → R i k = true))
  C ≤ (eqs.card : ℝ)

theorem target_bound : target_pred (52) := by
  let W : Finset (Fin 5 → Fin 5) := {
    ![0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 4],
    ![0, 0, 0, 3, 0],
    ![0, 0, 0, 3, 3],
    ![0, 0, 0, 3, 4],
    ![0, 0, 2, 0, 0],
    ![0, 0, 2, 0, 2],
    ![0, 0, 2, 0, 4],
    ![0, 0, 2, 2, 0],
    ![0, 0, 2, 2, 2],
    ![0, 0, 2, 2, 4],
    ![0, 0, 2, 3, 0],
    ![0, 0, 2, 3, 2],
    ![0, 0, 2, 3, 3],
    ![0, 0, 2, 3, 4],
    ![0, 1, 0, 0, 0],
    ![0, 1, 0, 0, 1],
    ![0, 1, 0, 0, 4],
    ![0, 1, 0, 1, 0],
    ![0, 1, 0, 1, 1],
    ![0, 1, 0, 1, 4],
    ![0, 1, 0, 3, 0],
    ![0, 1, 0, 3, 1],
    ![0, 1, 0, 3, 3],
    ![0, 1, 0, 3, 4],
    ![0, 1, 1, 0, 0],
    ![0, 1, 1, 0, 1],
    ![0, 1, 1, 0, 4],
    ![0, 1, 1, 1, 0],
    ![0, 1, 1, 1, 1],
    ![0, 1, 1, 1, 4],
    ![0, 1, 1, 3, 0],
    ![0, 1, 1, 3, 1],
    ![0, 1, 1, 3, 3],
    ![0, 1, 1, 3, 4],
    ![0, 1, 2, 0, 0],
    ![0, 1, 2, 0, 1],
    ![0, 1, 2, 0, 2],
    ![0, 1, 2, 0, 4],
    ![0, 1, 2, 1, 0],
    ![0, 1, 2, 1, 1],
    ![0, 1, 2, 1, 2],
    ![0, 1, 2, 1, 4],
    ![0, 1, 2, 2, 0],
    ![0, 1, 2, 2, 1],
    ![0, 1, 2, 2, 2],
    ![0, 1, 2, 2, 4],
    ![0, 1, 2, 3, 0],
    ![0, 1, 2, 3, 1],
    ![0, 1, 2, 3, 2],
    ![0, 1, 2, 3, 3],
    ![0, 1, 2, 3, 4]}
  let R (f : Fin 5 → Fin 5) (i j : Fin 5) : Bool := decide (f i = f j)
  let T := (Finset.univ : Finset (Fin 5 → Fin 5 → Bool)).filter
    (fun f => (∀ i, f i i = true) ∧ (∀ i j, f i j = f j i) ∧
      (∀ i j k, f i j = true → f j k = true → f i k = true))
  change (52:ℝ) ≤ (T.card:ℝ)
  have hW : W.card = 52 := by decide
  have hc : ∀ f ∈ W, ∀ i, f i ≤ i ∧ f (f i) = f i := by
    intro f hf
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide
  have hR : Set.InjOn R (↑W : Set (Fin 5 → Fin 5)) := by
    intro f hf g hg h
    have hfg (i : Fin 5) : g (f i) = g i := by
      apply of_decide_eq_true
      change R g (f i) i = true
      rw [← h]
      exact decide_eq_true (hc f hf i).2
    have hgf (i : Fin 5) : f (g i) = f i := by
      apply of_decide_eq_true
      change R f (g i) i = true
      rw [h]
      exact decide_eq_true (hc g hg i).2
    funext i
    exact le_antisymm ((hgf i) ▸ (hc f hf (g i)).1)
      ((hfg i) ▸ (hc g hg (f i)).1)
  have hsub : W.image R ⊆ T := by
    intro g hg
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    refine ⟨fun i => decide_eq_true rfl, ?_, ?_⟩
    · intro i j
      by_cases h : f i = f j
      · simp only [R, h, decide_true]
      · have hh : f j ≠ f i := Ne.symm h
        simp only [R, h, hh, decide_false]
    · intro i j k h₁ h₂
      exact decide_eq_true ((of_decide_eq_true h₁).trans (of_decide_eq_true h₂))
  have hle : 52 ≤ T.card := by
    calc
      52 = W.card := hW.symm
      _ = (W.image R).card := (Finset.card_image_of_injOn hR).symm
      _ ≤ T.card := Finset.card_le_card hsub
  exact_mod_cast hle

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
