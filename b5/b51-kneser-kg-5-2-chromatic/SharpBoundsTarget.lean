/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/kn/b51-kneser-kg-5-2-chromatic/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Lovász's Kneser Chromatic Number `χ(KG(5, 2)) ≥ C` (exact `3`):
    every `k`-coloring (`k < C`) of `2`-element subsets of `Fin 5` has two disjoint subsets of the same color. -/
def target_pred (C : ℝ) : Prop :=
  ∀ (k : ℕ), (k : ℝ) < C →
    ∀ col : {s : Finset (Fin 5) // s.card = 2} → Fin k,
      ∃ A B : {s : Finset (Fin 5) // s.card = 2}, Disjoint A.1 B.1 ∧ col A = col B

private def available (row assigned : List ℕ) (c : ℕ) : Bool :=
  row.all (fun j => (assigned[j]?).all (fun a => a != c))

private def search (k : ℕ) : List (List ℕ) → List ℕ → Bool
  | [], _ => true
  | row :: rows, assigned =>
      (List.range k).any (fun c => available row assigned c && search k rows (c :: assigned))

private def valid (k : ℕ) : List (List ℕ) → List ℕ → List ℕ → Prop
  | [], _, [] => True
  | row :: rows, assigned, c :: cs =>
      c < k ∧ available row assigned c = true ∧ valid k rows (c :: assigned) cs
  | _, _, _ => False

private theorem search_complete (k : ℕ) (rows : List (List ℕ)) (assigned colors : List ℕ)
    (h : valid k rows assigned colors) : search k rows assigned = true := by
  induction rows generalizing assigned colors with
  | nil => rfl
  | cons row rows ih =>
      cases colors with
      | nil => exact False.elim h
      | cons c cs =>
          obtain ⟨hc, ha, hv⟩ := h
          change (List.range k).any _ = true
          exact List.any_eq_true.mpr ⟨c, List.mem_range.mpr hc, by simp [ha, ih _ _ hv]⟩

private def graphRows : List (List ℕ) := [[], [0], [0], [0], [3, 0], [0], [3, 0], [5, 1], [4, 0], [8, 2, 0]]

private def vertex (a b : Fin 5) (h : a ≠ b) :
    {s : Finset (Fin 5) // s.card = 2} :=
  ⟨{a, b}, by simp [h]⟩

private theorem no_coloring : search 2 graphRows [] = false := by decide

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem target_bound : target_pred 3 := by
  intro k hk col
  have hk' : k ≤ 2 := by
    have hlt : k < 3 := by exact_mod_cast hk
    omega
  by_contra! hbad
  have hcolor (v : {s : Finset (Fin 5) // s.card = 2}) : (col v).val < 2 :=
    (col v).isLt.trans_le hk'
  have e0_1 : (col (vertex 0 1 (by decide))).val ≠ (col (vertex 2 3 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e1_2 : (col (vertex 2 3 (by decide))).val ≠ (col (vertex 0 4 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e2_3 : (col (vertex 0 4 (by decide))).val ≠ (col (vertex 1 2 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e0_4 : (col (vertex 0 1 (by decide))).val ≠ (col (vertex 3 4 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e3_4 : (col (vertex 1 2 (by decide))).val ≠ (col (vertex 3 4 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e4_5 : (col (vertex 3 4 (by decide))).val ≠ (col (vertex 0 2 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e2_6 : (col (vertex 0 4 (by decide))).val ≠ (col (vertex 1 3 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e5_6 : (col (vertex 0 2 (by decide))).val ≠ (col (vertex 1 3 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e1_7 : (col (vertex 2 3 (by decide))).val ≠ (col (vertex 1 4 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e5_7 : (col (vertex 0 2 (by decide))).val ≠ (col (vertex 1 4 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e3_8 : (col (vertex 1 2 (by decide))).val ≠ (col (vertex 0 3 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e7_8 : (col (vertex 1 4 (by decide))).val ≠ (col (vertex 0 3 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e0_9 : (col (vertex 0 1 (by decide))).val ≠ (col (vertex 2 4 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e6_9 : (col (vertex 1 3 (by decide))).val ≠ (col (vertex 2 4 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e8_9 : (col (vertex 0 3 (by decide))).val ≠ (col (vertex 2 4 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have hvalid : valid 2 graphRows []
      [(col (vertex 0 1 (by decide))).val,
       (col (vertex 2 3 (by decide))).val,
       (col (vertex 0 4 (by decide))).val,
       (col (vertex 1 2 (by decide))).val,
       (col (vertex 3 4 (by decide))).val,
       (col (vertex 0 2 (by decide))).val,
       (col (vertex 1 3 (by decide))).val,
       (col (vertex 1 4 (by decide))).val,
       (col (vertex 0 3 (by decide))).val,
       (col (vertex 2 4 (by decide))).val] := by
    simp [valid, graphRows, available, hcolor,
    e0_1, e1_2, e2_3, e0_4, e3_4, e4_5, e2_6, e5_6, e1_7,
    e5_7, e3_8, e7_8, e0_9, e6_9, e8_9]
  exact Bool.false_ne_true (no_coloring.symm.trans (search_complete _ _ _ _ hvalid))

#print axioms target_bound

end SharpBounds
