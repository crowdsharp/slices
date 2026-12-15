/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/kn/b51-kneser-kg-6-2-chromatic/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Lovász's Kneser Chromatic Number `χ(KG(6, 2)) ≥ C` (exact `4`):
    every `k`-coloring (`k < C`) of `2`-element subsets of `Fin 6` has two disjoint subsets of the same color. -/
def target_pred (C : ℝ) : Prop :=
  ∀ (k : ℕ), (k : ℝ) < C →
    ∀ col : {s : Finset (Fin 6) // s.card = 2} → Fin k,
      ∃ A B : {s : Finset (Fin 6) // s.card = 2}, Disjoint A.1 B.1 ∧ col A = col B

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

private def graphRows : List (List ℕ) := [[], [0], [1, 0], [0], [1, 0], [3, 0], [4, 2, 0], [6, 2, 0], [7, 4, 2, 0], [6, 2, 1], [7, 4, 1, 0], [9, 6, 3, 0], [10, 8, 3, 2, 0], [12, 8, 7, 3, 0], [13, 10, 7, 3, 2, 0]]

private def vertex (a b : Fin 6) (h : a ≠ b) :
    {s : Finset (Fin 6) // s.card = 2} :=
  ⟨{a, b}, by simp [h]⟩

private theorem no_coloring : search 3 graphRows [] = false := by decide

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem target_bound : target_pred 4 := by
  intro k hk col
  have hk' : k ≤ 3 := by
    have hlt : k < 4 := by exact_mod_cast hk
    omega
  by_contra! hbad
  have hcolor (v : {s : Finset (Fin 6) // s.card = 2}) : (col v).val < 3 :=
    (col v).isLt.trans_le hk'
  have disjointColors (a b : {s : Finset (Fin 6) // s.card = 2})
      (h : Disjoint a.1 b.1) : (col a).val ≠ (col b).val :=
    fun he => hbad a b h (Fin.ext he)
  have e0_1 := disjointColors (vertex 0 1 (by decide)) (vertex 2 3 (by decide)) (by decide)
  have e0_2 := disjointColors (vertex 0 1 (by decide)) (vertex 4 5 (by decide)) (by decide)
  have e1_2 := disjointColors (vertex 2 3 (by decide)) (vertex 4 5 (by decide)) (by decide)
  have e2_3 := disjointColors (vertex 4 5 (by decide)) (vertex 0 2 (by decide)) (by decide)
  have e2_4 := disjointColors (vertex 4 5 (by decide)) (vertex 1 3 (by decide)) (by decide)
  have e3_4 := disjointColors (vertex 0 2 (by decide)) (vertex 1 3 (by decide)) (by decide)
  have e1_5 := disjointColors (vertex 2 3 (by decide)) (vertex 0 4 (by decide)) (by decide)
  have e4_5 := disjointColors (vertex 1 3 (by decide)) (vertex 0 4 (by decide)) (by decide)
  have e1_6 := disjointColors (vertex 2 3 (by decide)) (vertex 1 5 (by decide)) (by decide)
  have e3_6 := disjointColors (vertex 0 2 (by decide)) (vertex 1 5 (by decide)) (by decide)
  have e5_6 := disjointColors (vertex 0 4 (by decide)) (vertex 1 5 (by decide)) (by decide)
  have e0_7 := disjointColors (vertex 0 1 (by decide)) (vertex 2 4 (by decide)) (by decide)
  have e4_7 := disjointColors (vertex 1 3 (by decide)) (vertex 2 4 (by decide)) (by decide)
  have e6_7 := disjointColors (vertex 1 5 (by decide)) (vertex 2 4 (by decide)) (by decide)
  have e0_8 := disjointColors (vertex 0 1 (by decide)) (vertex 3 5 (by decide)) (by decide)
  have e3_8 := disjointColors (vertex 0 2 (by decide)) (vertex 3 5 (by decide)) (by decide)
  have e5_8 := disjointColors (vertex 0 4 (by decide)) (vertex 3 5 (by decide)) (by decide)
  have e7_8 := disjointColors (vertex 2 4 (by decide)) (vertex 3 5 (by decide)) (by decide)
  have e2_9 := disjointColors (vertex 4 5 (by decide)) (vertex 0 3 (by decide)) (by decide)
  have e6_9 := disjointColors (vertex 1 5 (by decide)) (vertex 0 3 (by decide)) (by decide)
  have e7_9 := disjointColors (vertex 2 4 (by decide)) (vertex 0 3 (by decide)) (by decide)
  have e2_10 := disjointColors (vertex 4 5 (by decide)) (vertex 1 2 (by decide)) (by decide)
  have e5_10 := disjointColors (vertex 0 4 (by decide)) (vertex 1 2 (by decide)) (by decide)
  have e8_10 := disjointColors (vertex 3 5 (by decide)) (vertex 1 2 (by decide)) (by decide)
  have e9_10 := disjointColors (vertex 0 3 (by decide)) (vertex 1 2 (by decide)) (by decide)
  have e1_11 := disjointColors (vertex 2 3 (by decide)) (vertex 0 5 (by decide)) (by decide)
  have e4_11 := disjointColors (vertex 1 3 (by decide)) (vertex 0 5 (by decide)) (by decide)
  have e7_11 := disjointColors (vertex 2 4 (by decide)) (vertex 0 5 (by decide)) (by decide)
  have e10_11 := disjointColors (vertex 1 2 (by decide)) (vertex 0 5 (by decide)) (by decide)
  have e1_12 := disjointColors (vertex 2 3 (by decide)) (vertex 1 4 (by decide)) (by decide)
  have e3_12 := disjointColors (vertex 0 2 (by decide)) (vertex 1 4 (by decide)) (by decide)
  have e8_12 := disjointColors (vertex 3 5 (by decide)) (vertex 1 4 (by decide)) (by decide)
  have e9_12 := disjointColors (vertex 0 3 (by decide)) (vertex 1 4 (by decide)) (by decide)
  have e11_12 := disjointColors (vertex 0 5 (by decide)) (vertex 1 4 (by decide)) (by decide)
  have e0_13 := disjointColors (vertex 0 1 (by decide)) (vertex 2 5 (by decide)) (by decide)
  have e4_13 := disjointColors (vertex 1 3 (by decide)) (vertex 2 5 (by decide)) (by decide)
  have e5_13 := disjointColors (vertex 0 4 (by decide)) (vertex 2 5 (by decide)) (by decide)
  have e9_13 := disjointColors (vertex 0 3 (by decide)) (vertex 2 5 (by decide)) (by decide)
  have e12_13 := disjointColors (vertex 1 4 (by decide)) (vertex 2 5 (by decide)) (by decide)
  have e0_14 := disjointColors (vertex 0 1 (by decide)) (vertex 3 4 (by decide)) (by decide)
  have e3_14 := disjointColors (vertex 0 2 (by decide)) (vertex 3 4 (by decide)) (by decide)
  have e6_14 := disjointColors (vertex 1 5 (by decide)) (vertex 3 4 (by decide)) (by decide)
  have e10_14 := disjointColors (vertex 1 2 (by decide)) (vertex 3 4 (by decide)) (by decide)
  have e11_14 := disjointColors (vertex 0 5 (by decide)) (vertex 3 4 (by decide)) (by decide)
  have e13_14 := disjointColors (vertex 2 5 (by decide)) (vertex 3 4 (by decide)) (by decide)
  have hvalid : valid 3 graphRows []
      [(col (vertex 0 1 (by decide))).val,
       (col (vertex 2 3 (by decide))).val,
       (col (vertex 4 5 (by decide))).val,
       (col (vertex 0 2 (by decide))).val,
       (col (vertex 1 3 (by decide))).val,
       (col (vertex 0 4 (by decide))).val,
       (col (vertex 1 5 (by decide))).val,
       (col (vertex 2 4 (by decide))).val,
       (col (vertex 3 5 (by decide))).val,
       (col (vertex 0 3 (by decide))).val,
       (col (vertex 1 2 (by decide))).val,
       (col (vertex 0 5 (by decide))).val,
       (col (vertex 1 4 (by decide))).val,
       (col (vertex 2 5 (by decide))).val,
       (col (vertex 3 4 (by decide))).val] := by
    simp [valid, graphRows, available, hcolor,
    e0_1, e0_2, e1_2, e2_3, e2_4, e3_4, e1_5, e4_5, e1_6,
    e3_6, e5_6, e0_7, e4_7, e6_7, e0_8, e3_8, e5_8, e7_8,
    e2_9, e6_9, e7_9, e2_10, e5_10, e8_10, e9_10, e1_11, e4_11,
    e7_11, e10_11, e1_12, e3_12, e8_12, e9_12, e11_12, e0_13, e4_13,
    e5_13, e9_13, e12_13, e0_14, e3_14, e6_14, e10_14, e11_14, e13_14]
  exact Bool.false_ne_true (no_coloring.symm.trans (search_complete _ _ _ _ hvalid))

#print axioms target_bound

end SharpBounds
