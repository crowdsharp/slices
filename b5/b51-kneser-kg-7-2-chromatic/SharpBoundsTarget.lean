/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/kn/b51-kneser-kg-7-2-chromatic/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Lovász's Kneser Chromatic Number `χ(KG(7, 2)) ≥ C` (exact `5`):
    every `k`-coloring (`k < C`) of `2`-element subsets of `Fin 7` has two disjoint subsets of the same color. -/
def target_pred (C : ℝ) : Prop :=
  ∀ (k : ℕ), (k : ℝ) < C →
    ∀ col : {s : Finset (Fin 7) // s.card = 2} → Fin k,
      ∃ A B : {s : Finset (Fin 7) // s.card = 2}, Disjoint A.1 B.1 ∧ col A = col B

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

private def graphRows : List (List ℕ) := [[], [0], [1, 0], [1, 0], [1, 0], [4, 1, 0], [5, 4, 1, 0], [4, 1, 0], [5, 4, 1, 0], [8, 7, 4, 1, 0], [8, 5, 4, 1, 0], [9, 7, 4, 3, 0], [11, 8, 6, 3, 2, 0], [12, 10, 8, 5, 2, 1, 0], [11, 9, 7, 4, 2, 1], [13, 11, 9, 7, 5, 1, 0], [15, 12, 9, 7, 5, 2, 1, 0], [15, 14, 11, 9, 6, 4, 2, 0], [16, 13, 11, 9, 5, 4, 2, 0], [18, 16, 13, 10, 8, 7, 4, 3, 0], [19, 16, 15, 12, 10, 8, 3, 2, 1, 0]]

private def vertex (a b : Fin 7) (h : a ≠ b) :
    {s : Finset (Fin 7) // s.card = 2} :=
  ⟨{a, b}, by simp [h]⟩

private theorem no_coloring : search 4 graphRows [] = false := by decide

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem target_bound : target_pred 5 := by
  intro k hk col
  have hk' : k ≤ 4 := by
    have hlt : k < 5 := by exact_mod_cast hk
    omega
  by_contra! hbad
  have hcolor (v : {s : Finset (Fin 7) // s.card = 2}) : (col v).val < 4 :=
    (col v).isLt.trans_le hk'
  have e0_1 : (col (vertex 0 1 (by decide))).val ≠ (col (vertex 2 3 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e0_2 : (col (vertex 0 1 (by decide))).val ≠ (col (vertex 4 5 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e1_2 : (col (vertex 2 3 (by decide))).val ≠ (col (vertex 4 5 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e1_3 : (col (vertex 2 3 (by decide))).val ≠ (col (vertex 0 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e2_3 : (col (vertex 4 5 (by decide))).val ≠ (col (vertex 0 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e2_4 : (col (vertex 4 5 (by decide))).val ≠ (col (vertex 1 2 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e3_4 : (col (vertex 0 6 (by decide))).val ≠ (col (vertex 1 2 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e0_5 : (col (vertex 0 1 (by decide))).val ≠ (col (vertex 3 4 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e3_5 : (col (vertex 0 6 (by decide))).val ≠ (col (vertex 3 4 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e4_5 : (col (vertex 1 2 (by decide))).val ≠ (col (vertex 3 4 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e0_6 : (col (vertex 0 1 (by decide))).val ≠ (col (vertex 5 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e1_6 : (col (vertex 2 3 (by decide))).val ≠ (col (vertex 5 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e4_6 : (col (vertex 1 2 (by decide))).val ≠ (col (vertex 5 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e5_6 : (col (vertex 3 4 (by decide))).val ≠ (col (vertex 5 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e2_7 : (col (vertex 4 5 (by decide))).val ≠ (col (vertex 0 2 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e5_7 : (col (vertex 3 4 (by decide))).val ≠ (col (vertex 0 2 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e6_7 : (col (vertex 5 6 (by decide))).val ≠ (col (vertex 0 2 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e2_8 : (col (vertex 4 5 (by decide))).val ≠ (col (vertex 1 3 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e3_8 : (col (vertex 0 6 (by decide))).val ≠ (col (vertex 1 3 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e6_8 : (col (vertex 5 6 (by decide))).val ≠ (col (vertex 1 3 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e7_8 : (col (vertex 0 2 (by decide))).val ≠ (col (vertex 1 3 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e0_9 : (col (vertex 0 1 (by decide))).val ≠ (col (vertex 4 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e1_9 : (col (vertex 2 3 (by decide))).val ≠ (col (vertex 4 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e4_9 : (col (vertex 1 2 (by decide))).val ≠ (col (vertex 4 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e7_9 : (col (vertex 0 2 (by decide))).val ≠ (col (vertex 4 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e8_9 : (col (vertex 1 3 (by decide))).val ≠ (col (vertex 4 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e1_10 : (col (vertex 2 3 (by decide))).val ≠ (col (vertex 0 5 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e4_10 : (col (vertex 1 2 (by decide))).val ≠ (col (vertex 0 5 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e5_10 : (col (vertex 3 4 (by decide))).val ≠ (col (vertex 0 5 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e8_10 : (col (vertex 1 3 (by decide))).val ≠ (col (vertex 0 5 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e9_10 : (col (vertex 4 6 (by decide))).val ≠ (col (vertex 0 5 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e1_11 : (col (vertex 2 3 (by decide))).val ≠ (col (vertex 1 4 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e3_11 : (col (vertex 0 6 (by decide))).val ≠ (col (vertex 1 4 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e6_11 : (col (vertex 5 6 (by decide))).val ≠ (col (vertex 1 4 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e7_11 : (col (vertex 0 2 (by decide))).val ≠ (col (vertex 1 4 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e10_11 : (col (vertex 0 5 (by decide))).val ≠ (col (vertex 1 4 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e0_12 : (col (vertex 0 1 (by decide))).val ≠ (col (vertex 2 5 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e3_12 : (col (vertex 0 6 (by decide))).val ≠ (col (vertex 2 5 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e5_12 : (col (vertex 3 4 (by decide))).val ≠ (col (vertex 2 5 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e8_12 : (col (vertex 1 3 (by decide))).val ≠ (col (vertex 2 5 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e9_12 : (col (vertex 4 6 (by decide))).val ≠ (col (vertex 2 5 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e11_12 : (col (vertex 1 4 (by decide))).val ≠ (col (vertex 2 5 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e0_13 : (col (vertex 0 1 (by decide))).val ≠ (col (vertex 3 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e2_13 : (col (vertex 4 5 (by decide))).val ≠ (col (vertex 3 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e4_13 : (col (vertex 1 2 (by decide))).val ≠ (col (vertex 3 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e7_13 : (col (vertex 0 2 (by decide))).val ≠ (col (vertex 3 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e10_13 : (col (vertex 0 5 (by decide))).val ≠ (col (vertex 3 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e11_13 : (col (vertex 1 4 (by decide))).val ≠ (col (vertex 3 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e12_13 : (col (vertex 2 5 (by decide))).val ≠ (col (vertex 3 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e2_14 : (col (vertex 4 5 (by decide))).val ≠ (col (vertex 0 3 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e4_14 : (col (vertex 1 2 (by decide))).val ≠ (col (vertex 0 3 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e6_14 : (col (vertex 5 6 (by decide))).val ≠ (col (vertex 0 3 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e9_14 : (col (vertex 4 6 (by decide))).val ≠ (col (vertex 0 3 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e11_14 : (col (vertex 1 4 (by decide))).val ≠ (col (vertex 0 3 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e12_14 : (col (vertex 2 5 (by decide))).val ≠ (col (vertex 0 3 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e1_15 : (col (vertex 2 3 (by decide))).val ≠ (col (vertex 1 5 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e3_15 : (col (vertex 0 6 (by decide))).val ≠ (col (vertex 1 5 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e5_15 : (col (vertex 3 4 (by decide))).val ≠ (col (vertex 1 5 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e7_15 : (col (vertex 0 2 (by decide))).val ≠ (col (vertex 1 5 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e9_15 : (col (vertex 4 6 (by decide))).val ≠ (col (vertex 1 5 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e13_15 : (col (vertex 3 6 (by decide))).val ≠ (col (vertex 1 5 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e14_15 : (col (vertex 0 3 (by decide))).val ≠ (col (vertex 1 5 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e0_16 : (col (vertex 0 1 (by decide))).val ≠ (col (vertex 2 4 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e3_16 : (col (vertex 0 6 (by decide))).val ≠ (col (vertex 2 4 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e6_16 : (col (vertex 5 6 (by decide))).val ≠ (col (vertex 2 4 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e8_16 : (col (vertex 1 3 (by decide))).val ≠ (col (vertex 2 4 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e10_16 : (col (vertex 0 5 (by decide))).val ≠ (col (vertex 2 4 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e13_16 : (col (vertex 3 6 (by decide))).val ≠ (col (vertex 2 4 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e14_16 : (col (vertex 0 3 (by decide))).val ≠ (col (vertex 2 4 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e15_16 : (col (vertex 1 5 (by decide))).val ≠ (col (vertex 2 4 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e1_17 : (col (vertex 2 3 (by decide))).val ≠ (col (vertex 1 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e2_17 : (col (vertex 4 5 (by decide))).val ≠ (col (vertex 1 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e5_17 : (col (vertex 3 4 (by decide))).val ≠ (col (vertex 1 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e7_17 : (col (vertex 0 2 (by decide))).val ≠ (col (vertex 1 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e10_17 : (col (vertex 0 5 (by decide))).val ≠ (col (vertex 1 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e12_17 : (col (vertex 2 5 (by decide))).val ≠ (col (vertex 1 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e14_17 : (col (vertex 0 3 (by decide))).val ≠ (col (vertex 1 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e16_17 : (col (vertex 2 4 (by decide))).val ≠ (col (vertex 1 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e1_18 : (col (vertex 2 3 (by decide))).val ≠ (col (vertex 0 4 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e4_18 : (col (vertex 1 2 (by decide))).val ≠ (col (vertex 0 4 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e6_18 : (col (vertex 5 6 (by decide))).val ≠ (col (vertex 0 4 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e8_18 : (col (vertex 1 3 (by decide))).val ≠ (col (vertex 0 4 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e12_18 : (col (vertex 2 5 (by decide))).val ≠ (col (vertex 0 4 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e13_18 : (col (vertex 3 6 (by decide))).val ≠ (col (vertex 0 4 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e15_18 : (col (vertex 1 5 (by decide))).val ≠ (col (vertex 0 4 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e17_18 : (col (vertex 1 6 (by decide))).val ≠ (col (vertex 0 4 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e0_19 : (col (vertex 0 1 (by decide))).val ≠ (col (vertex 2 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e2_19 : (col (vertex 4 5 (by decide))).val ≠ (col (vertex 2 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e5_19 : (col (vertex 3 4 (by decide))).val ≠ (col (vertex 2 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e8_19 : (col (vertex 1 3 (by decide))).val ≠ (col (vertex 2 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e10_19 : (col (vertex 0 5 (by decide))).val ≠ (col (vertex 2 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e11_19 : (col (vertex 1 4 (by decide))).val ≠ (col (vertex 2 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e14_19 : (col (vertex 0 3 (by decide))).val ≠ (col (vertex 2 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e15_19 : (col (vertex 1 5 (by decide))).val ≠ (col (vertex 2 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e18_19 : (col (vertex 0 4 (by decide))).val ≠ (col (vertex 2 6 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e0_20 : (col (vertex 0 1 (by decide))).val ≠ (col (vertex 3 5 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e3_20 : (col (vertex 0 6 (by decide))).val ≠ (col (vertex 3 5 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e4_20 : (col (vertex 1 2 (by decide))).val ≠ (col (vertex 3 5 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e7_20 : (col (vertex 0 2 (by decide))).val ≠ (col (vertex 3 5 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e9_20 : (col (vertex 4 6 (by decide))).val ≠ (col (vertex 3 5 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e11_20 : (col (vertex 1 4 (by decide))).val ≠ (col (vertex 3 5 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e16_20 : (col (vertex 2 4 (by decide))).val ≠ (col (vertex 3 5 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e17_20 : (col (vertex 1 6 (by decide))).val ≠ (col (vertex 3 5 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e18_20 : (col (vertex 0 4 (by decide))).val ≠ (col (vertex 3 5 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have e19_20 : (col (vertex 2 6 (by decide))).val ≠ (col (vertex 3 5 (by decide))).val :=
    fun he => (hbad _ _ (by decide)) (Fin.ext he)
  have hvalid : valid 4 graphRows []
      [(col (vertex 0 1 (by decide))).val,
       (col (vertex 2 3 (by decide))).val,
       (col (vertex 4 5 (by decide))).val,
       (col (vertex 0 6 (by decide))).val,
       (col (vertex 1 2 (by decide))).val,
       (col (vertex 3 4 (by decide))).val,
       (col (vertex 5 6 (by decide))).val,
       (col (vertex 0 2 (by decide))).val,
       (col (vertex 1 3 (by decide))).val,
       (col (vertex 4 6 (by decide))).val,
       (col (vertex 0 5 (by decide))).val,
       (col (vertex 1 4 (by decide))).val,
       (col (vertex 2 5 (by decide))).val,
       (col (vertex 3 6 (by decide))).val,
       (col (vertex 0 3 (by decide))).val,
       (col (vertex 1 5 (by decide))).val,
       (col (vertex 2 4 (by decide))).val,
       (col (vertex 1 6 (by decide))).val,
       (col (vertex 0 4 (by decide))).val,
       (col (vertex 2 6 (by decide))).val,
       (col (vertex 3 5 (by decide))).val] := by
    simp [valid, graphRows, available, hcolor,
    e0_1, e0_2, e1_2, e1_3, e2_3, e2_4, e3_4, e0_5, e3_5,
    e4_5, e0_6, e1_6, e4_6, e5_6, e2_7, e5_7, e6_7, e2_8,
    e3_8, e6_8, e7_8, e0_9, e1_9, e4_9, e7_9, e8_9, e1_10,
    e4_10, e5_10, e8_10, e9_10, e1_11, e3_11, e6_11, e7_11, e10_11,
    e0_12, e3_12, e5_12, e8_12, e9_12, e11_12, e0_13, e2_13, e4_13,
    e7_13, e10_13, e11_13, e12_13, e2_14, e4_14, e6_14, e9_14, e11_14,
    e12_14, e1_15, e3_15, e5_15, e7_15, e9_15, e13_15, e14_15, e0_16,
    e3_16, e6_16, e8_16, e10_16, e13_16, e14_16, e15_16, e1_17, e2_17,
    e5_17, e7_17, e10_17, e12_17, e14_17, e16_17, e1_18, e4_18, e6_18,
    e8_18, e12_18, e13_18, e15_18, e17_18, e0_19, e2_19, e5_19, e8_19,
    e10_19, e11_19, e14_19, e15_19, e18_19, e0_20, e3_20, e4_20, e7_20,
    e9_20, e11_20, e16_20, e17_20, e18_20, e19_20]
  exact Bool.false_ne_true (no_coloring.symm.trans (search_complete _ _ _ _ hvalid))

#print axioms target_bound

end SharpBounds
