module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ra/b48-ramsey-r-3-6-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for `R(3, 6) ≥ C`:
    there exists a symmetric 2-coloring of the complete graph on `N` vertices (`C ≤ N + 1`)
    with no monochromatic `K_3` (color `true`) and no monochromatic `K_6` (color `false`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ (N : ℕ) (c : Fin N → Fin N → Bool),
    C ≤ (N : ℝ) + 1 ∧
    (∀ i j : Fin N, c i j = c j i) ∧
    (¬ ∃ S : Finset (Fin N), S.card = 3 ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y = true) ∧
    (¬ ∃ T : Finset (Fin N), T.card = 6 ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c x y = false)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (18) := by
  unfold target_pred
  let masks : Fin 17 → ℕ := ![115200, 75904, 38144, 106816, 86176, 11792, 23560, 34322, 18956, 4513, 65764, 33122, 8788, 20522, 8529, 2189, 1051]
  let adj (i j : Fin 17) := (masks i).testBit j.val
  let after (col : Bool) (i : Fin 17) (L : List (Fin 17)) :=
    L.filter (fun j => decide (i < j) && (adj i j == col))
  let check (col : Bool) (k : ℕ) : List (Fin 17) → Bool :=
    Nat.rec (fun _ => true) (fun _ prev L => L.any (fun x => prev (after col x L))) k
  have step (col : Bool) (k : ℕ) (L : List (Fin 17)) (S : Finset (Fin 17))
      (hcard : S.card = k) (hL : ∀ x ∈ S, x ∈ L)
      (hcol : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → adj x y = col) :
      check col k L = true := by
    induction k generalizing L S with
    | zero => rfl
    | succ k ih =>
      have hs : S.Nonempty := Finset.card_pos.mp (by omega)
      let m := S.min' hs
      have hm : m ∈ S := Finset.min'_mem S hs
      change (L.any (fun x => check col k (after col x L))) = true
      rw [List.any_eq_true]
      refine ⟨m, hL m hm, ih (after col m L) (S.erase m) ?_ ?_ ?_⟩
      · rw [Finset.card_erase_of_mem hm, hcard]
        omega
      · intro x hx
        have hx' := Finset.mem_erase.mp hx
        have hmx : m < x := lt_of_le_of_ne (Finset.min'_le S x hx'.2) (Ne.symm hx'.1)
        have hc := hcol m hm x hx'.2 hmx.ne
        simp only [after, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨hL x hx'.2, hmx, hc⟩
      · intro x hx y hy hxy
        exact hcol x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2 hxy
  let verts : List (Fin 17) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
  have proof_red (x : Fin 17) : check true 2 (after true x verts) = false := by
    fin_cases x <;> decide
  have proof_blue (x : Fin 17) : check false 5 (after false x verts) = false := by
    fin_cases x <;> decide
  have memv (x : Fin 17) : x ∈ verts := by
    fin_cases x <;> decide
  have none (col : Bool) (k : ℕ)
      (cert : ∀ x, check col k (after col x verts) = false)
      (S : Finset (Fin 17)) (hc : S.card = k + 1)
      (hm : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → adj x y = col) : False := by
    have h := step col (k+1) verts S hc (fun x _ => memv x) hm
    change (verts.any (fun x => check col k (after col x verts))) = true at h
    rw [List.any_eq_true] at h
    obtain ⟨x, _, hx⟩ := h
    rw [cert x] at hx
    contradiction
  refine ⟨17, adj, by norm_num, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · rintro ⟨S,hc,hm⟩
    exact none true 2 proof_red S hc hm
  · rintro ⟨S,hc,hm⟩
    exact none false 5 proof_blue S hc hm

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
