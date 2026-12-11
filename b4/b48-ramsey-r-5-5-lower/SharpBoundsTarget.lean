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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ra/b48-ramsey-r-5-5-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for `R(5, 5) ≥ C`:
    there exists a symmetric 2-coloring of the complete graph on `N` vertices (`C ≤ N + 1`)
    with no monochromatic `K_5` (color `true`) and no monochromatic `K_5` (color `false`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ (N : ℕ) (c : Fin N → Fin N → Bool),
    C ≤ (N : ℝ) + 1 ∧
    (∀ i j : Fin N, c i j = c j i) ∧
    (¬ ∃ S : Finset (Fin N), S.card = 5 ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y = true) ∧
    (¬ ∃ T : Finset (Fin N), T.card = 5 ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c x y = false)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (43) := by
  unfold target_pred
  let masks : Fin 42 → ℕ := ![1139573399136, 2500436905360, 1561790522080, 3123547570640, 3562820363146, 4114865099589, 2414515753773, 1586221114142, 3181056688890, 2030509228533, 2787047241731, 1945372390403, 202841631841, 2399245261972, 409566162066, 1774326471784, 1807214769546, 800857016419, 506521130131, 3129522453061, 3614406380653, 4149287660702, 74871674701, 1894305105695, 2708288572207, 1446286176897, 3162621600066, 2969010762834, 1596236953761, 2674997992774, 2049442270857, 4012357005076, 3909910581405, 3632353407086, 1184893368634, 2900723693109, 2767499215608, 1411929027060, 697785142158, 3684220768040, 2919817644725, 1768137696634]
  let adj (i j : Fin 42) := (masks i).testBit j.val
  let after (col : Bool) (i : Fin 42) (L : List (Fin 42)) :=
    L.filter (fun j => decide (i < j) && (adj i j == col))
  let check (col : Bool) (k : ℕ) : List (Fin 42) → Bool :=
    Nat.rec (fun _ => true) (fun _ prev L => L.any (fun x => prev (after col x L))) k
  have step (col : Bool) (k : ℕ) (L : List (Fin 42)) (S : Finset (Fin 42))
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
  let verts : List (Fin 42) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41]
  have proof_red (x : Fin 42) : check true 4 (after true x verts) = false := by
    fin_cases x <;> decide
  have proof_blue (x : Fin 42) : check false 4 (after false x verts) = false := by
    fin_cases x <;> decide
  have memv (x : Fin 42) : x ∈ verts := by
    fin_cases x <;> decide
  have none (col : Bool) (k : ℕ)
      (cert : ∀ x, check col k (after col x verts) = false)
      (S : Finset (Fin 42)) (hc : S.card = k + 1)
      (hm : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → adj x y = col) : False := by
    have h := step col (k+1) verts S hc (fun x _ => memv x) hm
    change (verts.any (fun x => check col k (after col x verts))) = true at h
    rw [List.any_eq_true] at h
    obtain ⟨x, _, hx⟩ := h
    rw [cert x] at hx
    contradiction
  refine ⟨42, adj, by norm_num, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · rintro ⟨S,hc,hm⟩
    exact none true 4 proof_red S hc hm
  · rintro ⟨S,hc,hm⟩
    exact none false 4 proof_blue S hc hm

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
