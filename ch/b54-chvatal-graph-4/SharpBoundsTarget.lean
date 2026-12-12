import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ch/b54-chvatal-graph-4/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for a Triangle-Free `12`-Vertex Graph with Chromatic Number `≥ C` (Grötzsch/Chvátal):
    existence of a simple triangle-free graph on `Fin 12` that admits no proper `k`-coloring for `k < C`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ adj : Fin 12 → Fin 12 → Bool,
    (∀ u, adj u u = false) ∧ (∀ u v, adj u v = adj v u) ∧
    (∀ a b c : Fin 12, ¬ (adj a b = true ∧ adj b c = true ∧ adj c a = true)) ∧
    ∀ (k : ℕ), (k : ℝ) < C → ∀ col : Fin 12 → Fin k,
      ∃ u v : Fin 12, adj u v = true ∧ col u = col v

private def neighbors : ℕ → List ℕ
  | 0 => [1, 4, 6, 9]
  | 1 => [0, 2, 5, 7]
  | 2 => [1, 3, 6, 8]
  | 3 => [2, 4, 7, 9]
  | 4 => [0, 3, 5, 8]
  | 5 => [1, 4, 10]
  | 6 => [0, 2, 10]
  | 7 => [1, 3, 10]
  | 8 => [2, 4, 10]
  | 9 => [0, 3, 10]
  | 10 => [5, 6, 7, 8, 9]
  | _ => []

private def edge (i j : ℕ) : Bool := (neighbors i).contains j

private def extensionAllowed (pref : List ℕ) (c : ℕ) : Bool :=
  (List.range pref.length).all fun j =>
    !(edge pref.length j && c == pref[j]!)

private def colorSearch : ℕ → List ℕ → Bool
  | 0, _ => true
  | n+1, pref => ([0,1,2] : List ℕ).any fun c =>
    extensionAllowed pref c && colorSearch n (pref ++ [c])

private theorem colorSearch_sound
    (f : ℕ → ℕ) (N : ℕ) (hf : ∀ i, f i < 3)
    (hproper : ∀ i j, i < N → j < N → edge i j = true → f i ≠ f j)
    (fuel n : ℕ) (hN : n+fuel ≤ N) :
    colorSearch fuel ((List.range n).map f) = true := by
  induction fuel generalizing n with
  | zero => rfl
  | succ t ih =>
    rw [colorSearch, List.any_eq_true]
    refine ⟨f n, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      have h := hf n
      omega
    · rw [Bool.and_eq_true]
      refine ⟨?_,?_⟩
      · unfold extensionAllowed
        simp only [List.length_map, List.length_range, List.all_eq_true, List.mem_range]
        intro j hj
        rw [getElem!_pos ((List.range n).map f) j (by simpa only [List.length_map, List.length_range] using hj),
          List.getElem_map, List.getElem_range]
        cases he : edge n j
        · simp only [Bool.false_and, Bool.not_false]
        · have hne := hproper n j (by omega) (by omega) he
          simpa only [Bool.true_and, Nat.not_beq_eq_true_eq] using hne
      · have h := ih (n+1) (by omega)
        rwa [List.range_succ, List.map_append, List.map_cons, List.map_nil] at h

set_option maxRecDepth 10000 in
private theorem searchFails : colorSearch 11 [] = false := rfl

private theorem noSmallColoring {k : ℕ} (hk : k ≤ 3) (col : Fin 11 → Fin k) :
    ∃ u v : Fin 11, edge u.val v.val = true ∧ col u = col v := by
  by_contra! h
  let f := fun i : ℕ => (col ⟨i%11, Nat.mod_lt _ (by decide)⟩).val
  have hf (i : ℕ) : f i < 3 := (col _).isLt.trans_le hk
  have hp : ∀ i j, i < 11 → j < 11 → edge i j = true → f i ≠ f j := by
    intro i j hi hj he
    have hne := h ⟨i,hi⟩ ⟨j,hj⟩ he
    intro hv
    unfold f at hv
    simp only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv
    exact hne (Fin.ext hv)
  have hh := colorSearch_sound f 11 hf hp 11 0 (by decide)
  simp only [List.range_zero, List.map_nil, searchFails, Bool.false_eq_true] at hh

theorem target_bound : target_pred (4) := by
  refine ⟨fun i j => edge i.val j.val, by decide, by decide, by decide, ?_⟩
  intro k hk col
  have hk' : k < 4 := by exact_mod_cast hk
  obtain ⟨u,v,hE,hC⟩ := noSmallColoring (by omega : k ≤ 3)
    (fun i : Fin 11 => col i.castSucc)
  exact ⟨u.castSucc,v.castSucc,hE,hC⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
