import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

namespace SeymourToft344

def edges : List (List (Fin 11)) :=
  [[0, 1, 8, 9], [2, 3, 8, 9], [4, 5, 8, 9], [6, 7, 8, 9], [0, 1, 8, 10], [2, 3, 8, 10], [4, 5, 8, 10], [6, 7, 8, 10], [0, 1, 9, 10], [2, 3, 9, 10], [4, 5, 9, 10], [6, 7, 9, 10], [0, 2, 4, 7], [0, 2, 5, 6], [0, 3, 4, 6], [0, 3, 5, 6], [0, 3, 5, 7], [1, 2, 4, 6], [1, 2, 5, 6], [1, 2, 5, 7], [1, 3, 4, 6], [1, 3, 4, 7], [1, 3, 5, 7]]

def family : Finset (Finset (Fin 11)) :=
  edges.toFinset.image List.toFinset

def mono (col : Fin 11 → Bool) (e : List (Fin 11)) : Bool :=
  e.all col || e.all (fun x => !col x)

def checkPrefix : (n : ℕ) → ((Fin n → Bool) → Bool) → Bool
  | 0, check => check (fun i => Fin.elim0 i)
  | n+1, check => checkPrefix n (fun col => check (Fin.cases false col)) &&
      checkPrefix n (fun col => check (Fin.cases true col))

theorem checkPrefix_sound (n : ℕ) (check : (Fin n → Bool) → Bool)
    (h : checkPrefix n check = true) (col : Fin n → Bool) : check col = true := by
  induction n with
  | zero =>
    have eq : col = (fun i => Fin.elim0 i) := funext fun i => Fin.elim0 i
    exact eq ▸ h
  | succ n ih =>
    have eq : Fin.cases (col 0) (fun i => col i.succ) = col := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [← eq]
    change (checkPrefix n (fun col => check (Fin.cases false col)) && checkPrefix n (fun col => check (Fin.cases true col))) = true at h
    have ht := Bool.and_eq_true_iff.mp h
    generalize col 0 = b
    cases b
    · exact ih _ ht.1 _
    · exact ih _ ht.2 _

set_option maxRecDepth 8192 in
theorem certificate (b c : Bool) :
    checkPrefix 9 (fun col => edges.any (mono (Fin.cases b (Fin.cases c col)))) = true := by
  cases b <;> cases c <;> rfl

theorem mono_exists (col : Fin 11 → Bool) :
    ∃ e ∈ family, (∀ x ∈ e, col x = true) ∨ (∀ x ∈ e, col x = false) := by
  have h0 : Fin.cases (col 0) (Fin.cases (col 1) (fun i : Fin 9 => col i.succ.succ)) = col := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) i
  have h := checkPrefix_sound 9 _ (certificate (col 0) (col 1))
    (fun i : Fin 9 => col i.succ.succ)
  change edges.any (mono (Fin.cases (col 0) (Fin.cases (col 1)
    (fun i : Fin 9 => col i.succ.succ)))) = true at h
  rw [h0] at h
  obtain ⟨e, he, hmono⟩ := List.any_eq_true.mp h
  refine ⟨e.toFinset, Finset.mem_image.mpr ⟨e, List.mem_toFinset.mpr he, rfl⟩, ?_⟩
  rcases Bool.or_eq_true_iff.mp hmono with hred | hblue
  · exact Or.inl (fun x hx => List.all_eq_true.mp hred x (List.mem_toFinset.mp hx))
  · refine Or.inr (fun x hx => ?_)
    have hc := List.all_eq_true.mp hblue x (List.mem_toFinset.mp hx)
    cases hcx : col x <;> simp [hcx] at hc ⊢

end SeymourToft344

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pr/b54-property-b-m4-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Property B Upper Bound `m(4) ≤ C`:
    existence of a `4`-uniform hypergraph with `≤ C` edges that admits no 2-coloring without a monochromatic edge. -/
def target_pred (C : ℝ) : Prop :=
  ∃ (v : ℕ) (H : Finset (Finset (Fin v))),
    (H.card : ℝ) ≤ C ∧
    (∀ e ∈ H, e.card = 4) ∧
    ∀ col : Fin v → Bool, ∃ e ∈ H, (∀ x ∈ e, col x = true) ∨ (∀ x ∈ e, col x = false)

theorem target_bound : target_pred (23) := by
  refine ⟨11, SeymourToft344.family, ?_, ?_, SeymourToft344.mono_exists⟩
  · have h : SeymourToft344.family.card ≤ 23 := by decide
    exact_mod_cast h
  · intro e he
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
    have hall : SeymourToft344.edges.all (fun l => decide (l.toFinset.card = 4)) = true := rfl
    exact of_decide_eq_true (List.all_eq_true.mp hall l (List.mem_toFinset.mp hl))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
