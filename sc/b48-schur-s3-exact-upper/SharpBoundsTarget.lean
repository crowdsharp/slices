import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sc/b48-schur-s3-exact-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Schur number `S(3) ≤ C`:
    every `3`-coloring of `{1, ..., N + 1}` (`N ≤ C`) contains a monochromatic solution to `x + y = z`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ N : ℕ, (N : ℝ) ≤ C ∧
    ∀ c : Fin (N + 1) → Fin 3,
      ∃ a b d : Fin (N + 1), (a.1 + 1) + (b.1 + 1) = (d.1 + 1) ∧
        c a = c b ∧ c b = c d

private def revPrefix (c : ℕ → Fin 3) : ℕ → List (Fin 3)
  | 0 => []
  | n+1 => c n :: revPrefix c n

private theorem revPrefix_length (c : ℕ → Fin 3) (n : ℕ) :
    (revPrefix c n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [revPrefix,List.length_cons,ih]

private theorem revPrefix_get (c : ℕ → Fin 3) (n a : ℕ) (ha : a < n) :
    (revPrefix c n)[a]? = some (c (n-1-a)) := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    cases a with
    | zero => simp only [revPrefix,List.getElem?_cons_zero,Nat.succ_sub_one,Nat.sub_zero]
    | succ a =>
      simp only [revPrefix,List.getElem?_cons_succ,Nat.succ_sub_one]
      rw [ih a (by omega),show n-1-a=n-(a+1) by omega]

private def tryColor (xs : List (Fin 3)) (col : Fin 3) : Bool :=
  (List.range xs.length).all (fun a =>
    !(xs[a]? == some col && xs[xs.length-1-a]? == some col))

private def enumSchur : ℕ → List (List (Fin 3))
  | 0 => [[]]
  | n+1 => (enumSchur n).flatMap (fun xs =>
      ([0,1,2].filter (tryColor xs)).map (fun col => col::xs))

private theorem mem_enumSchur (c : ℕ → Fin 3) (n : ℕ)
    (h : ∀ a b d : ℕ, d < n → a+1+(b+1)=d+1 → ¬ (c a=c b ∧ c b=c d)) :
    revPrefix c n ∈ enumSchur n := by
  induction n with
  | zero => exact List.mem_cons_self
  | succ n ih =>
    rw [enumSchur,revPrefix,List.mem_flatMap]
    refine ⟨revPrefix c n, ih (fun a b d hd he => h a b d (by omega) he),?_⟩
    apply List.mem_map.mpr
    refine ⟨c n, List.mem_filter.mpr ⟨?_,?_⟩, rfl⟩
    · generalize c n = col
      fin_cases col <;> decide
    · unfold tryColor
      rw [revPrefix_length]
      apply List.all_eq_true.mpr
      intro a ha
      have ha' := List.mem_range.mp ha
      rw [revPrefix_get c n a ha',revPrefix_get c n (n-1-a) (by omega),
        show n-1-(n-1-a)=a by omega]
      by_cases x : c (n-1-a) = c n
      · by_cases y : c a = c n
        · exact (h a (n-1-a) n (by omega) (by omega) ⟨y.trans x.symm,x⟩).elim
        · simp [x,y]
      · simp [x]

private theorem enumSchur14_empty : enumSchur 14 = [] := by rfl

theorem target_bound : target_pred (13) := by
  refine ⟨13,le_rfl,?_⟩
  intro c
  by_contra h
  let ext (n : ℕ) : Fin 3 := if hn : n < 14 then c ⟨n,hn⟩ else 0
  have hn : ∀ a b d : ℕ, d < 14 → a+1+(b+1)=d+1 →
      ¬ (ext a=ext b ∧ ext b=ext d) := by
    intro a b d hd he hc
    have ha : a < 14 := by omega
    have hb : b < 14 := by omega
    simp only [ext, dite_eq_left ha, dite_eq_left hb, dite_eq_left hd] at hc
    exact h ⟨⟨a,ha⟩,⟨b,hb⟩,⟨d,hd⟩,he,hc⟩
  have hmem := mem_enumSchur ext 14 hn
  rw [enumSchur14_empty] at hmem
  exact List.not_mem_nil hmem

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
