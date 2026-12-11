/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under va/b44-van-der-waerden-w3-3-chvatal-exact-27/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Exact 3-Color 3-AP Van der Waerden Number W(3; 3) ≤ C (Chvátal 1970: Every 3-Coloring of [1, 27] Has a 3-AP) (`min{N >= 1 : forall c : [1, N] -> {0,1,2}, exists a, d >= 1, a+2d <= N and c(a)=c(a+d)=c(a+2d)} <= C  (35 -> sharp 27)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ N ∈ Finset.Icc 1 35, (∀ c : ℕ → Fin 3, ∃ a ∈ Finset.Icc 1 N, ∃ d ∈ Finset.Icc 1 N, a + 2 * d ≤ N ∧ c a = c (a + d) ∧ c (a + d) = c (a + 2 * d)) ∧ ((N : ℕ) : ℝ) ≤ C

private def colorPrefix (c : ℕ → Fin 3) : ℕ → List (Fin 3)
  | 0 => []
  | k+1 => c (k+1) :: colorPrefix c k

private theorem colorPrefix_length (c : ℕ → Fin 3) (k : ℕ) :
    (colorPrefix c k).length = k := by
  induction k with
  | zero => rfl
  | succ n ih => simp [colorPrefix,ih]

private theorem colorPrefix_index (c : ℕ → Fin 3) (k i : ℕ) (hi : i < k) :
    ((colorPrefix c k)[i]?).getD 0 = c (k-i) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [colorPrefix,List.getElem?_cons_succ]
      rw [ih i (by omega)]
      congr 1 <;> omega

private def scanLegal (x : Fin 3) : ℕ → List (Fin 3) → List (Fin 3) → Bool
  | 0, _, _ => true
  | fuel + 1, near, far =>
    decide ((near[0]?).getD 0 ≠ x ∨ (far[1]?).getD 0 ≠ x) &&
      scanLegal x fuel near.tail far.tail.tail

private theorem scanLegal_eq (x : Fin 3) (fuel : ℕ) (near far : List (Fin 3)) :
    scanLegal x fuel near far = (List.range fuel).all (fun i =>
      decide ((near[i]?).getD 0 ≠ x ∨ (far[2*i+1]?).getD 0 ≠ x)) := by
  induction fuel generalizing near far with
  | zero => rfl
  | succ fuel ih =>
    simp only [scanLegal, ih, List.range_succ_eq_map, List.all_cons, List.all_map,
      List.getElem?_tail, Nat.add_assoc, Nat.reduceAdd]
    rfl

private def legalColor (xs : List (Fin 3)) (x : Fin 3) : Bool :=
  scanLegal x (xs.length / 2) xs xs

private theorem legalColor_eq (xs : List (Fin 3)) (x : Fin 3) :
    legalColor xs x = (List.range (xs.length / 2)).all (fun i =>
      decide ((xs[i]?).getD 0 ≠ x ∨ (xs[2*i+1]?).getD 0 ≠ x)) :=
  scanLegal_eq x (xs.length / 2) xs xs

private def hasCompletion : ℕ → List (Fin 3) → Bool
  | 0, _ => true
  | fuel+1, xs => ([0, 1, 2] : List (Fin 3)).any fun x =>
    legalColor xs x && hasCompletion fuel (x::xs)

/-- Interchange the two nonzero colors while keeping the normalized first color. -/
private def swapColor (x : Fin 3) : Fin 3 :=
  if x = 1 then 2 else if x = 2 then 1 else 0

private theorem swapColor_involutive : Function.Involutive swapColor := by
  intro x
  fin_cases x <;> decide

private theorem swappedIndex (xs : List (Fin 3)) (i : ℕ) :
    ((xs.map swapColor)[i]?).getD 0 = swapColor ((xs[i]?).getD 0) := by
  rw [List.getElem?_map]
  cases xs[i]? <;> rfl

private theorem legalColor_swap (xs : List (Fin 3)) (x : Fin 3) :
    legalColor (xs.map swapColor) (swapColor x) = legalColor xs x := by
  simp only [legalColor_eq, List.length_map, swappedIndex]
  apply List.all_congr rfl
  intro i
  apply Bool.eq_iff_iff.mpr
  have hne (a b : Fin 3) : swapColor a ≠ swapColor b ↔ a ≠ b :=
    ⟨fun h e => h (congrArg swapColor e), fun h e => h (swapColor_involutive.injective e)⟩
  simp only [decide_eq_true_eq, hne]

private theorem completion_swap (fuel : ℕ) (xs : List (Fin 3)) :
    hasCompletion fuel (xs.map swapColor) = hasCompletion fuel xs := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ fuel ih =>
    have h (x : Fin 3) :
        (legalColor (xs.map swapColor) (swapColor x) &&
          hasCompletion fuel (swapColor x :: xs.map swapColor)) =
        (legalColor xs x && hasCompletion fuel (x :: xs)) := by
      rw [legalColor_swap, ← List.map_cons, ih]
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp only [show swapColor 0 = 0 by decide, show swapColor 1 = 2 by decide,
      show swapColor 2 = 1 by decide] at h0 h1 h2
    simp only [hasCompletion, List.any_cons, List.any_nil, Bool.false_or, h0, h1, h2, Bool.or_comm]

private theorem legalChosenColor (c : ℕ → Fin 3) (N k : ℕ) (hk : k+1 ≤ N)
    (hno : ∀ a d : ℕ, 1 ≤ a → 1 ≤ d → a+2*d ≤ N →
      c a = c (a+d) → c (a+d) = c (a+2*d) → False) :
    legalColor (colorPrefix c k) (c (k+1)) = true := by
  rw [legalColor_eq]
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range.mp hi
  rw [colorPrefix_length] at hi'
  apply decide_eq_true
  rw [colorPrefix_index c k i (by omega), colorPrefix_index c k (2*i+1) (by omega)]
  by_contra! hsame
  let a := k-(2*i+1)
  let d := i+1
  have hadd : a+d=k-i := by dsimp [a,d]; omega
  have hend : a+2*d=k+1 := by dsimp [a,d]; omega
  exact hno a d (by dsimp [a]; omega) (by dsimp [d]; omega)
    (by rwa [hend]) (by rw [hadd]; exact hsame.2.trans hsame.1.symm)
    (by simpa only [hadd,hend] using hsame.1)

private theorem completionFromAvoidance (c : ℕ → Fin 3) (N k fuel : ℕ)
    (hk : k+fuel ≤ N)
    (hno : ∀ a d : ℕ, 1 ≤ a → 1 ≤ d → a+2*d ≤ N →
      c a = c (a+d) → c (a+d) = c (a+2*d) → False) :
    hasCompletion fuel (colorPrefix c k) = true := by
  induction fuel generalizing k with
  | zero => rfl
  | succ fuel ih =>
    apply List.any_eq_true.mpr
    have hcol : c (k+1) ∈ ([0,1,2] : List (Fin 3)) := by
      generalize c (k+1) = x
      fin_cases x <;> decide
    refine ⟨c (k+1), hcol, Bool.and_eq_true_iff.mpr ⟨legalChosenColor c N k (by omega) hno, ?_⟩⟩
    exact ih (k+1) (by omega)

section

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem noColorTail3 : hasCompletion 23 [0,1,0,0] = false := by
  decide +kernel

private theorem noColorTail4 : hasCompletion 23 [1,1,0,0] = false := by
  decide +kernel

private theorem noColorTail7 : hasCompletion 23 [1,2,0,0] = false := by
  decide +kernel

private theorem noColorTail9 : hasCompletion 23 [0,0,1,0] = false := by
  decide +kernel

private theorem noColorTail10 : hasCompletion 23 [1,0,1,0] = false := by
  decide +kernel

private theorem noColorTail12 : hasCompletion 23 [0,1,1,0] = false := by
  decide +kernel

private theorem noColorTail16 : hasCompletion 23 [1,2,1,0] = false := by
  decide +kernel

private theorem noColorTail19 : hasCompletion 23 [1,0,2,0] = false := by
  decide +kernel

private theorem noColorTail21 : hasCompletion 23 [0,1,2,0] = false := by
  decide +kernel

private theorem noColorTail22 : hasCompletion 23 [1,1,2,0] = false := by
  decide +kernel

private theorem noColorTail25 : hasCompletion 23 [1,2,2,0] = false := by
  decide +kernel

end

private theorem noInitialColor (x y z : Fin 3)
    (hfirst : ¬ ((0 : Fin 3) = x ∧ x = y)) (hsecond : ¬ (x = y ∧ y = z)) :
    hasCompletion 23 [z,y,x,0] = false := by
  fin_cases x <;> fin_cases y <;> fin_cases z
  · exact False.elim (hfirst (by decide))
  · exact False.elim (hfirst (by decide))
  · exact False.elim (hfirst (by decide))
  · exact noColorTail3
  · exact noColorTail4
  · exact (completion_swap 23 [1,2,0,0]).trans noColorTail7
  · exact (completion_swap 23 [0,1,0,0]).trans noColorTail3
  · exact noColorTail7
  · exact (completion_swap 23 [1,1,0,0]).trans noColorTail4
  · exact noColorTail9
  · exact noColorTail10
  · exact (completion_swap 23 [1,0,2,0]).trans noColorTail19
  · exact noColorTail12
  · exact False.elim (hsecond (by decide))
  · exact (completion_swap 23 [1,2,2,0]).trans noColorTail25
  · exact (completion_swap 23 [0,1,2,0]).trans noColorTail21
  · exact noColorTail16
  · exact (completion_swap 23 [1,1,2,0]).trans noColorTail22
  · exact (completion_swap 23 [0,0,1,0]).trans noColorTail9
  · exact noColorTail19
  · exact (completion_swap 23 [1,0,1,0]).trans noColorTail10
  · exact noColorTail21
  · exact noColorTail22
  · exact (completion_swap 23 [1,2,1,0]).trans noColorTail16
  · exact (completion_swap 23 [0,1,1,0]).trans noColorTail12
  · exact noColorTail25
  · exact False.elim (hsecond (by decide))

attribute [local irreducible] hasCompletion

private theorem normalizedCannotAvoid
    (checked : ∀ x y z : Fin 3, ¬ ((0 : Fin 3) = x ∧ x = y) →
      ¬ (x = y ∧ y = z) → hasCompletion 23 [z,y,x,0] = false)
    (c : ℕ → Fin 3) (hone : c 1 = 0)
    (hno : ∀ a d : ℕ, 1 ≤ a → 1 ≤ d → a+2*d ≤ 27 →
      c a = c (a+d) → c (a+d) = c (a+2*d) → False) : False := by
  have hfirst : ¬ ((0 : Fin 3) = c 2 ∧ c 2 = c 3) := by
    rintro ⟨h₁,h₂⟩
    exact hno 1 1 (by decide) (by decide) (by decide) (hone.trans h₁) h₂
  have hsecond : ¬ (c 2 = c 3 ∧ c 3 = c 4) := by
    rintro ⟨h₁,h₂⟩
    exact hno 2 1 (by decide) (by decide) (by decide) h₁ h₂
  have hp := completionFromAvoidance c 27 4 23 (by decide) hno
  have hbad := checked (c 2) (c 3) (c 4) hfirst hsecond
  have heq : colorPrefix c 4 = [c 4,c 3,c 2,0] := by
    change [c 4,c 3,c 2,c 1] = _
    rw [hone]
  rw [heq,hbad] at hp
  contradiction

private theorem progressionInEveryColoring
    (checked : ∀ x y z : Fin 3, ¬ ((0 : Fin 3) = x ∧ x = y) →
      ¬ (x = y ∧ y = z) → hasCompletion 23 [z,y,x,0] = false)
    (c : ℕ → Fin 3) :
    ∃ a ∈ Finset.Icc 1 27, ∃ d ∈ Finset.Icc 1 27,
      a+2*d ≤ 27 ∧ c a = c (a+d) ∧ c (a+d) = c (a+2*d) := by
  classical
  by_contra hn
  have hno (a d : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) (he : a+2*d ≤ 27)
      (h₁ : c a = c (a+d)) (h₂ : c (a+d) = c (a+2*d)) : False := by
    exact hn ⟨a, Finset.mem_Icc.mpr ⟨ha, by omega⟩, d,
      Finset.mem_Icc.mpr ⟨hd, by omega⟩, he, h₁, h₂⟩
  let perm : Fin 3 ≃ Fin 3 := Equiv.swap (c 1) 0
  let c' (i : ℕ) : Fin 3 := perm (c i)
  have hone : c' 1 = 0 := by simp [c',perm]
  have hno' (a d : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) (he : a+2*d ≤ 27)
      (h₁ : c' a = c' (a+d)) (h₂ : c' (a+d) = c' (a+2*d)) : False :=
    hno a d ha hd he (perm.injective h₁) (perm.injective h₂)
  exact normalizedCannotAvoid checked c' hone hno'

theorem target_bound : target_pred 27 := by
  unfold target_pred
  refine ⟨27, Finset.mem_Icc.mpr ⟨by decide, by decide⟩,
    progressionInEveryColoring noInitialColor, ?_⟩
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
