import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (M : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/co/b47-code-a-18-6-open-upper/ (exclude .lake/) -/



open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: upper bound `A(18, 6) ≤ M` for every binary code
    `C ⊆ (Fin 18 → Bool)` of minimum Hamming distance `≥ 6`. -/
def target_pred (M : ℝ) : Prop :=
  ∀ C : Finset (Fin 18 → Bool),
    (∀ u ∈ C, ∀ v ∈ C, u ≠ v →
      6 ≤ (Finset.univ.filter (fun i : Fin 18 => u i ≠ v i)).card) →
    (C.card : ℝ) ≤ M

end SharpBounds

open Finset Polynomial
open scoped symmDiff

namespace BinaryFourier

abbrev Word := Finset (Fin 18)

def phase (S A : Word) : ℤ := ∏ i ∈ S, if i ∈ A then (-1 : ℤ) else 1

theorem phase_empty (A : Word) : phase ∅ A = 1 := by simp [phase]

theorem phase_symmDiff (S A B : Word) : phase S (A ∆ B) = phase S A * phase S B := by
  unfold phase
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> norm_num [Finset.mem_symmDiff, ha, hb]

theorem phase_eq_pow (S A : Word) : phase S A = (-1 : ℤ) ^ (S ∩ A).card := by
  have h := Finset.prod_filter_mul_prod_filter_not S (fun i => i ∈ A)
    (fun i => if i ∈ A then (-1 : ℤ) else 1)
  unfold phase
  rw [← h]
  have hl : (∏ i ∈ S.filter (fun i => i ∈ A), if i ∈ A then (-1 : ℤ) else 1) =
      (-1 : ℤ) ^ (S ∩ A).card := by
    rw [← Finset.filter_mem_eq_inter]
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    exact if_pos (Finset.mem_filter.mp hi).2
  rw [hl]
  have hr : (∏ i ∈ S.filter (fun i => i ∉ A), if i ∈ A then (-1 : ℤ) else 1) = 1 := by
    exact Finset.prod_eq_one (fun i hi => if_neg ((Finset.mem_filter.mp hi).2))
  rw [hr, mul_one]

theorem phase_sign (S A : Word) : phase S A = 1 ∨ phase S A = -1 := by
  rw [phase_eq_pow]
  rcases Nat.even_or_odd (S ∩ A).card with h | h
  · left
    exact h.neg_one_pow
  · right
    exact h.neg_one_pow

theorem phase_univ_even (A : Word) : phase univ A = 1 ↔ Even A.card := by
  rw [phase_eq_pow, Finset.univ_inter]
  constructor
  · intro h
    rcases Nat.even_or_odd A.card with h' | h'
    · exact h'
    · rw [h'.neg_one_pow] at h
      norm_num at h
  · intro h
    exact h.neg_one_pow

def weight : ℕ → ℤ
  | 0 => 480
  | 1 => 290
  | 2 => 160
  | 3 => 80
  | 4 => 32
  | 5 => 10
  | 9 => 1
  | _ => 0

theorem weight_nonneg (j : ℕ) : 0 ≤ weight j := by
  unfold weight
  split <;> norm_num

@[irreducible] def words : Finset Word := (univ : Word).powerset

theorem mem_words (S : Word) : S ∈ words := by
  unfold words
  exact Finset.mem_powerset.mpr (Finset.subset_univ _)

noncomputable def poly (a b : ℕ) : ℤ[X] := (1 + X)^a * (1 - X)^b

theorem poly_prod (A : Word) :
    poly (18 - A.card) A.card =
      ∏ i : Fin 18, (C (if i ∈ A then (-1 : ℤ) else 1) * X + 1) := by
  let f (i : Fin 18) : ℤ[X] := C (if i ∈ A then (-1 : ℤ) else 1) * X + 1
  have e (i : Fin 18) (hi : i ∈ A) : f i = 1 - X := by
    simp [f, hi]
    ring
  have e' (i : Fin 18) (hi : i ∉ A) : f i = 1 + X := by
    simp [f, hi, add_comm]
  change poly (18 - A.card) A.card = ∏ i ∈ (univ : Word), f i
  rw [← Finset.prod_filter_not_mul_prod_filter _ (fun i => i ∈ A)]
  have hf : (univ : Word).filter (fun i => i ∈ A) = A := by ext; simp
  have hnf : (univ : Word).filter (fun i => i ∉ A) = univ \ A := by ext; simp
  rw [hf, hnf]
  unfold poly
  have hcard : ((univ : Word) \ A).card = 18 - A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A)]
    simp
  rw [← hcard, ← Finset.prod_const, ← Finset.prod_const]
  congr 1
  · exact Finset.prod_congr rfl (fun i hi => (e' i (Finset.mem_sdiff.mp hi).2).symm)
  · exact Finset.prod_congr rfl (fun i hi => (e i hi).symm)

theorem coeff_phase_prod (I A : Word) (j : ℕ) :
    (∏ i ∈ I, (C (if i ∈ A then (-1 : ℤ) else 1) * X + 1)).coeff j =
      ∑ S ∈ I.powerset, if S.card = j then phase S A else 0 := by
  rw [Finset.prod_add]
  simp only [Finset.prod_const_one, mul_one, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro S hS
  simp only [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const, Polynomial.coeff_C_mul_X_pow]
  simp [phase, eq_comm]

theorem coeff_poly (A : Word) (j : ℕ) :
    (poly (18 - A.card) A.card).coeff j =
      ∑ S ∈ words, if S.card = j then phase S A else 0 := by
  rw [poly_prod, words]
  exact coeff_phase_prod univ A j

def plusCoeff : ℕ → ℕ → ℤ
  | 0, j => if j = 0 then 1 else 0
  | _+1, 0 => 1
  | a+1, j+1 => plusCoeff a (j+1) + plusCoeff a j

def mixedCoeff (a : ℕ) : ℕ → ℕ → ℤ
  | 0, j => plusCoeff a j
  | _+1, 0 => 1
  | b+1, j+1 => mixedCoeff a b (j+1) - mixedCoeff a b j

theorem plusCoeff_eq (a j : ℕ) : ((1 + X : ℤ[X])^a).coeff j = plusCoeff a j := by
  induction a generalizing j with
  | zero => simp [plusCoeff, Polynomial.coeff_one]
  | succ a ih =>
    cases j with
    | zero =>
      have h0 : plusCoeff a 0 = 1 := by cases a <;> simp [plusCoeff]
      simpa [pow_succ, Polynomial.mul_coeff_zero, ih, plusCoeff] using h0
    | succ j =>
      rw [pow_succ, mul_add, mul_one, Polynomial.coeff_add, Polynomial.coeff_mul_X]
      simp only [plusCoeff, ih, Nat.add_sub_cancel]

theorem mixedCoeff_eq (a b j : ℕ) : (poly a b).coeff j = mixedCoeff a b j := by
  induction b generalizing j with
  | zero => simp [poly, mixedCoeff, plusCoeff_eq]
  | succ b ih =>
    have h : poly a (b+1) = poly a b * (1-X) := by simp [poly, pow_succ, mul_assoc]
    rw [h]
    cases j with
    | zero => cases b <;> cases a <;> simp [Polynomial.mul_coeff_zero, ih, mixedCoeff, plusCoeff]
    | succ j =>
      rw [mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X]
      simp only [mixedCoeff, ih, Nat.add_sub_cancel]

/-- The coefficients are an integer scaling of a Krawtchouk dual polynomial. -/
def kernel (d : ℕ) : ℤ := ∑ j ∈ Finset.range 19, weight j * mixedCoeff (18-d) d j

theorem sum_phase (A : Word) : (∑ S ∈ words, weight S.card * phase S A) = kernel A.card := by
  unfold kernel
  simp only [← mixedCoeff_eq, coeff_poly, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.sum_eq_single S.card]
  · simp
  · intro j hj hne
    simp [Ne.symm hne]
  · intro hn
    exfalso
    have hcard := Finset.card_le_card (Finset.subset_univ S)
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    exact hn (Finset.mem_range.mpr (by omega))

set_option maxHeartbeats 800000 in
theorem kernel_table (d : ℕ) (h : d ≤ 18) (he : Even d) :
    kernel d = if d = 0 then 327680 else if d = 2 then 81920 else
      if d = 4 then 16384 else if d = 18 then -81920 else 0 := by
  rw [Nat.even_iff] at he
  interval_cases d <;> norm_num at he <;> decide +kernel

def separated (D : Finset Word) : Prop :=
  ∀ A ∈ D, ∀ B ∈ D, A ≠ B → 6 ≤ (A ∆ B).card

theorem word_card_le (A : Word) : A.card ≤ 18 := by
  simpa using Finset.card_le_card (Finset.subset_univ A)

theorem card_symmDiff_add (A B : Word) :
    (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint]
  · have ha := Finset.card_sdiff_add_card_inter A B
    have hb := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm B A] at hb
    omega
  · exact Finset.disjoint_left.mpr (fun i h h' =>
      (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp h').1)

def evenWord (A : Word) : Word := if Even A.card then A else A ∆ {0}

theorem evenWord_even (A : Word) : Even (evenWord A).card := by
  apply (phase_univ_even _).mp
  by_cases ha : Even A.card
  · simpa only [evenWord, if_pos ha] using (phase_univ_even A).mpr ha
  · have ho : Odd A.card := (Nat.even_or_odd _).resolve_left ha
    have hphase : phase univ A = -1 := by
      rw [phase_eq_pow, Finset.univ_inter, ho.neg_one_pow]
    rw [evenWord, if_neg ha, phase_symmDiff, hphase]
    have hp : phase univ ({0} : Word) = -1 := by
      rw [phase_eq_pow, Finset.univ_inter, Finset.card_singleton]
      norm_num
    rw [hp]
    norm_num

theorem even_diff {A B : Word} (ha : Even A.card) (hb : Even B.card) :
    Even (A ∆ B).card := by
  apply (phase_univ_even _).mp
  rw [phase_symmDiff, (phase_univ_even _).mpr ha, (phase_univ_even _).mpr hb, one_mul]

theorem evenWord_mem {A : Word} {i : Fin 18} (hi : i ≠ 0) :
    i ∈ evenWord A ↔ i ∈ A := by
  unfold evenWord
  split <;> simp [Finset.mem_symmDiff, hi]

theorem original_card_le (A B : Word) :
    (A ∆ B).card ≤ (evenWord A ∆ evenWord B).card + 1 := by
  have hsub : A ∆ B ⊆ insert 0 (evenWord A ∆ evenWord B) := by
    intro i hi
    by_cases h : i = 0
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert.mpr (Or.inr (by
        simpa only [Finset.mem_symmDiff, evenWord_mem h] using hi))
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

theorem evenCode (D : Finset Word) (hd : separated D) :
    ∃ E : Finset Word, E.card = D.card ∧ separated E ∧ ∀ A ∈ E, Even A.card := by
  refine ⟨D.image evenWord, Finset.card_image_of_injOn ?_, ?_, ?_⟩
  · intro A hA B hB heq
    by_contra h
    have h₁ := hd A hA B hB h
    have h₂ := original_card_le A B
    rw [heq, symmDiff_self] at h₂
    change (A ∆ B).card ≤ (∅ : Word).card + 1 at h₂
    simp at h₂
    omega
  · intro A hA B hB hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hB
    have h := original_card_le a b
    have h₁ := hd a ha b hb (fun heq => hne (congrArg evenWord heq))
    obtain ⟨k, hk⟩ := even_diff (evenWord_even a) (evenWord_even b)
    omega
  · intro A ha
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha
    exact evenWord_even a

theorem sign_prod {α : Type} (D : Finset α) (f : α → ℤ)
    (hf : ∀ x ∈ D, f x = 1 ∨ f x = -1) :
    (∏ x ∈ D, f x) = (-1 : ℤ) ^ (D.filter (fun x => f x = -1)).card := by
  rw [← Finset.prod_filter_mul_prod_filter_not D (fun x => f x = -1)]
  have hp : (∏ x ∈ D.filter (fun x => f x = -1), f x) =
      (-1 : ℤ) ^ (D.filter (fun x => f x = -1)).card := by
    exact Finset.prod_eq_pow_card (fun x hx => (Finset.mem_filter.mp hx).2)
  have hq : (∏ x ∈ D.filter (fun x => f x ≠ -1), f x) = 1 := by
    apply Finset.prod_eq_one
    intro x hx
    exact (hf x (Finset.mem_filter.mp hx).1).resolve_right (Finset.mem_filter.mp hx).2
  rw [hp, hq, mul_one]

theorem sign_sum {α : Type} (D : Finset α) (f : α → ℤ)
    (hf : ∀ x ∈ D, f x = 1 ∨ f x = -1) :
    (∑ x ∈ D, f x) = (D.card : ℤ) - 2 * ((D.filter (fun x => f x = -1)).card : ℤ) := by
  let P := D.filter (fun x => f x = -1)
  let Q := D.filter (fun x => f x ≠ -1)
  have hp : (∑ x ∈ P, f x) = -(P.card : ℤ) := by
    calc
      _ = ∑ _x ∈ P, (-1 : ℤ) := Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
      _ = _ := by simp
  have hq : (∑ x ∈ Q, f x) = (Q.card : ℤ) := by
    calc
      _ = ∑ _x ∈ Q, (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro x hx
        exact (hf x (Finset.mem_filter.mp hx).1).resolve_right (Finset.mem_filter.mp hx).2
      _ = _ := by simp
  rw [← Finset.sum_filter_add_sum_filter_not D (fun x => f x = -1)]
  change (∑ x ∈ P, f x) + (∑ x ∈ Q, f x) = _
  rw [hp, hq]
  have hcard : P.card + Q.card = D.card := Finset.card_filter_add_card_filter_not (fun x => f x = -1)
  change -(P.card : ℤ) + (Q.card : ℤ) = (D.card : ℤ) - 2 * (P.card : ℤ)
  omega

def center (D : Finset Word) : Word :=
  univ.filter (fun i => (∏ A ∈ D, if i ∈ A then (-1 : ℤ) else 1) = -1)

theorem center_phase (D : Finset Word) (S : Word) :
    phase S (center D) = ∏ A ∈ D, phase S A := by
  unfold phase
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i hi
  have hsign : (∏ A ∈ D, if i ∈ A then (-1 : ℤ) else 1) = 1 ∨
      (∏ A ∈ D, if i ∈ A then (-1 : ℤ) else 1) = -1 := by
    rw [sign_prod D _ (by intro A hA; split <;> simp)]
    rcases Nat.even_or_odd (D.filter (fun A => (if i ∈ A then (-1 : ℤ) else 1) = -1)).card with h | h
    · exact Or.inl h.neg_one_pow
    · exact Or.inr h.neg_one_pow
  rcases hsign with h | h <;> simp [center, h]

theorem translation_cancel (Z A B : Word) : (Z ∆ A) ∆ (Z ∆ B) = A ∆ B := by
  rw [symmDiff_right_comm Z A (Z ∆ B), symmDiff_symmDiff_cancel_left, symmDiff_comm]

/-- Translation by the coordinate-wise sum of an odd code makes each character product one. -/
theorem centeredCode (D : Finset Word) (hc : D.card = 681) (hd : separated D)
    (he : ∀ A ∈ D, Even A.card) :
    ∃ E : Finset Word, E.card = 681 ∧ separated E ∧ (∀ A ∈ E, Even A.card) ∧
      ∀ S : Word, (∏ A ∈ E, phase S A) = 1 := by
  let Z := center D
  let f : Word → Word := fun A => Z ∆ A
  have hi : Function.Injective f := fun A B h => by
    have h' := congrArg (fun x => Z ∆ x) h
    simpa only [f, symmDiff_symmDiff_cancel_left] using h'
  have hz : Even Z.card := by
    apply (phase_univ_even _).mp
    rw [center_phase]
    exact Finset.prod_eq_one (fun A hA => (phase_univ_even _).mpr (he A hA))
  refine ⟨D.image f, (Finset.card_image_of_injective D hi).trans hc, ?_, ?_, ?_⟩
  · intro A hA B hB hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hB
    rw [show f a ∆ f b = a ∆ b from translation_cancel Z a b]
    exact hd a ha b hb (fun h => hne (congrArg f h))
  · intro A hA
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hA
    exact even_diff hz (he a ha)
  · intro S
    rw [Finset.prod_image hi.injOn]
    simp only [f, phase_symmDiff, Finset.prod_mul_distrib, Finset.prod_const, hc]
    change phase S (center D) ^ 681 * (∏ A ∈ D, phase S A) = 1
    rw [← center_phase]
    rcases phase_sign S (center D) with h | h
    · simp [h]
    · rw [h, (show Odd 681 by decide).neg_one_pow]
      norm_num

def moment (D : Finset Word) (S : Word) : ℤ := ∑ A ∈ D, phase S A

/-- After the translation, each moment is congruent to 1 modulo 4. -/
theorem moment_lower (D : Finset Word) (hc : D.card = 681)
    (hprod : ∀ S : Word, (∏ A ∈ D, phase S A) = 1) (S : Word) :
    0 ≤ moment D S ^ 2 + 2 * moment D S - 3 := by
  let m := (D.filter (fun A => phase S A = -1)).card
  have hsign := sign_prod D (phase S) (fun A _ => phase_sign S A)
  rw [hprod] at hsign
  change (1 : ℤ) = (-1 : ℤ) ^ m at hsign
  have he : Even m := by
    rcases Nat.even_or_odd m with he | ho
    · exact he
    · rw [ho.neg_one_pow] at hsign
      norm_num at hsign
  obtain ⟨k, hk⟩ := he
  have hsum := sign_sum D (phase S) (fun A _ => phase_sign S A)
  change moment D S = (D.card : ℤ) - 2 * (m : ℤ) at hsum
  rw [hc] at hsum
  by_cases h : 1 ≤ moment D S
  · nlinarith [mul_nonneg (show 0 ≤ moment D S - 1 by omega)
      (show 0 ≤ moment D S + 3 by omega)]
  · have h' : moment D S ≤ -3 := by omega
    nlinarith [mul_nonneg (show 0 ≤ 1 - moment D S by omega)
      (show 0 ≤ -3 - moment D S by omega)]

theorem total_weights : (∑ S ∈ words, weight S.card) = 327680 := by
  have h := sum_phase (∅ : Word)
  simp only [phase, Finset.notMem_empty, if_false, Finset.prod_const_one, mul_one,
    Finset.card_empty] at h
  exact h.trans (by decide +kernel)

theorem first_moment (D : Finset Word) :
    (∑ S ∈ words, weight S.card * moment D S) = ∑ A ∈ D, kernel A.card := by
  simp only [moment, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun A _ => sum_phase A)

theorem second_moment (D : Finset Word) :
    (∑ S ∈ words, weight S.card * moment D S ^ 2) =
      ∑ A ∈ D, ∑ B ∈ D, kernel (A ∆ B).card := by
  calc
    _ = ∑ S ∈ words, ∑ A ∈ D, ∑ B ∈ D, weight S.card * phase S (A ∆ B) := by
      apply Finset.sum_congr rfl
      intro S hS
      simp only [phase_symmDiff, moment, pow_two, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro A hA
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun B _ => sum_phase (A ∆ B)

theorem second_moment_bound (D : Finset Word) (hc : D.card = 681) (hd : separated D)
    (he : ∀ A ∈ D, Even A.card) :
    (∑ S ∈ words, weight S.card * moment D S ^ 2) ≤ 681 * 327680 := by
  rw [second_moment]
  calc
    _ ≤ ∑ _A ∈ D, (327680 : ℤ) := by
      apply Finset.sum_le_sum
      intro A hA
      calc
        _ ≤ ∑ B ∈ D, (if A = B then (327680 : ℤ) else 0) := by
          apply Finset.sum_le_sum
          intro B hB
          have hk := kernel_table (A ∆ B).card (word_card_le _) (even_diff (he A hA) (he B hB))
          by_cases hab : A = B
          · subst B
            rw [if_pos rfl, symmDiff_self] at *
            change kernel (∅ : Word).card ≤ 327680
            decide +kernel
          · rw [if_neg hab, hk]
            have h := hd A hA B hB hab
            simp only [show (A ∆ B).card ≠ 0 by omega, show (A ∆ B).card ≠ 2 by omega,
              show (A ∆ B).card ≠ 4 by omega, if_false]
            split <;> norm_num
        _ = _ := by simp [hA]
    _ = _ := by simp [hc]

theorem moment_energy_lower (D : Finset Word) (hc : D.card = 681) (hd : separated D)
    (he : ∀ A ∈ D, Even A.card) (hprod : ∀ S : Word, (∏ A ∈ D, phase S A) = 1) :
    545280 ≤ ∑ A ∈ D, kernel A.card := by
  have hl : weight (∅ : Word).card * (moment D ∅ ^ 2 + 2 * moment D ∅ - 3) ≤
      ∑ S ∈ words, weight S.card * (moment D S ^ 2 + 2 * moment D S - 3) :=
    Finset.single_le_sum (fun S _ => mul_nonneg (weight_nonneg _) (moment_lower D hc hprod S)) (mem_words ∅)
  have hm : moment D ∅ = 681 := by simp [moment, phase_empty, hc]
  have hh : (∑ S ∈ words, weight S.card * (moment D S ^ 2 + 2 * moment D S - 3)) =
      (∑ S ∈ words, weight S.card * moment D S ^ 2) +
      2 * (∑ S ∈ words, weight S.card * moment D S) -
      3 * (∑ S ∈ words, weight S.card) := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    apply congrArg₂ (· - ·)
    · congr 1
      apply Finset.sum_congr rfl
      intro S hS
      ring
    · apply Finset.sum_congr rfl
      intro S hS
      ring
  rw [hh, first_moment, total_weights, hm, Finset.card_empty, show weight 0 = 480 by rfl] at hl
  have hu := second_moment_bound D hc hd he
  linarith only [hl, hu]

theorem kernel_small (A : Word) (he : Even A.card) :
    kernel A.card ≤ if A.card = 0 then 327680 else
      if A.card = 2 then 81920 else if A.card = 4 then 16384 else 0 := by
  rw [kernel_table _ (word_card_le _) he]
  by_cases h0 : A.card = 0
  · simp [h0]
  · by_cases h2 : A.card = 2
    · simp [h0, h2]
    · by_cases h4 : A.card = 4
      · simp [h0, h2, h4]
      · simp only [h0, h2, h4, if_false]
        split <;> norm_num

theorem two_count (D : Finset Word) (hd : separated D) :
    (D.filter (fun A : Word => A.card = 2)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro A hA B hB
  by_contra hn
  obtain ⟨ha, ha2⟩ := Finset.mem_filter.mp hA
  obtain ⟨hb, hb2⟩ := Finset.mem_filter.mp hB
  have hh := hd A ha B hb hn
  have hi := card_symmDiff_add A B
  omega

/-- Two distinct words of weight four cannot share a pair of coordinates. -/
theorem four_count (D : Finset Word) (hd : separated D) :
    (D.filter (fun A : Word => A.card = 4)).card ≤ 25 := by
  classical
  let F := D.filter (fun A : Word => A.card = 4)
  have hdisj : (F : Set Word).PairwiseDisjoint (fun A => A.powersetCard 2) := by
    intro A hA B hB hne
    obtain ⟨ha, ha4⟩ := Finset.mem_filter.mp hA
    obtain ⟨hb, hb4⟩ := Finset.mem_filter.mp hB
    apply Finset.disjoint_left.mpr
    intro P hp hq
    have hIP : P ⊆ A ∩ B :=
      Finset.subset_inter (Finset.mem_powersetCard.mp hp).1 (Finset.mem_powersetCard.mp hq).1
    have hP := Finset.card_le_card hIP
    rw [(Finset.mem_powersetCard.mp hp).2] at hP
    have hAB := card_symmDiff_add A B
    have hsep := hd A ha B hb hne
    omega
  have hsub : F.biUnion (fun A => A.powersetCard 2) ⊆ (univ : Word).powersetCard 2 := by
    intro P hp
    obtain ⟨A, hA, hP⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hP).2⟩
  have hb := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hb
  have he : (∑ A ∈ F, (A.powersetCard 2).card) = F.card * 6 := by
    calc
      _ = ∑ _A ∈ F, (6 : ℕ) := by
        apply Finset.sum_congr rfl
        intro A hA
        rw [Finset.card_powersetCard, (Finset.mem_filter.mp hA).2]
        decide
      _ = _ := by simp
  rw [he] at hb
  have hh : Nat.choose 18 2 = 153 := by decide
  rw [hh] at hb
  change F.card ≤ 25
  omega

theorem local_bound (D : Finset Word) (hd : separated D)
    (he : ∀ A ∈ D, Even A.card) : (∑ A ∈ D, kernel A.card) ≤ 491520 := by
  by_cases hzero : (∅ : Word) ∈ D
  · calc
      _ ≤ ∑ A ∈ D, if A = ∅ then (327680 : ℤ) else 0 := by
        apply Finset.sum_le_sum
        intro A hA
        by_cases hz : A = ∅
        · subst A
          simp only [ite_true, Finset.card_empty]
          decide +kernel
        · rw [if_neg hz]
          have h := hd A hA ∅ hzero hz
          have ht := kernel_small A (he A hA)
          have hp : A ∆ (∅ : Word) = A := by simp
          rw [hp] at h
          simpa [show A.card ≠ 0 by omega, show A.card ≠ 2 by omega,
            show A.card ≠ 4 by omega] using ht
      _ ≤ _ := by simp [hzero]
  · have h2 : ((D.filter (fun A : Word => A.card = 2)).card : ℤ) ≤ 1 := by
      exact_mod_cast two_count D hd
    have h4 : ((D.filter (fun A : Word => A.card = 4)).card : ℤ) ≤ 25 := by
      exact_mod_cast four_count D hd
    have hbig : (∑ A ∈ D, kernel A.card) ≤
        (∑ A ∈ D, ((if A.card = 2 then (81920 : ℤ) else 0) +
                    (if A.card = 4 then (16384 : ℤ) else 0))) := by
      apply Finset.sum_le_sum
      intro A hA
      have hn : A.card ≠ 0 := fun hn => hzero ((Finset.card_eq_zero.mp hn) ▸ hA)
      have ht := kernel_small A (he A hA)
      simp only [if_neg hn] at ht
      split <;> split <;> split at ht <;> omega
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at hbig
    simp only [Finset.sum_const, Int.nsmul_eq_mul] at hbig
    linarith only [hbig, h2, h4]

theorem no_large (C : Finset Word) (hC : separated C) : C.card ≤ 680 := by
  by_contra! hL
  obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq (show 681 ≤ C.card by omega)
  have hd : separated D := fun A hA B hB hne => hC A (hDsub hA) B (hDsub hB) hne
  obtain ⟨E, hEcard, hEd, hEe⟩ := evenCode D hd
  obtain ⟨F, hFcard, hFd, hFe, hsign⟩ := centeredCode E (hEcard.trans hDcard) hEd hEe
  have hpositive := moment_energy_lower F hFcard hFd hFe hsign
  have hsmall := local_bound F hFd hFe
  linarith

def support (u : Fin 18 → Bool) : Word := univ.filter (fun i => u i = true)

theorem support_inj : Function.Injective support := by
  intro u v h
  funext i
  have hi : i ∈ support u ↔ i ∈ support v := by rw [h]
  simpa [support] using hi

theorem support_dist (u v : Fin 18 → Bool) :
    support u ∆ support v = univ.filter (fun i => u i ≠ v i) := by
  ext i
  cases hu : u i <;> cases hv : v i <;> simp [support, Finset.mem_symmDiff, hu, hv]

end BinaryFourier

namespace SharpBounds

theorem target_bound : target_pred (680 : ℝ) := by
  classical
  intro C hC
  let D := C.image BinaryFourier.support
  have hd : BinaryFourier.separated D := by
    intro A hA B hB hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hB
    rw [BinaryFourier.support_dist]
    exact hC a ha b hb (fun h => hne (congrArg BinaryFourier.support h))
  have hc : D.card = C.card := Finset.card_image_of_injective C BinaryFourier.support_inj
  have hh := BinaryFourier.no_large D hd
  rw [hc] at hh
  exact_mod_cast hh

end SharpBounds

#print axioms SharpBounds.target_bound
