import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.SuccPred
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

namespace CrowdSharpOrdinary

private def cross (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (c.1 - a.1) * (b.2 - a.2)

def Col (a b c : ℝ × ℝ) : Prop :=
  (b.1 - a.1) * (c.2 - a.2) = (c.1 - a.1) * (b.2 - a.2)

private theorem col_cross {a b c : ℝ × ℝ} : Col a b c ↔ cross a b c = 0 :=
  sub_eq_zero.symm

theorem rotate {a b c : ℝ × ℝ} (h : Col a b c) : Col b c a := by
  rw [col_cross] at h ⊢
  calc
    cross b c a = cross a b c := by unfold cross; ring
    _ = 0 := h

theorem swap {a b c : ℝ × ℝ} (h : Col a b c) : Col b a c := by
  rw [col_cross] at h ⊢
  calc
    cross b a c = -cross a b c := by unfold cross; ring
    _ = 0 := by rw [h, neg_zero]

theorem repeat₁ (a b : ℝ × ℝ) : Col a a b := by
  unfold Col
  simp only [sub_self, zero_mul, mul_zero]

theorem repeat₂ (a b : ℝ × ℝ) : Col a b a :=
  rotate (repeat₁ a b)

theorem repeat₃ (a b : ℝ × ℝ) : Col a b b :=
  rotate (rotate (repeat₁ b a))

theorem shared {a b c d : ℝ × ℝ} (hab : a ≠ b) (hc : Col a b c) (hd : Col a b d) :
    Col a c d ∧ Col b c d := by
  rw [col_cross] at hc hd ⊢
  have hx : (b.1 - a.1) * cross a c d =
      (c.1 - a.1) * cross a b d - (d.1 - a.1) * cross a b c := by unfold cross; ring
  have hy : (b.2 - a.2) * cross a c d =
      (c.2 - a.2) * cross a b d - (d.2 - a.2) * cross a b c := by unfold cross; ring
  rw [hc, hd, mul_zero, mul_zero, sub_self] at hx hy
  have h0 : cross a c d = 0 := by
    by_contra h
    exact hab (Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right h)).symm
      (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right h)).symm)
  constructor
  · exact h0
  · rw [col_cross]
    calc
      cross b c d = cross a c d - cross a b d + cross a b c := by unfold cross; ring
      _ = 0 := by rw [h0, hd, hc]; norm_num

private def checkAll : ℕ → (List Bool → Bool) → Bool
  | 0, f => f []
  | n + 1, f => checkAll n (fun l => f (false :: l)) && checkAll n (fun l => f (true :: l))

private theorem checkAll_sound (xs : List Bool) (f : List Bool → Bool)
    (h : checkAll xs.length f = true) : f xs = true := by
  induction xs generalizing f with
  | nil => exact h
  | cons hd tl ih =>
    change (checkAll tl.length (fun l => f (false :: l)) &&
      checkAll tl.length (fun l => f (true :: l))) = true at h
    rw [Bool.and_eq_true] at h
    cases hd
    · exact ih _ h.1
    · exact ih _ h.2

private def Valid (b012 b013 b014 b023 b024 b034 b123 b124 b134 b234 : Bool) : Prop :=
  (¬ (b012 = true ∧ b013 = true ∧ b014 = true ∧ b023 = true ∧ b024 = true ∧ b034 = true ∧ b123 = true ∧ b124 = true ∧ b134 = true ∧ b234 = true)) ∧
      ((b012 = true → b013 = true → b023 = true ∧ b123 = true) ∧
       (b012 = true → b023 = true → b013 = true ∧ b123 = true) ∧
       (b012 = true → b123 = true → b013 = true ∧ b023 = true) ∧
       (b013 = true → b023 = true → b012 = true ∧ b123 = true) ∧
       (b013 = true → b123 = true → b012 = true ∧ b023 = true) ∧
       (b023 = true → b123 = true → b012 = true ∧ b013 = true) ∧
       (b012 = true → b014 = true → b024 = true ∧ b124 = true) ∧
       (b012 = true → b024 = true → b014 = true ∧ b124 = true) ∧
       (b012 = true → b124 = true → b014 = true ∧ b024 = true) ∧
       (b014 = true → b024 = true → b012 = true ∧ b124 = true) ∧
       (b014 = true → b124 = true → b012 = true ∧ b024 = true) ∧
       (b024 = true → b124 = true → b012 = true ∧ b014 = true) ∧
       (b013 = true → b014 = true → b034 = true ∧ b134 = true) ∧
       (b013 = true → b034 = true → b014 = true ∧ b134 = true) ∧
       (b013 = true → b134 = true → b014 = true ∧ b034 = true) ∧
       (b014 = true → b034 = true → b013 = true ∧ b134 = true) ∧
       (b014 = true → b134 = true → b013 = true ∧ b034 = true) ∧
       (b034 = true → b134 = true → b013 = true ∧ b014 = true) ∧
       (b023 = true → b024 = true → b034 = true ∧ b234 = true) ∧
       (b023 = true → b034 = true → b024 = true ∧ b234 = true) ∧
       (b023 = true → b234 = true → b024 = true ∧ b034 = true) ∧
       (b024 = true → b034 = true → b023 = true ∧ b234 = true) ∧
       (b024 = true → b234 = true → b023 = true ∧ b034 = true) ∧
       (b034 = true → b234 = true → b023 = true ∧ b024 = true) ∧
       (b123 = true → b124 = true → b134 = true ∧ b234 = true) ∧
       (b123 = true → b134 = true → b124 = true ∧ b234 = true) ∧
       (b123 = true → b234 = true → b124 = true ∧ b134 = true) ∧
       (b124 = true → b134 = true → b123 = true ∧ b234 = true) ∧
       (b124 = true → b234 = true → b123 = true ∧ b134 = true) ∧
       (b134 = true → b234 = true → b123 = true ∧ b124 = true))

private instance validDecidable (b012 b013 b014 b023 b024 b034 b123 b124 b134 b234 : Bool) : Decidable (Valid b012 b013 b014 b023 b024 b034 b123 b124 b134 b234) := by
  unfold Valid
  exact @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (inferInstance))))))))))))))))))))))))))))))

private def edgeCount (b012 b013 b014 b023 b024 b034 b123 b124 b134 b234 : Bool) : ℕ :=
  (if b012 = false ∧ b013 = false ∧ b014 = false then 1 else 0) +
       (if b012 = false ∧ b023 = false ∧ b024 = false then 1 else 0) +
       (if b013 = false ∧ b023 = false ∧ b034 = false then 1 else 0) +
       (if b014 = false ∧ b024 = false ∧ b034 = false then 1 else 0) +
       (if b012 = false ∧ b123 = false ∧ b124 = false then 1 else 0) +
       (if b013 = false ∧ b123 = false ∧ b134 = false then 1 else 0) +
       (if b014 = false ∧ b124 = false ∧ b134 = false then 1 else 0) +
       (if b023 = false ∧ b123 = false ∧ b234 = false then 1 else 0) +
       (if b024 = false ∧ b124 = false ∧ b234 = false then 1 else 0) +
       (if b034 = false ∧ b134 = false ∧ b234 = false then 1 else 0)

private def check : List Bool → Bool
  | [b012, b013, b014, b023, b024, b034, b123, b124, b134, b234] => decide (Valid b012 b013 b014 b023 b024 b034 b123 b124 b134 b234 → 4 ≤ edgeCount b012 b013 b014 b023 b024 b034 b123 b124 b134 b234)
  | _ => false

private theorem certificate : checkAll 10 check = true := rfl

theorem count_pattern (b012 b013 b014 b023 b024 b034 b123 b124 b134 b234 : Bool) (h : Valid b012 b013 b014 b023 b024 b034 b123 b124 b134 b234) : 4 ≤ edgeCount b012 b013 b014 b023 b024 b034 b123 b124 b134 b234 := by
  have hc := checkAll_sound [b012, b013, b014, b023, b024, b034, b123, b124, b134, b234] check certificate
  have hf : Valid b012 b013 b014 b023 b024 b034 b123 b124 b134 b234 → 4 ≤ edgeCount b012 b013 b014 b023 b024 b034 b123 b124 b134 b234 := of_decide_eq_true hc
  exact hf h

open Classical

theorem ordinary_count (P : Fin 5 → ℝ × ℝ) (hP : Function.Injective P)
    (hn : ∃ i j k, ¬ Col (P i) (P j) (P k)) :
    8 ≤ (Finset.univ.filter (fun e : Fin 5 × Fin 5 =>
      e.1 ≠ e.2 ∧ ∀ k, k ≠ e.1 → k ≠ e.2 → ¬ Col (P e.1) (P e.2) (P k))).card := by
  classical
  let b012 := decide (Col (P 0) (P 1) (P 2))
  have b012_t : b012 = true ↔ Col (P 0) (P 1) (P 2) := Iff.of_eq decide_eq_true_eq
  have b012_f : b012 = false ↔ ¬ Col (P 0) (P 1) (P 2) := decide_eq_false_iff_not
  let b013 := decide (Col (P 0) (P 1) (P 3))
  have b013_t : b013 = true ↔ Col (P 0) (P 1) (P 3) := Iff.of_eq decide_eq_true_eq
  have b013_f : b013 = false ↔ ¬ Col (P 0) (P 1) (P 3) := decide_eq_false_iff_not
  let b014 := decide (Col (P 0) (P 1) (P 4))
  have b014_t : b014 = true ↔ Col (P 0) (P 1) (P 4) := Iff.of_eq decide_eq_true_eq
  have b014_f : b014 = false ↔ ¬ Col (P 0) (P 1) (P 4) := decide_eq_false_iff_not
  let b023 := decide (Col (P 0) (P 2) (P 3))
  have b023_t : b023 = true ↔ Col (P 0) (P 2) (P 3) := Iff.of_eq decide_eq_true_eq
  have b023_f : b023 = false ↔ ¬ Col (P 0) (P 2) (P 3) := decide_eq_false_iff_not
  let b024 := decide (Col (P 0) (P 2) (P 4))
  have b024_t : b024 = true ↔ Col (P 0) (P 2) (P 4) := Iff.of_eq decide_eq_true_eq
  have b024_f : b024 = false ↔ ¬ Col (P 0) (P 2) (P 4) := decide_eq_false_iff_not
  let b034 := decide (Col (P 0) (P 3) (P 4))
  have b034_t : b034 = true ↔ Col (P 0) (P 3) (P 4) := Iff.of_eq decide_eq_true_eq
  have b034_f : b034 = false ↔ ¬ Col (P 0) (P 3) (P 4) := decide_eq_false_iff_not
  let b123 := decide (Col (P 1) (P 2) (P 3))
  have b123_t : b123 = true ↔ Col (P 1) (P 2) (P 3) := Iff.of_eq decide_eq_true_eq
  have b123_f : b123 = false ↔ ¬ Col (P 1) (P 2) (P 3) := decide_eq_false_iff_not
  let b124 := decide (Col (P 1) (P 2) (P 4))
  have b124_t : b124 = true ↔ Col (P 1) (P 2) (P 4) := Iff.of_eq decide_eq_true_eq
  have b124_f : b124 = false ↔ ¬ Col (P 1) (P 2) (P 4) := decide_eq_false_iff_not
  let b134 := decide (Col (P 1) (P 3) (P 4))
  have b134_t : b134 = true ↔ Col (P 1) (P 3) (P 4) := Iff.of_eq decide_eq_true_eq
  have b134_f : b134 = false ↔ ¬ Col (P 1) (P 3) (P 4) := decide_eq_false_iff_not
  let b234 := decide (Col (P 2) (P 3) (P 4))
  have b234_t : b234 = true ↔ Col (P 2) (P 3) (P 4) := Iff.of_eq decide_eq_true_eq
  have b234_f : b234 = false ↔ ¬ Col (P 2) (P 3) (P 4) := decide_eq_false_iff_not
  have hvalid : Valid b012 b013 b014 b023 b024 b034 b123 b124 b134 b234 := by
    unfold Valid
    refine ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · intro hall
      obtain ⟨b012_h, b013_h, b014_h, b023_h, b024_h, b034_h, b123_h, b124_h, b134_h, b234_h⟩ := hall
      obtain ⟨i,j,k,hbad⟩ := hn
      apply hbad
      fin_cases i <;> fin_cases j <;> fin_cases k
      · exact repeat₁ (P 0) (P 0)
      · exact repeat₁ (P 0) (P 1)
      · exact repeat₁ (P 0) (P 2)
      · exact repeat₁ (P 0) (P 3)
      · exact repeat₁ (P 0) (P 4)
      · exact repeat₂ (P 0) (P 1)
      · exact repeat₃ (P 0) (P 1)
      · exact (b012_t.mp b012_h)
      · exact (b013_t.mp b013_h)
      · exact (b014_t.mp b014_h)
      · exact repeat₂ (P 0) (P 2)
      · exact (rotate (swap (b012_t.mp b012_h)))
      · exact repeat₃ (P 0) (P 2)
      · exact (b023_t.mp b023_h)
      · exact (b024_t.mp b024_h)
      · exact repeat₂ (P 0) (P 3)
      · exact (rotate (swap (b013_t.mp b013_h)))
      · exact (rotate (swap (b023_t.mp b023_h)))
      · exact repeat₃ (P 0) (P 3)
      · exact (b034_t.mp b034_h)
      · exact repeat₂ (P 0) (P 4)
      · exact (rotate (swap (b014_t.mp b014_h)))
      · exact (rotate (swap (b024_t.mp b024_h)))
      · exact (rotate (swap (b034_t.mp b034_h)))
      · exact repeat₃ (P 0) (P 4)
      · exact repeat₃ (P 1) (P 0)
      · exact repeat₂ (P 1) (P 0)
      · exact (swap (b012_t.mp b012_h))
      · exact (swap (b013_t.mp b013_h))
      · exact (swap (b014_t.mp b014_h))
      · exact repeat₁ (P 1) (P 0)
      · exact repeat₁ (P 1) (P 1)
      · exact repeat₁ (P 1) (P 2)
      · exact repeat₁ (P 1) (P 3)
      · exact repeat₁ (P 1) (P 4)
      · exact (rotate (b012_t.mp b012_h))
      · exact repeat₂ (P 1) (P 2)
      · exact repeat₃ (P 1) (P 2)
      · exact (b123_t.mp b123_h)
      · exact (b124_t.mp b124_h)
      · exact (rotate (b013_t.mp b013_h))
      · exact repeat₂ (P 1) (P 3)
      · exact (rotate (swap (b123_t.mp b123_h)))
      · exact repeat₃ (P 1) (P 3)
      · exact (b134_t.mp b134_h)
      · exact (rotate (b014_t.mp b014_h))
      · exact repeat₂ (P 1) (P 4)
      · exact (rotate (swap (b124_t.mp b124_h)))
      · exact (rotate (swap (b134_t.mp b134_h)))
      · exact repeat₃ (P 1) (P 4)
      · exact repeat₃ (P 2) (P 0)
      · exact (rotate (rotate (b012_t.mp b012_h)))
      · exact repeat₂ (P 2) (P 0)
      · exact (swap (b023_t.mp b023_h))
      · exact (swap (b024_t.mp b024_h))
      · exact (swap (rotate (b012_t.mp b012_h)))
      · exact repeat₃ (P 2) (P 1)
      · exact repeat₂ (P 2) (P 1)
      · exact (swap (b123_t.mp b123_h))
      · exact (swap (b124_t.mp b124_h))
      · exact repeat₁ (P 2) (P 0)
      · exact repeat₁ (P 2) (P 1)
      · exact repeat₁ (P 2) (P 2)
      · exact repeat₁ (P 2) (P 3)
      · exact repeat₁ (P 2) (P 4)
      · exact (rotate (b023_t.mp b023_h))
      · exact (rotate (b123_t.mp b123_h))
      · exact repeat₂ (P 2) (P 3)
      · exact repeat₃ (P 2) (P 3)
      · exact (b234_t.mp b234_h)
      · exact (rotate (b024_t.mp b024_h))
      · exact (rotate (b124_t.mp b124_h))
      · exact repeat₂ (P 2) (P 4)
      · exact (rotate (swap (b234_t.mp b234_h)))
      · exact repeat₃ (P 2) (P 4)
      · exact repeat₃ (P 3) (P 0)
      · exact (rotate (rotate (b013_t.mp b013_h)))
      · exact (rotate (rotate (b023_t.mp b023_h)))
      · exact repeat₂ (P 3) (P 0)
      · exact (swap (b034_t.mp b034_h))
      · exact (swap (rotate (b013_t.mp b013_h)))
      · exact repeat₃ (P 3) (P 1)
      · exact (rotate (rotate (b123_t.mp b123_h)))
      · exact repeat₂ (P 3) (P 1)
      · exact (swap (b134_t.mp b134_h))
      · exact (swap (rotate (b023_t.mp b023_h)))
      · exact (swap (rotate (b123_t.mp b123_h)))
      · exact repeat₃ (P 3) (P 2)
      · exact repeat₂ (P 3) (P 2)
      · exact (swap (b234_t.mp b234_h))
      · exact repeat₁ (P 3) (P 0)
      · exact repeat₁ (P 3) (P 1)
      · exact repeat₁ (P 3) (P 2)
      · exact repeat₁ (P 3) (P 3)
      · exact repeat₁ (P 3) (P 4)
      · exact (rotate (b034_t.mp b034_h))
      · exact (rotate (b134_t.mp b134_h))
      · exact (rotate (b234_t.mp b234_h))
      · exact repeat₂ (P 3) (P 4)
      · exact repeat₃ (P 3) (P 4)
      · exact repeat₃ (P 4) (P 0)
      · exact (rotate (rotate (b014_t.mp b014_h)))
      · exact (rotate (rotate (b024_t.mp b024_h)))
      · exact (rotate (rotate (b034_t.mp b034_h)))
      · exact repeat₂ (P 4) (P 0)
      · exact (swap (rotate (b014_t.mp b014_h)))
      · exact repeat₃ (P 4) (P 1)
      · exact (rotate (rotate (b124_t.mp b124_h)))
      · exact (rotate (rotate (b134_t.mp b134_h)))
      · exact repeat₂ (P 4) (P 1)
      · exact (swap (rotate (b024_t.mp b024_h)))
      · exact (swap (rotate (b124_t.mp b124_h)))
      · exact repeat₃ (P 4) (P 2)
      · exact (rotate (rotate (b234_t.mp b234_h)))
      · exact repeat₂ (P 4) (P 2)
      · exact (swap (rotate (b034_t.mp b034_h)))
      · exact (swap (rotate (b134_t.mp b134_h)))
      · exact (swap (rotate (b234_t.mp b234_h)))
      · exact repeat₃ (P 4) (P 3)
      · exact repeat₂ (P 4) (P 3)
      · exact repeat₁ (P 4) (P 0)
      · exact repeat₁ (P 4) (P 1)
      · exact repeat₁ (P 4) (P 2)
      · exact repeat₁ (P 4) (P 3)
      · exact repeat₁ (P 4) (P 4)
    · intro h₁ h₂
      obtain ⟨hc, hd⟩ := shared (fun he : P 0 = P 1 => (by decide : (0 : Fin 5) ≠ 1) (hP he)) (b012_t.mp h₁) (b013_t.mp h₂)
      exact ⟨b023_t.mpr hc, b123_t.mpr hd⟩
    · intro h₁ h₂
      obtain ⟨hc, hd⟩ := shared (fun he : P 0 = P 2 => (by decide : (0 : Fin 5) ≠ 2) (hP he)) (rotate (swap (b012_t.mp h₁))) (b023_t.mp h₂)
      exact ⟨b013_t.mpr hc, b123_t.mpr (swap hd)⟩
    · intro h₁ h₂
      obtain ⟨hc, hd⟩ := shared (fun he : P 1 = P 2 => (by decide : (1 : Fin 5) ≠ 2) (hP he)) (rotate (b012_t.mp h₁)) (b123_t.mp h₂)
      exact ⟨b013_t.mpr (swap hc), b023_t.mpr (swap hd)⟩
    · intro h₁ h₂
      obtain ⟨hc, hd⟩ := shared (fun he : P 0 = P 3 => (by decide : (0 : Fin 5) ≠ 3) (hP he)) (rotate (swap (b013_t.mp h₁))) (rotate (swap (b023_t.mp h₂)))
      exact ⟨b012_t.mpr hc, b123_t.mpr (rotate hd)⟩
    · intro h₁ h₂
      obtain ⟨hc, hd⟩ := shared (fun he : P 1 = P 3 => (by decide : (1 : Fin 5) ≠ 3) (hP he)) (rotate (b013_t.mp h₁)) (rotate (swap (b123_t.mp h₂)))
      exact ⟨b012_t.mpr (swap hc), b023_t.mpr (rotate hd)⟩
    · intro h₁ h₂
      obtain ⟨hc, hd⟩ := shared (fun he : P 2 = P 3 => (by decide : (2 : Fin 5) ≠ 3) (hP he)) (rotate (b023_t.mp h₁)) (rotate (b123_t.mp h₂))
      exact ⟨b012_t.mpr (rotate hc), b013_t.mpr (rotate hd)⟩
    · intro h₁ h₂
      obtain ⟨hc, hd⟩ := shared (fun he : P 0 = P 1 => (by decide : (0 : Fin 5) ≠ 1) (hP he)) (b012_t.mp h₁) (b014_t.mp h₂)
      exact ⟨b024_t.mpr hc, b124_t.mpr hd⟩
    · intro h₁ h₂
      obtain ⟨hc, hd⟩ := shared (fun he : P 0 = P 2 => (by decide : (0 : Fin 5) ≠ 2) (hP he)) (rotate (swap (b012_t.mp h₁))) (b024_t.mp h₂)
      exact ⟨b014_t.mpr hc, b124_t.mpr (swap hd)⟩
    · intro h₁ h₂
      obtain ⟨hc, hd⟩ := shared (fun he : P 1 = P 2 => (by decide : (1 : Fin 5) ≠ 2) (hP he)) (rotate (b012_t.mp h₁)) (b124_t.mp h₂)
      exact ⟨b014_t.mpr (swap hc), b024_t.mpr (swap hd)⟩
    · intro h₁ h₂
      obtain ⟨hc, hd⟩ := shared (fun he : P 0 = P 4 => (by decide : (0 : Fin 5) ≠ 4) (hP he)) (rotate (swap (b014_t.mp h₁))) (rotate (swap (b024_t.mp h₂)))
      exact ⟨b012_t.mpr hc, b124_t.mpr (rotate hd)⟩
    · intro h₁ h₂
      obtain ⟨hc, hd⟩ := shared (fun he : P 1 = P 4 => (by decide : (1 : Fin 5) ≠ 4) (hP he)) (rotate (b014_t.mp h₁)) (rotate (swap (b124_t.mp h₂)))
      exact ⟨b012_t.mpr (swap hc), b024_t.mpr (rotate hd)⟩
    · intro h₁ h₂
      obtain ⟨hc, hd⟩ := shared (fun he : P 2 = P 4 => (by decide : (2 : Fin 5) ≠ 4) (hP he)) (rotate (b024_t.mp h₁)) (rotate (b124_t.mp h₂))
      exact ⟨b012_t.mpr (rotate hc), b014_t.mpr (rotate hd)⟩
    · intro h₁ h₂
      obtain ⟨hc, hd⟩ := shared (fun he : P 0 = P 1 => (by decide : (0 : Fin 5) ≠ 1) (hP he)) (b013_t.mp h₁) (b014_t.mp h₂)
      exact ⟨b034_t.mpr hc, b134_t.mpr hd⟩
    · intro h₁ h₂
      obtain ⟨hc, hd⟩ := shared (fun he : P 0 = P 3 => (by decide : (0 : Fin 5) ≠ 3) (hP he)) (rotate (swap (b013_t.mp h₁))) (b034_t.mp h₂)
      exact ⟨b014_t.mpr hc, b134_t.mpr (swap hd)⟩
    · intro h₁ h₂
      obtain ⟨hc, hd⟩ := shared (fun he : P 1 = P 3 => (by decide : (1 : Fin 5) ≠ 3) (hP he)) (rotate (b013_t.mp h₁)) (b134_t.mp h₂)
      exact ⟨b014_t.mpr (swap hc), b034_t.mpr (swap hd)⟩
    · intro h₁ h₂
      obtain ⟨hc, hd⟩ := shared (fun he : P 0 = P 4 => (by decide : (0 : Fin 5) ≠ 4) (hP he)) (rotate (swap (b014_t.mp h₁))) (rotate (swap (b034_t.mp h₂)))
      exact ⟨b013_t.mpr hc, b134_t.mpr (rotate hd)⟩
    · intro h₁ h₂
      obtain ⟨hc, hd⟩ := shared (fun he : P 1 = P 4 => (by decide : (1 : Fin 5) ≠ 4) (hP he)) (rotate (b014_t.mp h₁)) (rotate (swap (b134_t.mp h₂)))
      exact ⟨b013_t.mpr (swap hc), b034_t.mpr (rotate hd)⟩
    · intro h₁ h₂
      obtain ⟨hc, hd⟩ := shared (fun he : P 3 = P 4 => (by decide : (3 : Fin 5) ≠ 4) (hP he)) (rotate (b034_t.mp h₁)) (rotate (b134_t.mp h₂))
      exact ⟨b013_t.mpr (rotate hc), b014_t.mpr (rotate hd)⟩
    · intro h₁ h₂
      obtain ⟨hc, hd⟩ := shared (fun he : P 0 = P 2 => (by decide : (0 : Fin 5) ≠ 2) (hP he)) (b023_t.mp h₁) (b024_t.mp h₂)
      exact ⟨b034_t.mpr hc, b234_t.mpr hd⟩
    · intro h₁ h₂
      obtain ⟨hc, hd⟩ := shared (fun he : P 0 = P 3 => (by decide : (0 : Fin 5) ≠ 3) (hP he)) (rotate (swap (b023_t.mp h₁))) (b034_t.mp h₂)
      exact ⟨b024_t.mpr hc, b234_t.mpr (swap hd)⟩
    · intro h₁ h₂
      obtain ⟨hc, hd⟩ := shared (fun he : P 2 = P 3 => (by decide : (2 : Fin 5) ≠ 3) (hP he)) (rotate (b023_t.mp h₁)) (b234_t.mp h₂)
      exact ⟨b024_t.mpr (swap hc), b034_t.mpr (swap hd)⟩
    · intro h₁ h₂
      obtain ⟨hc, hd⟩ := shared (fun he : P 0 = P 4 => (by decide : (0 : Fin 5) ≠ 4) (hP he)) (rotate (swap (b024_t.mp h₁))) (rotate (swap (b034_t.mp h₂)))
      exact ⟨b023_t.mpr hc, b234_t.mpr (rotate hd)⟩
    · intro h₁ h₂
      obtain ⟨hc, hd⟩ := shared (fun he : P 2 = P 4 => (by decide : (2 : Fin 5) ≠ 4) (hP he)) (rotate (b024_t.mp h₁)) (rotate (swap (b234_t.mp h₂)))
      exact ⟨b023_t.mpr (swap hc), b034_t.mpr (rotate hd)⟩
    · intro h₁ h₂
      obtain ⟨hc, hd⟩ := shared (fun he : P 3 = P 4 => (by decide : (3 : Fin 5) ≠ 4) (hP he)) (rotate (b034_t.mp h₁)) (rotate (b234_t.mp h₂))
      exact ⟨b023_t.mpr (rotate hc), b024_t.mpr (rotate hd)⟩
    · intro h₁ h₂
      obtain ⟨hc, hd⟩ := shared (fun he : P 1 = P 2 => (by decide : (1 : Fin 5) ≠ 2) (hP he)) (b123_t.mp h₁) (b124_t.mp h₂)
      exact ⟨b134_t.mpr hc, b234_t.mpr hd⟩
    · intro h₁ h₂
      obtain ⟨hc, hd⟩ := shared (fun he : P 1 = P 3 => (by decide : (1 : Fin 5) ≠ 3) (hP he)) (rotate (swap (b123_t.mp h₁))) (b134_t.mp h₂)
      exact ⟨b124_t.mpr hc, b234_t.mpr (swap hd)⟩
    · intro h₁ h₂
      obtain ⟨hc, hd⟩ := shared (fun he : P 2 = P 3 => (by decide : (2 : Fin 5) ≠ 3) (hP he)) (rotate (b123_t.mp h₁)) (b234_t.mp h₂)
      exact ⟨b124_t.mpr (swap hc), b134_t.mpr (swap hd)⟩
    · intro h₁ h₂
      obtain ⟨hc, hd⟩ := shared (fun he : P 1 = P 4 => (by decide : (1 : Fin 5) ≠ 4) (hP he)) (rotate (swap (b124_t.mp h₁))) (rotate (swap (b134_t.mp h₂)))
      exact ⟨b123_t.mpr hc, b234_t.mpr (rotate hd)⟩
    · intro h₁ h₂
      obtain ⟨hc, hd⟩ := shared (fun he : P 2 = P 4 => (by decide : (2 : Fin 5) ≠ 4) (hP he)) (rotate (b124_t.mp h₁)) (rotate (swap (b234_t.mp h₂)))
      exact ⟨b123_t.mpr (swap hc), b134_t.mpr (rotate hd)⟩
    · intro h₁ h₂
      obtain ⟨hc, hd⟩ := shared (fun he : P 3 = P 4 => (by decide : (3 : Fin 5) ≠ 4) (hP he)) (rotate (b134_t.mp h₁)) (rotate (b234_t.mp h₂))
      exact ⟨b123_t.mpr (rotate hc), b124_t.mpr (rotate hd)⟩
  have hcount := count_pattern b012 b013 b014 b023 b024 b034 b123 b124 b134 b234 hvalid
  let w (e : Fin 5 × Fin 5) : ℕ :=
    match e.1.val, e.2.val with
    | 0, 1 | 1, 0 => if b012 = false ∧ b013 = false ∧ b014 = false then 1 else 0
    | 0, 2 | 2, 0 => if b012 = false ∧ b023 = false ∧ b024 = false then 1 else 0
    | 0, 3 | 3, 0 => if b013 = false ∧ b023 = false ∧ b034 = false then 1 else 0
    | 0, 4 | 4, 0 => if b014 = false ∧ b024 = false ∧ b034 = false then 1 else 0
    | 1, 2 | 2, 1 => if b012 = false ∧ b123 = false ∧ b124 = false then 1 else 0
    | 1, 3 | 3, 1 => if b013 = false ∧ b123 = false ∧ b134 = false then 1 else 0
    | 1, 4 | 4, 1 => if b014 = false ∧ b124 = false ∧ b134 = false then 1 else 0
    | 2, 3 | 3, 2 => if b023 = false ∧ b123 = false ∧ b234 = false then 1 else 0
    | 2, 4 | 4, 2 => if b024 = false ∧ b124 = false ∧ b234 = false then 1 else 0
    | 3, 4 | 4, 3 => if b034 = false ∧ b134 = false ∧ b234 = false then 1 else 0
    | _, _ => 0
  have hw (e : Fin 5 × Fin 5) :
      (if e.1 ≠ e.2 ∧ ∀ k, k ≠ e.1 → k ≠ e.2 → ¬ Col (P e.1) (P e.2) (P k) then 1 else 0)
        = w e := by
    obtain ⟨i,j⟩ := e
    fin_cases i <;> fin_cases j
    · change (if (0 : Fin 5) ≠ 0 ∧ ∀ k, k ≠ 0 → k ≠ 0 → ¬ Col (P 0) (P 0) (P k) then 1 else 0) = 0
      rw [ite_eq_right (fun he => he.1 rfl)]
    · change (if (0 : Fin 5) ≠ 1 ∧ ∀ k, k ≠ 0 → k ≠ 1 → ¬ Col (P 0) (P 1) (P k) then 1 else 0) =
          (if b012 = false ∧ b013 = false ∧ b014 = false then 1 else 0)
      have he : ((0 : Fin 5) ≠ 1 ∧ ∀ k, k ≠ 0 → k ≠ 1 → ¬ Col (P 0) (P 1) (P k)) ↔ (b012 = false ∧ b013 = false ∧ b014 = false) := by
        constructor
        · intro ha
          exact ⟨b012_f.mpr (fun hc => ha.2 2 (by decide) (by decide) hc), b013_f.mpr (fun hc => ha.2 3 (by decide) (by decide) hc), b014_f.mpr (fun hc => ha.2 4 (by decide) (by decide) hc)⟩
        · intro ⟨h2, h3, h4⟩
          refine ⟨by decide, ?_⟩
          intro k hik hjk hc
          fin_cases k
          · exact hik rfl
          · exact hjk rfl
          · exact (b012_f.mp h2) hc
          · exact (b013_f.mp h3) hc
          · exact (b014_f.mp h4) hc
      exact if_congr he rfl rfl
    · change (if (0 : Fin 5) ≠ 2 ∧ ∀ k, k ≠ 0 → k ≠ 2 → ¬ Col (P 0) (P 2) (P k) then 1 else 0) =
          (if b012 = false ∧ b023 = false ∧ b024 = false then 1 else 0)
      have he : ((0 : Fin 5) ≠ 2 ∧ ∀ k, k ≠ 0 → k ≠ 2 → ¬ Col (P 0) (P 2) (P k)) ↔ (b012 = false ∧ b023 = false ∧ b024 = false) := by
        constructor
        · intro ha
          exact ⟨b012_f.mpr (fun hc => ha.2 1 (by decide) (by decide) (rotate (swap hc))), b023_f.mpr (fun hc => ha.2 3 (by decide) (by decide) hc), b024_f.mpr (fun hc => ha.2 4 (by decide) (by decide) hc)⟩
        · intro ⟨h1, h3, h4⟩
          refine ⟨by decide, ?_⟩
          intro k hik hjk hc
          fin_cases k
          · exact hik rfl
          · exact (b012_f.mp h1) (rotate (swap hc))
          · exact hjk rfl
          · exact (b023_f.mp h3) hc
          · exact (b024_f.mp h4) hc
      exact if_congr he rfl rfl
    · change (if (0 : Fin 5) ≠ 3 ∧ ∀ k, k ≠ 0 → k ≠ 3 → ¬ Col (P 0) (P 3) (P k) then 1 else 0) =
          (if b013 = false ∧ b023 = false ∧ b034 = false then 1 else 0)
      have he : ((0 : Fin 5) ≠ 3 ∧ ∀ k, k ≠ 0 → k ≠ 3 → ¬ Col (P 0) (P 3) (P k)) ↔ (b013 = false ∧ b023 = false ∧ b034 = false) := by
        constructor
        · intro ha
          exact ⟨b013_f.mpr (fun hc => ha.2 1 (by decide) (by decide) (rotate (swap hc))), b023_f.mpr (fun hc => ha.2 2 (by decide) (by decide) (rotate (swap hc))), b034_f.mpr (fun hc => ha.2 4 (by decide) (by decide) hc)⟩
        · intro ⟨h1, h2, h4⟩
          refine ⟨by decide, ?_⟩
          intro k hik hjk hc
          fin_cases k
          · exact hik rfl
          · exact (b013_f.mp h1) (rotate (swap hc))
          · exact (b023_f.mp h2) (rotate (swap hc))
          · exact hjk rfl
          · exact (b034_f.mp h4) hc
      exact if_congr he rfl rfl
    · change (if (0 : Fin 5) ≠ 4 ∧ ∀ k, k ≠ 0 → k ≠ 4 → ¬ Col (P 0) (P 4) (P k) then 1 else 0) =
          (if b014 = false ∧ b024 = false ∧ b034 = false then 1 else 0)
      have he : ((0 : Fin 5) ≠ 4 ∧ ∀ k, k ≠ 0 → k ≠ 4 → ¬ Col (P 0) (P 4) (P k)) ↔ (b014 = false ∧ b024 = false ∧ b034 = false) := by
        constructor
        · intro ha
          exact ⟨b014_f.mpr (fun hc => ha.2 1 (by decide) (by decide) (rotate (swap hc))), b024_f.mpr (fun hc => ha.2 2 (by decide) (by decide) (rotate (swap hc))), b034_f.mpr (fun hc => ha.2 3 (by decide) (by decide) (rotate (swap hc)))⟩
        · intro ⟨h1, h2, h3⟩
          refine ⟨by decide, ?_⟩
          intro k hik hjk hc
          fin_cases k
          · exact hik rfl
          · exact (b014_f.mp h1) (rotate (swap hc))
          · exact (b024_f.mp h2) (rotate (swap hc))
          · exact (b034_f.mp h3) (rotate (swap hc))
          · exact hjk rfl
      exact if_congr he rfl rfl
    · change (if (1 : Fin 5) ≠ 0 ∧ ∀ k, k ≠ 1 → k ≠ 0 → ¬ Col (P 1) (P 0) (P k) then 1 else 0) =
          (if b012 = false ∧ b013 = false ∧ b014 = false then 1 else 0)
      have he : ((1 : Fin 5) ≠ 0 ∧ ∀ k, k ≠ 1 → k ≠ 0 → ¬ Col (P 1) (P 0) (P k)) ↔ (b012 = false ∧ b013 = false ∧ b014 = false) := by
        constructor
        · intro ha
          exact ⟨b012_f.mpr (fun hc => ha.2 2 (by decide) (by decide) (swap hc)), b013_f.mpr (fun hc => ha.2 3 (by decide) (by decide) (swap hc)), b014_f.mpr (fun hc => ha.2 4 (by decide) (by decide) (swap hc))⟩
        · intro ⟨h2, h3, h4⟩
          refine ⟨by decide, ?_⟩
          intro k hik hjk hc
          fin_cases k
          · exact hjk rfl
          · exact hik rfl
          · exact (b012_f.mp h2) (swap hc)
          · exact (b013_f.mp h3) (swap hc)
          · exact (b014_f.mp h4) (swap hc)
      exact if_congr he rfl rfl
    · change (if (1 : Fin 5) ≠ 1 ∧ ∀ k, k ≠ 1 → k ≠ 1 → ¬ Col (P 1) (P 1) (P k) then 1 else 0) = 0
      rw [ite_eq_right (fun he => he.1 rfl)]
    · change (if (1 : Fin 5) ≠ 2 ∧ ∀ k, k ≠ 1 → k ≠ 2 → ¬ Col (P 1) (P 2) (P k) then 1 else 0) =
          (if b012 = false ∧ b123 = false ∧ b124 = false then 1 else 0)
      have he : ((1 : Fin 5) ≠ 2 ∧ ∀ k, k ≠ 1 → k ≠ 2 → ¬ Col (P 1) (P 2) (P k)) ↔ (b012 = false ∧ b123 = false ∧ b124 = false) := by
        constructor
        · intro ha
          exact ⟨b012_f.mpr (fun hc => ha.2 0 (by decide) (by decide) (rotate hc)), b123_f.mpr (fun hc => ha.2 3 (by decide) (by decide) hc), b124_f.mpr (fun hc => ha.2 4 (by decide) (by decide) hc)⟩
        · intro ⟨h0, h3, h4⟩
          refine ⟨by decide, ?_⟩
          intro k hik hjk hc
          fin_cases k
          · exact (b012_f.mp h0) (rotate (rotate hc))
          · exact hik rfl
          · exact hjk rfl
          · exact (b123_f.mp h3) hc
          · exact (b124_f.mp h4) hc
      exact if_congr he rfl rfl
    · change (if (1 : Fin 5) ≠ 3 ∧ ∀ k, k ≠ 1 → k ≠ 3 → ¬ Col (P 1) (P 3) (P k) then 1 else 0) =
          (if b013 = false ∧ b123 = false ∧ b134 = false then 1 else 0)
      have he : ((1 : Fin 5) ≠ 3 ∧ ∀ k, k ≠ 1 → k ≠ 3 → ¬ Col (P 1) (P 3) (P k)) ↔ (b013 = false ∧ b123 = false ∧ b134 = false) := by
        constructor
        · intro ha
          exact ⟨b013_f.mpr (fun hc => ha.2 0 (by decide) (by decide) (rotate hc)), b123_f.mpr (fun hc => ha.2 2 (by decide) (by decide) (rotate (swap hc))), b134_f.mpr (fun hc => ha.2 4 (by decide) (by decide) hc)⟩
        · intro ⟨h0, h2, h4⟩
          refine ⟨by decide, ?_⟩
          intro k hik hjk hc
          fin_cases k
          · exact (b013_f.mp h0) (rotate (rotate hc))
          · exact hik rfl
          · exact (b123_f.mp h2) (rotate (swap hc))
          · exact hjk rfl
          · exact (b134_f.mp h4) hc
      exact if_congr he rfl rfl
    · change (if (1 : Fin 5) ≠ 4 ∧ ∀ k, k ≠ 1 → k ≠ 4 → ¬ Col (P 1) (P 4) (P k) then 1 else 0) =
          (if b014 = false ∧ b124 = false ∧ b134 = false then 1 else 0)
      have he : ((1 : Fin 5) ≠ 4 ∧ ∀ k, k ≠ 1 → k ≠ 4 → ¬ Col (P 1) (P 4) (P k)) ↔ (b014 = false ∧ b124 = false ∧ b134 = false) := by
        constructor
        · intro ha
          exact ⟨b014_f.mpr (fun hc => ha.2 0 (by decide) (by decide) (rotate hc)), b124_f.mpr (fun hc => ha.2 2 (by decide) (by decide) (rotate (swap hc))), b134_f.mpr (fun hc => ha.2 3 (by decide) (by decide) (rotate (swap hc)))⟩
        · intro ⟨h0, h2, h3⟩
          refine ⟨by decide, ?_⟩
          intro k hik hjk hc
          fin_cases k
          · exact (b014_f.mp h0) (rotate (rotate hc))
          · exact hik rfl
          · exact (b124_f.mp h2) (rotate (swap hc))
          · exact (b134_f.mp h3) (rotate (swap hc))
          · exact hjk rfl
      exact if_congr he rfl rfl
    · change (if (2 : Fin 5) ≠ 0 ∧ ∀ k, k ≠ 2 → k ≠ 0 → ¬ Col (P 2) (P 0) (P k) then 1 else 0) =
          (if b012 = false ∧ b023 = false ∧ b024 = false then 1 else 0)
      have he : ((2 : Fin 5) ≠ 0 ∧ ∀ k, k ≠ 2 → k ≠ 0 → ¬ Col (P 2) (P 0) (P k)) ↔ (b012 = false ∧ b023 = false ∧ b024 = false) := by
        constructor
        · intro ha
          exact ⟨b012_f.mpr (fun hc => ha.2 1 (by decide) (by decide) (rotate (rotate hc))), b023_f.mpr (fun hc => ha.2 3 (by decide) (by decide) (swap hc)), b024_f.mpr (fun hc => ha.2 4 (by decide) (by decide) (swap hc))⟩
        · intro ⟨h1, h3, h4⟩
          refine ⟨by decide, ?_⟩
          intro k hik hjk hc
          fin_cases k
          · exact hjk rfl
          · exact (b012_f.mp h1) (rotate hc)
          · exact hik rfl
          · exact (b023_f.mp h3) (swap hc)
          · exact (b024_f.mp h4) (swap hc)
      exact if_congr he rfl rfl
    · change (if (2 : Fin 5) ≠ 1 ∧ ∀ k, k ≠ 2 → k ≠ 1 → ¬ Col (P 2) (P 1) (P k) then 1 else 0) =
          (if b012 = false ∧ b123 = false ∧ b124 = false then 1 else 0)
      have he : ((2 : Fin 5) ≠ 1 ∧ ∀ k, k ≠ 2 → k ≠ 1 → ¬ Col (P 2) (P 1) (P k)) ↔ (b012 = false ∧ b123 = false ∧ b124 = false) := by
        constructor
        · intro ha
          exact ⟨b012_f.mpr (fun hc => ha.2 0 (by decide) (by decide) (swap (rotate hc))), b123_f.mpr (fun hc => ha.2 3 (by decide) (by decide) (swap hc)), b124_f.mpr (fun hc => ha.2 4 (by decide) (by decide) (swap hc))⟩
        · intro ⟨h0, h3, h4⟩
          refine ⟨by decide, ?_⟩
          intro k hik hjk hc
          fin_cases k
          · exact (b012_f.mp h0) (swap (rotate hc))
          · exact hjk rfl
          · exact hik rfl
          · exact (b123_f.mp h3) (swap hc)
          · exact (b124_f.mp h4) (swap hc)
      exact if_congr he rfl rfl
    · change (if (2 : Fin 5) ≠ 2 ∧ ∀ k, k ≠ 2 → k ≠ 2 → ¬ Col (P 2) (P 2) (P k) then 1 else 0) = 0
      rw [ite_eq_right (fun he => he.1 rfl)]
    · change (if (2 : Fin 5) ≠ 3 ∧ ∀ k, k ≠ 2 → k ≠ 3 → ¬ Col (P 2) (P 3) (P k) then 1 else 0) =
          (if b023 = false ∧ b123 = false ∧ b234 = false then 1 else 0)
      have he : ((2 : Fin 5) ≠ 3 ∧ ∀ k, k ≠ 2 → k ≠ 3 → ¬ Col (P 2) (P 3) (P k)) ↔ (b023 = false ∧ b123 = false ∧ b234 = false) := by
        constructor
        · intro ha
          exact ⟨b023_f.mpr (fun hc => ha.2 0 (by decide) (by decide) (rotate hc)), b123_f.mpr (fun hc => ha.2 1 (by decide) (by decide) (rotate hc)), b234_f.mpr (fun hc => ha.2 4 (by decide) (by decide) hc)⟩
        · intro ⟨h0, h1, h4⟩
          refine ⟨by decide, ?_⟩
          intro k hik hjk hc
          fin_cases k
          · exact (b023_f.mp h0) (rotate (rotate hc))
          · exact (b123_f.mp h1) (rotate (rotate hc))
          · exact hik rfl
          · exact hjk rfl
          · exact (b234_f.mp h4) hc
      exact if_congr he rfl rfl
    · change (if (2 : Fin 5) ≠ 4 ∧ ∀ k, k ≠ 2 → k ≠ 4 → ¬ Col (P 2) (P 4) (P k) then 1 else 0) =
          (if b024 = false ∧ b124 = false ∧ b234 = false then 1 else 0)
      have he : ((2 : Fin 5) ≠ 4 ∧ ∀ k, k ≠ 2 → k ≠ 4 → ¬ Col (P 2) (P 4) (P k)) ↔ (b024 = false ∧ b124 = false ∧ b234 = false) := by
        constructor
        · intro ha
          exact ⟨b024_f.mpr (fun hc => ha.2 0 (by decide) (by decide) (rotate hc)), b124_f.mpr (fun hc => ha.2 1 (by decide) (by decide) (rotate hc)), b234_f.mpr (fun hc => ha.2 3 (by decide) (by decide) (rotate (swap hc)))⟩
        · intro ⟨h0, h1, h3⟩
          refine ⟨by decide, ?_⟩
          intro k hik hjk hc
          fin_cases k
          · exact (b024_f.mp h0) (rotate (rotate hc))
          · exact (b124_f.mp h1) (rotate (rotate hc))
          · exact hik rfl
          · exact (b234_f.mp h3) (rotate (swap hc))
          · exact hjk rfl
      exact if_congr he rfl rfl
    · change (if (3 : Fin 5) ≠ 0 ∧ ∀ k, k ≠ 3 → k ≠ 0 → ¬ Col (P 3) (P 0) (P k) then 1 else 0) =
          (if b013 = false ∧ b023 = false ∧ b034 = false then 1 else 0)
      have he : ((3 : Fin 5) ≠ 0 ∧ ∀ k, k ≠ 3 → k ≠ 0 → ¬ Col (P 3) (P 0) (P k)) ↔ (b013 = false ∧ b023 = false ∧ b034 = false) := by
        constructor
        · intro ha
          exact ⟨b013_f.mpr (fun hc => ha.2 1 (by decide) (by decide) (rotate (rotate hc))), b023_f.mpr (fun hc => ha.2 2 (by decide) (by decide) (rotate (rotate hc))), b034_f.mpr (fun hc => ha.2 4 (by decide) (by decide) (swap hc))⟩
        · intro ⟨h1, h2, h4⟩
          refine ⟨by decide, ?_⟩
          intro k hik hjk hc
          fin_cases k
          · exact hjk rfl
          · exact (b013_f.mp h1) (rotate hc)
          · exact (b023_f.mp h2) (rotate hc)
          · exact hik rfl
          · exact (b034_f.mp h4) (swap hc)
      exact if_congr he rfl rfl
    · change (if (3 : Fin 5) ≠ 1 ∧ ∀ k, k ≠ 3 → k ≠ 1 → ¬ Col (P 3) (P 1) (P k) then 1 else 0) =
          (if b013 = false ∧ b123 = false ∧ b134 = false then 1 else 0)
      have he : ((3 : Fin 5) ≠ 1 ∧ ∀ k, k ≠ 3 → k ≠ 1 → ¬ Col (P 3) (P 1) (P k)) ↔ (b013 = false ∧ b123 = false ∧ b134 = false) := by
        constructor
        · intro ha
          exact ⟨b013_f.mpr (fun hc => ha.2 0 (by decide) (by decide) (swap (rotate hc))), b123_f.mpr (fun hc => ha.2 2 (by decide) (by decide) (rotate (rotate hc))), b134_f.mpr (fun hc => ha.2 4 (by decide) (by decide) (swap hc))⟩
        · intro ⟨h0, h2, h4⟩
          refine ⟨by decide, ?_⟩
          intro k hik hjk hc
          fin_cases k
          · exact (b013_f.mp h0) (swap (rotate hc))
          · exact hjk rfl
          · exact (b123_f.mp h2) (rotate hc)
          · exact hik rfl
          · exact (b134_f.mp h4) (swap hc)
      exact if_congr he rfl rfl
    · change (if (3 : Fin 5) ≠ 2 ∧ ∀ k, k ≠ 3 → k ≠ 2 → ¬ Col (P 3) (P 2) (P k) then 1 else 0) =
          (if b023 = false ∧ b123 = false ∧ b234 = false then 1 else 0)
      have he : ((3 : Fin 5) ≠ 2 ∧ ∀ k, k ≠ 3 → k ≠ 2 → ¬ Col (P 3) (P 2) (P k)) ↔ (b023 = false ∧ b123 = false ∧ b234 = false) := by
        constructor
        · intro ha
          exact ⟨b023_f.mpr (fun hc => ha.2 0 (by decide) (by decide) (swap (rotate hc))), b123_f.mpr (fun hc => ha.2 1 (by decide) (by decide) (swap (rotate hc))), b234_f.mpr (fun hc => ha.2 4 (by decide) (by decide) (swap hc))⟩
        · intro ⟨h0, h1, h4⟩
          refine ⟨by decide, ?_⟩
          intro k hik hjk hc
          fin_cases k
          · exact (b023_f.mp h0) (swap (rotate hc))
          · exact (b123_f.mp h1) (swap (rotate hc))
          · exact hjk rfl
          · exact hik rfl
          · exact (b234_f.mp h4) (swap hc)
      exact if_congr he rfl rfl
    · change (if (3 : Fin 5) ≠ 3 ∧ ∀ k, k ≠ 3 → k ≠ 3 → ¬ Col (P 3) (P 3) (P k) then 1 else 0) = 0
      rw [ite_eq_right (fun he => he.1 rfl)]
    · change (if (3 : Fin 5) ≠ 4 ∧ ∀ k, k ≠ 3 → k ≠ 4 → ¬ Col (P 3) (P 4) (P k) then 1 else 0) =
          (if b034 = false ∧ b134 = false ∧ b234 = false then 1 else 0)
      have he : ((3 : Fin 5) ≠ 4 ∧ ∀ k, k ≠ 3 → k ≠ 4 → ¬ Col (P 3) (P 4) (P k)) ↔ (b034 = false ∧ b134 = false ∧ b234 = false) := by
        constructor
        · intro ha
          exact ⟨b034_f.mpr (fun hc => ha.2 0 (by decide) (by decide) (rotate hc)), b134_f.mpr (fun hc => ha.2 1 (by decide) (by decide) (rotate hc)), b234_f.mpr (fun hc => ha.2 2 (by decide) (by decide) (rotate hc))⟩
        · intro ⟨h0, h1, h2⟩
          refine ⟨by decide, ?_⟩
          intro k hik hjk hc
          fin_cases k
          · exact (b034_f.mp h0) (rotate (rotate hc))
          · exact (b134_f.mp h1) (rotate (rotate hc))
          · exact (b234_f.mp h2) (rotate (rotate hc))
          · exact hik rfl
          · exact hjk rfl
      exact if_congr he rfl rfl
    · change (if (4 : Fin 5) ≠ 0 ∧ ∀ k, k ≠ 4 → k ≠ 0 → ¬ Col (P 4) (P 0) (P k) then 1 else 0) =
          (if b014 = false ∧ b024 = false ∧ b034 = false then 1 else 0)
      have he : ((4 : Fin 5) ≠ 0 ∧ ∀ k, k ≠ 4 → k ≠ 0 → ¬ Col (P 4) (P 0) (P k)) ↔ (b014 = false ∧ b024 = false ∧ b034 = false) := by
        constructor
        · intro ha
          exact ⟨b014_f.mpr (fun hc => ha.2 1 (by decide) (by decide) (rotate (rotate hc))), b024_f.mpr (fun hc => ha.2 2 (by decide) (by decide) (rotate (rotate hc))), b034_f.mpr (fun hc => ha.2 3 (by decide) (by decide) (rotate (rotate hc)))⟩
        · intro ⟨h1, h2, h3⟩
          refine ⟨by decide, ?_⟩
          intro k hik hjk hc
          fin_cases k
          · exact hjk rfl
          · exact (b014_f.mp h1) (rotate hc)
          · exact (b024_f.mp h2) (rotate hc)
          · exact (b034_f.mp h3) (rotate hc)
          · exact hik rfl
      exact if_congr he rfl rfl
    · change (if (4 : Fin 5) ≠ 1 ∧ ∀ k, k ≠ 4 → k ≠ 1 → ¬ Col (P 4) (P 1) (P k) then 1 else 0) =
          (if b014 = false ∧ b124 = false ∧ b134 = false then 1 else 0)
      have he : ((4 : Fin 5) ≠ 1 ∧ ∀ k, k ≠ 4 → k ≠ 1 → ¬ Col (P 4) (P 1) (P k)) ↔ (b014 = false ∧ b124 = false ∧ b134 = false) := by
        constructor
        · intro ha
          exact ⟨b014_f.mpr (fun hc => ha.2 0 (by decide) (by decide) (swap (rotate hc))), b124_f.mpr (fun hc => ha.2 2 (by decide) (by decide) (rotate (rotate hc))), b134_f.mpr (fun hc => ha.2 3 (by decide) (by decide) (rotate (rotate hc)))⟩
        · intro ⟨h0, h2, h3⟩
          refine ⟨by decide, ?_⟩
          intro k hik hjk hc
          fin_cases k
          · exact (b014_f.mp h0) (swap (rotate hc))
          · exact hjk rfl
          · exact (b124_f.mp h2) (rotate hc)
          · exact (b134_f.mp h3) (rotate hc)
          · exact hik rfl
      exact if_congr he rfl rfl
    · change (if (4 : Fin 5) ≠ 2 ∧ ∀ k, k ≠ 4 → k ≠ 2 → ¬ Col (P 4) (P 2) (P k) then 1 else 0) =
          (if b024 = false ∧ b124 = false ∧ b234 = false then 1 else 0)
      have he : ((4 : Fin 5) ≠ 2 ∧ ∀ k, k ≠ 4 → k ≠ 2 → ¬ Col (P 4) (P 2) (P k)) ↔ (b024 = false ∧ b124 = false ∧ b234 = false) := by
        constructor
        · intro ha
          exact ⟨b024_f.mpr (fun hc => ha.2 0 (by decide) (by decide) (swap (rotate hc))), b124_f.mpr (fun hc => ha.2 1 (by decide) (by decide) (swap (rotate hc))), b234_f.mpr (fun hc => ha.2 3 (by decide) (by decide) (rotate (rotate hc)))⟩
        · intro ⟨h0, h1, h3⟩
          refine ⟨by decide, ?_⟩
          intro k hik hjk hc
          fin_cases k
          · exact (b024_f.mp h0) (swap (rotate hc))
          · exact (b124_f.mp h1) (swap (rotate hc))
          · exact hjk rfl
          · exact (b234_f.mp h3) (rotate hc)
          · exact hik rfl
      exact if_congr he rfl rfl
    · change (if (4 : Fin 5) ≠ 3 ∧ ∀ k, k ≠ 4 → k ≠ 3 → ¬ Col (P 4) (P 3) (P k) then 1 else 0) =
          (if b034 = false ∧ b134 = false ∧ b234 = false then 1 else 0)
      have he : ((4 : Fin 5) ≠ 3 ∧ ∀ k, k ≠ 4 → k ≠ 3 → ¬ Col (P 4) (P 3) (P k)) ↔ (b034 = false ∧ b134 = false ∧ b234 = false) := by
        constructor
        · intro ha
          exact ⟨b034_f.mpr (fun hc => ha.2 0 (by decide) (by decide) (swap (rotate hc))), b134_f.mpr (fun hc => ha.2 1 (by decide) (by decide) (swap (rotate hc))), b234_f.mpr (fun hc => ha.2 2 (by decide) (by decide) (swap (rotate hc)))⟩
        · intro ⟨h0, h1, h2⟩
          refine ⟨by decide, ?_⟩
          intro k hik hjk hc
          fin_cases k
          · exact (b034_f.mp h0) (swap (rotate hc))
          · exact (b134_f.mp h1) (swap (rotate hc))
          · exact (b234_f.mp h2) (swap (rotate hc))
          · exact hjk rfl
          · exact hik rfl
      exact if_congr he rfl rfl
    · change (if (4 : Fin 5) ≠ 4 ∧ ∀ k, k ≠ 4 → k ≠ 4 → ¬ Col (P 4) (P 4) (P k) then 1 else 0) = 0
      rw [ite_eq_right (fun he => he.1 rfl)]
  rw [Finset.card_filter]
  simp_rw [hw]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change 8 ≤ ((0 + ((if b012 = false ∧ b013 = false ∧ b014 = false then 1 else 0) + ((if b012 = false ∧ b023 = false ∧ b024 = false then 1 else 0) + ((if b013 = false ∧ b023 = false ∧ b034 = false then 1 else 0) + ((if b014 = false ∧ b024 = false ∧ b034 = false then 1 else 0)))))) + (((if b012 = false ∧ b013 = false ∧ b014 = false then 1 else 0) + (0 + ((if b012 = false ∧ b123 = false ∧ b124 = false then 1 else 0) + ((if b013 = false ∧ b123 = false ∧ b134 = false then 1 else 0) + ((if b014 = false ∧ b124 = false ∧ b134 = false then 1 else 0)))))) + (((if b012 = false ∧ b023 = false ∧ b024 = false then 1 else 0) + ((if b012 = false ∧ b123 = false ∧ b124 = false then 1 else 0) + (0 + ((if b023 = false ∧ b123 = false ∧ b234 = false then 1 else 0) + ((if b024 = false ∧ b124 = false ∧ b234 = false then 1 else 0)))))) + (((if b013 = false ∧ b023 = false ∧ b034 = false then 1 else 0) + ((if b013 = false ∧ b123 = false ∧ b134 = false then 1 else 0) + ((if b023 = false ∧ b123 = false ∧ b234 = false then 1 else 0) + (0 + ((if b034 = false ∧ b134 = false ∧ b234 = false then 1 else 0)))))) + (((if b014 = false ∧ b024 = false ∧ b034 = false then 1 else 0) + ((if b014 = false ∧ b124 = false ∧ b134 = false then 1 else 0) + ((if b024 = false ∧ b124 = false ∧ b234 = false then 1 else 0) + ((if b034 = false ∧ b134 = false ∧ b234 = false then 1 else 0) + (0))))))))))
  unfold edgeCount at hcount
  omega

end CrowdSharpOrdinary

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under sy/b52-sylvester-gallai-n5/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Ordinary-Line Count among `5` Non-Collinear Points in `ℝ²`:
    every `5` distinct non-collinear points determine at least `C` ordinary lines (lines containing exactly 2 points). -/
def target_pred (C : ℝ) : Prop :=
  ∀ P : Fin 5 → ℝ × ℝ,
    Function.Injective P →
    (∃ i j k : Fin 5,
      ((P j).1 - (P i).1) * ((P k).2 - (P i).2) ≠ ((P k).1 - (P i).1) * ((P j).2 - (P i).2)) →
    2 * C ≤ ((Finset.univ.filter (fun e : Fin 5 × Fin 5 =>
      e.1 ≠ e.2 ∧ ∀ k : Fin 5, k ≠ e.1 → k ≠ e.2 →
        ((P e.2).1 - (P e.1).1) * ((P k).2 - (P e.1).2) ≠
        ((P k).1 - (P e.1).1) * ((P e.2).2 - (P e.1).2))).card : ℝ)

theorem target_bound : target_pred (4) := by
  intro P hP hnc
  have hb := CrowdSharpOrdinary.ordinary_count P hP hnc
  norm_num
  exact_mod_cast hb

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
