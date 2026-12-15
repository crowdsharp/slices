/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-code-perfect-hamming-7-4-sphere-packing-tight`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-code-perfect-hamming-7-4-sphere-packing-tight/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

namespace SharpBounds.HammingSeven

abbrev Word := Fin 7 → ZMod 2
abbrev Check := Fin 3 → ZMod 2

/-- The seven nonzero columns of the Hamming parity-check matrix. -/
def column : Fin 7 → Check :=
  ![![1,0,0], ![0,1,0], ![1,1,0], ![0,0,1], ![1,0,1], ![0,1,1], ![1,1,1]]

def syndrome (w : Word) (j : Fin 3) : ZMod 2 :=
  ∑ i : Fin 7, w i * column i j

def flip (w : Word) (i : Fin 7) (j : Fin 7) : ZMod 2 :=
  w j + if j = i then 1 else 0

theorem syndrome_flip (w : Word) (i : Fin 7) : syndrome (flip w i) = syndrome w + column i := by
  funext j
  simp [syndrome, flip, add_mul, Finset.sum_add_distrib, ite_mul]

theorem column_nonzero : ∀ i, column i ≠ 0 := by decide

theorem column_unique (s : Check) (hs : s ≠ 0) : ∃! i, column i = s := by
  have hex : ∀ y : Check, y ≠ 0 → ∃ i, column i = y := by decide
  have hinj : ∀ i j, column i = column j → i = j := by decide
  obtain ⟨i, hi⟩ := hex s hs
  exact ⟨i, hi, fun j hj => hinj j i (hj.trans hi.symm)⟩

theorem code_size : (Finset.univ.filter (fun w : Word => syndrome w = 0)).card = 16 := by decide

/-- Every binary word of length seven lies within one flip of a unique codeword. -/
theorem perfect_decode (w : Word) :
    ∃! c : Word, syndrome c = 0 ∧ (c = w ∨ ∃ i, c = flip w i) := by
  have double_zero : ∀ a : ZMod 2, a+a = 0 := by decide
  have add_self (s : Check) : s+s = 0 := funext (fun j => double_zero (s j))
  by_cases hs : syndrome w = 0
  · refine ⟨w, ⟨hs, Or.inl rfl⟩, ?_⟩
    rintro c ⟨hc, rfl | ⟨i, rfl⟩⟩
    · rfl
    · rw [syndrome_flip, hs, zero_add] at hc
      exact (column_nonzero i hc).elim
  · obtain ⟨i, hi, huniq⟩ := column_unique (syndrome w) hs
    refine ⟨flip w i, ⟨?_, Or.inr ⟨i, rfl⟩⟩, ?_⟩
    · rw [syndrome_flip, hi, add_self]
    · rintro c ⟨hc, rfl | ⟨j, rfl⟩⟩
      · exact (hs hc).elim
      · rw [syndrome_flip] at hc
        have hj : column j = syndrome w := by
          calc
            column j = (syndrome w + syndrome w) + column j := by rw [add_self, zero_add]
            _ = syndrome w := by rw [add_assoc, hc, add_zero]
        rw [huniq j hj]

end SharpBounds.HammingSeven


/-!
# Perfect [7, 4, 3]₂ Hamming Code Sphere-Packing Identity (2⁴ · (1 + 7) = 128 = 2⁷)
CrowdSharp Stage 0 structural lemma `lemma-code-perfect-hamming-7-4-sphere-packing-tight` feeding `summit-perfect-codes-hamming-golay`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-code-perfect-hamming-7-4-sphere-packing-tight`. -/
def lemma_statement : Prop :=
  ((2 : ℝ) ^ 4 * (1 + 7) = (2 : ℝ) ^ 7) ∧ ((2 : ℝ) ^ 4 * (2 : ℝ) ^ 3 = (2 : ℝ) ^ 7)

theorem target_lemma : lemma_statement := by
  norm_num [lemma_statement]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
