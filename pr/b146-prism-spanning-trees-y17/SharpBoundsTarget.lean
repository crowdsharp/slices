import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Prism Graph Spanning Trees τ(Y_17) (n-prism Y_17). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((17 : ℝ) / 2) * ((2 + Real.sqrt 3) ^ 17 + (2 - Real.sqrt 3) ^ 17 - 2)

end SharpBounds

namespace SharpBounds

private noncomputable def rootAverage (n : ℕ) : ℝ :=
  ((2+Real.sqrt 3)^n+(2-Real.sqrt 3)^n)/2

private def recurrence : ℕ → ℤ × ℤ
  | 0 => (1,2)
  | n+1 => ((recurrence n).2, 4*(recurrence n).2-(recurrence n).1)

private theorem rootPowers (n : ℕ) (x : ℝ)
    (hx : x^2 = 4*x-1) : x^(n+2) = 4*x^(n+1)-x^n := calc
  _ = x^n*x^2 := pow_add x n 2
  _ = _ := by rw [hx,pow_succ]; ring

private theorem rootAverageStep (n : ℕ) :
    rootAverage (n+2) = 4 * rootAverage (n+1) - rootAverage n := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : (2+Real.sqrt 3)^2 = 4*(2+Real.sqrt 3)-1 := by nlinarith only [hs]
  have hm : (2-Real.sqrt 3)^2 = 4*(2-Real.sqrt 3)-1 := by nlinarith only [hs]
  unfold rootAverage
  rw [rootPowers n _ hp, rootPowers n _ hm]
  ring

private theorem rootAverageCertificate (n : ℕ) :
    rootAverage n = ((recurrence n).1 : ℝ) ∧ rootAverage (n+1) = ((recurrence n).2 : ℝ) := by
  induction n with
  | zero => constructor <;> norm_num [rootAverage,recurrence] <;> ring
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    change rootAverage (n+2) = ((4*(recurrence n).2-(recurrence n).1 : ℤ) : ℝ)
    rw [rootAverageStep,ih.1,ih.2]
    push_cast <;> rfl

private theorem exactPrism :
    ((17 : ℝ) / 2) * ((2 + Real.sqrt 3) ^ 17 + (2 - Real.sqrt 3) ^ 17 - 2) = 44929049777 := by
  have he : (recurrence 17).1 = 2642885282 := by decide +kernel
  have h := (rootAverageCertificate 17).1
  rw [he] at h
  unfold rootAverage at h
  linarith only [h]

theorem target_bound : target_pred (44929049777 : ℝ) := by
  unfold target_pred
  rw [exactPrism]

end SharpBounds

#print axioms SharpBounds.target_bound
