import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/cl/b45-clebsch-cubic-split-f11-projective-pts-199/ (exclude .lake/) -/


namespace SharpBounds

/-- Maximal Weil–Manin Split Point Count #S_{Clebsch}(𝔽₁₁) ≥ C (Exact 11² + 7·11 + 1 = 199) (`(#{x in F_11^5 \ {0} : sum x_i = 0 and sum x_i^3 = 0}) / 10 >= C  (133 -> sharp 199)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((((Finset.Icc 0 10 ×ˢ (Finset.Icc 0 10 ×ˢ (Finset.Icc 0 10 ×ˢ Finset.Icc 0 10))).filter (fun x => (x.1 ^ 3 + x.2.1 ^ 3 + x.2.2.1 ^ 3 + x.2.2.2 ^ 3 + ((44 - x.1 - x.2.1 - x.2.2.1 - x.2.2.2) % 11) ^ 3) % 11 = 0)).card - 1) / 10 : ℕ) : ℝ)

private def tally (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun k t => t + f k) n

private theorem sum_tally (f : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ Finset.range n, f i) = tally f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ,ih]; rfl

private theorem tally_congr (f g : ℕ → ℕ) (n : ℕ) (h : ∀ i<n, f i=g i) :
    tally f n=tally g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change tally f n + f n = tally g n + g n
    rw [ih (fun i hi => h i (by omega)),h n (by omega)]
private def box : Finset ℕ := Finset.Icc (0 : ℕ) 10
private def coord (i : ℕ) : ℕ := (0:ℕ)+i

private theorem sum_box (f : ℕ → ℕ) :
    (∑ a ∈ box, f a) = ∑ k ∈ Finset.range 11, f (coord k) := by
  symm
  apply Finset.sum_bij (fun k _ => coord k)
  · intro k hk
    simp only [box,coord,Finset.mem_range,Finset.mem_Icc] at hk ⊢
    omega
  · intro a _ b _ h
    unfold coord at h
    omega
  · intro a ha
    simp only [box,Finset.mem_range,Finset.mem_Icc] at ha
    exact ⟨a,Finset.mem_range.mpr (by omega),by simp only [coord,zero_add]⟩
  · intros; rfl

private def flag (a b c d : ℕ) : ℕ :=
  if ((coord a) ^ 3 + (coord b) ^ 3 + (coord c) ^ 3 + (coord d) ^ 3 + ((44 - (coord a) - (coord b) - (coord c) - (coord d)) % 11) ^ 3) % 11 = 0 then 1 else 0

private def row (a : ℕ) : ℕ :=
  tally (fun b => tally (fun c => tally (fun d => flag a b c d) 11) 11) 11
private def rowTable (i : ℕ) : ℕ := (#[331,166,166,166,166,166,166,166,166,166,166] : Array ℕ).getD i 0
private theorem row_checked (i : Fin 11) : row i.val = rowTable i.val := by
  fin_cases i <;> rfl

private theorem count_checked :
    (((box ×ˢ (box ×ˢ (box ×ˢ box))).filter (fun x => (x.1 ^ 3 + x.2.1 ^ 3 + x.2.2.1 ^ 3 + x.2.2.2 ^ 3 + ((44 - x.1 - x.2.1 - x.2.2.1 - x.2.2.2) % 11) ^ 3) % 11 = 0)).card) = 1991 := by
  simp only [Finset.card_filter,Finset.sum_product]
  simp_rw [sum_box,sum_tally]
  change tally row 11 = _
  rw [tally_congr row rowTable 11 (fun i hi => row_checked ⟨i,hi⟩)]
  rfl

theorem target_bound : target_pred (199) := by
  unfold target_pred
  have h := count_checked
  unfold box at h
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
