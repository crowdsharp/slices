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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/b41-cayley-cubic-nonzero-pts-box3/ (exclude .lake/) -/


namespace SharpBounds

/-- Nonzero Integral Solutions in [−3, 3]⁴ to Cayley's Cubic Surface xyz + xyw + xzw + yzw = 0 (≥ C) (`|{(x,y,z,w) in [-3,3]^4 \ {0} : x*y*z + x*y*w + x*z*w + y*z*w = 0}| >= C  (300 -> sharp 338)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((((Finset.Icc (-3 : ℤ) 3) ×ˢ ((Finset.Icc (-3 : ℤ) 3) ×ˢ ((Finset.Icc (-3 : ℤ) 3) ×ˢ (Finset.Icc (-3 : ℤ) 3)))).filter (fun q => (q.1 ≠ 0 ∨ q.2.1 ≠ 0 ∨ q.2.2.1 ≠ 0 ∨ q.2.2.2 ≠ 0) ∧ q.1 * q.2.1 * q.2.2.1 + q.1 * q.2.1 * q.2.2.2 + q.1 * q.2.2.1 * q.2.2.2 + q.2.1 * q.2.2.1 * q.2.2.2 = 0)).card : ℕ) : ℝ)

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
private def box : Finset ℤ := Finset.Icc (-3 : ℤ) 3
private def coord (i : ℕ) : ℤ := (-3:ℤ)+i

private theorem sum_box (f : ℤ → ℕ) :
    (∑ a ∈ box, f a) = ∑ k ∈ Finset.range 7, f (coord k) := by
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
    refine ⟨(a-(-3:ℤ)).toNat,Finset.mem_range.mpr (by omega),?_⟩
    unfold coord
    omega
  · intros; rfl

private def flag (a b c d : ℕ) : ℕ :=
  if ((coord a) ≠ 0 ∨ (coord b) ≠ 0 ∨ (coord c) ≠ 0 ∨ (coord d) ≠ 0) ∧ (coord a) * (coord b) * (coord c) + (coord a) * (coord b) * (coord d) + (coord a) * (coord c) * (coord d) + (coord b) * (coord c) * (coord d) = 0 then 1 else 0

private def row (a : ℕ) : ℕ :=
  tally (fun b => tally (fun c => tally (fun d => flag a b c d) 7) 7) 7
private def rowTable (i : ℕ) : ℕ := (#[37,34,35,126,35,34,37] : Array ℕ).getD i 0
private theorem row_checked (i : Fin 7) : row i.val = rowTable i.val := by
  fin_cases i <;> rfl

private theorem count_checked :
    (((box ×ˢ (box ×ˢ (box ×ˢ box))).filter (fun x => (x.1 ≠ 0 ∨ x.2.1 ≠ 0 ∨ x.2.2.1 ≠ 0 ∨ x.2.2.2 ≠ 0) ∧ x.1 * x.2.1 * x.2.2.1 + x.1 * x.2.1 * x.2.2.2 + x.1 * x.2.2.1 * x.2.2.2 + x.2.1 * x.2.2.1 * x.2.2.2 = 0)).card) = 338 := by
  simp only [Finset.card_filter,Finset.sum_product]
  simp_rw [sum_box,sum_tally]
  change tally row 7 = _
  rw [tally_congr row rowTable 7 (fun i hi => row_checked ⟨i,hi⟩)]
  rfl

theorem target_bound : target_pred (338) := by
  unfold target_pred
  have h := count_checked
  unfold box at h
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
