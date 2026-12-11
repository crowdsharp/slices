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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fe/b38-fermat-cubic-nonzero-integral-pts-box6-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Nonzero Integer Points on x₀³ + x₁³ + x₂³ + x₃³ = 0 in [−6, 6]⁴ \ {0}: ≥ C (`|{(x0,x1,x2,x3) in [-6, 6]^4 \ {0} : x0^3 + x1^3 + x2^3 + x3^3 = 0}| >= C  (exact count = 516)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc (-6 : ℤ) 6 ×ˢ (Finset.Icc (-6 : ℤ) 6 ×ˢ (Finset.Icc (-6 : ℤ) 6 ×ˢ Finset.Icc (-6 : ℤ) 6))).filter (fun q => ¬ (q.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2.1 = 0 ∧ q.2.2.2 = 0) ∧ q.1 ^ 3 + q.2.1 ^ 3 + q.2.2.1 ^ 3 + q.2.2.2 ^ 3 = 0)).card : ℕ) : ℝ)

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
private def box : Finset ℤ := Finset.Icc (-6 : ℤ) 6
private def coord (i : ℕ) : ℤ := (-6:ℤ)+i

private theorem sum_box (f : ℤ → ℕ) :
    (∑ a ∈ box, f a) = ∑ k ∈ Finset.range 13, f (coord k) := by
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
    refine ⟨(a-(-6:ℤ)).toNat,Finset.mem_range.mpr (by omega),?_⟩
    unfold coord
    omega
  · intros; rfl

private def flag (a b c d : ℕ) : ℕ :=
  if ¬ ((coord a)=0 ∧ (coord b)=0 ∧ (coord c)=0 ∧ (coord d)=0) ∧ (coord a)^3+(coord b)^3+(coord c)^3+(coord d)^3=0 then 1 else 0

private def row (a : ℕ) : ℕ :=
  tally (fun b => tally (fun c => tally (fun d => flag a b c d) 13) 13) 13
private def rowTable (i : ℕ) : ℕ := (#[42,42,42,42,36,36,36,36,36,42,42,42,42] : Array ℕ).getD i 0
private theorem row_checked (i : Fin 13) : row i.val = rowTable i.val := by
  fin_cases i <;> rfl

private theorem count_checked :
    (((box ×ˢ (box ×ˢ (box ×ˢ box))).filter (fun x => ¬ (x.1=0 ∧ x.2.1=0 ∧ x.2.2.1=0 ∧ x.2.2.2=0) ∧ x.1^3+x.2.1^3+x.2.2.1^3+x.2.2.2^3=0)).card) = 516 := by
  simp only [Finset.card_filter,Finset.sum_product]
  simp_rw [sum_box,sum_tally]
  change tally row 13 = _
  rw [tally_congr row rowTable 13 (fun i hi => row_checked ⟨i,hi⟩)]
  rfl

theorem target_bound : target_pred (516) := by
  unfold target_pred
  have h := count_checked
  unfold box at h
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
