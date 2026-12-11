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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fe/b41-fermat-cubic-f7-projective-pts-99/ (exclude .lake/) -/


namespace SharpBounds

/-- Projective ℙ³(𝔽₇) Point Count (|X_aff(𝔽₇)| − 1) / 6 ≥ C on Fermat's Cubic x³ + y³ + z³ + w³ = 0 (`(|{(x,y,z,w) in F_7^4 : x^3 + y^3 + z^3 + w^3 == 0 (mod 7)}| - 1) / 6 >= C  (57 = |P^2(F_7)| -> 99)`). -/
def target_pred (C : ℝ) : Prop :=
  C * 6 ≤ (((((Finset.Icc 0 6 ×ˢ (Finset.Icc 0 6 ×ˢ (Finset.Icc 0 6 ×ˢ Finset.Icc 0 6))).filter (fun q => (q.1 ^ 3 + q.2.1 ^ 3 + q.2.2.1 ^ 3 + q.2.2.2 ^ 3) % 7 = 0)).card - 1 : ℕ) : ℝ))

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
private def box : Finset ℕ := Finset.Icc (0 : ℕ) 6
private def coord (i : ℕ) : ℕ := (0:ℕ)+i

private theorem sum_box (f : ℕ → ℕ) :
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
    exact ⟨a,Finset.mem_range.mpr (by omega),by simp only [coord,zero_add]⟩
  · intros; rfl

private def flag (a b c d : ℕ) : ℕ :=
  if ((coord a) ^ 3 + (coord b) ^ 3 + (coord c) ^ 3 + (coord d) ^ 3) % 7 = 0 then 1 else 0

private def row (a : ℕ) : ℕ :=
  tally (fun b => tally (fun c => tally (fun d => flag a b c d) 7) 7) 7
private def rowTable (i : ℕ) : ℕ := (#[55,90,90,90,90,90,90] : Array ℕ).getD i 0
private theorem row_checked (i : Fin 7) : row i.val = rowTable i.val := by
  fin_cases i <;> rfl

private theorem count_checked :
    (((box ×ˢ (box ×ˢ (box ×ˢ box))).filter (fun x => (x.1 ^ 3 + x.2.1 ^ 3 + x.2.2.1 ^ 3 + x.2.2.2 ^ 3) % 7 = 0)).card) = 595 := by
  simp only [Finset.card_filter,Finset.sum_product]
  simp_rw [sum_box,sum_tally]
  change tally row 7 = _
  rw [tally_congr row rowTable 7 (fun i hi => row_checked ⟨i,hi⟩)]
  rfl

theorem target_bound : target_pred (99) := by
  unfold target_pred
  have h := count_checked
  unfold box at h
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
