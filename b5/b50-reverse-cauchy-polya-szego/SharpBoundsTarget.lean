module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/re/b50-reverse-cauchy-polya-szego/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Pólya–Szegő Reverse Cauchy–Schwarz on `[1, 2]`:
    `(∑ a_i²)(∑ b_i²) ≤ C · (∑ a_i b_i)²` (sharp `C = 25/16`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    (∀ i, (1 : ℝ) ≤ a i ∧ a i ≤ 2) → (∀ i, (1 : ℝ) ≤ b i ∧ b i ≤ 2) →
    (∑ i : Fin n, (a i) ^ 2) * (∑ i : Fin n, (b i) ^ 2) ≤ C * (∑ i : Fin n, a i * b i) ^ 2

theorem target_bound : target_pred (25 / 16) := by
  unfold target_pred
  intro n a b ha hb
  let A := ∑ i : Fin n, (a i)^2
  let B := ∑ i : Fin n, (b i)^2
  let S := ∑ i : Fin n, a i*b i
  have hn : 0 ≤ A+B := add_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hpoint (i : Fin n) : (a i)^2+(b i)^2 ≤ (5/2)*(a i*b i) := by
    have h1 : 0 ≤ 2*b i-a i := by linarith only [(ha i).2,(hb i).1]
    have h2 : 0 ≤ 2*a i-b i := by linarith only [(hb i).2,(ha i).1]
    nlinarith only [mul_nonneg h1 h2]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at h
  change A+B ≤ (5/2)*S at h
  have hs := pow_le_pow_left₀ hn h 2
  change A*B ≤ _ * S^2
  nlinarith only [hs,sq_nonneg (A-B)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
