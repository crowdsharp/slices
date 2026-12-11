import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lo/b58-log-sum-inequality/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for the Log-Sum Inequality:
    for positive `a, b : Fin n → ℝ` (`n ≥ 1`), `(∑ a) log((∑ a)/(∑ b)) ≤ C · ∑ a_i log(a_i / b_i)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ), 1 ≤ n →
    (∀ i, 0 < a i) → (∀ i, 0 < b i) →
    (∑ i : Fin n, a i) * Real.log ((∑ i : Fin n, a i) / (∑ i : Fin n, b i)) ≤
      C * ∑ i : Fin n, a i * Real.log (a i / b i)

theorem target_bound : target_pred (1) := by
  intro n a b hn ha hb
  let A := ∑ i : Fin n, a i
  let B := ∑ i : Fin n, b i
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hA : 0 < A := Finset.sum_pos (fun i _ => ha i) hne
  have hB : 0 < B := Finset.sum_pos (fun i _ => hb i) hne
  have point (i : Fin n) :
      a i * (Real.log (A/B) - Real.log (a i/b i)) ≤ (A/B) * b i - a i := by
    let t := (A/B)/(a i/b i)
    have ht : 0 < t := div_pos (div_pos hA hB) (div_pos (ha i) (hb i))
    have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ht) (ha i).le
    have hform : a i * (t - 1) = (A/B) * b i - a i := by
      dsimp only [t]
      field_simp [(ha i).ne', (hb i).ne', hB.ne']
      <;> ring
    dsimp only [t] at hlog
    rw [Real.log_div (div_pos hA hB).ne' (div_pos (ha i) (hb i)).ne'] at hlog
    exact hlog.trans_eq hform
  have total := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => point i)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at total
  change A * Real.log (A/B) - (∑ i, a i * Real.log (a i/b i)) ≤ (A/B) * B - A at total
  rw [div_mul_cancel₀ A hB.ne', sub_self] at total
  change A * Real.log (A/B) ≤ 1 * (∑ i, a i * Real.log (a i/b i))
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
