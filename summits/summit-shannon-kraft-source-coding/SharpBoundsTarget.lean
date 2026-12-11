/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-shannon-kraft-source-coding`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-shannon-kraft-source-coding/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Kraft–McMillan Prefix-Code Inequality & Shannon Noiseless Source-Coding Sandwich (H(P) ≤ L < H(P) + 1) (`summit-shannon-kraft-source-coding`):
    Every prefix-free binary code satisfies ∑_i 2^{−ℓ_i} ≤ 1 and expected length ∑_i P_i ℓ_i ≥ H₂(P), while Shannon lengths ℓ_i = ⌈−log₂ P_i⌉ satisfy ∑_i 2^{−ℓ_i} ≤ 1 and ∑_i P_i ℓ_i < H₂(P) + 1.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-shannon-kraft-source-coding/`. -/
def target_conjecture : Prop :=
  (∀ (M : ℕ) (P : Fin M → ℝ) (ℓ : Fin M → ℕ),
    1 ≤ M →
    (∀ i : Fin M, 0 < P i) → (∑ i : Fin M, P i = 1) →
    (∑ i : Fin M, ((1 / 2 : ℝ) ^ (ℓ i))) ≤ 1 →
    (- ∑ i : Fin M, P i * (Real.log (P i) / Real.log 2)) ≤ ∑ i : Fin M, P i * (ℓ i : ℝ)) ∧
  (∀ (M : ℕ) (P : Fin M → ℝ) (ℓ : Fin M → ℕ),
    1 ≤ M →
    (∀ i : Fin M, 0 < P i) → (∑ i : Fin M, P i = 1) →
    (∀ i : Fin M, -(Real.log (P i) / Real.log 2) ≤ (ℓ i : ℝ) ∧ (ℓ i : ℝ) < -(Real.log (P i) / Real.log 2) + 1) →
    ((∑ i : Fin M, ((1 / 2 : ℝ) ^ (ℓ i))) ≤ 1) ∧
    (∑ i : Fin M, P i * (ℓ i : ℝ)) < (- ∑ i : Fin M, P i * (Real.log (P i) / Real.log 2)) + 1)

private def entropyLowerSpec : Prop :=
  ∀ (M : ℕ) (P : Fin M → ℝ) (ℓ : Fin M → ℕ),
    1 ≤ M →
    (∀ i : Fin M, 0 < P i) → (∑ i : Fin M, P i = 1) →
    (∑ i : Fin M, ((1 / 2 : ℝ) ^ (ℓ i))) ≤ 1 →
    (- ∑ i : Fin M, P i * (Real.log (P i) / Real.log 2)) ≤ ∑ i : Fin M, P i * (ℓ i : ℝ)

private theorem entropy_lower : entropyLowerSpec := by
  intro M P ℓ _ hP hsum hK
  let q (i : Fin M) : ℝ := (1/2 : ℝ)^(ℓ i)
  have hq (i : Fin M) : 0 < q i := pow_pos (by norm_num) _
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog (i : Fin M) : Real.log (q i) = -(ℓ i : ℝ) * Real.log 2 := by
    have ha : Real.log (1/2:ℝ) = -Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
    rw [show q i = (1/2 : ℝ)^(ℓ i) from rfl, Real.log_pow, ha, neg_mul, mul_neg]
  have hpoint (i : Fin M) :
      -((P i * (ℓ i : ℝ)) * Real.log 2) - P i * Real.log (P i) ≤ q i-P i := by
    have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hq i) (hP i))) (hP i).le
    rw [Real.log_div (hq i).ne' (hP i).ne', hlog] at hh
    have he : P i * (q i / P i - 1) = q i - P i := by field_simp [(hP i).ne']
    rw [he] at hh
    linarith only [hh]
  have hb := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hpoint i)
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hsum] at hb
  have hEnt : (-∑ i, P i * (Real.log (P i)/Real.log 2)) =
      (-∑ i, P i * Real.log (P i)) / Real.log 2 := by
    simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, neg_mul]
  rw [hEnt, div_le_iff₀ hl]
  linarith only [hb, hK]

theorem target_theorem : target_conjecture := by
  constructor
  · exact entropy_lower
  · intro M P l hM hP hsum hLen
    have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hone (i : Fin M) : (1/2 : ℝ) ^ l i ≤ P i := by
      have hpos : (0:ℝ) < (1/2 : ℝ)^l i := pow_pos (by norm_num) _
      apply (Real.strictMonoOn_log.le_iff_le hpos (hP i)).mp
      change Real.log ((1/2 : ℝ)^l i) ≤ Real.log (P i)
      rw [Real.log_pow, Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
      have h := (neg_le.mp (hLen i).1)
      have hk := (le_div_iff₀ hlog).mp h
      linarith
    refine ⟨(Finset.sum_le_sum (fun i _ => hone i)).trans_eq hsum, ?_⟩
    have hp (i : Fin M) : P i * (l i : ℝ) < -(P i * (Real.log (P i) / Real.log 2)) + P i := by
      have h := mul_lt_mul_of_pos_left (hLen i).2 (hP i)
      linarith
    have hne : (Finset.univ : Finset (Fin M)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have h := Finset.sum_lt_sum_of_nonempty hne (fun i _ => hp i)
    simpa only [Finset.sum_add_distrib, Finset.sum_neg_distrib, hsum] using h

#print axioms target_theorem

end SharpBounds
