import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under le/b100-legendre-v2-fact-64/ (exclude .lake/) -/


namespace SharpBounds

/-- Legendre Valuation v_{2}(64!) ≥ C (Exact 63) (Exact 2-adic valuation of 64!). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ j ∈ Finset.Icc 1 8, 64 / (2 ^ j) : ℕ) : ℝ) ∧
  (2 ^ 63 ∣ Nat.factorial 64)

theorem target_bound : target_pred (63) := by
  refine ⟨?_, ?_⟩
  · have h : (∑ j ∈ Finset.Icc (1 : ℕ) 8, 64 / (2 ^ j) : ℕ) = 63 := by decide +kernel
    rw [h]
    norm_num
  · have hfac48 : Nat.factorial 48 = 12413915592536072670862289047373375038521486354677760000000000 := rfl
    have hfac64 : Nat.factorial 64 = 126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000 := by
      rw [← Nat.factorial_mul_descFactorial (n := 64) (k := 16) (by decide),
        show (64 : ℕ) - 16 = 48 by rfl, hfac48]; rfl
    exact ⟨13757108753595648665519665029568345104465749222289382342659100341796875, by rw [hfac64]; rfl⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
