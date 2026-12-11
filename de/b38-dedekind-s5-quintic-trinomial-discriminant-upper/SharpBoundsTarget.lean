import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under de/b38-dedekind-s5-quintic-trinomial-discriminant-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Minimal Trinomial S₅ Galois Discriminant |5⁵ a⁴ + 4⁴ b⁵| ≤ C Realizing Mod-3 5-Cycle and Mod-2 (2,3)-Split (`exists a, b in Z, x^5+ax+b irred mod 3 and root-free mod 2, |3125*a^4 + 256*b^5| <= C  (2869 for x^5 - x - 1)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ a b : ℤ, (∀ r ∈ Finset.range 3, ((r : ℤ) ^ 5 + a * (r : ℤ) + b) % 3 ≠ 0) ∧ (∀ c d e : ℤ, ¬ (∀ x : ℤ, ((x ^ 2 + c * x + d) * (x ^ 3 - c * x ^ 2 + (c ^ 2 - d) * x + e) - (x ^ 5 + a * x + b)) % 3 = 0)) ∧ (∀ r ∈ Finset.range 2, ((r : ℤ) ^ 5 + a * (r : ℤ) + b) % 2 ≠ 0) ∧ 0 < |3125 * a ^ 4 + 256 * b ^ 5| ∧ (|3125 * a ^ 4 + 256 * b ^ 5| : ℝ) ≤ C

private theorem noFactorFunction (c d e : ZMod 3) :
    ¬ (∀ x : ZMod 3, (x^2 + c*x + d) * (x^3 - c*x^2 + (c^2 - d)*x + e) -
      (x^5 + (-1)*x + (-1)) = 0) := by
  revert c d e
  decide

theorem target_bound : target_pred (2869) := by
  refine ⟨-1, -1, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · intro r hr
    have hh := Finset.mem_range.mp hr
    interval_cases r <;> norm_num
  · intro c d e h
    apply noFactorFunction (c : ZMod 3) (d : ZMod 3) (e : ZMod 3)
    intro x
    have hd := Int.dvd_iff_emod_eq_zero.mpr (h (x.val : ℤ))
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hd
    simpa only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Int.cast_neg, Int.cast_one, ZMod.natCast_zmod_val] using hz
  · intro r hr
    have hh := Finset.mem_range.mp hr
    interval_cases r <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
