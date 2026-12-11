module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/gl/b29-gl2-ramanujan-tau-p11-bound/ (exclude .lake/) -/


namespace SharpBounds

/-- Certified Ramanujan–Petersson constant `C` across the first five prime values of `τ(p)`:
    `τ(2) = -24`, `τ(3) = 252`, `τ(5) = 4830`, `τ(7) = -16744`, `τ(11) = 534612`. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧
  ∀ pair ∈ ([((2 : ℕ), (-24 : ℤ)), (3, 252), (5, 4830), (7, -16744), (11, 534612)] : List (ℕ × ℤ)),
    |(pair.2 : ℝ)| ≤ C * ((pair.1 : ℝ) ^ ((11 : ℝ) / 2))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (2) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  intro pair hp
  have hpow (p : ℝ) (h : 0 ≤ p) : (p^((11:ℝ)/2))^2 = p^11 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h, show (11:ℝ)/2 * ((2:ℕ):ℝ) = ((11:ℕ):ℝ) by norm_num,
      Real.rpow_natCast]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp <;>
    rw [mul_pow,hpow _ (by positivity)] <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
