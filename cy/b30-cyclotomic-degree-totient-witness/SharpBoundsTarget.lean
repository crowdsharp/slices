import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (B : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under cy/b30-cyclotomic-degree-totient-witness/ (exclude .lake/) -/


namespace SharpBounds

/-- For every `1 ≤ n ≤ B`, there exists a prime `p ≡ 1 (mod n)` (realizing `C_n` as a quotient of `Gal(ℚ(ζ_p)/ℚ)`). -/
def target_pred (B : ℝ) : Prop :=
  1 ≤ B ∧ ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ B → ∃ p : ℕ, Nat.Prime p ∧ n ∣ (p - 1)

theorem target_bound : target_pred (12) := by
  refine ⟨by norm_num, ?_⟩
  intro n hn _
  obtain ⟨p,hp,hlt,hmod⟩ := Nat.exists_prime_gt_modEq_one 1 (k := n) (by omega)
  exact ⟨p,hp,((Nat.modEq_iff_dvd' hlt.le).mp hmod.symm)⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
