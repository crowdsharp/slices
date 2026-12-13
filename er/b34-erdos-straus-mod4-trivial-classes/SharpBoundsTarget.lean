import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under er/b34-erdos-straus-mod4-trivial-classes/ (exclude .lake/) -/


namespace SharpBounds

/-- Count of Residue Classes r ∈ {0, 1, 2, 3} (mod 4) Solved Identically in One Algebraic Step for 4/n = 1/x + 1/y + 1/z (`Every n >= 2 with n % 4 != 1 (3 of 4 classes mod 4) satisfies 4/n = 1/x + 1/y + 1/z by explicit polynomial formulas`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ C ≤ 4 ∧ ∃ R : Finset (ZMod 4), (C ≤ (R.card : ℝ)) ∧ ∀ r ∈ R, r ≠ 1 ∧ ∀ n : ℕ, 2 ≤ n → (n : ZMod 4) = r → ∃ x y z : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ 4 * x * y * z = n * (x * y + x * z + y * z)

private theorem even_erdos_straus (n : ℕ) (hn : 2 ≤ n) (he : 2 ∣ n) :
    ∃ x y z : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧
      4*x*y*z = n*(x*y+x*z+y*z) := by
  obtain ⟨k,rfl⟩ := he
  refine ⟨k,2*k,2*k,by omega,by omega,by omega,?_ ⟩
  ring

theorem target_bound : target_pred (3) := by
  refine ⟨by norm_num, by norm_num, {0, 2, 3}, ?_, ?_⟩
  · have h : ({0, 2, 3} : Finset (ZMod 4)).card = 3 := by decide
    rw [h]; norm_num
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      intro n hn h
      have hm : n % 4 = 0 := (ZMod.natCast_eq_natCast_iff' n 0 4).mp h
      exact even_erdos_straus n hn (by omega)
    · refine ⟨by decide, ?_⟩
      intro n hn h
      have hm : n % 4 = 2 := (ZMod.natCast_eq_natCast_iff' n 2 4).mp h
      exact even_erdos_straus n hn (by omega)
    · refine ⟨by decide, ?_⟩
      intro n hn h
      have hm : n % 4 = 3 := (ZMod.natCast_eq_natCast_iff' n 3 4).mp h
      obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = 4*k+3 := ⟨n/4, by omega⟩
      have hy : 0 < 2*(4*k+3)*(k+1) :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      refine ⟨k+1, 2*(4*k+3)*(k+1), 2*(4*k+3)*(k+1), by omega, hy, hy, ?_⟩
      ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
