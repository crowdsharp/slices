import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/vd/b48-vdw-w-3-2-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Van der Waerden number W(3; 2) upper bound specification. -/
def target_pred (C : ℝ) : Prop :=
  ∃ N : ℕ, (N : ℝ) ≤ C ∧
    ∀ c : ℕ → Fin 2,
      ∃ (a d : ℕ) (col : Fin 2), 0 < d ∧ a + (3 - 1) * d < N ∧
        ∀ j < 3, c (a + j * d) = col

private theorem vdw9_checked :
    ∀ c : Fin 9 → Fin 2, ∃ a d : Fin 9, 0 < d.val ∧ a.val + 2*d.val < 9 ∧
      c a = c (Fin.ofNat 9 (a.val+d.val)) ∧ c a = c (Fin.ofNat 9 (a.val+2*d.val)) := by
  decide +kernel

theorem target_bound : target_pred (9) := by
  refine ⟨9,le_rfl,?_⟩
  intro c
  obtain ⟨a,d,hd,ha,h₁,h₂⟩ := vdw9_checked (fun b => c b.val)
  have hb : a.val+d.val < 9 := by omega
  change c a.val = c ((a.val+d.val)%9) at h₁
  change c a.val = c ((a.val+2*d.val)%9) at h₂
  rw [Nat.mod_eq_of_lt hb] at h₁
  rw [Nat.mod_eq_of_lt ha] at h₂
  refine ⟨a.val,d.val,c a.val,hd,ha,?_⟩
  intro j hj
  interval_cases j
  · simp only [zero_mul,add_zero]
  · simpa only [one_mul] using h₁.symm
  · exact h₂.symm

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
