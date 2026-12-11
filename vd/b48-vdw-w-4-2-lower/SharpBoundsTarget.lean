module

public import Mathlib.Algebra.BigOperators.Fin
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/vd/b48-vdw-w-4-2-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Van der Waerden number W(4; 2) lower bound specification. -/
def target_pred (C : ℝ) : Prop :=
  ∃ (N : ℕ) (c : ℕ → Fin 2),
    C ≤ (N : ℝ) + 1 ∧
    ¬ ∃ (a d : ℕ) (col : Fin 2), 0 < d ∧ a + (4 - 1) * d < N ∧
      ∀ j < 4, c (a + j * d) = col

theorem target_bound : target_pred (35) := by
  unfold target_pred
  let c : ℕ → Fin 2 := fun i => ⟨14783751620 / 2 ^ i % 2, Nat.mod_lt _ (by decide)⟩
  have check : ∀ (a d : Fin 34), 0 < d.val → a.val + (4 - 1) * d.val < 34 →
      ¬ (c (a.val + (1 : ℕ) * d.val) = c a.val ∧ c (a.val + (2 : ℕ) * d.val) = c a.val ∧ c (a.val + (3 : ℕ) * d.val) = c a.val) := by
    decide
  refine ⟨34, c, by norm_num, ?_⟩
  rintro ⟨a,d,col,hpos,hlt,hm⟩
  have ha : a < 34 := by omega
  have hd : d < 34 := by omega
  exact check ⟨a,ha⟩ ⟨d,hd⟩ hpos hlt ⟨((hm 1 (by decide)).trans (by simpa only [Nat.zero_mul, Nat.add_zero] using (hm 0 (by decide)).symm)), ((hm 2 (by decide)).trans (by simpa only [Nat.zero_mul, Nat.add_zero] using (hm 0 (by decide)).symm)), ((hm 3 (by decide)).trans (by simpa only [Nat.zero_mul, Nat.add_zero] using (hm 0 (by decide)).symm))⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
