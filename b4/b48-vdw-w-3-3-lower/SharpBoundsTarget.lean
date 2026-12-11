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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/vd/b48-vdw-w-3-3-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Van der Waerden number W(3; 3) lower bound specification. -/
def target_pred (C : ℝ) : Prop :=
  ∃ (N : ℕ) (c : ℕ → Fin 3),
    C ≤ (N : ℝ) + 1 ∧
    ¬ ∃ (a d : ℕ) (col : Fin 3), 0 < d ∧ a + (3 - 1) * d < N ∧
      ∀ j < 3, c (a + j * d) = col

theorem target_bound : target_pred (27) := by
  unfold target_pred
  let c : ℕ → Fin 3 := fun i => ⟨1592830351395 / 3 ^ i % 3, Nat.mod_lt _ (by decide)⟩
  have check : ∀ (a d : Fin 26), 0 < d.val → a.val + (3 - 1) * d.val < 26 →
      ¬ (c (a.val + (1 : ℕ) * d.val) = c a.val ∧ c (a.val + (2 : ℕ) * d.val) = c a.val) := by
    decide
  refine ⟨26, c, by norm_num, ?_⟩
  rintro ⟨a,d,col,hpos,hlt,hm⟩
  have ha : a < 26 := by omega
  have hd : d < 26 := by omega
  exact check ⟨a,ha⟩ ⟨d,hd⟩ hpos hlt ⟨((hm 1 (by decide)).trans (by simpa only [Nat.zero_mul, Nat.add_zero] using (hm 0 (by decide)).symm)), ((hm 2 (by decide)).trans (by simpa only [Nat.zero_mul, Nat.add_zero] using (hm 0 (by decide)).symm))⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
