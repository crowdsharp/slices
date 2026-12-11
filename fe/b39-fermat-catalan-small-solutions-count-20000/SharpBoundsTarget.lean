import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fe/b39-fermat-catalan-small-solutions-count-20000/ (exclude .lake/) -/


namespace SharpBounds

/-- Count of Coprime Hyperbolic Fermat–Catalan Solutions (2 ≤ a ≤ b, c^z ≤ 20,000): ≥ C (`|{(a,x,b,y,c,z) : 2<=a<=b, gcd(a,b)=1, 1/x+1/y+1/z<1, a^x+b^y=c^z<=20000}| >= C  (exact count = 4)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ S : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ), (∀ t ∈ S, 2 ≤ t.1 ∧ t.1 ≤ t.2.2.1 ∧ 2 ≤ t.2.2.2.2.1 ∧ 2 ≤ t.2.1 ∧ 2 ≤ t.2.2.2.1 ∧ 2 ≤ t.2.2.2.2.2 ∧ Nat.Coprime t.1 t.2.2.1 ∧ (1 : ℝ) / (t.2.1 : ℝ) + 1 / (t.2.2.2.1 : ℝ) + 1 / (t.2.2.2.2.2 : ℝ) < 1 ∧ t.1 ^ t.2.1 + t.2.2.1 ^ t.2.2.2.1 = t.2.2.2.2.1 ^ t.2.2.2.2.2 ∧ t.2.2.2.2.1 ^ t.2.2.2.2.2 ≤ 20000) ∧ C ≤ (S.card : ℝ)

theorem target_bound : target_pred (4) := by
  let W : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
    {(2, 5, 7, 2, 3, 4), (2, 7, 17, 3, 71, 2), (3, 5, 11, 4, 122, 2), (7, 3, 13, 2, 2, 9)}
  refine ⟨W, ?_, ?_⟩
  · intro t ht
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    all_goals
      refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by norm_num, by decide, by decide⟩
  · have h : W.card = 4 := by decide
    rw [h]
    norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
