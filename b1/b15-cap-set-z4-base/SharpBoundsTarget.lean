import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B15CapSetZ4BaseBound (c : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B15CapSetZ4BaseBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/b15-cap-set-z4-base/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: Petrov-Pohoata (2018) 3-AP-free subset base `c` in `(ZMod 4)^n`:
    for every `n ≥ 1` and every subset `A ⊆ Fin n → ZMod 4` containing no three distinct elements
    with `x + z = 2 y`, `|A| ≤ c^n` (Petrov & Pohoata 2018: `c = 3.6107`). -/
def B15CapSetZ4BaseBound (c : ℝ) : Prop :=
  ∀ (n : ℕ) (A : Finset (Fin n → ZMod 4)), 1 ≤ n →
    (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = 2 • y → x = y) →
      (A.card : ℝ) ≤ c ^ n

theorem target_bound : B15CapSetZ4BaseBound (2) := by
  intro n A _ hfree
  let parity (x : Fin n → ZMod 4) (i : Fin n) : ZMod 2 := (x i).val
  have hpair : ∀ u v : ZMod 4, ((u.val : ZMod 2) = (v.val : ZMod 2)) → u + u = 2 • v := by decide
  have hcard : A.card ≤ 2 ^ n := by
    have hinj : Set.InjOn parity (A : Set (Fin n → ZMod 4)) := by
      intro x hx y hy he
      apply hfree x hx y hy x hx
      funext i
      exact hpair (x i) (y i) (congrFun he i)
    rw [← show Fintype.card (Fin n → ZMod 2) = 2 ^ n by
      simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]]
    exact Finset.card_le_card_of_injOn parity (fun _ _ => Finset.mem_univ _) hinj
  exact_mod_cast hcard

end SharpBounds

#print axioms SharpBounds.target_bound
