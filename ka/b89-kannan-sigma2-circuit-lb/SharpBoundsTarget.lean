import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ka/b89-kannan-sigma2-circuit-lb/ (exclude .lake/) -/


namespace SharpBounds

/-- Polynomial Hierarchy level `2 ≤ C` achieving fixed-polynomial circuit lower bounds (Kannan 1982). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ lvl : ℕ, 2 ≤ lvl ∧ (lvl : ℝ) ≤ C ∧
    ∀ (k : ℕ), ∃ (n : ℕ), 2 ≤ n ∧
      n ^ (2 * k) < Fintype.card ((Fin n → Bool) → Bool)

theorem target_bound : target_pred (2) := by
  refine ⟨2,le_rfl,by norm_num,?_⟩
  have sq_le_two : ∀ n : ℕ, 4 ≤ n → n^2 ≤ 2^n := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      have hnn : (n+1)^2 ≤ 2*n^2 := by
        have h : 0 ≤ ((n:ℤ)-3) * ((n:ℤ)+1) := by
          apply mul_nonneg
          all_goals omega
        exact_mod_cast (show ((n:ℤ)+1)^2 ≤ 2*(n:ℤ)^2 by nlinarith only [h])
      calc
        (n+1)^2 ≤ 2*n^2 := hnn
        _ ≤ 2*2^n := Nat.mul_le_mul_left 2 ih
        _ = 2^(n+1) := by rw [pow_succ, Nat.mul_comm]
  intro k
  let n := 2*k+4
  have hn : 4 ≤ n := by omega
  have hsq := sq_le_two n hn
  have hn' : n ≤ n^2 := by
    rw [pow_two]
    simpa only [mul_one] using Nat.mul_le_mul_left n (show 1 ≤ n by omega)
  have hsmall : 2*k < n := by omega
  have he : n*(2*k) < 2^n := (Nat.mul_lt_mul_of_pos_left hsmall
    (by omega)).trans_le (by simpa only [pow_two] using hsq)
  refine ⟨n,by omega,?_⟩
  simp only [Fintype.card_pi, Fintype.card_fin, Fintype.card_bool, Finset.prod_const, Finset.card_univ]
  calc
    n^(2*k) ≤ (2^n)^(2*k) := Nat.pow_le_pow_left (hn'.trans hsq) _
    _ = 2^(n*(2*k)) := (pow_mul _ _ _).symm
    _ < 2^(2^n) := Nat.pow_lt_pow_right (by decide) he

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
