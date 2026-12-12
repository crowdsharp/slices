import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

namespace Bell344

abbrev Partitions (n : ℕ) :=
  {R : Fin n → Fin n → Bool // (∀ i, R i i = true) ∧ (∀ i j, R i j = R j i) ∧
    (∀ i j k, R i j = true → R j k = true → R i k = true)}

def label {m : ℕ} (f : Fin m → Fin m) (a : Fin (m + m)) : Fin m :=
  Sum.elim id f (finSumFinEquiv.symm a)

def toPartition {m : ℕ} (f : Fin m → Fin m) : Partitions (m + m) :=
  ⟨fun a b => decide (label f a = label f b), by
    refine ⟨fun a => decide_eq_true rfl, ?_, ?_⟩
    · intro a b
      by_cases h : label f a = label f b
      · simp [h]
      · simp [h, Ne.symm h]
    · intro a b c hab hbc
      exact decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc))⟩

theorem toPartition_injective (m : ℕ) : Function.Injective (@toPartition m) := by
  intro f g he
  funext x
  have h := congrFun (congrFun (congrArg Subtype.val he) (Fin.castAdd m (f x))) (Fin.natAdd m x)
  change decide (label f (Fin.castAdd m (f x)) = label f (Fin.natAdd m x)) =
    decide (label g (Fin.castAdd m (f x)) = label g (Fin.natAdd m x)) at h
  simp only [label, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
    Sum.elim_inl, Sum.elim_inr, id_eq, decide_true] at h
  exact of_decide_eq_true h.symm

theorem count (m : ℕ) : m ^ m ≤ Fintype.card (Partitions (m + m)) := by
  simpa only [Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective _ (toPartition_injective m)

end Bell344

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-bell-growth`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Bell Number Growth: Set Size n vs. (log B_n) / n -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 0 < y ∧ ∃ (n : ℕ), 2 ≤ n ∧ x ≤ (n : ℝ) ∧ Real.exp (y * (n : ℝ)) ≤ ((Fintype.card {R : Fin n → Fin n → Bool // (∀ i, R i i = true) ∧ (∀ i j, R i j = R j i) ∧ (∀ i j k, R i j = true → R j k = true → R i k = true)} : ℕ) : ℝ)

theorem target_point : pareto_pred (118098) (5) := by
  have general (x y : ℝ) (hx : 2 ≤ x) (hy : 0 < y) : pareto_pred x y := by
    obtain ⟨m, hm⟩ := exists_nat_gt (max x (Real.exp (2 * y)))
    have hm₁ : x < (m : ℝ) := (le_max_left _ _).trans_lt hm
    have hm₂ : Real.exp (2 * y) < (m : ℝ) := (le_max_right _ _).trans_lt hm
    have hm₀ : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    have hn : 2 ≤ m + m := by
      exact_mod_cast (show (2 : ℝ) ≤ ((m + m : ℕ) : ℝ) by push_cast; linarith)
    refine ⟨hx, hy, m + m, hn, ?_, ?_⟩
    · push_cast
      linarith
    · have hp : Real.exp (y * ((m + m : ℕ) : ℝ)) ≤ ((m ^ m : ℕ) : ℝ) := by
        rw [show y * ((m + m : ℕ) : ℝ) = (m : ℝ) * (2*y) by push_cast; ring, Real.exp_nat_mul]
        push_cast
        exact pow_le_pow_left₀ (Real.exp_nonneg _) hm₂.le _
      exact hp.trans (by exact_mod_cast Bell344.count m)
  exact general _ _ (by norm_num) (by norm_num)

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
