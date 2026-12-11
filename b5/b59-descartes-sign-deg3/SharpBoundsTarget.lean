module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/de/b59-descartes-sign-deg3/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Descartes's Rule of Signs (1 sign change, deg 3):
    if `a, b, c > 0` and `d < 0`, `a x³ + b x² + c x + d = 0` has at most `C` positive roots (exact `1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → d < 0 →
    ∀ S : Finset ℝ, (∀ x ∈ S, 0 < x ∧ a * x ^ 3 + b * x ^ 2 + c * x + d = 0) → (S.card : ℝ) ≤ C

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro a b c d ha hb hc hd S hS
  have hn (x y : ℝ) (hx : x ∈ S) (hy : y ∈ S) : ¬ x < y := by
    intro hxy
    obtain ⟨hx0,hxval⟩ := hS x hx
    obtain ⟨hy0,hyval⟩ := hS y hy
    have h2 := (sq_lt_sq₀ hx0.le hy0.le).mpr hxy
    have h3 := pow_lt_pow_left₀ hxy hx0.le (by decide : (3 : ℕ) ≠ 0)
    have hw1 := mul_lt_mul_of_pos_left h3 ha
    have hw2 := mul_lt_mul_of_pos_left h2 hb
    have hw3 := mul_lt_mul_of_pos_left hxy hc
    linarith only [hw1, hw2, hw3, hxval, hyval]
  have hc1 : S.card ≤ 1 := Finset.card_le_one.mpr (fun x hx y hy =>
    le_antisymm (le_of_not_gt (hn y x hy hx)) (le_of_not_gt (hn x y hx hy)))
  exact_mod_cast hc1

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
