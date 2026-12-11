import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/di/b33-diagonal-cubic-trivial-lines-count/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Exact number of projective Cayley–Salmon lines on the smooth Fermat cubic surface `x₀³ + x₁³ + x₂³ + x₃³ = 0` (`C = 27`). -/
def target_pred (C : ℝ) : Prop :=
  ((((Finset.univ : Finset (Fin 3)) ×ˢ ((Finset.univ : Finset (ZMod 3)) ×ˢ (Finset.univ : Finset (ZMod 3)))).filter
    (fun t => ∀ (u v : ℂ),
      (u ^ 3 + (-(Complex.exp (2 * Real.pi * Complex.I * ((t.2.1.val : ℝ) / 3)) * u)) ^ 3) +
      (v ^ 3 + (-(Complex.exp (2 * Real.pi * Complex.I * ((t.2.2.val : ℝ) / 3)) * v)) ^ 3) = 0)).card : ℝ) = C

private noncomputable def rootPhase (a : ZMod 3) : ℂ :=
  2*Real.pi*Complex.I*((a.val:ℝ)/3)

private noncomputable def cubicRoot (a : ZMod 3) : ℂ := Complex.exp (rootPhase a)

private theorem cubicRoot_cube (a : ZMod 3) : cubicRoot a ^ 3 = 1 := by
  rw [cubicRoot,← Complex.exp_nat_mul]
  have he : (↑(3:ℕ):ℂ)*rootPhase a = (a.val:ℂ)*(2*Real.pi*Complex.I) := by
    unfold rootPhase
    push_cast
    ring
  rw [he,Complex.exp_nat_mul_two_pi_mul_I]

private theorem cubicRoot_ne_zero (a : ZMod 3) : cubicRoot a ≠ 0 := Complex.exp_ne_zero _

private theorem cubicRoot_val_eq {a b : ZMod 3} (h : a.val≤b.val) (he : cubicRoot a=cubicRoot b) :
    a.val=b.val := by
  have hex := Complex.exp_eq_exp_iff_exp_sub_eq_one.mp he.symm
  have hs : rootPhase b-rootPhase a = 2*Real.pi*Complex.I*((b.val-a.val:ℕ):ℂ)/3 := by
    unfold rootPhase
    push_cast [Nat.cast_sub h]
    ring
  rw [hs] at hex
  have hd := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (N:=3) (by decide)).mp hex
  have ha := a.val_lt
  have hb := b.val_lt
  omega

private theorem cubicRoot_inj : Function.Injective cubicRoot := by
  intro a b he
  apply ZMod.val_injective 3
  rcases le_total a.val b.val with h|h
  · exact cubicRoot_val_eq h he
  · exact (cubicRoot_val_eq h he.symm).symm

theorem target_bound : target_pred (27) := by
  unfold target_pred
  rw [Finset.filter_true_of_mem]
  · simp only [Finset.card_product,Finset.card_univ,Fintype.card_fin,ZMod.card]
    norm_num
  · intro t _ u v
    change u^3+(-(cubicRoot t.2.1*u))^3+
      (v^3+(-(cubicRoot t.2.2*v))^3)=0
    linear_combination -u^3*(cubicRoot_cube t.2.1)-v^3*(cubicRoot_cube t.2.2)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
