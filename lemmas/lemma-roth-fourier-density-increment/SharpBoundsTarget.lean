import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-roth-fourier-density-increment/ -/



namespace CrowdSharp.Lemmas

/-- Parseval identity for indicator functions on ZMod N (energy conservation powering Roth's Fourier increment). -/
def roth_parseval_indicator_spec : Prop :=
  ∀ (N : ℕ) [NeZero N] (A : Finset (ZMod N)),
    1 ≤ N →
    (∑ r : ZMod N,
      ‖∑ a ∈ A, Complex.exp (2 * Real.pi * Complex.I * (((r * a).val : ℝ) / (N : ℝ)))‖ ^ 2) =
      (N : ℝ) * (A.card : ℝ)

theorem target_lemma : roth_parseval_indicator_spec := by
  classical
  intro N _ A _
  let e : AddChar (ZMod N) ℂ := ZMod.stdAddChar
  have he (j : ZMod N) :
      e j = Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℝ) / (N : ℝ))) := by
    unfold e
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    push_cast
    congr 1
    ring
  have hconj (j : ZMod N) : starRingEnd ℂ (e j) = e (-j) := by
    unfold e
    rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv]
  have hsum (x : ZMod N) : (∑ r : ZMod N, e (r * x)) = if x = 0 then (N : ℂ) else 0 := by
    by_cases hx : x = 0
    · subst x
      simp only [mul_zero, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul, mul_one, ite_true]
    · rw [ite_eq_right hx]
      have hp : e.IsPrimitive := ZMod.isPrimitive_stdAddChar N
      simp only [mul_comm _ x]
      change (∑ r : ZMod N, (e.mulShift x) r) = 0
      exact AddChar.sum_eq_zero_of_ne_one (hp hx)
  simp only [← he]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul, Finset.mul_sum,
    hconj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := A), hsum, sub_eq_zero]
  calc
    (∑ i ∈ A, ∑ j ∈ A, if j = i then (N : ℂ) else 0) =
        ∑ _i ∈ A, (N : ℂ) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_ite_eq_of_mem' A i (fun _ => (N : ℂ)) hi
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_natCast, mul_comm]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
