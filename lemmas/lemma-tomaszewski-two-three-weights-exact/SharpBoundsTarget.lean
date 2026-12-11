import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_tomaszewski_two_three_weights_exact/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Tomaszewski Exact Half-Cube Verification for n = 2 and n = 3 Weights (`lemma-tomaszewski-two-three-weights-exact`): Proves Tomaszewski's inequality for n = 3 (and hence n ≤ 3 by zero-padding): sorting |a₁| ≥ |a₂| ≥ |a₃| ≥ 0, the four sign patterns opposing a₁ and a₂ (±(a₁ − a₂ + a₃) and ±(a₁ − a₂ − a₃)) ALL lie in [−1, 1] because (|a₁| − |a₂| + |a₃|)² = a₁² + a₂² + a₃² − 2(|a₁| − |a₃|)|a₂| − 2|a₁||a₃| + 2|a₁||a₃|? Even better: (x − y + z)² ≤ x² + y² + z² whenever x ≥ y ≥ z ≥ 0 since (x² + y² + z²) − (x − y + z)² = 2y(x + z) − 2xz = 2(xy − xz + yz) ≥ 2yz ≥ 0! -/
def lemma_tomaszewski_three_weights_exact_spec : Prop :=
  ∀ a : Fin 3 → ℝ,
    (∑ i : Fin 3, (a i) ^ 2) ≤ 1 →
    4 ≤ (Finset.univ.filter (fun ε : Fin 3 → Bool =>
      |∑ i : Fin 3, (if ε i then a i else -(a i))| ≤ 1)).card

private noncomputable def align_sign (x : ℝ) (b : Bool) : Bool :=
  if 0 ≤ x then b else !b

private theorem align_sign_injective (x : ℝ) : Function.Injective (align_sign x) := by
  intro a b h
  by_cases hx : 0 ≤ x
  · simpa only [align_sign, ite_eq_left hx] using h
  · simp only [align_sign, ite_eq_right hx] at h
    simpa only [Bool.not_not] using congrArg Bool.not h

private theorem signed_align (x : ℝ) (b : Bool) :
    (if align_sign x b then x else -x) = (if b then |x| else -|x|) := by
  by_cases hx : 0 ≤ x
  · simp only [align_sign, ite_eq_left hx, abs_of_nonneg hx]
  · have hxn := le_of_not_ge hx
    cases b <;> simp only [align_sign, ite_eq_right hx, abs_of_nonpos hxn, Bool.not_true,
      Bool.not_false, Bool.true_eq, Bool.false_eq_true, ite_true, ite_false, neg_neg]

theorem target_lemma : lemma_tomaszewski_three_weights_exact_spec := by
  classical
  intro a ha
  let σ := Tuple.sortDesc (fun i => |a i|)
  let x := |a (σ 0)|
  let y := |a (σ 1)|
  let z := |a (σ 2)|
  have hs := Tuple.antitone_sortDesc (fun i : Fin 3 => |a i|)
  have hxy : y ≤ x := hs (by decide : (0 : Fin 3) ≤ 1)
  have hyz : z ≤ y := hs (by decide : (1 : Fin 3) ≤ 2)
  have hx : 0 ≤ x := abs_nonneg _
  have hy : 0 ≤ y := abs_nonneg _
  have hz : 0 ≤ z := abs_nonneg _
  have hQ : x^2 + y^2 + z^2 ≤ 1 := by
    have he : (∑ i : Fin 3, |a (σ i)|^2) = ∑ i : Fin 3, (a i)^2 := by
      simp only [sq_abs, Equiv.sum_comp σ (fun i : Fin 3 => (a i)^2)]
    have he' : (∑ i : Fin 3, |a (σ i)|^2) = x^2 + (y^2 + z^2) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      rfl
    rwa [add_assoc, ← he', he]
  have hQ' : (x - y + z)^2 ≤ 1 := by
    nlinarith only [hQ, mul_nonneg hx (sub_nonneg.mpr hyz), mul_nonneg hy hz]
  have hb : x - y + z ≤ 1 := by
    by_contra! h
    have := (one_lt_sq_iff₀ (by linarith only [hxy, hz] : 0 ≤ x-y+z)).mpr h
    exact hQ'.not_gt this
  let pattern (s : Bool × Bool) (i : Fin 3) : Bool :=
    if i = 0 then s.1 else if i = 1 then !s.1 else s.2
  let assign (s : Bool × Bool) (j : Fin 3) := align_sign (a j) (pattern s (σ.symm j))
  have hinj : Function.Injective assign := by
    intro s t he
    have h₀ : align_sign (a (σ 0)) s.1 = align_sign (a (σ 0)) t.1 := by
      simpa only [assign, Equiv.symm_apply_apply, pattern, ite_true] using congrFun he (σ 0)
    have h₂ : align_sign (a (σ 2)) s.2 = align_sign (a (σ 2)) t.2 := by
      simpa only [assign, Equiv.symm_apply_apply, pattern, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide, ite_false] using congrFun he (σ 2)
    exact Prod.ext (align_sign_injective _ h₀) (align_sign_injective _ h₂)
  have hgood (s : Bool × Bool) : |∑ i : Fin 3, (if assign s i then a i else -(a i))| ≤ 1 := by
    have ht : (∑ i : Fin 3, (if assign s i then a i else -(a i))) =
        ∑ i : Fin 3, (if pattern s i then |a (σ i)| else -|a (σ i)|) := by
      rw [← Equiv.sum_comp σ (fun i : Fin 3 => if assign s i then a i else -(a i))]
      apply Finset.sum_congr rfl
      intro i _
      simp only [assign, Equiv.symm_apply_apply, signed_align]
    rw [ht]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change |(if s.1 then x else -x) + ((if !s.1 then y else -y) + (if s.2 then z else -z))| ≤ 1
    rcases s with ⟨a₀, a₁⟩
    cases a₀ <;> cases a₁ <;> simp only [Bool.not_true, Bool.not_false, Bool.true_eq,
      Bool.false_eq_true, ite_true, ite_false] <;> apply abs_le.mpr <;>
      constructor <;> linarith only [hxy, hb, hz]
  have hcard := Finset.card_le_card_of_injOn assign (s := Finset.univ)
    (t := Finset.univ.filter (fun ε : Fin 3 → Bool => |∑ i : Fin 3, (if ε i then a i else -(a i))| ≤ 1))
      (fun s _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood s⟩) hinj.injOn
  simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, show 2 * 2 = 4 from rfl] using hcard

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
