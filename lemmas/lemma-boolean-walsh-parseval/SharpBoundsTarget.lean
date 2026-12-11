import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_boolean_walsh_parseval/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Boolean Hypercube Walsh–Fourier Parseval Identity ∑ f̂(S)² = E[f²] (`lemma-boolean-walsh-parseval`): Standalone Parseval–Plancherel theorem on the Boolean hypercube {false, true}^n. -/
def lemma_boolean_walsh_parseval_spec : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ),
    let f_hat : Finset (Fin n) → ℝ := fun S =>
      ((1 : ℝ) / ((2 : ℝ) ^ n)) * ∑ x : (Fin n → Bool),
        f x * (∏ i ∈ S, (if x i then (-1 : ℝ) else 1))
    (∑ S : Finset (Fin n), (f_hat S) ^ 2) =
      ((1 : ℝ) / ((2 : ℝ) ^ n)) * ∑ x : (Fin n → Bool), (f x) ^ 2

private def bitSign (b : Bool) : ℝ := if b then -1 else 1

private def walsh {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, bitSign (x i)

private theorem walshOrthogonal {n : ℕ} (x y : Fin n → Bool) :
    (∑ S : Finset (Fin n), walsh S x * walsh S y) = if y = x then (2 : ℝ) ^ n else 0 := by
  classical
  let p (i : Fin n) := bitSign (x i) * bitSign (y i)
  have hF (S : Finset (Fin n)) : walsh S x * walsh S y = ∏ i ∈ S, p i := by
    simp only [walsh, p, Finset.prod_mul_distrib]
  have hprod : (∑ S : Finset (Fin n), ∏ i ∈ S, p i) = ∏ i, (p i + 1) := by
    simpa only [Finset.powerset_univ] using (Finset.prod_add_one (f := p) Finset.univ).symm
  have hbit (a b : Bool) : bitSign a * bitSign b + 1 = if a = b then 2 else 0 := by
    cases a <;> cases b <;> norm_num [bitSign]
  simp only [hF, hprod]
  split_ifs with hxy
  · subst y
    simp only [p, hbit, ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact hxy (funext fun i => (h i).symm)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [p, hbit, ite_eq_right hi])

private theorem walshParseval (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    (∑ S : Finset (Fin n), (((1 : ℝ) / (2 : ℝ) ^ n) *
      ∑ x : (Fin n → Bool), f x * walsh S x) ^ 2) =
      ((1 : ℝ) / (2 : ℝ) ^ n) * ∑ x : (Fin n → Bool), f x ^ 2 := by
  classical
  let c : ℝ := 2 ^ n
  let F (S : Finset (Fin n)) := ∑ x : (Fin n → Bool), f x * walsh S x
  have hraw : (∑ S : Finset (Fin n), F S ^ 2) = c * ∑ x : (Fin n → Bool), f x ^ 2 := calc
    _ = ∑ S : Finset (Fin n), ∑ x : (Fin n → Bool), ∑ y : (Fin n → Bool),
        (f x * f y) * (walsh S x * walsh S y) := by
      apply Finset.sum_congr rfl
      intro S _
      rw [pow_two]
      simp only [F, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun y _ => by ring)
    _ = ∑ x : (Fin n → Bool), ∑ y : (Fin n → Bool), ∑ S : Finset (Fin n),
        (f x * f y) * (walsh S x * walsh S y) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ = ∑ x : (Fin n → Bool), ∑ y : (Fin n → Bool), if y = x then c * f x ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.mul_sum, walshOrthogonal]
      by_cases h : y = x
      · subst y
        simp only [ite_true, c]
        ring
      · simp only [ite_eq_right h, mul_zero]
    _ = _ := by simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  change (∑ S : Finset (Fin n), ((1 / c) * F S) ^ 2) = (1 / c) * _
  simp only [mul_pow, ← Finset.mul_sum, hraw]
  have hc : c ≠ 0 := by dsimp [c]; positivity
  field_simp [hc] <;> ring

theorem target_lemma : lemma_boolean_walsh_parseval_spec := by
  intro n f
  exact walshParseval n f

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
