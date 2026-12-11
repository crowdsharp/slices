import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Elementary divisor count bound: `(Nat.divisors n).card ≤ C * √n` for all `n ≥ 1` (`C = 2`, sharp `√3`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    ((Nat.divisors n).card : ℝ) ≤ C * Real.sqrt (n : ℝ)

end SharpBounds

namespace SharpBounds

private noncomputable def primeWeight (p : ℕ) : ℝ :=
  if p = 2 then 9/4 else if p = 3 then 4/3 else 1

private theorem one_le_weight (p : ℕ) : 1 ≤ primeWeight p := by
  unfold primeWeight
  split <;> (try split) <;> norm_num

private theorem primePowerSquare (p a : ℕ) (hp : p.Prime) :
    ((a:ℝ)+1)^2 ≤ primeWeight p*(p:ℝ)^a := by
  have hp₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hquad : ∀ b : ℕ, b = 1 ∨ b = 2 →
      ((b:ℝ)+1)^2 ≤ primeWeight p*(p:ℝ)^b := by
    intro b hb
    have hp4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
    rcases eq_or_ne p 2 with rfl | h₂
    · rcases hb with rfl | rfl <;> norm_num [primeWeight]
    rcases eq_or_ne p 3 with rfl | h₃
    · rcases hb with rfl | rfl <;> norm_num [primeWeight]
    have hpNat := hp.two_le
    have hp₅ : (5:ℝ) ≤ p := by exact_mod_cast (show 5 ≤ p by omega)
    have hm := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5) hp₅ b
    rcases hb with rfl | rfl <;>
      norm_num [primeWeight,h₂,h₃] at hm ⊢ <;> linarith only [hm]
  rcases (show a = 0 ∨ a = 1 ∨ 2 ≤ a by omega) with rfl | rfl | ha
  · simpa using one_le_weight p
  · exact hquad 1 (Or.inl rfl)
  · induction a,ha using Nat.le_induction with
    | base => exact hquad 2 (Or.inr rfl)
    | succ a ha ih =>
      have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
      have hs := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg a)).mpr ha'
      rw [Nat.cast_succ,pow_succ]
      calc
        _ ≤ 2*((a:ℝ)+1)^2 := by nlinarith only [hs]
        _ ≤ (p:ℝ)*((a:ℝ)+1)^2 := mul_le_mul_of_nonneg_right hp₂ (sq_nonneg _)
        _ ≤ (p:ℝ)*(primeWeight p*(p:ℝ)^a) := mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)
        _ = _ := by ring

private theorem prodWeights (s : Finset ℕ) : (∏ p ∈ s, primeWeight p) ≤ 3 := by
  let t : Finset ℕ := {2,3}
  have hprod : (∏ p ∈ t, primeWeight p) = ∏ p ∈ t ∪ s, primeWeight p := by
    apply Finset.prod_subset Finset.subset_union_left
    intro p _ hp
    have hd : p ≠ 2 ∧ p ≠ 3 := by
      simpa only [t, Finset.mem_insert,Finset.mem_singleton,not_or] using hp
    simp [primeWeight,hd.1,hd.2]
  calc
    _ ≤ ∏ p ∈ t ∪ s, primeWeight p :=
      Finset.prod_le_prod_of_subset_of_one_le₀ Finset.subset_union_right
        (fun p _ => zero_le_one.trans (one_le_weight p)) (fun p _ _ => one_le_weight p)
    _ = 3 := by rw [← hprod]; norm_num [t,primeWeight,Finset.prod_insert]

theorem target_bound : target_pred (866025403784438647/500000000000000000) := by
  refine ⟨by norm_num,?_⟩
  intro n hn
  have hn' : n ≠ 0 := by omega
  have hfactor : (∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p) = (n:ℝ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn').symm
  have hp : ((n.divisors.card:ℝ)^2) ≤ 3*(n:ℝ) := by
    rw [Nat.card_divisors hn', Nat.cast_prod, ← Finset.prod_pow]
    push_cast
    calc
      _ ≤ ∏ p ∈ n.primeFactors, primeWeight p * (p:ℝ)^(n.factorization p) :=
        Finset.prod_le_prod₀ (fun p _ => sq_nonneg _) (fun p hp => primePowerSquare p _
          (Nat.prime_of_mem_primeFactors hp))
      _ = (∏ p ∈ n.primeFactors, primeWeight p) * n := by
        rw [Finset.prod_mul_distrib,hfactor]
      _ ≤ _ := mul_le_mul_of_nonneg_right (prodWeights _) (Nat.cast_nonneg _)
  apply (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact hp.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

end SharpBounds

#print axioms SharpBounds.target_bound
