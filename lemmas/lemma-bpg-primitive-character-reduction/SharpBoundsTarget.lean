import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Bounded Prime Gaps Stepping-Stone Lemma — Reduction of Imprimitive Character Sums ψ(x, χ) to Primitive Conductors (`lemma-bpg-primitive-character-reduction`):
    Shows replacing an imprimitive Dirichlet character χ mod q by its inducing primitive character χ* alters ψ(x, χ) by at most O((log q)(log x)). -/
def primitive_character_reduction : Prop :=
  ∀ (x q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 2 ≤ x → 1 ≤ q →
    ‖(Finset.Icc 1 x).sum (fun n => if Nat.Coprime n q then 0 else (ArithmeticFunction.vonMangoldt n : ℂ))‖ ≤
      ((Nat.primeFactors q).card : ℝ) * Real.log (x : ℝ)

private theorem mangoldt_multiples_bound {p x : ℕ} (hp : p.Prime) (hx : 0 < x) :
    (∑ n ∈ (Finset.Icc 1 x).filter (fun n => p ∣ n), ArithmeticFunction.vonMangoldt n) ≤
      Real.log (x : ℝ) := by
  classical
  let S := (Finset.Icc 1 x).filter (fun n => p ∣ n)
  let T := Finset.Icc 1 (Nat.log p x)
  have hfilter : (∑ n ∈ S, ArithmeticFunction.vonMangoldt n) =
      ∑ n ∈ S.filter IsPrimePow, ArithmeticFunction.vonMangoldt n := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hne
    apply ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
    exact fun h => hne (Finset.mem_filter.mpr ⟨hn, h⟩)
  have himage : S.filter IsPrimePow ⊆ T.image (fun k => p ^ k) := by
    intro n hn
    obtain ⟨hnS, hnPow⟩ := Finset.mem_filter.mp hn
    obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hnPow
    obtain ⟨hnI, hdvd⟩ := Finset.mem_filter.mp hnS
    have he : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hdvd)
    subst q
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr
      ⟨by omega, Nat.le_log_of_pow_le hp.one_lt (Finset.mem_Icc.mp hnI).2⟩, rfl⟩
  change (∑ n ∈ S, ArithmeticFunction.vonMangoldt n) ≤ _
  rw [hfilter]
  calc
    _ ≤ ∑ n ∈ T.image (fun k => p ^ k), ArithmeticFunction.vonMangoldt n :=
      Finset.sum_le_sum_of_subset_of_nonneg himage (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = ∑ k ∈ T, Real.log (p : ℝ) := by
      rw [Finset.sum_image (fun _ _ _ _ h => Nat.pow_right_injective hp.one_lt h)]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      rw [ArithmeticFunction.vonMangoldt_apply_pow hk', ArithmeticFunction.vonMangoldt_apply_prime hp]
    _ = Real.log ((p ^ Nat.log p x : ℕ) : ℝ) := by
      simp [T, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.cast_pow, Real.log_pow]
    _ ≤ _ := by
      apply Real.log_le_log
      · exact_mod_cast pow_pos hp.pos (Nat.log p x)
      · exact_mod_cast Nat.pow_log_le_self p hx.ne'

theorem target_lemma : primitive_character_reduction := by
  classical
  intro x q _ _ hx hq
  let S := Finset.Icc 1 x
  let Λ := ArithmeticFunction.vonMangoldt
  have hreal : (∑ n ∈ S, if Nat.Coprime n q then 0 else (Λ n : ℂ)) =
      ((∑ n ∈ S, if Nat.Coprime n q then 0 else Λ n : ℝ) : ℂ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro n _
    split_ifs <;> simp
  have hn₀ : (0 : ℝ) ≤ ∑ n ∈ S, if Nat.Coprime n q then 0 else Λ n :=
    Finset.sum_nonneg fun n _ => by split_ifs <;> simp [Λ, ArithmeticFunction.vonMangoldt_nonneg]
  change ‖∑ n ∈ S, if Nat.Coprime n q then 0 else (Λ n : ℂ)‖ ≤ _
  rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn₀]
  calc
    _ ≤ ∑ n ∈ S, ∑ p ∈ q.primeFactors, if p ∣ n then Λ n else 0 := by
      apply Finset.sum_le_sum
      intro n _
      by_cases hc : Nat.Coprime n q
      · rw [if_pos hc]
        exact Finset.sum_nonneg fun p _ => by split_ifs <;> simp [Λ, ArithmeticFunction.vonMangoldt_nonneg]
      · obtain ⟨p, hp, hpn, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
        have hm : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpq, by omega⟩
        simpa only [if_neg hc, if_pos hpn] using
          (Finset.single_le_sum (f := fun d => if d ∣ n then Λ n else 0)
            (fun d _ => by split_ifs <;> simp [Λ, ArithmeticFunction.vonMangoldt_nonneg]) hm)
    _ = ∑ p ∈ q.primeFactors, ∑ n ∈ S.filter (fun n => p ∣ n), Λ n := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ ≤ ∑ _p ∈ q.primeFactors, Real.log (x : ℝ) :=
      Finset.sum_le_sum fun p hp => mangoldt_multiples_bound (Nat.prime_of_mem_primeFactors hp) (by omega)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

#print axioms target_lemma
end CrowdSharp.Lemmas
