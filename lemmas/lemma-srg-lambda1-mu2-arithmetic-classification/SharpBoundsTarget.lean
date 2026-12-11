import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Berlekamp–van Lint–Seidel Arithmetic Classification of srg(n, k, 1, 2) Parameters (k ∈ {2, 4, 14, 22, 112, 994}) (`lemma-srg-lambda1-mu2-arithmetic-classification`): In an srg(n, k, 1, 2), double-counting distance-2 edges gives k(k − 2) = 2(n − k − 1) so n = (k² + 2)/2, and eigenvalue multiplicity integrality with Δ = (1 − 2)² + 4(k − 2) = 4k − 7 = s² forces s | 63, restricting (k, n) to ONLY 6 cases: (2,3), (4,9), (14,99), (22,243), (112,6273), (994,494019)!! -/
def lemma_srg_lambda1_mu2_arithmetic_classification_spec : Prop :=
  ∀ (n k m₁ m₂ : ℕ),
    2 ≤ k → k * (k - 2) = 2 * (n - k - 1) →
    m₁ + m₂ + 1 = n →
    ((k : ℝ) + (m₁ : ℝ) * ((-1 + Real.sqrt (4 * (k : ℝ) - 7)) / 2) +
               (m₂ : ℝ) * ((-1 - Real.sqrt (4 * (k : ℝ) - 7)) / 2) = 0) →
    n = 3 ∨ n = 9 ∨ n = 99 ∨ n = 243 ∨ n = 6273 ∨ n = 494019

set_option maxHeartbeats 800000 in
theorem target_lemma : lemma_srg_lambda1_mu2_arithmetic_classification_spec := by
  intro n k a b hk hcount hn htrace
  by_cases hk2 : k = 2
  · subst k
    norm_num at hcount htrace
    have : n ≤ 3 := by omega
    have : 2 ≤ b := by exact_mod_cast (show (2:ℝ) ≤ b by linarith)
    exact Or.inl (by omega)
  have hkn : k+1 ≤ n := by
    by_contra h
    have hz : n-k-1=0 := by omega
    rw [hz, Nat.mul_zero, Nat.mul_eq_zero] at hcount
    omega
  have hkn' : k ≤ n := by omega
  have he : (k:ℤ)^2 + 2 = 2*n := by
    have hc := congrArg (fun t : ℕ => (t:ℤ)) hcount
    simp only [Nat.cast_mul, Nat.cast_sub (show 2 ≤ k by omega),
      Nat.cast_sub (show 1 ≤ n-k by omega), Nat.cast_sub hkn', Nat.cast_one, Nat.cast_ofNat] at hc
    nlinarith
  have hn' : (a:ℤ)+b+1=n := by exact_mod_cast hn
  by_cases hab : a = b
  · subst b
    have h : (k:ℝ) = a := by linarith [htrace]
    have h' : k = a := by exact_mod_cast h
    subst a
    have hk4 : (k:ℤ) = 4 := by
      have hh : (k:ℤ)*((k:ℤ)-4)=0 := by nlinarith
      rcases mul_eq_zero.mp hh with h | h <;> omega
    exact Or.inr (Or.inl (by omega))
  let d := 4*k-7
  have hd : (d:ℝ) = 4*(k:ℝ)-7 := by
    dsimp [d]; rw [Nat.cast_sub (by omega)] ; push_cast; rfl
  rw [←hd] at htrace
  have hs : IsSquare d := by
    by_contra h
    apply (irrational_sqrt_natCast_iff.mpr h)
    refine ⟨((a:ℚ)+b-2*k)/(a-b), ?_⟩
    have hnz : (a:ℝ)-(b:ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab)
    push_cast
    field_simp
    nlinarith [htrace]
  obtain ⟨r,hr⟩ := hs
  have hroot : Real.sqrt (d:ℝ) = r := by
    rw [hr, Nat.cast_mul, ← sq, Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [hroot] at htrace
  have ht : (a:ℤ)+b-2*k=((a:ℤ)-b)*r := by
    exact_mod_cast (show (a:ℝ)+b-2*k=((a:ℝ)-b)*r by linarith [htrace])
  have hsq : (r:ℤ)^2=4*k-7 := by
    have h := congrArg (fun t : ℕ => (t:ℤ)) hr
    dsimp [d] at h
    push_cast [Nat.cast_sub (show 7 ≤ 4*k by omega)] at h
    nlinarith
  have hprod : (k:ℤ)*(k-4)=2*((a:ℤ)-b)*r := by nlinarith
  have hdiv : (r:ℤ) ∣ 63 := by
    refine ⟨(r:ℤ)^3-2*r-32*((a:ℤ)-b), ?_⟩
    calc
      (63:ℤ) = (4*(k:ℤ))*(4*k-16)+63-32*((a:ℤ)-b)*r := by nlinarith [hprod]
      _ = ((r:ℤ)^2+7)*(r^2-9)+63-32*((a:ℤ)-b)*r := by
        rw [show (r:ℤ)^2+7=4*k by linarith, show (r:ℤ)^2-9=4*k-16 by linarith]
      _ = _ := by ring
  have hdvd : r ∣ 63 := by exact_mod_cast hdiv
  have hmem := Nat.mem_divisors.mpr ⟨hdvd, by decide⟩
  have hds : (63:ℕ).divisors = {1,3,7,9,21,63} := by decide
  rw [hds] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h|h|h|h|h|h <;> subst r <;> norm_num at hsq
  · have hv : k = 2 := by omega
    rw [hv] at he
    norm_num at he
    omega
  · have hv : k = 4 := by omega
    rw [hv] at he
    norm_num at he
    omega
  · have hv : k = 14 := by omega
    rw [hv] at he
    norm_num at he
    omega
  · have hv : k = 22 := by omega
    rw [hv] at he
    norm_num at he
    omega
  · have hv : k = 112 := by omega
    rw [hv] at he
    norm_num at he
    omega
  · have hv : k = 994 := by omega
    rw [hv] at he
    norm_num at he
    omega


end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
