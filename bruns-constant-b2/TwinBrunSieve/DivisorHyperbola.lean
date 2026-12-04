import TwinBrunSieve.FiveRoughSummatory
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Data.Nat.Sqrt

/-! Exact finite identities for the divisor remainder. No asymptotic estimate
or constant enclosure is used in this module. -/
namespace TwinBrunSieve
open scoped BigOperators
open Finset

/-- A natural-cutoff version, usable by rational certificate reduction. -/
def divisorWeightedPartial (N : ℕ) : ℚ :=
  ∑ n ∈ Icc 1 N, (n.divisors.card : ℚ) / (n : ℚ)

theorem weightedDivisorSum_eq_partial (x : ℝ) :
    weightedDivisorSum x = divisorWeightedPartial ⌊x⌋₊ := rfl

theorem weightedDivisorSum_on_cell {x : ℝ} {N : ℕ}
    (hlo : (N : ℝ) ≤ x) (hhi : x < (N : ℝ)+1) :
    weightedDivisorSum x = divisorWeightedPartial N := by
  rw [weightedDivisorSum_eq_partial,
    (Nat.floor_eq_iff ((Nat.cast_nonneg N).trans hlo)).mpr ⟨hlo,hhi⟩]

theorem harmonic_eq_sum_Icc (N : ℕ) :
    harmonic N = ∑ n ∈ Icc 1 N, (n : ℚ)⁻¹ := by
  induction N with
  | zero => simp [harmonic]
  | succ N ih => rw [harmonic_succ, sum_Icc_succ_top (by omega), ih]

/-- Full positive hyperbola before the square-root truncation. -/
theorem divisorWeightedPartial_harmonic (N : ℕ) :
    divisorWeightedPartial N = ∑ n ∈ Icc 1 N, (n : ℚ)⁻¹ * harmonic (N/n) := by
  have he : divisorWeightedPartial N = ∑ n ∈ Icc 1 N, divisorOverN n := by
    simp only [divisorWeightedPartial, divisorOverN_apply]
  rw [he, divisorOverN_factorization, arithmetic_convolution_sum]
  apply sum_congr rfl
  intro n hn
  have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
  rw [harmonic_eq_sum_Icc]
  simp only [divideByN_apply, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.zeta_apply, if_neg hn0, Nat.cast_one, one_div]
  congr 1
  apply sum_congr rfl
  intro m hm
  have hm0 : m ≠ 0 := by have := (mem_Icc.mp hm).1; omega
  simp [hm0]

/-- Positive integer lattice points below the product cutoff, with the first
coordinate truncated at M. -/
def divisorHyperbolaSlice (N M : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 M) ×ˢ (Icc 1 N)).filter (fun a => a.1*a.2 ≤ N)

theorem mem_divisorHyperbolaSlice {N M a b : ℕ} :
    (a,b) ∈ divisorHyperbolaSlice N M ↔
      1 ≤ a ∧ a ≤ M ∧ 1 ≤ b ∧ a*b ≤ N := by
  simp only [divisorHyperbolaSlice, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨ha,hM⟩,⟨hb,_⟩⟩,hp⟩
    exact ⟨ha,hM,hb,hp⟩
  · rintro ⟨ha,hM,hb,hp⟩
    refine ⟨⟨⟨ha,hM⟩,⟨hb,?_⟩⟩,hp⟩
    nlinarith

theorem divisorHyperbolaSlice_sum (N M : ℕ) :
    (∑ a ∈ divisorHyperbolaSlice N M, (a.1 : ℚ)⁻¹*(a.2 : ℚ)⁻¹) =
      ∑ n ∈ Icc 1 M, (n : ℚ)⁻¹*harmonic (N/n) := by
  simp only [harmonic_eq_sum_Icc, mul_sum]
  rw [sum_sigma']
  apply sum_bij (fun a _ => (⟨a.1,a.2⟩ : Σ _ : ℕ, ℕ))
  · rintro ⟨a,b⟩ hab
    rcases mem_divisorHyperbolaSlice.mp hab with ⟨ha,hM,hb,hp⟩
    apply mem_sigma.mpr
    exact ⟨mem_Icc.mpr ⟨ha,hM⟩,
      mem_Icc.mpr ⟨hb,(Nat.le_div_iff_mul_le (by omega : 0<a)).mpr (by simpa [mul_comm] using hp)⟩⟩
  · rintro ⟨a,b⟩ ha ⟨c,d⟩ hc he
    have h1 := congrArg Sigma.fst he
    have h2 := congrArg (fun t : Σ _ : ℕ, ℕ => t.2) he
    simp only at h1 h2
    exact Prod.ext h1 h2
  · rintro ⟨a,b⟩ hab
    rcases mem_sigma.mp hab with ⟨ha,hb⟩
    dsimp only at ha hb
    rcases mem_Icc.mp ha with ⟨ha,hM⟩
    rcases mem_Icc.mp hb with ⟨hb,hdiv⟩
    refine ⟨(a,b),mem_divisorHyperbolaSlice.mpr ⟨ha,hM,hb,?_⟩,rfl⟩
    have h := (Nat.le_div_iff_mul_le (by omega : 0<a)).mp hdiv
    simpa [mul_comm] using h
  · intro a ha
    rfl

theorem divisorHyperbolaSlice_swap_sum (N M : ℕ) :
    (∑ a ∈ (divisorHyperbolaSlice N M).image Prod.swap,
      (a.1 : ℚ)⁻¹*(a.2 : ℚ)⁻¹) =
    ∑ a ∈ divisorHyperbolaSlice N M, (a.1 : ℚ)⁻¹*(a.2 : ℚ)⁻¹ := by
  rw [sum_image (fun _ _ _ _ h => Prod.swap_injective h)]
  apply sum_congr rfl
  intro a ha
  exact mul_comm _ _

/-- The two short arms cover the whole hyperbola. -/
theorem divisorHyperbolaSlice_union {N M : ℕ}
    (hlo : M*M ≤ N) (hhi : N < (M+1)*(M+1)) :
    divisorHyperbolaSlice N M ∪ (divisorHyperbolaSlice N M).image Prod.swap =
      divisorHyperbolaSlice N N := by
  have hMN : M ≤ N := by nlinarith
  ext ⟨a,b⟩
  have hs : (a,b) ∈ (divisorHyperbolaSlice N M).image Prod.swap ↔
      (b,a) ∈ divisorHyperbolaSlice N M := by simp
  rw [mem_union,hs]
  simp only [mem_divisorHyperbolaSlice]
  constructor
  · rintro (⟨ha,hM,hb,hp⟩ | ⟨hb,hM,ha,hp⟩)
    · exact ⟨ha,hM.trans hMN,hb,hp⟩
    · exact ⟨ha,by nlinarith,hb,by simpa [mul_comm] using hp⟩
  · rintro ⟨ha,hN,hb,hp⟩
    by_cases hM : a ≤ M
    · exact Or.inl ⟨ha,hM,hb,hp⟩
    · right
      refine ⟨hb,?_,ha,by simpa [mul_comm] using hp⟩
      by_contra hM'
      have h1 : M+1 ≤ a := by omega
      have h2 : M+1 ≤ b := by omega
      have := Nat.mul_le_mul h1 h2
      omega

/-- The overlap of the arms is precisely the square. -/
theorem divisorHyperbolaSlice_inter {N M : ℕ} (hlo : M*M ≤ N) :
    divisorHyperbolaSlice N M ∩ (divisorHyperbolaSlice N M).image Prod.swap =
      (Icc 1 M) ×ˢ (Icc 1 M) := by
  ext ⟨a,b⟩
  have hs : (a,b) ∈ (divisorHyperbolaSlice N M).image Prod.swap ↔
      (b,a) ∈ divisorHyperbolaSlice N M := by simp
  rw [mem_inter,hs]
  simp only [mem_divisorHyperbolaSlice, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨ha,hM,hb,_⟩,⟨_,hM',_,_⟩⟩
    exact ⟨⟨ha,hM⟩,⟨hb,hM'⟩⟩
  · rintro ⟨⟨ha,hM⟩,⟨hb,hM'⟩⟩
    have hp := (Nat.mul_le_mul hM hM').trans hlo
    exact ⟨⟨ha,hM,hb,hp⟩,⟨hb,hM',ha,by simpa [mul_comm] using hp⟩⟩

/-- Exact weighted Dirichlet hyperbola formula at any valid split M. -/
theorem divisorWeightedPartial_hyperbola {N M : ℕ}
    (hlo : M*M ≤ N) (hhi : N < (M+1)*(M+1)) :
    divisorWeightedPartial N =
      2*(∑ n ∈ Icc 1 M, (n : ℚ)⁻¹*harmonic (N/n)) - (harmonic M)^2 := by
  have h := sum_union_inter (s₁:=divisorHyperbolaSlice N M)
    (s₂:=(divisorHyperbolaSlice N M).image Prod.swap)
    (f:=fun a => (a.1 : ℚ)⁻¹*(a.2 : ℚ)⁻¹)
  rw [divisorHyperbolaSlice_union hlo hhi, divisorHyperbolaSlice_inter hlo,
    divisorHyperbolaSlice_swap_sum, divisorHyperbolaSlice_sum,
    divisorHyperbolaSlice_sum, ← divisorWeightedPartial_harmonic] at h
  have hs : (∑ a ∈ (Icc 1 M) ×ˢ (Icc 1 M),
      (a.1 : ℚ)⁻¹*(a.2 : ℚ)⁻¹) = (harmonic M)^2 := by
    rw [sum_product]
    simp only [← mul_sum, ← harmonic_eq_sum_Icc, ← sum_mul]
    ring
  rw [hs] at h
  linarith

end TwinBrunSieve
