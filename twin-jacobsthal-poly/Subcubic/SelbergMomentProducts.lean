import Subcubic.SelbergSummedMajorant
import Subcubic.EulerPrimeTailBounds

/-! Finite Euler expansion for the two moments. Every squarefree input maps
injectively to its set of prime factors in a finite powerset. -/
namespace Subcubic
open scoped BigOperators

noncomputable def oddSelbergPrimeSupport (W : ℝ) : Finset ℕ :=
  (oddRadicals W).biUnion Nat.primeFactors

theorem oddSelbergPrimeSupport_prime_odd {W : ℝ} (hW : 0 ≤ W) {p : ℕ}
    (hp : p ∈ oddSelbergPrimeSupport W) : p.Prime ∧ Odd p := by
  obtain ⟨n,hn,hpn⟩ := Finset.mem_biUnion.mp hp
  have h := (mem_oddRadicals hW).mp hn
  exact ⟨Nat.prime_of_mem_primeFactors hpn,
    h.2.2.1.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpn)⟩

theorem oddRadicals_primeFactors_injOn {W : ℝ} (hW : 0 ≤ W) :
    Set.InjOn Nat.primeFactors (↑(oddRadicals W) : Set ℕ) := by
  intro a ha b hb he
  have ha' := ((mem_oddRadicals hW).mp ha).2.2.2
  have hb' := ((mem_oddRadicals hW).mp hb).2.2.2
  rw [← Nat.prod_primeFactors_of_squarefree ha',
    ← Nat.prod_primeFactors_of_squarefree hb', he]

theorem oddSelbergMoment_le_primeProduct {W : ℝ} (hW : 0 ≤ W)
    {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative) (hf0 : ∀ n, 0 ≤ f n) :
    (∑ a ∈ oddRadicals W, f a) ≤
      ∏ p ∈ oddSelbergPrimeSupport W, (1+f p) := by
  classical
  rw [Finset.prod_one_add]
  calc
    (∑ a ∈ oddRadicals W, f a) =
        ∑ t ∈ (oddRadicals W).image Nat.primeFactors, ∏ p ∈ t, f p := by
      rw [Finset.sum_image (oddRadicals_primeFactors_injOn hW)]
      apply Finset.sum_congr rfl
      intro a ha
      have hs := ((mem_oddRadicals hW).mp ha).2.2.2
      have h := hf.map_prod_of_prime a.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
      rwa [Nat.prod_primeFactors_of_squarefree hs] at h
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro t ht
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
        exact Finset.mem_powerset.mpr (fun p hp => Finset.mem_biUnion.mpr ⟨a,ha,hp⟩)
      · intro t _ _
        exact Finset.prod_nonneg (fun p _ => hf0 p)

theorem selbergFirstMoment_odd_prime {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    selbergFirstMomentArithmetic p = eulerPrimeOneTerm p := by
  change selbergPsi p/(p:ℝ) = _
  rw [selbergPsi_odd_prime hp ho]
  unfold eulerPrimeOneTerm
  rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  simp only [div_div]
  congr 1
  ring

theorem selbergSqrtMoment_odd_prime {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    selbergSqrtMomentArithmetic p = eulerPrimeSqrtTerm p := by
  change selbergPsi p/Real.sqrt (p:ℝ) = _
  rw [selbergPsi_odd_prime hp ho]
  unfold eulerPrimeSqrtTerm
  rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  simp only [div_div]

theorem selbergFirstMoment_le_primeProduct {W : ℝ} (hW : 0 ≤ W) :
    (∑ a ∈ oddRadicals W, selbergPsi a/(a:ℝ)) ≤
      ∏ p ∈ oddSelbergPrimeSupport W, (1+eulerPrimeOneTerm p) := by
  have h := oddSelbergMoment_le_primeProduct hW selbergFirstMoment_isMultiplicative
    (fun n => div_nonneg (selbergPsi_nonneg n) (Nat.cast_nonneg n))
  change (∑ a ∈ oddRadicals W, selbergPsi a/(a:ℝ)) ≤ _ at h
  convert h using 1
  apply Finset.prod_congr rfl
  intro p hp
  have hh := oddSelbergPrimeSupport_prime_odd hW hp
  rw [selbergFirstMoment_odd_prime hh.1 hh.2]

theorem selbergSqrtMoment_le_primeProduct {W : ℝ} (hW : 0 ≤ W) :
    (∑ a ∈ oddRadicals W, selbergPsi a/Real.sqrt (a:ℝ)) ≤
      ∏ p ∈ oddSelbergPrimeSupport W, (1+eulerPrimeSqrtTerm p) := by
  have h := oddSelbergMoment_le_primeProduct hW selbergSqrtMoment_isMultiplicative
    (fun n => div_nonneg (selbergPsi_nonneg n) (Real.sqrt_nonneg _))
  change (∑ a ∈ oddRadicals W, selbergPsi a/Real.sqrt (a:ℝ)) ≤ _ at h
  convert h using 1
  apply Finset.prod_congr rfl
  intro p hp
  have hh := oddSelbergPrimeSupport_prime_odd hW hp
  rw [selbergSqrtMoment_odd_prime hh.1 hh.2]

end Subcubic
