import Subcubic.SelbergDivisorSums

/-! Finite Möbius cancellation on the divisor-closed odd squarefree support. -/
namespace Subcubic
open scoped BigOperators

theorem selberg_moebius_divisor_sum (N : ℕ) :
    (∑ d ∈ N.divisors, (ArithmeticFunction.moebius d:ℝ)) = if N=1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f N)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R:=ℝ))
  simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply] using h

theorem selberg_moebius_sq {N : ℕ} (hN : Squarefree N) :
    (ArithmeticFunction.moebius N:ℝ)^2 = 1 := by
  exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hN

theorem selberg_moebius_mul_of_squarefree {a b : ℕ} (h : Squarefree (a*b)) :
    (ArithmeticFunction.moebius (a*b):ℝ) =
      (ArithmeticFunction.moebius a:ℝ)*(ArithmeticFunction.moebius b:ℝ) := by
  exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    (Nat.squarefree_mul_iff.mp h).1

theorem selberg_divisors_multiple_sum {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (hmN : m ∣ N) (f : ℕ → ℝ) :
    (∑ d ∈ N.divisors.filter (fun d => m ∣ d), f d) =
      ∑ r ∈ (N/m).divisors, f (m*r) := by
  symm
  apply Finset.sum_bij (fun r _ => m*r)
  · intro r hr
    have hrd := Nat.dvd_of_mem_divisors hr
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(Nat.dvd_div_iff_mul_dvd hmN).mp hrd,hN.ne'⟩,dvd_mul_right m r⟩
  · intro a _ b _ he
    exact Nat.eq_of_mul_eq_mul_left hm he
  · intro d hd
    obtain ⟨hd,hmd⟩ := Finset.mem_filter.mp hd
    have he := Nat.mul_div_cancel' hmd
    refine ⟨d/m,Nat.mem_divisors.mpr ⟨?_,?_⟩,he⟩
    · apply (Nat.dvd_div_iff_mul_dvd hmN).mpr
      rw [he]
      exact Nat.dvd_of_mem_divisors hd
    · exact (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hmN) hN).ne'
  · intro r hr
    rfl

theorem selberg_moebius_multiple_divisor_sum {N m : ℕ} (hN : Squarefree N)
    (hm : 0 < m) :
    (∑ d ∈ N.divisors.filter (fun d => m ∣ d), (ArithmeticFunction.moebius d:ℝ)) =
      if N=m then (ArithmeticFunction.moebius m:ℝ) else 0 := by
  by_cases hdiv : m ∣ N
  · rw [selberg_divisors_multiple_sum (Nat.pos_of_ne_zero hN.ne_zero) hm hdiv]
    have he : ∀ r ∈ (N/m).divisors,
        (ArithmeticFunction.moebius (m*r):ℝ) =
          (ArithmeticFunction.moebius m:ℝ)*(ArithmeticFunction.moebius r:ℝ) := by
      intro r hr
      exact selberg_moebius_mul_of_squarefree (hN.squarefree_of_dvd
        ((Nat.dvd_div_iff_mul_dvd hdiv).mp (Nat.dvd_of_mem_divisors hr)))
    simp_rw [Finset.sum_congr rfl he, ← Finset.mul_sum, selberg_moebius_divisor_sum]
    have heq : N/m=1 ↔ N=m := by
      constructor
      · intro h
        have hh := Nat.mul_div_cancel' hdiv
        simpa [h] using hh.symm
      · intro h
        subst N
        exact Nat.div_self hm
    by_cases hNm : N=m
    · rw [if_pos (heq.mpr hNm),if_pos hNm,mul_one]
    · rw [if_neg (fun h => hNm (heq.mp h)),if_neg hNm,mul_zero]
  · have hempty : N.divisors.filter (fun d => m ∣ d) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro d hd hmd
      exact hdiv (hmd.trans (Nat.dvd_of_mem_divisors hd))
    have hne : N ≠ m := fun he => hdiv (he ▸ dvd_rfl)
    simp [hempty,hne]

noncomputable def oddSelbergUpperSum (W : ℝ) (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ (oddRadicals W).filter (fun d => m ∣ d), f d

theorem oddSelberg_upper_moebius_inversion {W : ℝ} (hW : 0 ≤ W)
    (f : ℕ → ℝ) {m : ℕ} (hm : m ∈ oddRadicals W) :
    (∑ d ∈ (oddRadicals W).filter (fun d => m ∣ d),
      (ArithmeticFunction.moebius d:ℝ)*oddSelbergUpperSum W f d) =
        (ArithmeticFunction.moebius m:ℝ)*f m := by
  have hm0 := ((mem_oddRadicals hW).mp hm).1
  have hswap := oddRadicals_sum_multiples hW
    (fun d N => if m ∣ d then (ArithmeticFunction.moebius d:ℝ)*f N else 0)
  have hleft : (∑ d ∈ (oddRadicals W).filter (fun d => m ∣ d),
      (ArithmeticFunction.moebius d:ℝ)*oddSelbergUpperSum W f d) =
      ∑ d ∈ oddRadicals W, ∑ N ∈ (oddRadicals W).filter (fun N => d ∣ N),
        if m ∣ d then (ArithmeticFunction.moebius d:ℝ)*f N else 0 := by
    simp only [Finset.sum_filter, oddSelbergUpperSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases hmd : m ∣ d <;> simp [hmd]
  rw [hleft,hswap]
  calc
    (∑ N ∈ oddRadicals W, ∑ d ∈ N.divisors,
      if m ∣ d then (ArithmeticFunction.moebius d:ℝ)*f N else 0) =
        ∑ N ∈ oddRadicals W, if N=m then (ArithmeticFunction.moebius m:ℝ)*f N else 0 := by
      apply Finset.sum_congr rfl
      intro N hN
      rw [← Finset.sum_filter, ← Finset.sum_mul,
        selberg_moebius_multiple_divisor_sum ((mem_oddRadicals hW).mp hN).2.2.2 hm0]
      split_ifs <;> simp
    _ = _ := by simp [hm]

end Subcubic
