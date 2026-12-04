import BrunTitchmarsh.SharpAnalyticTail
import TwinJacobsthal.Pass173BandSum

namespace TwinJacobsthal.Pass173
open scoped BigOperators
noncomputable section

private theorem div_eq_of_prime_band {N u p : ℕ} (hu : 0 < u) (hp : 0 < p) :
    N/p = u ↔ N/(u+1) < p ∧ p ≤ N/u := by
  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < u+1),Nat.le_div_iff_mul_le hu]
  rw [Nat.mul_comm p (u+1),Nat.mul_comm p u]
  constructor
  · intro h
    exact ⟨(Nat.div_lt_iff_lt_mul hp).mp (by omega),
      (Nat.le_div_iff_mul_le hp).mp (by omega)⟩
  · rintro ⟨h₁,h₂⟩
    exact Nat.div_eq_of_lt_le h₂ h₁

private theorem log_le_ten {u : ℝ} (h₀ : 0 < u) (h₁ : u ≤ 2^14) : Real.log u ≤ 10 := by
  have h := Real.log_le_log h₀ h₁
  rw [Real.log_pow] at h
  norm_num at h
  linarith only [h,Real.log_two_lt_d9]

/-- The sharp analytic Brun–Titchmarsh tail bounds the weighted mass in
each quotient band. The cutoff 800 allows the lower rungs to be used
after dividing the root cutoff by up to 49. -/
theorem bandMass_le {N u : ℕ} (hN : 800 ≤ Real.log (N:ℝ)) (hN₀ : 0 < N)
    (hu : 0 < u) (hu' : u < 16384) :
    bandMass N u ≤ ((203/100:ℝ)*N)/((u:ℝ)*(u+1)) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN₀
  have hu₀ : (0:ℝ) < u := by exact_mod_cast hu
  have hu₁ : (0:ℝ) < (u:ℝ)+1 := by positivity
  let x : ℝ := (N:ℝ)/((u:ℝ)+1)
  let y : ℝ := (N:ℝ)/((u:ℝ)*(u+1))
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 < y := by dsimp [y]; positivity
  have hxy : x+y=(N:ℝ)/u := by
    dsimp [x,y]
    field_simp [hu₀.ne',hu₁.ne']
    <;> ring
  have hlogU := log_le_ten hu₀ (by exact_mod_cast (show u ≤ 2^14 by omega))
  have hlogU' := log_le_ten hu₁ (by exact_mod_cast (show u+1 ≤ 2^14 by omega))
  have hlx : 790 ≤ Real.log (x+y) := by
    rw [hxy,Real.log_div hn.ne' hu₀.ne']
    linarith only [hN,hlogU]
  have hly : Real.log y = Real.log (x+y)-Real.log ((u:ℝ)+1) := by
    dsimp [y]
    rw [hxy,Real.log_div hn.ne' (mul_pos hu₀ hu₁).ne',
      Real.log_mul hu₀.ne' hu₁.ne', Real.log_div hn.ne' hu₀.ne']
    ring
  have hyl : 780 ≤ Real.log y := by linarith only [hly,hlx,hlogU']
  have hybig : 800000000 ≤ y := by
    have he := (Real.le_log_iff_exp_le hy).mp hyl
    have h := Real.sum_le_exp_of_nonneg (x:=(780:ℝ)) (by norm_num) 5
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith only [h,he]
  have hden : 0 < Real.log y + 131/100 := by linarith only [hyl]
  have hfactor : 2*Real.log (x+y)/(Real.log y+131/100) ≤ (203/100:ℝ) := by
    apply (div_le_iff₀ hden).mpr
    linarith only [hly,hlx,hlogU']
  have hP : (N+1).primesBelow.filter (fun p => N/p=u) = BrunTitchmarsh.primeInterval x y := by
    ext p
    rw [Finset.mem_filter,Nat.mem_primesBelow,BrunTitchmarsh.mem_primeInterval]
    constructor
    · rintro ⟨⟨_,hp⟩,h⟩
      obtain ⟨h₀,h₁⟩ := (div_eq_of_prime_band hu hp.pos).mp h
      refine ⟨hp,?_,?_⟩
      · apply (div_lt_iff₀ hu₁).mpr
        rw [← Nat.cast_add_one]
        exact_mod_cast (Nat.div_lt_iff_lt_mul (by omega : 0<u+1)).mp h₀
      · rw [hxy]
        apply (le_div_iff₀ hu₀).mpr
        exact_mod_cast (Nat.le_div_iff_mul_le hu).mp h₁
    · rintro ⟨hp,h₀,h₁⟩
      rw [hxy] at h₁
      have hmul := (le_div_iff₀ hu₀).mp h₁
      have hnat₁ : p ≤ N/u := (Nat.le_div_iff_mul_le hu).mpr (by exact_mod_cast hmul)
      have hnat₀ : N/(u+1) < p := by
        apply (Nat.div_lt_iff_lt_mul (by omega : 0<u+1)).mpr
        have h := (div_lt_iff₀ hu₁).mp h₀
        rw [← Nat.cast_add_one] at h
        exact_mod_cast h
      exact ⟨⟨by have := hnat₁.trans (Nat.div_le_self N u); omega,hp⟩,
        (div_eq_of_prime_band hu hp.pos).mpr ⟨hnat₀,hnat₁⟩⟩
  rw [bandMass,hP]
  have hm := Finset.sum_le_sum (s:=BrunTitchmarsh.primeInterval x y)
    (g:=fun _ => Real.log (x+y)) (fun (p:ℕ) hp =>
      Real.log_le_log (by exact_mod_cast (BrunTitchmarsh.mem_primeInterval.mp hp).1.pos)
        (BrunTitchmarsh.mem_primeInterval.mp hp).2.2)
  simp only [Finset.sum_const,nsmul_eq_mul,
    BrunTitchmarsh.primeInterval_card_eq_primeCounting_sub hx hy.le] at hm
  change (∑ p ∈ BrunTitchmarsh.primeInterval x y, Real.log (p:ℝ)) ≤
    BrunTitchmarsh.intervalPrimeCount x y*Real.log (x+y) at hm
  have hbound := BrunTitchmarsh.primeCounting_sharp_analytic_tail (x:=x) hybig
  refine hm.trans ((mul_le_mul_of_nonneg_right hbound.le (by linarith : 0 ≤ Real.log (x+y))).trans ?_)
  calc
    _ = (2*Real.log (x+y)/(Real.log y+131/100))*y := by ring
    _ ≤ (203/100:ℝ)*y := mul_le_mul_of_nonneg_right hfactor hy.le
    _ = _ := by dsimp [y]; ring

end
end TwinJacobsthal.Pass173
