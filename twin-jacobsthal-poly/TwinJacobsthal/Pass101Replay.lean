import TwinJacobsthal.ArithmeticTwists
import TwinJacobsthal.ContourConvolution
import TwinJacobsthal.ContourSummation
import TwinJacobsthal.FiniteHyperbola
import TwinJacobsthal.GoldbachSupportSplit
import TwinJacobsthal.Pass100VGlobal
import TwinJacobsthal.RadicalReduction
import TwinJacobsthal.SixWheelCount
import TwinJacobsthal.SixWheelHarmonic
import TwinJacobsthal.SixWheelHyperbola
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GeomSum
open scoped BigOperators Topology
open Filter Topology Set MeasureTheory ArithmeticFunction
namespace TwinJacobsthal.Pass101Replay
noncomputable section
set_option maxHeartbeats 4000000

def omegaRatio : ArithmeticFunction ℝ :=
  ⟨fun n => (2:ℝ)^(cardFactors n)/(n:ℝ),by simp⟩

theorem omegaRatio_apply (n : ℕ) : omegaRatio n=(2:ℝ)^(cardFactors n)/(n:ℝ) := rfl

theorem omegaRatio_multiplicative : omegaRatio.IsMultiplicative := by
  constructor
  · simp [omegaRatio_apply]
  · intro m n _
    by_cases hm : m=0
    · subst m; simp
    by_cases hn : n=0
    · subst n; simp
    simp only [omegaRatio_apply,cardFactors_mul hm hn,Nat.cast_mul,pow_add,div_mul_div_comm]

theorem omegaRatio_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    omegaRatio (p^e)=(2/(p:ℝ))^e := by
  simp [omegaRatio_apply,cardFactors_apply_prime_pow hp,div_pow]

theorem omegaRatio_factorization {n : ℕ} (hn : n≠0) :
    omegaRatio n=∏ p∈n.primeFactors,(2/(p:ℝ))^(n.factorization p) := by
  rw [IsMultiplicative.multiplicative_factorization _ omegaRatio_multiplicative hn]
  apply Finset.prod_congr rfl
  intro p hp
  exact omegaRatio_prime_pow (Nat.prime_of_mem_primeFactors hp) _

theorem divisorRatio_nonneg (n : ℕ) :
    0≤arithmeticTwist reciprocalWeight (sigma 0 : ArithmeticFunction ℝ) n := by
  simp only [arithmeticTwist_apply,reciprocalWeight,natCoe_apply,sigma_zero_apply]
  positivity

theorem divisorRatio_le_omegaRatio (n : ℕ) :
    arithmeticTwist reciprocalWeight (sigma 0 : ArithmeticFunction ℝ) n≤omegaRatio n := by
  by_cases hn : n=0
  · subst n; simp
  have ht := arithmeticTwist_multiplicative reciprocalWeight reciprocalWeight_one
    reciprocalWeight_mul ((isMultiplicative_sigma (k:=0)).natCast (R:=ℝ))
  rw [IsMultiplicative.multiplicative_factorization _ ht hn,
    IsMultiplicative.multiplicative_factorization _ omegaRatio_multiplicative hn]
  apply Finset.prod_le_prod
  · intro p _; exact divisorRatio_nonneg _
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    dsimp only
    rw [omegaRatio_prime_pow hpp]
    simp only [arithmeticTwist_apply,reciprocalWeight,natCoe_apply,
      sigma_zero_apply_prime_pow hpp,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
    rw [mul_comm,← div_eq_mul_inv,div_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=n.factorization p)))

def omegaSixArithmetic : ArithmeticFunction ℝ := restrictSix omegaRatio

def OmegaSixSum (x : ℝ) : ℝ := contourSum omegaSixArithmetic x

theorem omegaSixArithmetic_apply (n : ℕ) : omegaSixArithmetic n=
    if n.Coprime 6 then (2:ℝ)^(cardFactors n)/(n:ℝ) else 0 := by
  simp only [omegaSixArithmetic,restrictSix_apply,omegaRatio_apply]

theorem OmegaSixSum_eq_sum (x : ℝ) :
    OmegaSixSum x=∑ n∈(contourBelow x).filter (fun n => n.Coprime 6),
      (2:ℝ)^(cardFactors n)/(n:ℝ) := by
  simp only [OmegaSixSum,contourSum,omegaSixArithmetic_apply,Finset.sum_filter]

theorem T6_le_OmegaSixSum (x : ℝ) : T6 x≤OmegaSixSum x := by
  unfold T6 OmegaSixSum contourSum
  apply Finset.sum_le_sum
  intro n _
  simp only [t6Arithmetic,omegaSixArithmetic,restrictSix_apply]
  split_ifs
  · exact divisorRatio_le_omegaRatio n
  · exact le_refl _

theorem omega_prime_power_sum_le {p : ℕ} (h5 : 5≤p) (N : ℕ) :
    ∑ e∈Finset.Icc 1 N,(2/(p:ℝ))^e≤2/((p:ℝ)-2) := by
  have hp : (5:ℝ)≤p := by exact_mod_cast h5
  have hp0 : (0:ℝ)<p := by linarith
  have hlt : 2/(p:ℝ)<1 := (div_lt_one hp0).mpr (by linarith)
  have hnon : (0:ℝ)≤2/(p:ℝ) := by positivity
  have h := geom_sum_Ico_le_of_lt_one hnon hlt (m:=1) (n:=N+1)
  rw [Nat.Ico_succ_right,pow_one] at h
  convert h using 1
  field_simp

theorem primeSupport_exponents_injective (S T : Finset ℕ)
    (h0 : ∀ n∈T,n≠0) (hs : ∀ n∈T,n.primeFactors=S) :
    Set.InjOn (fun n => fun p : S => n.factorization p) (T : Set ℕ) := by
  intro a ha b hb he
  apply Nat.eq_of_factorization_eq (h0 a ha) (h0 b hb)
  intro p
  by_cases hp : p∈S
  · exact congrFun he ⟨p,hp⟩
  · have ha0 : a.factorization p=0 := Finsupp.not_mem_support_iff.mp (by
      simpa only [Nat.support_factorization,hs a ha] using hp)
    have hb0 : b.factorization p=0 := Finsupp.not_mem_support_iff.mp (by
      simpa only [Nat.support_factorization,hs b hb] using hp)
    rw [ha0,hb0]

theorem omegaRatio_sum_fixed_support_le_box (S T : Finset ℕ) (N : ℕ)
    (h0 : ∀ n∈T,n≠0) (hs : ∀ n∈T,n.primeFactors=S)
    (hN : ∀ n∈T,∀ p∈S,n.factorization p≤N) :
    ∑ n∈T,omegaRatio n≤∏ p∈S,∑ e∈Finset.Icc 1 N,(2/(p:ℝ))^e := by
  classical
  let E : ℕ → S → ℕ := fun n p => n.factorization p
  let B := Fintype.piFinset (fun _ : S => Finset.Icc 1 N)
  let W : (S → ℕ) → ℝ := fun e => ∏ p : S,(2/(p:ℝ))^(e p)
  have hW (e : S → ℕ) : 0≤W e := by
    apply Finset.prod_nonneg
    intro p _
    positivity
  have hweight (n : ℕ) (hn : n∈T) : omegaRatio n=W (E n) := by
    rw [omegaRatio_factorization (h0 n hn)]
    simp only [W,E,Finset.prod_coe_sort_eq_attach,hs n hn]
    exact (Finset.prod_attach S (fun p => (2/(p:ℝ))^(n.factorization p))).symm
  have hmem (n : ℕ) (hn : n∈T) : E n∈B := by
    apply Fintype.mem_piFinset.mpr
    intro p
    apply Finset.mem_Icc.mpr
    have hp : p.val∈n.primeFactors := by rw [hs n hn]; exact p.property
    have he : n.factorization p≠0 := Finsupp.mem_support_iff.mp hp
    exact ⟨by dsimp [E]; omega,
      hN n hn p p.property⟩
  have himg : T.image E⊆B := by
    intro e he
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp he
    exact hmem n hn
  calc
    ∑ n∈T,omegaRatio n = ∑ e∈T.image E,W e := by
      rw [Finset.sum_image (primeSupport_exponents_injective S T h0 hs)]
      exact Finset.sum_congr rfl hweight
    _ ≤ ∑ e∈B,W e := Finset.sum_le_sum_of_subset_of_nonneg himg (fun e _ _ => hW e)
    _ = ∏ p : S,∑ e∈Finset.Icc 1 N,(2/(p:ℝ))^e := by
      exact Finset.sum_prod_piFinset _ _
    _ = ∏ p∈S,∑ e∈Finset.Icc 1 N,(2/(p:ℝ))^e := by
      rw [Finset.prod_coe_sort_eq_attach]
      exact Finset.prod_attach S (fun p => ∑ e∈Finset.Icc 1 N,(2/(p:ℝ))^e)

theorem omegaRatio_sum_fixed_support_le (S T : Finset ℕ)
    (h5 : ∀ p∈S,5≤p) (h0 : ∀ n∈T,n≠0) (hs : ∀ n∈T,n.primeFactors=S) :
    ∑ n∈T,omegaRatio n≤∏ p∈S,2/((p:ℝ)-2) := by
  let N := T.sup (fun n => S.sup n.factorization)
  have hN : ∀ n∈T,∀ p∈S,n.factorization p≤N := by
    intro n hn p hp
    exact (Finset.le_sup (f:=n.factorization) hp).trans
      (Finset.le_sup (f:=fun m => S.sup m.factorization) hn)
  apply (omegaRatio_sum_fixed_support_le_box S T N h0 hs hN).trans
  apply Finset.prod_le_prod
  · intro p _; exact Finset.sum_nonneg (fun e _ => by positivity)
  · intro p hp; exact omega_prime_power_sum_le (h5 p hp) N

theorem primeRadical_dvd (n : ℕ) : primeRadical n∣n := by
  simpa only [primeRadical,Finset.prod_toList] using Nat.prod_primeFactors_dvd n

theorem primeRadical_mem_contour {x : ℝ} {n : ℕ}
    (hn : n∈contourBelow x) (hc : n.Coprime 6) :
    primeRadical n∈contourBelow x ∧ (primeRadical n).Coprime 6 ∧
      Squarefree (primeRadical n) := by
  have hd := primeRadical_dvd n
  have hs := primeRadical_squarefree n
  have hl := Nat.le_of_dvd (mem_contourBelow.mp hn).1 hd
  exact ⟨mem_contourBelow.mpr ⟨Nat.pos_of_ne_zero hs.ne_zero,
    lt_of_le_of_lt (by exact_mod_cast hl) (mem_contourBelow.mp hn).2⟩,
    Nat.Coprime.of_dvd_left hd hc,hs⟩

theorem G2_eq_squarefree_sum (x : ℝ) :
    G2 x=∑ d∈(contourBelow x).filter (fun d => d.Coprime 6 ∧ Squarefree d),
      ∏ p∈d.primeFactors,2/((p:ℝ)-2) := by
  simp only [G2,contourSum,gContourArithmetic_apply,Finset.sum_filter]

theorem omegaRatio_radical_fiber_le (x : ℝ) {d : ℕ}
    (hc : d.Coprime 6) (hs : Squarefree d) :
    ∑ n∈((contourBelow x).filter (fun n => n.Coprime 6)).filter
      (fun n => primeRadical n=d),omegaRatio n≤∏ p∈d.primeFactors,2/((p:ℝ)-2) := by
  apply omegaRatio_sum_fixed_support_le
  · intro p hp
    exact goldbach_support_prime_ge_five hs hc hp
  · intro n hn
    have hn' := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
    exact Nat.ne_of_gt (mem_contourBelow.mp hn').1
  · intro n hn
    have he := (Finset.mem_filter.mp hn).2
    simpa only [he] using (primeRadical_primeFactors n).symm

theorem OmegaSixSum_le_G2 (x : ℝ) : OmegaSixSum x≤G2 x := by
  let A := (contourBelow x).filter (fun n => n.Coprime 6)
  let B := (contourBelow x).filter (fun d => d.Coprime 6 ∧ Squarefree d)
  have hmap : ∀ n∈A,primeRadical n∈B := by
    intro n hn
    obtain ⟨hn,hc⟩ := Finset.mem_filter.mp hn
    obtain ⟨hr,hrc,hrs⟩ := primeRadical_mem_contour hn hc
    exact Finset.mem_filter.mpr ⟨hr,hrc,hrs⟩
  have hsum : OmegaSixSum x=∑ n∈A,omegaRatio n := by
    simp only [OmegaSixSum_eq_sum,omegaRatio_apply,A]
  rw [hsum,G2_eq_squarefree_sum,← Finset.sum_fiberwise_of_maps_to hmap omegaRatio]
  apply Finset.sum_le_sum
  intro d hd
  obtain ⟨_,hc,hs⟩ := Finset.mem_filter.mp hd
  exact omegaRatio_radical_fiber_le x hc hs

theorem T6_le_G2 (x : ℝ) : T6 x≤G2 x :=
  (T6_le_OmegaSixSum x).trans (OmegaSixSum_le_G2 x)

theorem wheelHarmonic_mono : Monotone wheelHarmonic := by
  intro x y hxy
  rw [wheelHarmonic_eq_sum, wheelHarmonic_eq_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (contourBelow_mono hxy)
  · intro n _ _; positivity

theorem wheelHarmonic_sqrt_sq_le_T6 {x : ℝ} (hx : 1 ≤ x) :
    (wheelHarmonic (Real.sqrt x))^2 ≤ T6 x := by
  have hsqrt := Real.sq_sqrt (by linarith : 0 ≤ x)
  have hs0 := Real.sqrt_nonneg x
  have hh : (wheelHarmonic (Real.sqrt x))^2 ≤
      ∑ n ∈ (contourBelow (Real.sqrt x)).filter (fun n => n.Coprime 6),
        (n : ℝ)⁻¹ * wheelHarmonic (x/(n : ℝ)) := by
    calc
      (wheelHarmonic (Real.sqrt x))^2 =
          ∑ n ∈ (contourBelow (Real.sqrt x)).filter (fun n => n.Coprime 6),
            (n : ℝ)⁻¹ * wheelHarmonic (Real.sqrt x) := by
        rw [← Finset.sum_mul, ← wheelHarmonic_eq_sum, pow_two]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro n hn
        have hd := mem_contourBelow.mp (Finset.mem_filter.mp hn).1
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hd.1
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply wheelHarmonic_mono
        apply (le_div_iff₀ hn0).mpr
        nlinarith
  rw [T6_hyperbola_sqrt hx]
  linarith

end
end TwinJacobsthal.Pass101Replay
