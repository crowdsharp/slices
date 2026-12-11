import Mathlib.Data.Nat.Factorization.Root
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.PSeries
open Classical
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius LSeries.notation
namespace SharpBounds

/-- Airtight Mathlib-bound spec: for all `x ≥ 1`, the cubefree count `Q₃(x)` satisfies
    `|Q₃(x) - x / ζ(3)| ≤ C * x^(1/3)`. -/
def B22KfreeDensityK3ErrorBound (C : ℝ) : Prop :=
  let ζ3 : ℝ := ∑' k : ℕ, ((k + 1 : ℝ) ^ 3)⁻¹
  ∀ x : ℝ, 1 ≤ x →
    let Q3 := ((Finset.Icc 1 (Nat.floor x)).filter (fun n => ∀ p : ℕ, p.Prime → ¬ p ^ 3 ∣ n)).card
    |(Q3 : ℝ) - x / ζ3| ≤ C * x ^ ((1 : ℝ) / 3)

end SharpBounds

namespace SharpBounds
theorem cube_density_series :
    (∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) / (d:ℝ)^3) =
      1 / (∑' k : ℕ, ((k+1:ℝ)^3)⁻¹) := by
  have hs : (1:ℝ)<(3:ℂ).re := by norm_num
  have h := LSeries_zeta_mul_Lseries_moebius (s:=3) hs
  rw [LSeries_zeta_eq_riemannZeta hs] at h
  have hz := riemannZeta_ne_zero_of_one_lt_re hs
  have hv : LSeries ↗μ 3 = 1 / riemannZeta 3 := by field_simp; linear_combination h
  have term (n : ℕ) : LSeries.term ↗μ 3 n = (((ArithmeticFunction.moebius n : ℝ)/(n:ℝ)^3:ℝ):ℂ) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term_zero]
    rw [LSeries.term_of_ne_zero hn]
    rw [show (3:ℂ) = ((3:ℕ):ℂ) by norm_num,Complex.cpow_natCast]
    push_cast; ring
  have e : LSeries ↗μ 3 = ((∑' n : ℕ, (ArithmeticFunction.moebius n : ℝ)/(n:ℝ)^3 : ℝ):ℂ) := by
    rw [LSeries,tsum_congr term,← Complex.ofReal_tsum]
  have z : riemannZeta 3 = ((∑' k:ℕ, ((k+1:ℝ)^3)⁻¹ : ℝ):ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, Complex.ofReal_tsum]
    apply tsum_congr
    intro k
    rw [show (3:ℂ) = ((3:ℕ):ℂ) by norm_num,Complex.cpow_natCast]
    push_cast; ring
  rw [e,z] at hv
  exact_mod_cast hv
open Finset ArithmeticFunction Filter
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
private def free3 (n:ℕ) := ∀ p : ℕ, p.Prime → ¬ p^3 ∣ n
private theorem count_expansion (N cutoff : ℕ) (hNL : N≤cutoff) :
    (((Icc 1 N).filter free3).card:ℝ) =
      ∑ d ∈ Icc 1 cutoff, (ArithmeticFunction.moebius d:ℝ)*(N/(d^3):ℕ) := by
  classical
  have term (n:ℕ) (hn:n∈Icc 1 N) :
      (if free3 n then (1:ℝ) else 0) =
      ∑ d ∈ Icc 1 cutoff, if d^3 ∣ n then (ArithmeticFunction.moebius d:ℝ) else 0 := by
    let R := Nat.floorRoot 3 n
    have h := mem_Icc.mp hn
    have hr : R ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by decide,by omega⟩
    have iffR : free3 n ↔ R=1 := by
      constructor
      · intro f; by_contra bad
        obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd bad
        exact f p hp (Nat.pow_dvd_iff_dvd_floorRoot.mpr hdiv)
      · intro e p hp hd
        have t : p ∣ R := Nat.pow_dvd_iff_dvd_floorRoot.mp hd
        rw [e] at t
        exact hp.not_dvd_one t
    have he : (Icc 1 cutoff).filter (fun d:ℕ=>d^3∣n) = R.divisors := by
      ext d
      rw [mem_filter,Nat.mem_divisors,mem_Icc]
      constructor
      · exact fun hd => ⟨Nat.pow_dvd_iff_dvd_floorRoot.mp hd.2,hr⟩
      · rintro ⟨t,_⟩
        have hd : d^3∣n := Nat.pow_dvd_iff_dvd_floorRoot.mpr t
        have hd0 : 0<d := Nat.pos_of_dvd_of_pos t (Nat.pos_of_ne_zero hr)
        have ht := Nat.le_of_dvd (by omega : 0<n) hd
        have hh : d ≤ d^3 := Nat.le_self_pow (by decide) d
        exact ⟨⟨hd0,by omega⟩,hd⟩
    rw [← Finset.sum_filter,he,iffR]
    calc
      _ = (1 : ArithmeticFunction ℝ) R := by by_cases h₁ : R=1 <;> simp [ArithmeticFunction.one_apply,h₁]
      _ = _ := by
        rw [← ArithmeticFunction.coe_zeta_mul_coe_moebius,coe_zeta_mul_apply]
        rfl
  calc
    _ = ∑ n ∈ Icc 1 N, if free3 n then (1:ℝ) else 0 := by rw [← Finset.sum_filter];simp
    _ = _ := by
      rw [sum_congr rfl term,sum_comm]
      apply sum_congr rfl
      intro d _
      rw [← Finset.sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      congr 1
      have he : Icc 1 N = Ioc 0 N := by ext i;simp;omega
      rw [he,Nat.Ioc_filter_dvd_card_eq_div]
private theorem bound_min (x y : ℝ) (hy : 1≤y) (hxy : y^3=x) (cutoff : ℕ) :
    (∑ d ∈ Icc 1 cutoff, min 1 (x/(d:ℝ)^3)) ≤ (3/2)*y := by
  let T := ⌊y⌋₊+1
  have hy0 : 0 ≤ y := by linarith
  have ht : 2≤T := by dsimp [T];have h : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using hy);omega
  have hyt : y ≤ (T:ℝ) := by dsimp [T];push_cast;exact (Nat.lt_floor_add_one y).le
  have hT0 : 0<(T:ℝ) := by exact_mod_cast (show 0<T by omega)
  have hx : 0≤x := by rw [← hxy];positivity
  let M (k:ℕ) := ∑ d ∈ Icc 1 k, min 1 (x/(d:ℝ)^3)
  have basic (k:ℕ) : M k ≤ k := by
    calc _ ≤ ∑ _d ∈ Icc 1 k, (1:ℝ) := Finset.sum_le_sum fun d _ => min_le_left _ _
         _ = _ := by simp [Nat.card_Icc]
  by_cases small : cutoff<T
  · have h : (cutoff:ℝ) ≤ y := (show (cutoff:ℝ) ≤ (⌊y⌋₊:ℕ) by exact_mod_cast (show cutoff ≤ ⌊y⌋₊ by dsimp [T] at small;omega)).trans (Nat.floor_le hy0)
    exact (basic cutoff).trans (by linarith)
  have sharp : M cutoff ≤ (⌊y⌋₊:ℝ) + x/(T:ℝ)^3 + x/(2*(T:ℝ)^2) - x/(2*(cutoff:ℝ)^2) := by
    induction cutoff, Nat.le_of_not_gt small using Nat.le_induction with
    | base =>
      dsimp only [T,M]
      rw [Finset.sum_Icc_succ_top (by omega)]
      have h := basic ⌊y⌋₊
      dsimp only [M] at h
      have u := min_le_right (1:ℝ) (x/((⌊y⌋₊+1:ℕ):ℝ)^3)
      linarith
    | succ k hk ih =>
      dsimp only [M] at *
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
      have hp' : 0<(k:ℝ)+1 := by positivity
      have diff : 1/((k:ℝ)+1)^3 ≤ 1/(2*(k:ℝ)^2)-1/(2*((k:ℝ)+1)^2) := by field_simp; nlinarith [sq_nonneg (k:ℝ)]
      have hh := mul_le_mul_of_nonneg_left diff hx
      have hmin := min_le_right (1:ℝ) (x/((k:ℝ)+1)^3)
      push_cast
      specialize ih (by omega)
      ring_nf at ih hh hmin ⊢
      linarith
  let z := y/(T:ℝ)
  have z₀ : 0 ≤ z := by dsimp [z];positivity
  have z₁ : z ≤ 1 := (div_le_one hT0).mpr hyt
  have yz : y = T*z := by dsimp [z]; field_simp
  have gap : (T:ℝ)*(1-z) ≤ 1 := by
    rw [mul_sub,mul_one,← yz]
    dsimp [T];push_cast;linarith [Nat.floor_le hy0]
  have a : (T:ℝ)*(1-z)*(z+2) ≤ z+2 := by simpa using mul_le_mul_of_nonneg_right gap (by linarith : 0≤z+2)
  have b : 0 ≤ 1+z+z^2-(T:ℝ)*(1-z)*(z+2)/2 := by nlinarith [sq_nonneg z]
  have sign := mul_nonneg (sub_nonneg.mpr z₁) b
  have eq1 : x/(T:ℝ)^3 = z^3 := by dsimp [z];rw [← hxy];ring
  have eq2 : x/(2*(T:ℝ)^2) = (T:ℝ)*z^3/2 := by
    dsimp [z];rw [← hxy];field_simp <;> ring
  have tf : (⌊y⌋₊:ℝ) = (T:ℝ)-1 := by simp [T]
  have rest : 0≤x/(2*(cutoff:ℝ)^2) := by positivity
  rw [eq1,eq2,tf] at sharp
  change M cutoff ≤ _
  nlinarith only [sharp,rest,sign,yz]
theorem target_bound : B22KfreeDensityK3ErrorBound (3/2) := by
  classical
  intro x hx
  let N := ⌊x⌋₊
  let Q : ℝ := ((Icc 1 N).filter free3).card
  let f : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d:ℝ)/(d:ℝ)^3
  let y := x ^ ((1:ℝ)/3)
  have hy : 1 ≤ y := Real.one_le_rpow hx (by norm_num)
  have hy3 : y^3=x := by dsimp [y];rw [← Real.rpow_mul_natCast (by linarith : 0≤x)];norm_num
  have am (d:ℕ) : |(ArithmeticFunction.moebius d:ℝ)|≤1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)
  have summ : Summable f := by
    apply (Real.summable_one_div_nat_pow.mpr (show 1<3 by decide)).of_norm_bounded
    intro d
    simp only [Real.norm_eq_abs,f,abs_div,abs_of_nonneg (show 0≤(d:ℝ)^3 by positivity)]
    exact div_le_div_of_nonneg_right (am d) (by positivity)
  have hf (cutoff:ℕ) : (∑ d ∈ range (cutoff+1), f d) = ∑ d ∈ Icc 1 cutoff, f d := by
    have he : range (cutoff+1) = insert 0 (Icc 1 cutoff) := by ext i;simp;omega
    rw [he,sum_insert (by simp)]
    simp [f]
  have ht : Tendsto (fun cutoff => ∑ d ∈ Icc 1 cutoff, f d) atTop (nhds (∑' d,f d)) := by
    simpa only [Function.comp_def,hf] using summ.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun cutoff => |Q-x*(∑ d ∈ Icc 1 cutoff, f d)|) atTop (nhds |Q-x*(∑' d,f d)|) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul ht)).abs
  have final : |Q-x*(∑' d,f d)| ≤ (3/2)*y := by
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop N] with cutoff hL
    have herr (d:ℕ) :
        |(ArithmeticFunction.moebius d:ℝ)*(N/(d^3):ℕ) - x*f d| ≤ min 1 (x/(d:ℝ)^3) := by
      let z := x/(d:ℝ)^3
      have he : N/(d^3) = ⌊z⌋₊ := by dsimp [N,z];rw [←Nat.floor_div_natCast];push_cast;rfl
      have hz : 0≤z := by dsimp [z];positivity
      rw [he,show (ArithmeticFunction.moebius d:ℝ)*(⌊z⌋₊:ℝ) - x*f d =
          (ArithmeticFunction.moebius d:ℝ)*((⌊z⌋₊:ℝ)-z) by dsimp [f,z];ring,abs_mul]
      refine (mul_le_mul_of_nonneg_right (am d) (abs_nonneg _)).trans ?_
      rw [one_mul,abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le hz))]
      exact le_min (by linarith [Nat.lt_floor_add_one z]) (by change -((⌊z⌋₊:ℝ)-z) ≤ z;rw [neg_sub];exact sub_le_self _ (Nat.cast_nonneg _))
    change |Q-x*(_)| ≤ _
    rw [show Q = _ from count_expansion N cutoff hL,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun d _ => herr d)).trans (bound_min x y hy hy3 cutoff))
  change |Q-x/(∑' k:ℕ, ((k+1:ℝ)^3)⁻¹)| ≤ (3/2)*y
  change |Q-x*(∑' d:ℕ, (ArithmeticFunction.moebius d:ℝ)/(d:ℝ)^3)| ≤ _ at final
  rw [cube_density_series] at final
  simpa only [div_eq_mul_inv,one_mul] using final
end SharpBounds
#print axioms SharpBounds.target_bound
