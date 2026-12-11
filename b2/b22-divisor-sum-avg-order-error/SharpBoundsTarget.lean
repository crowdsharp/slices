import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ZetaValues
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B22DivisorSumAvgOrderErrorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B22DivisorSumAvgOrderErrorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/di/b22-divisor-sum-avg-order-error/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: for all `x ≥ 2`,
    `|∑_{n ≤ x} σ(n) - (π² / 12) * x²| ≤ C * x * log x`. -/
def B22DivisorSumAvgOrderErrorBound (C : ℝ) : Prop :=
  ∀ x : ℝ, 2 ≤ x →
    |(∑ n ∈ Finset.Icc 1 (Nat.floor x), ((∑ d ∈ n.divisors, d : ℕ) : ℝ)) -
      (Real.pi ^ 2 / 12) * x ^ 2| ≤ C * x * Real.log x

private noncomputable def zterm (k n : ℕ) : ℝ := (((n:ℝ)+1)^(k+2))⁻¹
private noncomputable def zeta (k : ℕ) : ℝ := ∑' n, zterm k n
private noncomputable def nivenTerm (k : ℕ) : ℝ := 1-(zeta k)⁻¹
private noncomputable def ztail (k : ℕ) : ℝ := ∑' n, zterm k (n+1)

private theorem zterm_sum (k : ℕ) : Summable (zterm k) := by
  have h := Real.summable_nat_pow_inv.mpr (show 1<k+2 by omega)
  have ht := (summable_nat_add_iff 1).mpr h
  change Summable (fun n : ℕ => (((n:ℝ)+1)^(k+2))⁻¹)
  simpa only [Nat.cast_add,Nat.cast_one] using ht

private theorem zeta_split (k : ℕ) : zeta k=1+ztail k := by
  have h := (zterm_sum k).tsum_eq_zero_add
  simpa only [zeta,ztail,zterm,Nat.cast_zero,zero_add,one_pow,inv_one] using h

private theorem tail_ge (k : ℕ) : 0 ≤ ztail k := by
  apply tsum_nonneg
  intro i
  unfold zterm
  positivity

private theorem zeta_ge (k : ℕ) : 1 ≤ zeta k := by
  rw [zeta_split]
  exact le_add_of_nonneg_right (tail_ge k)

private theorem integral_tail (k N : ℕ) (hN : 0<N) :
    let P := ∑ n ∈ Finset.range N,zterm k n
    P + (((N:ℝ)+1)^(k+1))⁻¹/((k:ℝ)+1) ≤ zeta k ∧
    zeta k ≤ P + ((N:ℝ)^(k+1))⁻¹/((k:ℝ)+1) := by
  let f (x : ℝ) := x^(-((k+2:ℕ):ℝ))
  have hp (M : ℕ) (hM : 0<M) : 0 < (M:ℝ) := by exact_mod_cast hM
  have he : -((k+2:ℕ):ℝ) < -1 := by push_cast; linarith only [show (0:ℝ) ≤ k from Nat.cast_nonneg _]
  have hpos (M : ℕ) (x : ℝ) (hx : x ∈ Set.Ioi (M:ℝ)) : 0 ≤ f x := by
    have hx' : (M:ℝ) < x := hx
    have h0 : 0 ≤ (M:ℝ) := Nat.cast_nonneg M
    exact Real.rpow_nonneg (h0.trans hx'.le) _
  have ha (M : ℕ) (hM : 0<M) : AntitoneOn f (Set.Ici (M:ℝ)) := by
    intro a ha b _ hab
    exact Real.rpow_le_rpow_of_nonpos ((hp M hM).trans_le ha) hab (neg_nonpos.mpr (Nat.cast_nonneg (k+2)))
  have hI (M : ℕ) (hM : 0<M) :
      (∫ t in Set.Ioi (M:ℝ), f t) = ((M:ℝ)^(k+1))⁻¹/((k:ℝ)+1) := by
    dsimp [f]
    rw [integral_Ioi_rpow_of_lt he (hp M hM)]
    rw [show -((k+2:ℕ):ℝ)+1 = -((k+1:ℕ):ℝ) by push_cast; ring,
      Real.rpow_neg (by positivity),Real.rpow_natCast,Nat.cast_add,Nat.cast_one,neg_div_neg_eq]
  have hs : Summable (fun n : ℕ => f n) := by
    simpa only [f,Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_natCast] using
      (Real.summable_nat_pow_inv.mpr (show 1<k+2 by omega))
  have hlo := (ha (N+1) (by omega)).integral_le_tsum_comp_add (N+1) hs (hpos (N+1))
  have hhi := (ha N hN).tsum_comp_add_le_integral N
    (integrableOn_Ioi_rpow_of_lt he (hp N hN)) (hpos N)
  rw [hI (N+1) (by omega)] at hlo
  rw [hI N hN] at hhi
  have hf (n : ℕ) : f n = ((n:ℝ)^(k+2))⁻¹ := by
    change (n:ℝ)^(-((k+2:ℕ):ℝ)) = _
    rw [Real.rpow_neg (Nat.cast_nonneg n),Real.rpow_natCast]
  simp only [hf,Nat.cast_add,Nat.cast_one,add_assoc] at hlo hhi
  have hfun (i : ℕ) : f ((i:ℝ)+((N:ℝ)+1)) =
      ((((i:ℝ)+((N:ℝ)+1))^(k+2))⁻¹) := by
    simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using hf (i+N+1)
  simp only [hfun] at hlo hhi
  have hspl := (zterm_sum k).sum_add_tsum_nat_add N
  change (∑ n ∈ Finset.range N,zterm k n)+(∑' n, zterm k (n+N)) = zeta k at hspl
  rw [← hspl]
  simp only [zterm,Nat.cast_add,Nat.cast_one,add_assoc]
  exact ⟨add_le_add_right hlo _,add_le_add_right hhi _⟩


private theorem divisor_sum_comm (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, (d:ℝ)) =
      ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N/k), (d:ℝ) := by
  classical
  let S := Finset.Icc 1 N
  calc
    _ = ∑ n ∈ S, ∑ d ∈ S, if d∣n then (d:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [← Finset.sum_filter]
      congr 1
      ext d
      obtain ⟨hn₁,hn₂⟩ := Finset.mem_Icc.mp hn
      simp only [Nat.mem_divisors,Finset.mem_filter,S,Finset.mem_Icc]
      constructor
      · intro hd
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd.1 (by omega), (Nat.le_of_dvd (by omega) hd.1).trans hn₂⟩,hd.1⟩
      · exact fun hd => ⟨hd.2,by omega⟩
    _ = ∑ d ∈ S, ∑ n ∈ S, if d∣n then (d:ℝ) else 0 := Finset.sum_comm
    _ = ∑ d ∈ S, ∑ k ∈ S, if d*k≤N then (d:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      have hd' := Finset.mem_Icc.mp hd
      simp only [← Finset.sum_filter]
      symm
      apply Finset.sum_bij (fun k _ => d*k)
      · intro k hk
        obtain ⟨hk,hdk⟩ := Finset.mem_filter.mp hk
        have hk' := Finset.mem_Icc.mp hk
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos (by omega) (by omega),hdk⟩,dvd_mul_right _ _⟩
      · intro a _ b _ h
        exact Nat.eq_of_mul_eq_mul_left (by omega) h
      · intro n hn
        obtain ⟨hn,hdn⟩ := Finset.mem_filter.mp hn
        obtain ⟨k,rfl⟩ := hdn
        obtain ⟨hn₁,hn₂⟩ := Finset.mem_Icc.mp hn
        refine ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,hn₂⟩,rfl⟩
        · by_contra h
          have hk : k=0 := by omega
          rw [hk,mul_zero] at hn₁
          omega
        · exact (Nat.le_mul_of_pos_left _ (by omega)).trans hn₂
      · intros
        rfl
    _ = ∑ k ∈ S, ∑ d ∈ S, if d*k≤N then (d:ℝ) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk0 : 0<k := (Finset.mem_Icc.mp hk).1
      rw [← Finset.sum_filter]
      congr 1
      ext d
      simp only [Finset.mem_filter,S,Finset.mem_Icc,Nat.le_div_iff_mul_le hk0]
      constructor
      · exact fun h => ⟨h.1.1,h.2⟩
      · intro h
        have hle := Nat.le_mul_of_pos_right d hk0
        exact ⟨⟨h.1,hle.trans h.2⟩,h.2⟩

private theorem sum_linear (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 m, (j:ℝ)) = (m:ℝ)*((m:ℝ)+1)/2 := by
  have he : Finset.Icc 1 m = (Finset.range (m+1)).erase 0 := by
    ext j
    simp only [Finset.mem_Icc,Finset.mem_erase,Finset.mem_range]
    omega
  rw [he,Finset.sum_erase_eq_sub (by simp only [Finset.mem_range]; omega),Nat.cast_zero,sub_zero]
  have h := congrArg (fun k : ℕ => (k:ℝ)) (Finset.sum_range_id_mul_two (m+1))
  simp only [Nat.add_sub_cancel] at h
  push_cast at h
  nlinarith only [h]

private theorem floor_error (y : ℝ) (hy : 1≤y) :
    |((⌊y⌋₊:ℕ):ℝ)*(((⌊y⌋₊:ℕ):ℝ)+1)/2-y^2/2| ≤ y/2 := by
  let k : ℝ := (⌊y⌋₊:ℕ)
  have hk₀ : 0≤k := by positivity
  have hk : k≤y := Nat.floor_le (by linarith)
  have htop : y≤k+1 := (Nat.lt_floor_add_one y).le
  have hu := mul_le_mul hk (show k+1≤y+1 by linarith only [hk]) (by positivity : 0≤k+1) (by linarith : 0≤y)
  have hl := mul_le_mul (show y-1≤k by linarith only [htop]) htop (by linarith : 0≤y) hk₀
  apply abs_le.mpr
  constructor <;> nlinarith only [hu,hl]

private theorem sum_Icc_succ (f : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, f k) = ∑ k ∈ Finset.range N, f (k+1) := by
  have he : Finset.Icc 1 N=Finset.Ico 1 (N+1) := by
    ext k
    simp only [Finset.mem_Icc,Finset.mem_Ico]
    omega
  rw [he,Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  exact Finset.sum_congr rfl (fun k _ => congrArg f (Nat.add_comm 1 k))

private theorem harmonic_Icc (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, (k:ℝ)⁻¹) = (harmonic N:ℝ) := by
  rw [sum_Icc_succ]
  induction N with
  | zero => simp only [Finset.range_zero,Finset.sum_empty,harmonic_zero,Rat.cast_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast]

private theorem zeta2_prefix (N : ℕ) (hN : 0<N) :
    0 ≤ Real.pi^2/6 - ∑ k ∈ Finset.Icc 1 N, ((k:ℝ)^2)⁻¹ ∧
    Real.pi^2/6 - ∑ k ∈ Finset.Icc 1 N, ((k:ℝ)^2)⁻¹ ≤ (N:ℝ)⁻¹ := by
  have hz₂ : zeta 0=Real.pi^2/6 := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    have hh := h.tsum_eq
    simp only [Finset.sum_range_one,Nat.cast_zero,zero_pow (by decide : 2≠0),div_zero,inv_zero,sub_zero,
      Nat.cast_add,Nat.cast_one,one_div] at hh
    exact hh
  have h := integral_tail 0 N hN
  rw [hz₂] at h
  rw [sum_Icc_succ]
  simp only [Nat.cast_add,Nat.cast_one]
  simp only [zterm,Nat.zero_add,pow_one,Nat.cast_zero,zero_add,div_one,Nat.cast_succ] at h
  have hh : 0≤((N:ℝ)+1)⁻¹ := by positivity
  exact ⟨by linarith only [h.1,hh],by linarith only [h.2]⟩

private theorem sigma_approx (x : ℝ) (hx : 2≤x) :
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ d ∈ n.divisors, (d:ℝ)) -
      (x^2/2)*(∑ k ∈ Finset.Icc 1 ⌊x⌋₊, ((k:ℝ)^2)⁻¹)| ≤
      (x/2)*(harmonic ⌊x⌋₊:ℝ) := by
  let N := ⌊x⌋₊
  rw [divisor_sum_comm,Finset.mul_sum,← Finset.sum_sub_distrib,← harmonic_Icc,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  obtain ⟨hk₀,hkN⟩ := Finset.mem_Icc.mp hk
  have hkpos : 0<(k:ℝ) := by exact_mod_cast hk₀
  have hxy : 1 ≤ x/(k:ℝ) := by
    apply (le_div_iff₀ hkpos).2
    rw [one_mul]
    exact (Nat.cast_le.mpr hkN).trans (Nat.floor_le (by linarith))
  have he := floor_error _ hxy
  rw [Nat.floor_div_natCast] at he
  rw [sum_linear]
  convert he using 2 <;> field_simp <;> ring

theorem target_bound : B22DivisorSumAvgOrderErrorBound (2.0) := by
  intro x hx
  have hx₀ : 0≤x := by linarith
  have hn2 : 2 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx₀).2 hx
  have hl2 : (69/100:ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<2) hx
    have h2 := Real.sum_range_le_log_div (by norm_num : (0:ℝ)≤1/3) (by norm_num) 3
    rw [show (1+(1/3:ℝ))/(1-1/3)=2 by norm_num] at h2
    norm_num [Finset.sum_range_succ] at h2
    linarith only [h,h2]
  push_cast
  by_cases h3 : x<3
  · have hN : ⌊x⌋₊=2 := (Nat.floor_eq_iff hx₀).2 ⟨hx,by norm_num only [Nat.cast_ofNat,show (2:ℝ)+1=3 by norm_num]; exact h3⟩
    rw [hN]
    have hI : Finset.Icc 1 2 = ({1,2}:Finset ℕ) := by
      ext j; simp only [Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]; omega
    have hD1 : (1:ℕ).divisors={1} := by decide
    have hD2 : (2:ℕ).divisors={1,2} := by decide
    rw [hI]
    norm_num [Finset.sum_insert,hD1,hD2]
    have hpL : (4/5:ℝ) ≤ Real.pi^2/12 := by nlinarith only [Real.pi_gt_d20,sq_nonneg (Real.pi-3)]
    have hpU : Real.pi^2/12 ≤ (83/100:ℝ) := by
      have hp := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 2
      linarith only [hp]
    have hu := mul_le_mul_of_nonneg_right hpU (sq_nonneg x)
    have hl := mul_le_mul_of_nonneg_right hpL (sq_nonneg x)
    have hxM := mul_nonneg hx₀ (show 0≤3-x by linarith)
    have hxL := mul_nonneg hx₀ (show 0≤x-2 by linarith)
    have hln := mul_le_mul_of_nonneg_left hl2 (by linarith : 0≤2*x)
    rw [abs_le]
    constructor <;> nlinarith only [hu,hl,hxM,hxL,hln,hx,h3]
  · let N := ⌊x⌋₊
    let S := ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, (d:ℝ)
    let Z := ∑ k ∈ Finset.Icc 1 N, ((k:ℝ)^2)⁻¹
    let P := (x^2/2)*Z
    have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by exact lt_of_lt_of_le (by decide) hn2)
    have hN2 : x≤2*(N:ℝ) := by
      have h := Nat.lt_floor_add_one x
      have hn : (2:ℝ)≤N := by exact_mod_cast hn2
      change x<(N:ℝ)+1 at h
      linarith only [h,hn]
    have ht : Real.exp 1 ≤ x :=
      (by linarith only [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3).trans (le_of_not_gt h3)
    have hlog := (Real.le_log_iff_exp_le (by linarith : 0<x)).2 ht
    have h₁ : |S-P| ≤ (x/2)*(1+Real.log x) :=
      (sigma_approx x hx).trans (mul_le_mul_of_nonneg_left (harmonic_floor_le_one_add_log x (by linarith)) (by positivity))
    have hz := zeta2_prefix N (by omega)
    have h₂ : |P- (Real.pi^2/12)*x^2| ≤ x := by
      rw [show P- (Real.pi^2/12)*x^2 = -(x^2/2)*(Real.pi^2/6-Z) by unfold P; ring,
        abs_mul,abs_neg,abs_of_nonneg (by positivity),abs_of_nonneg hz.1]
      calc
        _ ≤ (x^2/2)*(N:ℝ)⁻¹ := mul_le_mul_of_nonneg_left hz.2 (by positivity)
        _ ≤ x := by
          rw [← div_eq_mul_inv]
          apply (div_le_iff₀ hN0).2
          nlinarith only [mul_le_mul_of_nonneg_right hN2 hx₀]
    change |S- (Real.pi^2/12)*x^2| ≤ _
    calc
      _ ≤ |S-P|+|P-(Real.pi^2/12)*x^2| := abs_sub_le _ _ _
      _ ≤ (x/2)*(1+Real.log x)+x := add_le_add h₁ h₂
      _ ≤ _ := by
        nlinarith only [mul_nonneg hx₀ (show 0≤Real.log x-1 by linarith only [hlog])]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
