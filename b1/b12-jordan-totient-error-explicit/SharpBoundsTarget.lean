import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B12JordanTotientErrorExplicitBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B12JordanTotientErrorExplicitBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/jo/b12-jordan-totient-error-explicit/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: for all `x ≥ 2`, the Jordan totient `J₂(n) = ∑_{d ∣ n} μ(d) (n/d)²`
    summatory error satisfies `|∑_{n ≤ x} J₂(n) - x³ / (3 ζ(3))| ≤ C * x²`. -/
def B12JordanTotientErrorExplicitBound (C : ℝ) : Prop :=
  let ζ3 : ℝ := ∑' k : ℕ, ((k + 1 : ℝ) ^ 3)⁻¹
  let J2 : ℕ → ℤ := fun n => ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) * ((n / d : ℕ) : ℤ) ^ 2
  ∀ x : ℝ, 2 ≤ x →
    |(∑ n ∈ Finset.Icc 1 (Nat.floor x), (J2 n : ℝ)) - x ^ 3 / (3 * ζ3)| ≤ C * x ^ 2

open Finset Filter ArithmeticFunction
open scoped Topology

private noncomputable def jordan (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, moebius d * ((n / d : ℕ) : ℤ)^2

private noncomputable def sqSum (m : ℕ) : ℝ := ∑ k ∈ Icc 1 m, (k:ℝ)^2

private theorem sq_sum (m : ℕ) : sqSum m =
    (m:ℝ)^3/3+(m:ℝ)^2/2+(m:ℝ)/6 := by
  induction m with
  | zero => norm_num [sqSum]
  | succ m ih =>
    unfold sqSum at ih ⊢
    rw [show Icc 1 (m+1) = insert (m+1) (Icc 1 m) by
      ext j
      simp only [mem_Icc, mem_insert]
      omega,
      sum_insert (by simp only [mem_Icc]; omega), ih, Nat.cast_succ]
    ring

private theorem sq_approx (y : ℝ) (hy : 1 ≤ y) :
    |sqSum ⌊y⌋₊ - y^3/3| ≤ y^2/2+y/6 := by
  have hm := Nat.floor_le (show 0 ≤ y by linarith)
  have hm' := Nat.lt_floor_add_one y
  have hm0 : (0:ℝ) ≤ ⌊y⌋₊ := by positivity
  have h1 : 0 ≤ y := by linarith
  have h2 : 0 ≤ y-1 := sub_nonneg.mpr hy
  rw [sq_sum, abs_le]
  constructor
  · have hr : (y-1)^3/3+(y-1)^2/2+(y-1)/6 ≤
        (⌊y⌋₊:ℝ)^3/3+(⌊y⌋₊:ℝ)^2/2+(⌊y⌋₊:ℝ)/6 := by
      have h := (show y-1 ≤ (⌊y⌋₊:ℝ) by linarith)
      have hsq := pow_le_pow_left₀ h2 h 2
      have hc := pow_le_pow_left₀ h2 h 3
      linarith
    linarith only [hr,h1,show (y-1)^3/3+(y-1)^2/2+(y-1)/6 =
      y^3/3-y^2/2+y/6 by ring]
  · have hsq := pow_le_pow_left₀ hm0 hm 2
    have hc := pow_le_pow_left₀ hm0 hm 3
    linarith only [hm,hsq,hc]

private theorem jordan_sum (N : ℕ) :
    (∑ n ∈ Icc 1 N, (jordan n:ℝ)) =
      ∑ d ∈ Icc 1 N, (moebius d:ℝ) * sqSum (N/d) := by
  have hd (n : ℕ) (hn : n ∈ Icc 1 N) :
      n.divisors = (Icc 1 N).filter (fun d => d ∣ n) := by
    have hn' := mem_Icc.mp hn
    have hn0 : n ≠ 0 := by omega
    ext d
    simp only [Nat.mem_divisors,mem_filter,mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn'.1,
      (Nat.le_of_dvd hn'.1 h.1).trans hn'.2⟩,h.1⟩, fun h => ⟨h.2,hn0⟩⟩
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ d ∈ Icc 1 N,
      if d ∣ n then (moebius d:ℝ)*((n/d:ℕ):ℝ)^2 else 0 := by
        apply sum_congr rfl
        intro n hn
        rw [jordan, hd n hn, ← sum_filter]
        push_cast
        rfl
    _ = ∑ d ∈ Icc 1 N, ∑ n ∈ Icc 1 N,
      if d ∣ n then (moebius d:ℝ)*((n/d:ℕ):ℝ)^2 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      have hd0 : 0 < d := (mem_Icc.mp hd).1
      rw [← sum_filter, ← mul_sum, sqSum]
      congr 1
      symm
      refine sum_bij (fun k _ => d*k) ?_ ?_ ?_ ?_
      · intro k hk
        have h := mem_Icc.mp hk
        have hn := (Nat.le_div_iff_mul_le hd0).mp h.2
        exact mem_filter.mpr ⟨mem_Icc.mpr
          ⟨Nat.mul_pos hd0 h.1, by simpa only [Nat.mul_comm] using hn⟩,dvd_mul_right d k⟩
      · intro a _ b _ he
        exact Nat.eq_of_mul_eq_mul_left hd0 he
      · intro n hn
        rcases mem_filter.mp hn with ⟨h,⟨k,rfl⟩⟩
        have hh := mem_Icc.mp h
        refine ⟨k, mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hd0).mpr ?_⟩,rfl⟩
        · by_contra! h0
          have hk : k = 0 := by omega
          simp [hk] at hh
        · simpa only [Nat.mul_comm] using hh.2
      · intro k _
        rw [Nat.mul_comm d k, Nat.mul_div_cancel _ hd0]

private noncomputable def recipPow (p k : ℕ) : ℝ := ((k:ℝ)^p)⁻¹

private theorem recipSummable (p : ℕ) (hp : 1 < p) :
    Summable (recipPow p) := Real.summable_nat_pow_inv.mpr hp

private theorem cast_series (f : ℕ → ℂ) (g : ℕ → ℝ) (h : ∀ n, f n = (g n:ℂ)) :
    LSeries f 3 = ((∑' n : ℕ, g n * recipPow 3 n : ℝ) : ℂ) := by
  rw [LSeries, Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  rw [LSeries.term_of_ne_zero' (by norm_num : (3:ℂ) ≠ 0), h]
  simp [recipPow, div_eq_mul_inv]

private noncomputable def zeta3 : ℝ := ∑' k : ℕ, recipPow 3 (k+1)

private noncomputable def weight (n : ℕ) : ℝ := (moebius n:ℝ) * recipPow 3 n

private theorem weight_abs (n : ℕ) : |weight n| ≤ recipPow 3 n := by
  have h0 : 0 ≤ recipPow 3 n := by unfold recipPow; positivity
  have hm : |(moebius n:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := n))
  rw [weight,abs_mul, abs_of_nonneg h0]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hm h0

private theorem weight_summable : Summable weight := by
  apply (recipSummable 3 (by decide)).of_norm_bounded
  simpa only [Real.norm_eq_abs] using weight_abs

private theorem zeta_weight : zeta3 * (∑' n, weight n) = 1 := by
  have hw := LSeries_one_mul_Lseries_moebius (s := 3) (by norm_num)
  rw [cast_series (1 : ℕ → ℂ) (fun _ => 1) (fun _ => by simp),
    cast_series (fun n => (moebius n:ℂ)) (fun n => (moebius n:ℝ)) (fun _ => by norm_cast)] at hw
  have hz : (∑' n, recipPow 3 n) = zeta3 := by
    have ht := (recipSummable 3 (by decide)).sum_add_tsum_nat_add 1
    simpa [zeta3, recipPow] using ht.symm
  simp only [one_mul,hz] at hw
  exact_mod_cast hw


private theorem tail_comparison (p m : ℕ) (hp : 1 < p) (hm : 0 < m) (B : ℕ → ℝ)
    (hB : ∀ k, 0 ≤ B k)
    (hstep : ∀ k, 0 < k → recipPow p (k+1) ≤ B k - B (k+1)) :
    (∑' k : ℕ, recipPow p (k+m+1)) ≤ B m := by
  have hs : Summable (fun k : ℕ => recipPow p (k+m+1)) := by
    simpa only [Nat.add_assoc] using (summable_nat_add_iff (m+1)).2 (recipSummable p hp)
  apply le_of_tendsto hs.hasSum.tendsto_sum_nat
  refine Eventually.of_forall fun K => ?_
  have hf (j : ℕ) : (∑ k ∈ range j, recipPow p (k+m+1)) ≤ B m - B (j+m) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ]
      have hh := hstep (j+m) (by omega)
      have hj : j+m+1 = j.succ+m := by omega
      rw [hj] at hh
      linarith only [ih,hh,show recipPow p (j.succ+m) = recipPow p (j+m+1) by rw [hj]]
  linarith only [hf K,hB (K+m)]

private theorem tail_sq (m : ℕ) (hm : 0 < m) :
    (∑' k : ℕ, recipPow 2 (k+m+1)) ≤ 1/(m:ℝ) := by
  apply tail_comparison 2 m (by decide) hm (fun k => 1/(k:ℝ))
    (fun _ => by positivity)
  intro k hk
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hk1 : (0:ℝ) < (k:ℝ)+1 := by positivity
  simp only [recipPow,Nat.cast_add,Nat.cast_one]
  field_simp
  nlinarith only [hk0]

private theorem tail_cube (m : ℕ) (hm : 0 < m) :
    (∑' k : ℕ, recipPow 3 (k+m+1)) ≤ 1/(2*(m:ℝ)^2) := by
  apply tail_comparison 3 m (by decide) hm (fun k => 1/(2*(k:ℝ)^2))
    (fun _ => by positivity)
  intro k hk
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hk1 : (0:ℝ) < (k:ℝ)+1 := by positivity
  simp only [recipPow,Nat.cast_add,Nat.cast_one]
  field_simp
  nlinarith only [hk0,sq_nonneg (k:ℝ)]

private theorem zeta_sq_upper : (∑' k, recipPow 2 k) ≤ 5/3 := by
  have h := (recipSummable 2 (by decide)).sum_add_tsum_nat_add 7
  have ht := tail_sq 6 (by decide)
  have hf : (∑ k ∈ range 7, recipPow 2 k) = 5369/3600 := by
    norm_num [recipPow, sum_range_succ]
  change (∑' k : ℕ, recipPow 2 (k+7)) ≤ 1/(6:ℝ) at ht
  rw [← h,hf]
  linarith only [ht]

private theorem zeta3_upper : zeta3 ≤ 5/4 := by
  have h := (recipSummable 3 (by decide)).sum_add_tsum_nat_add 3
  have ht := tail_cube 2 (by decide)
  have hz : (∑' n, recipPow 3 n) = zeta3 := by
    have h0 := (recipSummable 3 (by decide)).sum_add_tsum_nat_add 1
    simpa [zeta3, recipPow] using h0.symm
  have hf : (∑ k ∈ range 3, recipPow 3 k) = 9/8 := by
    norm_num [recipPow, sum_range_succ]
  change (∑' k : ℕ, recipPow 3 (k+3)) ≤ 1/(2*(2:ℝ)^2) at ht
  rw [← hz, ← h,hf]
  linarith only [ht]

private theorem zeta3_one : 1 ≤ zeta3 := by
  have hs := (summable_nat_add_iff 1).2 (recipSummable 3 (by decide))
  have h := hs.le_tsum 0 (fun n _ => show 0 ≤ recipPow 3 (n+1) by unfold recipPow; positivity)
  simpa [zeta3,recipPow] using h


private theorem harm_upper (N : ℕ) (hN : 4 ≤ N) :
    (∑ d ∈ Icc 1 N, (d:ℝ)⁻¹) ≤ 5/4 + (N:ℝ)/4 := by
  have h : Icc 1 N = ({1,2,3}:Finset ℕ) ∪ Icc 4 N := by
    ext d
    simp only [mem_Icc,mem_union,mem_insert,mem_singleton]
    omega
  have hdis : Disjoint ({1,2,3}:Finset ℕ) (Icc 4 N) := by
    rw [disjoint_left]
    intro d ha hb
    simp only [mem_Icc,mem_insert,mem_singleton] at ha hb
    omega
  have ht : (∑ d ∈ Icc 4 N, (d:ℝ)⁻¹) ≤ (N:ℝ)/4-3/4 := by
    have hh : (∑ d ∈ Icc 4 N, (d:ℝ)⁻¹) ≤ ∑ _ ∈ Icc 4 N, (1/4:ℝ) := by
      refine sum_le_sum fun d hd => ?_
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (by exact_mod_cast (mem_Icc.mp hd).1)
    rw [sum_const,nsmul_eq_mul,Nat.card_Icc,
      show N+1-4=N-3 by omega,Nat.cast_sub (by omega : 3 ≤ N)] at hh
    linarith only [hh]
  rw [h,sum_union hdis]
  norm_num [sum_insert]
  linarith only [ht]

private theorem jordan_large (x : ℝ) (hx : 4 ≤ x) :
    |(∑ n ∈ Icc 1 ⌊x⌋₊, (jordan n:ℝ)) - x^3/(3*zeta3)| ≤ (47/48:ℝ)*x^2 := by
  let N := ⌊x⌋₊
  have hx0 : 0 ≤ x := by linarith
  have hN : 4 ≤ N := (Nat.le_floor_iff hx0).mpr (by norm_num; exact hx)
  have hn' : (N:ℝ) ≤ x := Nat.floor_le hx0
  have hn4 : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hnear : x ≤ (N:ℝ)+1 := (Nat.lt_floor_add_one x).le
  let A : ℝ := x^3/3
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hz0 : 0 < zeta3 := lt_of_lt_of_le zero_lt_one zeta3_one
  have hz : x^3/(3*zeta3) = A * (∑' n, weight n) := by
    have hh : (∑' n, weight n) = 1/zeta3 :=
      (eq_div_iff hz0.ne').mpr (by simpa only [mul_comm] using zeta_weight)
    rw [hh]
    dsimp [A]
    ring
  have hrange : range (N+1) = insert 0 (Icc 1 N) := by
    ext k
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  have hsplit : (∑' n, weight n) = (∑ d ∈ Icc 1 N, weight d) + ∑' i, weight (i+(N+1)) := by
    rw [← weight_summable.sum_add_tsum_nat_add (N+1), hrange,
      sum_insert (by simp only [mem_Icc]; omega : 0 ∉ Icc 1 N)]
    simp [weight,recipPow]
  have ht : |∑' i, weight (i+(N+1))| ≤ 1/(2*(N:ℝ)^2) := by
    have hs := (summable_nat_add_iff (N+1)).2 weight_summable
    calc
      _ ≤ ∑' i, |weight (i+(N+1))| := by
        simpa only [Real.norm_eq_abs] using
          (norm_tsum_le_tsum_norm (f := fun i : ℕ => weight (i+(N+1))) hs.norm)
      _ ≤ ∑' i, recipPow 3 (i+(N+1)) :=
        hs.abs.tsum_le_tsum (fun i => weight_abs (i+(N+1)))
          ((summable_nat_add_iff (N+1)).2 (recipSummable 3 (by decide)))
      _ ≤ _ := by simpa only [Nat.add_assoc] using tail_cube N (by omega)
  have htN : A * (1/(2*(N:ℝ)^2)) ≤ (5/96:ℝ)*x^2 := by
    have hN0 : (0:ℝ) < N := by linarith
    have hh : x ≤ (5/16:ℝ)*(N:ℝ)^2 := by
      nlinarith only [hn4,hnear,mul_nonneg (show 0 ≤ (N:ℝ)-4 by linarith)
        (show 0 ≤ (5/16:ℝ)*N+1/4 by positivity)]
    have hr : x/(6*(N:ℝ)^2) ≤ (5/96:ℝ) :=
      (div_le_iff₀ (by positivity)).mpr (by linarith only [hh])
    calc
      _ = x^2 * (x/(6*(N:ℝ)^2)) := by dsimp [A]; ring
      _ ≤ _ := by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hr (sq_nonneg x)
  have hs2 : (∑ d ∈ Icc 1 N, recipPow 2 d) ≤ 5/3 :=
    ((recipSummable 2 (by decide)).sum_le_tsum _
      (fun d _ => show 0 ≤ recipPow 2 d by unfold recipPow; positivity)).trans zeta_sq_upper
  have hs1 : (∑ d ∈ Icc 1 N, (d:ℝ)⁻¹) ≤ 5/4+x/4 :=
    (harm_upper N hN).trans (by linarith only [hn'])
  rw [jordan_sum, hz, hsplit, mul_add, sub_add_eq_sub_sub, mul_sum, ← sum_sub_distrib]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hA]
  have he :
      (∑ d ∈ Icc 1 N, |(moebius d:ℝ)*sqSum (N/d) - A*weight d|) ≤
        x^2/2*(5/3) + x/6*(5/4+x/4) := by
    calc
      _ ≤ ∑ d ∈ Icc 1 N, (x^2/2*recipPow 2 d+x/6*(d:ℝ)⁻¹) := by
        apply sum_le_sum
        intro d hd
        obtain ⟨hd1,hdN⟩ := mem_Icc.mp hd
        have hd0 : (0:ℝ) < d := by exact_mod_cast hd1
        have hr : 1 ≤ x/(d:ℝ) := (le_div_iff₀ hd0).mpr
          (by rw [one_mul]; exact (by exact_mod_cast hdN : (d:ℝ) ≤ N).trans hn')
        have hμ : |(moebius d:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
        rw [show (moebius d:ℝ)*sqSum (N/d) - A*weight d =
          (moebius d:ℝ)*(sqSum ⌊x/(d:ℝ)⌋₊ - (x/(d:ℝ))^3/3) by
            rw [Nat.floor_div_natCast]; simp only [A,weight,recipPow,div_pow]; ring,
          abs_mul]
        refine (mul_le_mul_of_nonneg_right hμ (abs_nonneg _)).trans ?_
        rw [one_mul, show x^2/2*recipPow 2 d+x/6*(d:ℝ)⁻¹ =
          (x/(d:ℝ))^2/2+(x/(d:ℝ))/6 by unfold recipPow; rw [div_pow]; ring]
        exact sq_approx _ hr
      _ ≤ _ := by
        simp only [sum_add_distrib, ← mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left hs2 (by positivity))
          (mul_le_mul_of_nonneg_left hs1 (by positivity))
  have he' := (abs_sum_le_sum_abs (s := Icc 1 N)
    (f := fun d => (moebius d:ℝ)*sqSum (N/d) - A*weight d)).trans he
  have htail := (mul_le_mul_of_nonneg_left ht hA).trans htN
  have hcross := mul_nonneg hx0 (show 0 ≤ x-4 by linarith)
  nlinarith only [he',htail,hcross]


private theorem jordan_on_interval {x l u S : ℝ} (hl : 0 < l) (hx : l ≤ x) (hu : x ≤ u)
    (hS : 0 ≤ S) (hmax : S ≤ (47/48:ℝ)*l^2 + (4/15:ℝ)*l^3)
    (hmin : u/3-S/u^2 ≤ (47/48:ℝ)) :
    |S-x^3/(3*zeta3)| ≤ (47/48:ℝ)*x^2 := by
  have hx0 : 0 ≤ x := hl.le.trans hx
  have hu0 : 0 < u := hl.trans_le (hx.trans hu)
  have hz0 : 0 < zeta3 := lt_of_lt_of_le zero_lt_one zeta3_one
  have hRlo : (4/15:ℝ)*x^3 ≤ x^3/(3*zeta3) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_left zeta3_upper (show 0 ≤ x^3 by positivity)
    linarith only [h]
  have hRhi : x^3/(3*zeta3) ≤ x^3/3 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_left zeta3_one (show 0 ≤ x^3 by positivity)
    linarith only [h]
  rw [abs_le]
  constructor
  · have h1 : x^2 * (S/u^2) ≤ S := by
      have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hu 2)
        (show 0 ≤ S/u^2 by positivity)
      rwa [show u^2*(S/u^2)=S by field_simp] at h2
    have h3 : x/3-S/u^2 ≤ (47/48:ℝ) := by linarith only [hu,hmin]
    nlinarith only [h1,hRhi,mul_le_mul_of_nonneg_left h3 (sq_nonneg x)]
  · linarith only [hRlo,hmax,pow_le_pow_left₀ hl.le hx 2,pow_le_pow_left₀ hl.le hx 3]

private theorem jordan_small (x : ℝ) (hx : 1 ≤ x) (hsmall : x < 4) :
    |(∑ n ∈ Icc 1 ⌊x⌋₊, (jordan n:ℝ)) - x^3/(3*zeta3)| ≤ (47/48:ℝ)*x^2 := by
  let m := ⌊x⌋₊
  have hx0 : 0 ≤ x := by linarith
  have hm1 : 1 ≤ m := (Nat.le_floor_iff hx0).mpr (by norm_num; exact hx)
  have hm4 : m < 4 := (Nat.floor_lt hx0).mpr (by norm_num; exact hsmall)
  have hml : (m:ℝ) ≤ x := Nat.floor_le hx0
  have hmu : x ≤ (m:ℝ)+1 := (Nat.lt_floor_add_one x).le
  change |(∑ n ∈ Icc 1 m, (jordan n:ℝ)) - x^3/(3*zeta3)| ≤ _
  have j1 : jordan 1 = 1 := by norm_num [jordan,Nat.divisors_one]
  have j2 : jordan 2 = 3 := by
    rw [jordan,show (2:ℕ).divisors = {1,2} by decide,
      sum_insert (by decide),sum_singleton,moebius_apply_prime Nat.prime_two]
    norm_num
  have j3 : jordan 3 = 8 := by
    rw [jordan,show (3:ℕ).divisors = {1,3} by decide,
      sum_insert (by decide),sum_singleton,moebius_apply_prime Nat.prime_three]
    norm_num
  interval_cases m
  · rw [show Icc 1 1 = ({1}:Finset ℕ) by decide,sum_singleton,j1]
    norm_num at hml hmu ⊢
    exact jordan_on_interval (l := 1) (u := 2) (by norm_num) hml hmu
      (by norm_num) (by norm_num) (by norm_num)
  · rw [show Icc 1 2 = ({1,2}:Finset ℕ) by decide,
      sum_insert (by decide),sum_singleton,j1,j2]
    norm_num at hml hmu ⊢
    exact jordan_on_interval (l := 2) (u := 3) (by norm_num) hml hmu
      (by norm_num) (by norm_num) (by norm_num)
  · rw [show Icc 1 3 = ({1,2,3}:Finset ℕ) by decide,
      sum_insert (by decide),sum_insert (by decide),sum_singleton,j1,j2,j3]
    norm_num at hml hmu ⊢
    exact jordan_on_interval (l := 3) (u := 4) (by norm_num) hml hmu
      (by norm_num) (by norm_num) (by norm_num)

private theorem jordan_all (x : ℝ) (hx : 1 ≤ x) :
    |(∑ n ∈ Icc 1 ⌊x⌋₊, (jordan n:ℝ)) - x^3/(3*zeta3)| ≤ (47/48:ℝ)*x^2 := by
  by_cases h : 4 ≤ x
  · exact jordan_large x h
  · exact jordan_small x hx (lt_of_not_ge h)

theorem target_bound : B12JordanTotientErrorExplicitBound (47/48) := by
  intro x hx
  have h := jordan_all x (by linarith only [hx])
  simpa only [jordan,zeta3,recipPow,Nat.cast_add,Nat.cast_one] using h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
