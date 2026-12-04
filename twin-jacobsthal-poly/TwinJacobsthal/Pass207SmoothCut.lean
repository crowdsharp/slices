import TwinJacobsthal.Pass205GridMass
import TwinJacobsthal.Pass207FactorialAverage

namespace TwinJacobsthal.Pass207
open Pass173 Pass205
open scoped BigOperators
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 6500000

noncomputable def gridWeight (i : ℕ) : ℚ :=
  let s : ℚ := ((i%64:ℕ):ℚ)/64
  1-s*(1-s)*(64/(64+i:ℕ))

private theorem grid_weight_bounds (i : ℕ) : 0≤gridWeight i ∧ gridWeight i≤1 := by
  let s : ℚ := ((i%64:ℕ):ℚ)/64
  let x : ℚ := 64/(64+i:ℕ)
  have hi : i%64<64 := Nat.mod_lt _ (by decide)
  have hs : 0≤s := by unfold s; positivity
  have hs' : s≤1 := by
    apply (div_le_one (by norm_num : (0:ℚ)<64)).mpr
    exact_mod_cast hi.le
  have hx : 0≤x := by unfold x; positivity
  have hx' : x≤1 := by
    apply (div_le_one (by positivity : (0:ℚ)<(64+i:ℕ))).mpr
    exact_mod_cast (show 64≤64+i by omega)
  change 0≤1-s*(1-s)*x ∧ 1-s*(1-s)*x≤1
  have hb := mul_le_mul (mul_le_mul hs' (show 1-s≤1 by linarith only [hs])
    (sub_nonneg.mpr hs') (by norm_num)) hx' hx (by norm_num)
  exact ⟨by linarith only [hb],sub_le_self _ (mul_nonneg (mul_nonneg hs (sub_nonneg.mpr hs')) hx)⟩

noncomputable def atWeight (u : ℕ) (y : ℝ) : ℝ := 1-(y-u)*(1-(y-u))/y

theorem weight_eq_at {N p : ℕ} (hN : 0<N) (hp : 0<p) :
    smoothWeight N p=atWeight (N/p) ((N:ℝ)/p) := by
  have hNR : (0:ℝ)<N := by exact_mod_cast hN
  have hpR : (0:ℝ)<p := by exact_mod_cast hp
  have hEq : (((N%p:ℕ):ℝ)+(p:ℝ)*((N/p:ℕ):ℝ))=N := by exact_mod_cast Nat.mod_add_div N p
  have he : (N:ℝ)/p-((N/p:ℕ):ℝ)=((N%p:ℕ):ℝ)/p := by field_simp [hpR.ne']; linarith only [hEq]
  unfold smoothWeight atWeight
  rw [he]
  field_simp [hpR.ne',hNR.ne']
  ring

private theorem weight_diff_bound {u : ℕ} {x y : ℝ} (hu : 1≤u)
    (hU : (u:ℝ)≤x) (hxy : x≤y) (_hy : y≤(u:ℝ)+1) :
    |atWeight u y-atWeight u x|≤y-x := by
  have huR : (1:ℝ)≤u := by exact_mod_cast hu
  have hx : 0<x := by linarith only [huR,hU]
  have hy₀ : 0<y := hx.trans_le hxy
  let A := (u:ℝ)*((u:ℝ)+1)/(x*y)
  have ha : 0≤A := by unfold A; positivity
  have ha' : A≤2 := by
    apply (div_le_iff₀ (mul_pos hx hy₀)).mpr
    have h := mul_le_mul hU (hU.trans hxy) (by positivity : (0:ℝ)≤u) hx.le
    have hu0 := mul_nonneg (show (0:ℝ)≤u by positivity) (show 0≤(u:ℝ)-1 by linarith only [huR])
    nlinarith only [h,hu0]
  have he : atWeight u y-atWeight u x=(y-x)*(1-A) := by
    unfold atWeight A
    field_simp [hx.ne',hy₀.ne']
    ring
  rw [he,abs_mul,abs_of_nonneg (sub_nonneg.mpr hxy)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨by linarith only [ha'],by linarith only [ha]⟩ : |1-A|≤1) (sub_nonneg.mpr hxy)

private theorem grid_weight_eq_at (i : ℕ) : (gridWeight i:ℝ)=atWeight ((64+i)/64) (((64+i:ℕ):ℝ)/64) := by
  have hmod : (64+i)%64=i%64 := by omega
  have h : (((64+i:ℕ):ℝ)/64-(((64+i)/64:ℕ):ℝ))=((i%64:ℕ):ℝ)/64 := by
    have h' := Nat.mod_add_div (64+i) 64
    rw [hmod] at h'
    have hR : ((i%64:ℕ):ℝ)+64*(((64+i)/64:ℕ):ℝ)=((64+i:ℕ):ℝ) := by exact_mod_cast h'
    linarith only [hR]
  unfold gridWeight atWeight
  push_cast
  simp only [Nat.cast_add,Nat.cast_ofNat] at h
  rw [h]
  field_simp

private theorem approximate_weight {N p : ℕ} (hp : 0<p) (hpN : p≤N) :
    let n := ⌊64*((N:ℝ)/p)⌋₊
    let i := min 1024 (n-64)
    |smoothWeight N p-(gridWeight i:ℝ)|≤1/64 := by
  let y := (N:ℝ)/p
  let n := ⌊64*y⌋₊
  have hN : 0<N := hp.trans_le hpN
  have hpR : (0:ℝ)<p := by exact_mod_cast hp
  have hy : 1≤y := (le_div_iff₀ hpR).mpr (by simpa using (show (p:ℝ)≤N by exact_mod_cast hpN))
  have hn : 64≤n := Nat.le_floor (by norm_num; linarith only [hy])
  have hlo : (n:ℝ)≤64*y := Nat.floor_le (by positivity)
  have hhi : 64*y<(n:ℝ)+1 := Nat.lt_floor_add_one _
  have hq : n/64=N/p := by
    unfold n y
    rw [← Nat.floor_div_natCast,show (64:ℝ)*((N:ℝ)/p)/((64:ℕ):ℝ)=(N:ℝ)/p by norm_num,
      Nat.floor_div_natCast,Nat.floor_natCast]
  change |smoothWeight N p-(gridWeight (min 1024 (n-64)):ℝ)|≤1/64
  by_cases h : 1024≤n-64
  · have hy' : 17≤y := by
      have hR : (1088:ℝ)≤n := by exact_mod_cast (show 1088≤n by omega)
      linarith only [hlo,hR]
    rw [min_eq_left h,show (gridWeight 1024:ℝ)=1 by norm_num [gridWeight],weight_eq_at hN hp]
    change |atWeight (N/p) y-1|≤1/64
    unfold atWeight
    let s := y-((N/p:ℕ):ℝ)
    have hEq : s=((N%p:ℕ):ℝ)/p := by
      have hm : (((N%p:ℕ):ℝ)+(p:ℝ)*((N/p:ℕ):ℝ))=N := by exact_mod_cast Nat.mod_add_div N p
      unfold s y
      field_simp [hpR.ne']
      linarith only [hm]
    have hs : 0≤s := by rw [hEq]; positivity
    have hs' : s≤1 := by
      rw [hEq]
      exact (div_le_one hpR).mpr (by exact_mod_cast (Nat.mod_lt N hp).le)
    change |1-s*(1-s)/y-1|≤1/64
    rw [show (1:ℝ)-s*(1-s)/y-1= -(s*(1-s)/y) by ring,abs_neg,
      abs_of_nonneg (div_nonneg (mul_nonneg hs (sub_nonneg.mpr hs')) (by linarith only [hy]))]
    apply (div_le_iff₀ (by linarith only [hy] : 0<y)).mpr
    nlinarith only [sq_nonneg (s-1/2),hy']
  · have hidx : n-64≤1024 := by omega
    rw [min_eq_right hidx,weight_eq_at hN hp,grid_weight_eq_at,
      show 64+(n-64)=n by omega,hq]
    let x := (n:ℝ)/64
    have hx : x≤y := by unfold x; linarith only [hlo]
    have hy₀ : y< x+1/64 := by unfold x; linarith only [hhi]
    have hu : 1≤N/p := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hpN)
    have hfloor : ⌊y⌋₊=N/p := by unfold y; simp [Nat.floor_div_natCast]
    have hyU : y≤((N/p:ℕ):ℝ)+1 := by rw [← hfloor]; exact (Nat.lt_floor_add_one y).le
    have hxU : ((N/p:ℕ):ℝ)≤x := by
      have hD : (((n/64:ℕ):ℝ))*64≤n := by exact_mod_cast Nat.div_mul_le_self n 64
      rw [hq] at hD
      unfold x
      linarith only [hD]
    exact (weight_diff_bound hu hxU hx hyU).trans (by linarith only [hy₀])

private noncomputable def approx (N : ℕ) : ℝ :=
  (∑ p ∈ (N+1).primesBelow,
    (gridWeight (min 1024 (⌊64*((N:ℝ)/p)⌋₊-64)):ℝ)*Real.log p)

noncomputable def smoothSum (N : ℕ) : ℝ :=
  ∑ p ∈ (N+1).primesBelow, smoothWeight N p*Real.log p

/-- A finite stair-step weight can be summed using the prime masses at its
breakpoints. -/
theorem grid_staircase_sum (N : ℕ) {q : ℕ} (hq : 0<q) (steps : ℕ) (w : ℕ → ℝ) :
    (∑ p ∈ (N+1).primesBelow, w (min steps (⌊(q:ℝ)*((N:ℝ)/p)⌋₊-q))*Real.log p) =
      w 0*Pass100.primeLogBefore (N+1)+
        ∑ i ∈ Finset.range steps, (w (i+1)-w i)*gridTheta N q (q+i+1) := by
  let P := (N+1).primesBelow
  let f (i p : ℕ) : ℝ := if q+i+1≤⌊(q:ℝ)*((N:ℝ)/p)⌋₊ then 1 else 0
  have hp (p : ℕ) (hp : p∈P) :
      w (min steps (⌊(q:ℝ)*((N:ℝ)/p)⌋₊-q)) = w 0+
        ∑ i ∈ Finset.range steps, (w (i+1)-w i)*f i p := by
    let n := ⌊(q:ℝ)*((N:ℝ)/p)⌋₊
    let m := min steps (n-q)
    have hn : q≤n := Nat.le_floor (by
      have h₁ := (Nat.mem_primesBelow.mp hp).1
      have hp0 : (0:ℝ)<p := by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.pos
      have hN : (p:ℝ)≤N := by exact_mod_cast (show p≤N by omega)
      have hh : (1:ℝ)≤(N:ℝ)/p := (le_div_iff₀ hp0).mpr (by simpa using hN)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg q))
    change w m=w 0+∑ i ∈ Finset.range steps, (w (i+1)-w i)*(if q+i+1≤n then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero,← Finset.sum_filter]
    have hset : (Finset.range steps).filter (fun i => q+i+1≤n)=Finset.range m := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_range,m,lt_min_iff]
      omega
    rw [hset,Finset.sum_range_sub]
    ring
  change (∑ p ∈ P, w (min steps (⌊(q:ℝ)*((N:ℝ)/p)⌋₊-q))*Real.log (p:ℝ)) = _
  rw [Finset.sum_congr rfl (fun (p : ℕ) hp' => congrArg (fun v : ℝ => v*Real.log (p:ℝ)) (hp p hp'))]
  simp only [add_mul,Finset.sum_add_distrib,← Finset.mul_sum,Pass100.primeLogBefore]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_assoc,← Finset.mul_sum]
  exact congrArg (fun x : ℝ => (w (i+1)-w i)*x)
    (grid_indicator_sum (N:=N) (q:=q) (d:=q+i+1) hq (by omega))

private theorem approx_graph (N : ℕ) : approx N = Pass100.primeLogBefore (N+1)+
    ∑ i ∈ Finset.range 1024, ((gridWeight (i+1):ℝ)-(gridWeight i:ℝ))*gridTheta N 64 (64+i+1) := by
  have h := grid_staircase_sum N (q:=64) (by decide) 1024 (fun i => (gridWeight i:ℝ))
  simpa only [approx,Nat.cast_ofNat,show (gridWeight 0:ℝ)=1 by norm_num [gridWeight],one_mul] using h

private theorem approx_comparison {N : ℕ} :
    approx N-Pass100.primeLogBefore (N+1)/64≤smoothSum N ∧
      smoothSum N≤approx N+Pass100.primeLogBefore (N+1)/64 := by
  let P := (N+1).primesBelow
  have hterm (p : ℕ) (hp : p∈P) := abs_le.mp (approximate_weight (Nat.prime_of_mem_primesBelow hp).pos
    (Nat.lt_succ_iff.mp (Nat.mem_primesBelow.mp hp).1))
  have hlog (p : ℕ) (hp : p∈P) : 0≤Real.log (p:ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_le)
  have hL := Finset.sum_le_sum (s:=P) (fun p hp => mul_le_mul_of_nonneg_right (hterm p hp).1 (hlog p hp))
  have hU := Finset.sum_le_sum (s:=P) (fun p hp => mul_le_mul_of_nonneg_right (hterm p hp).2 (hlog p hp))
  simp only [sub_mul,Finset.sum_sub_distrib,neg_mul,Finset.sum_neg_distrib,← Finset.mul_sum] at hL hU
  change -((1/64:ℝ)*Pass100.primeLogBefore (N+1))≤smoothSum N-approx N at hL
  change smoothSum N-approx N≤(1/64:ℝ)*Pass100.primeLogBefore (N+1) at hU
  exact ⟨by linarith only [hL],by linarith only [hU]⟩

noncomputable def coefficient (i : ℕ) : ℚ := gridWeight (i+1)-gridWeight i

private noncomputable def termBound (up : Bool) (i : ℕ) : ℚ :=
  let c := coefficient i
  c*(64/(64+i+1:ℕ))*(
    if up == decide (0≤c) then 10157143/10000000 else 393713/400000)

private theorem term_comparison {N : ℕ} (hN : 812≤Real.log (N:ℝ)) {i : ℕ} (hi : i<1024) :
    (N:ℝ)*(termBound false i:ℝ)-1≤(coefficient i:ℝ)*gridTheta N 64 (64+i+1) ∧
      (coefficient i:ℝ)*gridTheta N 64 (64+i+1)≤(N:ℝ)*(termBound true i:ℝ)+1 := by
  have h := grid_mass_enclosure (q:=64) (d:=64+i+1) hN (by decide) (by omega) (by omega)
  have hw (j : ℕ) : 0≤(gridWeight j:ℝ) ∧ (gridWeight j:ℝ)≤1 :=
    ⟨by exact_mod_cast (grid_weight_bounds j).1,by exact_mod_cast (grid_weight_bounds j).2⟩
  have hc₀ : -(1:ℝ)≤(coefficient i:ℝ) ∧ (coefficient i:ℝ)≤1 := by
    simp only [coefficient,Rat.cast_sub]
    exact ⟨by linarith only [(hw i).2,(hw (i+1)).1],by linarith only [(hw i).1,(hw (i+1)).2]⟩
  have hcast (a : ℚ) : (N:ℝ)*((coefficient i*(64/(64+i+1:ℕ))*a:ℚ):ℝ) =
      (coefficient i:ℝ)*(a:ℝ)*gridCut N 64 (64+i+1) := by
    simp only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,gridCut]
    ring
  by_cases hc : 0≤coefficient i
  · have hC : 0≤(coefficient i:ℝ) := by exact_mod_cast hc
    simp only [termBound,decide_eq_true_eq.mpr hc,show (false == true)=false by decide,show (true == true)=true by decide,
      Bool.false_eq_true,if_false,if_true,hcast,
      Rat.cast_div,Rat.cast_ofNat]
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left h.1 hC,hc₀.2],
      by linarith only [mul_le_mul_of_nonneg_left h.2 hC]⟩
  · have hC : (coefficient i:ℝ)≤0 := by exact_mod_cast (le_of_not_ge hc)
    simp only [termBound,decide_eq_false_iff_not.mpr hc,show (true == false)=false by decide,show (false == false)=true by decide,
      Bool.false_eq_true,if_false,if_true,hcast,
      Rat.cast_div,Rat.cast_ofNat]
    exact ⟨by linarith only [mul_le_mul_of_nonpos_left h.2 hC],
      by linarith only [mul_le_mul_of_nonpos_left h.1 hC,hc₀.1]⟩

private theorem lower_certificate : (88489/100000:ℚ)≤
    393713/400000+(∑ i ∈ Finset.range 1024, termBound false i)-10157143/10000000/64 := by
  decide +kernel

private theorem upper_certificate :
    (10157143/10000000:ℚ)+(∑ i ∈ Finset.range 1024, termBound true i)+10157143/10000000/64≤96280/100000 := by
  decide +kernel

/-- The averaged rounding mass has a narrower enclosure than the original
fractional-part sum. -/
theorem smooth_mass_bounds {N : ℕ} (hN : 812≤Real.log (N:ℝ)) :
    (88489/100000:ℝ)*N-1024≤smoothSum N ∧ smoothSum N≤(96280/100000:ℝ)*N+1024 := by
  have hθ := chebyshev_enclosure (N:=N) (by linarith only [hN])
  obtain ⟨hL,hU⟩ := approx_comparison (N:=N)
  rw [approx_graph] at hL hU
  have ha := Finset.sum_le_sum (s:=Finset.range 1024) (fun i hi => (term_comparison hN (Finset.mem_range.mp hi)).1)
  have hb := Finset.sum_le_sum (s:=Finset.range 1024) (fun i hi => (term_comparison hN (Finset.mem_range.mp hi)).2)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Rat.cast_sum,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_ofNat,mul_one] at ha hb
  have hc := mul_le_mul_of_nonneg_right ((Rat.cast_le (K:=ℝ)).mpr lower_certificate) (Nat.cast_nonneg (α:=ℝ) N)
  have hd := mul_le_mul_of_nonneg_right ((Rat.cast_le (K:=ℝ)).mpr upper_certificate) (Nat.cast_nonneg (α:=ℝ) N)
  push_cast at hc hd
  rw [Rat.cast_sum] at ha hb
  simp only [coefficient,Rat.cast_sub] at ha hb
  exact ⟨by nlinarith only [ha,hL,hc,hθ.1,hθ.2],by nlinarith only [hb,hU,hd,hθ.2]⟩

end
end TwinJacobsthal.Pass207
