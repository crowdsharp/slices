import TwinJacobsthal.Pass200PrimeBands
import TwinJacobsthal.Pass212MobiusResidues
import BrunTitchmarsh.SharpGlobalBounds
import Pass110.LogBounds

namespace TwinJacobsthal.Pass212
open Pass168 Pass173
open scoped BigOperators
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

theorem exp_log_floor : (100000000:ℝ)≤Real.exp (37/2) := by
  have h := Real.sum_le_exp_of_nonneg (x:=(37/2:ℝ)) (by norm_num) 32
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]

theorem index_at_log_floor {N : ℕ} (h : 37/2≤Real.log (N:ℝ)) :
    100000000≤N := by
  have hp : (0:ℝ)<N := by
    by_contra! hN
    have hz : (N:ℝ)=0 := le_antisymm hN (Nat.cast_nonneg _)
    rw [hz,Real.log_zero] at h
    norm_num at h
  exact_mod_cast exp_log_floor.trans ((Real.le_log_iff_exp_le hp).mp h)

/-- Use the strongest applicable short-interval prime-count estimate in
each range of quotients. -/
private theorem band_mass_of_endpoint {N u e : ℕ} {A C : ℝ}
    (short : Bool) (hN : 37/2≤Real.log (N:ℝ)) (hu : 0<u)
    (hu' : u+1≤e) (he : e≤10241) (hA : Real.log (e:ℝ)≤A) (hC : 2≤C)
    (hY : (if short then (0:ℝ) else 4)<37/2-2*A)
    (hSlope : 2*(37/2-A)≤C*(37/2-2*A+(if short then 13/10 else 969/400))) :
    bandMass N u≤C*N/((u:ℝ)*(u+1)) := by
  let k : ℝ := if short then 13/10 else 969/400
  let x : ℝ := (N:ℝ)/((u:ℝ)+1)
  let y : ℝ := (N:ℝ)/((u:ℝ)*(u+1))
  have hn := index_at_log_floor hN
  have hnR : (100000000:ℝ)≤N := by exact_mod_cast hn
  have hp : (0:ℝ)<N := by linarith only [hnR]
  have huR : (0:ℝ)<u := by exact_mod_cast hu
  have hu1 : (0:ℝ)<(u:ℝ)+1 := by positivity
  have hxy : x+y=(N:ℝ)/u := by
    unfold x y
    field_simp [huR.ne',hu1.ne']
    <;> ring
  have hx : 5≤x := by
    apply (le_div_iff₀ hu1).mpr
    have hh : (u:ℝ)+1≤10241 := by exact_mod_cast (hu'.trans he)
    linarith only [hnR,hh]
  have hy : 0<y := by unfold y; positivity
  have hlogx : Real.log (x+y) = Real.log (N:ℝ)-Real.log (u:ℝ) := by
    rw [hxy,Real.log_div hp.ne' huR.ne']
  have hlogy : Real.log y = Real.log (N:ℝ)-Real.log (u:ℝ)-Real.log ((u:ℝ)+1) := by
    unfold y
    rw [Real.log_div hp.ne' (mul_pos huR hu1).ne',Real.log_mul huR.ne' hu1.ne']
    ring
  have hl₁ := (Real.log_le_log hu1 (by exact_mod_cast hu')).trans hA
  have hl₀ := (Real.log_le_log huR (by linarith only [])).trans hl₁
  have hly : (if short then (0:ℝ) else 4)<Real.log y := by
    linarith only [hY,hlogy,hN,hl₀,hl₁]
  have hy0 : 0<Real.log y := by
    have h : (0:ℝ)≤(if short then (0:ℝ) else 4) := by cases short <;> norm_num
    exact h.trans_lt hly
  have hk : 0<k := by cases short <;> norm_num [k]
  have hden : 0<Real.log y+k := add_pos hy0 hk
  have hFac : 2*Real.log (x+y)≤C*(Real.log y+k) := by
    have h₁ := mul_le_mul_of_nonneg_left hN (show 0≤C-2 from sub_nonneg.mpr hC)
    have h₂ := mul_le_mul_of_nonneg_left hl₀ (show 0≤C-2 from sub_nonneg.mpr hC)
    have h₃ := mul_le_mul_of_nonneg_left hl₁ (show 0≤C by linarith only [hC])
    change 2*(37/2-A)≤C*(37/2-2*A+k) at hSlope
    rw [hlogx,hlogy]
    nlinarith only [h₁,h₂,h₃,hSlope]
  have hcount : BrunTitchmarsh.intervalPrimeCount x y≤2*y/(Real.log y+k) := by
    cases short
    · have h4 : 4<Real.log y := hly
      have hE := Real.sum_le_exp_of_nonneg (x:=(4:ℝ)) (by norm_num) 8
      norm_num [Finset.sum_range_succ,Nat.factorial] at hE
      have h50 : 50<y := by
        have hBound := (Real.le_log_iff_exp_le hy).mp h4.le
        linarith only [hE,hBound]
      exact (BrunTitchmarsh.primeCounting_24225_all_lengths (by linarith only [hx]) h50).le
    · have hy1 : 1<y := (Real.log_pos_iff hy.le).mp hy0
      have hK : k≤BrunTitchmarsh.twinSharpConstant := by
        norm_num [k,BrunTitchmarsh.twinSharpConstant]
        linarith only [Real.log_two_lt_d9]
      exact (BrunTitchmarsh.primeCounting_twin_sharp hx hy1).le.trans
        (div_le_div_of_nonneg_left (by positivity) hden (by linarith only [hK]))
  have hnon : 0≤Real.log (x+y) :=
    Real.log_nonneg (by linarith only [hx,hy])
  apply Pass200.band_mass_of_count_bound hu
  change BrunTitchmarsh.intervalPrimeCount x y * Real.log (x+y)≤_
  refine (mul_le_mul_of_nonneg_right hcount hnon).trans ?_
  calc
    _ = (2*Real.log (x+y)/(Real.log y+k))*y := by ring
    _ ≤ C*y := mul_le_mul_of_nonneg_right ((div_le_iff₀ hden).mpr hFac) hy.le
    _ = _ := by unfold y; ring

private theorem sum_blocks (f : ℕ → ℝ) (w n : ℕ) :
    (∑ b ∈ Finset.range n, ∑ j ∈ Finset.range w, f (w*b+j)) =
      ∑ i ∈ Finset.range (w*n), f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add]

/-- The rectangular certificate layout enumerates the indicated quotient
once, so the double sum is exactly the prime sum over those quotients. -/
private theorem exact_short_band_sum (N : ℕ) (err : ℕ → ℝ) :
    (∑ b ∈ Finset.range 160, ∑ j ∈ Finset.range 64,
      let u := 64*b+1+j
      if u < 10240 then err u * bandMass N u else 0) =
    ∑ p ∈ (N+1).primesBelow.filter (fun p => N/p < 10240), err (N/p) * Real.log p := by
  let P := (N+1).primesBelow
  let f (i : ℕ) : ℝ := if i+1 < 10240 then err (i+1) * bandMass N (i+1) else 0
  have he : (∑ b ∈ Finset.range 160, ∑ j ∈ Finset.range 64,
      let u := 64*b+1+j
      if u < 10240 then err u * bandMass N u else 0) =
      ∑ i ∈ Finset.range 10240, f i := by
    rw [← sum_blocks f 64 160]
    simp only [f, Nat.add_right_comm]
  rw [he]
  let I := Finset.range 10240
  have hf := Finset.sum_fiberwise_eq_sum_filter P I (fun p => N/p) (fun p => err (N/p)*Real.log (p:ℝ))
  simp only [I, Finset.mem_range] at hf
  rw [← hf]
  have hb (u : ℕ) :
      (∑ p ∈ P.filter (fun p => N/p=u), err (N/p)*Real.log (p:ℝ)) = err u*bandMass N u := by
    rw [bandMass,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [(Finset.mem_filter.mp hp).2]
  simp_rw [hb]
  have hzero : bandMass N 0 = 0 := by
    unfold bandMass
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨hmem,hquot⟩ := Finset.mem_filter.mp hp
    have hpN : p ≤ N := Nat.lt_succ_iff.mp (Nat.mem_primesBelow.mp hmem).1
    have hq : 1 ≤ N/p := (Nat.le_div_iff_mul_le (Nat.prime_of_mem_primesBelow hmem).pos).mpr
      (by simpa using hpN)
    omega
  have hshift := Finset.sum_range_succ' (fun u => err u * bandMass N u) 10239
  rw [hzero,mul_zero,add_zero] at hshift
  rw [hshift,show (10240:ℕ)=10239+1 by rfl,Finset.sum_range_succ]
  have hlast : f 10239 = 0 := by simp [f]
  rw [hlast,add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  simp [f, show i+1 < 10240 by omega]

/-- All remaining prime terms lie below the exact cutoff `N / 10240`. -/
private theorem short_quotient_tail_finset (N : ℕ) :
    (N+1).primesBelow.filter (fun p => 10240 ≤ N/p) =
      (N/10240+1).primesBelow := by
  ext p
  simp only [Finset.mem_filter, Nat.mem_primesBelow,Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨_,hp⟩,hq⟩
    have hm := (Nat.le_div_iff_mul_le hp.pos).mp hq
    exact ⟨(Nat.le_div_iff_mul_le (by decide : 0 < 10240)).mpr (by rwa [Nat.mul_comm]),hp⟩
  · rintro ⟨hpN,hp⟩
    have hm := (Nat.le_div_iff_mul_le (by decide : 0 < 10240)).mp hpN
    exact ⟨⟨hpN.trans (Nat.div_le_self _ _),hp⟩,
      (Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [Nat.mul_comm])⟩


private noncomputable def signedSpan (N a n : ℕ) : ℝ :=
  ∑ b ∈ Finset.range n, ∑ j ∈ Finset.range 64,
    let u := 64*(a+b)+1+j
    if u<10240 then ((mobiusStep u:ℝ)-1)*bandMass N u else 0

private theorem signed_span_add (N a m n : ℕ) :
    signedSpan N a (m+n)=signedSpan N a m+signedSpan N (a+m) n := by
  simp only [signedSpan,Finset.sum_range_add,Nat.add_assoc]

private theorem span_cap {N a n : ℕ} {C : ℝ} (hC : 0≤C)
    (hBand : ∀ u : ℕ, 64*a<u → u≤64*(a+n) → u<10240 →
      bandMass N u≤C*N/((u:ℝ)*(u+1))) (err : ℕ → ℝ) (cost : ℕ → ℕ) {budget : ℕ}
    (hErr : ∀ u, 0<u → u<10240 → err u≤(cost u:ℝ)*(u:ℝ)*(u+1)/10^12)
    (hCap : (∑ b ∈ Finset.range n,blockSum cost (a+b))≤budget) :
    (∑ b ∈ Finset.range n, ∑ j ∈ Finset.range 64,
      let u := 64*(a+b)+1+j
      if u<10240 then err u*bandMass N u else 0)≤(budget:ℝ)*(C*N/10^12) := by
  have hterm (b j : ℕ) (hb : b<n) (hj : j<64) :
      (let u := 64*(a+b)+1+j
       if u<10240 then err u*bandMass N u else 0) ≤
      (cost (64*(a+b)+1+j):ℝ)*(C*N/10^12) := by
    let u := 64*(a+b)+1+j
    change (if u<10240 then err u*bandMass N u else 0)≤_
    have ha : 64*a<u := by dsimp [u]; omega
    have htop : u≤64*(a+n) := by dsimp [u]; omega
    split_ifs with h
    · have hpos : 0<(u:ℝ)*(u+1) := mul_pos (by exact_mod_cast (show 0<u by omega)) (by positivity)
      calc
        _ ≤ ((cost u:ℝ)*(u:ℝ)*(u+1)/10^12)*bandMass N u :=
          mul_le_mul_of_nonneg_right (hErr u (by omega) h) (bandMass_nonneg N u)
        _ ≤ ((cost u:ℝ)*(u:ℝ)*(u+1)/10^12)*(C*N/((u:ℝ)*(u+1))) :=
          mul_le_mul_of_nonneg_left (hBand u ha htop h) (by positivity)
        _ = _ := by field_simp [hpos.ne']; ring
    · positivity
  have hsum := Finset.sum_le_sum (s:=Finset.range n)
    (fun b hb => Finset.sum_le_sum (s:=Finset.range 64)
      (fun j hj => hterm b j (Finset.mem_range.mp hb) (Finset.mem_range.mp hj)))
  simp only [← Finset.sum_mul,← Nat.cast_sum] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hCap) (by positivity))

private theorem signed_span_cap {N a n p q : ℕ} {C : ℝ}
    (hC : 0≤C)
    (hBand : ∀ u : ℕ,64*a<u → u≤64*(a+n) → u<10240 →
      bandMass N u≤C*N/((u:ℝ)*(u+1))) (h : DiscrepancySpan a n p q) :
    -(q:ℝ)*(C*N/10^12)≤signedSpan N a n ∧ signedSpan N a n≤(p:ℝ)*(C*N/10^12) := by
  have hp := span_cap hC hBand (fun u => (mobiusStep u:ℝ)-1) posTermScaled
    (fun u hu hv => by
      have h := (Rat.cast_le (K:=ℝ)).mpr (positive_step_discrepancy_le hu (by omega : u<16384))
      push_cast at h
      exact h) h.posBound
  have hq := span_cap hC hBand (fun u => 1-(mobiusStep u:ℝ)) negTermScaled
    (fun u hu hv => by
      have h := (Rat.cast_le (K:=ℝ)).mpr (negative_step_discrepancy_le hu (by omega : u<16384))
      push_cast at h
      exact h) h.negBound
  have hneg (u : ℕ) :
      (if u<10240 then (1-(mobiusStep u:ℝ))*bandMass N u else 0) =
        -(if u<10240 then ((mobiusStep u:ℝ)-1)*bandMass N u else 0) := by
    split_ifs <;> ring
  simp_rw [hneg,Finset.sum_neg_distrib] at hq
  exact ⟨by unfold signedSpan; linarith only [hq],hp⟩

private theorem data_0 : DiscrepancySpan 0 3 966612004 885664427 :=
  (join_discrepancy_span (discrepancy_span_one mobius_block_000)
      (join_discrepancy_span (discrepancy_span_one mobius_block_001)
      (discrepancy_span_one mobius_block_002)))

private theorem signed_span_0 {N : ℕ} (hN : 37/2≤Real.log (N:ℝ)) :
    -(225844428885:ℝ)*N/10^14≤signedSpan N 0 3 ∧
      signedSpan N 0 3≤(246486061020:ℝ)*N/10^14 := by
  have hL : Real.log (193:ℝ)≤(5264/1000:ℝ) :=
    (Subcubic.Pass110.log_bounds 193 (by decide)).2.trans
      (by
        have h : Subcubic.Pass110.upperLog 193≤(5264/1000:ℚ) := by decide +kernel
        simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr h)
  have h := signed_span_cap (C:=255/100) (by norm_num)
    (fun u hu hu' _ => band_mass_of_endpoint (e:=193) false hN
      (by omega) (by omega) (by decide) hL (by norm_num) (by norm_num) (by norm_num)) data_0
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

private theorem data_3 : DiscrepancySpan 3 1 1438596057 2091374255 :=
  (discrepancy_span_one mobius_block_003)

private theorem signed_span_3 {N : ℕ} (hN : 37/2≤Real.log (N:ℝ)) :
    -(552122803320:ℝ)*N/10^14≤signedSpan N 3 1 ∧
      signedSpan N 3 1≤(379789359048:ℝ)*N/10^14 := by
  have hL : Real.log (257:ℝ)≤(5551/1000:ℝ) :=
    (Subcubic.Pass110.log_bounds 257 (by decide)).2.trans
      (by
        have h : Subcubic.Pass110.upperLog 257≤(5551/1000:ℚ) := by decide +kernel
        simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr h)
  have h := signed_span_cap (C:=264/100) (by norm_num)
    (fun u hu hu' _ => band_mass_of_endpoint (e:=257) false hN
      (by omega) (by omega) (by decide) hL (by norm_num) (by norm_num) (by norm_num)) data_3
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

private theorem data_4 : DiscrepancySpan 4 2 1542450817 1070535054 :=
  (join_discrepancy_span (discrepancy_span_one mobius_block_004)
      (discrepancy_span_one mobius_block_005))

private theorem signed_span_4 {N : ℕ} (hN : 37/2≤Real.log (N:ℝ)) :
    -(298679280066:ℝ)*N/10^14≤signedSpan N 4 2 ∧
      signedSpan N 4 2≤(430343777943:ℝ)*N/10^14 := by
  have hL : Real.log (385:ℝ)≤(5955/1000:ℝ) :=
    (Subcubic.Pass110.log_bounds 385 (by decide)).2.trans
      (by
        have h : Subcubic.Pass110.upperLog 385≤(5955/1000:ℚ) := by decide +kernel
        simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr h)
  have h := signed_span_cap (C:=279/100) (by norm_num)
    (fun u hu hu' _ => band_mass_of_endpoint (e:=385) false hN
      (by omega) (by omega) (by decide) hL (by norm_num) (by norm_num) (by norm_num)) data_4
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

private theorem data_6 : DiscrepancySpan 6 2 657465837 425183177 :=
  (join_discrepancy_span (discrepancy_span_one mobius_block_006)
      (discrepancy_span_one mobius_block_007))

private theorem signed_span_6 {N : ℕ} (hN : 37/2≤Real.log (N:ℝ)) :
    -(123728304507:ℝ)*N/10^14≤signedSpan N 6 2 ∧
      signedSpan N 6 2≤(191322558567:ℝ)*N/10^14 := by
  have hL : Real.log (513:ℝ)≤(6242/1000:ℝ) :=
    (Subcubic.Pass110.log_bounds 513 (by decide)).2.trans
      (by
        have h : Subcubic.Pass110.upperLog 513≤(6242/1000:ℚ) := by decide +kernel
        simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr h)
  have h := signed_span_cap (C:=291/100) (by norm_num)
    (fun u hu hu' _ => band_mass_of_endpoint (e:=513) false hN
      (by omega) (by omega) (by decide) hL (by norm_num) (by norm_num) (by norm_num)) data_6
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

private theorem data_8 : DiscrepancySpan 8 4 499032704 512094547 :=
  (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_008)
      (discrepancy_span_one mobius_block_009))
      (join_discrepancy_span (discrepancy_span_one mobius_block_010)
      (discrepancy_span_one mobius_block_011)))

private theorem signed_span_8 {N : ℕ} (hN : 37/2≤Real.log (N:ℝ)) :
    -(159261404117:ℝ)*N/10^14≤signedSpan N 8 4 ∧
      signedSpan N 8 4≤(155199170944:ℝ)*N/10^14 := by
  have hL : Real.log (769:ℝ)≤(6647/1000:ℝ) :=
    (Subcubic.Pass110.log_bounds 769 (by decide)).2.trans
      (by
        have h : Subcubic.Pass110.upperLog 769≤(6647/1000:ℚ) := by decide +kernel
        simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr h)
  have h := signed_span_cap (C:=311/100) (by norm_num)
    (fun u hu hu' _ => band_mass_of_endpoint (e:=769) false hN
      (by omega) (by omega) (by decide) hL (by norm_num) (by norm_num) (by norm_num)) data_8
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

private theorem data_12 : DiscrepancySpan 12 4 281526610 338891262 :=
  (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_012)
      (discrepancy_span_one mobius_block_013))
      (join_discrepancy_span (discrepancy_span_one mobius_block_014)
      (discrepancy_span_one mobius_block_015)))

private theorem signed_span_12 {N : ℕ} (hN : 37/2≤Real.log (N:ℝ)) :
    -(111156333936:ℝ)*N/10^14≤signedSpan N 12 4 ∧
      signedSpan N 12 4≤(92340728080:ℝ)*N/10^14 := by
  have hL : Real.log (1025:ℝ)≤(6934/1000:ℝ) :=
    (Subcubic.Pass110.log_bounds 1025 (by decide)).2.trans
      (by
        have h : Subcubic.Pass110.upperLog 1025≤(6934/1000:ℚ) := by decide +kernel
        simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr h)
  have h := signed_span_cap (C:=328/100) (by norm_num)
    (fun u hu hu' _ => band_mass_of_endpoint (e:=1025) false hN
      (by omega) (by omega) (by decide) hL (by norm_num) (by norm_num) (by norm_num)) data_12
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

private theorem data_16 : DiscrepancySpan 16 8 303202514 266123326 :=
  (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_016)
      (discrepancy_span_one mobius_block_017))
      (join_discrepancy_span (discrepancy_span_one mobius_block_018)
      (discrepancy_span_one mobius_block_019)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_020)
      (discrepancy_span_one mobius_block_021))
      (join_discrepancy_span (discrepancy_span_one mobius_block_022)
      (discrepancy_span_one mobius_block_023))))

private theorem signed_span_16 {N : ℕ} (hN : 37/2≤Real.log (N:ℝ)) :
    -(116029770136:ℝ)*N/10^14≤signedSpan N 16 8 ∧
      signedSpan N 16 8≤(132196296104:ℝ)*N/10^14 := by
  have hL : Real.log (1537:ℝ)≤(7339/1000:ℝ) :=
    (Subcubic.Pass110.log_bounds 1537 (by decide)).2.trans
      (by
        have h : Subcubic.Pass110.upperLog 1537≤(7339/1000:ℚ) := by decide +kernel
        simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr h)
  have h := signed_span_cap (C:=436/100) (by norm_num)
    (fun u hu hu' _ => band_mass_of_endpoint (e:=1537) true hN
      (by omega) (by omega) (by decide) hL (by norm_num) (by norm_num) (by norm_num)) data_16
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

private theorem data_24 : DiscrepancySpan 24 8 183771075 192221760 :=
  (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_024)
      (discrepancy_span_one mobius_block_025))
      (join_discrepancy_span (discrepancy_span_one mobius_block_026)
      (discrepancy_span_one mobius_block_027)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_028)
      (discrepancy_span_one mobius_block_029))
      (join_discrepancy_span (discrepancy_span_one mobius_block_030)
      (discrepancy_span_one mobius_block_031))))

private theorem signed_span_24 {N : ℕ} (hN : 37/2≤Real.log (N:ℝ)) :
    -(92074223040:ℝ)*N/10^14≤signedSpan N 24 8 ∧
      signedSpan N 24 8≤(88026344925:ℝ)*N/10^14 := by
  have hL : Real.log (2049:ℝ)≤(7627/1000:ℝ) :=
    (Subcubic.Pass110.log_bounds 2049 (by decide)).2.trans
      (by
        have h : Subcubic.Pass110.upperLog 2049≤(7627/1000:ℚ) := by decide +kernel
        simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr h)
  have h := signed_span_cap (C:=479/100) (by norm_num)
    (fun u hu hu' _ => band_mass_of_endpoint (e:=2049) true hN
      (by omega) (by omega) (by decide) hL (by norm_num) (by norm_num) (by norm_num)) data_24
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

private theorem data_32 : DiscrepancySpan 32 16 119500537 128706254 :=
  (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_032)
      (discrepancy_span_one mobius_block_033))
      (join_discrepancy_span (discrepancy_span_one mobius_block_034)
      (discrepancy_span_one mobius_block_035)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_036)
      (discrepancy_span_one mobius_block_037))
      (join_discrepancy_span (discrepancy_span_one mobius_block_038)
      (discrepancy_span_one mobius_block_039))))
      (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_040)
      (discrepancy_span_one mobius_block_041))
      (join_discrepancy_span (discrepancy_span_one mobius_block_042)
      (discrepancy_span_one mobius_block_043)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_044)
      (discrepancy_span_one mobius_block_045))
      (join_discrepancy_span (discrepancy_span_one mobius_block_046)
      (discrepancy_span_one mobius_block_047)))))

private theorem signed_span_32 {N : ℕ} (hN : 37/2≤Real.log (N:ℝ)) :
    -(72204208494:ℝ)*N/10^14≤signedSpan N 32 16 ∧
      signedSpan N 32 16≤(67039801257:ℝ)*N/10^14 := by
  have hL : Real.log (3073:ℝ)≤(8032/1000:ℝ) :=
    (Subcubic.Pass110.log_bounds 3073 (by decide)).2.trans
      (by
        have h : Subcubic.Pass110.upperLog 3073≤(8032/1000:ℚ) := by decide +kernel
        simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr h)
  have h := signed_span_cap (C:=561/100) (by norm_num)
    (fun u hu hu' _ => band_mass_of_endpoint (e:=3073) true hN
      (by omega) (by omega) (by decide) hL (by norm_num) (by norm_num) (by norm_num)) data_32
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

private theorem data_48 : DiscrepancySpan 48 16 71261859 69847715 :=
  (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_048)
      (discrepancy_span_one mobius_block_049))
      (join_discrepancy_span (discrepancy_span_one mobius_block_050)
      (discrepancy_span_one mobius_block_051)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_052)
      (discrepancy_span_one mobius_block_053))
      (join_discrepancy_span (discrepancy_span_one mobius_block_054)
      (discrepancy_span_one mobius_block_055))))
      (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_056)
      (discrepancy_span_one mobius_block_057))
      (join_discrepancy_span (discrepancy_span_one mobius_block_058)
      (discrepancy_span_one mobius_block_059)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_060)
      (discrepancy_span_one mobius_block_061))
      (join_discrepancy_span (discrepancy_span_one mobius_block_062)
      (discrepancy_span_one mobius_block_063)))))

private theorem signed_span_48 {N : ℕ} (hN : 37/2≤Real.log (N:ℝ)) :
    -(45051776175:ℝ)*N/10^14≤signedSpan N 48 16 ∧
      signedSpan N 48 16≤(45963899055:ℝ)*N/10^14 := by
  have hL : Real.log (4097:ℝ)≤(8320/1000:ℝ) :=
    (Subcubic.Pass110.log_bounds 4097 (by decide)).2.trans
      (by
        have h : Subcubic.Pass110.upperLog 4097≤(8320/1000:ℚ) := by decide +kernel
        simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr h)
  have h := signed_span_cap (C:=645/100) (by norm_num)
    (fun u hu hu' _ => band_mass_of_endpoint (e:=4097) true hN
      (by omega) (by omega) (by decide) hL (by norm_num) (by norm_num) (by norm_num)) data_48
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

private theorem data_64 : DiscrepancySpan 64 32 68765601 66057451 :=
  (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_064)
      (discrepancy_span_one mobius_block_065))
      (join_discrepancy_span (discrepancy_span_one mobius_block_066)
      (discrepancy_span_one mobius_block_067)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_068)
      (discrepancy_span_one mobius_block_069))
      (join_discrepancy_span (discrepancy_span_one mobius_block_070)
      (discrepancy_span_one mobius_block_071))))
      (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_072)
      (discrepancy_span_one mobius_block_073))
      (join_discrepancy_span (discrepancy_span_one mobius_block_074)
      (discrepancy_span_one mobius_block_075)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_076)
      (discrepancy_span_one mobius_block_077))
      (join_discrepancy_span (discrepancy_span_one mobius_block_078)
      (discrepancy_span_one mobius_block_079)))))
      (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_080)
      (discrepancy_span_one mobius_block_081))
      (join_discrepancy_span (discrepancy_span_one mobius_block_082)
      (discrepancy_span_one mobius_block_083)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_084)
      (discrepancy_span_one mobius_block_085))
      (join_discrepancy_span (discrepancy_span_one mobius_block_086)
      (discrepancy_span_one mobius_block_087))))
      (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_088)
      (discrepancy_span_one mobius_block_089))
      (join_discrepancy_span (discrepancy_span_one mobius_block_090)
      (discrepancy_span_one mobius_block_091)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_092)
      (discrepancy_span_one mobius_block_093))
      (join_discrepancy_span (discrepancy_span_one mobius_block_094)
      (discrepancy_span_one mobius_block_095))))))

private theorem signed_span_64 {N : ℕ} (hN : 37/2≤Real.log (N:ℝ)) :
    -(54959799232:ℝ)*N/10^14≤signedSpan N 64 32 ∧
      signedSpan N 64 32≤(57212980032:ℝ)*N/10^14 := by
  have hL : Real.log (6145:ℝ)≤(8725/1000:ℝ) :=
    (Subcubic.Pass110.log_bounds 6145 (by decide)).2.trans
      (by
        have h : Subcubic.Pass110.upperLog 6145≤(8725/1000:ℚ) := by decide +kernel
        simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr h)
  have h := signed_span_cap (C:=832/100) (by norm_num)
    (fun u hu hu' _ => band_mass_of_endpoint (e:=6145) true hN
      (by omega) (by omega) (by decide) hL (by norm_num) (by norm_num) (by norm_num)) data_64
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

private theorem data_96 : DiscrepancySpan 96 32 30204221 29611709 :=
  (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_096)
      (discrepancy_span_one mobius_block_097))
      (join_discrepancy_span (discrepancy_span_one mobius_block_098)
      (discrepancy_span_one mobius_block_099)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_100)
      (discrepancy_span_one mobius_block_101))
      (join_discrepancy_span (discrepancy_span_one mobius_block_102)
      (discrepancy_span_one mobius_block_103))))
      (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_104)
      (discrepancy_span_one mobius_block_105))
      (join_discrepancy_span (discrepancy_span_one mobius_block_106)
      (discrepancy_span_one mobius_block_107)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_108)
      (discrepancy_span_one mobius_block_109))
      (join_discrepancy_span (discrepancy_span_one mobius_block_110)
      (discrepancy_span_one mobius_block_111)))))
      (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_112)
      (discrepancy_span_one mobius_block_113))
      (join_discrepancy_span (discrepancy_span_one mobius_block_114)
      (discrepancy_span_one mobius_block_115)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_116)
      (discrepancy_span_one mobius_block_117))
      (join_discrepancy_span (discrepancy_span_one mobius_block_118)
      (discrepancy_span_one mobius_block_119))))
      (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_120)
      (discrepancy_span_one mobius_block_121))
      (join_discrepancy_span (discrepancy_span_one mobius_block_122)
      (discrepancy_span_one mobius_block_123)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_124)
      (discrepancy_span_one mobius_block_125))
      (join_discrepancy_span (discrepancy_span_one mobius_block_126)
      (discrepancy_span_one mobius_block_127))))))

private theorem signed_span_96 {N : ℕ} (hN : 37/2≤Real.log (N:ℝ)) :
    -(31684528630:ℝ)*N/10^14≤signedSpan N 96 32 ∧
      signedSpan N 96 32≤(32318516470:ℝ)*N/10^14 := by
  have hL : Real.log (8193:ℝ)≤(9013/1000:ℝ) :=
    (Subcubic.Pass110.log_bounds 8193 (by decide)).2.trans
      (by
        have h : Subcubic.Pass110.upperLog 8193≤(9013/1000:ℚ) := by decide +kernel
        simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr h)
  have h := signed_span_cap (C:=1070/100) (by norm_num)
    (fun u hu hu' _ => band_mass_of_endpoint (e:=8193) true hN
      (by omega) (by omega) (by decide) hL (by norm_num) (by norm_num) (by norm_num)) data_96
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

private theorem data_128 : DiscrepancySpan 128 32 19047324 19182425 :=
  (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_128)
      (discrepancy_span_one mobius_block_129))
      (join_discrepancy_span (discrepancy_span_one mobius_block_130)
      (discrepancy_span_one mobius_block_131)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_132)
      (discrepancy_span_one mobius_block_133))
      (join_discrepancy_span (discrepancy_span_one mobius_block_134)
      (discrepancy_span_one mobius_block_135))))
      (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_136)
      (discrepancy_span_one mobius_block_137))
      (join_discrepancy_span (discrepancy_span_one mobius_block_138)
      (discrepancy_span_one mobius_block_139)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_140)
      (discrepancy_span_one mobius_block_141))
      (join_discrepancy_span (discrepancy_span_one mobius_block_142)
      (discrepancy_span_one mobius_block_143)))))
      (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_144)
      (discrepancy_span_one mobius_block_145))
      (join_discrepancy_span (discrepancy_span_one mobius_block_146)
      (discrepancy_span_one mobius_block_147)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_148)
      (discrepancy_span_one mobius_block_149))
      (join_discrepancy_span (discrepancy_span_one mobius_block_150)
      (discrepancy_span_one mobius_block_151))))
      (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_152)
      (discrepancy_span_one mobius_block_153))
      (join_discrepancy_span (discrepancy_span_one mobius_block_154)
      (discrepancy_span_one mobius_block_155)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_156)
      (discrepancy_span_one mobius_block_157))
      (join_discrepancy_span (discrepancy_span_one mobius_block_158)
      (discrepancy_span_one mobius_block_159))))))

private theorem signed_span_128 {N : ℕ} (hN : 37/2≤Real.log (N:ℝ)) :
    -(26778665300:ℝ)*N/10^14≤signedSpan N 128 32 ∧
      signedSpan N 128 32≤(26590064304:ℝ)*N/10^14 := by
  have hL : Real.log (10241:ℝ)≤(9236/1000:ℝ) :=
    (Subcubic.Pass110.log_bounds 10241 (by decide)).2.trans
      (by
        have h : Subcubic.Pass110.upperLog 10241≤(9236/1000:ℚ) := by decide +kernel
        simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr h)
  have h := signed_span_cap (C:=1396/100) (by norm_num)
    (fun u hu hu' _ => band_mass_of_endpoint (e:=10241) true hN
      (by omega) (by omega) (by decide) hL (by norm_num) (by norm_num) (by norm_num)) data_128
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

private theorem signed_head {N : ℕ} (hN : 37/2≤Real.log (N:ℝ)) :
    -(1909575525838:ℝ)*N/10^14≤signedSpan N 0 160 ∧ signedSpan N 0 160≤(1944829557749:ℝ)*N/10^14 := by
  have he : signedSpan N 0 160 =
      signedSpan N 0 3+signedSpan N 3 1+signedSpan N 4 2+signedSpan N 6 2+signedSpan N 8 4+signedSpan N 12 4+signedSpan N 16 8+signedSpan N 24 8+signedSpan N 32 16+signedSpan N 48 16+signedSpan N 64 32+signedSpan N 96 32+signedSpan N 128 32 := by
    have h0 := signed_span_add N 0 3 157
    have h3 := signed_span_add N 3 1 156
    have h4 := signed_span_add N 4 2 154
    have h6 := signed_span_add N 6 2 152
    have h8 := signed_span_add N 8 4 148
    have h12 := signed_span_add N 12 4 144
    have h16 := signed_span_add N 16 8 136
    have h24 := signed_span_add N 24 8 128
    have h32 := signed_span_add N 32 16 112
    have h48 := signed_span_add N 48 16 96
    have h64 := signed_span_add N 64 32 64
    have h96 := signed_span_add N 96 32 32
    norm_num only [Nat.reduceAdd] at h0 h3 h4 h6 h8 h12 h16 h24 h32 h48 h64 h96
    linarith only [h0,h3,h4,h6,h8,h12,h16,h24,h32,h48,h64,h96]
  rw [he]
  have h0 := signed_span_0 hN
  have h3 := signed_span_3 hN
  have h4 := signed_span_4 hN
  have h6 := signed_span_6 hN
  have h8 := signed_span_8 hN
  have h12 := signed_span_12 hN
  have h16 := signed_span_16 hN
  have h24 := signed_span_24 hN
  have h32 := signed_span_32 hN
  have h48 := signed_span_48 hN
  have h64 := signed_span_64 hN
  have h96 := signed_span_96 hN
  have h128 := signed_span_128 hN
  exact ⟨by linarith only [h0.1,h3.1,h4.1,h6.1,h8.1,h12.1,h16.1,h24.1,h32.1,h48.1,h64.1,h96.1,h128.1],
    by linarith only [h0.2,h3.2,h4.2,h6.2,h8.2,h12.2,h16.2,h24.2,h32.2,h48.2,h64.2,h96.2,h128.2]⟩

/-- A signed prime discrepancy bound valid across the shortened quotient ranges. -/
theorem signed_small_discrepancy {N : ℕ} (hN : 37/2≤Real.log (N:ℝ)) :
    let discrepancy := ∑ p ∈ (N+1).primesBelow, ((mobiusStep (N/p):ℝ)-1)*Real.log p;
    -(2222/100000:ℝ)*N≤discrepancy ∧ discrepancy≤(2257/100000:ℝ)*N := by
  let err (u : ℕ) : ℝ := (mobiusStep u:ℝ)-1
  let P := (N+1).primesBelow
  let f (p : ℕ) := err (N/p)*Real.log p
  let T := P.filter (fun p => 10240≤N/p)
  have hh := signed_head hN
  have he : signedSpan N 0 160=(∑ p ∈ P.filter (fun p => N/p<10240), f p) := by
    simpa only [signedSpan,Nat.zero_add] using exact_short_band_sum N err
  rw [he] at hh
  have hsplit : (∑ p ∈ P.filter (fun p => N/p<10240), f p)+(∑ p ∈ T,f p)=∑ p ∈ P,f p := by
    simpa only [not_lt] using Finset.sum_filter_add_sum_filter_not P (fun p => N/p<10240) f
  have ht : (∑ p ∈ T, Real.log (p:ℝ)) ≤ (1387/1000:ℝ)*((N:ℝ)/10240) := by
    change (∑ p ∈ (N+1).primesBelow.filter (fun p => 10240≤N/p),Real.log (p:ℝ))≤_
    rw [short_quotient_tail_finset]
    have h := prime_log_sum_le_log_four (N/10240)
    have hl : Real.log 4≤(1387/1000:ℝ) := by
      rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
      linarith only [Real.log_two_lt_d9]
    have hcast : ((N/10240:ℕ):ℝ)≤(N:ℝ)/10240 :=
      (le_div_iff₀ (by norm_num : (0:ℝ)<10240)).mpr (by
        exact_mod_cast Nat.div_mul_le_self N 10240)
    exact h.trans ((by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) (N/10240)) : _≤_).trans
      (mul_le_mul_of_nonneg_left hcast (by norm_num)))
  have hpoint (p : ℕ) (hp : p∈T) :
      (-23:ℝ)*Real.log p≤f p ∧ f p≤(23:ℝ)*Real.log p := by
    have hprime := Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1
    have hl := Real.log_nonneg (by exact_mod_cast hprime.one_le : (1:ℝ)≤p)
    obtain ⟨h₁,h₂⟩ := short_mobius_step_real_range (N/p)
    exact ⟨mul_le_mul_of_nonneg_right (show (-23:ℝ)≤err (N/p) by dsimp [err]; linarith only [h₁]) hl,
      mul_le_mul_of_nonneg_right (show err (N/p)≤23 by dsimp [err]; linarith only [h₂]) hl⟩
  have hl := Finset.sum_le_sum (s:=T) (fun p hp => (hpoint p hp).1)
  have hu := Finset.sum_le_sum (s:=T) (fun p hp => (hpoint p hp).2)
  rw [← Finset.mul_sum] at hl hu
  change -(2222/100000:ℝ)*N≤(∑ p ∈ P, f p) ∧ (∑ p ∈ P,f p)≤(2257/100000:ℝ)*N
  exact ⟨by linarith only [hh.1,ht,hl,hsplit,Nat.cast_nonneg (α:=ℝ) N],
    by linarith only [hh.2,ht,hu,hsplit,Nat.cast_nonneg (α:=ℝ) N]⟩

end
end TwinJacobsthal.Pass212
