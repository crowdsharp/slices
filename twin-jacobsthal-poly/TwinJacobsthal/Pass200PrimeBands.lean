import BrunTitchmarsh.GlobalStrongBounds
import TwinJacobsthal.Pass173BandSum
import TwinJacobsthal.Pass168BandBudget
import TwinJacobsthal.Pass173Discrepancy

namespace TwinJacobsthal.Pass200
open Pass168 Pass173
open scoped BigOperators
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 0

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

private theorem log_le_seven {u : ℝ} (hu : 0 < u) (h : u ≤ 1025) :
    Real.log u ≤ 7 := by
  have h₁ := Real.log_le_log hu h
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1025/1024)
  rw [Real.log_div (by norm_num) (by norm_num),
    show (1024:ℝ)=2^10 by norm_num, Real.log_pow] at h₂
  norm_num only at h₂
  linarith only [h₁,h₂,Real.log_two_lt_d9]

private theorem log_le_971 {u : ℝ} (hu : 0 < u) (h : u ≤ 16384) :
    Real.log u ≤ 971/100 := by
  have h₁ := Real.log_le_log hu h
  rw [show (16384:ℝ)=2^14 by norm_num, Real.log_pow] at h₁
  norm_num only at h₁
  linarith only [h₁,Real.log_two_lt_d9]

private noncomputable def quotient_factor (u : ℕ) : ℝ :=
  if u ≤ 1024 then 219/100 else 117/50

/-- Convert an interval prime-count estimate into an estimate for the matching quotient band. -/
theorem band_mass_of_count_bound {N u : ℕ} {M : ℝ} (hu : 0 < u)
    (hcount :
      let x : ℝ := (N:ℝ)/((u:ℝ)+1)
      let y : ℝ := (N:ℝ)/((u:ℝ)*(u+1))
      BrunTitchmarsh.intervalPrimeCount x y * Real.log (x+y) ≤ M) :
    bandMass N u ≤ M := by
  have hu₀ : (0:ℝ) < u := by exact_mod_cast hu
  have hu₁ : (0:ℝ) < (u:ℝ)+1 := by positivity
  let x : ℝ := (N:ℝ)/((u:ℝ)+1)
  let y : ℝ := (N:ℝ)/((u:ℝ)*(u+1))
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hxy : x+y = (N:ℝ)/u := by
    dsimp [x,y]
    field_simp [hu₀.ne',hu₁.ne']
    <;> ring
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
    BrunTitchmarsh.primeInterval_card_eq_primeCounting_sub hx hy] at hm
  change (∑ p ∈ BrunTitchmarsh.primeInterval x y, Real.log (p:ℝ)) ≤
    BrunTitchmarsh.intervalPrimeCount x y*Real.log (x+y) at hm
  exact hm.trans hcount

private theorem band_mass_of_log_ratio {N u : ℕ} {C : ℝ} (hN : 117/5≤Real.log (N:ℝ))
    (hN₀ : 0<N) (hu : 0<u) (hu' : u<16384)
    (hratio : 2*(Real.log (N:ℝ)-Real.log (u:ℝ)) ≤
      C*(Real.log (N:ℝ)-Real.log (u:ℝ)-Real.log ((u:ℝ)+1)+969/400)) :
    bandMass N u ≤ C*N/((u:ℝ)*(u+1)) := by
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
  have hlx : Real.log (x+y) = Real.log (N:ℝ)-Real.log (u:ℝ) := by
    rw [hxy,Real.log_div hn.ne' hu₀.ne']
  have hly : Real.log y = Real.log (x+y)-Real.log ((u:ℝ)+1) := by
    dsimp [y]
    rw [hxy,Real.log_div hn.ne' (mul_pos hu₀ hu₁).ne',
      Real.log_mul hu₀.ne' hu₁.ne', Real.log_div hn.ne' hu₀.ne']
    ring
  have hlogU := log_le_971 hu₀ (by exact_mod_cast (show u ≤ 16384 by omega))
  have hlogU' := log_le_971 hu₁ (by exact_mod_cast (show u+1 ≤ 16384 by omega))
  have hyl : 199/50 ≤ Real.log y := by linarith only [hN,hlx,hly,hlogU,hlogU']
  have hybig : 50 < y := by
    have he := (Real.le_log_iff_exp_le hy).mp hyl
    have h := Real.sum_le_exp_of_nonneg (x:=(199/50:ℝ)) (by norm_num) 8
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith only [h,he]
  have hden : 0 < Real.log y + 969/400 := by linarith only [hyl]
  have hfactor : 2*Real.log (x+y)/(Real.log y+969/400) ≤ C := by
    apply (div_le_iff₀ hden).mpr
    simpa only [hlx,hly] using hratio
  apply band_mass_of_count_bound hu
  change BrunTitchmarsh.intervalPrimeCount x y * Real.log (x+y) ≤ _
  have hbound := BrunTitchmarsh.primeCounting_24225_all_lengths hx hybig
  refine (mul_le_mul_of_nonneg_right hbound.le (by linarith : 0 ≤ Real.log (x+y))).trans ?_
  calc
    _ = (2*Real.log (x+y)/(Real.log y+969/400))*y := by ring
    _ ≤ C*y := mul_le_mul_of_nonneg_right hfactor hy.le
    _ = _ := by dsimp [y]; ring


theorem mid_band_mass {N u : ℕ} (hN : 60 ≤ Real.log (N:ℝ)) (hN₀ : 0 < N)
    (hu : 0 < u) (hu' : u < 16384) :
    bandMass N u ≤ (quotient_factor u*N)/((u:ℝ)*(u+1)) := by
  apply band_mass_of_log_ratio (by linarith only [hN]) hN₀ hu hu'
  have hu₀ : (0:ℝ)<u := by exact_mod_cast hu
  have hu₁ : (0:ℝ)<(u:ℝ)+1 := by positivity
  unfold quotient_factor
  split_ifs with h
  · have h₁ := log_le_seven hu₀ (by exact_mod_cast (show u≤1025 by omega))
    have h₂ := log_le_seven hu₁ (by exact_mod_cast (show u+1≤1025 by omega))
    linarith only [hN,h₁,h₂]
  · have h₁ := log_le_971 hu₀ (by exact_mod_cast (show u≤16384 by omega))
    have h₂ := log_le_971 hu₁ (by exact_mod_cast (show u+1≤16384 by omega))
    linarith only [hN,h₁,h₂]

theorem band_mass_after_log49 {N u : ℕ} (hN : 49≤Real.log (N:ℝ))
    (hN₀ : 0<N) (hu : 0<u) (hu' : u<16384) :
    bandMass N u ≤ (246/100:ℝ)*N/((u:ℝ)*(u+1)) := by
  apply band_mass_of_log_ratio (by linarith only [hN]) hN₀ hu hu'
  have hu₀ : (0:ℝ)<u := by exact_mod_cast hu
  have hu₁ : (0:ℝ)<(u:ℝ)+1 := by positivity
  have h₁ := log_le_971 hu₀ (by exact_mod_cast (show u≤16384 by omega))
  have h₂ := log_le_971 hu₁ (by exact_mod_cast (show u+1≤16384 by omega))
  linarith only [hN,h₁,h₂]

/-- Separate head and tail bounds keep the small-index discrepancy certificate sharp. -/
theorem band_mass_after_log117_div_five {N u : ℕ} (hN : 117/5≤Real.log (N:ℝ))
    (hN₀ : 0<N) (hu : 0<u) (hu' : u<16384) :
    bandMass N u ≤ (if u≤1024 then (278/100:ℝ) else 428/100)*N/((u:ℝ)*(u+1)) := by
  apply band_mass_of_log_ratio hN hN₀ hu hu'
  have hu₀ : (0:ℝ)<u := by exact_mod_cast hu
  have hu₁ : (0:ℝ)<(u:ℝ)+1 := by positivity
  split_ifs with h
  · have h₁ := log_le_seven hu₀ (by exact_mod_cast (show u≤1025 by omega))
    have h₂ := log_le_seven hu₁ (by exact_mod_cast (show u+1≤1025 by omega))
    linarith only [hN,h₁,h₂]
  · have h₁ := log_le_971 hu₀ (by exact_mod_cast (show u≤16384 by omega))
    have h₂ := log_le_971 hu₁ (by exact_mod_cast (show u+1≤16384 by omega))
    linarith only [hN,h₁,h₂]

theorem mid_large_N {N : ℕ} (hlog : 60 ≤ Real.log (N:ℝ)) :
    32768000000 ≤ N := by
  have hn : (0:ℝ) < N := by
    by_contra! h
    have hz : (N:ℝ)=0 := le_antisymm h (Nat.cast_nonneg _)
    rw [hz,Real.log_zero] at hlog
    norm_num at hlog
  have he := (Real.le_log_iff_exp_le hn).mp hlog
  have h := Real.sum_le_exp_of_nonneg (x:=(60:ℝ)) (by norm_num) 11
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  exact_mod_cast (show (32768000000:ℝ) ≤ N by linarith only [h,he])

private theorem cost_span_0 : DiscrepancySpan 0 16 5385684029 5323742722 :=
  (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_000)
      (discrepancy_span_one mobius_block_001))
      (join_discrepancy_span (discrepancy_span_one mobius_block_002)
      (discrepancy_span_one mobius_block_003)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_004)
      (discrepancy_span_one mobius_block_005))
      (join_discrepancy_span (discrepancy_span_one mobius_block_006)
      (discrepancy_span_one mobius_block_007))))
      (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_008)
      (discrepancy_span_one mobius_block_009))
      (join_discrepancy_span (discrepancy_span_one mobius_block_010)
      (discrepancy_span_one mobius_block_011)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_012)
      (discrepancy_span_one mobius_block_013))
      (join_discrepancy_span (discrepancy_span_one mobius_block_014)
      (discrepancy_span_one mobius_block_015)))))

private theorem cost_span_16 : DiscrepancySpan 16 16 486973589 458345086 :=
  (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_016)
      (discrepancy_span_one mobius_block_017))
      (join_discrepancy_span (discrepancy_span_one mobius_block_018)
      (discrepancy_span_one mobius_block_019)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_020)
      (discrepancy_span_one mobius_block_021))
      (join_discrepancy_span (discrepancy_span_one mobius_block_022)
      (discrepancy_span_one mobius_block_023))))
      (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_024)
      (discrepancy_span_one mobius_block_025))
      (join_discrepancy_span (discrepancy_span_one mobius_block_026)
      (discrepancy_span_one mobius_block_027)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_028)
      (discrepancy_span_one mobius_block_029))
      (join_discrepancy_span (discrepancy_span_one mobius_block_030)
      (discrepancy_span_one mobius_block_031)))))

private theorem cost_span_32 : DiscrepancySpan 32 16 119500537 128706254 :=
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

private theorem cost_span_48 : DiscrepancySpan 48 16 71261859 69847715 :=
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

private theorem cost_span_64 : DiscrepancySpan 64 16 42830018 40098956 :=
  (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_064)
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

private theorem cost_span_80 : DiscrepancySpan 80 16 25935583 25958495 :=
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
      (discrepancy_span_one mobius_block_095)))))

private theorem cost_span_96 : DiscrepancySpan 96 16 17742629 16940036 :=
  (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_096)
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

private theorem cost_span_112 : DiscrepancySpan 112 16 12461592 12671673 :=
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
      (discrepancy_span_one mobius_block_127)))))

private theorem cost_span_128 : DiscrepancySpan 128 16 10418732 10394925 :=
  (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_128)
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

private theorem cost_span_144 : DiscrepancySpan 144 16 8628592 8787500 :=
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
      (discrepancy_span_one mobius_block_159)))))

private theorem cost_span_160 : DiscrepancySpan 160 16 7452233 7164639 :=
  (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_160)
      (discrepancy_span_one mobius_block_161))
      (join_discrepancy_span (discrepancy_span_one mobius_block_162)
      (discrepancy_span_one mobius_block_163)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_164)
      (discrepancy_span_one mobius_block_165))
      (join_discrepancy_span (discrepancy_span_one mobius_block_166)
      (discrepancy_span_one mobius_block_167))))
      (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_168)
      (discrepancy_span_one mobius_block_169))
      (join_discrepancy_span (discrepancy_span_one mobius_block_170)
      (discrepancy_span_one mobius_block_171)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_172)
      (discrepancy_span_one mobius_block_173))
      (join_discrepancy_span (discrepancy_span_one mobius_block_174)
      (discrepancy_span_one mobius_block_175)))))

private theorem cost_span_176 : DiscrepancySpan 176 16 5291377 5430057 :=
  (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_176)
      (discrepancy_span_one mobius_block_177))
      (join_discrepancy_span (discrepancy_span_one mobius_block_178)
      (discrepancy_span_one mobius_block_179)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_180)
      (discrepancy_span_one mobius_block_181))
      (join_discrepancy_span (discrepancy_span_one mobius_block_182)
      (discrepancy_span_one mobius_block_183))))
      (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_184)
      (discrepancy_span_one mobius_block_185))
      (join_discrepancy_span (discrepancy_span_one mobius_block_186)
      (discrepancy_span_one mobius_block_187)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_188)
      (discrepancy_span_one mobius_block_189))
      (join_discrepancy_span (discrepancy_span_one mobius_block_190)
      (discrepancy_span_one mobius_block_191)))))

private theorem cost_span_192 : DiscrepancySpan 192 16 4872807 4799888 :=
  (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_192)
      (discrepancy_span_one mobius_block_193))
      (join_discrepancy_span (discrepancy_span_one mobius_block_194)
      (discrepancy_span_one mobius_block_195)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_196)
      (discrepancy_span_one mobius_block_197))
      (join_discrepancy_span (discrepancy_span_one mobius_block_198)
      (discrepancy_span_one mobius_block_199))))
      (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_200)
      (discrepancy_span_one mobius_block_201))
      (join_discrepancy_span (discrepancy_span_one mobius_block_202)
      (discrepancy_span_one mobius_block_203)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_204)
      (discrepancy_span_one mobius_block_205))
      (join_discrepancy_span (discrepancy_span_one mobius_block_206)
      (discrepancy_span_one mobius_block_207)))))

private theorem cost_span_208 : DiscrepancySpan 208 16 4504790 3913799 :=
  (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_208)
      (discrepancy_span_one mobius_block_209))
      (join_discrepancy_span (discrepancy_span_one mobius_block_210)
      (discrepancy_span_one mobius_block_211)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_212)
      (discrepancy_span_one mobius_block_213))
      (join_discrepancy_span (discrepancy_span_one mobius_block_214)
      (discrepancy_span_one mobius_block_215))))
      (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_216)
      (discrepancy_span_one mobius_block_217))
      (join_discrepancy_span (discrepancy_span_one mobius_block_218)
      (discrepancy_span_one mobius_block_219)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_220)
      (discrepancy_span_one mobius_block_221))
      (join_discrepancy_span (discrepancy_span_one mobius_block_222)
      (discrepancy_span_one mobius_block_223)))))

private theorem cost_span_224 : DiscrepancySpan 224 16 3708489 3869728 :=
  (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_224)
      (discrepancy_span_one mobius_block_225))
      (join_discrepancy_span (discrepancy_span_one mobius_block_226)
      (discrepancy_span_one mobius_block_227)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_228)
      (discrepancy_span_one mobius_block_229))
      (join_discrepancy_span (discrepancy_span_one mobius_block_230)
      (discrepancy_span_one mobius_block_231))))
      (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_232)
      (discrepancy_span_one mobius_block_233))
      (join_discrepancy_span (discrepancy_span_one mobius_block_234)
      (discrepancy_span_one mobius_block_235)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_236)
      (discrepancy_span_one mobius_block_237))
      (join_discrepancy_span (discrepancy_span_one mobius_block_238)
      (discrepancy_span_one mobius_block_239)))))

private theorem cost_span_240 : DiscrepancySpan 240 16 4025011 3750328 :=
  (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_240)
      (discrepancy_span_one mobius_block_241))
      (join_discrepancy_span (discrepancy_span_one mobius_block_242)
      (discrepancy_span_one mobius_block_243)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_244)
      (discrepancy_span_one mobius_block_245))
      (join_discrepancy_span (discrepancy_span_one mobius_block_246)
      (discrepancy_span_one mobius_block_247))))
      (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_248)
      (discrepancy_span_one mobius_block_249))
      (join_discrepancy_span (discrepancy_span_one mobius_block_250)
      (discrepancy_span_one mobius_block_251)))
      (join_discrepancy_span (join_discrepancy_span (discrepancy_span_one mobius_block_252)
      (discrepancy_span_one mobius_block_253))
      (join_discrepancy_span (discrepancy_span_one mobius_block_254)
      (discrepancy_span_one mobius_block_255)))))

private theorem tail_cost_caps : DiscrepancySpan 16 240 825607838 800679079 :=
  (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span cost_span_16
      (join_discrepancy_span cost_span_32
      cost_span_48))
      (join_discrepancy_span (join_discrepancy_span cost_span_64
      cost_span_80)
      (join_discrepancy_span cost_span_96
      cost_span_112)))
      (join_discrepancy_span (join_discrepancy_span (join_discrepancy_span cost_span_128
      cost_span_144)
      (join_discrepancy_span cost_span_160
      cost_span_176))
      (join_discrepancy_span (join_discrepancy_span cost_span_192
      cost_span_208)
      (join_discrepancy_span cost_span_224
      cost_span_240))))

private theorem weighted_block_cap {N : ℕ} {C₁ C₂ : ℝ} (hC₁ : 0≤C₁) (hC₂ : 0≤C₂)
    (hBand : ∀ u : ℕ, 0<u → u<16384 →
      bandMass N u≤(if u≤1024 then C₁ else C₂)*N/((u:ℝ)*(u+1))) (err : ℕ → ℝ)
    (cost : ℕ → ℕ) (head tail : ℕ)
    (hErr : ∀ u, 0 < u → u < 16384 → err u ≤ (cost u:ℝ)*(u:ℝ)*(u+1)/10^12)
    (hHead : (∑ b ∈ Finset.range 16, blockSum cost b) ≤ head)
    (hTail : (∑ b ∈ Finset.range 240, blockSum cost (16+b)) ≤ tail) :
    (∑ b ∈ Finset.range 256, ∑ j ∈ Finset.range 64,
      let u := 64*b+1+j
      if u < 16384 then err u*bandMass N u else 0) ≤
      ((head:ℝ)*C₁+(tail:ℝ)*C₂)*N/10^12 := by
  let C (b : ℕ) := if b<16 then C₁ else C₂
  have hterm (b j : ℕ) (hj : j ∈ Finset.range 64) :
      (let u := 64*b+1+j
       if u < 16384 then err u*bandMass N u else 0) ≤
      (cost (64*b+1+j):ℝ)*(C b*N/10^12) := by
    let u := 64*b+1+j
    have hu : 0 < u := by dsimp [u]; omega
    have hj' := Finset.mem_range.mp hj
    have hfactor : (if u≤1024 then C₁ else C₂) = C b := by
      have he : u ≤ 1024 ↔ b < 16 := by dsimp [u]; omega
      simp only [C,he]
    have hnon : 0≤C b := by
      by_cases hb : b<16
      · simpa only [C,if_pos hb] using hC₁
      · simpa only [C,if_neg hb] using hC₂
    change (if u < 16384 then err u*bandMass N u else 0) ≤ (cost u:ℝ)*(C b*N/10^12)
    split_ifs with h
    · have hp : 0 < (u:ℝ)*(u+1) := mul_pos (by exact_mod_cast hu) (by positivity)
      calc
        _ ≤ ((cost u:ℝ)*(u:ℝ)*(u+1)/10^12)*bandMass N u :=
          mul_le_mul_of_nonneg_right (hErr u hu h) (bandMass_nonneg N u)
        _ ≤ ((cost u:ℝ)*(u:ℝ)*(u+1)/10^12)*(C b*N/((u:ℝ)*(u+1))) := by
          apply mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa only [hfactor] using hBand u hu h
        _ = _ := by field_simp [hp.ne'] <;> ring
    · positivity
  have hsum := Finset.sum_le_sum (s:=Finset.range 256)
    (fun b _ => Finset.sum_le_sum (s:=Finset.range 64) (hterm b))
  simp only [← Finset.sum_mul,← Nat.cast_sum] at hsum
  change _ ≤ (∑ b ∈ Finset.range 256, (blockSum cost b:ℝ)*(C b*N/10^12)) at hsum
  have hHead' : (∑ b ∈ Finset.range 16, (blockSum cost b:ℝ)) ≤ (head:ℝ) := by
    exact_mod_cast hHead
  have hTail' : (∑ b ∈ Finset.range 240, (blockSum cost (16+b):ℝ)) ≤ (tail:ℝ) := by
    exact_mod_cast hTail
  apply hsum.trans
  rw [show (256:ℕ)=16+240 by decide, Finset.sum_range_add]
  have h₁ : (∑ b ∈ Finset.range 16, (blockSum cost b:ℝ)*(C b*N/10^12)) =
      (∑ b ∈ Finset.range 16, (blockSum cost b:ℝ))*(C₁*N/10^12) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b hb
    simp only [C, if_pos (Finset.mem_range.mp hb)]
  have h₂ : (∑ b ∈ Finset.range 240, (blockSum cost (16+b):ℝ)*(C (16+b)*N/10^12)) =
      (∑ b ∈ Finset.range 240, (blockSum cost (16+b):ℝ))*(C₂*N/10^12) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    simp only [C, if_neg (by omega : ¬16+b<16)]
  rw [h₁,h₂]
  exact (add_le_add (mul_le_mul_of_nonneg_right hHead' (by positivity))
    (mul_le_mul_of_nonneg_right hTail' (by positivity))).trans_eq (by ring)

noncomputable def midDiscrepancyLo : ℝ :=
  ((5323742722:ℝ)*(219/100)+800679079*(117/50))/10^12+47*(111/100)/16384
noncomputable def midDiscrepancyHi : ℝ :=
  ((5385684029:ℝ)*(219/100)+825607838*(117/50))/10^12+(47023/1000)*(111/100)/16384

/-- Apply the signed block certificate with separate slopes and a bound on the final theta sum. -/
theorem signed_two_band_discrepancy {N : ℕ} {C₁ C₂ T : ℝ}
    (hC₁ : 0≤C₁) (hC₂ : 0≤C₂) (hT : 0≤T)
    (hBand : ∀ u : ℕ, 0<u → u<16384 →
      bandMass N u≤(if u≤1024 then C₁ else C₂)*N/((u:ℝ)*(u+1)))
    (hTheta : Pass100.primeLogBefore (N/16384+1)≤T*((N/16384:ℕ):ℝ)) :
    let discrepancy := ∑ p ∈ (N+1).primesBelow, ((mobiusStep (N/p):ℝ)-1)*Real.log p;
    -((5323742722*C₁+800679079*C₂)/10^12+47*T/16384)*N≤discrepancy ∧
      discrepancy≤((5385684029*C₁+825607838*C₂)/10^12+(47023/1000)*T/16384)*N := by
  let err (u : ℕ) : ℝ := (mobiusStep u:ℝ)-1
  let P := (N+1).primesBelow
  let z (p : ℕ) : ℝ := err (N/p)*Real.log p
  let tail := P.filter (fun p => 16384 ≤ N/p)
  have hp := weighted_block_cap hC₁ hC₂ hBand err posTermScaled 5385684029 825607838
    (fun u hu hv => by
      have h := (Rat.cast_le (K:=ℝ)).mpr (positive_step_discrepancy_le hu hv)
      push_cast at h
      exact h)
    (by simpa only [Nat.zero_add] using cost_span_0.posBound) tail_cost_caps.posBound
  have hn := weighted_block_cap hC₁ hC₂ hBand (fun u => -err u) negTermScaled 5323742722 800679079
    (fun u hu hv => by
      have h := (Rat.cast_le (K:=ℝ)).mpr (negative_step_discrepancy_le hu hv)
      push_cast at h
      simpa only [err, neg_sub] using h)
    (by simpa only [Nat.zero_add] using cost_span_0.negBound) tail_cost_caps.negBound
  rw [exact_band_sum N err] at hp
  rw [exact_band_sum N (fun u => -err u)] at hn
  simp only [neg_mul,Finset.sum_neg_distrib] at hn
  have hsplit : (∑ p ∈ P.filter (fun p => N/p<16384),z p) + (∑ p ∈ tail,z p) = ∑ p ∈ P,z p := by
    have h := Finset.sum_filter_add_sum_filter_not P (fun p => N/p<16384) z
    simpa only [not_lt] using h
  have htheta : (∑ p ∈ tail, Real.log (p:ℝ)) ≤ T*((N:ℝ)/16384) := by
    change (∑ p ∈ (N+1).primesBelow.filter (fun p => 16384 ≤ N/p), Real.log (p:ℝ)) ≤ _
    rw [quotient_tail_finset]
    exact hTheta.trans (mul_le_mul_of_nonneg_left
      ((le_div_iff₀ (by norm_num : (0:ℝ)<16384)).mpr (by
        exact_mod_cast Nat.div_mul_le_self N 16384)) hT)
  have hpoint (p : ℕ) (hp : p ∈ tail) :
      (-47:ℝ)*Real.log p ≤ z p ∧ z p ≤ (47023/1000:ℝ)*Real.log p := by
    have hprime := Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1
    have hln := Real.log_nonneg (by exact_mod_cast hprime.one_le : (1:ℝ) ≤ p)
    obtain ⟨hl,hh⟩ := real_mobius_step_range (N/p)
    exact ⟨mul_le_mul_of_nonneg_right (show (-47:ℝ) ≤ err (N/p) by dsimp [err]; linarith) hln,
      mul_le_mul_of_nonneg_right (show err (N/p) ≤ (47023/1000:ℝ) by dsimp [err]; linarith) hln⟩
  have hlo := Finset.sum_le_sum (fun p hp => (hpoint p hp).1)
  have hhi := Finset.sum_le_sum (fun p hp => (hpoint p hp).2)
  rw [← Finset.mul_sum] at hlo hhi

  change -((5323742722*C₁+800679079*C₂)/10^12+47*T/16384)*N≤(∑ p ∈ P,z p) ∧
    (∑ p ∈ P,z p)≤((5385684029*C₁+825607838*C₂)/10^12+(47023/1000)*T/16384)*N
  have hL : -((5323742722*C₁+800679079*C₂)/10^12+47*T/16384)*N =
      -((5323742722*C₁+800679079*C₂)*N/10^12)-47*(T*((N:ℝ)/16384)) := by ring
  have hU : ((5385684029*C₁+825607838*C₂)/10^12+(47023/1000)*T/16384)*N =
      (5385684029*C₁+825607838*C₂)*N/10^12+(47023/1000)*(T*((N:ℝ)/16384)) := by ring
  rw [hL,hU]
  exact ⟨by linarith only [hn,hlo,htheta,hsplit],
    by linarith only [hp,hhi,htheta,hsplit]⟩

theorem signed_mid_discrepancy {N : ℕ} (hlog : 60 ≤ Real.log (N:ℝ)) :
    let discrepancy := ∑ p ∈ (N+1).primesBelow, ((mobiusStep (N/p):ℝ)-1)*Real.log p;
    -midDiscrepancyLo*N ≤ discrepancy ∧ discrepancy ≤ midDiscrepancyHi*N := by
  have hN := mid_large_N hlog
  exact signed_two_band_discrepancy (C₁:=219/100) (C₂:=117/50) (T:=111/100)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u hu hu' => mid_band_mass hlog (by omega) hu hu')
    (Pass105.theta_upper (by omega : 2000000≤N/16384))

end
end TwinJacobsthal.Pass200
