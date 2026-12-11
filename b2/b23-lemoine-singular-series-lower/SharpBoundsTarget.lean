/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B23LemoineSingularSeriesLowerBound (c : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B23LemoineSingularSeriesLowerBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/le/b23-lemoine-singular-series-lower/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: for every odd `N ≥ 7`, Lemoine's singular series
    `2 * C₂ * ∏_{p ∣ N, p > 2} (p - 1)/(p - 2)` is uniformly `≥ c` (`c = 2 * C₂`). -/
def B23LemoineSingularSeriesLowerBound (c : ℝ) : Prop :=
  ∃ C₂ : ℝ,
    Filter.Tendsto
      (fun M : ℕ => ∏ p ∈ (Finset.Icc 3 M).filter Nat.Prime, (1 - (((p : ℝ) - 1) ^ 2)⁻¹))
      Filter.atTop (nhds C₂) ∧
    ∀ N : ℕ, 7 ≤ N → Odd N →
      c ≤ 2 * C₂ * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

end SharpBounds

/- Fixed-point product certificates adapted from the TwinJacobsthal release archive. -/

open Filter Topology
set_option linter.constructorNameAsVariable false
namespace TwinJacobsthal
noncomputable section
def twinLocalFactor (x : ℝ) : ℝ := 1-1/(x-1)^2
theorem twinLocalFactor_eq_ratio {x : ℝ} (hx : x≠1) :
    twinLocalFactor x=x*(x-2)/(x-1)^2 := by
  unfold twinLocalFactor
  field_simp [sub_ne_zero.mpr hx]
  ring

theorem twinLocalFactor_pos {x : ℝ} (hx : 3≤x) : 0<twinLocalFactor x := by
  rw [twinLocalFactor_eq_ratio (by linarith)]
  have hx0 : 0<x := by linarith
  have hx2 : 0<x-2 := by linarith
  have hx1 : 0<x-1 := by linarith
  exact div_pos (mul_pos hx0 hx2) (sq_pos_of_pos hx1)

theorem twinLocalFactor_le_one (x : ℝ) : twinLocalFactor x≤1 := by
  unfold twinLocalFactor
  have h : 0≤1/(x-1)^2 := by positivity
  linarith

theorem twinLocalFactor_three : twinLocalFactor 3=3/4 := by norm_num [twinLocalFactor]

def twinPrimeFactorNat (n : ℕ) : ℝ :=
  if n.Prime ∧ 3≤n then twinLocalFactor (n:ℝ) else 1
def twinPrimePartialProduct (N : ℕ) : ℝ := ∏ n ∈ Finset.range N, twinPrimeFactorNat n

theorem twinPrimeFactorNat_pos (n : ℕ) : 0<twinPrimeFactorNat n := by
  unfold twinPrimeFactorNat
  split_ifs with h
  · exact twinLocalFactor_pos (by exact_mod_cast h.2)
  · norm_num

theorem twinPrimeFactorNat_le_one (n : ℕ) : twinPrimeFactorNat n≤1 := by
  unfold twinPrimeFactorNat
  split_ifs <;> first | exact twinLocalFactor_le_one _ | rfl

theorem twinLocalFactor_le_primeFactor (n : ℕ) : twinLocalFactor (n:ℝ)≤twinPrimeFactorNat n := by
  unfold twinPrimeFactorNat
  split_ifs <;> first | exact le_rfl | exact twinLocalFactor_le_one _

theorem twinPrimePartialProduct_pos (N : ℕ) : 0<twinPrimePartialProduct N :=
  Finset.prod_pos (fun n _ => twinPrimeFactorNat_pos n)

theorem twinPrimePartialProduct_le_one (N : ℕ) : twinPrimePartialProduct N≤1 :=
  Finset.prod_le_one₀ (fun n _ => (twinPrimeFactorNat_pos n).le) (fun n _ => twinPrimeFactorNat_le_one n)

theorem twinPrimePartialProduct_add (N k : ℕ) :
    twinPrimePartialProduct (N+k)=twinPrimePartialProduct N*
      (∏ i ∈ Finset.range k, twinPrimeFactorNat (N+i)) := by
  exact Finset.prod_range_add _ _ _

theorem twinPrimePartialProduct_antitone : Antitone twinPrimePartialProduct := by
  intro N M hNM
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hNM
  rw [twinPrimePartialProduct_add]
  apply mul_le_of_le_one_right (twinPrimePartialProduct_pos N).le
  exact Finset.prod_le_one₀ (fun i _ => (twinPrimeFactorNat_pos _).le)
    (fun i _ => twinPrimeFactorNat_le_one _)

def twinPrimeConstant : ℝ := sInf (Set.range twinPrimePartialProduct)

theorem twinPrimePartialProduct_tendsto :
    Tendsto twinPrimePartialProduct atTop (𝓝 twinPrimeConstant) :=
  tendsto_atTop_ciInf twinPrimePartialProduct_antitone
    ⟨0, by rintro z ⟨n, rfl⟩; exact (twinPrimePartialProduct_pos n).le⟩

theorem cutoffProduct_eq (N : ℕ) :
    (∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime,
        (1 - (((p : ℝ) - 1) ^ 2)⁻¹)) = twinPrimePartialProduct (N + 1) := by
  unfold twinPrimePartialProduct
  rw [Finset.prod_filter]
  have hs : Finset.Icc 3 N ⊆ Finset.range (N+1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hp).2)
  calc
    _ = ∏ p ∈ Finset.Icc 3 N, twinPrimeFactorNat p := by
      apply Finset.prod_congr rfl
      intro p hp
      simp [twinPrimeFactorNat, (Finset.mem_Icc.mp hp).1, twinLocalFactor, one_div]
    _ = _ := by
      apply Finset.prod_subset hs
      intro p hp hn
      have h3 : ¬3 ≤ p := by
        intro hh
        exact hn (Finset.mem_Icc.mpr ⟨hh, Nat.le_of_lt_succ (Finset.mem_range.mp hp)⟩)
      simp [twinPrimeFactorNat, h3]

theorem cutoffProduct_tendsto :
    Tendsto
      (fun N : ℕ => ∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime,
        (1 - (((p : ℝ) - 1) ^ 2)⁻¹)) atTop (𝓝 twinPrimeConstant) := by
  simp_rw [cutoffProduct_eq]
  exact twinPrimePartialProduct_tendsto.comp (tendsto_add_atTop_nat 1)
end
end TwinJacobsthal

set_option linter.constructorNameAsVariable false
namespace TwinJacobsthal

/-- A fixed sufficient bound below the certificate cutoff; exhaustive trial division otherwise. -/
def twinTrialBound (n : ℕ) : ℕ := n.sqrt + 1

/-- Boolean trial division, skipping one and divisors at least the candidate. -/
def twinPrimeCheck (n : ℕ) : Bool :=
  decide (3≤n) && (List.range (twinTrialBound n)).all
    (fun d => decide (d<2 ∨ n≤d ∨ ¬d∣n))

/-- Directed integer rounding; no floating-point arithmetic enters the checker. -/
def twinRoundedStep (n : ℕ) (B : ℕ×ℕ) : ℕ×ℕ :=
  if twinPrimeCheck n then
    (B.1*(n*(n-2))/((n-1)^2), B.2*(n*(n-2))/((n-1)^2)+1) else B

def twinRoundedRun (n : ℕ) : ℕ → ℕ×ℕ → ℕ×ℕ
  | 0, B => B
  | k+1, B => twinRoundedRun (n+1) k (twinRoundedStep n B)

noncomputable section

def TwinProductBracket (Q n : ℕ) (B : ℕ×ℕ) : Prop :=
  (B.1:ℝ)≤(Q:ℝ)*twinPrimePartialProduct n ∧ (Q:ℝ)*twinPrimePartialProduct n≤(B.2:ℝ)

theorem nat_div_real_bounds (a d : ℕ) (hd : 0<d) :
    ((a/d:ℕ):ℝ)≤(a:ℝ)/(d:ℝ) ∧ (a:ℝ)/(d:ℝ)≤((a/d+1:ℕ):ℝ) := by
  have hdr : (0:ℝ)<d := by exact_mod_cast hd
  constructor
  · apply (le_div_iff₀ hdr).mpr
    exact_mod_cast Nat.div_mul_le_self a d
  · apply (div_le_iff₀ hdr).mpr
    have h := (Nat.lt_mul_div_succ a hd).le
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm] using
      (show (a:ℝ)≤((d*(a/d+1):ℕ):ℝ) by exact_mod_cast h)

theorem twinPrimePartialProduct_succ (n : ℕ) :
    twinPrimePartialProduct (n+1)=twinPrimePartialProduct n*twinPrimeFactorNat n := by
  unfold twinPrimePartialProduct
  exact Finset.prod_range_succ _ _

theorem twinPrimeFactorNat_ratio {n : ℕ} (h : n.Prime ∧ 3≤n) :
    twinPrimeFactorNat n=((n*(n-2):ℕ):ℝ)/(((n-1)^2:ℕ):ℝ) := by
  have hn : (3:ℝ)≤n := by exact_mod_cast h.2
  rw [twinPrimeFactorNat, if_pos h, twinLocalFactor_eq_ratio (by linarith)]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (show 2≤n by omega),
    Nat.cast_sub (show 1≤n by omega), Nat.cast_ofNat, Nat.cast_one]

theorem twinTrialBound_sqrt (n : ℕ) : n.sqrt<twinTrialBound n := Nat.lt_succ_self _

theorem twinPrimeCheck_iff (n : ℕ) : twinPrimeCheck n=true ↔ n.Prime ∧ 3≤n := by
  simp only [twinPrimeCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  constructor
  · rintro ⟨h3,hall⟩
    refine ⟨Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩, h3⟩
    intro d hd2 hdtop
    have hd := hall d (lt_of_le_of_lt hdtop (twinTrialBound_sqrt n))
    have hdn : d<n := lt_of_le_of_lt hdtop (Nat.sqrt_lt_self (by omega))
    exact (hd.resolve_left (by omega)).resolve_left (by omega)
  · rintro ⟨hp,h3⟩
    refine ⟨h3, ?_⟩
    intro d hd
    by_cases h2 : d<2
    · exact Or.inl h2
    · right
      by_cases hdn : n≤d
      · exact Or.inl hdn
      · exact Or.inr (by
          intro hdvd
          rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> omega)

theorem twinRoundedStep_eq (n : ℕ) (B : ℕ×ℕ) :
    twinRoundedStep n B = if n.Prime ∧ 3≤n then
      (B.1*(n*(n-2))/((n-1)^2), B.2*(n*(n-2))/((n-1)^2)+1) else B := by
  simp only [twinRoundedStep, twinPrimeCheck_iff]

theorem twinRoundedStep_sound (Q n : ℕ) (B : ℕ×ℕ) (hB : TwinProductBracket Q n B) :
    TwinProductBracket Q (n+1) (twinRoundedStep n B) := by
  by_cases h : n.Prime ∧ 3≤n
  · have hn1 : 0<n-1 := by omega
    have hd : 0<(n-1)^2 := pow_pos hn1 _
    have hlo := nat_div_real_bounds (B.1*(n*(n-2))) ((n-1)^2) hd
    have hhi := nat_div_real_bounds (B.2*(n*(n-2))) ((n-1)^2) hd
    have hf := (twinPrimeFactorNat_pos n).le
    rcases hB with ⟨hBl,hBu⟩
    simp only [TwinProductBracket, twinRoundedStep_eq, if_pos h, Prod.fst, Prod.snd]
    constructor
    · calc
        _ ≤ ((B.1*(n*(n-2)):ℕ):ℝ)/(((n-1)^2:ℕ):ℝ) := hlo.1
        _ = (B.1:ℝ)*twinPrimeFactorNat n := by simp only [twinPrimeFactorNat_ratio h, Nat.cast_mul]; ring
        _ ≤ ((Q:ℝ)*twinPrimePartialProduct n)*twinPrimeFactorNat n := mul_le_mul_of_nonneg_right hBl hf
        _ = _ := by rw [twinPrimePartialProduct_succ]; ring
    · calc
        _ = ((Q:ℝ)*twinPrimePartialProduct n)*twinPrimeFactorNat n := by rw [twinPrimePartialProduct_succ]; ring
        _ ≤ (B.2:ℝ)*twinPrimeFactorNat n := mul_le_mul_of_nonneg_right hBu hf
        _ = ((B.2*(n*(n-2)):ℕ):ℝ)/(((n-1)^2:ℕ):ℝ) := by simp only [twinPrimeFactorNat_ratio h, Nat.cast_mul]; ring
        _ ≤ _ := hhi.2
  · simpa only [TwinProductBracket, twinRoundedStep_eq, if_neg h, twinPrimePartialProduct_succ,
      twinPrimeFactorNat, mul_one] using hB

theorem twinRoundedRun_sound (Q n k : ℕ) (B : ℕ×ℕ) (hB : TwinProductBracket Q n B) :
    TwinProductBracket Q (n+k) (twinRoundedRun n k B) := by
  induction k generalizing n B with
  | zero => simpa only [twinRoundedRun, Nat.add_zero] using hB
  | succ k ih =>
    simpa only [twinRoundedRun, Nat.add_assoc, Nat.add_comm 1 k] using
      ih (n+1) (twinRoundedStep n B) (twinRoundedStep_sound Q n B hB)

theorem twinProductBracket_initial (Q : ℕ) : TwinProductBracket Q 0 (Q,Q) := by
  simp [TwinProductBracket, twinPrimePartialProduct]

theorem twinProductBracket_divide {Q n : ℕ} {B : ℕ×ℕ} (hQ : 0<Q)
    (hB : TwinProductBracket Q n B) :
    (B.1:ℝ)/(Q:ℝ)≤twinPrimePartialProduct n ∧ twinPrimePartialProduct n≤(B.2:ℝ)/(Q:ℝ) := by
  have hQr : (0:ℝ)<Q := by exact_mod_cast hQ
  exact ⟨(div_le_iff₀ hQr).mpr (by simpa only [mul_comm] using hB.1),
    (le_div_iff₀ hQr).mpr (by simpa only [mul_comm] using hB.2)⟩

end
end TwinJacobsthal

namespace TwinJacobsthal

set_option maxRecDepth 4000 in
private theorem bracket100 : TwinProductBracket 1000000000000 100 (661377084537,661377084558) := by
  have hc : twinRoundedRun 0 100 (1000000000000,1000000000000) = (661377084537,661377084558) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 0 100 (1000000000000,1000000000000) (twinProductBracket_initial 1000000000000)

set_option maxRecDepth 4000 in
private theorem bracket200 : TwinProductBracket 1000000000000 200 (660658216870,660658216912) := by
  have hc : twinRoundedRun 100 100 (661377084537,661377084558) = (660658216870,660658216912) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 100 100 (661377084537,661377084558) bracket100

set_option maxRecDepth 4000 in
private theorem bracket300 : TwinProductBracket 1000000000000 300 (660487108147,660487108205) := by
  have hc : twinRoundedRun 200 100 (660658216870,660658216912) = (660487108147,660487108205) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 200 100 (660658216870,660658216912) bracket200

set_option maxRecDepth 4000 in
private theorem bracket400 : TwinProductBracket 1000000000000 400 (660398965442,660398965516) := by
  have hc : twinRoundedRun 300 100 (660487108147,660487108205) = (660398965442,660398965516) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 300 100 (660487108147,660487108205) bracket300

set_option maxRecDepth 4000 in
private theorem bracket500 : TwinProductBracket 1000000000000 500 (660342594308,660342594399) := by
  have hc : twinRoundedRun 400 100 (660398965442,660398965516) = (660342594308,660342594399) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 400 100 (660398965442,660398965516) bracket400

set_option maxRecDepth 4000 in
private theorem bracket600 : TwinProductBracket 1000000000000 600 (660312120518,660312120623) := by
  have hc : twinRoundedRun 500 100 (660342594308,660342594399) = (660312120518,660312120623) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 500 100 (660342594308,660342594399) bracket500

set_option maxRecDepth 4000 in
private theorem bracket700 : TwinProductBracket 1000000000000 700 (660286488564,660286488685) := by
  have hc : twinRoundedRun 600 100 (660312120518,660312120623) = (660286488564,660286488685) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 600 100 (660312120518,660312120623) bracket600

set_option maxRecDepth 4000 in
private theorem bracket800 : TwinProductBracket 1000000000000 800 (660269836036,660269836171) := by
  have hc : twinRoundedRun 700 100 (660286488564,660286488685) = (660269836036,660269836171) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 700 100 (660286488564,660286488685) bracket700

set_option maxRecDepth 4000 in
private theorem bracket900 : TwinProductBracket 1000000000000 900 (660255989157,660255989307) := by
  have hc : twinRoundedRun 800 100 (660269836036,660269836171) = (660255989157,660255989307) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 800 100 (660269836036,660269836171) bracket800

set_option maxRecDepth 4000 in
private theorem bracket1000 : TwinProductBracket 1000000000000 1000 (660245743887,660245744051) := by
  have hc : twinRoundedRun 900 100 (660255989157,660255989307) = (660245743887,660245744051) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 900 100 (660255989157,660255989307) bracket900

set_option maxRecDepth 4000 in
private theorem bracket1100 : TwinProductBracket 1000000000000 1100 (660236151934,660236152114) := by
  have hc : twinRoundedRun 1000 100 (660245743887,660245744051) = (660236151934,660236152114) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 1000 100 (660245743887,660245744051) bracket1000

set_option maxRecDepth 4000 in
private theorem bracket1200 : TwinProductBracket 1000000000000 1200 (660230120756,660230120948) := by
  have hc : twinRoundedRun 1100 100 (660236151934,660236152114) = (660230120756,660230120948) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 1100 100 (660236151934,660236152114) bracket1100

set_option maxRecDepth 4000 in
private theorem bracket1300 : TwinProductBracket 1000000000000 1300 (660223777425,660223777632) := by
  have hc : twinRoundedRun 1200 100 (660230120756,660230120948) = (660223777425,660223777632) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 1200 100 (660230120756,660230120948) bracket1200

set_option maxRecDepth 4000 in
private theorem bracket1400 : TwinProductBracket 1000000000000 1400 (660219729723,660219729941) := by
  have hc : twinRoundedRun 1300 100 (660223777425,660223777632) = (660219729723,660219729941) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 1300 100 (660223777425,660223777632) bracket1300

set_option maxRecDepth 4000 in
private theorem bracket1500 : TwinProductBracket 1000000000000 1500 (660214431496,660214431731) := by
  have hc : twinRoundedRun 1400 100 (660219729723,660219729941) = (660214431496,660214431731) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 1400 100 (660219729723,660219729941) bracket1400

set_option maxRecDepth 4000 in
private theorem bracket1600 : TwinProductBracket 1000000000000 1600 (660211150452,660211150699) := by
  have hc : twinRoundedRun 1500 100 (660214431496,660214431731) = (660211150452,660211150699) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 1500 100 (660214431496,660214431731) bracket1500

set_option maxRecDepth 4000 in
private theorem bracket1700 : TwinProductBracket 1000000000000 1700 (660207482997,660207483259) := by
  have hc : twinRoundedRun 1600 100 (660211150452,660211150699) = (660207482997,660207483259) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 1600 100 (660211150452,660211150699) bracket1600

set_option maxRecDepth 4000 in
private theorem bracket1800 : TwinProductBracket 1000000000000 1800 (660204896754,660204897028) := by
  have hc : twinRoundedRun 1700 100 (660207482997,660207483259) = (660204896754,660204897028) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 1700 100 (660207482997,660207483259) bracket1700

set_option maxRecDepth 4000 in
private theorem bracket1900 : TwinProductBracket 1000000000000 1900 (660202584080,660202584366) := by
  have hc : twinRoundedRun 1800 100 (660204896754,660204897028) = (660202584080,660202584366) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 1800 100 (660204896754,660204897028) bracket1800

set_option maxRecDepth 4000 in
private theorem bracket2000 : TwinProductBracket 1000000000000 2000 (660200333780,660200334079) := by
  have hc : twinRoundedRun 1900 100 (660202584080,660202584366) = (660200333780,660200334079) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 1900 100 (660202584080,660202584366) bracket1900

set_option maxRecDepth 4000 in
private theorem bracket2100 : TwinProductBracket 1000000000000 2100 (660198138402,660198138715) := by
  have hc : twinRoundedRun 2000 100 (660200333780,660200334079) = (660198138402,660198138715) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 2000 100 (660200333780,660200334079) bracket2000

set_option maxRecDepth 4000 in
private theorem bracket2200 : TwinProductBracket 1000000000000 2200 (660196694803,660196695126) := by
  have hc : twinRoundedRun 2100 100 (660198138402,660198138715) = (660196694803,660196695126) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 2100 100 (660198138402,660198138715) bracket2100

set_option maxRecDepth 4000 in
private theorem bracket2300 : TwinProductBracket 1000000000000 2300 (660194739421,660194739759) := by
  have hc : twinRoundedRun 2200 100 (660196694803,660196695126) = (660194739421,660194739759) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 2200 100 (660196694803,660196695126) bracket2200

set_option maxRecDepth 4000 in
private theorem bracket2400 : TwinProductBracket 1000000000000 2400 (660192957216,660192957569) := by
  have hc : twinRoundedRun 2300 100 (660194739421,660194739759) = (660192957216,660192957569) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 2300 100 (660194739421,660194739759) bracket2300

set_option maxRecDepth 4000 in
private theorem bracket2500 : TwinProductBracket 1000000000000 2500 (660191851844,660191852207) := by
  have hc : twinRoundedRun 2400 100 (660192957216,660192957569) = (660191851844,660191852207) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 2400 100 (660192957216,660192957569) bracket2400

set_option maxRecDepth 4000 in
private theorem bracket2600 : TwinProductBracket 1000000000000 2600 (660190734329,660190734703) := by
  have hc : twinRoundedRun 2500 100 (660191851844,660191852207) = (660190734329,660190734703) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 2500 100 (660191851844,660191852207) bracket2500

set_option maxRecDepth 4000 in
private theorem bracket2700 : TwinProductBracket 1000000000000 2700 (660189333561,660189333950) := by
  have hc : twinRoundedRun 2600 100 (660190734329,660190734703) = (660189333561,660189333950) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 2600 100 (660190734329,660190734703) bracket2600

set_option maxRecDepth 4000 in
private theorem bracket2800 : TwinProductBracket 1000000000000 2800 (660188108393,660188108796) := by
  have hc : twinRoundedRun 2700 100 (660189333561,660189333950) = (660188108393,660188108796) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 2700 100 (660189333561,660189333950) bracket2700

set_option maxRecDepth 4000 in
private theorem bracket2900 : TwinProductBracket 1000000000000 2900 (660187130206,660187130621) := by
  have hc : twinRoundedRun 2800 100 (660188108393,660188108796) = (660187130206,660187130621) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 2800 100 (660188108393,660188108796) bracket2800

set_option maxRecDepth 4000 in
private theorem bracket3000 : TwinProductBracket 1000000000000 3000 (660186292703,660186293129) := by
  have hc : twinRoundedRun 2900 100 (660187130206,660187130621) = (660186292703,660186293129) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 2900 100 (660187130206,660187130621) bracket2900

set_option maxRecDepth 4000 in
private theorem bracket3100 : TwinProductBracket 1000000000000 3100 (660185438428,660185438866) := by
  have hc : twinRoundedRun 3000 100 (660186292703,660186293129) = (660185438428,660185438866) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 3000 100 (660186292703,660186293129) bracket3000

set_option maxRecDepth 4000 in
private theorem bracket3200 : TwinProductBracket 1000000000000 3200 (660184774348,660184774796) := by
  have hc : twinRoundedRun 3100 100 (660185438428,660185438866) = (660184774348,660184774796) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 3100 100 (660185438428,660185438866) bracket3100

set_option maxRecDepth 4000 in
private theorem bracket3300 : TwinProductBracket 1000000000000 3300 (660184083106,660184083565) := by
  have hc : twinRoundedRun 3200 100 (660184774348,660184774796) = (660184083106,660184083565) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 3200 100 (660184774348,660184774796) bracket3200

set_option maxRecDepth 4000 in
private theorem bracket3400 : TwinProductBracket 1000000000000 3400 (660183196703,660183197177) := by
  have hc : twinRoundedRun 3300 100 (660184083106,660184083565) = (660183196703,660183197177) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 3300 100 (660184083106,660184083565) bracket3300

set_option maxRecDepth 4000 in
private theorem bracket3500 : TwinProductBracket 1000000000000 3500 (660182587997,660182588482) := by
  have hc : twinRoundedRun 3400 100 (660183196703,660183197177) = (660182587997,660182588482) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 3400 100 (660183196703,660183197177) bracket3400

set_option maxRecDepth 4000 in
private theorem bracket3600 : TwinProductBracket 1000000000000 3600 (660181853725,660181854224) := by
  have hc : twinRoundedRun 3500 100 (660182587997,660182588482) = (660181853725,660181854224) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 3500 100 (660182587997,660182588482) bracket3500

set_option maxRecDepth 4000 in
private theorem bracket3700 : TwinProductBracket 1000000000000 3700 (660181208738,660181209250) := by
  have hc : twinRoundedRun 3600 100 (660181853725,660181854224) = (660181208738,660181209250) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 3600 100 (660181853725,660181854224) bracket3600

set_option maxRecDepth 4000 in
private theorem bracket3800 : TwinProductBracket 1000000000000 3800 (660180644811,660180645335) := by
  have hc : twinRoundedRun 3700 100 (660181208738,660181209250) = (660180644811,660180645335) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 3700 100 (660181208738,660181209250) bracket3700

set_option maxRecDepth 4000 in
private theorem bracket3900 : TwinProductBracket 1000000000000 3900 (660180154346,660180154881) := by
  have hc : twinRoundedRun 3800 100 (660180644811,660180645335) = (660180154346,660180154881) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 3800 100 (660180644811,660180645335) bracket3800

set_option maxRecDepth 4000 in
private theorem bracket4000 : TwinProductBracket 1000000000000 4000 (660179685015,660179685561) := by
  have hc : twinRoundedRun 3900 100 (660180154346,660180154881) = (660179685015,660179685561) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 3900 100 (660180154346,660180154881) bracket3900

set_option maxRecDepth 4000 in
private theorem bracket4100 : TwinProductBracket 1000000000000 4100 (660179079518,660179080079) := by
  have hc : twinRoundedRun 4000 100 (660179685015,660179685561) = (660179079518,660179080079) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 4000 100 (660179685015,660179685561) bracket4000

set_option maxRecDepth 4000 in
private theorem bracket4200 : TwinProductBracket 1000000000000 4200 (660178733129,660178733699) := by
  have hc : twinRoundedRun 4100 100 (660179079518,660179080079) = (660178733129,660178733699) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 4100 100 (660179079518,660179080079) bracket4100

set_option maxRecDepth 4000 in
private theorem bracket4300 : TwinProductBracket 1000000000000 4300 (660178147591,660178148177) := by
  have hc : twinRoundedRun 4200 100 (660178733129,660178733699) = (660178147591,660178148177) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 4200 100 (660178733129,660178733699) bracket4200

set_option maxRecDepth 4000 in
private theorem bracket4400 : TwinProductBracket 1000000000000 4400 (660177834748,660177835343) := by
  have hc : twinRoundedRun 4300 100 (660178147591,660178148177) = (660177834748,660177835343) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 4300 100 (660178147591,660178148177) bracket4300

set_option maxRecDepth 4000 in
private theorem bracket4500 : TwinProductBracket 1000000000000 4500 (660177468104,660177468710) := by
  have hc : twinRoundedRun 4400 100 (660177834748,660177835343) = (660177468104,660177468710) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 4400 100 (660177834748,660177835343) bracket4400

set_option maxRecDepth 4000 in
private theorem bracket4600 : TwinProductBracket 1000000000000 4600 (660177084848,660177085466) := by
  have hc : twinRoundedRun 4500 100 (660177468104,660177468710) = (660177084848,660177085466) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 4500 100 (660177468104,660177468710) bracket4500

set_option maxRecDepth 4000 in
private theorem bracket4700 : TwinProductBracket 1000000000000 4700 (660176718351,660176718981) := by
  have hc : twinRoundedRun 4600 100 (660177084848,660177085466) = (660176718351,660176718981) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 4600 100 (660177084848,660177085466) bracket4600

set_option maxRecDepth 4000 in
private theorem bracket4800 : TwinProductBracket 1000000000000 4800 (660176367892,660176368534) := by
  have hc : twinRoundedRun 4700 100 (660176718351,660176718981) = (660176367892,660176368534) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 4700 100 (660176718351,660176718981) bracket4700

set_option maxRecDepth 4000 in
private theorem bracket4900 : TwinProductBracket 1000000000000 4900 (660176142777,660176143427) := by
  have hc : twinRoundedRun 4800 100 (660176367892,660176368534) = (660176142777,660176143427) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 4800 100 (660176367892,660176368534) bracket4800

set_option maxRecDepth 4000 in
private theorem bracket5000 : TwinProductBracket 1000000000000 5000 (660175738644,660175739309) := by
  have hc : twinRoundedRun 4900 100 (660176142777,660176143427) = (660175738644,660175739309) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 4900 100 (660176142777,660176143427) bracket4900

set_option maxRecDepth 4000 in
private theorem bracket5100 : TwinProductBracket 1000000000000 5100 (660175427426,660175428103) := by
  have hc : twinRoundedRun 5000 100 (660175738644,660175739309) = (660175427426,660175428103) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 5000 100 (660175738644,660175739309) bracket5000

set_option maxRecDepth 4000 in
private theorem bracket5200 : TwinProductBracket 1000000000000 5200 (660175153412,660175154100) := by
  have hc : twinRoundedRun 5100 100 (660175427426,660175428103) = (660175153412,660175154100) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 5100 100 (660175427426,660175428103) bracket5100

set_option maxRecDepth 4000 in
private theorem bracket5300 : TwinProductBracket 1000000000000 5300 (660174914032,660174914730) := by
  have hc : twinRoundedRun 5200 100 (660175153412,660175154100) = (660174914032,660174914730) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 5200 100 (660175153412,660175154100) bracket5200

set_option maxRecDepth 4000 in
private theorem bracket5400 : TwinProductBracket 1000000000000 5400 (660174683489,660174684197) := by
  have hc : twinRoundedRun 5300 100 (660174914032,660174914730) = (660174683489,660174684197) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 5300 100 (660174914032,660174914730) bracket5300

set_option maxRecDepth 4000 in
private theorem bracket5500 : TwinProductBracket 1000000000000 5500 (660174393738,660174394459) := by
  have hc : twinRoundedRun 5400 100 (660174683489,660174684197) = (660174393738,660174394459) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 5400 100 (660174683489,660174684197) bracket5400

set_option maxRecDepth 4000 in
private theorem bracket5600 : TwinProductBracket 1000000000000 5600 (660174114154,660174114888) := by
  have hc : twinRoundedRun 5500 100 (660174393738,660174394459) = (660174114154,660174114888) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 5500 100 (660174393738,660174394459) bracket5500

set_option maxRecDepth 4000 in
private theorem bracket5700 : TwinProductBracket 1000000000000 5700 (660173866644,660173867390) := by
  have hc : twinRoundedRun 5600 100 (660174114154,660174114888) = (660173866644,660173867390) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 5600 100 (660174114154,660174114888) bracket5600

set_option maxRecDepth 4000 in
private theorem bracket5800 : TwinProductBracket 1000000000000 5800 (660173666543,660173667299) := by
  have hc : twinRoundedRun 5700 100 (660173866644,660173867390) = (660173666543,660173667299) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 5700 100 (660173866644,660173867390) bracket5700

set_option maxRecDepth 4000 in
private theorem bracket5900 : TwinProductBracket 1000000000000 5900 (660173357508,660173358280) := by
  have hc : twinRoundedRun 5800 100 (660173666543,660173667299) = (660173357508,660173358280) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 5800 100 (660173666543,660173667299) bracket5800

set_option maxRecDepth 4000 in
private theorem bracket6000 : TwinProductBracket 1000000000000 6000 (660173226684,660173227463) := by
  have hc : twinRoundedRun 5900 100 (660173357508,660173358280) = (660173226684,660173227463) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 5900 100 (660173357508,660173358280) bracket5900

set_option maxRecDepth 4000 in
private theorem bracket6100 : TwinProductBracket 1000000000000 6100 (660173010311,660173011102) := by
  have hc : twinRoundedRun 6000 100 (660173226684,660173227463) = (660173010311,660173011102) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 6000 100 (660173226684,660173227463) bracket6000

set_option maxRecDepth 4000 in
private theorem bracket6200 : TwinProductBracket 1000000000000 6200 (660172818085,660172818887) := by
  have hc : twinRoundedRun 6100 100 (660173010311,660173011102) = (660172818085,660172818887) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 6100 100 (660173010311,660173011102) bracket6100

set_option maxRecDepth 4000 in
private theorem bracket6300 : TwinProductBracket 1000000000000 6300 (660172598293,660172599108) := by
  have hc : twinRoundedRun 6200 100 (660172818085,660172818887) = (660172598293,660172599108) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 6200 100 (660172818085,660172818887) bracket6200

set_option maxRecDepth 4000 in
private theorem bracket6400 : TwinProductBracket 1000000000000 6400 (660172352551,660172353381) := by
  have hc : twinRoundedRun 6300 100 (660172598293,660172599108) = (660172352551,660172353381) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 6300 100 (660172598293,660172599108) bracket6300

set_option maxRecDepth 4000 in
private theorem bracket6500 : TwinProductBracket 1000000000000 6500 (660172225859,660172226697) := by
  have hc : twinRoundedRun 6400 100 (660172352551,660172353381) = (660172225859,660172226697) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 6400 100 (660172352551,660172353381) bracket6400

set_option maxRecDepth 4000 in
private theorem bracket6600 : TwinProductBracket 1000000000000 6600 (660172057052,660172057901) := by
  have hc : twinRoundedRun 6500 100 (660172225859,660172226697) = (660172057052,660172057901) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 6500 100 (660172225859,660172226697) bracket6500

set_option maxRecDepth 4000 in
private theorem bracket6700 : TwinProductBracket 1000000000000 6700 (660171908015,660171908874) := by
  have hc : twinRoundedRun 6600 100 (660172057052,660172057901) = (660171908015,660171908874) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 6600 100 (660172057052,660172057901) bracket6600

set_option maxRecDepth 4000 in
private theorem bracket6800 : TwinProductBracket 1000000000000 6800 (660171733945,660171734816) := by
  have hc : twinRoundedRun 6700 100 (660171908015,660171908874) = (660171733945,660171734816) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 6700 100 (660171908015,660171908874) bracket6700

set_option maxRecDepth 4000 in
private theorem bracket6900 : TwinProductBracket 1000000000000 6900 (660171565041,660171565924) := by
  have hc : twinRoundedRun 6800 100 (660171733945,660171734816) = (660171565041,660171565924) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 6800 100 (660171733945,660171734816) bracket6800

set_option maxRecDepth 4000 in
private theorem bracket7000 : TwinProductBracket 1000000000000 7000 (660171387637,660171388533) := by
  have hc : twinRoundedRun 6900 100 (660171565041,660171565924) = (660171387637,660171388533) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 6900 100 (660171565041,660171565924) bracket6900

set_option maxRecDepth 4000 in
private theorem bracket7100 : TwinProductBracket 1000000000000 7100 (660171267665,660171268570) := by
  have hc : twinRoundedRun 7000 100 (660171387637,660171388533) = (660171267665,660171268570) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 7000 100 (660171387637,660171388533) bracket7000

set_option maxRecDepth 4000 in
private theorem bracket7200 : TwinProductBracket 1000000000000 7200 (660171138322,660171139237) := by
  have hc : twinRoundedRun 7100 100 (660171267665,660171268570) = (660171138322,660171139237) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 7100 100 (660171267665,660171268570) bracket7100

set_option maxRecDepth 4000 in
private theorem bracket7300 : TwinProductBracket 1000000000000 7300 (660170999730,660171000656) := by
  have hc : twinRoundedRun 7200 100 (660171138322,660171139237) = (660170999730,660171000656) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 7200 100 (660171138322,660171139237) bracket7200

set_option maxRecDepth 4000 in
private theorem bracket7400 : TwinProductBracket 1000000000000 7400 (660170889419,660170890354) := by
  have hc : twinRoundedRun 7300 100 (660170999730,660171000656) = (660170889419,660170890354) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 7300 100 (660170999730,660171000656) bracket7300

set_option maxRecDepth 4000 in
private theorem bracket7500 : TwinProductBracket 1000000000000 7500 (660170758887,660170759833) := by
  have hc : twinRoundedRun 7400 100 (660170889419,660170890354) = (660170758887,660170759833) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 7400 100 (660170889419,660170890354) bracket7400

set_option maxRecDepth 4000 in
private theorem bracket7600 : TwinProductBracket 1000000000000 7600 (660170585208,660170586169) := by
  have hc : twinRoundedRun 7500 100 (660170758887,660170759833) = (660170585208,660170586169) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 7500 100 (660170758887,660170759833) bracket7500

set_option maxRecDepth 4000 in
private theorem bracket7700 : TwinProductBracket 1000000000000 7700 (660170449974,660170450947) := by
  have hc : twinRoundedRun 7600 100 (660170585208,660170586169) = (660170449974,660170450947) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 7600 100 (660170585208,660170586169) bracket7600

set_option maxRecDepth 4000 in
private theorem bracket7800 : TwinProductBracket 1000000000000 7800 (660170339915,660170340898) := by
  have hc : twinRoundedRun 7700 100 (660170449974,660170450947) = (660170339915,660170340898) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 7700 100 (660170449974,660170450947) bracket7700

set_option maxRecDepth 4000 in
private theorem bracket7900 : TwinProductBracket 1000000000000 7900 (660170232863,660170233856) := by
  have hc : twinRoundedRun 7800 100 (660170339915,660170340898) = (660170232863,660170233856) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 7800 100 (660170339915,660170340898) bracket7800

set_option maxRecDepth 4000 in
private theorem bracket8000 : TwinProductBracket 1000000000000 8000 (660170128061,660170129064) := by
  have hc : twinRoundedRun 7900 100 (660170232863,660170233856) = (660170128061,660170129064) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 7900 100 (660170232863,660170233856) bracket7900

set_option maxRecDepth 4000 in
private theorem bracket8100 : TwinProductBracket 1000000000000 8100 (660170016106,660170017120) := by
  have hc : twinRoundedRun 8000 100 (660170128061,660170129064) = (660170016106,660170017120) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 8000 100 (660170128061,660170129064) bracket8000

set_option maxRecDepth 4000 in
private theorem bracket8200 : TwinProductBracket 1000000000000 8200 (660169916603,660169917627) := by
  have hc : twinRoundedRun 8100 100 (660170016106,660170017120) = (660169916603,660169917627) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 8100 100 (660170016106,660170017120) bracket8100

set_option maxRecDepth 4000 in
private theorem bracket8300 : TwinProductBracket 1000000000000 8300 (660169780920,660169781958) := by
  have hc : twinRoundedRun 8200 100 (660169916603,660169917627) = (660169780920,660169781958) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 8200 100 (660169916603,660169917627) bracket8200

set_option maxRecDepth 4000 in
private theorem bracket8400 : TwinProductBracket 1000000000000 8400 (660169695779,660169696826) := by
  have hc : twinRoundedRun 8300 100 (660169780920,660169781958) = (660169695779,660169696826) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 8300 100 (660169780920,660169781958) bracket8300

set_option maxRecDepth 4000 in
private theorem bracket8500 : TwinProductBracket 1000000000000 8500 (660169621615,660169622670) := by
  have hc : twinRoundedRun 8400 100 (660169695779,660169696826) = (660169621615,660169622670) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 8400 100 (660169695779,660169696826) bracket8400

set_option maxRecDepth 4000 in
private theorem bracket8600 : TwinProductBracket 1000000000000 8600 (660169513197,660169514264) := by
  have hc : twinRoundedRun 8500 100 (660169621615,660169622670) = (660169513197,660169514264) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 8500 100 (660169621615,660169622670) bracket8500

set_option maxRecDepth 4000 in
private theorem bracket8700 : TwinProductBracket 1000000000000 8700 (660169398655,660169399735) := by
  have hc : twinRoundedRun 8600 100 (660169513197,660169514264) = (660169398655,660169399735) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 8600 100 (660169513197,660169514264) bracket8600

set_option maxRecDepth 4000 in
private theorem bracket8800 : TwinProductBracket 1000000000000 8800 (660169303621,660169304712) := by
  have hc : twinRoundedRun 8700 100 (660169398655,660169399735) = (660169303621,660169304712) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 8700 100 (660169398655,660169399735) bracket8700

set_option maxRecDepth 4000 in
private theorem bracket8900 : TwinProductBracket 1000000000000 8900 (660169193871,660169194975) := by
  have hc : twinRoundedRun 8800 100 (660169303621,660169304712) = (660169193871,660169194975) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 8800 100 (660169303621,660169304712) bracket8800

set_option maxRecDepth 4000 in
private theorem bracket9000 : TwinProductBracket 1000000000000 9000 (660169119728,660169120841) := by
  have hc : twinRoundedRun 8900 100 (660169193871,660169194975) = (660169119728,660169120841) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 8900 100 (660169193871,660169194975) bracket8900

set_option maxRecDepth 4000 in
private theorem bracket9100 : TwinProductBracket 1000000000000 9100 (660169030787,660169031911) := by
  have hc : twinRoundedRun 9000 100 (660169119728,660169120841) = (660169030787,660169031911) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 9000 100 (660169119728,660169120841) bracket9000

set_option maxRecDepth 4000 in
private theorem bracket9200 : TwinProductBracket 1000000000000 9200 (660168936166,660168937302) := by
  have hc : twinRoundedRun 9100 100 (660169030787,660169031911) = (660168936166,660168937302) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 9100 100 (660169030787,660169031911) bracket9100

set_option maxRecDepth 4000 in
private theorem bracket9300 : TwinProductBracket 1000000000000 9300 (660168851236,660168852383) := by
  have hc : twinRoundedRun 9200 100 (660168936166,660168937302) = (660168851236,660168852383) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 9200 100 (660168936166,660168937302) bracket9200

set_option maxRecDepth 4000 in
private theorem bracket9400 : TwinProductBracket 1000000000000 9400 (660168768159,660168769317) := by
  have hc : twinRoundedRun 9300 100 (660168851236,660168852383) = (660168768159,660168769317) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 9300 100 (660168851236,660168852383) bracket9300

set_option maxRecDepth 4000 in
private theorem bracket9500 : TwinProductBracket 1000000000000 9500 (660168657202,660168658375) := by
  have hc : twinRoundedRun 9400 100 (660168768159,660168769317) = (660168657202,660168658375) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 9400 100 (660168768159,660168769317) bracket9400

set_option maxRecDepth 4000 in
private theorem bracket9600 : TwinProductBracket 1000000000000 9600 (660168606425,660168607605) := by
  have hc : twinRoundedRun 9500 100 (660168657202,660168658375) = (660168606425,660168607605) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 9500 100 (660168657202,660168658375) bracket9500

set_option maxRecDepth 4000 in
private theorem bracket9700 : TwinProductBracket 1000000000000 9700 (660168514178,660168515371) := by
  have hc : twinRoundedRun 9600 100 (660168606425,660168607605) = (660168514178,660168515371) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 9600 100 (660168606425,660168607605) bracket9600

set_option maxRecDepth 4000 in
private theorem bracket9800 : TwinProductBracket 1000000000000 9800 (660168437835,660168439039) := by
  have hc : twinRoundedRun 9700 100 (660168514178,660168515371) = (660168437835,660168439039) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 9700 100 (660168514178,660168515371) bracket9700

set_option maxRecDepth 4000 in
private theorem bracket9900 : TwinProductBracket 1000000000000 9900 (660168356077,660168357293) := by
  have hc : twinRoundedRun 9800 100 (660168437835,660168439039) = (660168356077,660168357293) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 9800 100 (660168437835,660168439039) bracket9800

set_option maxRecDepth 4000 in
private theorem bracket10000 : TwinProductBracket 1000000000000 10000 (660168295874,660168297099) := by
  have hc : twinRoundedRun 9900 100 (660168356077,660168357293) = (660168295874,660168297099) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 9900 100 (660168356077,660168357293) bracket9900

set_option maxRecDepth 4000 in
private theorem bracket10100 : TwinProductBracket 1000000000000 10100 (660168224086,660168225322) := by
  have hc : twinRoundedRun 10000 100 (660168295874,660168297099) = (660168224086,660168225322) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 10000 100 (660168295874,660168297099) bracket10000

set_option maxRecDepth 4000 in
private theorem bracket10200 : TwinProductBracket 1000000000000 10200 (660168147192,660168148440) := by
  have hc : twinRoundedRun 10100 100 (660168224086,660168225322) = (660168147192,660168148440) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 10100 100 (660168224086,660168225322) bracket10100

set_option maxRecDepth 4000 in
private theorem bracket10300 : TwinProductBracket 1000000000000 10300 (660168084381,660168085639) := by
  have hc : twinRoundedRun 10200 100 (660168147192,660168148440) = (660168084381,660168085639) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 10200 100 (660168147192,660168148440) bracket10200

set_option maxRecDepth 4000 in
private theorem bracket10400 : TwinProductBracket 1000000000000 10400 (660168010284,660168011554) := by
  have hc : twinRoundedRun 10300 100 (660168084381,660168085639) = (660168010284,660168011554) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 10300 100 (660168084381,660168085639) bracket10300

set_option maxRecDepth 4000 in
private theorem bracket10500 : TwinProductBracket 1000000000000 10500 (660167949909,660167951189) := by
  have hc : twinRoundedRun 10400 100 (660168010284,660168011554) = (660167949909,660167951189) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 10400 100 (660168010284,660168011554) bracket10400

set_option maxRecDepth 4000 in
private theorem bracket10600 : TwinProductBracket 1000000000000 10600 (660167902429,660167903717) := by
  have hc : twinRoundedRun 10500 100 (660167949909,660167951189) = (660167902429,660167903717) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 10500 100 (660167949909,660167951189) bracket10500

set_option maxRecDepth 4000 in
private theorem bracket10700 : TwinProductBracket 1000000000000 10700 (660167832492,660167833792) := by
  have hc : twinRoundedRun 10600 100 (660167902429,660167903717) = (660167832492,660167833792) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 10600 100 (660167902429,660167903717) bracket10600

set_option maxRecDepth 4000 in
private theorem bracket10800 : TwinProductBracket 1000000000000 10800 (660167769621,660167770932) := by
  have hc : twinRoundedRun 10700 100 (660167832492,660167833792) = (660167769621,660167770932) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 10700 100 (660167832492,660167833792) bracket10700

set_option maxRecDepth 4000 in
private theorem bracket10900 : TwinProductBracket 1000000000000 10900 (660167713650,660167714971) := by
  have hc : twinRoundedRun 10800 100 (660167769621,660167770932) = (660167713650,660167714971) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 10800 100 (660167769621,660167770932) bracket10800

set_option maxRecDepth 4000 in
private theorem bracket11000 : TwinProductBracket 1000000000000 11000 (660167658604,660167659935) := by
  have hc : twinRoundedRun 10900 100 (660167713650,660167714971) = (660167658604,660167659935) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 10900 100 (660167713650,660167714971) bracket10900

set_option maxRecDepth 4000 in
private theorem bracket11100 : TwinProductBracket 1000000000000 11100 (660167604616,660167605957) := by
  have hc : twinRoundedRun 11000 100 (660167658604,660167659935) = (660167604616,660167605957) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 11000 100 (660167658604,660167659935) bracket11000

set_option maxRecDepth 4000 in
private theorem bracket11200 : TwinProductBracket 1000000000000 11200 (660167546203,660167547555) := by
  have hc : twinRoundedRun 11100 100 (660167604616,660167605957) = (660167546203,660167547555) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 11100 100 (660167604616,660167605957) bracket11100

set_option maxRecDepth 4000 in
private theorem bracket11300 : TwinProductBracket 1000000000000 11300 (660167494122,660167495484) := by
  have hc : twinRoundedRun 11200 100 (660167546203,660167547555) = (660167494122,660167495484) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 11200 100 (660167546203,660167547555) bracket11200

set_option maxRecDepth 4000 in
private theorem bracket11400 : TwinProductBracket 1000000000000 11400 (660167442886,660167444258) := by
  have hc : twinRoundedRun 11300 100 (660167494122,660167495484) = (660167442886,660167444258) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 11300 100 (660167494122,660167495484) bracket11300

set_option maxRecDepth 4000 in
private theorem bracket11500 : TwinProductBracket 1000000000000 11500 (660167387575,660167388958) := by
  have hc : twinRoundedRun 11400 100 (660167442886,660167444258) = (660167387575,660167388958) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 11400 100 (660167442886,660167444258) bracket11400

set_option maxRecDepth 4000 in
private theorem bracket11600 : TwinProductBracket 1000000000000 11600 (660167343071,660167344463) := by
  have hc : twinRoundedRun 11500 100 (660167387575,660167388958) = (660167343071,660167344463) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 11500 100 (660167387575,660167388958) bracket11500

set_option maxRecDepth 4000 in
private theorem bracket11700 : TwinProductBracket 1000000000000 11700 (660167304207,660167305607) := by
  have hc : twinRoundedRun 11600 100 (660167343071,660167344463) = (660167304207,660167305607) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 11600 100 (660167343071,660167344463) bracket11600

set_option maxRecDepth 4000 in
private theorem bracket11800 : TwinProductBracket 1000000000000 11800 (660167261152,660167262561) := by
  have hc : twinRoundedRun 11700 100 (660167304207,660167305607) = (660167261152,660167262561) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 11700 100 (660167304207,660167305607) bracket11700

set_option maxRecDepth 4000 in
private theorem bracket11900 : TwinProductBracket 1000000000000 11900 (660167204629,660167206050) := by
  have hc : twinRoundedRun 11800 100 (660167261152,660167262561) = (660167204629,660167206050) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 11800 100 (660167261152,660167262561) bracket11800

set_option maxRecDepth 4000 in
private theorem bracket12000 : TwinProductBracket 1000000000000 12000 (660167144471,660167145905) := by
  have hc : twinRoundedRun 11900 100 (660167204629,660167206050) = (660167144471,660167145905) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 11900 100 (660167204629,660167206050) bracket11900

set_option maxRecDepth 4000 in
private theorem bracket12100 : TwinProductBracket 1000000000000 12100 (660167103524,660167104967) := by
  have hc : twinRoundedRun 12000 100 (660167144471,660167145905) = (660167103524,660167104967) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 12000 100 (660167144471,660167145905) bracket12000

set_option maxRecDepth 4000 in
private theorem bracket12200 : TwinProductBracket 1000000000000 12200 (660167054220,660167055674) := by
  have hc : twinRoundedRun 12100 100 (660167103524,660167104967) = (660167054220,660167055674) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 12100 100 (660167103524,660167104967) bracket12100

set_option maxRecDepth 4000 in
private theorem bracket12300 : TwinProductBracket 1000000000000 12300 (660167001417,660167002883) := by
  have hc : twinRoundedRun 12200 100 (660167054220,660167055674) = (660167001417,660167002883) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 12200 100 (660167054220,660167055674) bracket12200

set_option maxRecDepth 4000 in
private theorem bracket12400 : TwinProductBracket 1000000000000 12400 (660166962460,660166963935) := by
  have hc : twinRoundedRun 12300 100 (660167001417,660167002883) = (660166962460,660166963935) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 12300 100 (660167001417,660167002883) bracket12300

set_option maxRecDepth 4000 in
private theorem bracket12500 : TwinProductBracket 1000000000000 12500 (660166907076,660166908564) := by
  have hc : twinRoundedRun 12400 100 (660166962460,660166963935) = (660166907076,660166908564) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 12400 100 (660166962460,660166963935) bracket12400

set_option maxRecDepth 4000 in
private theorem bracket12600 : TwinProductBracket 1000000000000 12600 (660166856732,660166858232) := by
  have hc : twinRoundedRun 12500 100 (660166907076,660166908564) = (660166856732,660166858232) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 12500 100 (660166907076,660166908564) bracket12500

set_option maxRecDepth 4000 in
private theorem bracket12700 : TwinProductBracket 1000000000000 12700 (660166807171,660166808683) := by
  have hc : twinRoundedRun 12600 100 (660166856732,660166858232) = (660166807171,660166808683) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 12600 100 (660166856732,660166858232) bracket12600

set_option maxRecDepth 4000 in
private theorem bracket12800 : TwinProductBracket 1000000000000 12800 (660166766555,660166768077) := by
  have hc : twinRoundedRun 12700 100 (660166807171,660166808683) = (660166766555,660166768077) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 12700 100 (660166807171,660166808683) bracket12700

set_option maxRecDepth 4000 in
private theorem bracket12900 : TwinProductBracket 1000000000000 12900 (660166730566,660166732097) := by
  have hc : twinRoundedRun 12800 100 (660166766555,660166768077) = (660166730566,660166732097) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 12800 100 (660166766555,660166768077) bracket12800

set_option maxRecDepth 4000 in
private theorem bracket13000 : TwinProductBracket 1000000000000 13000 (660166683272,660166684815) := by
  have hc : twinRoundedRun 12900 100 (660166730566,660166732097) = (660166683272,660166684815) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 12900 100 (660166730566,660166732097) bracket12900

set_option maxRecDepth 4000 in
private theorem bracket13100 : TwinProductBracket 1000000000000 13100 (660166640550,660166642104) := by
  have hc : twinRoundedRun 13000 100 (660166683272,660166684815) = (660166640550,660166642104) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 13000 100 (660166683272,660166684815) bracket13000

set_option maxRecDepth 4000 in
private theorem bracket13200 : TwinProductBracket 1000000000000 13200 (660166594722,660166596288) := by
  have hc : twinRoundedRun 13100 100 (660166640550,660166642104) = (660166594722,660166596288) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 13100 100 (660166640550,660166642104) bracket13100

set_option maxRecDepth 4000 in
private theorem bracket13300 : TwinProductBracket 1000000000000 13300 (660166560881,660166562456) := by
  have hc : twinRoundedRun 13200 100 (660166594722,660166596288) = (660166560881,660166562456) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 13200 100 (660166594722,660166596288) bracket13200

set_option maxRecDepth 4000 in
private theorem bracket13400 : TwinProductBracket 1000000000000 13400 (660166523829,660166525414) := by
  have hc : twinRoundedRun 13300 100 (660166560881,660166562456) = (660166523829,660166525414) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 13300 100 (660166560881,660166562456) bracket13300

set_option maxRecDepth 4000 in
private theorem bracket13500 : TwinProductBracket 1000000000000 13500 (660166483698,660166485294) := by
  have hc : twinRoundedRun 13400 100 (660166523829,660166525414) = (660166483698,660166485294) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 13400 100 (660166523829,660166525414) bracket13400

set_option maxRecDepth 4000 in
private theorem bracket13600 : TwinProductBracket 1000000000000 13600 (660166454955,660166456559) := by
  have hc : twinRoundedRun 13500 100 (660166483698,660166485294) = (660166454955,660166456559) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 13500 100 (660166483698,660166485294) bracket13500

set_option maxRecDepth 4000 in
private theorem bracket13700 : TwinProductBracket 1000000000000 13700 (660166412497,660166414113) := by
  have hc : twinRoundedRun 13600 100 (660166454955,660166456559) = (660166412497,660166414113) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 13600 100 (660166454955,660166456559) bracket13600

set_option maxRecDepth 4000 in
private theorem bracket13800 : TwinProductBracket 1000000000000 13800 (660166370579,660166372207) := by
  have hc : twinRoundedRun 13700 100 (660166412497,660166414113) = (660166370579,660166372207) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 13700 100 (660166412497,660166414113) bracket13700

set_option maxRecDepth 4000 in
private theorem bracket13900 : TwinProductBracket 1000000000000 13900 (660166339611,660166341248) := by
  have hc : twinRoundedRun 13800 100 (660166370579,660166372207) = (660166339611,660166341248) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 13800 100 (660166370579,660166372207) bracket13800

set_option maxRecDepth 4000 in
private theorem bracket14000 : TwinProductBracket 1000000000000 14000 (660166302227,660166303875) := by
  have hc : twinRoundedRun 13900 100 (660166339611,660166341248) = (660166302227,660166303875) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 13900 100 (660166339611,660166341248) bracket13900

set_option maxRecDepth 4000 in
private theorem bracket14100 : TwinProductBracket 1000000000000 14100 (660166268779,660166270437) := by
  have hc : twinRoundedRun 14000 100 (660166302227,660166303875) = (660166268779,660166270437) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 14000 100 (660166302227,660166303875) bracket14000

set_option maxRecDepth 4000 in
private theorem bracket14200 : TwinProductBracket 1000000000000 14200 (660166242421,660166244087) := by
  have hc : twinRoundedRun 14100 100 (660166268779,660166270437) = (660166242421,660166244087) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 14100 100 (660166268779,660166270437) bracket14100

set_option maxRecDepth 4000 in
private theorem bracket14300 : TwinProductBracket 1000000000000 14300 (660166219655,660166221328) := by
  have hc : twinRoundedRun 14200 100 (660166242421,660166244087) = (660166219655,660166221328) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 14200 100 (660166242421,660166244087) bracket14200

set_option maxRecDepth 4000 in
private theorem bracket14400 : TwinProductBracket 1000000000000 14400 (660166190775,660166192457) := by
  have hc : twinRoundedRun 14300 100 (660166219655,660166221328) = (660166190775,660166192457) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 14300 100 (660166219655,660166221328) bracket14300

set_option maxRecDepth 4000 in
private theorem bracket14500 : TwinProductBracket 1000000000000 14500 (660166152759,660166154453) := by
  have hc : twinRoundedRun 14400 100 (660166190775,660166192457) = (660166152759,660166154453) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 14400 100 (660166190775,660166192457) bracket14400

set_option maxRecDepth 4000 in
private theorem bracket14600 : TwinProductBracket 1000000000000 14600 (660166115325,660166117031) := by
  have hc : twinRoundedRun 14500 100 (660166152759,660166154453) = (660166115325,660166117031) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 14500 100 (660166152759,660166154453) bracket14500

set_option maxRecDepth 4000 in
private theorem bracket14700 : TwinProductBracket 1000000000000 14700 (660166084560,660166086276) := by
  have hc : twinRoundedRun 14600 100 (660166115325,660166117031) = (660166084560,660166086276) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 14600 100 (660166115325,660166117031) bracket14600

set_option maxRecDepth 4000 in
private theorem bracket14800 : TwinProductBracket 1000000000000 14800 (660166042072,660166043802) := by
  have hc : twinRoundedRun 14700 100 (660166084560,660166086276) = (660166042072,660166043802) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 14700 100 (660166084560,660166086276) bracket14700

set_option maxRecDepth 4000 in
private theorem bracket14900 : TwinProductBracket 1000000000000 14900 (660166006167,660166007909) := by
  have hc : twinRoundedRun 14800 100 (660166042072,660166043802) = (660166006167,660166007909) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 14800 100 (660166042072,660166043802) bracket14800

set_option maxRecDepth 4000 in
private theorem bracket15000 : TwinProductBracket 1000000000000 15000 (660165982529,660165984279) := by
  have hc : twinRoundedRun 14900 100 (660166006167,660166007909) = (660165982529,660165984279) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 14900 100 (660166006167,660166007909) bracket14900

set_option maxRecDepth 4000 in
private theorem bracket15100 : TwinProductBracket 1000000000000 15100 (660165956308,660165958067) := by
  have hc : twinRoundedRun 15000 100 (660165982529,660165984279) = (660165956308,660165958067) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 15000 100 (660165982529,660165984279) bracket15000

set_option maxRecDepth 4000 in
private theorem bracket15200 : TwinProductBracket 1000000000000 15200 (660165921781,660165923552) := by
  have hc : twinRoundedRun 15100 100 (660165956308,660165958067) = (660165921781,660165923552) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 15100 100 (660165956308,660165958067) bracket15100

set_option maxRecDepth 4000 in
private theorem bracket15300 : TwinProductBracket 1000000000000 15300 (660165887755,660165889538) := by
  have hc : twinRoundedRun 15200 100 (660165921781,660165923552) = (660165887755,660165889538) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 15200 100 (660165921781,660165923552) bracket15200

set_option maxRecDepth 4000 in
private theorem bracket15400 : TwinProductBracket 1000000000000 15400 (660165854120,660165855915) := by
  have hc : twinRoundedRun 15300 100 (660165887755,660165889538) = (660165854120,660165855915) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 15300 100 (660165887755,660165889538) bracket15300

set_option maxRecDepth 4000 in
private theorem bracket15500 : TwinProductBracket 1000000000000 15500 (660165823694,660165825500) := by
  have hc : twinRoundedRun 15400 100 (660165854120,660165855915) = (660165823694,660165825500) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 15400 100 (660165854120,660165855915) bracket15400

set_option maxRecDepth 4000 in
private theorem bracket15600 : TwinProductBracket 1000000000000 15600 (660165801854,660165803668) := by
  have hc : twinRoundedRun 15500 100 (660165823694,660165825500) = (660165801854,660165803668) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 15500 100 (660165823694,660165825500) bracket15500

set_option maxRecDepth 4000 in
private theorem bracket15700 : TwinProductBracket 1000000000000 15700 (660165766785,660165768612) := by
  have hc : twinRoundedRun 15600 100 (660165801854,660165803668) = (660165766785,660165768612) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 15600 100 (660165801854,660165803668) bracket15600

set_option maxRecDepth 4000 in
private theorem bracket15800 : TwinProductBracket 1000000000000 15800 (660165734871,660165736710) := by
  have hc : twinRoundedRun 15700 100 (660165766785,660165768612) = (660165734871,660165736710) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 15700 100 (660165766785,660165768612) bracket15700

set_option maxRecDepth 4000 in
private theorem bracket15900 : TwinProductBracket 1000000000000 15900 (660165711211,660165713059) := by
  have hc : twinRoundedRun 15800 100 (660165734871,660165736710) = (660165711211,660165713059) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 15800 100 (660165734871,660165736710) bracket15800

set_option maxRecDepth 4000 in
private theorem bracket16000 : TwinProductBracket 1000000000000 16000 (660165685218,660165687076) := by
  have hc : twinRoundedRun 15900 100 (660165711211,660165713059) = (660165685218,660165687076) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 15900 100 (660165711211,660165713059) bracket15900

set_option maxRecDepth 4000 in
private theorem bracket16100 : TwinProductBracket 1000000000000 16100 (660165654490,660165656360) := by
  have hc : twinRoundedRun 16000 100 (660165685218,660165687076) = (660165654490,660165656360) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 16000 100 (660165685218,660165687076) bracket16000

set_option maxRecDepth 4000 in
private theorem bracket16200 : TwinProductBracket 1000000000000 16200 (660165631710,660165633589) := by
  have hc : twinRoundedRun 16100 100 (660165654490,660165656360) = (660165631710,660165633589) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 16100 100 (660165654490,660165656360) bracket16100

set_option maxRecDepth 4000 in
private theorem bracket16300 : TwinProductBracket 1000000000000 16300 (660165611685,660165613572) := by
  have hc : twinRoundedRun 16200 100 (660165631710,660165633589) = (660165611685,660165613572) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 16200 100 (660165631710,660165633589) bracket16200

set_option maxRecDepth 4000 in
private theorem bracket16400 : TwinProductBracket 1000000000000 16400 (660165589441,660165591337) := by
  have hc : twinRoundedRun 16300 100 (660165611685,660165613572) = (660165589441,660165591337) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 16300 100 (660165611685,660165613572) bracket16300

set_option maxRecDepth 4000 in
private theorem bracket16500 : TwinProductBracket 1000000000000 16500 (660165560157,660165562065) := by
  have hc : twinRoundedRun 16400 100 (660165589441,660165591337) = (660165560157,660165562065) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 16400 100 (660165589441,660165591337) bracket16400

set_option maxRecDepth 4000 in
private theorem bracket16600 : TwinProductBracket 1000000000000 16600 (660165543280,660165545195) := by
  have hc : twinRoundedRun 16500 100 (660165560157,660165562065) = (660165543280,660165545195) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 16500 100 (660165560157,660165562065) bracket16500

set_option maxRecDepth 4000 in
private theorem bracket16700 : TwinProductBracket 1000000000000 16700 (660165512317,660165514245) := by
  have hc : twinRoundedRun 16600 100 (660165543280,660165545195) = (660165512317,660165514245) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 16600 100 (660165543280,660165545195) bracket16600

set_option maxRecDepth 4000 in
private theorem bracket16800 : TwinProductBracket 1000000000000 16800 (660165495835,660165497770) := by
  have hc : twinRoundedRun 16700 100 (660165512317,660165514245) = (660165495835,660165497770) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 16700 100 (660165512317,660165514245) bracket16700

set_option maxRecDepth 4000 in
private theorem bracket16900 : TwinProductBracket 1000000000000 16900 (660165474904,660165476848) := by
  have hc : twinRoundedRun 16800 100 (660165495835,660165497770) = (660165474904,660165476848) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 16800 100 (660165495835,660165497770) bracket16800

set_option maxRecDepth 4000 in
private theorem bracket17000 : TwinProductBracket 1000000000000 17000 (660165447312,660165449268) := by
  have hc : twinRoundedRun 16900 100 (660165474904,660165476848) = (660165447312,660165449268) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 16900 100 (660165474904,660165476848) bracket16900

set_option maxRecDepth 4000 in
private theorem bracket17100 : TwinProductBracket 1000000000000 17100 (660165422319,660165424286) := by
  have hc : twinRoundedRun 17000 100 (660165447312,660165449268) = (660165422319,660165424286) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 17000 100 (660165447312,660165449268) bracket17000

set_option maxRecDepth 4000 in
private theorem bracket17200 : TwinProductBracket 1000000000000 17200 (660165402116,660165404092) := by
  have hc : twinRoundedRun 17100 100 (660165422319,660165424286) = (660165402116,660165404092) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 17100 100 (660165422319,660165424286) bracket17100

set_option maxRecDepth 4000 in
private theorem bracket17300 : TwinProductBracket 1000000000000 17300 (660165382137,660165384122) := by
  have hc : twinRoundedRun 17200 100 (660165402116,660165404092) = (660165382137,660165384122) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 17200 100 (660165402116,660165404092) bracket17200

set_option maxRecDepth 4000 in
private theorem bracket17400 : TwinProductBracket 1000000000000 17400 (660165355829,660165357826) := by
  have hc : twinRoundedRun 17300 100 (660165382137,660165384122) = (660165355829,660165357826) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 17300 100 (660165382137,660165384122) bracket17300

set_option maxRecDepth 4000 in
private theorem bracket17500 : TwinProductBracket 1000000000000 17500 (660165327655,660165329665) := by
  have hc : twinRoundedRun 17400 100 (660165355829,660165357826) = (660165327655,660165329665) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 17400 100 (660165355829,660165357826) bracket17400

set_option maxRecDepth 4000 in
private theorem bracket17600 : TwinProductBracket 1000000000000 17600 (660165306241,660165308261) := by
  have hc : twinRoundedRun 17500 100 (660165327655,660165329665) = (660165306241,660165308261) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 17500 100 (660165327655,660165329665) bracket17500

set_option maxRecDepth 4000 in
private theorem bracket17700 : TwinProductBracket 1000000000000 17700 (660165289285,660165291313) := by
  have hc : twinRoundedRun 17600 100 (660165306241,660165308261) = (660165289285,660165291313) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 17600 100 (660165306241,660165308261) bracket17600

set_option maxRecDepth 4000 in
private theorem bracket17800 : TwinProductBracket 1000000000000 17800 (660165268327,660165270365) := by
  have hc : twinRoundedRun 17700 100 (660165289285,660165291313) = (660165268327,660165270365) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 17700 100 (660165289285,660165291313) bracket17700

set_option maxRecDepth 4000 in
private theorem bracket17900 : TwinProductBracket 1000000000000 17900 (660165251745,660165253791) := by
  have hc : twinRoundedRun 17800 100 (660165268327,660165270365) = (660165251745,660165253791) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 17800 100 (660165268327,660165270365) bracket17800

set_option maxRecDepth 4000 in
private theorem bracket18000 : TwinProductBracket 1000000000000 18000 (660165223040,660165225100) := by
  have hc : twinRoundedRun 17900 100 (660165251745,660165253791) = (660165223040,660165225100) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 17900 100 (660165251745,660165253791) bracket17900

set_option maxRecDepth 4000 in
private theorem bracket18100 : TwinProductBracket 1000000000000 18100 (660165202787,660165204857) := by
  have hc : twinRoundedRun 18000 100 (660165223040,660165225100) = (660165202787,660165204857) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 18000 100 (660165223040,660165225100) bracket18000

set_option maxRecDepth 4000 in
private theorem bracket18200 : TwinProductBracket 1000000000000 18200 (660165180737,660165182818) := by
  have hc : twinRoundedRun 18100 100 (660165202787,660165204857) = (660165180737,660165182818) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 18100 100 (660165202787,660165204857) bracket18100

set_option maxRecDepth 4000 in
private theorem bracket18300 : TwinProductBracket 1000000000000 18300 (660165158919,660165161011) := by
  have hc : twinRoundedRun 18200 100 (660165180737,660165182818) = (660165158919,660165161011) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 18200 100 (660165180737,660165182818) bracket18200

set_option maxRecDepth 4000 in
private theorem bracket18400 : TwinProductBracket 1000000000000 18400 (660165137327,660165139430) := by
  have hc : twinRoundedRun 18300 100 (660165158919,660165161011) = (660165137327,660165139430) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 18300 100 (660165158919,660165161011) bracket18300

set_option maxRecDepth 4000 in
private theorem bracket18500 : TwinProductBracket 1000000000000 18500 (660165115974,660165118088) := by
  have hc : twinRoundedRun 18400 100 (660165137327,660165139430) = (660165115974,660165118088) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 18400 100 (660165137327,660165139430) bracket18400

set_option maxRecDepth 4000 in
private theorem bracket18600 : TwinProductBracket 1000000000000 18600 (660165096774,660165098898) := by
  have hc : twinRoundedRun 18500 100 (660165115974,660165118088) = (660165096774,660165098898) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 18500 100 (660165115974,660165118088) bracket18500

set_option maxRecDepth 4000 in
private theorem bracket18700 : TwinProductBracket 1000000000000 18700 (660165085395,660165087525) := by
  have hc : twinRoundedRun 18600 100 (660165096774,660165098898) = (660165085395,660165087525) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 18600 100 (660165096774,660165098898) bracket18600

set_option maxRecDepth 4000 in
private theorem bracket18800 : TwinProductBracket 1000000000000 18800 (660165064734,660165066875) := by
  have hc : twinRoundedRun 18700 100 (660165085395,660165087525) = (660165064734,660165066875) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 18700 100 (660165085395,660165087525) bracket18700

set_option maxRecDepth 4000 in
private theorem bracket18900 : TwinProductBracket 1000000000000 18900 (660165055444,660165057590) := by
  have hc : twinRoundedRun 18800 100 (660165064734,660165066875) = (660165055444,660165057590) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 18800 100 (660165064734,660165066875) bracket18800

set_option maxRecDepth 4000 in
private theorem bracket19000 : TwinProductBracket 1000000000000 19000 (660165040716,660165042870) := by
  have hc : twinRoundedRun 18900 100 (660165055444,660165057590) = (660165040716,660165042870) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 18900 100 (660165055444,660165057590) bracket18900

set_option maxRecDepth 4000 in
private theorem bracket19100 : TwinProductBracket 1000000000000 19100 (660165020695,660165022860) := by
  have hc : twinRoundedRun 19000 100 (660165040716,660165042870) = (660165020695,660165022860) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 19000 100 (660165040716,660165042870) bracket19000

set_option maxRecDepth 4000 in
private theorem bracket19200 : TwinProductBracket 1000000000000 19200 (660165008095,660165010267) := by
  have hc : twinRoundedRun 19100 100 (660165020695,660165022860) = (660165008095,660165010267) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 19100 100 (660165020695,660165022860) bracket19100

set_option maxRecDepth 4000 in
private theorem bracket19300 : TwinProductBracket 1000000000000 19300 (660164988473,660164990656) := by
  have hc : twinRoundedRun 19200 100 (660165008095,660165010267) = (660164988473,660164990656) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 19200 100 (660165008095,660165010267) bracket19200

set_option maxRecDepth 4000 in
private theorem bracket19400 : TwinProductBracket 1000000000000 19400 (660164972602,660164974794) := by
  have hc : twinRoundedRun 19300 100 (660164988473,660164990656) = (660164972602,660164974794) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 19300 100 (660164988473,660164990656) bracket19300

set_option maxRecDepth 4000 in
private theorem bracket19500 : TwinProductBracket 1000000000000 19500 (660164944661,660164946869) := by
  have hc : twinRoundedRun 19400 100 (660164972602,660164974794) = (660164944661,660164946869) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 19400 100 (660164972602,660164974794) bracket19400

set_option maxRecDepth 4000 in
private theorem bracket19600 : TwinProductBracket 1000000000000 19600 (660164925656,660164927875) := by
  have hc : twinRoundedRun 19500 100 (660164944661,660164946869) = (660164925656,660164927875) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 19500 100 (660164944661,660164946869) bracket19500

set_option maxRecDepth 4000 in
private theorem bracket19700 : TwinProductBracket 1000000000000 19700 (660164913698,660164915924) := by
  have hc : twinRoundedRun 19600 100 (660164925656,660164927875) = (660164913698,660164915924) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 19600 100 (660164925656,660164927875) bracket19600

set_option maxRecDepth 4000 in
private theorem bracket19800 : TwinProductBracket 1000000000000 19800 (660164896763,660164898999) := by
  have hc : twinRoundedRun 19700 100 (660164913698,660164915924) = (660164896763,660164898999) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 19700 100 (660164913698,660164915924) bracket19700

set_option maxRecDepth 4000 in
private theorem bracket19900 : TwinProductBracket 1000000000000 19900 (660164879999,660164882245) := by
  have hc : twinRoundedRun 19800 100 (660164896763,660164898999) = (660164879999,660164882245) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 19800 100 (660164896763,660164898999) bracket19800

set_option maxRecDepth 4000 in
private theorem bracket20000 : TwinProductBracket 1000000000000 20000 (660164860100,660164862358) := by
  have hc : twinRoundedRun 19900 100 (660164879999,660164882245) = (660164860100,660164862358) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 19900 100 (660164879999,660164882245) bracket19900

set_option maxRecDepth 4000 in
private theorem bracket20100 : TwinProductBracket 1000000000000 20100 (660164845308,660164847575) := by
  have hc : twinRoundedRun 20000 100 (660164860100,660164862358) = (660164845308,660164847575) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 20000 100 (660164860100,660164862358) bracket20000

set_option maxRecDepth 4000 in
private theorem bracket20200 : TwinProductBracket 1000000000000 20200 (660164824140,660164826420) := by
  have hc : twinRoundedRun 20100 100 (660164845308,660164847575) = (660164824140,660164826420) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 20100 100 (660164845308,660164847575) bracket20100

set_option maxRecDepth 4000 in
private theorem bracket20300 : TwinProductBracket 1000000000000 20300 (660164809643,660164811932) := by
  have hc : twinRoundedRun 20200 100 (660164824140,660164826420) = (660164809643,660164811932) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 20200 100 (660164824140,660164826420) bracket20200

set_option maxRecDepth 4000 in
private theorem bracket20400 : TwinProductBracket 1000000000000 20400 (660164790521,660164792822) := by
  have hc : twinRoundedRun 20300 100 (660164809643,660164811932) = (660164790521,660164792822) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 20300 100 (660164809643,660164811932) bracket20300

set_option maxRecDepth 4000 in
private theorem bracket20500 : TwinProductBracket 1000000000000 20500 (660164777883,660164780192) := by
  have hc : twinRoundedRun 20400 100 (660164790521,660164792822) = (660164777883,660164780192) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 20400 100 (660164790521,660164792822) bracket20400

set_option maxRecDepth 4000 in
private theorem bracket20600 : TwinProductBracket 1000000000000 20600 (660164762241,660164764560) := by
  have hc : twinRoundedRun 20500 100 (660164777883,660164780192) = (660164762241,660164764560) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 20500 100 (660164777883,660164780192) bracket20500

set_option maxRecDepth 4000 in
private theorem bracket20700 : TwinProductBracket 1000000000000 20700 (660164751401,660164753727) := by
  have hc : twinRoundedRun 20600 100 (660164762241,660164764560) = (660164751401,660164753727) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 20600 100 (660164762241,660164764560) bracket20600

set_option maxRecDepth 4000 in
private theorem bracket20800 : TwinProductBracket 1000000000000 20800 (660164732987,660164735325) := by
  have hc : twinRoundedRun 20700 100 (660164751401,660164753727) = (660164732987,660164735325) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 20700 100 (660164751401,660164753727) bracket20700

set_option maxRecDepth 4000 in
private theorem bracket20900 : TwinProductBracket 1000000000000 20900 (660164719330,660164721677) := by
  have hc : twinRoundedRun 20800 100 (660164732987,660164735325) = (660164719330,660164721677) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 20800 100 (660164732987,660164735325) bracket20800

set_option maxRecDepth 4000 in
private theorem bracket21000 : TwinProductBracket 1000000000000 21000 (660164705784,660164708140) := by
  have hc : twinRoundedRun 20900 100 (660164719330,660164721677) = (660164705784,660164708140) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 20900 100 (660164719330,660164721677) bracket20900

set_option maxRecDepth 4000 in
private theorem bracket21100 : TwinProductBracket 1000000000000 21100 (660164689367,660164691734) := by
  have hc : twinRoundedRun 21000 100 (660164705784,660164708140) = (660164689367,660164691734) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 21000 100 (660164705784,660164708140) bracket21000

set_option maxRecDepth 4000 in
private theorem bracket21200 : TwinProductBracket 1000000000000 21200 (660164670181,660164672561) := by
  have hc : twinRoundedRun 21100 100 (660164689367,660164691734) = (660164670181,660164672561) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 21100 100 (660164689367,660164691734) bracket21100

set_option maxRecDepth 4000 in
private theorem bracket21300 : TwinProductBracket 1000000000000 21300 (660164659940,660164662327) := by
  have hc : twinRoundedRun 21200 100 (660164670181,660164672561) = (660164659940,660164662327) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 21200 100 (660164670181,660164672561) bracket21200

set_option maxRecDepth 4000 in
private theorem bracket21400 : TwinProductBracket 1000000000000 21400 (660164644008,660164646406) := by
  have hc : twinRoundedRun 21300 100 (660164659940,660164662327) = (660164644008,660164646406) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 21300 100 (660164659940,660164662327) bracket21300

set_option maxRecDepth 4000 in
private theorem bracket21500 : TwinProductBracket 1000000000000 21500 (660164629663,660164632071) := by
  have hc : twinRoundedRun 21400 100 (660164644008,660164646406) = (660164629663,660164632071) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 21400 100 (660164644008,660164646406) bracket21400

set_option maxRecDepth 4000 in
private theorem bracket21600 : TwinProductBracket 1000000000000 21600 (660164611180,660164613601) := by
  have hc : twinRoundedRun 21500 100 (660164629663,660164632071) = (660164611180,660164613601) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 21500 100 (660164629663,660164632071) bracket21500

set_option maxRecDepth 4000 in
private theorem bracket21700 : TwinProductBracket 1000000000000 21700 (660164598487,660164600917) := by
  have hc : twinRoundedRun 21600 100 (660164611180,660164613601) = (660164598487,660164600917) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 21600 100 (660164611180,660164613601) bracket21600

set_option maxRecDepth 4000 in
private theorem bracket21800 : TwinProductBracket 1000000000000 21800 (660164583130,660164585571) := by
  have hc : twinRoundedRun 21700 100 (660164598487,660164600917) = (660164583130,660164585571) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 21700 100 (660164598487,660164600917) bracket21700

set_option maxRecDepth 4000 in
private theorem bracket21900 : TwinProductBracket 1000000000000 21900 (660164567911,660164570363) := by
  have hc : twinRoundedRun 21800 100 (660164583130,660164585571) = (660164567911,660164570363) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 21800 100 (660164583130,660164585571) bracket21800

set_option maxRecDepth 4000 in
private theorem bracket22000 : TwinProductBracket 1000000000000 22000 (660164556951,660164559411) := by
  have hc : twinRoundedRun 21900 100 (660164567911,660164570363) = (660164556951,660164559411) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 21900 100 (660164567911,660164570363) bracket21900

set_option maxRecDepth 4000 in
private theorem bracket22100 : TwinProductBracket 1000000000000 22100 (660164539294,660164541767) := by
  have hc : twinRoundedRun 22000 100 (660164556951,660164559411) = (660164539294,660164541767) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 22000 100 (660164556951,660164559411) bracket22000

set_option maxRecDepth 4000 in
private theorem bracket22200 : TwinProductBracket 1000000000000 22200 (660164523137,660164525622) := by
  have hc : twinRoundedRun 22100 100 (660164539294,660164541767) = (660164523137,660164525622) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 22100 100 (660164539294,660164541767) bracket22100

set_option maxRecDepth 4000 in
private theorem bracket22300 : TwinProductBracket 1000000000000 22300 (660164511149,660164513643) := by
  have hc : twinRoundedRun 22200 100 (660164523137,660164525622) = (660164511149,660164513643) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 22200 100 (660164523137,660164525622) bracket22200

set_option maxRecDepth 4000 in
private theorem bracket22400 : TwinProductBracket 1000000000000 22400 (660164499256,660164501759) := by
  have hc : twinRoundedRun 22300 100 (660164511149,660164513643) = (660164499256,660164501759) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 22300 100 (660164511149,660164513643) bracket22300

set_option maxRecDepth 4000 in
private theorem bracket22500 : TwinProductBracket 1000000000000 22500 (660164488774,660164491285) := by
  have hc : twinRoundedRun 22400 100 (660164499256,660164501759) = (660164488774,660164491285) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 22400 100 (660164499256,660164501759) bracket22400

set_option maxRecDepth 4000 in
private theorem bracket22600 : TwinProductBracket 1000000000000 22600 (660164477077,660164479597) := by
  have hc : twinRoundedRun 22500 100 (660164488774,660164491285) = (660164477077,660164479597) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 22500 100 (660164488774,660164491285) bracket22500

set_option maxRecDepth 4000 in
private theorem bracket22700 : TwinProductBracket 1000000000000 22700 (660164461634,660164464166) := by
  have hc : twinRoundedRun 22600 100 (660164477077,660164479597) = (660164461634,660164464166) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 22600 100 (660164477077,660164479597) bracket22600

set_option maxRecDepth 4000 in
private theorem bracket22800 : TwinProductBracket 1000000000000 22800 (660164447594,660164450137) := by
  have hc : twinRoundedRun 22700 100 (660164461634,660164464166) = (660164447594,660164450137) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 22700 100 (660164461634,660164464166) bracket22700

set_option maxRecDepth 4000 in
private theorem bracket22900 : TwinProductBracket 1000000000000 22900 (660164437468,660164440019) := by
  have hc : twinRoundedRun 22800 100 (660164447594,660164450137) = (660164437468,660164440019) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 22800 100 (660164447594,660164450137) bracket22800

set_option maxRecDepth 4000 in
private theorem bracket23000 : TwinProductBracket 1000000000000 23000 (660164426177,660164428737) := by
  have hc : twinRoundedRun 22900 100 (660164437468,660164440019) = (660164426177,660164428737) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 22900 100 (660164437468,660164440019) bracket22900

set_option maxRecDepth 4000 in
private theorem bracket23100 : TwinProductBracket 1000000000000 23100 (660164406283,660164408859) := by
  have hc : twinRoundedRun 23000 100 (660164426177,660164428737) = (660164406283,660164408859) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 23000 100 (660164426177,660164428737) bracket23000

set_option maxRecDepth 4000 in
private theorem bracket23200 : TwinProductBracket 1000000000000 23200 (660164396433,660164399017) := by
  have hc : twinRoundedRun 23100 100 (660164406283,660164408859) = (660164396433,660164399017) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 23100 100 (660164406283,660164408859) bracket23100

set_option maxRecDepth 4000 in
private theorem bracket23300 : TwinProductBracket 1000000000000 23300 (660164384216,660164386810) := by
  have hc : twinRoundedRun 23200 100 (660164396433,660164399017) = (660164384216,660164386810) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 23200 100 (660164396433,660164399017) bracket23200

set_option maxRecDepth 4000 in
private theorem bracket23400 : TwinProductBracket 1000000000000 23400 (660164373312,660164375915) := by
  have hc : twinRoundedRun 23300 100 (660164384216,660164386810) = (660164373312,660164375915) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 23300 100 (660164384216,660164386810) bracket23300

set_option maxRecDepth 4000 in
private theorem bracket23500 : TwinProductBracket 1000000000000 23500 (660164366108,660164368717) := by
  have hc : twinRoundedRun 23400 100 (660164373312,660164375915) = (660164366108,660164368717) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 23400 100 (660164373312,660164375915) bracket23400

set_option maxRecDepth 4000 in
private theorem bracket23600 : TwinProductBracket 1000000000000 23600 (660164351825,660164354446) := by
  have hc : twinRoundedRun 23500 100 (660164366108,660164368717) = (660164351825,660164354446) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 23500 100 (660164366108,660164368717) bracket23500

set_option maxRecDepth 4000 in
private theorem bracket23700 : TwinProductBracket 1000000000000 23700 (660164337651,660164340284) := by
  have hc : twinRoundedRun 23600 100 (660164351825,660164354446) = (660164337651,660164340284) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 23600 100 (660164351825,660164354446) bracket23600

set_option maxRecDepth 4000 in
private theorem bracket23800 : TwinProductBracket 1000000000000 23800 (660164327116,660164329758) := by
  have hc : twinRoundedRun 23700 100 (660164337651,660164340284) = (660164327116,660164329758) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 23700 100 (660164337651,660164340284) bracket23700

set_option maxRecDepth 4000 in
private theorem bracket23900 : TwinProductBracket 1000000000000 23900 (660164312025,660164314680) := by
  have hc : twinRoundedRun 23800 100 (660164327116,660164329758) = (660164312025,660164314680) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 23800 100 (660164327116,660164329758) bracket23800

set_option maxRecDepth 4000 in
private theorem bracket24000 : TwinProductBracket 1000000000000 24000 (660164301661,660164304325) := by
  have hc : twinRoundedRun 23900 100 (660164312025,660164314680) = (660164301661,660164304325) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 23900 100 (660164312025,660164314680) bracket23900

set_option maxRecDepth 4000 in
private theorem bracket24100 : TwinProductBracket 1000000000000 24100 (660164286814,660164289491) := by
  have hc : twinRoundedRun 24000 100 (660164301661,660164304325) = (660164286814,660164289491) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 24000 100 (660164301661,660164304325) bracket24000

set_option maxRecDepth 4000 in
private theorem bracket24200 : TwinProductBracket 1000000000000 24200 (660164273214,660164275903) := by
  have hc : twinRoundedRun 24100 100 (660164286814,660164289491) = (660164273214,660164275903) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 24100 100 (660164286814,660164289491) bracket24100

set_option maxRecDepth 4000 in
private theorem bracket24300 : TwinProductBracket 1000000000000 24300 (660164265345,660164268041) := by
  have hc : twinRoundedRun 24200 100 (660164273214,660164275903) = (660164265345,660164268041) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 24200 100 (660164273214,660164275903) bracket24200

set_option maxRecDepth 4000 in
private theorem bracket24400 : TwinProductBracket 1000000000000 24400 (660164256439,660164259143) := by
  have hc : twinRoundedRun 24300 100 (660164265345,660164268041) = (660164256439,660164259143) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 24300 100 (660164265345,660164268041) bracket24300

set_option maxRecDepth 4000 in
private theorem bracket24500 : TwinProductBracket 1000000000000 24500 (660164245386,660164248100) := by
  have hc : twinRoundedRun 24400 100 (660164256439,660164259143) = (660164245386,660164248100) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 24400 100 (660164256439,660164259143) bracket24400

set_option maxRecDepth 4000 in
private theorem bracket24600 : TwinProductBracket 1000000000000 24600 (660164236614,660164239336) := by
  have hc : twinRoundedRun 24500 100 (660164245386,660164248100) = (660164236614,660164239336) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 24500 100 (660164245386,660164248100) bracket24500

set_option maxRecDepth 4000 in
private theorem bracket24700 : TwinProductBracket 1000000000000 24700 (660164226839,660164229570) := by
  have hc : twinRoundedRun 24600 100 (660164236614,660164239336) = (660164226839,660164229570) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 24600 100 (660164236614,660164239336) bracket24600

set_option maxRecDepth 4000 in
private theorem bracket24800 : TwinProductBracket 1000000000000 24800 (660164218220,660164220959) := by
  have hc : twinRoundedRun 24700 100 (660164226839,660164229570) = (660164218220,660164220959) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 24700 100 (660164226839,660164229570) bracket24700

set_option maxRecDepth 4000 in
private theorem bracket24900 : TwinProductBracket 1000000000000 24900 (660164209663,660164212410) := by
  have hc : twinRoundedRun 24800 100 (660164218220,660164220959) = (660164209663,660164212410) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 24800 100 (660164218220,660164220959) bracket24800

set_option maxRecDepth 4000 in
private theorem bracket25000 : TwinProductBracket 1000000000000 25000 (660164197989,660164200747) := by
  have hc : twinRoundedRun 24900 100 (660164209663,660164212410) = (660164197989,660164200747) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 24900 100 (660164209663,660164212410) bracket24900

set_option maxRecDepth 4000 in
private theorem bracket25100 : TwinProductBracket 1000000000000 25100 (660164189569,660164192335) := by
  have hc : twinRoundedRun 25000 100 (660164197989,660164200747) = (660164189569,660164192335) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 25000 100 (660164197989,660164200747) bracket25000

set_option maxRecDepth 4000 in
private theorem bracket25200 : TwinProductBracket 1000000000000 25200 (660164178080,660164180857) := by
  have hc : twinRoundedRun 25100 100 (660164189569,660164192335) = (660164178080,660164180857) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 25100 100 (660164189569,660164192335) bracket25100

set_option maxRecDepth 4000 in
private theorem bracket25300 : TwinProductBracket 1000000000000 25300 (660164170822,660164173606) := by
  have hc : twinRoundedRun 25200 100 (660164178080,660164180857) = (660164170822,660164173606) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 25200 100 (660164178080,660164180857) bracket25200

set_option maxRecDepth 4000 in
private theorem bracket25400 : TwinProductBracket 1000000000000 25400 (660164158476,660164161272) := by
  have hc : twinRoundedRun 25300 100 (660164170822,660164173606) = (660164158476,660164161272) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 25300 100 (660164170822,660164173606) bracket25300

set_option maxRecDepth 4000 in
private theorem bracket25500 : TwinProductBracket 1000000000000 25500 (660164148273,660164151079) := by
  have hc : twinRoundedRun 25400 100 (660164158476,660164161272) = (660164148273,660164151079) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 25400 100 (660164158476,660164161272) bracket25400

set_option maxRecDepth 4000 in
private theorem bracket25600 : TwinProductBracket 1000000000000 25600 (660164140184,660164142998) := by
  have hc : twinRoundedRun 25500 100 (660164148273,660164151079) = (660164140184,660164142998) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 25500 100 (660164148273,660164151079) bracket25500

set_option maxRecDepth 4000 in
private theorem bracket25700 : TwinProductBracket 1000000000000 25700 (660164128129,660164130955) := by
  have hc : twinRoundedRun 25600 100 (660164140184,660164142998) = (660164128129,660164130955) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 25600 100 (660164140184,660164142998) bracket25600

set_option maxRecDepth 4000 in
private theorem bracket25800 : TwinProductBracket 1000000000000 25800 (660164118168,660164121004) := by
  have hc : twinRoundedRun 25700 100 (660164128129,660164130955) = (660164118168,660164121004) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 25700 100 (660164128129,660164130955) bracket25700

set_option maxRecDepth 4000 in
private theorem bracket25900 : TwinProductBracket 1000000000000 25900 (660164110258,660164113102) := by
  have hc : twinRoundedRun 25800 100 (660164118168,660164121004) = (660164110258,660164113102) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 25800 100 (660164118168,660164121004) bracket25800

set_option maxRecDepth 4000 in
private theorem bracket26000 : TwinProductBracket 1000000000000 26000 (660164098487,660164101343) := by
  have hc : twinRoundedRun 25900 100 (660164110258,660164113102) = (660164098487,660164101343) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 25900 100 (660164110258,660164113102) bracket25900

set_option maxRecDepth 4000 in
private theorem bracket26100 : TwinProductBracket 1000000000000 26100 (660164090695,660164093559) := by
  have hc : twinRoundedRun 26000 100 (660164098487,660164101343) = (660164090695,660164093559) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 26000 100 (660164098487,660164101343) bracket26000

set_option maxRecDepth 4000 in
private theorem bracket26200 : TwinProductBracket 1000000000000 26200 (660164080067,660164082942) := by
  have hc : twinRoundedRun 26100 100 (660164090695,660164093559) = (660164080067,660164082942) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 26100 100 (660164090695,660164093559) bracket26100

set_option maxRecDepth 4000 in
private theorem bracket26300 : TwinProductBracket 1000000000000 26300 (660164069521,660164072407) := by
  have hc : twinRoundedRun 26200 100 (660164080067,660164082942) = (660164069521,660164072407) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 26200 100 (660164080067,660164082942) bracket26200

set_option maxRecDepth 4000 in
private theorem bracket26400 : TwinProductBracket 1000000000000 26400 (660164060010,660164062906) := by
  have hc : twinRoundedRun 26300 100 (660164069521,660164072407) = (660164060010,660164062906) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 26300 100 (660164069521,660164072407) bracket26300

set_option maxRecDepth 4000 in
private theorem bracket26500 : TwinProductBracket 1000000000000 26500 (660164050567,660164053473) := by
  have hc : twinRoundedRun 26400 100 (660164060010,660164062906) = (660164050567,660164053473) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 26400 100 (660164060010,660164062906) bracket26400

set_option maxRecDepth 4000 in
private theorem bracket26600 : TwinProductBracket 1000000000000 26600 (660164043072,660164045986) := by
  have hc : twinRoundedRun 26500 100 (660164050567,660164053473) = (660164043072,660164045986) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 26500 100 (660164050567,660164053473) bracket26500

set_option maxRecDepth 4000 in
private theorem bracket26700 : TwinProductBracket 1000000000000 26700 (660164033781,660164036705) := by
  have hc : twinRoundedRun 26600 100 (660164043072,660164045986) = (660164033781,660164036705) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 26600 100 (660164043072,660164045986) bracket26600

set_option maxRecDepth 4000 in
private theorem bracket26800 : TwinProductBracket 1000000000000 26800 (660164023614,660164026549) := by
  have hc : twinRoundedRun 26700 100 (660164033781,660164036705) = (660164023614,660164026549) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 26700 100 (660164033781,660164036705) bracket26700

set_option maxRecDepth 4000 in
private theorem bracket26900 : TwinProductBracket 1000000000000 26900 (660164012622,660164015569) := by
  have hc : twinRoundedRun 26800 100 (660164023614,660164026549) = (660164012622,660164015569) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 26800 100 (660164023614,660164026549) bracket26800

set_option maxRecDepth 4000 in
private theorem bracket27000 : TwinProductBracket 1000000000000 27000 (660164003529,660164006486) := by
  have hc : twinRoundedRun 26900 100 (660164012622,660164015569) = (660164003529,660164006486) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 26900 100 (660164012622,660164015569) bracket26900

set_option maxRecDepth 4000 in
private theorem bracket27100 : TwinProductBracket 1000000000000 27100 (660163994504,660163997471) := by
  have hc : twinRoundedRun 27000 100 (660164003529,660164006486) = (660163994504,660163997471) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 27000 100 (660164003529,660164006486) bracket27000

set_option maxRecDepth 4000 in
private theorem bracket27200 : TwinProductBracket 1000000000000 27200 (660163987332,660163990307) := by
  have hc : twinRoundedRun 27100 100 (660163994504,660163997471) = (660163987332,660163990307) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 27100 100 (660163994504,660163997471) bracket27100

set_option maxRecDepth 4000 in
private theorem bracket27300 : TwinProductBracket 1000000000000 27300 (660163978445,660163981430) := by
  have hc : twinRoundedRun 27200 100 (660163987332,660163990307) = (660163978445,660163981430) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 27200 100 (660163987332,660163990307) bracket27200

set_option maxRecDepth 4000 in
private theorem bracket27400 : TwinProductBracket 1000000000000 27400 (660163974033,660163977023) := by
  have hc : twinRoundedRun 27300 100 (660163978445,660163981430) = (660163974033,660163977023) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 27300 100 (660163978445,660163981430) bracket27300

set_option maxRecDepth 4000 in
private theorem bracket27500 : TwinProductBracket 1000000000000 27500 (660163965264,660163968264) := by
  have hc : twinRoundedRun 27400 100 (660163974033,660163977023) = (660163965264,660163968264) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 27400 100 (660163974033,660163977023) bracket27400

set_option maxRecDepth 4000 in
private theorem bracket27600 : TwinProductBracket 1000000000000 27600 (660163958299,660163961307) := by
  have hc : twinRoundedRun 27500 100 (660163965264,660163968264) = (660163958299,660163961307) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 27500 100 (660163965264,660163968264) bracket27500

set_option maxRecDepth 4000 in
private theorem bracket27700 : TwinProductBracket 1000000000000 27700 (660163950525,660163953542) := by
  have hc : twinRoundedRun 27600 100 (660163958299,660163961307) = (660163950525,660163953542) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 27600 100 (660163958299,660163961307) bracket27600

set_option maxRecDepth 4000 in
private theorem bracket27800 : TwinProductBracket 1000000000000 27800 (660163938522,660163941553) := by
  have hc : twinRoundedRun 27700 100 (660163950525,660163953542) = (660163938522,660163941553) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 27700 100 (660163950525,660163953542) bracket27700

set_option maxRecDepth 4000 in
private theorem bracket27900 : TwinProductBracket 1000000000000 27900 (660163930850,660163933890) := by
  have hc : twinRoundedRun 27800 100 (660163938522,660163941553) = (660163930850,660163933890) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 27800 100 (660163938522,660163941553) bracket27800

set_option maxRecDepth 4000 in
private theorem bracket28000 : TwinProductBracket 1000000000000 28000 (660163921546,660163924597) := by
  have hc : twinRoundedRun 27900 100 (660163930850,660163933890) = (660163921546,660163924597) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 27900 100 (660163930850,660163933890) bracket27900

set_option maxRecDepth 4000 in
private theorem bracket28100 : TwinProductBracket 1000000000000 28100 (660163912314,660163915376) := by
  have hc : twinRoundedRun 28000 100 (660163921546,660163924597) = (660163912314,660163915376) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 28000 100 (660163921546,660163924597) bracket28000

set_option maxRecDepth 4000 in
private theorem bracket28200 : TwinProductBracket 1000000000000 28200 (660163906476,660163909545) := by
  have hc : twinRoundedRun 28100 100 (660163912314,660163915376) = (660163906476,660163909545) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 28100 100 (660163912314,660163915376) bracket28100

set_option maxRecDepth 4000 in
private theorem bracket28300 : TwinProductBracket 1000000000000 28300 (660163899028,660163902106) := by
  have hc : twinRoundedRun 28200 100 (660163906476,660163909545) = (660163899028,660163902106) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 28200 100 (660163906476,660163909545) bracket28200

set_option maxRecDepth 4000 in
private theorem bracket28400 : TwinProductBracket 1000000000000 28400 (660163893273,660163896358) := by
  have hc : twinRoundedRun 28300 100 (660163899028,660163902106) = (660163893273,660163896358) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 28300 100 (660163899028,660163902106) bracket28300

set_option maxRecDepth 4000 in
private theorem bracket28500 : TwinProductBracket 1000000000000 28500 (660163884293,660163887389) := by
  have hc : twinRoundedRun 28400 100 (660163893273,660163896358) = (660163884293,660163887389) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 28400 100 (660163893273,660163896358) bracket28400

set_option maxRecDepth 4000 in
private theorem bracket28600 : TwinProductBracket 1000000000000 28600 (660163874571,660163877679) := by
  have hc : twinRoundedRun 28500 100 (660163884293,660163887389) = (660163874571,660163877679) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 28500 100 (660163884293,660163887389) bracket28500

set_option maxRecDepth 4000 in
private theorem bracket28700 : TwinProductBracket 1000000000000 28700 (660163863301,660163866423) := by
  have hc : twinRoundedRun 28600 100 (660163874571,660163877679) = (660163863301,660163866423) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 28600 100 (660163874571,660163877679) bracket28600

set_option maxRecDepth 4000 in
private theorem bracket28800 : TwinProductBracket 1000000000000 28800 (660163855308,660163858440) := by
  have hc : twinRoundedRun 28700 100 (660163863301,660163866423) = (660163855308,660163858440) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 28700 100 (660163863301,660163866423) bracket28700

set_option maxRecDepth 4000 in
private theorem bracket28900 : TwinProductBracket 1000000000000 28900 (660163848161,660163851302) := by
  have hc : twinRoundedRun 28800 100 (660163855308,660163858440) = (660163848161,660163851302) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 28800 100 (660163855308,660163858440) bracket28800

set_option maxRecDepth 4000 in
private theorem bracket29000 : TwinProductBracket 1000000000000 29000 (660163841849,660163844998) := by
  have hc : twinRoundedRun 28900 100 (660163848161,660163851302) = (660163841849,660163844998) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 28900 100 (660163848161,660163851302) bracket28900

set_option maxRecDepth 4000 in
private theorem bracket29100 : TwinProductBracket 1000000000000 29100 (660163834798,660163837956) := by
  have hc : twinRoundedRun 29000 100 (660163841849,660163844998) = (660163834798,660163837956) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 29000 100 (660163841849,660163844998) bracket29000

set_option maxRecDepth 4000 in
private theorem bracket29200 : TwinProductBracket 1000000000000 29200 (660163826245,660163829414) := by
  have hc : twinRoundedRun 29100 100 (660163834798,660163837956) = (660163826245,660163829414) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 29100 100 (660163834798,660163837956) bracket29100

set_option maxRecDepth 4000 in
private theorem bracket29300 : TwinProductBracket 1000000000000 29300 (660163818519,660163821698) := by
  have hc : twinRoundedRun 29200 100 (660163826245,660163829414) = (660163818519,660163821698) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 29200 100 (660163826245,660163829414) bracket29200

set_option maxRecDepth 4000 in
private theorem bracket29400 : TwinProductBracket 1000000000000 29400 (660163810086,660163813276) := by
  have hc : twinRoundedRun 29300 100 (660163818519,660163821698) = (660163810086,660163813276) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 29300 100 (660163818519,660163821698) bracket29300

set_option maxRecDepth 4000 in
private theorem bracket29500 : TwinProductBracket 1000000000000 29500 (660163803225,660163806424) := by
  have hc : twinRoundedRun 29400 100 (660163810086,660163813276) = (660163803225,660163806424) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 29400 100 (660163810086,660163813276) bracket29400

set_option maxRecDepth 4000 in
private theorem bracket29600 : TwinProductBracket 1000000000000 29600 (660163795662,660163798871) := by
  have hc : twinRoundedRun 29500 100 (660163803225,660163806424) = (660163795662,660163798871) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 29500 100 (660163803225,660163806424) bracket29500

set_option maxRecDepth 4000 in
private theorem bracket29700 : TwinProductBracket 1000000000000 29700 (660163789650,660163792867) := by
  have hc : twinRoundedRun 29600 100 (660163795662,660163798871) = (660163789650,660163792867) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 29600 100 (660163795662,660163798871) bracket29600

set_option maxRecDepth 4000 in
private theorem bracket29800 : TwinProductBracket 1000000000000 29800 (660163784425,660163787649) := by
  have hc : twinRoundedRun 29700 100 (660163789650,660163792867) = (660163784425,660163787649) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 29700 100 (660163789650,660163792867) bracket29700

set_option maxRecDepth 4000 in
private theorem bracket29900 : TwinProductBracket 1000000000000 29900 (660163777011,660163780245) := by
  have hc : twinRoundedRun 29800 100 (660163784425,660163787649) = (660163777011,660163780245) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 29800 100 (660163784425,660163787649) bracket29800

set_option maxRecDepth 4000 in
private theorem bracket30000 : TwinProductBracket 1000000000000 30000 (660163771854,660163775095) := by
  have hc : twinRoundedRun 29900 100 (660163777011,660163780245) = (660163771854,660163775095) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 29900 100 (660163777011,660163780245) bracket29900

set_option maxRecDepth 4000 in
private theorem bracket30100 : TwinProductBracket 1000000000000 30100 (660163765271,660163768521) := by
  have hc : twinRoundedRun 30000 100 (660163771854,660163775095) = (660163765271,660163768521) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 30000 100 (660163771854,660163775095) bracket30000

set_option maxRecDepth 4000 in
private theorem bracket30200 : TwinProductBracket 1000000000000 30200 (660163756547,660163759809) := by
  have hc : twinRoundedRun 30100 100 (660163765271,660163768521) = (660163756547,660163759809) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 30100 100 (660163765271,660163768521) bracket30100

set_option maxRecDepth 4000 in
private theorem bracket30300 : TwinProductBracket 1000000000000 30300 (660163750048,660163753319) := by
  have hc : twinRoundedRun 30200 100 (660163756547,660163759809) = (660163750048,660163753319) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 30200 100 (660163756547,660163759809) bracket30200

set_option maxRecDepth 4000 in
private theorem bracket30400 : TwinProductBracket 1000000000000 30400 (660163743591,660163746871) := by
  have hc : twinRoundedRun 30300 100 (660163750048,660163753319) = (660163743591,660163746871) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 30300 100 (660163750048,660163753319) bracket30300

set_option maxRecDepth 4000 in
private theorem bracket30500 : TwinProductBracket 1000000000000 30500 (660163737180,660163740469) := by
  have hc : twinRoundedRun 30400 100 (660163743591,660163746871) = (660163737180,660163740469) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 30400 100 (660163743591,660163746871) bracket30400

set_option maxRecDepth 4000 in
private theorem bracket30600 : TwinProductBracket 1000000000000 30600 (660163730808,660163734106) := by
  have hc : twinRoundedRun 30500 100 (660163737180,660163740469) = (660163730808,660163734106) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 30500 100 (660163737180,660163740469) bracket30500

set_option maxRecDepth 4000 in
private theorem bracket30700 : TwinProductBracket 1000000000000 30700 (660163724484,660163727791) := by
  have hc : twinRoundedRun 30600 100 (660163730808,660163734106) = (660163724484,660163727791) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 30600 100 (660163730808,660163734106) bracket30600

set_option maxRecDepth 4000 in
private theorem bracket30800 : TwinProductBracket 1000000000000 30800 (660163718891,660163722206) := by
  have hc : twinRoundedRun 30700 100 (660163724484,660163727791) = (660163718891,660163722206) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 30700 100 (660163724484,660163727791) bracket30700

set_option maxRecDepth 4000 in
private theorem bracket30900 : TwinProductBracket 1000000000000 30900 (660163709865,660163713193) := by
  have hc : twinRoundedRun 30800 100 (660163718891,660163722206) = (660163709865,660163713193) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 30800 100 (660163718891,660163722206) bracket30800

set_option maxRecDepth 4000 in
private theorem bracket31000 : TwinProductBracket 1000000000000 31000 (660163704347,660163707683) := by
  have hc : twinRoundedRun 30900 100 (660163709865,660163713193) = (660163704347,660163707683) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 30900 100 (660163709865,660163713193) bracket30900

set_option maxRecDepth 4000 in
private theorem bracket31100 : TwinProductBracket 1000000000000 31100 (660163697496,660163700842) := by
  have hc : twinRoundedRun 31000 100 (660163704347,660163707683) = (660163697496,660163700842) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 31000 100 (660163704347,660163707683) bracket31000

set_option maxRecDepth 4000 in
private theorem bracket31200 : TwinProductBracket 1000000000000 31200 (660163689330,660163692688) := by
  have hc : twinRoundedRun 31100 100 (660163697496,660163700842) = (660163689330,660163692688) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 31100 100 (660163697496,660163700842) bracket31100

set_option maxRecDepth 4000 in
private theorem bracket31300 : TwinProductBracket 1000000000000 31300 (660163681887,660163685256) := by
  have hc : twinRoundedRun 31200 100 (660163689330,660163692688) = (660163681887,660163685256) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 31200 100 (660163689330,660163692688) bracket31200

set_option maxRecDepth 4000 in
private theorem bracket31400 : TwinProductBracket 1000000000000 31400 (660163673823,660163677204) := by
  have hc : twinRoundedRun 31300 100 (660163681887,660163685256) = (660163673823,660163677204) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 31300 100 (660163681887,660163685256) bracket31300

set_option maxRecDepth 4000 in
private theorem bracket31500 : TwinProductBracket 1000000000000 31500 (660163671156,660163674541) := by
  have hc : twinRoundedRun 31400 100 (660163673823,660163677204) = (660163671156,660163674541) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 31400 100 (660163673823,660163677204) bracket31400

set_option maxRecDepth 4000 in
private theorem bracket31600 : TwinProductBracket 1000000000000 31600 (660163664516,660163667911) := by
  have hc : twinRoundedRun 31500 100 (660163671156,660163674541) = (660163664516,660163667911) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 31500 100 (660163671156,660163674541) bracket31500

set_option maxRecDepth 4000 in
private theorem bracket31700 : TwinProductBracket 1000000000000 31700 (660163657919,660163661324) := by
  have hc : twinRoundedRun 31600 100 (660163664516,660163667911) = (660163657919,660163661324) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 31600 100 (660163664516,660163667911) bracket31600

set_option maxRecDepth 4000 in
private theorem bracket31800 : TwinProductBracket 1000000000000 31800 (660163651365,660163654780) := by
  have hc : twinRoundedRun 31700 100 (660163657919,660163661324) = (660163651365,660163654780) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 31700 100 (660163657919,660163661324) bracket31700

set_option maxRecDepth 4000 in
private theorem bracket31900 : TwinProductBracket 1000000000000 31900 (660163646809,660163650231) := by
  have hc : twinRoundedRun 31800 100 (660163651365,660163654780) = (660163646809,660163650231) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 31800 100 (660163651365,660163654780) bracket31800

set_option maxRecDepth 4000 in
private theorem bracket32000 : TwinProductBracket 1000000000000 32000 (660163642928,660163646356) := by
  have hc : twinRoundedRun 31900 100 (660163646809,660163650231) = (660163642928,660163646356) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 31900 100 (660163646809,660163650231) bracket31900

set_option maxRecDepth 4000 in
private theorem bracket32100 : TwinProductBracket 1000000000000 32100 (660163634569,660163638010) := by
  have hc : twinRoundedRun 32000 100 (660163642928,660163646356) = (660163634569,660163638010) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 32000 100 (660163642928,660163646356) bracket32000

set_option maxRecDepth 4000 in
private theorem bracket32200 : TwinProductBracket 1000000000000 32200 (660163628817,660163632267) := by
  have hc : twinRoundedRun 32100 100 (660163634569,660163638010) = (660163628817,660163632267) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 32100 100 (660163634569,660163638010) bracket32100

set_option maxRecDepth 4000 in
private theorem bracket32300 : TwinProductBracket 1000000000000 32300 (660163623100,660163626559) := by
  have hc : twinRoundedRun 32200 100 (660163628817,660163632267) = (660163623100,660163626559) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 32200 100 (660163628817,660163632267) bracket32200

set_option maxRecDepth 4000 in
private theorem bracket32400 : TwinProductBracket 1000000000000 32400 (660163614891,660163618363) := by
  have hc : twinRoundedRun 32300 100 (660163623100,660163626559) = (660163614891,660163618363) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 32300 100 (660163623100,660163626559) bracket32300

set_option maxRecDepth 4000 in
private theorem bracket32500 : TwinProductBracket 1000000000000 32500 (660163607986,660163611469) := by
  have hc : twinRoundedRun 32400 100 (660163614891,660163618363) = (660163607986,660163611469) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 32400 100 (660163614891,660163618363) bracket32400

set_option maxRecDepth 4000 in
private theorem bracket32600 : TwinProductBracket 1000000000000 32600 (660163601127,660163604621) := by
  have hc : twinRoundedRun 32500 100 (660163607986,660163611469) = (660163601127,660163604621) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 32500 100 (660163607986,660163611469) bracket32500

set_option maxRecDepth 4000 in
private theorem bracket32700 : TwinProductBracket 1000000000000 32700 (660163595546,660163599049) := by
  have hc : twinRoundedRun 32600 100 (660163601127,660163604621) = (660163595546,660163599049) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 32600 100 (660163601127,660163604621) bracket32600

set_option maxRecDepth 4000 in
private theorem bracket32800 : TwinProductBracket 1000000000000 32800 (660163589387,660163592900) := by
  have hc : twinRoundedRun 32700 100 (660163595546,660163599049) = (660163589387,660163592900) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 32700 100 (660163595546,660163599049) bracket32700

set_option maxRecDepth 4000 in
private theorem bracket32900 : TwinProductBracket 1000000000000 32900 (660163584484,660163588005) := by
  have hc : twinRoundedRun 32800 100 (660163589387,660163592900) = (660163584484,660163588005) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 32800 100 (660163589387,660163592900) bracket32800

set_option maxRecDepth 4000 in
private theorem bracket33000 : TwinProductBracket 1000000000000 33000 (660163576575,660163580109) := by
  have hc : twinRoundedRun 32900 100 (660163584484,660163588005) = (660163576575,660163580109) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 32900 100 (660163584484,660163588005) bracket32900

set_option maxRecDepth 4000 in
private theorem bracket33100 : TwinProductBracket 1000000000000 33100 (660163570527,660163574071) := by
  have hc : twinRoundedRun 33000 100 (660163576575,660163580109) = (660163570527,660163574071) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 33000 100 (660163576575,660163580109) bracket33000

set_option maxRecDepth 4000 in
private theorem bracket33200 : TwinProductBracket 1000000000000 33200 (660163564516,660163568070) := by
  have hc : twinRoundedRun 33100 100 (660163570527,660163574071) = (660163564516,660163568070) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 33100 100 (660163570527,660163574071) bracket33100

set_option maxRecDepth 4000 in
private theorem bracket33300 : TwinProductBracket 1000000000000 33300 (660163560929,660163564489) := by
  have hc : twinRoundedRun 33200 100 (660163564516,660163568070) = (660163560929,660163564489) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 33200 100 (660163564516,660163568070) bracket33200

set_option maxRecDepth 4000 in
private theorem bracket33400 : TwinProductBracket 1000000000000 33400 (660163553797,660163557369) := by
  have hc : twinRoundedRun 33300 100 (660163560929,660163564489) = (660163553797,660163557369) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 33300 100 (660163560929,660163564489) bracket33300

set_option maxRecDepth 4000 in
private theorem bracket33500 : TwinProductBracket 1000000000000 33500 (660163547892,660163551474) := by
  have hc : twinRoundedRun 33400 100 (660163553797,660163557369) = (660163547892,660163551474) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 33400 100 (660163553797,660163557369) bracket33400

set_option maxRecDepth 4000 in
private theorem bracket33600 : TwinProductBracket 1000000000000 33600 (660163540850,660163544444) := by
  have hc : twinRoundedRun 33500 100 (660163547892,660163551474) = (660163540850,660163544444) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 33500 100 (660163547892,660163551474) bracket33500

set_option maxRecDepth 4000 in
private theorem bracket33700 : TwinProductBracket 1000000000000 33700 (660163535007,660163538611) := by
  have hc : twinRoundedRun 33600 100 (660163540850,660163544444) = (660163535007,660163538611) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 33600 100 (660163540850,660163544444) bracket33600

set_option maxRecDepth 4000 in
private theorem bracket33800 : TwinProductBracket 1000000000000 33800 (660163528048,660163531664) := by
  have hc : twinRoundedRun 33700 100 (660163535007,660163538611) = (660163528048,660163531664) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 33700 100 (660163535007,660163538611) bracket33700

set_option maxRecDepth 4000 in
private theorem bracket33900 : TwinProductBracket 1000000000000 33900 (660163522283,660163525909) := by
  have hc : twinRoundedRun 33800 100 (660163528048,660163531664) = (660163522283,660163525909) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 33800 100 (660163528048,660163531664) bracket33800

set_option maxRecDepth 4000 in
private theorem bracket34000 : TwinProductBracket 1000000000000 34000 (660163517694,660163521328) := by
  have hc : twinRoundedRun 33900 100 (660163522283,660163525909) = (660163517694,660163521328) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 33900 100 (660163522283,660163525909) bracket33900

set_option maxRecDepth 4000 in
private theorem bracket34100 : TwinProductBracket 1000000000000 34100 (660163514271,660163517911) := by
  have hc : twinRoundedRun 34000 100 (660163517694,660163521328) = (660163514271,660163517911) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 34000 100 (660163517694,660163521328) bracket34000

set_option maxRecDepth 4000 in
private theorem bracket34200 : TwinProductBracket 1000000000000 34200 (660163509172,660163512821) := by
  have hc : twinRoundedRun 34100 100 (660163514271,660163517911) = (660163509172,660163512821) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 34100 100 (660163514271,660163517911) bracket34100

set_option maxRecDepth 4000 in
private theorem bracket34300 : TwinProductBracket 1000000000000 34300 (660163502975,660163506635) := by
  have hc : twinRoundedRun 34200 100 (660163509172,660163512821) = (660163502975,660163506635) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 34200 100 (660163509172,660163512821) bracket34200

set_option maxRecDepth 4000 in
private theorem bracket34400 : TwinProductBracket 1000000000000 34400 (660163496811,660163500482) := by
  have hc : twinRoundedRun 34300 100 (660163502975,660163506635) = (660163496811,660163500482) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 34300 100 (660163502975,660163506635) bracket34300

set_option maxRecDepth 4000 in
private theorem bracket34500 : TwinProductBracket 1000000000000 34500 (660163491245,660163494926) := by
  have hc : twinRoundedRun 34400 100 (660163496811,660163500482) = (660163491245,660163494926) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 34400 100 (660163496811,660163500482) bracket34400

set_option maxRecDepth 4000 in
private theorem bracket34600 : TwinProductBracket 1000000000000 34600 (660163485706,660163489397) := by
  have hc : twinRoundedRun 34500 100 (660163491245,660163494926) = (660163485706,660163489397) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 34500 100 (660163491245,660163494926) bracket34500

set_option maxRecDepth 4000 in
private theorem bracket34700 : TwinProductBracket 1000000000000 34700 (660163479652,660163483354) := by
  have hc : twinRoundedRun 34600 100 (660163485706,660163489397) = (660163479652,660163483354) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 34600 100 (660163485706,660163489397) bracket34600

set_option maxRecDepth 4000 in
private theorem bracket34800 : TwinProductBracket 1000000000000 34800 (660163474725,660163478436) := by
  have hc : twinRoundedRun 34700 100 (660163479652,660163483354) = (660163474725,660163478436) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 34700 100 (660163479652,660163483354) bracket34700

set_option maxRecDepth 4000 in
private theorem bracket34900 : TwinProductBracket 1000000000000 34900 (660163469287,660163473008) := by
  have hc : twinRoundedRun 34800 100 (660163474725,660163478436) = (660163469287,660163473008) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 34800 100 (660163474725,660163478436) bracket34800

set_option maxRecDepth 4000 in
private theorem bracket35000 : TwinProductBracket 1000000000000 35000 (660163465499,660163469227) := by
  have hc : twinRoundedRun 34900 100 (660163469287,660163473008) = (660163465499,660163469227) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 34900 100 (660163469287,660163473008) bracket34900

set_option maxRecDepth 4000 in
private theorem bracket35100 : TwinProductBracket 1000000000000 35100 (660163460123,660163463861) := by
  have hc : twinRoundedRun 35000 100 (660163465499,660163469227) = (660163460123,660163463861) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 35000 100 (660163465499,660163469227) bracket35000

set_option maxRecDepth 4000 in
private theorem bracket35200 : TwinProductBracket 1000000000000 35200 (660163455306,660163459053) := by
  have hc : twinRoundedRun 35100 100 (660163460123,660163463861) = (660163455306,660163459053) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 35100 100 (660163460123,660163463861) bracket35100

set_option maxRecDepth 4000 in
private theorem bracket35300 : TwinProductBracket 1000000000000 35300 (660163450519,660163454275) := by
  have hc : twinRoundedRun 35200 100 (660163455306,660163459053) = (660163450519,660163454275) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 35200 100 (660163455306,660163459053) bracket35200

set_option maxRecDepth 4000 in
private theorem bracket35400 : TwinProductBracket 1000000000000 35400 (660163445757,660163449522) := by
  have hc : twinRoundedRun 35300 100 (660163450519,660163454275) = (660163445757,660163449522) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 35300 100 (660163450519,660163454275) bracket35300

set_option maxRecDepth 4000 in
private theorem bracket35500 : TwinProductBracket 1000000000000 35500 (660163441020,660163444794) := by
  have hc : twinRoundedRun 35400 100 (660163445757,660163449522) = (660163441020,660163444794) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 35400 100 (660163445757,660163449522) bracket35400

set_option maxRecDepth 4000 in
private theorem bracket35600 : TwinProductBracket 1000000000000 35600 (660163434222,660163438009) := by
  have hc : twinRoundedRun 35500 100 (660163441020,660163444794) = (660163434222,660163438009) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 35500 100 (660163441020,660163444794) bracket35500

set_option maxRecDepth 4000 in
private theorem bracket35700 : TwinProductBracket 1000000000000 35700 (660163432142,660163435933) := by
  have hc : twinRoundedRun 35600 100 (660163434222,660163438009) = (660163432142,660163435933) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 35600 100 (660163434222,660163438009) bracket35600

set_option maxRecDepth 4000 in
private theorem bracket35800 : TwinProductBracket 1000000000000 35800 (660163428523,660163432321) := by
  have hc : twinRoundedRun 35700 100 (660163432142,660163435933) = (660163428523,660163432321) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 35700 100 (660163432142,660163435933) bracket35700

set_option maxRecDepth 4000 in
private theorem bracket35900 : TwinProductBracket 1000000000000 35900 (660163422350,660163426160) := by
  have hc : twinRoundedRun 35800 100 (660163428523,660163432321) = (660163422350,660163426160) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 35800 100 (660163428523,660163432321) bracket35800

set_option maxRecDepth 4000 in
private theorem bracket36000 : TwinProductBracket 1000000000000 36000 (660163417240,660163421060) := by
  have hc : twinRoundedRun 35900 100 (660163422350,660163426160) = (660163417240,660163421060) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 35900 100 (660163422350,660163426160) bracket35900

set_option maxRecDepth 4000 in
private theorem bracket36100 : TwinProductBracket 1000000000000 36100 (660163412153,660163415983) := by
  have hc : twinRoundedRun 36000 100 (660163417240,660163421060) = (660163412153,660163415983) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 36000 100 (660163417240,660163421060) bracket36000

set_option maxRecDepth 4000 in
private theorem bracket36200 : TwinProductBracket 1000000000000 36200 (660163408106,660163411944) := by
  have hc : twinRoundedRun 36100 100 (660163412153,660163415983) = (660163408106,660163411944) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 36100 100 (660163412153,660163415983) bracket36100

set_option maxRecDepth 4000 in
private theorem bracket36300 : TwinProductBracket 1000000000000 36300 (660163403078,660163406926) := by
  have hc : twinRoundedRun 36200 100 (660163408106,660163411944) = (660163403078,660163406926) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 36200 100 (660163408106,660163411944) bracket36200

set_option maxRecDepth 4000 in
private theorem bracket36400 : TwinProductBracket 1000000000000 36400 (660163398577,660163402434) := by
  have hc : twinRoundedRun 36300 100 (660163403078,660163406926) = (660163398577,660163402434) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 36300 100 (660163403078,660163406926) bracket36300

set_option maxRecDepth 4000 in
private theorem bracket36500 : TwinProductBracket 1000000000000 36500 (660163394105,660163397971) := by
  have hc : twinRoundedRun 36400 100 (660163398577,660163402434) = (660163394105,660163397971) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 36400 100 (660163398577,660163402434) bracket36400

set_option maxRecDepth 4000 in
private theorem bracket36600 : TwinProductBracket 1000000000000 36600 (660163388667,660163392544) := by
  have hc : twinRoundedRun 36500 100 (660163394105,660163397971) = (660163388667,660163392544) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 36500 100 (660163394105,660163397971) bracket36500

set_option maxRecDepth 4000 in
private theorem bracket36700 : TwinProductBracket 1000000000000 36700 (660163383750,660163387637) := by
  have hc : twinRoundedRun 36600 100 (660163388667,660163392544) = (660163383750,660163387637) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 36600 100 (660163388667,660163392544) bracket36600

set_option maxRecDepth 4000 in
private theorem bracket36800 : TwinProductBracket 1000000000000 36800 (660163377881,660163381780) := by
  have hc : twinRoundedRun 36700 100 (660163383750,660163387637) = (660163377881,660163381780) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 36700 100 (660163383750,660163387637) bracket36700

set_option maxRecDepth 4000 in
private theorem bracket36900 : TwinProductBracket 1000000000000 36900 (660163373503,660163377411) := by
  have hc : twinRoundedRun 36800 100 (660163377881,660163381780) = (660163373503,660163377411) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 36800 100 (660163377881,660163381780) bracket36800

set_option maxRecDepth 4000 in
private theorem bracket37000 : TwinProductBracket 1000000000000 37000 (660163368176,660163372095) := by
  have hc : twinRoundedRun 36900 100 (660163373503,660163377411) = (660163368176,660163372095) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 36900 100 (660163373503,660163377411) bracket36900

set_option maxRecDepth 4000 in
private theorem bracket37100 : TwinProductBracket 1000000000000 37100 (660163363362,660163367291) := by
  have hc : twinRoundedRun 37000 100 (660163368176,660163372095) = (660163363362,660163367291) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 37000 100 (660163368176,660163372095) bracket37000

set_option maxRecDepth 4000 in
private theorem bracket37200 : TwinProductBracket 1000000000000 37200 (660163359532,660163363469) := by
  have hc : twinRoundedRun 37100 100 (660163363362,660163367291) = (660163359532,660163363469) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 37100 100 (660163363362,660163367291) bracket37100

set_option maxRecDepth 4000 in
private theorem bracket37300 : TwinProductBracket 1000000000000 37300 (660163356196,660163360140) := by
  have hc : twinRoundedRun 37200 100 (660163359532,660163363469) = (660163356196,660163360140) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 37200 100 (660163359532,660163363469) bracket37200

set_option maxRecDepth 4000 in
private theorem bracket37400 : TwinProductBracket 1000000000000 37400 (660163350510,660163354466) := by
  have hc : twinRoundedRun 37300 100 (660163356196,660163360140) = (660163350510,660163354466) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 37300 100 (660163356196,660163360140) bracket37300

set_option maxRecDepth 4000 in
private theorem bracket37500 : TwinProductBracket 1000000000000 37500 (660163346743,660163350707) := by
  have hc : twinRoundedRun 37400 100 (660163350510,660163354466) = (660163346743,660163350707) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 37400 100 (660163350510,660163354466) bracket37400

set_option maxRecDepth 4000 in
private theorem bracket37600 : TwinProductBracket 1000000000000 37600 (660163339711,660163343690) := by
  have hc : twinRoundedRun 37500 100 (660163346743,660163350707) = (660163339711,660163343690) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 37500 100 (660163346743,660163350707) bracket37500

set_option maxRecDepth 4000 in
private theorem bracket37700 : TwinProductBracket 1000000000000 37700 (660163335051,660163339040) := by
  have hc : twinRoundedRun 37600 100 (660163339711,660163343690) = (660163335051,660163339040) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 37600 100 (660163339711,660163343690) bracket37600

set_option maxRecDepth 4000 in
private theorem bracket37800 : TwinProductBracket 1000000000000 37800 (660163332733,660163336727) := by
  have hc : twinRoundedRun 37700 100 (660163335051,660163339040) = (660163332733,660163336727) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 37700 100 (660163335051,660163339040) bracket37700

set_option maxRecDepth 4000 in
private theorem bracket37900 : TwinProductBracket 1000000000000 37900 (660163328122,660163332126) := by
  have hc : twinRoundedRun 37800 100 (660163332733,660163336727) = (660163328122,660163332126) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 37800 100 (660163332733,660163336727) bracket37800

set_option maxRecDepth 4000 in
private theorem bracket38000 : TwinProductBracket 1000000000000 38000 (660163323995,660163328008) := by
  have hc : twinRoundedRun 37900 100 (660163328122,660163332126) = (660163323995,660163328008) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 37900 100 (660163328122,660163332126) bracket37900

set_option maxRecDepth 4000 in
private theorem bracket38100 : TwinProductBracket 1000000000000 38100 (660163321256,660163325275) := by
  have hc : twinRoundedRun 38000 100 (660163323995,660163328008) = (660163321256,660163325275) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 38000 100 (660163323995,660163328008) bracket38000

set_option maxRecDepth 4000 in
private theorem bracket38200 : TwinProductBracket 1000000000000 38200 (660163317172,660163321200) := by
  have hc : twinRoundedRun 38100 100 (660163321256,660163325275) = (660163317172,660163321200) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 38100 100 (660163321256,660163325275) bracket38100

set_option maxRecDepth 4000 in
private theorem bracket38300 : TwinProductBracket 1000000000000 38300 (660163312656,660163316694) := by
  have hc : twinRoundedRun 38200 100 (660163317172,660163321200) = (660163312656,660163316694) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 38200 100 (660163317172,660163321200) bracket38200

set_option maxRecDepth 4000 in
private theorem bracket38400 : TwinProductBracket 1000000000000 38400 (660163308161,660163312209) := by
  have hc : twinRoundedRun 38300 100 (660163312656,660163316694) = (660163308161,660163312209) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 38300 100 (660163312656,660163316694) bracket38300

set_option maxRecDepth 4000 in
private theorem bracket38500 : TwinProductBracket 1000000000000 38500 (660163305478,660163309532) := by
  have hc : twinRoundedRun 38400 100 (660163308161,660163312209) = (660163305478,660163309532) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 38400 100 (660163308161,660163312209) bracket38400

set_option maxRecDepth 4000 in
private theorem bracket38600 : TwinProductBracket 1000000000000 38600 (660163302366,660163306427) := by
  have hc : twinRoundedRun 38500 100 (660163305478,660163309532) = (660163302366,660163306427) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 38500 100 (660163305478,660163309532) bracket38500

set_option maxRecDepth 4000 in
private theorem bracket38700 : TwinProductBracket 1000000000000 38700 (660163297058,660163301131) := by
  have hc : twinRoundedRun 38600 100 (660163302366,660163306427) = (660163297058,660163301131) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 38600 100 (660163302366,660163306427) bracket38600

set_option maxRecDepth 4000 in
private theorem bracket38800 : TwinProductBracket 1000000000000 38800 (660163292215,660163296299) := by
  have hc : twinRoundedRun 38700 100 (660163297058,660163301131) = (660163292215,660163296299) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 38700 100 (660163297058,660163301131) bracket38700

set_option maxRecDepth 4000 in
private theorem bracket38900 : TwinProductBracket 1000000000000 38900 (660163288273,660163292366) := by
  have hc : twinRoundedRun 38800 100 (660163292215,660163296299) = (660163288273,660163292366) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 38800 100 (660163292215,660163296299) bracket38800

set_option maxRecDepth 4000 in
private theorem bracket39000 : TwinProductBracket 1000000000000 39000 (660163283916,660163288019) := by
  have hc : twinRoundedRun 38900 100 (660163288273,660163292366) = (660163283916,660163288019) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 38900 100 (660163288273,660163292366) bracket38900

set_option maxRecDepth 4000 in
private theorem bracket39100 : TwinProductBracket 1000000000000 39100 (660163280448,660163284559) := by
  have hc : twinRoundedRun 39000 100 (660163283916,660163288019) = (660163280448,660163284559) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 39000 100 (660163283916,660163288019) bracket39000

set_option maxRecDepth 4000 in
private theorem bracket39200 : TwinProductBracket 1000000000000 39200 (660163275273,660163279396) := by
  have hc : twinRoundedRun 39100 100 (660163280448,660163284559) = (660163275273,660163279396) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 39100 100 (660163280448,660163284559) bracket39100

set_option maxRecDepth 4000 in
private theorem bracket39300 : TwinProductBracket 1000000000000 39300 (660163271409,660163275541) := by
  have hc : twinRoundedRun 39200 100 (660163275273,660163279396) = (660163271409,660163275541) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 39200 100 (660163275273,660163279396) bracket39200

set_option maxRecDepth 4000 in
private theorem bracket39400 : TwinProductBracket 1000000000000 39400 (660163266287,660163270431) := by
  have hc : twinRoundedRun 39300 100 (660163271409,660163275541) = (660163266287,660163270431) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 39300 100 (660163271409,660163275541) bracket39300

set_option maxRecDepth 4000 in
private theorem bracket39500 : TwinProductBracket 1000000000000 39500 (660163263313,660163267464) := by
  have hc : twinRoundedRun 39400 100 (660163266287,660163270431) = (660163263313,660163267464) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 39400 100 (660163266287,660163270431) bracket39400

set_option maxRecDepth 4000 in
private theorem bracket39600 : TwinProductBracket 1000000000000 39600 (660163259508,660163263668) := by
  have hc : twinRoundedRun 39500 100 (660163263313,660163267464) = (660163259508,660163263668) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 39500 100 (660163263313,660163267464) bracket39500

set_option maxRecDepth 4000 in
private theorem bracket39700 : TwinProductBracket 1000000000000 39700 (660163256144,660163260312) := by
  have hc : twinRoundedRun 39600 100 (660163259508,660163263668) = (660163256144,660163260312) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 39600 100 (660163259508,660163263668) bracket39600

set_option maxRecDepth 4000 in
private theorem bracket39800 : TwinProductBracket 1000000000000 39800 (660163251543,660163255722) := by
  have hc : twinRoundedRun 39700 100 (660163256144,660163260312) = (660163251543,660163255722) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 39700 100 (660163256144,660163260312) bracket39700

set_option maxRecDepth 4000 in
private theorem bracket39900 : TwinProductBracket 1000000000000 39900 (660163246549,660163250740) := by
  have hc : twinRoundedRun 39800 100 (660163251543,660163255722) = (660163246549,660163250740) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 39800 100 (660163251543,660163255722) bracket39800

set_option maxRecDepth 4000 in
private theorem bracket40000 : TwinProductBracket 1000000000000 40000 (660163243237,660163247436) := by
  have hc : twinRoundedRun 39900 100 (660163246549,660163250740) = (660163243237,660163247436) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 39900 100 (660163246549,660163250740) bracket39900

set_option maxRecDepth 4000 in
private theorem bracket40100 : TwinProductBracket 1000000000000 40100 (660163239530,660163243738) := by
  have hc : twinRoundedRun 40000 100 (660163243237,660163247436) = (660163239530,660163243738) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 40000 100 (660163243237,660163247436) bracket40000

set_option maxRecDepth 4000 in
private theorem bracket40200 : TwinProductBracket 1000000000000 40200 (660163235020,660163239239) := by
  have hc : twinRoundedRun 40100 100 (660163239530,660163243738) = (660163235020,660163239239) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 40100 100 (660163239530,660163243738) bracket40100

set_option maxRecDepth 4000 in
private theorem bracket40300 : TwinProductBracket 1000000000000 40300 (660163231758,660163235985) := by
  have hc : twinRoundedRun 40200 100 (660163235020,660163239239) = (660163231758,660163235985) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 40200 100 (660163235020,660163239239) bracket40200

set_option maxRecDepth 4000 in
private theorem bracket40400 : TwinProductBracket 1000000000000 40400 (660163229729,660163233961) := by
  have hc : twinRoundedRun 40300 100 (660163231758,660163235985) = (660163229729,660163233961) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 40300 100 (660163231758,660163235985) bracket40300

set_option maxRecDepth 4000 in
private theorem bracket40500 : TwinProductBracket 1000000000000 40500 (660163225692,660163229934) := by
  have hc : twinRoundedRun 40400 100 (660163229729,660163233961) = (660163225692,660163229934) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 40400 100 (660163229729,660163233961) bracket40400

set_option maxRecDepth 4000 in
private theorem bracket40600 : TwinProductBracket 1000000000000 40600 (660163221674,660163225926) := by
  have hc : twinRoundedRun 40500 100 (660163225692,660163229934) = (660163221674,660163225926) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 40500 100 (660163225692,660163229934) bracket40500

set_option maxRecDepth 4000 in
private theorem bracket40700 : TwinProductBracket 1000000000000 40700 (660163218876,660163223135) := by
  have hc : twinRoundedRun 40600 100 (660163221674,660163225926) = (660163218876,660163223135) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 40600 100 (660163221674,660163225926) bracket40600

set_option maxRecDepth 4000 in
private theorem bracket40800 : TwinProductBracket 1000000000000 40800 (660163216090,660163220356) := by
  have hc : twinRoundedRun 40700 100 (660163218876,660163223135) = (660163216090,660163220356) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 40700 100 (660163218876,660163223135) bracket40700

set_option maxRecDepth 4000 in
private theorem bracket40900 : TwinProductBracket 1000000000000 40900 (660163210939,660163215218) := by
  have hc : twinRoundedRun 40800 100 (660163216090,660163220356) = (660163210939,660163215218) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 40800 100 (660163216090,660163220356) bracket40800

set_option maxRecDepth 4000 in
private theorem bracket41000 : TwinProductBracket 1000000000000 41000 (660163207785,660163212072) := by
  have hc : twinRoundedRun 40900 100 (660163210939,660163215218) = (660163207785,660163212072) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 40900 100 (660163210939,660163215218) bracket40900

set_option maxRecDepth 4000 in
private theorem bracket41100 : TwinProductBracket 1000000000000 41100 (660163204254,660163208550) := by
  have hc : twinRoundedRun 41000 100 (660163207785,660163212072) = (660163204254,660163208550) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 41000 100 (660163207785,660163212072) bracket41000

set_option maxRecDepth 4000 in
private theorem bracket41200 : TwinProductBracket 1000000000000 41200 (660163199959,660163204266) := by
  have hc : twinRoundedRun 41100 100 (660163204254,660163208550) = (660163199959,660163204266) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 41100 100 (660163204254,660163208550) bracket41100

set_option maxRecDepth 4000 in
private theorem bracket41300 : TwinProductBracket 1000000000000 41300 (660163194907,660163199227) := by
  have hc : twinRoundedRun 41200 100 (660163199959,660163204266) = (660163194907,660163199227) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 41200 100 (660163199959,660163204266) bracket41200

set_option maxRecDepth 4000 in
private theorem bracket41400 : TwinProductBracket 1000000000000 41400 (660163191816,660163196144) := by
  have hc : twinRoundedRun 41300 100 (660163194907,660163199227) = (660163191816,660163196144) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 41300 100 (660163194907,660163199227) bracket41300

set_option maxRecDepth 4000 in
private theorem bracket41500 : TwinProductBracket 1000000000000 41500 (660163189124,660163193459) := by
  have hc : twinRoundedRun 41400 100 (660163191816,660163196144) = (660163189124,660163193459) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 41400 100 (660163191816,660163196144) bracket41400

set_option maxRecDepth 4000 in
private theorem bracket41600 : TwinProductBracket 1000000000000 41600 (660163185295,660163189640) := by
  have hc : twinRoundedRun 41500 100 (660163189124,660163193459) = (660163185295,660163189640) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 41500 100 (660163189124,660163193459) bracket41500

set_option maxRecDepth 4000 in
private theorem bracket41700 : TwinProductBracket 1000000000000 41700 (660163180338,660163184696) := by
  have hc : twinRoundedRun 41600 100 (660163185295,660163189640) = (660163180338,660163184696) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 41600 100 (660163185295,660163189640) bracket41600

set_option maxRecDepth 4000 in
private theorem bracket41800 : TwinProductBracket 1000000000000 41800 (660163177683,660163182048) := by
  have hc : twinRoundedRun 41700 100 (660163180338,660163184696) = (660163177683,660163182048) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 41700 100 (660163180338,660163184696) bracket41700

set_option maxRecDepth 4000 in
private theorem bracket41900 : TwinProductBracket 1000000000000 41900 (660163173532,660163177908) := by
  have hc : twinRoundedRun 41800 100 (660163177683,660163182048) = (660163173532,660163177908) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 41800 100 (660163177683,660163182048) bracket41800

set_option maxRecDepth 4000 in
private theorem bracket42000 : TwinProductBracket 1000000000000 42000 (660163169025,660163173413) := by
  have hc : twinRoundedRun 41900 100 (660163173532,660163177908) = (660163169025,660163173413) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 41900 100 (660163173532,660163177908) bracket41900

set_option maxRecDepth 4000 in
private theorem bracket42100 : TwinProductBracket 1000000000000 42100 (660163165288,660163169686) := by
  have hc : twinRoundedRun 42000 100 (660163169025,660163173413) = (660163165288,660163169686) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 42000 100 (660163169025,660163173413) bracket42000

set_option maxRecDepth 4000 in
private theorem bracket42200 : TwinProductBracket 1000000000000 42200 (660163161570,660163165978) := by
  have hc : twinRoundedRun 42100 100 (660163165288,660163169686) = (660163161570,660163165978) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 42100 100 (660163165288,660163169686) bracket42100

set_option maxRecDepth 4000 in
private theorem bracket42300 : TwinProductBracket 1000000000000 42300 (660163157866,660163162284) := by
  have hc : twinRoundedRun 42200 100 (660163161570,660163165978) = (660163157866,660163162284) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 42200 100 (660163161570,660163165978) bracket42200

set_option maxRecDepth 4000 in
private theorem bracket42400 : TwinProductBracket 1000000000000 42400 (660163154181,660163158609) := by
  have hc : twinRoundedRun 42300 100 (660163157866,660163162284) = (660163154181,660163158609) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 42300 100 (660163157866,660163162284) bracket42300

set_option maxRecDepth 4000 in
private theorem bracket42500 : TwinProductBracket 1000000000000 42500 (660163148677,660163153120) := by
  have hc : twinRoundedRun 42400 100 (660163154181,660163158609) = (660163148677,660163153120) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 42400 100 (660163154181,660163158609) bracket42400

set_option maxRecDepth 4000 in
private theorem bracket42600 : TwinProductBracket 1000000000000 42600 (660163146122,660163150572) := by
  have hc : twinRoundedRun 42500 100 (660163148677,660163153120) = (660163146122,660163150572) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 42500 100 (660163148677,660163153120) bracket42500

set_option maxRecDepth 4000 in
private theorem bracket42700 : TwinProductBracket 1000000000000 42700 (660163142852,660163147311) := by
  have hc : twinRoundedRun 42600 100 (660163146122,660163150572) = (660163142852,660163147311) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 42600 100 (660163146122,660163150572) bracket42600

set_option maxRecDepth 4000 in
private theorem bracket42800 : TwinProductBracket 1000000000000 42800 (660163138149,660163142621) := by
  have hc : twinRoundedRun 42700 100 (660163142852,660163147311) = (660163138149,660163142621) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 42700 100 (660163142852,660163147311) bracket42700

set_option maxRecDepth 4000 in
private theorem bracket42900 : TwinProductBracket 1000000000000 42900 (660163135269,660163139749) := by
  have hc : twinRoundedRun 42800 100 (660163138149,660163142621) = (660163135269,660163139749) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 42800 100 (660163138149,660163142621) bracket42800

set_option maxRecDepth 4000 in
private theorem bracket43000 : TwinProductBracket 1000000000000 43000 (660163131684,660163136174) := by
  have hc : twinRoundedRun 42900 100 (660163135269,660163139749) = (660163131684,660163136174) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 42900 100 (660163135269,660163139749) bracket42900

set_option maxRecDepth 4000 in
private theorem bracket43100 : TwinProductBracket 1000000000000 43100 (660163128472,660163132971) := by
  have hc : twinRoundedRun 43000 100 (660163131684,660163136174) = (660163128472,660163132971) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 43000 100 (660163131684,660163136174) bracket43000

set_option maxRecDepth 4000 in
private theorem bracket43200 : TwinProductBracket 1000000000000 43200 (660163125986,660163130492) := by
  have hc : twinRoundedRun 43100 100 (660163128472,660163132971) = (660163125986,660163130492) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 43100 100 (660163128472,660163132971) bracket43100

set_option maxRecDepth 4000 in
private theorem bracket43300 : TwinProductBracket 1000000000000 43300 (660163123158,660163127672) := by
  have hc : twinRoundedRun 43200 100 (660163125986,660163130492) = (660163123158,660163127672) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 43200 100 (660163125986,660163130492) bracket43200

set_option maxRecDepth 4000 in
private theorem bracket43400 : TwinProductBracket 1000000000000 43400 (660163120697,660163125218) := by
  have hc : twinRoundedRun 43300 100 (660163123158,660163127672) = (660163120697,660163125218) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 43300 100 (660163123158,660163127672) bracket43300

set_option maxRecDepth 4000 in
private theorem bracket43500 : TwinProductBracket 1000000000000 43500 (660163117545,660163122075) := by
  have hc : twinRoundedRun 43400 100 (660163120697,660163125218) = (660163117545,660163122075) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 43400 100 (660163120697,660163125218) bracket43400

set_option maxRecDepth 4000 in
private theorem bracket43600 : TwinProductBracket 1000000000000 43600 (660163114758,660163119296) := by
  have hc : twinRoundedRun 43500 100 (660163117545,660163122075) = (660163114758,660163119296) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 43500 100 (660163117545,660163122075) bracket43500

set_option maxRecDepth 4000 in
private theorem bracket43700 : TwinProductBracket 1000000000000 43700 (660163111286,660163115834) := by
  have hc : twinRoundedRun 43600 100 (660163114758,660163119296) = (660163111286,660163115834) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 43600 100 (660163114758,660163119296) bracket43600

set_option maxRecDepth 4000 in
private theorem bracket43800 : TwinProductBracket 1000000000000 43800 (660163107488,660163112047) := by
  have hc : twinRoundedRun 43700 100 (660163111286,660163115834) = (660163107488,660163112047) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 43700 100 (660163111286,660163115834) bracket43700

set_option maxRecDepth 4000 in
private theorem bracket43900 : TwinProductBracket 1000000000000 43900 (660163105769,660163110333) := by
  have hc : twinRoundedRun 43800 100 (660163107488,660163112047) = (660163105769,660163110333) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 43800 100 (660163107488,660163112047) bracket43800

set_option maxRecDepth 4000 in
private theorem bracket44000 : TwinProductBracket 1000000000000 44000 (660163102005,660163106580) := by
  have hc : twinRoundedRun 43900 100 (660163105769,660163110333) = (660163102005,660163106580) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 43900 100 (660163105769,660163110333) bracket43900

set_option maxRecDepth 4000 in
private theorem bracket44100 : TwinProductBracket 1000000000000 44100 (660163098598,660163103183) := by
  have hc : twinRoundedRun 44000 100 (660163102005,660163106580) = (660163098598,660163103183) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 44000 100 (660163102005,660163106580) bracket44000

set_option maxRecDepth 4000 in
private theorem bracket44200 : TwinProductBracket 1000000000000 44200 (660163095203,660163099798) := by
  have hc : twinRoundedRun 44100 100 (660163098598,660163103183) = (660163095203,660163099798) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 44100 100 (660163098598,660163103183) bracket44100

set_option maxRecDepth 4000 in
private theorem bracket44300 : TwinProductBracket 1000000000000 44300 (660163090816,660163095424) := by
  have hc : twinRoundedRun 44200 100 (660163095203,660163099798) = (660163090816,660163095424) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 44200 100 (660163095203,660163099798) bracket44200

set_option maxRecDepth 4000 in
private theorem bracket44400 : TwinProductBracket 1000000000000 44400 (660163088800,660163093414) := by
  have hc : twinRoundedRun 44300 100 (660163090816,660163095424) = (660163088800,660163093414) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 44300 100 (660163090816,660163095424) bracket44300

set_option maxRecDepth 4000 in
private theorem bracket44500 : TwinProductBracket 1000000000000 44500 (660163086793,660163091413) := by
  have hc : twinRoundedRun 44400 100 (660163088800,660163093414) = (660163086793,660163091413) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 44400 100 (660163088800,660163093414) bracket44400

set_option maxRecDepth 4000 in
private theorem bracket44600 : TwinProductBracket 1000000000000 44600 (660163083127,660163087758) := by
  have hc : twinRoundedRun 44500 100 (660163086793,660163091413) = (660163083127,660163087758) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 44500 100 (660163086793,660163091413) bracket44500

set_option maxRecDepth 4000 in
private theorem bracket44700 : TwinProductBracket 1000000000000 44700 (660163079478,660163084120) := by
  have hc : twinRoundedRun 44600 100 (660163083127,660163087758) = (660163079478,660163084120) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 44600 100 (660163083127,660163087758) bracket44600

set_option maxRecDepth 4000 in
private theorem bracket44800 : TwinProductBracket 1000000000000 44800 (660163076177,660163080829) := by
  have hc : twinRoundedRun 44700 100 (660163079478,660163084120) = (660163076177,660163080829) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 44700 100 (660163079478,660163084120) bracket44700

set_option maxRecDepth 4000 in
private theorem bracket44900 : TwinProductBracket 1000000000000 44900 (660163073220,660163077881) := by
  have hc : twinRoundedRun 44800 100 (660163076177,660163080829) = (660163073220,660163077881) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 44800 100 (660163076177,660163080829) bracket44800

set_option maxRecDepth 4000 in
private theorem bracket45000 : TwinProductBracket 1000000000000 45000 (660163069947,660163074618) := by
  have hc : twinRoundedRun 44900 100 (660163073220,660163077881) = (660163069947,660163074618) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 44900 100 (660163073220,660163077881) bracket44900

set_option maxRecDepth 4000 in
private theorem bracket45100 : TwinProductBracket 1000000000000 45100 (660163067993,660163072670) := by
  have hc : twinRoundedRun 45000 100 (660163069947,660163074618) = (660163067993,660163072670) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 45000 100 (660163069947,660163074618) bracket45000

set_option maxRecDepth 4000 in
private theorem bracket45200 : TwinProductBracket 1000000000000 45200 (660163064423,660163069111) := by
  have hc : twinRoundedRun 45100 100 (660163067993,660163072670) = (660163064423,660163069111) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 45100 100 (660163067993,660163072670) bracket45100

set_option maxRecDepth 4000 in
private theorem bracket45300 : TwinProductBracket 1000000000000 45300 (660163062165,660163066860) := by
  have hc : twinRoundedRun 45200 100 (660163064423,660163069111) = (660163062165,660163066860) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 45200 100 (660163064423,660163069111) bracket45200

set_option maxRecDepth 4000 in
private theorem bracket45400 : TwinProductBracket 1000000000000 45400 (660163058948,660163063653) := by
  have hc : twinRoundedRun 45300 100 (660163062165,660163066860) = (660163058948,660163063653) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 45300 100 (660163062165,660163066860) bracket45300

set_option maxRecDepth 4000 in
private theorem bracket45500 : TwinProductBracket 1000000000000 45500 (660163056387,660163061100) := by
  have hc : twinRoundedRun 45400 100 (660163058948,660163063653) = (660163056387,660163061100) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 45400 100 (660163058948,660163063653) bracket45400

set_option maxRecDepth 4000 in
private theorem bracket45600 : TwinProductBracket 1000000000000 45600 (660163053201,660163057924) := by
  have hc : twinRoundedRun 45500 100 (660163056387,660163061100) = (660163053201,660163057924) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 45500 100 (660163056387,660163061100) bracket45500

set_option maxRecDepth 4000 in
private theorem bracket45700 : TwinProductBracket 1000000000000 45700 (660163050346,660163055078) := by
  have hc : twinRoundedRun 45600 100 (660163053201,660163057924) = (660163050346,660163055078) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 45600 100 (660163053201,660163057924) bracket45600

set_option maxRecDepth 4000 in
private theorem bracket45800 : TwinProductBracket 1000000000000 45800 (660163048133,660163052872) := by
  have hc : twinRoundedRun 45700 100 (660163050346,660163055078) = (660163048133,660163052872) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 45700 100 (660163050346,660163055078) bracket45700

set_option maxRecDepth 4000 in
private theorem bracket45900 : TwinProductBracket 1000000000000 45900 (660163044672,660163049422) := by
  have hc : twinRoundedRun 45800 100 (660163048133,660163052872) = (660163044672,660163049422) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 45800 100 (660163048133,660163052872) bracket45800

set_option maxRecDepth 4000 in
private theorem bracket46000 : TwinProductBracket 1000000000000 46000 (660163042481,660163047238) := by
  have hc : twinRoundedRun 45900 100 (660163044672,660163049422) = (660163042481,660163047238) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 45900 100 (660163044672,660163049422) bracket45900

set_option maxRecDepth 4000 in
private theorem bracket46100 : TwinProductBracket 1000000000000 46100 (660163039676,660163044442) := by
  have hc : twinRoundedRun 46000 100 (660163042481,660163047238) = (660163039676,660163044442) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 46000 100 (660163042481,660163047238) bracket46000

set_option maxRecDepth 4000 in
private theorem bracket46200 : TwinProductBracket 1000000000000 46200 (660163036572,660163041348) := by
  have hc : twinRoundedRun 46100 100 (660163039676,660163044442) = (660163036572,660163041348) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 46100 100 (660163039676,660163044442) bracket46100

set_option maxRecDepth 4000 in
private theorem bracket46300 : TwinProductBracket 1000000000000 46300 (660163034408,660163039191) := by
  have hc : twinRoundedRun 46200 100 (660163036572,660163041348) = (660163034408,660163039191) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 46200 100 (660163036572,660163041348) bracket46200

set_option maxRecDepth 4000 in
private theorem bracket46400 : TwinProductBracket 1000000000000 46400 (660163031638,660163036430) := by
  have hc : twinRoundedRun 46300 100 (660163034408,660163039191) = (660163031638,660163036430) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 46300 100 (660163034408,660163039191) bracket46300

set_option maxRecDepth 4000 in
private theorem bracket46500 : TwinProductBracket 1000000000000 46500 (660163028574,660163033376) := by
  have hc : twinRoundedRun 46400 100 (660163031638,660163036430) = (660163028574,660163033376) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 46400 100 (660163031638,660163036430) bracket46400

set_option maxRecDepth 4000 in
private theorem bracket46600 : TwinProductBracket 1000000000000 46600 (660163025826,660163030637) := by
  have hc : twinRoundedRun 46500 100 (660163028574,660163033376) = (660163025826,660163030637) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 46500 100 (660163028574,660163033376) bracket46500

set_option maxRecDepth 4000 in
private theorem bracket46700 : TwinProductBracket 1000000000000 46700 (660163022485,660163027307) := by
  have hc : twinRoundedRun 46600 100 (660163025826,660163030637) = (660163022485,660163027307) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 46600 100 (660163025826,660163030637) bracket46600

set_option maxRecDepth 4000 in
private theorem bracket46800 : TwinProductBracket 1000000000000 46800 (660163020064,660163024894) := by
  have hc : twinRoundedRun 46700 100 (660163022485,660163027307) = (660163020064,660163024894) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 46700 100 (660163022485,660163027307) bracket46700

set_option maxRecDepth 4000 in
private theorem bracket46900 : TwinProductBracket 1000000000000 46900 (660163016747,660163021588) := by
  have hc : twinRoundedRun 46800 100 (660163020064,660163024894) = (660163016747,660163021588) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 46800 100 (660163020064,660163024894) bracket46800

set_option maxRecDepth 4000 in
private theorem bracket47000 : TwinProductBracket 1000000000000 47000 (660163014948,660163019795) := by
  have hc : twinRoundedRun 46900 100 (660163016747,660163021588) = (660163014948,660163019795) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 46900 100 (660163016747,660163021588) bracket46900

set_option maxRecDepth 4000 in
private theorem bracket47100 : TwinProductBracket 1000000000000 47100 (660163012857,660163017711) := by
  have hc : twinRoundedRun 47000 100 (660163014948,660163019795) = (660163012857,660163017711) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 47000 100 (660163014948,660163019795) bracket47000

set_option maxRecDepth 4000 in
private theorem bracket47200 : TwinProductBracket 1000000000000 47200 (660163009880,660163014744) := by
  have hc : twinRoundedRun 47100 100 (660163012857,660163017711) = (660163009880,660163014744) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 47100 100 (660163012857,660163017711) bracket47100

set_option maxRecDepth 4000 in
private theorem bracket47300 : TwinProductBracket 1000000000000 47300 (660163007214,660163012087) := by
  have hc : twinRoundedRun 47200 100 (660163009880,660163014744) = (660163007214,660163012087) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 47200 100 (660163009880,660163014744) bracket47200

set_option maxRecDepth 4000 in
private theorem bracket47400 : TwinProductBracket 1000000000000 47400 (660163004264,660163009147) := by
  have hc : twinRoundedRun 47300 100 (660163007214,660163012087) = (660163004264,660163009147) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 47300 100 (660163007214,660163012087) bracket47300

set_option maxRecDepth 4000 in
private theorem bracket47500 : TwinProductBracket 1000000000000 47500 (660163001914,660163006805) := by
  have hc : twinRoundedRun 47400 100 (660163004264,660163009147) = (660163001914,660163006805) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 47400 100 (660163004264,660163009147) bracket47400

set_option maxRecDepth 4000 in
private theorem bracket47600 : TwinProductBracket 1000000000000 47600 (660162998403,660163003306) := by
  have hc : twinRoundedRun 47500 100 (660163001914,660163006805) = (660162998403,660163003306) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 47500 100 (660163001914,660163006805) bracket47500

set_option maxRecDepth 4000 in
private theorem bracket47700 : TwinProductBracket 1000000000000 47700 (660162995781,660163000693) := by
  have hc : twinRoundedRun 47600 100 (660162998403,660163003306) = (660162995781,660163000693) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 47600 100 (660162998403,660163003306) bracket47600

set_option maxRecDepth 4000 in
private theorem bracket47800 : TwinProductBracket 1000000000000 47800 (660162992590,660162997513) := by
  have hc : twinRoundedRun 47700 100 (660162995781,660163000693) = (660162992590,660162997513) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 47700 100 (660162995781,660163000693) bracket47700

set_option maxRecDepth 4000 in
private theorem bracket47900 : TwinProductBracket 1000000000000 47900 (660162990279,660162995210) := by
  have hc : twinRoundedRun 47800 100 (660162992590,660162997513) = (660162990279,660162995210) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 47800 100 (660162992590,660162997513) bracket47800

set_option maxRecDepth 4000 in
private theorem bracket48000 : TwinProductBracket 1000000000000 48000 (660162987115,660162992057) := by
  have hc : twinRoundedRun 47900 100 (660162990279,660162995210) = (660162987115,660162992057) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 47900 100 (660162990279,660162995210) bracket47900

set_option maxRecDepth 4000 in
private theorem bracket48100 : TwinProductBracket 1000000000000 48100 (660162985110,660162990059) := by
  have hc : twinRoundedRun 48000 100 (660162987115,660162992057) = (660162985110,660162990059) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 48000 100 (660162987115,660162992057) bracket48000

set_option maxRecDepth 4000 in
private theorem bracket48200 : TwinProductBracket 1000000000000 48200 (660162982257,660162987216) := by
  have hc : twinRoundedRun 48100 100 (660162985110,660162990059) = (660162982257,660162987216) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 48100 100 (660162985110,660162990059) bracket48100

set_option maxRecDepth 4000 in
private theorem bracket48300 : TwinProductBracket 1000000000000 48300 (660162980269,660162985235) := by
  have hc : twinRoundedRun 48200 100 (660162982257,660162987216) = (660162980269,660162985235) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 48200 100 (660162982257,660162987216) bracket48200

set_option maxRecDepth 4000 in
private theorem bracket48400 : TwinProductBracket 1000000000000 48400 (660162978006,660162982980) := by
  have hc : twinRoundedRun 48300 100 (660162980269,660162985235) = (660162978006,660162982980) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 48300 100 (660162980269,660162985235) bracket48300

set_option maxRecDepth 4000 in
private theorem bracket48500 : TwinProductBracket 1000000000000 48500 (660162974628,660162979614) := by
  have hc : twinRoundedRun 48400 100 (660162978006,660162982980) = (660162974628,660162979614) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 48400 100 (660162978006,660162982980) bracket48400

set_option maxRecDepth 4000 in
private theorem bracket48600 : TwinProductBracket 1000000000000 48600 (660162972103,660162977098) := by
  have hc : twinRoundedRun 48500 100 (660162974628,660162979614) = (660162972103,660162977098) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 48500 100 (660162974628,660162979614) bracket48500

set_option maxRecDepth 4000 in
private theorem bracket48700 : TwinProductBracket 1000000000000 48700 (660162969589,660162974593) := by
  have hc : twinRoundedRun 48600 100 (660162972103,660162977098) = (660162969589,660162974593) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 48600 100 (660162972103,660162977098) bracket48600

set_option maxRecDepth 4000 in
private theorem bracket48800 : TwinProductBracket 1000000000000 48800 (660162966808,660162971822) := by
  have hc : twinRoundedRun 48700 100 (660162969589,660162974593) = (660162966808,660162971822) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 48700 100 (660162969589,660162974593) bracket48700

set_option maxRecDepth 4000 in
private theorem bracket48900 : TwinProductBracket 1000000000000 48900 (660162963759,660162968784) := by
  have hc : twinRoundedRun 48800 100 (660162966808,660162971822) = (660162963759,660162968784) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 48800 100 (660162966808,660162971822) bracket48800

set_option maxRecDepth 4000 in
private theorem bracket49000 : TwinProductBracket 1000000000000 49000 (660162962102,660162967133) := by
  have hc : twinRoundedRun 48900 100 (660162963759,660162968784) = (660162962102,660162967133) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 48900 100 (660162963759,660162968784) bracket48900

set_option maxRecDepth 4000 in
private theorem bracket49100 : TwinProductBracket 1000000000000 49100 (660162959352,660162964393) := by
  have hc : twinRoundedRun 49000 100 (660162962102,660162967133) = (660162959352,660162964393) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 49000 100 (660162962102,660162967133) bracket49000

set_option maxRecDepth 4000 in
private theorem bracket49200 : TwinProductBracket 1000000000000 49200 (660162956067,660162961120) := by
  have hc : twinRoundedRun 49100 100 (660162959352,660162964393) = (660162956067,660162961120) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 49100 100 (660162959352,660162964393) bracket49100

set_option maxRecDepth 4000 in
private theorem bracket49300 : TwinProductBracket 1000000000000 49300 (660162953613,660162958675) := by
  have hc : twinRoundedRun 49200 100 (660162956067,660162961120) = (660162953613,660162958675) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 49200 100 (660162956067,660162961120) bracket49200

set_option maxRecDepth 4000 in
private theorem bracket49400 : TwinProductBracket 1000000000000 49400 (660162951170,660162956241) := by
  have hc : twinRoundedRun 49300 100 (660162953613,660162958675) = (660162951170,660162956241) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 49300 100 (660162953613,660162958675) bracket49300

set_option maxRecDepth 4000 in
private theorem bracket49500 : TwinProductBracket 1000000000000 49500 (660162948195,660162953277) := by
  have hc : twinRoundedRun 49400 100 (660162951170,660162956241) = (660162948195,660162953277) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 49400 100 (660162951170,660162956241) bracket49400

set_option maxRecDepth 4000 in
private theorem bracket49600 : TwinProductBracket 1000000000000 49600 (660162946039,660162951129) := by
  have hc : twinRoundedRun 49500 100 (660162948195,660162953277) = (660162946039,660162951129) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 49500 100 (660162948195,660162953277) bracket49500

set_option maxRecDepth 4000 in
private theorem bracket49700 : TwinProductBracket 1000000000000 49700 (660162943356,660162948456) := by
  have hc : twinRoundedRun 49600 100 (660162946039,660162951129) = (660162943356,660162948456) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 49600 100 (660162946039,660162951129) bracket49600

set_option maxRecDepth 4000 in
private theorem bracket49800 : TwinProductBracket 1000000000000 49800 (660162940952,660162946061) := by
  have hc : twinRoundedRun 49700 100 (660162943356,660162948456) = (660162940952,660162946061) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 49700 100 (660162943356,660162948456) bracket49700

set_option maxRecDepth 4000 in
private theorem bracket49900 : TwinProductBracket 1000000000000 49900 (660162938289,660162943408) := by
  have hc : twinRoundedRun 49800 100 (660162940952,660162946061) = (660162938289,660162943408) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 49800 100 (660162940952,660162946061) bracket49800

set_option maxRecDepth 4000 in
private theorem bracket50000 : TwinProductBracket 1000000000000 50000 (660162935639,660162940768) := by
  have hc : twinRoundedRun 49900 100 (660162938289,660162943408) = (660162935639,660162940768) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 49900 100 (660162938289,660162943408) bracket49900

set_option maxRecDepth 4000 in
private theorem bracket50100 : TwinProductBracket 1000000000000 50100 (660162932999,660162938138) := by
  have hc : twinRoundedRun 50000 100 (660162935639,660162940768) = (660162932999,660162938138) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 50000 100 (660162935639,660162940768) bracket50000

set_option maxRecDepth 4000 in
private theorem bracket50200 : TwinProductBracket 1000000000000 50200 (660162930368,660162935517) := by
  have hc : twinRoundedRun 50100 100 (660162932999,660162938138) = (660162930368,660162935517) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 50100 100 (660162932999,660162938138) bracket50100

set_option maxRecDepth 4000 in
private theorem bracket50300 : TwinProductBracket 1000000000000 50300 (660162928010,660162933168) := by
  have hc : twinRoundedRun 50200 100 (660162930368,660162935517) = (660162928010,660162933168) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 50200 100 (660162930368,660162935517) bracket50200

set_option maxRecDepth 4000 in
private theorem bracket50400 : TwinProductBracket 1000000000000 50400 (660162925400,660162930568) := by
  have hc : twinRoundedRun 50300 100 (660162928010,660162933168) = (660162925400,660162930568) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 50300 100 (660162928010,660162933168) bracket50300

set_option maxRecDepth 4000 in
private theorem bracket50500 : TwinProductBracket 1000000000000 50500 (660162923581,660162928756) := by
  have hc : twinRoundedRun 50400 100 (660162925400,660162930568) = (660162923581,660162928756) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 50400 100 (660162925400,660162930568) bracket50400

set_option maxRecDepth 4000 in
private theorem bracket50600 : TwinProductBracket 1000000000000 50600 (660162920477,660162925664) := by
  have hc : twinRoundedRun 50500 100 (660162923581,660162928756) = (660162920477,660162925664) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 50500 100 (660162923581,660162928756) bracket50500

set_option maxRecDepth 4000 in
private theorem bracket50700 : TwinProductBracket 1000000000000 50700 (660162919187,660162924379) := by
  have hc : twinRoundedRun 50600 100 (660162920477,660162925664) = (660162919187,660162924379) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 50600 100 (660162920477,660162925664) bracket50600

set_option maxRecDepth 4000 in
private theorem bracket50800 : TwinProductBracket 1000000000000 50800 (660162917132,660162922332) := by
  have hc : twinRoundedRun 50700 100 (660162919187,660162924379) = (660162917132,660162922332) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 50700 100 (660162919187,660162924379) bracket50700

set_option maxRecDepth 4000 in
private theorem bracket50900 : TwinProductBracket 1000000000000 50900 (660162914830,660162920039) := by
  have hc : twinRoundedRun 50800 100 (660162917132,660162922332) = (660162914830,660162920039) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 50800 100 (660162917132,660162922332) bracket50800

set_option maxRecDepth 4000 in
private theorem bracket51000 : TwinProductBracket 1000000000000 51000 (660162912537,660162917755) := by
  have hc : twinRoundedRun 50900 100 (660162914830,660162920039) = (660162912537,660162917755) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 50900 100 (660162914830,660162920039) bracket50900

set_option maxRecDepth 4000 in
private theorem bracket51100 : TwinProductBracket 1000000000000 51100 (660162910759,660162915984) := by
  have hc : twinRoundedRun 51000 100 (660162912537,660162917755) = (660162910759,660162915984) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 51000 100 (660162912537,660162917755) bracket51000

set_option maxRecDepth 4000 in
private theorem bracket51200 : TwinProductBracket 1000000000000 51200 (660162908232,660162913467) := by
  have hc : twinRoundedRun 51100 100 (660162910759,660162915984) = (660162908232,660162913467) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 51100 100 (660162910759,660162915984) bracket51100

set_option maxRecDepth 4000 in
private theorem bracket51300 : TwinProductBracket 1000000000000 51300 (660162905965,660162911209) := by
  have hc : twinRoundedRun 51200 100 (660162908232,660162913467) = (660162905965,660162911209) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 51200 100 (660162908232,660162913467) bracket51200

set_option maxRecDepth 4000 in
private theorem bracket51400 : TwinProductBracket 1000000000000 51400 (660162903957,660162909209) := by
  have hc : twinRoundedRun 51300 100 (660162905965,660162911209) = (660162903957,660162909209) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 51300 100 (660162905965,660162911209) bracket51300

set_option maxRecDepth 4000 in
private theorem bracket51500 : TwinProductBracket 1000000000000 51500 (660162900457,660162905723) := by
  have hc : twinRoundedRun 51400 100 (660162903957,660162909209) = (660162900457,660162905723) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 51400 100 (660162903957,660162909209) bracket51400

set_option maxRecDepth 4000 in
private theorem bracket51600 : TwinProductBracket 1000000000000 51600 (660162897719,660162902996) := by
  have hc : twinRoundedRun 51500 100 (660162900457,660162905723) = (660162897719,660162902996) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 51500 100 (660162900457,660162905723) bracket51500

set_option maxRecDepth 4000 in
private theorem bracket51700 : TwinProductBracket 1000000000000 51700 (660162895239,660162900526) := by
  have hc : twinRoundedRun 51600 100 (660162897719,660162902996) = (660162895239,660162900526) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 51600 100 (660162897719,660162902996) bracket51600

set_option maxRecDepth 4000 in
private theorem bracket51800 : TwinProductBracket 1000000000000 51800 (660162893263,660162898558) := by
  have hc : twinRoundedRun 51700 100 (660162895239,660162900526) = (660162893263,660162898558) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 51700 100 (660162895239,660162900526) bracket51700

set_option maxRecDepth 4000 in
private theorem bracket51900 : TwinProductBracket 1000000000000 51900 (660162890556,660162895862) := by
  have hc : twinRoundedRun 51800 100 (660162893263,660162898558) = (660162890556,660162895862) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 51800 100 (660162893263,660162898558) bracket51800

set_option maxRecDepth 4000 in
private theorem bracket52000 : TwinProductBracket 1000000000000 52000 (660162888350,660162893665) := by
  have hc : twinRoundedRun 51900 100 (660162890556,660162895862) = (660162888350,660162893665) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 51900 100 (660162890556,660162895862) bracket51900

set_option maxRecDepth 4000 in
private theorem bracket52100 : TwinProductBracket 1000000000000 52100 (660162886397,660162891720) := by
  have hc : twinRoundedRun 52000 100 (660162888350,660162893665) = (660162886397,660162891720) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 52000 100 (660162888350,660162893665) bracket52000

set_option maxRecDepth 4000 in
private theorem bracket52200 : TwinProductBracket 1000000000000 52200 (660162883965,660162889298) := by
  have hc : twinRoundedRun 52100 100 (660162886397,660162891720) = (660162883965,660162889298) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 52100 100 (660162886397,660162891720) bracket52100

set_option maxRecDepth 4000 in
private theorem bracket52300 : TwinProductBracket 1000000000000 52300 (660162881785,660162887127) := by
  have hc : twinRoundedRun 52200 100 (660162883965,660162889298) = (660162881785,660162887127) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 52200 100 (660162883965,660162889298) bracket52200

set_option maxRecDepth 4000 in
private theorem bracket52400 : TwinProductBracket 1000000000000 52400 (660162879613,660162884964) := by
  have hc : twinRoundedRun 52300 100 (660162881785,660162887127) = (660162879613,660162884964) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 52300 100 (660162881785,660162887127) bracket52300

set_option maxRecDepth 4000 in
private theorem bracket52500 : TwinProductBracket 1000000000000 52500 (660162878652,660162884007) := by
  have hc : twinRoundedRun 52400 100 (660162879613,660162884964) = (660162878652,660162884007) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 52400 100 (660162879613,660162884964) bracket52400

set_option maxRecDepth 4000 in
private theorem bracket52600 : TwinProductBracket 1000000000000 52600 (660162875777,660162881144) := by
  have hc : twinRoundedRun 52500 100 (660162878652,660162884007) = (660162875777,660162881144) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 52500 100 (660162878652,660162884007) bracket52500

set_option maxRecDepth 4000 in
private theorem bracket52700 : TwinProductBracket 1000000000000 52700 (660162873868,660162879243) := by
  have hc : twinRoundedRun 52600 100 (660162875777,660162881144) = (660162873868,660162879243) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 52600 100 (660162875777,660162881144) bracket52600

set_option maxRecDepth 4000 in
private theorem bracket52800 : TwinProductBracket 1000000000000 52800 (660162871727,660162877111) := by
  have hc : twinRoundedRun 52700 100 (660162873868,660162879243) = (660162871727,660162877111) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 52700 100 (660162873868,660162879243) bracket52700

set_option maxRecDepth 4000 in
private theorem bracket52900 : TwinProductBracket 1000000000000 52900 (660162869594,660162874987) := by
  have hc : twinRoundedRun 52800 100 (660162871727,660162877111) = (660162869594,660162874987) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 52800 100 (660162871727,660162877111) bracket52800

set_option maxRecDepth 4000 in
private theorem bracket53000 : TwinProductBracket 1000000000000 53000 (660162866998,660162872402) := by
  have hc : twinRoundedRun 52900 100 (660162869594,660162874987) = (660162866998,660162872402) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 52900 100 (660162869594,660162874987) bracket52900

set_option maxRecDepth 4000 in
private theorem bracket53100 : TwinProductBracket 1000000000000 53100 (660162864883,660162870296) := by
  have hc : twinRoundedRun 53000 100 (660162866998,660162872402) = (660162864883,660162870296) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 53000 100 (660162866998,660162872402) bracket53000

set_option maxRecDepth 4000 in
private theorem bracket53200 : TwinProductBracket 1000000000000 53200 (660162862307,660162867731) := by
  have hc : twinRoundedRun 53100 100 (660162864883,660162870296) = (660162862307,660162867731) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 53100 100 (660162864883,660162870296) bracket53100

set_option maxRecDepth 4000 in
private theorem bracket53300 : TwinProductBracket 1000000000000 53300 (660162860209,660162865642) := by
  have hc : twinRoundedRun 53200 100 (660162862307,660162867731) = (660162860209,660162865642) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 53200 100 (660162862307,660162867731) bracket53200

set_option maxRecDepth 4000 in
private theorem bracket53400 : TwinProductBracket 1000000000000 53400 (660162858582,660162864022) := by
  have hc : twinRoundedRun 53300 100 (660162860209,660162865642) = (660162858582,660162864022) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 53300 100 (660162860209,660162865642) bracket53300

set_option maxRecDepth 4000 in
private theorem bracket53500 : TwinProductBracket 1000000000000 53500 (660162856727,660162862175) := by
  have hc : twinRoundedRun 53400 100 (660162858582,660162864022) = (660162856727,660162862175) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 53400 100 (660162858582,660162864022) bracket53400

set_option maxRecDepth 4000 in
private theorem bracket53600 : TwinProductBracket 1000000000000 53600 (660162854651,660162860108) := by
  have hc : twinRoundedRun 53500 100 (660162856727,660162862175) = (660162854651,660162860108) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 53500 100 (660162856727,660162862175) bracket53500

set_option maxRecDepth 4000 in
private theorem bracket53700 : TwinProductBracket 1000000000000 53700 (660162851893,660162857362) := by
  have hc : twinRoundedRun 53600 100 (660162854651,660162860108) = (660162851893,660162857362) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 53600 100 (660162854651,660162860108) bracket53600

set_option maxRecDepth 4000 in
private theorem bracket53800 : TwinProductBracket 1000000000000 53800 (660162850061,660162855538) := by
  have hc : twinRoundedRun 53700 100 (660162851893,660162857362) = (660162850061,660162855538) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 53700 100 (660162851893,660162857362) bracket53700

set_option maxRecDepth 4000 in
private theorem bracket53900 : TwinProductBracket 1000000000000 53900 (660162847553,660162853041) := by
  have hc : twinRoundedRun 53800 100 (660162850061,660162855538) = (660162847553,660162853041) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 53800 100 (660162850061,660162855538) bracket53800

set_option maxRecDepth 4000 in
private theorem bracket54000 : TwinProductBracket 1000000000000 54000 (660162845734,660162851230) := by
  have hc : twinRoundedRun 53900 100 (660162847553,660162853041) = (660162845734,660162851230) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 53900 100 (660162847553,660162853041) bracket53900

set_option maxRecDepth 4000 in
private theorem bracket54100 : TwinProductBracket 1000000000000 54100 (660162843922,660162849426) := by
  have hc : twinRoundedRun 54000 100 (660162845734,660162851230) = (660162843922,660162849426) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 54000 100 (660162845734,660162851230) bracket54000

set_option maxRecDepth 4000 in
private theorem bracket54200 : TwinProductBracket 1000000000000 54200 (660162841890,660162847403) := by
  have hc : twinRoundedRun 54100 100 (660162843922,660162849426) = (660162841890,660162847403) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 54100 100 (660162843922,660162849426) bracket54100

set_option maxRecDepth 4000 in
private theorem bracket54300 : TwinProductBracket 1000000000000 54300 (660162840541,660162846060) := by
  have hc : twinRoundedRun 54200 100 (660162841890,660162847403) = (660162840541,660162846060) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 54200 100 (660162841890,660162847403) bracket54200

set_option maxRecDepth 4000 in
private theorem bracket54400 : TwinProductBracket 1000000000000 54400 (660162838525,660162844053) := by
  have hc : twinRoundedRun 54300 100 (660162840541,660162846060) = (660162838525,660162844053) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 54300 100 (660162840541,660162846060) bracket54300

set_option maxRecDepth 4000 in
private theorem bracket54500 : TwinProductBracket 1000000000000 54500 (660162835623,660162841164) := by
  have hc : twinRoundedRun 54400 100 (660162838525,660162844053) = (660162835623,660162841164) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 54400 100 (660162838525,660162844053) bracket54400

set_option maxRecDepth 4000 in
private theorem bracket54600 : TwinProductBracket 1000000000000 54600 (660162833178,660162838730) := by
  have hc : twinRoundedRun 54500 100 (660162835623,660162841164) = (660162833178,660162838730) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 54500 100 (660162835623,660162841164) bracket54500

set_option maxRecDepth 4000 in
private theorem bracket54700 : TwinProductBracket 1000000000000 54700 (660162831183,660162836744) := by
  have hc : twinRoundedRun 54600 100 (660162833178,660162838730) = (660162831183,660162836744) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 54600 100 (660162833178,660162838730) bracket54600

set_option maxRecDepth 4000 in
private theorem bracket54800 : TwinProductBracket 1000000000000 54800 (660162828975,660162834546) := by
  have hc : twinRoundedRun 54700 100 (660162831183,660162836744) = (660162828975,660162834546) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 54700 100 (660162831183,660162836744) bracket54700

set_option maxRecDepth 4000 in
private theorem bracket54900 : TwinProductBracket 1000000000000 54900 (660162827655,660162833232) := by
  have hc : twinRoundedRun 54800 100 (660162828975,660162834546) = (660162827655,660162833232) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 54800 100 (660162828975,660162834546) bracket54800

set_option maxRecDepth 4000 in
private theorem bracket55000 : TwinProductBracket 1000000000000 55000 (660162825684,660162831270) := by
  have hc : twinRoundedRun 54900 100 (660162827655,660162833232) = (660162825684,660162831270) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 54900 100 (660162827655,660162833232) bracket54900

set_option maxRecDepth 4000 in
private theorem bracket55100 : TwinProductBracket 1000000000000 55100 (660162823719,660162829314) := by
  have hc : twinRoundedRun 55000 100 (660162825684,660162831270) = (660162823719,660162829314) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 55000 100 (660162825684,660162831270) bracket55000

set_option maxRecDepth 4000 in
private theorem bracket55200 : TwinProductBracket 1000000000000 55200 (660162822195,660162827797) := by
  have hc : twinRoundedRun 55100 100 (660162823719,660162829314) = (660162822195,660162827797) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 55100 100 (660162823719,660162829314) bracket55100

set_option maxRecDepth 4000 in
private theorem bracket55300 : TwinProductBracket 1000000000000 55300 (660162820026,660162825638) := by
  have hc : twinRoundedRun 55200 100 (660162822195,660162827797) = (660162820026,660162825638) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 55200 100 (660162822195,660162827797) bracket55200

set_option maxRecDepth 4000 in
private theorem bracket55400 : TwinProductBracket 1000000000000 55400 (660162817866,660162823488) := by
  have hc : twinRoundedRun 55300 100 (660162820026,660162825638) = (660162817866,660162823488) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 55300 100 (660162820026,660162825638) bracket55300

set_option maxRecDepth 4000 in
private theorem bracket55500 : TwinProductBracket 1000000000000 55500 (660162816575,660162822203) := by
  have hc : twinRoundedRun 55400 100 (660162817866,660162823488) = (660162816575,660162822203) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 55400 100 (660162817866,660162823488) bracket55400

set_option maxRecDepth 4000 in
private theorem bracket55600 : TwinProductBracket 1000000000000 55600 (660162815073,660162820708) := by
  have hc : twinRoundedRun 55500 100 (660162816575,660162822203) = (660162815073,660162820708) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 55500 100 (660162816575,660162822203) bracket55500

set_option maxRecDepth 4000 in
private theorem bracket55700 : TwinProductBracket 1000000000000 55700 (660162812081,660162817730) := by
  have hc : twinRoundedRun 55600 100 (660162815073,660162820708) = (660162812081,660162817730) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 55600 100 (660162815073,660162820708) bracket55600

set_option maxRecDepth 4000 in
private theorem bracket55800 : TwinProductBracket 1000000000000 55800 (660162810377,660162816034) := by
  have hc : twinRoundedRun 55700 100 (660162812081,660162817730) = (660162810377,660162816034) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 55700 100 (660162812081,660162817730) bracket55700

set_option maxRecDepth 4000 in
private theorem bracket55900 : TwinProductBracket 1000000000000 55900 (660162807833,660162813502) := by
  have hc : twinRoundedRun 55800 100 (660162810377,660162816034) = (660162807833,660162813502) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 55800 100 (660162810377,660162816034) bracket55800

set_option maxRecDepth 4000 in
private theorem bracket56000 : TwinProductBracket 1000000000000 56000 (660162805717,660162811396) := by
  have hc : twinRoundedRun 55900 100 (660162807833,660162813502) = (660162805717,660162811396) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 55900 100 (660162807833,660162813502) bracket55900

set_option maxRecDepth 4000 in
private theorem bracket56100 : TwinProductBracket 1000000000000 56100 (660162803822,660162809510) := by
  have hc : twinRoundedRun 56000 100 (660162805717,660162811396) = (660162803822,660162809510) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 56000 100 (660162805717,660162811396) bracket56000

set_option maxRecDepth 4000 in
private theorem bracket56200 : TwinProductBracket 1000000000000 56200 (660162801932,660162807629) := by
  have hc : twinRoundedRun 56100 100 (660162803822,660162809510) = (660162801932,660162807629) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 56100 100 (660162803822,660162809510) bracket56100

set_option maxRecDepth 4000 in
private theorem bracket56300 : TwinProductBracket 1000000000000 56300 (660162800051,660162805757) := by
  have hc : twinRoundedRun 56200 100 (660162801932,660162807629) = (660162800051,660162805757) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 56200 100 (660162801932,660162807629) bracket56200

set_option maxRecDepth 4000 in
private theorem bracket56400 : TwinProductBracket 1000000000000 56400 (660162798593,660162804306) := by
  have hc : twinRoundedRun 56300 100 (660162800051,660162805757) = (660162798593,660162804306) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 56300 100 (660162800051,660162805757) bracket56300

set_option maxRecDepth 4000 in
private theorem bracket56500 : TwinProductBracket 1000000000000 56500 (660162796308,660162802032) := by
  have hc : twinRoundedRun 56400 100 (660162798593,660162804306) = (660162796308,660162802032) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 56400 100 (660162798593,660162804306) bracket56400

set_option maxRecDepth 4000 in
private theorem bracket56600 : TwinProductBracket 1000000000000 56600 (660162793824,660162799560) := by
  have hc : twinRoundedRun 56500 100 (660162796308,660162802032) = (660162793824,660162799560) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 56500 100 (660162796308,660162802032) bracket56500

set_option maxRecDepth 4000 in
private theorem bracket56700 : TwinProductBracket 1000000000000 56700 (660162792176,660162797920) := by
  have hc : twinRoundedRun 56600 100 (660162793824,660162799560) = (660162792176,660162797920) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 56600 100 (660162793824,660162799560) bracket56600

set_option maxRecDepth 4000 in
private theorem bracket56800 : TwinProductBracket 1000000000000 56800 (660162790120,660162795874) := by
  have hc : twinRoundedRun 56700 100 (660162792176,660162797920) = (660162790120,660162795874) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 56700 100 (660162792176,660162797920) bracket56700

set_option maxRecDepth 4000 in
private theorem bracket56900 : TwinProductBracket 1000000000000 56900 (660162787868,660162793633) := by
  have hc : twinRoundedRun 56800 100 (660162790120,660162795874) = (660162787868,660162793633) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 56800 100 (660162790120,660162795874) bracket56800

set_option maxRecDepth 4000 in
private theorem bracket57000 : TwinProductBracket 1000000000000 57000 (660162785216,660162790994) := by
  have hc : twinRoundedRun 56900 100 (660162787868,660162793633) = (660162785216,660162790994) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 56900 100 (660162787868,660162793633) bracket56900

set_option maxRecDepth 4000 in
private theorem bracket57100 : TwinProductBracket 1000000000000 57100 (660162783592,660162789378) := by
  have hc : twinRoundedRun 57000 100 (660162785216,660162790994) = (660162783592,660162789378) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 57000 100 (660162785216,660162790994) bracket57000

set_option maxRecDepth 4000 in
private theorem bracket57200 : TwinProductBracket 1000000000000 57200 (660162781363,660162787160) := by
  have hc : twinRoundedRun 57100 100 (660162783592,660162789378) = (660162781363,660162787160) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 57100 100 (660162783592,660162789378) bracket57100

set_option maxRecDepth 4000 in
private theorem bracket57300 : TwinProductBracket 1000000000000 57300 (660162779343,660162785150) := by
  have hc : twinRoundedRun 57200 100 (660162781363,660162787160) = (660162779343,660162785150) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 57200 100 (660162781363,660162787160) bracket57200

set_option maxRecDepth 4000 in
private theorem bracket57400 : TwinProductBracket 1000000000000 57400 (660162777332,660162783149) := by
  have hc : twinRoundedRun 57300 100 (660162779343,660162785150) = (660162777332,660162783149) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 57300 100 (660162779343,660162785150) bracket57300

set_option maxRecDepth 4000 in
private theorem bracket57500 : TwinProductBracket 1000000000000 57500 (660162776130,660162781953) := by
  have hc : twinRoundedRun 57400 100 (660162777332,660162783149) = (660162776130,660162781953) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 57400 100 (660162777332,660162783149) bracket57400

set_option maxRecDepth 4000 in
private theorem bracket57600 : TwinProductBracket 1000000000000 57600 (660162774530,660162780361) := by
  have hc : twinRoundedRun 57500 100 (660162776130,660162781953) = (660162774530,660162780361) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 57500 100 (660162776130,660162781953) bracket57500

set_option maxRecDepth 4000 in
private theorem bracket57700 : TwinProductBracket 1000000000000 57700 (660162772739,660162778579) := by
  have hc : twinRoundedRun 57600 100 (660162774530,660162780361) = (660162772739,660162778579) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 57600 100 (660162774530,660162780361) bracket57600

set_option maxRecDepth 4000 in
private theorem bracket57800 : TwinProductBracket 1000000000000 57800 (660162770357,660162776209) := by
  have hc : twinRoundedRun 57700 100 (660162772739,660162778579) = (660162770357,660162776209) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 57700 100 (660162772739,660162778579) bracket57700

set_option maxRecDepth 4000 in
private theorem bracket57900 : TwinProductBracket 1000000000000 57900 (660162768576,660162774437) := by
  have hc : twinRoundedRun 57800 100 (660162770357,660162776209) = (660162768576,660162774437) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 57800 100 (660162770357,660162776209) bracket57800

set_option maxRecDepth 4000 in
private theorem bracket58000 : TwinProductBracket 1000000000000 58000 (660162767000,660162772869) := by
  have hc : twinRoundedRun 57900 100 (660162768576,660162774437) = (660162767000,660162772869) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 57900 100 (660162768576,660162774437) bracket57900

set_option maxRecDepth 4000 in
private theorem bracket58100 : TwinProductBracket 1000000000000 58100 (660162765037,660162770916) := by
  have hc : twinRoundedRun 58000 100 (660162767000,660162772869) = (660162765037,660162770916) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 58000 100 (660162767000,660162772869) bracket58000

set_option maxRecDepth 4000 in
private theorem bracket58200 : TwinProductBracket 1000000000000 58200 (660162762884,660162768774) := by
  have hc : twinRoundedRun 58100 100 (660162765037,660162770916) = (660162762884,660162768774) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 58100 100 (660162765037,660162770916) bracket58100

set_option maxRecDepth 4000 in
private theorem bracket58300 : TwinProductBracket 1000000000000 58300 (660162761324,660162767222) := by
  have hc : twinRoundedRun 58200 100 (660162762884,660162768774) = (660162761324,660162767222) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 58200 100 (660162762884,660162768774) bracket58200

set_option maxRecDepth 4000 in
private theorem bracket58400 : TwinProductBracket 1000000000000 58400 (660162759381,660162765289) := by
  have hc : twinRoundedRun 58300 100 (660162761324,660162767222) = (660162759381,660162765289) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 58300 100 (660162761324,660162767222) bracket58300

set_option maxRecDepth 4000 in
private theorem bracket58500 : TwinProductBracket 1000000000000 58500 (660162757441,660162763359) := by
  have hc : twinRoundedRun 58400 100 (660162759381,660162765289) = (660162757441,660162763359) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 58400 100 (660162759381,660162765289) bracket58400

set_option maxRecDepth 4000 in
private theorem bracket58600 : TwinProductBracket 1000000000000 58600 (660162756090,660162762015) := by
  have hc : twinRoundedRun 58500 100 (660162757441,660162763359) = (660162756090,660162762015) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 58500 100 (660162757441,660162763359) bracket58500

set_option maxRecDepth 4000 in
private theorem bracket58700 : TwinProductBracket 1000000000000 58700 (660162754166,660162760101) := by
  have hc : twinRoundedRun 58600 100 (660162756090,660162762015) = (660162754166,660162760101) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 58600 100 (660162756090,660162762015) bracket58600

set_option maxRecDepth 4000 in
private theorem bracket58800 : TwinProductBracket 1000000000000 58800 (660162752438,660162758382) := by
  have hc : twinRoundedRun 58700 100 (660162754166,660162760101) = (660162752438,660162758382) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 58700 100 (660162754166,660162760101) bracket58700

set_option maxRecDepth 4000 in
private theorem bracket58900 : TwinProductBracket 1000000000000 58900 (660162751865,660162757812) := by
  have hc : twinRoundedRun 58800 100 (660162752438,660162758382) = (660162751865,660162757812) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 58800 100 (660162752438,660162758382) bracket58800

set_option maxRecDepth 4000 in
private theorem bracket59000 : TwinProductBracket 1000000000000 59000 (660162749578,660162755537) := by
  have hc : twinRoundedRun 58900 100 (660162751865,660162757812) = (660162749578,660162755537) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 58900 100 (660162751865,660162757812) bracket58900

set_option maxRecDepth 4000 in
private theorem bracket59100 : TwinProductBracket 1000000000000 59100 (660162747298,660162753269) := by
  have hc : twinRoundedRun 59000 100 (660162749578,660162755537) = (660162747298,660162753269) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 59000 100 (660162749578,660162755537) bracket59000

set_option maxRecDepth 4000 in
private theorem bracket59200 : TwinProductBracket 1000000000000 59200 (660162745408,660162751389) := by
  have hc : twinRoundedRun 59100 100 (660162747298,660162753269) = (660162745408,660162751389) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 59100 100 (660162747298,660162753269) bracket59100

set_option maxRecDepth 4000 in
private theorem bracket59300 : TwinProductBracket 1000000000000 59300 (660162743521,660162749512) := by
  have hc : twinRoundedRun 59200 100 (660162745408,660162751389) = (660162743521,660162749512) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 59200 100 (660162745408,660162751389) bracket59200

set_option maxRecDepth 4000 in
private theorem bracket59400 : TwinProductBracket 1000000000000 59400 (660162741641,660162747642) := by
  have hc : twinRoundedRun 59300 100 (660162743521,660162749512) = (660162741641,660162747642) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 59300 100 (660162743521,660162749512) bracket59300

set_option maxRecDepth 4000 in
private theorem bracket59500 : TwinProductBracket 1000000000000 59500 (660162739582,660162745594) := by
  have hc : twinRoundedRun 59400 100 (660162741641,660162747642) = (660162739582,660162745594) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 59400 100 (660162741641,660162747642) bracket59400

set_option maxRecDepth 4000 in
private theorem bracket59600 : TwinProductBracket 1000000000000 59600 (660162738274,660162744293) := by
  have hc : twinRoundedRun 59500 100 (660162739582,660162745594) = (660162738274,660162744293) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 59500 100 (660162739582,660162745594) bracket59500

set_option maxRecDepth 4000 in
private theorem bracket59700 : TwinProductBracket 1000000000000 59700 (660162736042,660162742073) := by
  have hc : twinRoundedRun 59600 100 (660162738274,660162744293) = (660162736042,660162742073) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 59600 100 (660162738274,660162744293) bracket59600

set_option maxRecDepth 4000 in
private theorem bracket59800 : TwinProductBracket 1000000000000 59800 (660162734189,660162740230) := by
  have hc : twinRoundedRun 59700 100 (660162736042,660162742073) = (660162734189,660162740230) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 59700 100 (660162736042,660162742073) bracket59700

set_option maxRecDepth 4000 in
private theorem bracket59900 : TwinProductBracket 1000000000000 59900 (660162733264,660162739310) := by
  have hc : twinRoundedRun 59800 100 (660162734189,660162740230) = (660162733264,660162739310) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 59800 100 (660162734189,660162740230) bracket59800

set_option maxRecDepth 4000 in
private theorem bracket60000 : TwinProductBracket 1000000000000 60000 (660162731976,660162738029) := by
  have hc : twinRoundedRun 59900 100 (660162733264,660162739310) = (660162731976,660162738029) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 59900 100 (660162733264,660162739310) bracket59900

set_option maxRecDepth 4000 in
private theorem bracket60100 : TwinProductBracket 1000000000000 60100 (660162730324,660162736386) := by
  have hc : twinRoundedRun 60000 100 (660162731976,660162738029) = (660162730324,660162736386) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 60000 100 (660162731976,660162738029) bracket60000

set_option maxRecDepth 4000 in
private theorem bracket60200 : TwinProductBracket 1000000000000 60200 (660162728494,660162734566) := by
  have hc : twinRoundedRun 60100 100 (660162730324,660162736386) = (660162728494,660162734566) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 60100 100 (660162730324,660162736386) bracket60100

set_option maxRecDepth 4000 in
private theorem bracket60300 : TwinProductBracket 1000000000000 60300 (660162726853,660162732934) := by
  have hc : twinRoundedRun 60200 100 (660162728494,660162734566) = (660162726853,660162732934) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 60200 100 (660162728494,660162734566) bracket60200

set_option maxRecDepth 4000 in
private theorem bracket60400 : TwinProductBracket 1000000000000 60400 (660162725398,660162731487) := by
  have hc : twinRoundedRun 60300 100 (660162726853,660162732934) = (660162725398,660162731487) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 60300 100 (660162726853,660162732934) bracket60300

set_option maxRecDepth 4000 in
private theorem bracket60500 : TwinProductBracket 1000000000000 60500 (660162724131,660162730227) := by
  have hc : twinRoundedRun 60400 100 (660162725398,660162731487) = (660162724131,660162730227) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 60400 100 (660162725398,660162731487) bracket60400

set_option maxRecDepth 4000 in
private theorem bracket60600 : TwinProductBracket 1000000000000 60600 (660162723227,660162729328) := by
  have hc : twinRoundedRun 60500 100 (660162724131,660162730227) = (660162723227,660162729328) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 60500 100 (660162724131,660162730227) bracket60500

set_option maxRecDepth 4000 in
private theorem bracket60700 : TwinProductBracket 1000000000000 60700 (660162720887,660162727001) := by
  have hc : twinRoundedRun 60600 100 (660162723227,660162729328) = (660162720887,660162727001) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 60600 100 (660162723227,660162729328) bracket60600

set_option maxRecDepth 4000 in
private theorem bracket60800 : TwinProductBracket 1000000000000 60800 (660162718915,660162725040) := by
  have hc : twinRoundedRun 60700 100 (660162720887,660162727001) = (660162718915,660162725040) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 60700 100 (660162720887,660162727001) bracket60700

set_option maxRecDepth 4000 in
private theorem bracket60900 : TwinProductBracket 1000000000000 60900 (660162717662,660162723794) := by
  have hc : twinRoundedRun 60800 100 (660162718915,660162725040) = (660162717662,660162723794) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 60800 100 (660162718915,660162725040) bracket60800

set_option maxRecDepth 4000 in
private theorem bracket61000 : TwinProductBracket 1000000000000 61000 (660162716060,660162722201) := by
  have hc : twinRoundedRun 60900 100 (660162717662,660162723794) = (660162716060,660162722201) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 60900 100 (660162717662,660162723794) bracket60900

set_option maxRecDepth 4000 in
private theorem bracket61100 : TwinProductBracket 1000000000000 61100 (660162714460,660162720610) := by
  have hc : twinRoundedRun 61000 100 (660162716060,660162722201) = (660162714460,660162720610) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 61000 100 (660162716060,660162722201) bracket61000

set_option maxRecDepth 4000 in
private theorem bracket61200 : TwinProductBracket 1000000000000 61200 (660162713398,660162719554) := by
  have hc : twinRoundedRun 61100 100 (660162714460,660162720610) = (660162713398,660162719554) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 61100 100 (660162714460,660162720610) bracket61100

set_option maxRecDepth 4000 in
private theorem bracket61300 : TwinProductBracket 1000000000000 61300 (660162711987,660162718151) := by
  have hc : twinRoundedRun 61200 100 (660162713398,660162719554) = (660162711987,660162718151) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 61200 100 (660162713398,660162719554) bracket61200

set_option maxRecDepth 4000 in
private theorem bracket61400 : TwinProductBracket 1000000000000 61400 (660162710579,660162716751) := by
  have hc : twinRoundedRun 61300 100 (660162711987,660162718151) = (660162710579,660162716751) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 61300 100 (660162711987,660162718151) bracket61300

set_option maxRecDepth 4000 in
private theorem bracket61500 : TwinProductBracket 1000000000000 61500 (660162708826,660162715008) := by
  have hc : twinRoundedRun 61400 100 (660162710579,660162716751) = (660162708826,660162715008) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 61400 100 (660162710579,660162716751) bracket61400

set_option maxRecDepth 4000 in
private theorem bracket61600 : TwinProductBracket 1000000000000 61600 (660162707251,660162713442) := by
  have hc : twinRoundedRun 61500 100 (660162708826,660162715008) = (660162707251,660162713442) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 61500 100 (660162708826,660162715008) bracket61500

set_option maxRecDepth 4000 in
private theorem bracket61700 : TwinProductBracket 1000000000000 61700 (660162704989,660162711193) := by
  have hc : twinRoundedRun 61600 100 (660162707251,660162713442) = (660162704989,660162711193) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 61600 100 (660162707251,660162713442) bracket61600

set_option maxRecDepth 4000 in
private theorem bracket61800 : TwinProductBracket 1000000000000 61800 (660162703772,660162709983) := by
  have hc : twinRoundedRun 61700 100 (660162704989,660162711193) = (660162703772,660162709983) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 61700 100 (660162704989,660162711193) bracket61700

set_option maxRecDepth 4000 in
private theorem bracket61900 : TwinProductBracket 1000000000000 61900 (660162702561,660162708779) := by
  have hc : twinRoundedRun 61800 100 (660162703772,660162709983) = (660162702561,660162708779) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 61800 100 (660162703772,660162709983) bracket61800

set_option maxRecDepth 4000 in
private theorem bracket62000 : TwinProductBracket 1000000000000 62000 (660162700837,660162707065) := by
  have hc : twinRoundedRun 61900 100 (660162702561,660162708779) = (660162700837,660162707065) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 61900 100 (660162702561,660162708779) bracket61900

set_option maxRecDepth 4000 in
private theorem bracket62100 : TwinProductBracket 1000000000000 62100 (660162699117,660162705355) := by
  have hc : twinRoundedRun 62000 100 (660162700837,660162707065) = (660162699117,660162705355) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 62000 100 (660162700837,660162707065) bracket62000

set_option maxRecDepth 4000 in
private theorem bracket62200 : TwinProductBracket 1000000000000 62200 (660162697575,660162703822) := by
  have hc : twinRoundedRun 62100 100 (660162699117,660162705355) = (660162697575,660162703822) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 62100 100 (660162699117,660162705355) bracket62100

set_option maxRecDepth 4000 in
private theorem bracket62300 : TwinProductBracket 1000000000000 62300 (660162696207,660162702462) := by
  have hc : twinRoundedRun 62200 100 (660162697575,660162703822) = (660162696207,660162702462) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 62200 100 (660162697575,660162703822) bracket62200

set_option maxRecDepth 4000 in
private theorem bracket62400 : TwinProductBracket 1000000000000 62400 (660162695015,660162701277) := by
  have hc : twinRoundedRun 62300 100 (660162696207,660162702462) = (660162695015,660162701277) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 62300 100 (660162696207,660162702462) bracket62300

set_option maxRecDepth 4000 in
private theorem bracket62500 : TwinProductBracket 1000000000000 62500 (660162693485,660162699756) := by
  have hc : twinRoundedRun 62400 100 (660162695015,660162701277) = (660162693485,660162699756) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 62400 100 (660162695015,660162701277) bracket62400

set_option maxRecDepth 4000 in
private theorem bracket62600 : TwinProductBracket 1000000000000 62600 (660162691963,660162698243) := by
  have hc : twinRoundedRun 62500 100 (660162693485,660162699756) = (660162691963,660162698243) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 62500 100 (660162693485,660162699756) bracket62500

set_option maxRecDepth 4000 in
private theorem bracket62700 : TwinProductBracket 1000000000000 62700 (660162690442,660162696731) := by
  have hc : twinRoundedRun 62600 100 (660162691963,660162698243) = (660162690442,660162696731) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 62600 100 (660162691963,660162698243) bracket62600

set_option maxRecDepth 4000 in
private theorem bracket62800 : TwinProductBracket 1000000000000 62800 (660162689098,660162695395) := by
  have hc : twinRoundedRun 62700 100 (660162690442,660162696731) = (660162689098,660162695395) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 62700 100 (660162690442,660162696731) bracket62700

set_option maxRecDepth 4000 in
private theorem bracket62900 : TwinProductBracket 1000000000000 62900 (660162687755,660162694060) := by
  have hc : twinRoundedRun 62800 100 (660162689098,660162695395) = (660162687755,660162694060) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 62800 100 (660162689098,660162695395) bracket62800

set_option maxRecDepth 4000 in
private theorem bracket63000 : TwinProductBracket 1000000000000 63000 (660162685918,660162692234) := by
  have hc : twinRoundedRun 62900 100 (660162687755,660162694060) = (660162685918,660162692234) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 62900 100 (660162687755,660162694060) bracket62900

set_option maxRecDepth 4000 in
private theorem bracket63100 : TwinProductBracket 1000000000000 63100 (660162684753,660162691076) := by
  have hc : twinRoundedRun 63000 100 (660162685918,660162692234) = (660162684753,660162691076) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 63000 100 (660162685918,660162692234) bracket63000

set_option maxRecDepth 4000 in
private theorem bracket63200 : TwinProductBracket 1000000000000 63200 (660162683425,660162689756) := by
  have hc : twinRoundedRun 63100 100 (660162684753,660162691076) = (660162683425,660162689756) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 63100 100 (660162684753,660162691076) bracket63100

set_option maxRecDepth 4000 in
private theorem bracket63300 : TwinProductBracket 1000000000000 63300 (660162682432,660162688769) := by
  have hc : twinRoundedRun 63200 100 (660162683425,660162689756) = (660162682432,660162688769) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 63200 100 (660162683425,660162689756) bracket63200

set_option maxRecDepth 4000 in
private theorem bracket63400 : TwinProductBracket 1000000000000 63400 (660162680287,660162686637) := by
  have hc : twinRoundedRun 63300 100 (660162682432,660162688769) = (660162680287,660162686637) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 63300 100 (660162682432,660162688769) bracket63300

set_option maxRecDepth 4000 in
private theorem bracket63500 : TwinProductBracket 1000000000000 63500 (660162678478,660162684839) := by
  have hc : twinRoundedRun 63400 100 (660162680287,660162686637) = (660162678478,660162684839) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 63400 100 (660162680287,660162686637) bracket63400

set_option maxRecDepth 4000 in
private theorem bracket63600 : TwinProductBracket 1000000000000 63600 (660162677002,660162683372) := by
  have hc : twinRoundedRun 63500 100 (660162678478,660162684839) = (660162677002,660162683372) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 63500 100 (660162678478,660162684839) bracket63500

set_option maxRecDepth 4000 in
private theorem bracket63700 : TwinProductBracket 1000000000000 63700 (660162674878,660162681261) := by
  have hc : twinRoundedRun 63600 100 (660162677002,660162683372) = (660162674878,660162681261) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 63600 100 (660162677002,660162683372) bracket63600

set_option maxRecDepth 4000 in
private theorem bracket63800 : TwinProductBracket 1000000000000 63800 (660162673085,660162679479) := by
  have hc : twinRoundedRun 63700 100 (660162674878,660162681261) = (660162673085,660162679479) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 63700 100 (660162674878,660162681261) bracket63700

set_option maxRecDepth 4000 in
private theorem bracket63900 : TwinProductBracket 1000000000000 63900 (660162671786,660162678188) := by
  have hc : twinRoundedRun 63800 100 (660162673085,660162679479) = (660162671786,660162678188) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 63800 100 (660162673085,660162679479) bracket63800

set_option maxRecDepth 4000 in
private theorem bracket64000 : TwinProductBracket 1000000000000 64000 (660162670652,660162677061) := by
  have hc : twinRoundedRun 63900 100 (660162671786,660162678188) = (660162670652,660162677061) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 63900 100 (660162671786,660162678188) bracket63900

set_option maxRecDepth 4000 in
private theorem bracket64100 : TwinProductBracket 1000000000000 64100 (660162669199,660162675617) := by
  have hc : twinRoundedRun 64000 100 (660162670652,660162677061) = (660162669199,660162675617) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 64000 100 (660162670652,660162677061) bracket64000

set_option maxRecDepth 4000 in
private theorem bracket64200 : TwinProductBracket 1000000000000 64200 (660162667911,660162674337) := by
  have hc : twinRoundedRun 64100 100 (660162669199,660162675617) = (660162667911,660162674337) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 64100 100 (660162669199,660162675617) bracket64100

set_option maxRecDepth 4000 in
private theorem bracket64300 : TwinProductBracket 1000000000000 64300 (660162666788,660162673221) := by
  have hc : twinRoundedRun 64200 100 (660162667911,660162674337) = (660162666788,660162673221) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 64200 100 (660162667911,660162674337) bracket64200

set_option maxRecDepth 4000 in
private theorem bracket64400 : TwinProductBracket 1000000000000 64400 (660162665508,660162671949) := by
  have hc : twinRoundedRun 64300 100 (660162666788,660162673221) = (660162665508,660162671949) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 64300 100 (660162666788,660162673221) bracket64300

set_option maxRecDepth 4000 in
private theorem bracket64500 : TwinProductBracket 1000000000000 64500 (660162664234,660162670683) := by
  have hc : twinRoundedRun 64400 100 (660162665508,660162671949) = (660162664234,660162670683) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 64400 100 (660162665508,660162671949) bracket64400

set_option maxRecDepth 4000 in
private theorem bracket64600 : TwinProductBracket 1000000000000 64600 (660162663280,660162669735) := by
  have hc : twinRoundedRun 64500 100 (660162664234,660162670683) = (660162663280,660162669735) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 64500 100 (660162664234,660162670683) bracket64500

set_option maxRecDepth 4000 in
private theorem bracket64700 : TwinProductBracket 1000000000000 64700 (660162661536,660162668002) := by
  have hc : twinRoundedRun 64600 100 (660162663280,660162669735) = (660162661536,660162668002) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 64600 100 (660162663280,660162669735) bracket64600

set_option maxRecDepth 4000 in
private theorem bracket64800 : TwinProductBracket 1000000000000 64800 (660162660430,660162666903) := by
  have hc : twinRoundedRun 64700 100 (660162661536,660162668002) = (660162660430,660162666903) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 64700 100 (660162661536,660162668002) bracket64700

set_option maxRecDepth 4000 in
private theorem bracket64900 : TwinProductBracket 1000000000000 64900 (660162659172,660162665653) := by
  have hc : twinRoundedRun 64800 100 (660162660430,660162666903) = (660162659172,660162665653) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 64800 100 (660162660430,660162666903) bracket64800

set_option maxRecDepth 4000 in
private theorem bracket65000 : TwinProductBracket 1000000000000 65000 (660162657916,660162664405) := by
  have hc : twinRoundedRun 64900 100 (660162659172,660162665653) = (660162657916,660162664405) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 64900 100 (660162659172,660162665653) bracket64900

set_option maxRecDepth 4000 in
private theorem bracket65100 : TwinProductBracket 1000000000000 65100 (660162656350,660162662849) := by
  have hc : twinRoundedRun 65000 100 (660162657916,660162664405) = (660162656350,660162662849) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 65000 100 (660162657916,660162664405) bracket65000

set_option maxRecDepth 4000 in
private theorem bracket65200 : TwinProductBracket 1000000000000 65200 (660162654478,660162660989) := by
  have hc : twinRoundedRun 65100 100 (660162656350,660162662849) = (660162654478,660162660989) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 65100 100 (660162656350,660162662849) bracket65100

set_option maxRecDepth 4000 in
private theorem bracket65300 : TwinProductBracket 1000000000000 65300 (660162653234,660162659753) := by
  have hc : twinRoundedRun 65200 100 (660162654478,660162660989) = (660162653234,660162659753) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 65200 100 (660162654478,660162660989) bracket65200

set_option maxRecDepth 4000 in
private theorem bracket65400 : TwinProductBracket 1000000000000 65400 (660162651994,660162658521) := by
  have hc : twinRoundedRun 65300 100 (660162653234,660162659753) = (660162651994,660162658521) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 65300 100 (660162653234,660162659753) bracket65300

set_option maxRecDepth 4000 in
private theorem bracket65500 : TwinProductBracket 1000000000000 65500 (660162650601,660162657137) := by
  have hc : twinRoundedRun 65400 100 (660162651994,660162658521) = (660162650601,660162657137) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 65400 100 (660162651994,660162658521) bracket65400

set_option maxRecDepth 4000 in
private theorem bracket65600 : TwinProductBracket 1000000000000 65600 (660162648753,660162655301) := by
  have hc : twinRoundedRun 65500 100 (660162650601,660162657137) = (660162648753,660162655301) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 65500 100 (660162650601,660162657137) bracket65500

set_option maxRecDepth 4000 in
private theorem bracket65700 : TwinProductBracket 1000000000000 65700 (660162647214,660162653772) := by
  have hc : twinRoundedRun 65600 100 (660162648753,660162655301) = (660162647214,660162653772) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 65600 100 (660162648753,660162655301) bracket65600

set_option maxRecDepth 4000 in
private theorem bracket65800 : TwinProductBracket 1000000000000 65800 (660162645684,660162652252) := by
  have hc : twinRoundedRun 65700 100 (660162647214,660162653772) = (660162645684,660162652252) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 65700 100 (660162647214,660162653772) bracket65700

set_option maxRecDepth 4000 in
private theorem bracket65900 : TwinProductBracket 1000000000000 65900 (660162644154,660162650732) := by
  have hc : twinRoundedRun 65800 100 (660162645684,660162652252) = (660162644154,660162650732) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 65800 100 (660162645684,660162652252) bracket65800

set_option maxRecDepth 4000 in
private theorem bracket66000 : TwinProductBracket 1000000000000 66000 (660162642786,660162649373) := by
  have hc : twinRoundedRun 65900 100 (660162644154,660162650732) = (660162642786,660162649373) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 65900 100 (660162644154,660162650732) bracket65900

set_option maxRecDepth 4000 in
private theorem bracket66100 : TwinProductBracket 1000000000000 66100 (660162641570,660162648165) := by
  have hc : twinRoundedRun 66000 100 (660162642786,660162649373) = (660162641570,660162648165) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 66000 100 (660162642786,660162649373) bracket66000

set_option maxRecDepth 4000 in
private theorem bracket66200 : TwinProductBracket 1000000000000 66200 (660162640208,660162646812) := by
  have hc : twinRoundedRun 66100 100 (660162641570,660162648165) = (660162640208,660162646812) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 66100 100 (660162641570,660162648165) bracket66100

set_option maxRecDepth 4000 in
private theorem bracket66300 : TwinProductBracket 1000000000000 66300 (660162639604,660162646212) := by
  have hc : twinRoundedRun 66200 100 (660162640208,660162646812) = (660162639604,660162646212) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 66200 100 (660162640208,660162646812) bracket66200

set_option maxRecDepth 4000 in
private theorem bracket66400 : TwinProductBracket 1000000000000 66400 (660162638252,660162644869) := by
  have hc : twinRoundedRun 66300 100 (660162639604,660162646212) = (660162638252,660162644869) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 66300 100 (660162639604,660162646212) bracket66300

set_option maxRecDepth 4000 in
private theorem bracket66500 : TwinProductBracket 1000000000000 66500 (660162636902,660162643528) := by
  have hc : twinRoundedRun 66400 100 (660162638252,660162644869) = (660162636902,660162643528) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 66400 100 (660162638252,660162644869) bracket66400

set_option maxRecDepth 4000 in
private theorem bracket66600 : TwinProductBracket 1000000000000 66600 (660162635406,660162642042) := by
  have hc : twinRoundedRun 66500 100 (660162636902,660162643528) = (660162635406,660162642042) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 66500 100 (660162636902,660162643528) bracket66500

set_option maxRecDepth 4000 in
private theorem bracket66700 : TwinProductBracket 1000000000000 66700 (660162634363,660162641006) := by
  have hc : twinRoundedRun 66600 100 (660162635406,660162642042) = (660162634363,660162641006) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 66600 100 (660162635406,660162642042) bracket66600

set_option maxRecDepth 4000 in
private theorem bracket66800 : TwinProductBracket 1000000000000 66800 (660162632875,660162639528) := by
  have hc : twinRoundedRun 66700 100 (660162634363,660162641006) = (660162632875,660162639528) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 66700 100 (660162634363,660162641006) bracket66700

set_option maxRecDepth 4000 in
private theorem bracket66900 : TwinProductBracket 1000000000000 66900 (660162631543,660162638205) := by
  have hc : twinRoundedRun 66800 100 (660162632875,660162639528) = (660162631543,660162638205) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 66800 100 (660162632875,660162639528) bracket66800

set_option maxRecDepth 4000 in
private theorem bracket67000 : TwinProductBracket 1000000000000 67000 (660162630211,660162636882) := by
  have hc : twinRoundedRun 66900 100 (660162631543,660162638205) = (660162630211,660162636882) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 66900 100 (660162631543,660162638205) bracket66900

set_option maxRecDepth 4000 in
private theorem bracket67100 : TwinProductBracket 1000000000000 67100 (660162628887,660162635567) := by
  have hc : twinRoundedRun 67000 100 (660162630211,660162636882) = (660162628887,660162635567) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 67000 100 (660162630211,660162636882) bracket67000

set_option maxRecDepth 4000 in
private theorem bracket67200 : TwinProductBracket 1000000000000 67200 (660162627270,660162633961) := by
  have hc : twinRoundedRun 67100 100 (660162628887,660162635567) = (660162627270,660162633961) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 67100 100 (660162628887,660162635567) bracket67100

set_option maxRecDepth 4000 in
private theorem bracket67300 : TwinProductBracket 1000000000000 67300 (660162625805,660162632506) := by
  have hc : twinRoundedRun 67200 100 (660162627270,660162633961) = (660162625805,660162632506) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 67200 100 (660162627270,660162633961) bracket67200

set_option maxRecDepth 4000 in
private theorem bracket67400 : TwinProductBracket 1000000000000 67400 (660162624783,660162631491) := by
  have hc : twinRoundedRun 67300 100 (660162625805,660162632506) = (660162624783,660162631491) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 67300 100 (660162625805,660162632506) bracket67300

set_option maxRecDepth 4000 in
private theorem bracket67500 : TwinProductBracket 1000000000000 67500 (660162622890,660162629611) := by
  have hc : twinRoundedRun 67400 100 (660162624783,660162631491) = (660162622890,660162629611) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 67400 100 (660162624783,660162631491) bracket67400

set_option maxRecDepth 4000 in
private theorem bracket67600 : TwinProductBracket 1000000000000 67600 (660162621440,660162628171) := by
  have hc : twinRoundedRun 67500 100 (660162622890,660162629611) = (660162621440,660162628171) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 67500 100 (660162622890,660162629611) bracket67500

set_option maxRecDepth 4000 in
private theorem bracket67700 : TwinProductBracket 1000000000000 67700 (660162620425,660162627163) := by
  have hc : twinRoundedRun 67600 100 (660162621440,660162628171) = (660162620425,660162627163) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 67600 100 (660162621440,660162628171) bracket67600

set_option maxRecDepth 4000 in
private theorem bracket67800 : TwinProductBracket 1000000000000 67800 (660162618840,660162625589) := by
  have hc : twinRoundedRun 67700 100 (660162620425,660162627163) = (660162618840,660162625589) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 67700 100 (660162620425,660162627163) bracket67700

set_option maxRecDepth 4000 in
private theorem bracket67900 : TwinProductBracket 1000000000000 67900 (660162617544,660162624302) := by
  have hc : twinRoundedRun 67800 100 (660162618840,660162625589) = (660162617544,660162624302) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 67800 100 (660162618840,660162625589) bracket67800

set_option maxRecDepth 4000 in
private theorem bracket68000 : TwinProductBracket 1000000000000 68000 (660162615822,660162622592) := by
  have hc : twinRoundedRun 67900 100 (660162617544,660162624302) = (660162615822,660162622592) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 67900 100 (660162617544,660162624302) bracket67900

set_option maxRecDepth 4000 in
private theorem bracket68100 : TwinProductBracket 1000000000000 68100 (660162614821,660162621598) := by
  have hc : twinRoundedRun 68000 100 (660162615822,660162622592) = (660162614821,660162621598) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 68000 100 (660162615822,660162622592) bracket68000

set_option maxRecDepth 4000 in
private theorem bracket68200 : TwinProductBracket 1000000000000 68200 (660162613963,660162620746) := by
  have hc : twinRoundedRun 68100 100 (660162614821,660162621598) = (660162613963,660162620746) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 68100 100 (660162614821,660162621598) bracket68100

set_option maxRecDepth 4000 in
private theorem bracket68300 : TwinProductBracket 1000000000000 68300 (660162612685,660162619477) := by
  have hc : twinRoundedRun 68200 100 (660162613963,660162620746) = (660162612685,660162619477) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 68200 100 (660162613963,660162620746) bracket68200

set_option maxRecDepth 4000 in
private theorem bracket68400 : TwinProductBracket 1000000000000 68400 (660162611833,660162618631) := by
  have hc : twinRoundedRun 68300 100 (660162612685,660162619477) = (660162611833,660162618631) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 68300 100 (660162612685,660162619477) bracket68300

set_option maxRecDepth 4000 in
private theorem bracket68500 : TwinProductBracket 1000000000000 68500 (660162610564,660162617371) := by
  have hc : twinRoundedRun 68400 100 (660162611833,660162618631) = (660162610564,660162617371) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 68400 100 (660162611833,660162618631) bracket68400

set_option maxRecDepth 4000 in
private theorem bracket68600 : TwinProductBracket 1000000000000 68600 (660162609295,660162616111) := by
  have hc : twinRoundedRun 68500 100 (660162610564,660162617371) = (660162609295,660162616111) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 68500 100 (660162610564,660162617371) bracket68500

set_option maxRecDepth 4000 in
private theorem bracket68700 : TwinProductBracket 1000000000000 68700 (660162608170,660162614994) := by
  have hc : twinRoundedRun 68600 100 (660162609295,660162616111) = (660162608170,660162614994) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 68600 100 (660162609295,660162616111) bracket68600

set_option maxRecDepth 4000 in
private theorem bracket68800 : TwinProductBracket 1000000000000 68800 (660162606770,660162613604) := by
  have hc : twinRoundedRun 68700 100 (660162608170,660162614994) = (660162606770,660162613604) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 68700 100 (660162608170,660162614994) bracket68700

set_option maxRecDepth 4000 in
private theorem bracket68900 : TwinProductBracket 1000000000000 68900 (660162605510,660162612353) := by
  have hc : twinRoundedRun 68800 100 (660162606770,660162613604) = (660162605510,660162612353) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 68800 100 (660162606770,660162613604) bracket68800

set_option maxRecDepth 4000 in
private theorem bracket69000 : TwinProductBracket 1000000000000 69000 (660162604535,660162611385) := by
  have hc : twinRoundedRun 68900 100 (660162605510,660162612353) = (660162604535,660162611385) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 68900 100 (660162605510,660162612353) bracket68900

set_option maxRecDepth 4000 in
private theorem bracket69100 : TwinProductBracket 1000000000000 69100 (660162603423,660162610281) := by
  have hc : twinRoundedRun 69000 100 (660162604535,660162611385) = (660162603423,660162610281) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 69000 100 (660162604535,660162611385) bracket69000

set_option maxRecDepth 4000 in
private theorem bracket69200 : TwinProductBracket 1000000000000 69200 (660162602036,660162608904) := by
  have hc : twinRoundedRun 69100 100 (660162603423,660162610281) = (660162602036,660162608904) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 69100 100 (660162603423,660162610281) bracket69100

set_option maxRecDepth 4000 in
private theorem bracket69300 : TwinProductBracket 1000000000000 69300 (660162600932,660162607808) := by
  have hc : twinRoundedRun 69200 100 (660162602036,660162608904) = (660162600932,660162607808) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 69200 100 (660162602036,660162608904) bracket69200

set_option maxRecDepth 4000 in
private theorem bracket69400 : TwinProductBracket 1000000000000 69400 (660162599828,660162606712) := by
  have hc : twinRoundedRun 69300 100 (660162600932,660162607808) = (660162599828,660162606712) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 69300 100 (660162600932,660162607808) bracket69300

set_option maxRecDepth 4000 in
private theorem bracket69500 : TwinProductBracket 1000000000000 69500 (660162597908,660162604806) := by
  have hc : twinRoundedRun 69400 100 (660162599828,660162606712) = (660162597908,660162604806) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 69400 100 (660162599828,660162606712) bracket69400

set_option maxRecDepth 4000 in
private theorem bracket69600 : TwinProductBracket 1000000000000 69600 (660162597497,660162604398) := by
  have hc : twinRoundedRun 69500 100 (660162597908,660162604806) = (660162597497,660162604398) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 69500 100 (660162597908,660162604806) bracket69500

set_option maxRecDepth 4000 in
private theorem bracket69700 : TwinProductBracket 1000000000000 69700 (660162596678,660162603585) := by
  have hc : twinRoundedRun 69600 100 (660162597497,660162604398) = (660162596678,660162603585) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 69600 100 (660162597497,660162604398) bracket69600

set_option maxRecDepth 4000 in
private theorem bracket69800 : TwinProductBracket 1000000000000 69800 (660162595726,660162602640) := by
  have hc : twinRoundedRun 69700 100 (660162596678,660162603585) = (660162595726,660162602640) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 69700 100 (660162596678,660162603585) bracket69700

set_option maxRecDepth 4000 in
private theorem bracket69900 : TwinProductBracket 1000000000000 69900 (660162594366,660162601290) := by
  have hc : twinRoundedRun 69800 100 (660162595726,660162602640) = (660162594366,660162601290) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 69800 100 (660162595726,660162602640) bracket69800

set_option maxRecDepth 4000 in
private theorem bracket70000 : TwinProductBracket 1000000000000 70000 (660162593419,660162600350) := by
  have hc : twinRoundedRun 69900 100 (660162594366,660162601290) = (660162593419,660162600350) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 69900 100 (660162594366,660162601290) bracket69900

set_option maxRecDepth 4000 in
private theorem bracket70100 : TwinProductBracket 1000000000000 70100 (660162592069,660162599010) := by
  have hc : twinRoundedRun 70000 100 (660162593419,660162600350) = (660162592069,660162599010) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 70000 100 (660162593419,660162600350) bracket70000

set_option maxRecDepth 4000 in
private theorem bracket70200 : TwinProductBracket 1000000000000 70200 (660162590450,660162597403) := by
  have hc : twinRoundedRun 70100 100 (660162592069,660162599010) = (660162590450,660162597403) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 70100 100 (660162592069,660162599010) bracket70100

set_option maxRecDepth 4000 in
private theorem bracket70300 : TwinProductBracket 1000000000000 70300 (660162589110,660162596073) := by
  have hc : twinRoundedRun 70200 100 (660162590450,660162597403) = (660162589110,660162596073) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 70200 100 (660162590450,660162597403) bracket70200

set_option maxRecDepth 4000 in
private theorem bracket70400 : TwinProductBracket 1000000000000 70400 (660162587904,660162594876) := by
  have hc : twinRoundedRun 70300 100 (660162589110,660162596073) = (660162587904,660162594876) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 70300 100 (660162589110,660162596073) bracket70300

set_option maxRecDepth 4000 in
private theorem bracket70500 : TwinProductBracket 1000000000000 70500 (660162586703,660162593684) := by
  have hc : twinRoundedRun 70400 100 (660162587904,660162594876) = (660162586703,660162593684) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 70400 100 (660162587904,660162594876) bracket70400

set_option maxRecDepth 4000 in
private theorem bracket70600 : TwinProductBracket 1000000000000 70600 (660162585506,660162592496) := by
  have hc : twinRoundedRun 70500 100 (660162586703,660162593684) = (660162585506,660162592496) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 70500 100 (660162586703,660162593684) bracket70500

set_option maxRecDepth 4000 in
private theorem bracket70700 : TwinProductBracket 1000000000000 70700 (660162584309,660162591308) := by
  have hc : twinRoundedRun 70600 100 (660162585506,660162592496) = (660162584309,660162591308) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 70600 100 (660162585506,660162592496) bracket70600

set_option maxRecDepth 4000 in
private theorem bracket70800 : TwinProductBracket 1000000000000 70800 (660162583383,660162590389) := by
  have hc : twinRoundedRun 70700 100 (660162584309,660162591308) = (660162583383,660162590389) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 70700 100 (660162584309,660162591308) bracket70700

set_option maxRecDepth 4000 in
private theorem bracket70900 : TwinProductBracket 1000000000000 70900 (660162582195,660162589210) := by
  have hc : twinRoundedRun 70800 100 (660162583383,660162590389) = (660162582195,660162589210) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 70800 100 (660162583383,660162590389) bracket70800

set_option maxRecDepth 4000 in
private theorem bracket71000 : TwinProductBracket 1000000000000 71000 (660162580350,660162587379) := by
  have hc : twinRoundedRun 70900 100 (660162582195,660162589210) = (660162580350,660162587379) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 70900 100 (660162582195,660162589210) bracket70900

set_option maxRecDepth 4000 in
private theorem bracket71100 : TwinProductBracket 1000000000000 71100 (660162579433,660162586469) := by
  have hc : twinRoundedRun 71000 100 (660162580350,660162587379) = (660162579433,660162586469) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 71000 100 (660162580350,660162587379) bracket71000

set_option maxRecDepth 4000 in
private theorem bracket71200 : TwinProductBracket 1000000000000 71200 (660162578254,660162585299) := by
  have hc : twinRoundedRun 71100 100 (660162579433,660162586469) = (660162578254,660162585299) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 71100 100 (660162579433,660162586469) bracket71100

set_option maxRecDepth 4000 in
private theorem bracket71300 : TwinProductBracket 1000000000000 71300 (660162577078,660162584132) := by
  have hc : twinRoundedRun 71200 100 (660162578254,660162585299) = (660162577078,660162584132) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 71200 100 (660162578254,660162585299) bracket71200

set_option maxRecDepth 4000 in
private theorem bracket71400 : TwinProductBracket 1000000000000 71400 (660162575388,660162582455) := by
  have hc : twinRoundedRun 71300 100 (660162577078,660162584132) = (660162575388,660162582455) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 71300 100 (660162577078,660162584132) bracket71300

set_option maxRecDepth 4000 in
private theorem bracket71500 : TwinProductBracket 1000000000000 71500 (660162573958,660162581036) := by
  have hc : twinRoundedRun 71400 100 (660162575388,660162582455) = (660162573958,660162581036) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 71400 100 (660162575388,660162582455) bracket71400

set_option maxRecDepth 4000 in
private theorem bracket71600 : TwinProductBracket 1000000000000 71600 (660162572794,660162579881) := by
  have hc : twinRoundedRun 71500 100 (660162573958,660162581036) = (660162572794,660162579881) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 71500 100 (660162573958,660162581036) bracket71500

set_option maxRecDepth 4000 in
private theorem bracket71700 : TwinProductBracket 1000000000000 71700 (660162572020,660162579113) := by
  have hc : twinRoundedRun 71600 100 (660162572794,660162579881) = (660162572020,660162579113) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 71600 100 (660162572794,660162579881) bracket71600

set_option maxRecDepth 4000 in
private theorem bracket71800 : TwinProductBracket 1000000000000 71800 (660162570988,660162578089) := by
  have hc : twinRoundedRun 71700 100 (660162572020,660162579113) = (660162570988,660162578089) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 71700 100 (660162572020,660162579113) bracket71700

set_option maxRecDepth 4000 in
private theorem bracket71900 : TwinProductBracket 1000000000000 71900 (660162569450,660162576563) := by
  have hc : twinRoundedRun 71800 100 (660162570988,660162578089) = (660162569450,660162576563) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 71800 100 (660162570988,660162578089) bracket71800

set_option maxRecDepth 4000 in
private theorem bracket72000 : TwinProductBracket 1000000000000 72000 (660162568042,660162575166) := by
  have hc : twinRoundedRun 71900 100 (660162569450,660162576563) = (660162568042,660162575166) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 71900 100 (660162569450,660162576563) bracket71900

set_option maxRecDepth 4000 in
private theorem bracket72100 : TwinProductBracket 1000000000000 72100 (660162566890,660162574023) := by
  have hc : twinRoundedRun 72000 100 (660162568042,660162575166) = (660162566890,660162574023) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 72000 100 (660162568042,660162575166) bracket72000

set_option maxRecDepth 4000 in
private theorem bracket72200 : TwinProductBracket 1000000000000 72200 (660162565874,660162573015) := by
  have hc : twinRoundedRun 72100 100 (660162566890,660162574023) = (660162565874,660162573015) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 72100 100 (660162566890,660162574023) bracket72100

set_option maxRecDepth 4000 in
private theorem bracket72300 : TwinProductBracket 1000000000000 72300 (660162564477,660162571629) := by
  have hc : twinRoundedRun 72200 100 (660162565874,660162573015) = (660162564477,660162571629) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 72200 100 (660162565874,660162573015) bracket72200

set_option maxRecDepth 4000 in
private theorem bracket72400 : TwinProductBracket 1000000000000 72400 (660162563461,660162570621) := by
  have hc : twinRoundedRun 72300 100 (660162564477,660162571629) = (660162563461,660162570621) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 72300 100 (660162564477,660162571629) bracket72300

set_option maxRecDepth 4000 in
private theorem bracket72500 : TwinProductBracket 1000000000000 72500 (660162562453,660162569621) := by
  have hc : twinRoundedRun 72400 100 (660162563461,660162570621) = (660162562453,660162569621) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 72400 100 (660162563461,660162570621) bracket72400

set_option maxRecDepth 4000 in
private theorem bracket72600 : TwinProductBracket 1000000000000 72600 (660162561697,660162568871) := by
  have hc : twinRoundedRun 72500 100 (660162562453,660162569621) = (660162561697,660162568871) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 72500 100 (660162562453,660162569621) bracket72500

set_option maxRecDepth 4000 in
private theorem bracket72700 : TwinProductBracket 1000000000000 72700 (660162560313,660162567498) := by
  have hc : twinRoundedRun 72600 100 (660162561697,660162568871) = (660162560313,660162567498) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 72600 100 (660162561697,660162568871) bracket72600

set_option maxRecDepth 4000 in
private theorem bracket72800 : TwinProductBracket 1000000000000 72800 (660162559188,660162566382) := by
  have hc : twinRoundedRun 72700 100 (660162560313,660162567498) = (660162559188,660162566382) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 72700 100 (660162560313,660162567498) bracket72700

set_option maxRecDepth 4000 in
private theorem bracket72900 : TwinProductBracket 1000000000000 72900 (660162558188,660162565390) := by
  have hc : twinRoundedRun 72800 100 (660162559188,660162566382) = (660162558188,660162565390) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 72800 100 (660162559188,660162566382) bracket72800

set_option maxRecDepth 4000 in
private theorem bracket73000 : TwinProductBracket 1000000000000 73000 (660162556691,660162563905) := by
  have hc : twinRoundedRun 72900 100 (660162558188,660162565390) = (660162556691,660162563905) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 72900 100 (660162558188,660162565390) bracket72900

set_option maxRecDepth 4000 in
private theorem bracket73100 : TwinProductBracket 1000000000000 73100 (660162555451,660162562675) := by
  have hc : twinRoundedRun 73000 100 (660162556691,660162563905) = (660162555451,660162562675) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 73000 100 (660162556691,660162563905) bracket73000

set_option maxRecDepth 4000 in
private theorem bracket73200 : TwinProductBracket 1000000000000 73200 (660162554707,660162561937) := by
  have hc : twinRoundedRun 73100 100 (660162555451,660162562675) = (660162554707,660162561937) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 73100 100 (660162555451,660162562675) bracket73100

set_option maxRecDepth 4000 in
private theorem bracket73300 : TwinProductBracket 1000000000000 73300 (660162554089,660162561324) := by
  have hc : twinRoundedRun 73200 100 (660162554707,660162561937) = (660162554089,660162561324) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 73200 100 (660162554707,660162561937) bracket73200

set_option maxRecDepth 4000 in
private theorem bracket73400 : TwinProductBracket 1000000000000 73400 (660162552859,660162560104) := by
  have hc : twinRoundedRun 73300 100 (660162554089,660162561324) = (660162552859,660162560104) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 73300 100 (660162554089,660162561324) bracket73300

set_option maxRecDepth 4000 in
private theorem bracket73500 : TwinProductBracket 1000000000000 73500 (660162551875,660162559128) := by
  have hc : twinRoundedRun 73400 100 (660162552859,660162560104) = (660162551875,660162559128) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 73400 100 (660162552859,660162560104) bracket73400

set_option maxRecDepth 4000 in
private theorem bracket73600 : TwinProductBracket 1000000000000 73600 (660162550649,660162557912) := by
  have hc : twinRoundedRun 73500 100 (660162551875,660162559128) = (660162550649,660162557912) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 73500 100 (660162551875,660162559128) bracket73500

set_option maxRecDepth 4000 in
private theorem bracket73700 : TwinProductBracket 1000000000000 73700 (660162549307,660162556581) := by
  have hc : twinRoundedRun 73600 100 (660162550649,660162557912) = (660162549307,660162556581) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 73600 100 (660162550649,660162557912) bracket73600

set_option maxRecDepth 4000 in
private theorem bracket73800 : TwinProductBracket 1000000000000 73800 (660162548453,660162555734) := by
  have hc : twinRoundedRun 73700 100 (660162549307,660162556581) = (660162548453,660162555734) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 73700 100 (660162549307,660162556581) bracket73700

set_option maxRecDepth 4000 in
private theorem bracket73900 : TwinProductBracket 1000000000000 73900 (660162547359,660162554649) := by
  have hc : twinRoundedRun 73800 100 (660162548453,660162555734) = (660162547359,660162554649) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 73800 100 (660162548453,660162555734) bracket73800

set_option maxRecDepth 4000 in
private theorem bracket74000 : TwinProductBracket 1000000000000 74000 (660162546512,660162553809) := by
  have hc : twinRoundedRun 73900 100 (660162547359,660162554649) = (660162546512,660162553809) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 73900 100 (660162547359,660162554649) bracket73900

set_option maxRecDepth 4000 in
private theorem bracket74100 : TwinProductBracket 1000000000000 74100 (660162545423,660162552729) := by
  have hc : twinRoundedRun 74000 100 (660162546512,660162553809) = (660162545423,660162552729) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 74000 100 (660162546512,660162553809) bracket74000

set_option maxRecDepth 4000 in
private theorem bracket74200 : TwinProductBracket 1000000000000 74200 (660162544216,660162551532) := by
  have hc : twinRoundedRun 74100 100 (660162545423,660162552729) = (660162544216,660162551532) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 74100 100 (660162545423,660162552729) bracket74100

set_option maxRecDepth 4000 in
private theorem bracket74300 : TwinProductBracket 1000000000000 74300 (660162543016,660162550342) := by
  have hc : twinRoundedRun 74200 100 (660162544216,660162551532) = (660162543016,660162550342) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 74200 100 (660162544216,660162551532) bracket74200

set_option maxRecDepth 4000 in
private theorem bracket74400 : TwinProductBracket 1000000000000 74400 (660162541936,660162549271) := by
  have hc : twinRoundedRun 74300 100 (660162543016,660162550342) = (660162541936,660162549271) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 74300 100 (660162543016,660162550342) bracket74300

set_option maxRecDepth 4000 in
private theorem bracket74500 : TwinProductBracket 1000000000000 74500 (660162540977,660162548320) := by
  have hc : twinRoundedRun 74400 100 (660162541936,660162549271) = (660162540977,660162548320) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 74400 100 (660162541936,660162549271) bracket74400

set_option maxRecDepth 4000 in
private theorem bracket74600 : TwinProductBracket 1000000000000 74600 (660162539668,660162547022) := by
  have hc : twinRoundedRun 74500 100 (660162540977,660162548320) = (660162539668,660162547022) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 74500 100 (660162540977,660162548320) bracket74500

set_option maxRecDepth 4000 in
private theorem bracket74700 : TwinProductBracket 1000000000000 74700 (660162538954,660162546314) := by
  have hc : twinRoundedRun 74600 100 (660162539668,660162547022) = (660162538954,660162546314) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 74600 100 (660162539668,660162547022) bracket74600

set_option maxRecDepth 4000 in
private theorem bracket74800 : TwinProductBracket 1000000000000 74800 (660162537526,660162544898) := by
  have hc : twinRoundedRun 74700 100 (660162538954,660162546314) = (660162537526,660162544898) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 74700 100 (660162538954,660162546314) bracket74700

set_option maxRecDepth 4000 in
private theorem bracket74900 : TwinProductBracket 1000000000000 74900 (660162536228,660162543611) := by
  have hc : twinRoundedRun 74800 100 (660162537526,660162544898) = (660162536228,660162543611) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 74800 100 (660162537526,660162544898) bracket74800

set_option maxRecDepth 4000 in
private theorem bracket75000 : TwinProductBracket 1000000000000 75000 (660162535520,660162542909) := by
  have hc : twinRoundedRun 74900 100 (660162536228,660162543611) = (660162535520,660162542909) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 74900 100 (660162536228,660162543611) bracket74900

set_option maxRecDepth 4000 in
private theorem bracket75100 : TwinProductBracket 1000000000000 75100 (660162534576,660162541973) := by
  have hc : twinRoundedRun 75000 100 (660162535520,660162542909) = (660162534576,660162541973) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 75000 100 (660162535520,660162542909) bracket75000

set_option maxRecDepth 4000 in
private theorem bracket75200 : TwinProductBracket 1000000000000 75200 (660162533639,660162541044) := by
  have hc : twinRoundedRun 75100 100 (660162534576,660162541973) = (660162533639,660162541044) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 75100 100 (660162534576,660162541973) bracket75100

set_option maxRecDepth 4000 in
private theorem bracket75300 : TwinProductBracket 1000000000000 75300 (660162532469,660162539884) := by
  have hc : twinRoundedRun 75200 100 (660162533639,660162541044) = (660162532469,660162539884) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 75200 100 (660162533639,660162541044) bracket75200

set_option maxRecDepth 4000 in
private theorem bracket75400 : TwinProductBracket 1000000000000 75400 (660162531299,660162538724) := by
  have hc : twinRoundedRun 75300 100 (660162532469,660162539884) = (660162531299,660162538724) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 75300 100 (660162532469,660162539884) bracket75300

set_option maxRecDepth 4000 in
private theorem bracket75500 : TwinProductBracket 1000000000000 75500 (660162530598,660162538029) := by
  have hc : twinRoundedRun 75400 100 (660162531299,660162538724) = (660162530598,660162538029) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 75400 100 (660162531299,660162538724) bracket75400

set_option maxRecDepth 4000 in
private theorem bracket75600 : TwinProductBracket 1000000000000 75600 (660162529206,660162536649) := by
  have hc : twinRoundedRun 75500 100 (660162530598,660162538029) = (660162529206,660162536649) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 75500 100 (660162530598,660162538029) bracket75500

set_option maxRecDepth 4000 in
private theorem bracket75700 : TwinProductBracket 1000000000000 75700 (660162528046,660162535499) := by
  have hc : twinRoundedRun 75600 100 (660162529206,660162536649) = (660162528046,660162535499) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 75600 100 (660162529206,660162536649) bracket75600

set_option maxRecDepth 4000 in
private theorem bracket75800 : TwinProductBracket 1000000000000 75800 (660162526659,660162534124) := by
  have hc : twinRoundedRun 75700 100 (660162528046,660162535499) = (660162526659,660162534124) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 75700 100 (660162528046,660162535499) bracket75700

set_option maxRecDepth 4000 in
private theorem bracket75900 : TwinProductBracket 1000000000000 75900 (660162526084,660162533554) := by
  have hc : twinRoundedRun 75800 100 (660162526659,660162534124) = (660162526084,660162533554) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 75800 100 (660162526659,660162534124) bracket75800

set_option maxRecDepth 4000 in
private theorem bracket76000 : TwinProductBracket 1000000000000 76000 (660162524934,660162532414) := by
  have hc : twinRoundedRun 75900 100 (660162526084,660162533554) = (660162524934,660162532414) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 75900 100 (660162526084,660162533554) bracket75900

set_option maxRecDepth 4000 in
private theorem bracket76100 : TwinProductBracket 1000000000000 76100 (660162524015,660162531503) := by
  have hc : twinRoundedRun 76000 100 (660162524934,660162532414) = (660162524015,660162531503) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 76000 100 (660162524934,660162532414) bracket76000

set_option maxRecDepth 4000 in
private theorem bracket76200 : TwinProductBracket 1000000000000 76200 (660162523217,660162530712) := by
  have hc : twinRoundedRun 76100 100 (660162524015,660162531503) = (660162523217,660162530712) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 76100 100 (660162524015,660162531503) bracket76100

set_option maxRecDepth 4000 in
private theorem bracket76300 : TwinProductBracket 1000000000000 76300 (660162522077,660162529582) := by
  have hc : twinRoundedRun 76200 100 (660162523217,660162530712) = (660162522077,660162529582) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 76200 100 (660162523217,660162530712) bracket76200

set_option maxRecDepth 4000 in
private theorem bracket76400 : TwinProductBracket 1000000000000 76400 (660162521279,660162528791) := by
  have hc : twinRoundedRun 76300 100 (660162522077,660162529582) = (660162521279,660162528791) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 76300 100 (660162522077,660162529582) bracket76300

set_option maxRecDepth 4000 in
private theorem bracket76500 : TwinProductBracket 1000000000000 76500 (660162520259,660162527780) := by
  have hc : twinRoundedRun 76400 100 (660162521279,660162528791) = (660162520259,660162527780) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 76400 100 (660162521279,660162528791) bracket76400

set_option maxRecDepth 4000 in
private theorem bracket76600 : TwinProductBracket 1000000000000 76600 (660162519242,660162526772) := by
  have hc : twinRoundedRun 76500 100 (660162520259,660162527780) = (660162519242,660162526772) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 76500 100 (660162520259,660162527780) bracket76500

set_option maxRecDepth 4000 in
private theorem bracket76700 : TwinProductBracket 1000000000000 76700 (660162518225,660162525764) := by
  have hc : twinRoundedRun 76600 100 (660162519242,660162526772) = (660162518225,660162525764) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 76600 100 (660162519242,660162526772) bracket76600

set_option maxRecDepth 4000 in
private theorem bracket76800 : TwinProductBracket 1000000000000 76800 (660162517436,660162524982) := by
  have hc : twinRoundedRun 76700 100 (660162518225,660162525764) = (660162517436,660162524982) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 76700 100 (660162518225,660162525764) bracket76700

set_option maxRecDepth 4000 in
private theorem bracket76900 : TwinProductBracket 1000000000000 76900 (660162516428,660162523983) := by
  have hc : twinRoundedRun 76800 100 (660162517436,660162524982) = (660162516428,660162523983) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 76800 100 (660162517436,660162524982) bracket76800

set_option maxRecDepth 4000 in
private theorem bracket77000 : TwinProductBracket 1000000000000 77000 (660162515532,660162523095) := by
  have hc : twinRoundedRun 76900 100 (660162516428,660162523983) = (660162515532,660162523095) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 76900 100 (660162516428,660162523983) bracket76900

set_option maxRecDepth 4000 in
private theorem bracket77100 : TwinProductBracket 1000000000000 77100 (660162514524,660162522096) := by
  have hc : twinRoundedRun 77000 100 (660162515532,660162523095) = (660162514524,660162522096) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 77000 100 (660162515532,660162523095) bracket77000

set_option maxRecDepth 4000 in
private theorem bracket77200 : TwinProductBracket 1000000000000 77200 (660162513746,660162521325) := by
  have hc : twinRoundedRun 77100 100 (660162514524,660162522096) = (660162513746,660162521325) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 77100 100 (660162514524,660162522096) bracket77100

set_option maxRecDepth 4000 in
private theorem bracket77300 : TwinProductBracket 1000000000000 77300 (660162512414,660162520005) := by
  have hc : twinRoundedRun 77200 100 (660162513746,660162521325) = (660162512414,660162520005) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 77200 100 (660162513746,660162521325) bracket77200

set_option maxRecDepth 4000 in
private theorem bracket77400 : TwinProductBracket 1000000000000 77400 (660162511415,660162519015) := by
  have hc : twinRoundedRun 77300 100 (660162512414,660162520005) = (660162511415,660162519015) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 77300 100 (660162512414,660162520005) bracket77300

set_option maxRecDepth 4000 in
private theorem bracket77500 : TwinProductBracket 1000000000000 77500 (660162510421,660162518030) := by
  have hc : twinRoundedRun 77400 100 (660162511415,660162519015) = (660162510421,660162518030) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 77400 100 (660162511415,660162519015) bracket77400

set_option maxRecDepth 4000 in
private theorem bracket77600 : TwinProductBracket 1000000000000 77600 (660162508991,660162516613) := by
  have hc : twinRoundedRun 77500 100 (660162510421,660162518030) = (660162508991,660162516613) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 77500 100 (660162510421,660162518030) bracket77500

set_option maxRecDepth 4000 in
private theorem bracket77700 : TwinProductBracket 1000000000000 77700 (660162507891,660162515523) := by
  have hc : twinRoundedRun 77600 100 (660162508991,660162516613) = (660162507891,660162515523) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 77600 100 (660162508991,660162516613) bracket77600

set_option maxRecDepth 4000 in
private theorem bracket77800 : TwinProductBracket 1000000000000 77800 (660162506681,660162514324) := by
  have hc : twinRoundedRun 77700 100 (660162507891,660162515523) = (660162506681,660162514324) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 77700 100 (660162507891,660162515523) bracket77700

set_option maxRecDepth 4000 in
private theorem bracket77900 : TwinProductBracket 1000000000000 77900 (660162505807,660162513458) := by
  have hc : twinRoundedRun 77800 100 (660162506681,660162514324) = (660162505807,660162513458) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 77800 100 (660162506681,660162514324) bracket77800

set_option maxRecDepth 4000 in
private theorem bracket78000 : TwinProductBracket 1000000000000 78000 (660162505044,660162512702) := by
  have hc : twinRoundedRun 77900 100 (660162505807,660162513458) = (660162505044,660162512702) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 77900 100 (660162505807,660162513458) bracket77900

set_option maxRecDepth 4000 in
private theorem bracket78100 : TwinProductBracket 1000000000000 78100 (660162504281,660162511946) := by
  have hc : twinRoundedRun 78000 100 (660162505044,660162512702) = (660162504281,660162511946) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 78000 100 (660162505044,660162512702) bracket78000

set_option maxRecDepth 4000 in
private theorem bracket78200 : TwinProductBracket 1000000000000 78200 (660162503084,660162510760) := by
  have hc : twinRoundedRun 78100 100 (660162504281,660162511946) = (660162503084,660162510760) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 78100 100 (660162504281,660162511946) bracket78100

set_option maxRecDepth 4000 in
private theorem bracket78300 : TwinProductBracket 1000000000000 78300 (660162502328,660162510011) := by
  have hc : twinRoundedRun 78200 100 (660162503084,660162510760) = (660162502328,660162510011) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 78200 100 (660162503084,660162510760) bracket78200

set_option maxRecDepth 4000 in
private theorem bracket78400 : TwinProductBracket 1000000000000 78400 (660162501572,660162509262) := by
  have hc : twinRoundedRun 78300 100 (660162502328,660162510011) = (660162501572,660162509262) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 78300 100 (660162502328,660162510011) bracket78300

set_option maxRecDepth 4000 in
private theorem bracket78500 : TwinProductBracket 1000000000000 78500 (660162500708,660162508406) := by
  have hc : twinRoundedRun 78400 100 (660162501572,660162509262) = (660162500708,660162508406) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 78400 100 (660162501572,660162509262) bracket78400

set_option maxRecDepth 4000 in
private theorem bracket78600 : TwinProductBracket 1000000000000 78600 (660162499526,660162507235) := by
  have hc : twinRoundedRun 78500 100 (660162500708,660162508406) = (660162499526,660162507235) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 78500 100 (660162500708,660162508406) bracket78500

set_option maxRecDepth 4000 in
private theorem bracket78700 : TwinProductBracket 1000000000000 78700 (660162498777,660162506493) := by
  have hc : twinRoundedRun 78600 100 (660162499526,660162507235) = (660162498777,660162506493) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 78600 100 (660162499526,660162507235) bracket78600

set_option maxRecDepth 4000 in
private theorem bracket78800 : TwinProductBracket 1000000000000 78800 (660162497814,660162505539) := by
  have hc : twinRoundedRun 78700 100 (660162498777,660162506493) = (660162497814,660162505539) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 78700 100 (660162498777,660162506493) bracket78700

set_option maxRecDepth 4000 in
private theorem bracket78900 : TwinProductBracket 1000000000000 78900 (660162496744,660162504479) := by
  have hc : twinRoundedRun 78800 100 (660162497814,660162505539) = (660162496744,660162504479) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 78800 100 (660162497814,660162505539) bracket78800

set_option maxRecDepth 4000 in
private theorem bracket79000 : TwinProductBracket 1000000000000 79000 (660162496001,660162503743) := by
  have hc : twinRoundedRun 78900 100 (660162496744,660162504479) = (660162496001,660162503743) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 78900 100 (660162496744,660162504479) bracket78900

set_option maxRecDepth 4000 in
private theorem bracket79100 : TwinProductBracket 1000000000000 79100 (660162495471,660162503218) := by
  have hc : twinRoundedRun 79000 100 (660162496001,660162503743) = (660162495471,660162503218) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 79000 100 (660162496001,660162503743) bracket79000

set_option maxRecDepth 4000 in
private theorem bracket79200 : TwinProductBracket 1000000000000 79200 (660162494305,660162502063) := by
  have hc : twinRoundedRun 79100 100 (660162495471,660162503218) = (660162494305,660162502063) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 79100 100 (660162495471,660162503218) bracket79100

set_option maxRecDepth 4000 in
private theorem bracket79300 : TwinProductBracket 1000000000000 79300 (660162493457,660162501223) := by
  have hc : twinRoundedRun 79200 100 (660162494305,660162502063) = (660162493457,660162501223) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 79200 100 (660162494305,660162502063) bracket79200

set_option maxRecDepth 4000 in
private theorem bracket79400 : TwinProductBracket 1000000000000 79400 (660162492197,660162499975) := by
  have hc : twinRoundedRun 79300 100 (660162493457,660162501223) = (660162492197,660162499975) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 79300 100 (660162493457,660162501223) bracket79300

set_option maxRecDepth 4000 in
private theorem bracket79500 : TwinProductBracket 1000000000000 79500 (660162491462,660162499247) := by
  have hc : twinRoundedRun 79400 100 (660162492197,660162499975) = (660162491462,660162499247) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 79400 100 (660162492197,660162499975) bracket79400

set_option maxRecDepth 4000 in
private theorem bracket79600 : TwinProductBracket 1000000000000 79600 (660162490727,660162498519) := by
  have hc : twinRoundedRun 79500 100 (660162491462,660162499247) = (660162490727,660162498519) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 79500 100 (660162491462,660162499247) bracket79500

set_option maxRecDepth 4000 in
private theorem bracket79700 : TwinProductBracket 1000000000000 79700 (660162489262,660162497068) := by
  have hc : twinRoundedRun 79600 100 (660162490727,660162498519) = (660162489262,660162497068) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 79600 100 (660162490727,660162498519) bracket79600

set_option maxRecDepth 4000 in
private theorem bracket79800 : TwinProductBracket 1000000000000 79800 (660162488950,660162496759) := by
  have hc : twinRoundedRun 79700 100 (660162489262,660162497068) = (660162488950,660162496759) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 79700 100 (660162489262,660162497068) bracket79700

set_option maxRecDepth 4000 in
private theorem bracket79900 : TwinProductBracket 1000000000000 79900 (660162487598,660162495420) := by
  have hc : twinRoundedRun 79800 100 (660162488950,660162496759) = (660162487598,660162495420) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 79800 100 (660162488950,660162496759) bracket79800

set_option maxRecDepth 4000 in
private theorem bracket80000 : TwinProductBracket 1000000000000 80000 (660162486454,660162494287) := by
  have hc : twinRoundedRun 79900 100 (660162487598,660162495420) = (660162486454,660162494287) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 79900 100 (660162487598,660162495420) bracket79900

set_option maxRecDepth 4000 in
private theorem bracket80100 : TwinProductBracket 1000000000000 80100 (660162485936,660162493774) := by
  have hc : twinRoundedRun 80000 100 (660162486454,660162494287) = (660162485936,660162493774) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 80000 100 (660162486454,660162494287) bracket80000

set_option maxRecDepth 4000 in
private theorem bracket80200 : TwinProductBracket 1000000000000 80200 (660162484906,660162492754) := by
  have hc : twinRoundedRun 80100 100 (660162485936,660162493774) = (660162484906,660162492754) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 80100 100 (660162485936,660162493774) bracket80100

set_option maxRecDepth 4000 in
private theorem bracket80300 : TwinProductBracket 1000000000000 80300 (660162483773,660162491632) := by
  have hc : twinRoundedRun 80200 100 (660162484906,660162492754) = (660162483773,660162491632) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 80200 100 (660162484906,660162492754) bracket80200

set_option maxRecDepth 4000 in
private theorem bracket80400 : TwinProductBracket 1000000000000 80400 (660162482949,660162490816) := by
  have hc : twinRoundedRun 80300 100 (660162483773,660162491632) = (660162482949,660162490816) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 80300 100 (660162483773,660162491632) bracket80300

set_option maxRecDepth 4000 in
private theorem bracket80500 : TwinProductBracket 1000000000000 80500 (660162482129,660162490004) := by
  have hc : twinRoundedRun 80400 100 (660162482949,660162490816) = (660162482129,660162490004) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 80400 100 (660162482949,660162490816) bracket80400

set_option maxRecDepth 4000 in
private theorem bracket80600 : TwinProductBracket 1000000000000 80600 (660162481517,660162489398) := by
  have hc : twinRoundedRun 80500 100 (660162482129,660162490004) = (660162481517,660162489398) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 80500 100 (660162482129,660162490004) bracket80500

set_option maxRecDepth 4000 in
private theorem bracket80700 : TwinProductBracket 1000000000000 80700 (660162480191,660162488085) := by
  have hc : twinRoundedRun 80600 100 (660162481517,660162489398) = (660162480191,660162488085) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 80600 100 (660162481517,660162489398) bracket80600

set_option maxRecDepth 4000 in
private theorem bracket80800 : TwinProductBracket 1000000000000 80800 (660162479171,660162487075) := by
  have hc : twinRoundedRun 80700 100 (660162480191,660162488085) = (660162479171,660162487075) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 80700 100 (660162480191,660162488085) bracket80700

set_option maxRecDepth 4000 in
private theorem bracket80900 : TwinProductBracket 1000000000000 80900 (660162478358,660162486270) := by
  have hc : twinRoundedRun 80800 100 (660162479171,660162487075) = (660162478358,660162486270) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 80800 100 (660162479171,660162487075) bracket80800

set_option maxRecDepth 4000 in
private theorem bracket81000 : TwinProductBracket 1000000000000 81000 (660162477449,660162485370) := by
  have hc : twinRoundedRun 80900 100 (660162478358,660162486270) = (660162477449,660162485370) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 80900 100 (660162478358,660162486270) bracket80900

set_option maxRecDepth 4000 in
private theorem bracket81100 : TwinProductBracket 1000000000000 81100 (660162476035,660162483970) := by
  have hc : twinRoundedRun 81000 100 (660162477449,660162485370) = (660162476035,660162483970) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 81000 100 (660162477449,660162485370) bracket81000

set_option maxRecDepth 4000 in
private theorem bracket81200 : TwinProductBracket 1000000000000 81200 (660162475126,660162483070) := by
  have hc : twinRoundedRun 81100 100 (660162476035,660162483970) = (660162475126,660162483070) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 81100 100 (660162476035,660162483970) bracket81100

set_option maxRecDepth 4000 in
private theorem bracket81300 : TwinProductBracket 1000000000000 81300 (660162474322,660162482274) := by
  have hc : twinRoundedRun 81200 100 (660162475126,660162483070) = (660162474322,660162482274) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 81200 100 (660162475126,660162483070) bracket81200

set_option maxRecDepth 4000 in
private theorem bracket81400 : TwinProductBracket 1000000000000 81400 (660162473522,660162481482) := by
  have hc : twinRoundedRun 81300 100 (660162474322,660162482274) = (660162473522,660162481482) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 81300 100 (660162474322,660162482274) bracket81300

set_option maxRecDepth 4000 in
private theorem bracket81500 : TwinProductBracket 1000000000000 81500 (660162472922,660162480888) := by
  have hc : twinRoundedRun 81400 100 (660162473522,660162481482) = (660162472922,660162480888) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 81400 100 (660162473522,660162481482) bracket81400

set_option maxRecDepth 4000 in
private theorem bracket81600 : TwinProductBracket 1000000000000 81600 (660162471922,660162479898) := by
  have hc : twinRoundedRun 81500 100 (660162472922,660162480888) = (660162471922,660162479898) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 81500 100 (660162472922,660162480888) bracket81500

set_option maxRecDepth 4000 in
private theorem bracket81700 : TwinProductBracket 1000000000000 81700 (660162470926,660162478912) := by
  have hc : twinRoundedRun 81600 100 (660162471922,660162479898) = (660162470926,660162478912) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 81600 100 (660162471922,660162479898) bracket81600

set_option maxRecDepth 4000 in
private theorem bracket81800 : TwinProductBracket 1000000000000 81800 (660162469936,660162477932) := by
  have hc : twinRoundedRun 81700 100 (660162470926,660162478912) = (660162469936,660162477932) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 81700 100 (660162470926,660162478912) bracket81700

set_option maxRecDepth 4000 in
private theorem bracket81900 : TwinProductBracket 1000000000000 81900 (660162469243,660162477246) := by
  have hc : twinRoundedRun 81800 100 (660162469936,660162477932) = (660162469243,660162477246) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 81800 100 (660162469936,660162477932) bracket81800

set_option maxRecDepth 4000 in
private theorem bracket82000 : TwinProductBracket 1000000000000 82000 (660162468253,660162476266) := by
  have hc : twinRoundedRun 81900 100 (660162469243,660162477246) = (660162468253,660162476266) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 81900 100 (660162469243,660162477246) bracket81900

set_option maxRecDepth 4000 in
private theorem bracket82100 : TwinProductBracket 1000000000000 82100 (660162467164,660162475188) := by
  have hc : twinRoundedRun 82000 100 (660162468253,660162476266) = (660162467164,660162475188) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 82000 100 (660162468253,660162476266) bracket82000

set_option maxRecDepth 4000 in
private theorem bracket82200 : TwinProductBracket 1000000000000 82200 (660162466282,660162474315) := by
  have hc : twinRoundedRun 82100 100 (660162467164,660162475188) = (660162466282,660162474315) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 82100 100 (660162467164,660162475188) bracket82100

set_option maxRecDepth 4000 in
private theorem bracket82300 : TwinProductBracket 1000000000000 82300 (660162465302,660162473345) := by
  have hc : twinRoundedRun 82200 100 (660162466282,660162474315) = (660162465302,660162473345) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 82200 100 (660162466282,660162474315) bracket82200

set_option maxRecDepth 4000 in
private theorem bracket82400 : TwinProductBracket 1000000000000 82400 (660162464420,660162472472) := by
  have hc : twinRoundedRun 82300 100 (660162465302,660162473345) = (660162464420,660162472472) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 82300 100 (660162465302,660162473345) bracket82300

set_option maxRecDepth 4000 in
private theorem bracket82500 : TwinProductBracket 1000000000000 82500 (660162463539,660162471600) := by
  have hc : twinRoundedRun 82400 100 (660162464420,660162472472) = (660162463539,660162471600) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 82400 100 (660162464420,660162472472) bracket82400

set_option maxRecDepth 4000 in
private theorem bracket82600 : TwinProductBracket 1000000000000 82600 (660162462666,660162470736) := by
  have hc : twinRoundedRun 82500 100 (660162463539,660162471600) = (660162462666,660162470736) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 82500 100 (660162463539,660162471600) bracket82500

set_option maxRecDepth 4000 in
private theorem bracket82700 : TwinProductBracket 1000000000000 82700 (660162461890,660162469968) := by
  have hc : twinRoundedRun 82600 100 (660162462666,660162470736) = (660162461890,660162469968) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 82600 100 (660162462666,660162470736) bracket82600

set_option maxRecDepth 4000 in
private theorem bracket82800 : TwinProductBracket 1000000000000 82800 (660162460823,660162468912) := by
  have hc : twinRoundedRun 82700 100 (660162461890,660162469968) = (660162460823,660162468912) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 82700 100 (660162461890,660162469968) bracket82700

set_option maxRecDepth 4000 in
private theorem bracket82900 : TwinProductBracket 1000000000000 82900 (660162460144,660162468240) := by
  have hc : twinRoundedRun 82800 100 (660162460823,660162468912) = (660162460144,660162468240) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 82800 100 (660162460823,660162468912) bracket82800

set_option maxRecDepth 4000 in
private theorem bracket83000 : TwinProductBracket 1000000000000 83000 (660162459566,660162467668) := by
  have hc : twinRoundedRun 82900 100 (660162460144,660162468240) = (660162459566,660162467668) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 82900 100 (660162460144,660162468240) bracket82900

set_option maxRecDepth 4000 in
private theorem bracket83100 : TwinProductBracket 1000000000000 83100 (660162458606,660162466718) := by
  have hc : twinRoundedRun 83000 100 (660162459566,660162467668) = (660162458606,660162466718) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 83000 100 (660162459566,660162467668) bracket83000

set_option maxRecDepth 4000 in
private theorem bracket83200 : TwinProductBracket 1000000000000 83200 (660162458222,660162466338) := by
  have hc : twinRoundedRun 83100 100 (660162458606,660162466718) = (660162458222,660162466338) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 83100 100 (660162458606,660162466718) bracket83100

set_option maxRecDepth 4000 in
private theorem bracket83300 : TwinProductBracket 1000000000000 83300 (660162456974,660162465103) := by
  have hc : twinRoundedRun 83200 100 (660162458222,660162466338) = (660162456974,660162465103) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 83200 100 (660162458222,660162466338) bracket83200

set_option maxRecDepth 4000 in
private theorem bracket83400 : TwinProductBracket 1000000000000 83400 (660162456305,660162464441) := by
  have hc : twinRoundedRun 83300 100 (660162456974,660162465103) = (660162456305,660162464441) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 83300 100 (660162456974,660162465103) bracket83300

set_option maxRecDepth 4000 in
private theorem bracket83500 : TwinProductBracket 1000000000000 83500 (660162455165,660162463313) := by
  have hc : twinRoundedRun 83400 100 (660162456305,660162464441) = (660162455165,660162463313) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 83400 100 (660162456305,660162464441) bracket83400

set_option maxRecDepth 4000 in
private theorem bracket83600 : TwinProductBracket 1000000000000 83600 (660162454500,660162462655) := by
  have hc : twinRoundedRun 83500 100 (660162455165,660162463313) = (660162454500,660162462655) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 83500 100 (660162455165,660162463313) bracket83500

set_option maxRecDepth 4000 in
private theorem bracket83700 : TwinProductBracket 1000000000000 83700 (660162453740,660162461903) := by
  have hc : twinRoundedRun 83600 100 (660162454500,660162462655) = (660162453740,660162461903) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 83600 100 (660162454500,660162462655) bracket83600

set_option maxRecDepth 4000 in
private theorem bracket83800 : TwinProductBracket 1000000000000 83800 (660162452980,660162461151) := by
  have hc : twinRoundedRun 83700 100 (660162453740,660162461903) = (660162452980,660162461151) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 83700 100 (660162453740,660162461903) bracket83700

set_option maxRecDepth 4000 in
private theorem bracket83900 : TwinProductBracket 1000000000000 83900 (660162452322,660162460500) := by
  have hc : twinRoundedRun 83800 100 (660162452980,660162461151) = (660162452322,660162460500) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 83800 100 (660162452980,660162461151) bracket83800

set_option maxRecDepth 4000 in
private theorem bracket84000 : TwinProductBracket 1000000000000 84000 (660162451570,660162459756) := by
  have hc : twinRoundedRun 83900 100 (660162452322,660162460500) = (660162451570,660162459756) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 83900 100 (660162452322,660162460500) bracket83900

set_option maxRecDepth 4000 in
private theorem bracket84100 : TwinProductBracket 1000000000000 84100 (660162450818,660162459012) := by
  have hc : twinRoundedRun 84000 100 (660162451570,660162459756) = (660162450818,660162459012) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 84000 100 (660162451570,660162459756) bracket84000

set_option maxRecDepth 4000 in
private theorem bracket84200 : TwinProductBracket 1000000000000 84200 (660162449878,660162458082) := by
  have hc : twinRoundedRun 84100 100 (660162450818,660162459012) = (660162449878,660162458082) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 84100 100 (660162450818,660162459012) bracket84100

set_option maxRecDepth 4000 in
private theorem bracket84300 : TwinProductBracket 1000000000000 84300 (660162449128,660162457340) := by
  have hc : twinRoundedRun 84200 100 (660162449878,660162458082) = (660162449128,660162457340) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 84200 100 (660162449878,660162458082) bracket84200

set_option maxRecDepth 4000 in
private theorem bracket84400 : TwinProductBracket 1000000000000 84400 (660162448291,660162456512) := by
  have hc : twinRoundedRun 84300 100 (660162449128,660162457340) = (660162448291,660162456512) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 84300 100 (660162449128,660162457340) bracket84300

set_option maxRecDepth 4000 in
private theorem bracket84500 : TwinProductBracket 1000000000000 84500 (660162447175,660162455408) := by
  have hc : twinRoundedRun 84400 100 (660162448291,660162456512) = (660162447175,660162455408) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 84400 100 (660162448291,660162456512) bracket84400

set_option maxRecDepth 4000 in
private theorem bracket84600 : TwinProductBracket 1000000000000 84600 (660162446431,660162454672) := by
  have hc : twinRoundedRun 84500 100 (660162447175,660162455408) = (660162446431,660162454672) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 84500 100 (660162447175,660162455408) bracket84500

set_option maxRecDepth 4000 in
private theorem bracket84700 : TwinProductBracket 1000000000000 84700 (660162445687,660162453936) := by
  have hc : twinRoundedRun 84600 100 (660162446431,660162454672) = (660162445687,660162453936) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 84600 100 (660162446431,660162454672) bracket84600

set_option maxRecDepth 4000 in
private theorem bracket84800 : TwinProductBracket 1000000000000 84800 (660162444858,660162453116) := by
  have hc : twinRoundedRun 84700 100 (660162445687,660162453936) = (660162444858,660162453116) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 84700 100 (660162445687,660162453936) bracket84700

set_option maxRecDepth 4000 in
private theorem bracket84900 : TwinProductBracket 1000000000000 84900 (660162444214,660162452479) := by
  have hc : twinRoundedRun 84800 100 (660162444858,660162453116) = (660162444214,660162452479) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 84800 100 (660162444858,660162453116) bracket84800

set_option maxRecDepth 4000 in
private theorem bracket85000 : TwinProductBracket 1000000000000 85000 (660162443478,660162451751) := by
  have hc : twinRoundedRun 84900 100 (660162444214,660162452479) = (660162443478,660162451751) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 84900 100 (660162444214,660162452479) bracket84900

set_option maxRecDepth 4000 in
private theorem bracket85100 : TwinProductBracket 1000000000000 85100 (660162442558,660162450841) := by
  have hc : twinRoundedRun 85000 100 (660162443478,660162451751) = (660162442558,660162450841) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 85000 100 (660162443478,660162451751) bracket85000

set_option maxRecDepth 4000 in
private theorem bracket85200 : TwinProductBracket 1000000000000 85200 (660162441824,660162450115) := by
  have hc : twinRoundedRun 85100 100 (660162442558,660162450841) = (660162441824,660162450115) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 85100 100 (660162442558,660162450841) bracket85100

set_option maxRecDepth 4000 in
private theorem bracket85300 : TwinProductBracket 1000000000000 85300 (660162441005,660162449305) := by
  have hc : twinRoundedRun 85200 100 (660162441824,660162450115) = (660162441005,660162449305) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 85200 100 (660162441824,660162450115) bracket85200

set_option maxRecDepth 4000 in
private theorem bracket85400 : TwinProductBracket 1000000000000 85400 (660162440277,660162448585) := by
  have hc : twinRoundedRun 85300 100 (660162441005,660162449305) = (660162440277,660162448585) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 85300 100 (660162441005,660162449305) bracket85300

set_option maxRecDepth 4000 in
private theorem bracket85500 : TwinProductBracket 1000000000000 85500 (660162439458,660162447775) := by
  have hc : twinRoundedRun 85400 100 (660162440277,660162448585) = (660162439458,660162447775) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 85400 100 (660162440277,660162448585) bracket85400

set_option maxRecDepth 4000 in
private theorem bracket85600 : TwinProductBracket 1000000000000 85600 (660162438730,660162447055) := by
  have hc : twinRoundedRun 85500 100 (660162439458,660162447775) = (660162438730,660162447055) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 85500 100 (660162439458,660162447775) bracket85500

set_option maxRecDepth 4000 in
private theorem bracket85700 : TwinProductBracket 1000000000000 85700 (660162437733,660162446069) := by
  have hc : twinRoundedRun 85600 100 (660162438730,660162447055) = (660162437733,660162446069) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 85600 100 (660162438730,660162447055) bracket85600

set_option maxRecDepth 4000 in
private theorem bracket85800 : TwinProductBracket 1000000000000 85800 (660162437103,660162445446) := by
  have hc : twinRoundedRun 85700 100 (660162437733,660162446069) = (660162437103,660162445446) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 85700 100 (660162437733,660162446069) bracket85700

set_option maxRecDepth 4000 in
private theorem bracket85900 : TwinProductBracket 1000000000000 85900 (660162436293,660162444645) := by
  have hc : twinRoundedRun 85800 100 (660162437103,660162445446) = (660162436293,660162444645) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 85800 100 (660162437103,660162445446) bracket85800

set_option maxRecDepth 4000 in
private theorem bracket86000 : TwinProductBracket 1000000000000 86000 (660162435753,660162444111) := by
  have hc : twinRoundedRun 85900 100 (660162436293,660162444645) = (660162435753,660162444111) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 85900 100 (660162436293,660162444645) bracket85900

set_option maxRecDepth 4000 in
private theorem bracket86100 : TwinProductBracket 1000000000000 86100 (660162435123,660162443488) := by
  have hc : twinRoundedRun 86000 100 (660162435753,660162444111) = (660162435123,660162443488) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 86000 100 (660162435753,660162444111) bracket86000

set_option maxRecDepth 4000 in
private theorem bracket86200 : TwinProductBracket 1000000000000 86200 (660162434141,660162442517) := by
  have hc : twinRoundedRun 86100 100 (660162435123,660162443488) = (660162434141,660162442517) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 86100 100 (660162435123,660162443488) bracket86100

set_option maxRecDepth 4000 in
private theorem bracket86300 : TwinProductBracket 1000000000000 86300 (660162433073,660162441461) := by
  have hc : twinRoundedRun 86200 100 (660162434141,660162442517) = (660162433073,660162441461) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 86200 100 (660162434141,660162442517) bracket86200

set_option maxRecDepth 4000 in
private theorem bracket86400 : TwinProductBracket 1000000000000 86400 (660162432094,660162440493) := by
  have hc : twinRoundedRun 86300 100 (660162433073,660162441461) = (660162432094,660162440493) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 86300 100 (660162433073,660162441461) bracket86300

set_option maxRecDepth 4000 in
private theorem bracket86500 : TwinProductBracket 1000000000000 86500 (660162431382,660162439789) := by
  have hc : twinRoundedRun 86400 100 (660162432094,660162440493) = (660162431382,660162439789) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 86400 100 (660162432094,660162440493) bracket86400

set_option maxRecDepth 4000 in
private theorem bracket86600 : TwinProductBracket 1000000000000 86600 (660162430492,660162438909) := by
  have hc : twinRoundedRun 86500 100 (660162431382,660162439789) = (660162430492,660162438909) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 86500 100 (660162431382,660162439789) bracket86500

set_option maxRecDepth 4000 in
private theorem bracket86700 : TwinProductBracket 1000000000000 86700 (660162430052,660162438474) := by
  have hc : twinRoundedRun 86600 100 (660162430492,660162438909) = (660162430052,660162438474) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 86600 100 (660162430492,660162438909) bracket86600

set_option maxRecDepth 4000 in
private theorem bracket86800 : TwinProductBracket 1000000000000 86800 (660162429348,660162437778) := by
  have hc : twinRoundedRun 86700 100 (660162430052,660162438474) = (660162429348,660162437778) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 86700 100 (660162430052,660162438474) bracket86700

set_option maxRecDepth 4000 in
private theorem bracket86900 : TwinProductBracket 1000000000000 86900 (660162428732,660162437169) := by
  have hc : twinRoundedRun 86800 100 (660162429348,660162437778) = (660162428732,660162437169) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 86800 100 (660162429348,660162437778) bracket86800

set_option maxRecDepth 4000 in
private theorem bracket87000 : TwinProductBracket 1000000000000 87000 (660162427940,660162436386) := by
  have hc : twinRoundedRun 86900 100 (660162428732,660162437169) = (660162427940,660162436386) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 86900 100 (660162428732,660162437169) bracket86900

set_option maxRecDepth 4000 in
private theorem bracket87100 : TwinProductBracket 1000000000000 87100 (660162427324,660162435777) := by
  have hc : twinRoundedRun 87000 100 (660162427940,660162436386) = (660162427324,660162435777) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 87000 100 (660162427940,660162436386) bracket87000

set_option maxRecDepth 4000 in
private theorem bracket87200 : TwinProductBracket 1000000000000 87200 (660162426452,660162434915) := by
  have hc : twinRoundedRun 87100 100 (660162427324,660162435777) = (660162426452,660162434915) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 87100 100 (660162427324,660162435777) bracket87100

set_option maxRecDepth 4000 in
private theorem bracket87300 : TwinProductBracket 1000000000000 87300 (660162425582,660162434055) := by
  have hc : twinRoundedRun 87200 100 (660162426452,660162434915) = (660162425582,660162434055) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 87200 100 (660162426452,660162434915) bracket87200

set_option maxRecDepth 4000 in
private theorem bracket87400 : TwinProductBracket 1000000000000 87400 (660162425060,660162433539) := by
  have hc : twinRoundedRun 87300 100 (660162425582,660162434055) = (660162425060,660162433539) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 87300 100 (660162425582,660162434055) bracket87300

set_option maxRecDepth 4000 in
private theorem bracket87500 : TwinProductBracket 1000000000000 87500 (660162424277,660162432765) := by
  have hc : twinRoundedRun 87400 100 (660162425060,660162433539) = (660162424277,660162432765) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 87400 100 (660162425060,660162433539) bracket87400

set_option maxRecDepth 4000 in
private theorem bracket87600 : TwinProductBracket 1000000000000 87600 (660162423146,660162431647) := by
  have hc : twinRoundedRun 87500 100 (660162424277,660162432765) = (660162423146,660162431647) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 87500 100 (660162424277,660162432765) bracket87500

set_option maxRecDepth 4000 in
private theorem bracket87700 : TwinProductBracket 1000000000000 87700 (660162422113,660162430626) := by
  have hc : twinRoundedRun 87600 100 (660162423146,660162431647) = (660162422113,660162430626) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 87600 100 (660162423146,660162431647) bracket87600

set_option maxRecDepth 4000 in
private theorem bracket87800 : TwinProductBracket 1000000000000 87800 (660162421339,660162429861) := by
  have hc : twinRoundedRun 87700 100 (660162422113,660162430626) = (660162421339,660162429861) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 87700 100 (660162422113,660162430626) bracket87700

set_option maxRecDepth 4000 in
private theorem bracket87900 : TwinProductBracket 1000000000000 87900 (660162420651,660162429181) := by
  have hc : twinRoundedRun 87800 100 (660162421339,660162429861) = (660162420651,660162429181) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 87800 100 (660162421339,660162429861) bracket87800

set_option maxRecDepth 4000 in
private theorem bracket88000 : TwinProductBracket 1000000000000 88000 (660162419877,660162428416) := by
  have hc : twinRoundedRun 87900 100 (660162420651,660162429181) = (660162419877,660162428416) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 87900 100 (660162420651,660162429181) bracket87900

set_option maxRecDepth 4000 in
private theorem bracket88100 : TwinProductBracket 1000000000000 88100 (660162419189,660162427736) := by
  have hc : twinRoundedRun 88000 100 (660162419877,660162428416) = (660162419189,660162427736) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 88000 100 (660162419877,660162428416) bracket88000

set_option maxRecDepth 4000 in
private theorem bracket88200 : TwinProductBracket 1000000000000 88200 (660162418847,660162427398) := by
  have hc : twinRoundedRun 88100 100 (660162419189,660162427736) = (660162418847,660162427398) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 88100 100 (660162419189,660162427736) bracket88100

set_option maxRecDepth 4000 in
private theorem bracket88300 : TwinProductBracket 1000000000000 88300 (660162418252,660162426810) := by
  have hc : twinRoundedRun 88200 100 (660162418847,660162427398) = (660162418252,660162426810) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 88200 100 (660162418847,660162427398) bracket88200

set_option maxRecDepth 4000 in
private theorem bracket88400 : TwinProductBracket 1000000000000 88400 (660162417657,660162426222) := by
  have hc : twinRoundedRun 88300 100 (660162418252,660162426810) = (660162417657,660162426222) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 88300 100 (660162418252,660162426810) bracket88300

set_option maxRecDepth 4000 in
private theorem bracket88500 : TwinProductBracket 1000000000000 88500 (660162416977,660162425550) := by
  have hc : twinRoundedRun 88400 100 (660162417657,660162426222) = (660162416977,660162425550) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 88400 100 (660162417657,660162426222) bracket88400

set_option maxRecDepth 4000 in
private theorem bracket88600 : TwinProductBracket 1000000000000 88600 (660162416552,660162425130) := by
  have hc : twinRoundedRun 88500 100 (660162416977,660162425550) = (660162416552,660162425130) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 88500 100 (660162416977,660162425550) bracket88500

set_option maxRecDepth 4000 in
private theorem bracket88700 : TwinProductBracket 1000000000000 88700 (660162415792,660162424379) := by
  have hc : twinRoundedRun 88600 100 (660162416552,660162425130) = (660162415792,660162424379) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 88600 100 (660162416552,660162425130) bracket88600

set_option maxRecDepth 4000 in
private theorem bracket88800 : TwinProductBracket 1000000000000 88800 (660162415120,660162423715) := by
  have hc : twinRoundedRun 88700 100 (660162415792,660162424379) = (660162415120,660162423715) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 88700 100 (660162415792,660162424379) bracket88700

set_option maxRecDepth 4000 in
private theorem bracket88900 : TwinProductBracket 1000000000000 88900 (660162414028,660162422636) := by
  have hc : twinRoundedRun 88800 100 (660162415120,660162423715) = (660162414028,660162422636) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 88800 100 (660162415120,660162423715) bracket88800

set_option maxRecDepth 4000 in
private theorem bracket89000 : TwinProductBracket 1000000000000 89000 (660162413440,660162422055) := by
  have hc : twinRoundedRun 88900 100 (660162414028,660162422636) = (660162413440,660162422055) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 88900 100 (660162414028,660162422636) bracket88900

set_option maxRecDepth 4000 in
private theorem bracket89100 : TwinProductBracket 1000000000000 89100 (660162412516,660162421142) := by
  have hc : twinRoundedRun 89000 100 (660162413440,660162422055) = (660162412516,660162421142) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 89000 100 (660162413440,660162422055) bracket89000

set_option maxRecDepth 4000 in
private theorem bracket89200 : TwinProductBracket 1000000000000 89200 (660162411845,660162420479) := by
  have hc : twinRoundedRun 89100 100 (660162412516,660162421142) = (660162411845,660162420479) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 89100 100 (660162412516,660162421142) bracket89100

set_option maxRecDepth 4000 in
private theorem bracket89300 : TwinProductBracket 1000000000000 89300 (660162411015,660162419659) := by
  have hc : twinRoundedRun 89200 100 (660162411845,660162420479) = (660162411015,660162419659) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 89200 100 (660162411845,660162420479) bracket89200

set_option maxRecDepth 4000 in
private theorem bracket89400 : TwinProductBracket 1000000000000 89400 (660162410268,660162418921) := by
  have hc : twinRoundedRun 89300 100 (660162411015,660162419659) = (660162410268,660162418921) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 89300 100 (660162411015,660162419659) bracket89300

set_option maxRecDepth 4000 in
private theorem bracket89500 : TwinProductBracket 1000000000000 89500 (660162409604,660162418265) := by
  have hc : twinRoundedRun 89400 100 (660162410268,660162418921) = (660162409604,660162418265) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 89400 100 (660162410268,660162418921) bracket89400

set_option maxRecDepth 4000 in
private theorem bracket89600 : TwinProductBracket 1000000000000 89600 (660162408608,660162417281) := by
  have hc : twinRoundedRun 89500 100 (660162409604,660162418265) = (660162408608,660162417281) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 89500 100 (660162409604,660162418265) bracket89500

set_option maxRecDepth 4000 in
private theorem bracket89700 : TwinProductBracket 1000000000000 89700 (660162407695,660162416379) := by
  have hc : twinRoundedRun 89600 100 (660162408608,660162417281) = (660162407695,660162416379) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 89600 100 (660162408608,660162417281) bracket89600

set_option maxRecDepth 4000 in
private theorem bracket89800 : TwinProductBracket 1000000000000 89800 (660162407203,660162415893) := by
  have hc : twinRoundedRun 89700 100 (660162407695,660162416379) = (660162407203,660162415893) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 89700 100 (660162407695,660162416379) bracket89700

set_option maxRecDepth 4000 in
private theorem bracket89900 : TwinProductBracket 1000000000000 89900 (660162406383,660162415083) := by
  have hc : twinRoundedRun 89800 100 (660162407203,660162415893) = (660162406383,660162415083) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 89800 100 (660162407203,660162415893) bracket89800

set_option maxRecDepth 4000 in
private theorem bracket90000 : TwinProductBracket 1000000000000 90000 (660162405645,660162414354) := by
  have hc : twinRoundedRun 89900 100 (660162406383,660162415083) = (660162405645,660162414354) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 89900 100 (660162406383,660162415083) bracket89900

set_option maxRecDepth 4000 in
private theorem bracket90100 : TwinProductBracket 1000000000000 90100 (660162404579,660162413301) := by
  have hc : twinRoundedRun 90000 100 (660162405645,660162414354) = (660162404579,660162413301) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 90000 100 (660162405645,660162414354) bracket90000

set_option maxRecDepth 4000 in
private theorem bracket90200 : TwinProductBracket 1000000000000 90200 (660162403759,660162412491) := by
  have hc : twinRoundedRun 90100 100 (660162404579,660162413301) = (660162403759,660162412491) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 90100 100 (660162404579,660162413301) bracket90100

set_option maxRecDepth 4000 in
private theorem bracket90300 : TwinProductBracket 1000000000000 90300 (660162403023,660162411764) := by
  have hc : twinRoundedRun 90200 100 (660162403759,660162412491) = (660162403023,660162411764) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 90200 100 (660162403759,660162412491) bracket90200

set_option maxRecDepth 4000 in
private theorem bracket90400 : TwinProductBracket 1000000000000 90400 (660162402456,660162411204) := by
  have hc : twinRoundedRun 90300 100 (660162403023,660162411764) = (660162402456,660162411204) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 90300 100 (660162403023,660162411764) bracket90300

set_option maxRecDepth 4000 in
private theorem bracket90500 : TwinProductBracket 1000000000000 90500 (660162401727,660162410484) := by
  have hc : twinRoundedRun 90400 100 (660162402456,660162411204) = (660162401727,660162410484) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 90400 100 (660162402456,660162411204) bracket90400

set_option maxRecDepth 4000 in
private theorem bracket90600 : TwinProductBracket 1000000000000 90600 (660162401079,660162409844) := by
  have hc : twinRoundedRun 90500 100 (660162401727,660162410484) = (660162401079,660162409844) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 90500 100 (660162401727,660162410484) bracket90500

set_option maxRecDepth 4000 in
private theorem bracket90700 : TwinProductBracket 1000000000000 90700 (660162400350,660162409124) := by
  have hc : twinRoundedRun 90600 100 (660162401079,660162409844) = (660162400350,660162409124) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 90600 100 (660162401079,660162409844) bracket90600

set_option maxRecDepth 4000 in
private theorem bracket90800 : TwinProductBracket 1000000000000 90800 (660162399864,660162408644) := by
  have hc : twinRoundedRun 90700 100 (660162400350,660162409124) = (660162399864,660162408644) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 90700 100 (660162400350,660162409124) bracket90700

set_option maxRecDepth 4000 in
private theorem bracket90900 : TwinProductBracket 1000000000000 90900 (660162399219,660162408007) := by
  have hc : twinRoundedRun 90800 100 (660162399864,660162408644) = (660162399219,660162408007) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 90800 100 (660162399864,660162408644) bracket90800

set_option maxRecDepth 4000 in
private theorem bracket91000 : TwinProductBracket 1000000000000 91000 (660162398419,660162407217) := by
  have hc : twinRoundedRun 90900 100 (660162399219,660162408007) = (660162398419,660162407217) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 90900 100 (660162399219,660162408007) bracket90900

set_option maxRecDepth 4000 in
private theorem bracket91100 : TwinProductBracket 1000000000000 91100 (660162397859,660162406664) := by
  have hc : twinRoundedRun 91000 100 (660162398419,660162407217) = (660162397859,660162406664) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 91000 100 (660162398419,660162407217) bracket91000

set_option maxRecDepth 4000 in
private theorem bracket91200 : TwinProductBracket 1000000000000 91200 (660162396899,660162405716) := by
  have hc : twinRoundedRun 91100 100 (660162397859,660162406664) = (660162396899,660162405716) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 91100 100 (660162397859,660162406664) bracket91100

set_option maxRecDepth 4000 in
private theorem bracket91300 : TwinProductBracket 1000000000000 91300 (660162396259,660162405084) := by
  have hc : twinRoundedRun 91200 100 (660162396899,660162405716) = (660162396259,660162405084) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 91200 100 (660162396899,660162405716) bracket91200

set_option maxRecDepth 4000 in
private theorem bracket91400 : TwinProductBracket 1000000000000 91400 (660162395459,660162404294) := by
  have hc : twinRoundedRun 91300 100 (660162396259,660162405084) = (660162395459,660162404294) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 91300 100 (660162396259,660162405084) bracket91300

set_option maxRecDepth 4000 in
private theorem bracket91500 : TwinProductBracket 1000000000000 91500 (660162394747,660162403591) := by
  have hc : twinRoundedRun 91400 100 (660162395459,660162404294) = (660162394747,660162403591) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 91400 100 (660162395459,660162404294) bracket91400

set_option maxRecDepth 4000 in
private theorem bracket91600 : TwinProductBracket 1000000000000 91600 (660162394115,660162402967) := by
  have hc : twinRoundedRun 91500 100 (660162394747,660162403591) = (660162394115,660162402967) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 91500 100 (660162394747,660162403591) bracket91500

set_option maxRecDepth 4000 in
private theorem bracket91700 : TwinProductBracket 1000000000000 91700 (660162393720,660162402577) := by
  have hc : twinRoundedRun 91600 100 (660162394115,660162402967) = (660162393720,660162402577) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 91600 100 (660162394115,660162402967) bracket91600

set_option maxRecDepth 4000 in
private theorem bracket91800 : TwinProductBracket 1000000000000 91800 (660162393167,660162402031) := by
  have hc : twinRoundedRun 91700 100 (660162393720,660162402577) = (660162393167,660162402031) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 91700 100 (660162393720,660162402577) bracket91700

set_option maxRecDepth 4000 in
private theorem bracket91900 : TwinProductBracket 1000000000000 91900 (660162392456,660162401329) := by
  have hc : twinRoundedRun 91800 100 (660162393167,660162402031) = (660162392456,660162401329) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 91800 100 (660162393167,660162402031) bracket91800

set_option maxRecDepth 4000 in
private theorem bracket92000 : TwinProductBracket 1000000000000 92000 (660162391666,660162400549) := by
  have hc : twinRoundedRun 91900 100 (660162392456,660162401329) = (660162391666,660162400549) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 91900 100 (660162392456,660162401329) bracket91900

set_option maxRecDepth 4000 in
private theorem bracket92100 : TwinProductBracket 1000000000000 92100 (660162391120,660162400010) := by
  have hc : twinRoundedRun 92000 100 (660162391666,660162400549) = (660162391120,660162400010) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 92000 100 (660162391666,660162400549) bracket92000

set_option maxRecDepth 4000 in
private theorem bracket92200 : TwinProductBracket 1000000000000 92200 (660162390418,660162399317) := by
  have hc : twinRoundedRun 92100 100 (660162391120,660162400010) = (660162390418,660162399317) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 92100 100 (660162391120,660162400010) bracket92100

set_option maxRecDepth 4000 in
private theorem bracket92300 : TwinProductBracket 1000000000000 92300 (660162389638,660162398547) := by
  have hc : twinRoundedRun 92200 100 (660162390418,660162399317) = (660162389638,660162398547) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 92200 100 (660162390418,660162399317) bracket92200

set_option maxRecDepth 4000 in
private theorem bracket92400 : TwinProductBracket 1000000000000 92400 (660162388624,660162397546) := by
  have hc : twinRoundedRun 92300 100 (660162389638,660162398547) = (660162388624,660162397546) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 92300 100 (660162389638,660162398547) bracket92300

set_option maxRecDepth 4000 in
private theorem bracket92500 : TwinProductBracket 1000000000000 92500 (660162387922,660162396853) := by
  have hc : twinRoundedRun 92400 100 (660162388624,660162397546) = (660162387922,660162396853) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 92400 100 (660162388624,660162397546) bracket92400

set_option maxRecDepth 4000 in
private theorem bracket92600 : TwinProductBracket 1000000000000 92600 (660162387298,660162396237) := by
  have hc : twinRoundedRun 92500 100 (660162387922,660162396853) = (660162387298,660162396237) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 92500 100 (660162387922,660162396853) bracket92500

set_option maxRecDepth 4000 in
private theorem bracket92700 : TwinProductBracket 1000000000000 92700 (660162386374,660162395325) := by
  have hc : twinRoundedRun 92600 100 (660162387298,660162396237) = (660162386374,660162395325) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 92600 100 (660162387298,660162396237) bracket92600

set_option maxRecDepth 4000 in
private theorem bracket92800 : TwinProductBracket 1000000000000 92800 (660162385604,660162394565) := by
  have hc : twinRoundedRun 92700 100 (660162386374,660162395325) = (660162385604,660162394565) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 92700 100 (660162386374,660162395325) bracket92700

set_option maxRecDepth 4000 in
private theorem bracket92900 : TwinProductBracket 1000000000000 92900 (660162384757,660162393729) := by
  have hc : twinRoundedRun 92800 100 (660162385604,660162394565) = (660162384757,660162393729) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 92800 100 (660162385604,660162394565) bracket92800

set_option maxRecDepth 4000 in
private theorem bracket93000 : TwinProductBracket 1000000000000 93000 (660162384141,660162393121) := by
  have hc : twinRoundedRun 92900 100 (660162384757,660162393729) = (660162384141,660162393121) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 92900 100 (660162384757,660162393729) bracket92900

set_option maxRecDepth 4000 in
private theorem bracket93100 : TwinProductBracket 1000000000000 93100 (660162383525,660162392513) := by
  have hc : twinRoundedRun 93000 100 (660162384141,660162393121) = (660162383525,660162392513) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 93000 100 (660162384141,660162393121) bracket93000

set_option maxRecDepth 4000 in
private theorem bracket93200 : TwinProductBracket 1000000000000 93200 (660162382755,660162391753) := by
  have hc : twinRoundedRun 93100 100 (660162383525,660162392513) = (660162382755,660162391753) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 93100 100 (660162383525,660162392513) bracket93100

set_option maxRecDepth 4000 in
private theorem bracket93300 : TwinProductBracket 1000000000000 93300 (660162381995,660162391003) := by
  have hc : twinRoundedRun 93200 100 (660162382755,660162391753) = (660162381995,660162391003) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 93200 100 (660162382755,660162391753) bracket93200

set_option maxRecDepth 4000 in
private theorem bracket93400 : TwinProductBracket 1000000000000 93400 (660162381387,660162390403) := by
  have hc : twinRoundedRun 93300 100 (660162381995,660162391003) = (660162381387,660162390403) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 93300 100 (660162381995,660162391003) bracket93300

set_option maxRecDepth 4000 in
private theorem bracket93500 : TwinProductBracket 1000000000000 93500 (660162380627,660162389653) := by
  have hc : twinRoundedRun 93400 100 (660162381387,660162390403) = (660162380627,660162389653) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 93400 100 (660162381387,660162390403) bracket93400

set_option maxRecDepth 4000 in
private theorem bracket93600 : TwinProductBracket 1000000000000 93600 (660162380019,660162389053) := by
  have hc : twinRoundedRun 93500 100 (660162380627,660162389653) = (660162380019,660162389053) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 93500 100 (660162380627,660162389653) bracket93500

set_option maxRecDepth 4000 in
private theorem bracket93700 : TwinProductBracket 1000000000000 93700 (660162379639,660162388678) := by
  have hc : twinRoundedRun 93600 100 (660162380019,660162389053) = (660162379639,660162388678) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 93600 100 (660162380019,660162389053) bracket93600

set_option maxRecDepth 4000 in
private theorem bracket93800 : TwinProductBracket 1000000000000 93800 (660162379107,660162388153) := by
  have hc : twinRoundedRun 93700 100 (660162379639,660162388678) = (660162379107,660162388153) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 93700 100 (660162379639,660162388678) bracket93700

set_option maxRecDepth 4000 in
private theorem bracket93900 : TwinProductBracket 1000000000000 93900 (660162378505,660162387559) := by
  have hc : twinRoundedRun 93800 100 (660162379107,660162388153) = (660162378505,660162387559) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 93800 100 (660162379107,660162388153) bracket93800

set_option maxRecDepth 4000 in
private theorem bracket94000 : TwinProductBracket 1000000000000 94000 (660162377605,660162386671) := by
  have hc : twinRoundedRun 93900 100 (660162378505,660162387559) = (660162377605,660162386671) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 93900 100 (660162378505,660162387559) bracket93900

set_option maxRecDepth 4000 in
private theorem bracket94100 : TwinProductBracket 1000000000000 94100 (660162377005,660162386079) := by
  have hc : twinRoundedRun 94000 100 (660162377605,660162386671) = (660162377005,660162386079) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 94000 100 (660162377605,660162386671) bracket94000

set_option maxRecDepth 4000 in
private theorem bracket94200 : TwinProductBracket 1000000000000 94200 (660162376480,660162385561) := by
  have hc : twinRoundedRun 94100 100 (660162377005,660162386079) = (660162376480,660162385561) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 94100 100 (660162377005,660162386079) bracket94100

set_option maxRecDepth 4000 in
private theorem bracket94300 : TwinProductBracket 1000000000000 94300 (660162375880,660162384969) := by
  have hc : twinRoundedRun 94200 100 (660162376480,660162385561) = (660162375880,660162384969) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 94200 100 (660162376480,660162385561) bracket94200

set_option maxRecDepth 4000 in
private theorem bracket94400 : TwinProductBracket 1000000000000 94400 (660162375055,660162384155) := by
  have hc : twinRoundedRun 94300 100 (660162375880,660162384969) = (660162375055,660162384155) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 94300 100 (660162375880,660162384969) bracket94300

set_option maxRecDepth 4000 in
private theorem bracket94500 : TwinProductBracket 1000000000000 94500 (660162374383,660162383492) := by
  have hc : twinRoundedRun 94400 100 (660162375055,660162384155) = (660162374383,660162383492) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 94400 100 (660162375055,660162384155) bracket94400

set_option maxRecDepth 4000 in
private theorem bracket94600 : TwinProductBracket 1000000000000 94600 (660162373569,660162382689) := by
  have hc : twinRoundedRun 94500 100 (660162374383,660162383492) = (660162373569,660162382689) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 94500 100 (660162374383,660162383492) bracket94500

set_option maxRecDepth 4000 in
private theorem bracket94700 : TwinProductBracket 1000000000000 94700 (660162373051,660162382178) := by
  have hc : twinRoundedRun 94600 100 (660162373569,660162382689) = (660162373051,660162382178) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 94600 100 (660162373569,660162382689) bracket94600

set_option maxRecDepth 4000 in
private theorem bracket94800 : TwinProductBracket 1000000000000 94800 (660162372385,660162381521) := by
  have hc : twinRoundedRun 94700 100 (660162373051,660162382178) = (660162372385,660162381521) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 94700 100 (660162373051,660162382178) bracket94700

set_option maxRecDepth 4000 in
private theorem bracket94900 : TwinProductBracket 1000000000000 94900 (660162371719,660162380864) := by
  have hc : twinRoundedRun 94800 100 (660162372385,660162381521) = (660162371719,660162380864) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 94800 100 (660162372385,660162381521) bracket94800

set_option maxRecDepth 4000 in
private theorem bracket95000 : TwinProductBracket 1000000000000 95000 (660162371127,660162380280) := by
  have hc : twinRoundedRun 94900 100 (660162371719,660162380864) = (660162371127,660162380280) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 94900 100 (660162371719,660162380864) bracket94900

set_option maxRecDepth 4000 in
private theorem bracket95100 : TwinProductBracket 1000000000000 95100 (660162370387,660162379550) := by
  have hc : twinRoundedRun 95000 100 (660162371127,660162380280) = (660162370387,660162379550) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 95000 100 (660162371127,660162380280) bracket95000

set_option maxRecDepth 4000 in
private theorem bracket95200 : TwinProductBracket 1000000000000 95200 (660162369730,660162378902) := by
  have hc : twinRoundedRun 95100 100 (660162370387,660162379550) = (660162369730,660162378902) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 95100 100 (660162370387,660162379550) bracket95100

set_option maxRecDepth 4000 in
private theorem bracket95300 : TwinProductBracket 1000000000000 95300 (660162368854,660162378038) := by
  have hc : twinRoundedRun 95200 100 (660162369730,660162378902) = (660162368854,660162378038) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 95200 100 (660162369730,660162378902) bracket95200

set_option maxRecDepth 4000 in
private theorem bracket95400 : TwinProductBracket 1000000000000 95400 (660162368343,660162377534) := by
  have hc : twinRoundedRun 95300 100 (660162368854,660162378038) = (660162368343,660162377534) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 95300 100 (660162368854,660162378038) bracket95300

set_option maxRecDepth 4000 in
private theorem bracket95500 : TwinProductBracket 1000000000000 95500 (660162367540,660162376742) := by
  have hc : twinRoundedRun 95400 100 (660162368343,660162377534) = (660162367540,660162376742) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 95400 100 (660162368343,660162377534) bracket95400

set_option maxRecDepth 4000 in
private theorem bracket95600 : TwinProductBracket 1000000000000 95600 (660162366883,660162376094) := by
  have hc : twinRoundedRun 95500 100 (660162367540,660162376742) = (660162366883,660162376094) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 95500 100 (660162367540,660162376742) bracket95500

set_option maxRecDepth 4000 in
private theorem bracket95700 : TwinProductBracket 1000000000000 95700 (660162366445,660162375662) := by
  have hc : twinRoundedRun 95600 100 (660162366883,660162376094) = (660162366445,660162375662) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 95600 100 (660162366883,660162376094) bracket95600

set_option maxRecDepth 4000 in
private theorem bracket95800 : TwinProductBracket 1000000000000 95800 (660162365573,660162374802) := by
  have hc : twinRoundedRun 95700 100 (660162366445,660162375662) = (660162365573,660162374802) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 95700 100 (660162366445,660162375662) bracket95700

set_option maxRecDepth 4000 in
private theorem bracket95900 : TwinProductBracket 1000000000000 95900 (660162364925,660162374163) := by
  have hc : twinRoundedRun 95800 100 (660162365573,660162374802) = (660162364925,660162374163) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 95800 100 (660162365573,660162374802) bracket95800

set_option maxRecDepth 4000 in
private theorem bracket96000 : TwinProductBracket 1000000000000 96000 (660162364205,660162373453) := by
  have hc : twinRoundedRun 95900 100 (660162364925,660162374163) = (660162364205,660162373453) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 95900 100 (660162364925,660162374163) bracket95900

set_option maxRecDepth 4000 in
private theorem bracket96100 : TwinProductBracket 1000000000000 96100 (660162363629,660162372885) := by
  have hc : twinRoundedRun 96000 100 (660162364205,660162373453) = (660162363629,660162372885) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 96000 100 (660162364205,660162373453) bracket96000

set_option maxRecDepth 4000 in
private theorem bracket96200 : TwinProductBracket 1000000000000 96200 (660162363125,660162372388) := by
  have hc : twinRoundedRun 96100 100 (660162363629,660162372885) = (660162363125,660162372388) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 96100 100 (660162363629,660162372885) bracket96100

set_option maxRecDepth 4000 in
private theorem bracket96300 : TwinProductBracket 1000000000000 96300 (660162362405,660162371678) := by
  have hc : twinRoundedRun 96200 100 (660162363125,660162372388) = (660162362405,660162371678) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 96200 100 (660162363125,660162372388) bracket96200

set_option maxRecDepth 4000 in
private theorem bracket96400 : TwinProductBracket 1000000000000 96400 (660162361973,660162371252) := by
  have hc : twinRoundedRun 96300 100 (660162362405,660162371678) = (660162361973,660162371252) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 96300 100 (660162362405,660162371678) bracket96300

set_option maxRecDepth 4000 in
private theorem bracket96500 : TwinProductBracket 1000000000000 96500 (660162361119,660162370410) := by
  have hc : twinRoundedRun 96400 100 (660162361973,660162371252) = (660162361119,660162370410) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 96400 100 (660162361973,660162371252) bracket96400

set_option maxRecDepth 4000 in
private theorem bracket96600 : TwinProductBracket 1000000000000 96600 (660162360622,660162369920) := by
  have hc : twinRoundedRun 96500 100 (660162361119,660162370410) = (660162360622,660162369920) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 96500 100 (660162361119,660162370410) bracket96500

set_option maxRecDepth 4000 in
private theorem bracket96700 : TwinProductBracket 1000000000000 96700 (660162360196,660162369500) := by
  have hc : twinRoundedRun 96600 100 (660162360622,660162369920) = (660162360196,660162369500) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 96600 100 (660162360622,660162369920) bracket96600

set_option maxRecDepth 4000 in
private theorem bracket96800 : TwinProductBracket 1000000000000 96800 (660162359344,660162368660) := by
  have hc : twinRoundedRun 96700 100 (660162360196,660162369500) = (660162359344,660162368660) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 96700 100 (660162360196,660162369500) bracket96700

set_option maxRecDepth 4000 in
private theorem bracket96900 : TwinProductBracket 1000000000000 96900 (660162358847,660162368170) := by
  have hc : twinRoundedRun 96800 100 (660162359344,660162368660) = (660162358847,660162368170) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 96800 100 (660162359344,660162368660) bracket96800

set_option maxRecDepth 4000 in
private theorem bracket97000 : TwinProductBracket 1000000000000 97000 (660162358208,660162367540) := by
  have hc : twinRoundedRun 96900 100 (660162358847,660162368170) = (660162358208,660162367540) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 96900 100 (660162358847,660162368170) bracket96900

set_option maxRecDepth 4000 in
private theorem bracket97100 : TwinProductBracket 1000000000000 97100 (660162357711,660162367050) := by
  have hc : twinRoundedRun 97000 100 (660162358208,660162367540) = (660162357711,660162367050) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 97000 100 (660162358208,660162367540) bracket97000

set_option maxRecDepth 4000 in
private theorem bracket97200 : TwinProductBracket 1000000000000 97200 (660162357010,660162366359) := by
  have hc : twinRoundedRun 97100 100 (660162357711,660162367050) = (660162357010,660162366359) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 97100 100 (660162357711,660162367050) bracket97100

set_option maxRecDepth 4000 in
private theorem bracket97300 : TwinProductBracket 1000000000000 97300 (660162356660,660162366014) := by
  have hc : twinRoundedRun 97200 100 (660162357010,660162366359) = (660162356660,660162366014) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 97200 100 (660162357010,660162366359) bracket97200

set_option maxRecDepth 4000 in
private theorem bracket97400 : TwinProductBracket 1000000000000 97400 (660162355960,660162365324) := by
  have hc : twinRoundedRun 97300 100 (660162356660,660162366014) = (660162355960,660162365324) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 97300 100 (660162356660,660162366014) bracket97300

set_option maxRecDepth 4000 in
private theorem bracket97500 : TwinProductBracket 1000000000000 97500 (660162355470,660162364841) := by
  have hc : twinRoundedRun 97400 100 (660162355960,660162365324) = (660162355470,660162364841) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 97400 100 (660162355960,660162365324) bracket97400

set_option maxRecDepth 4000 in
private theorem bracket97600 : TwinProductBracket 1000000000000 97600 (660162354700,660162364082) := by
  have hc : twinRoundedRun 97500 100 (660162355470,660162364841) = (660162354700,660162364082) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 97500 100 (660162355470,660162364841) bracket97500

set_option maxRecDepth 4000 in
private theorem bracket97700 : TwinProductBracket 1000000000000 97700 (660162354210,660162363599) := by
  have hc : twinRoundedRun 97600 100 (660162354700,660162364082) = (660162354210,660162363599) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 97600 100 (660162354700,660162364082) bracket97600

set_option maxRecDepth 4000 in
private theorem bracket97800 : TwinProductBracket 1000000000000 97800 (660162353790,660162363185) := by
  have hc : twinRoundedRun 97700 100 (660162354210,660162363599) = (660162353790,660162363185) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 97700 100 (660162354210,660162363599) bracket97700

set_option maxRecDepth 4000 in
private theorem bracket97900 : TwinProductBracket 1000000000000 97900 (660162353030,660162362436) := by
  have hc : twinRoundedRun 97800 100 (660162353790,660162363185) = (660162353030,660162362436) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 97800 100 (660162353790,660162363185) bracket97800

set_option maxRecDepth 4000 in
private theorem bracket98000 : TwinProductBracket 1000000000000 98000 (660162352478,660162361892) := by
  have hc : twinRoundedRun 97900 100 (660162353030,660162362436) = (660162352478,660162361892) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 97900 100 (660162353030,660162362436) bracket97900

set_option maxRecDepth 4000 in
private theorem bracket98100 : TwinProductBracket 1000000000000 98100 (660162351995,660162361416) := by
  have hc : twinRoundedRun 98000 100 (660162352478,660162361892) = (660162351995,660162361416) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 98000 100 (660162352478,660162361892) bracket98000

set_option maxRecDepth 4000 in
private theorem bracket98200 : TwinProductBracket 1000000000000 98200 (660162351650,660162361076) := by
  have hc : twinRoundedRun 98100 100 (660162351995,660162361416) = (660162351650,660162361076) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 98100 100 (660162351995,660162361416) bracket98100

set_option maxRecDepth 4000 in
private theorem bracket98300 : TwinProductBracket 1000000000000 98300 (660162351029,660162360464) := by
  have hc : twinRoundedRun 98200 100 (660162351650,660162361076) = (660162351029,660162360464) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 98200 100 (660162351650,660162361076) bracket98200

set_option maxRecDepth 4000 in
private theorem bracket98400 : TwinProductBracket 1000000000000 98400 (660162350408,660162359852) := by
  have hc : twinRoundedRun 98300 100 (660162351029,660162360464) = (660162350408,660162359852) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 98300 100 (660162351029,660162360464) bracket98300

set_option maxRecDepth 4000 in
private theorem bracket98500 : TwinProductBracket 1000000000000 98500 (660162349649,660162359104) := by
  have hc : twinRoundedRun 98400 100 (660162350408,660162359852) = (660162349649,660162359104) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 98400 100 (660162350408,660162359852) bracket98400

set_option maxRecDepth 4000 in
private theorem bracket98600 : TwinProductBracket 1000000000000 98600 (660162349103,660162358566) := by
  have hc : twinRoundedRun 98500 100 (660162349649,660162359104) = (660162349103,660162358566) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 98500 100 (660162349649,660162359104) bracket98500

set_option maxRecDepth 4000 in
private theorem bracket98700 : TwinProductBracket 1000000000000 98700 (660162348627,660162358097) := by
  have hc : twinRoundedRun 98600 100 (660162349103,660162358566) = (660162348627,660162358097) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 98600 100 (660162349103,660162358566) bracket98600

set_option maxRecDepth 4000 in
private theorem bracket98800 : TwinProductBracket 1000000000000 98800 (660162348083,660162357561) := by
  have hc : twinRoundedRun 98700 100 (660162348627,660162358097) = (660162348083,660162357561) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 98700 100 (660162348627,660162358097) bracket98700

set_option maxRecDepth 4000 in
private theorem bracket98900 : TwinProductBracket 1000000000000 98900 (660162347267,660162356757) := by
  have hc : twinRoundedRun 98800 100 (660162348083,660162357561) = (660162347267,660162356757) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 98800 100 (660162348083,660162357561) bracket98800

set_option maxRecDepth 4000 in
private theorem bracket99000 : TwinProductBracket 1000000000000 99000 (660162346519,660162356020) := by
  have hc : twinRoundedRun 98900 100 (660162347267,660162356757) = (660162346519,660162356020) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 98900 100 (660162347267,660162356757) bracket98900

set_option maxRecDepth 4000 in
private theorem bracket99100 : TwinProductBracket 1000000000000 99100 (660162345975,660162355484) := by
  have hc : twinRoundedRun 99000 100 (660162346519,660162356020) = (660162345975,660162355484) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 99000 100 (660162346519,660162356020) bracket99000

set_option maxRecDepth 4000 in
private theorem bracket99200 : TwinProductBracket 1000000000000 99200 (660162345227,660162354747) := by
  have hc : twinRoundedRun 99100 100 (660162345975,660162355484) = (660162345227,660162354747) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 99100 100 (660162345975,660162355484) bracket99100

set_option maxRecDepth 4000 in
private theorem bracket99300 : TwinProductBracket 1000000000000 99300 (660162344685,660162354213) := by
  have hc : twinRoundedRun 99200 100 (660162345227,660162354747) = (660162344685,660162354213) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 99200 100 (660162345227,660162354747) bracket99200

set_option maxRecDepth 4000 in
private theorem bracket99400 : TwinProductBracket 1000000000000 99400 (660162344149,660162353685) := by
  have hc : twinRoundedRun 99300 100 (660162344685,660162354213) = (660162344149,660162353685) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 99300 100 (660162344685,660162354213) bracket99300

set_option maxRecDepth 4000 in
private theorem bracket99500 : TwinProductBracket 1000000000000 99500 (660162343680,660162353223) := by
  have hc : twinRoundedRun 99400 100 (660162344149,660162353685) = (660162343680,660162353223) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 99400 100 (660162344149,660162353685) bracket99400

set_option maxRecDepth 4000 in
private theorem bracket99600 : TwinProductBracket 1000000000000 99600 (660162343077,660162352629) := by
  have hc : twinRoundedRun 99500 100 (660162343680,660162353223) = (660162343077,660162352629) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 99500 100 (660162343680,660162353223) bracket99500

set_option maxRecDepth 4000 in
private theorem bracket99700 : TwinProductBracket 1000000000000 99700 (660162342541,660162352101) := by
  have hc : twinRoundedRun 99600 100 (660162343077,660162352629) = (660162342541,660162352101) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 99600 100 (660162343077,660162352629) bracket99600

set_option maxRecDepth 4000 in
private theorem bracket99800 : TwinProductBracket 1000000000000 99800 (660162341871,660162351441) := by
  have hc : twinRoundedRun 99700 100 (660162342541,660162352101) = (660162341871,660162351441) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 99700 100 (660162342541,660162352101) bracket99700

set_option maxRecDepth 4000 in
private theorem bracket99900 : TwinProductBracket 1000000000000 99900 (660162341201,660162350781) := by
  have hc : twinRoundedRun 99800 100 (660162341871,660162351441) = (660162341201,660162350781) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 99800 100 (660162341871,660162351441) bracket99800

set_option maxRecDepth 4000 in
private theorem bracket100000 : TwinProductBracket 1000000000000 100000 (660162340665,660162350253) := by
  have hc : twinRoundedRun 99900 100 (660162341201,660162350781) = (660162340665,660162350253) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 99900 100 (660162341201,660162350781) bracket99900

set_option maxRecDepth 4000 in
private theorem bracket100002 : TwinProductBracket 1000000000000 100002 (660162340665,660162350253) := by
  have hc : twinRoundedRun 100000 2 (660162340665,660162350253) = (660162340665,660162350253) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 100000 2 (660162340665,660162350253) bracket100000

end TwinJacobsthal


namespace TwinJacobsthal

private theorem factor_one_of_dvd {p d : ℕ} (hd : 2 ≤ d) (hlt : d < p) (hdvd : d ∣ p) :
    twinPrimeFactorNat p = 1 := by
  have hn : ¬ p.Prime := by
    intro hp
    rcases (Nat.dvd_prime hp).mp hdvd with hh | hh <;> omega
  simp [twinPrimeFactorNat, hn]

private theorem six_factor_step (k : ℕ) (hk : 2 ≤ k) :
    twinPrimePartialProduct (6*(k+1)) =
      twinPrimePartialProduct (6*k) *
        (twinPrimeFactorNat (6*k+1) * twinPrimeFactorNat (6*k+5)) := by
  have h₀ : twinPrimeFactorNat (6*k) = 1 :=
    factor_one_of_dvd (d := 2) (by decide) (by omega) ⟨3*k, by omega⟩
  have h₂ : twinPrimeFactorNat (6*k+2) = 1 :=
    factor_one_of_dvd (d := 2) (by decide) (by omega) ⟨3*k+1, by omega⟩
  have h₃ : twinPrimeFactorNat (6*k+3) = 1 :=
    factor_one_of_dvd (d := 3) (by decide) (by omega) ⟨2*k+1, by omega⟩
  have h₄ : twinPrimeFactorNat (6*k+4) = 1 :=
    factor_one_of_dvd (d := 2) (by decide) (by omega) ⟨3*k+2, by omega⟩
  rw [show 6*(k+1)=6*k+6 by omega, twinPrimePartialProduct_add]
  simp [Finset.prod_range_succ, h₀, h₂, h₃, h₄]

private theorem two_factors (k : ℕ) (hk : 2 ≤ k) :
    1 - 1/(18*((k:ℝ)-1)*(k:ℝ)) ≤
      twinPrimeFactorNat (6*k+1) * twinPrimeFactorNat (6*k+5) := by
  have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : 0 < (k:ℝ) := by linarith
  have hk₁ : 0 < (k:ℝ)-1 := by linarith
  let t : ℝ := 1/(6*(k:ℝ))^2
  have htn : 0 ≤ 1-t := by
    dsimp [t]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by positivity : 0 < (6*(k:ℝ))^2)).2
    nlinarith
  have h₁ : 1-t ≤ twinPrimeFactorNat (6*k+1) := by
    apply (show 1-t ≤ twinLocalFactor ((6*k+1 : ℕ) : ℝ) from by
      push_cast
      simp [t, twinLocalFactor]).trans
    exact twinLocalFactor_le_primeFactor _
  have h₂ : 1-t ≤ twinPrimeFactorNat (6*k+5) := by
    apply (show 1-t ≤ twinLocalFactor ((6*k+5 : ℕ) : ℝ) from ?_).trans
    · exact twinLocalFactor_le_primeFactor _
    push_cast
    unfold twinLocalFactor
    have he : (6*(k:ℝ)+5-1) = 6*(k:ℝ)+4 := by ring
    rw [he]
    exact sub_le_sub_left
      (one_div_le_one_div_of_le (by positivity) (by nlinarith)) _
  have hD : 2*t ≤ 1/(18*((k:ℝ)-1)*(k:ℝ)) := by
    calc
      _ = 2/(6*(k:ℝ))^2 := by dsimp [t]; ring
      _ ≤ _ := (div_le_div_iff₀ (by positivity) (by positivity)).2 (by nlinarith)
  have hprod : (1-t)^2 ≤ twinPrimeFactorNat (6*k+1) * twinPrimeFactorNat (6*k+5) := by
    rw [pow_two]
    exact mul_le_mul h₁ h₂ htn (twinPrimeFactorNat_pos _).le
  have hl : 1 - 1/(18*((k:ℝ)-1)*(k:ℝ)) ≤ (1-t)^2 := by nlinarith [sq_nonneg t]
  exact hl.trans hprod

private theorem cutoff_block_lower (K : ℕ) (hK : 2 ≤ K) :
    twinPrimePartialProduct (6*K) * (1-1/(18*((K:ℝ)-1))) ≤ twinPrimeConstant := by
  have h₀ : (2:ℝ) ≤ K := by exact_mod_cast hK
  let B := twinPrimePartialProduct (6*K)
  have hB : 0 ≤ B := (twinPrimePartialProduct_pos _).le
  have hInd (n : ℕ) :
      B*(1-1/(18*((K:ℝ)-1))+1/(18*((K+n:ℕ):ℝ)-18)) ≤ twinPrimePartialProduct (6*(K+n)) := by
    have hK' : (K:ℝ)-1 ≠ 0 := by linarith
    induction n with
    | zero =>
      have he : (18*(K:ℝ)-18) = 18*((K:ℝ)-1) := by ring
      simp [he, B]
    | succ n ih =>
      let k := K+n
      have hk : 2 ≤ k := by dsimp [k]; omega
      have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
      have hkP : 0 < (k:ℝ) := by linarith
      have hkP' : 0 < (k:ℝ)-1 := by linarith
      let D : ℝ := 1/(18*((k:ℝ)-1)*(k:ℝ))
      have hD : 0 ≤ D := by dsimp [D]; positivity
      have hΔ : 1/(18*(k:ℝ)-18)-1/(18*((k+1:ℕ):ℝ)-18)=D := by
        push_cast
        rw [show 18*(k:ℝ)-18 = 18*((k:ℝ)-1) by ring,
            show 18*((k:ℝ)+1)-18 = 18*(k:ℝ) by ring]
        dsimp [D]
        field_simp [hkP.ne',hkP'.ne']
        ring
      change B*(1-1/(18*((K:ℝ)-1))+1/(18*((k+1:ℕ):ℝ)-18)) ≤
        twinPrimePartialProduct (6*(k+1))
      change B*(1-1/(18*((K:ℝ)-1))+1/(18*(k:ℝ)-18)) ≤
        twinPrimePartialProduct (6*k) at ih
      have hPk : twinPrimePartialProduct (6*k) ≤ B :=
        twinPrimePartialProduct_antitone (by dsimp [k]; omega)
      calc
        _ = B*(1-1/(18*((K:ℝ)-1))+1/(18*(k:ℝ)-18)) - B*D := by rw [← hΔ]; ring
        _ ≤ twinPrimePartialProduct (6*k) - twinPrimePartialProduct (6*k)*D :=
          sub_le_sub ih (mul_le_mul_of_nonneg_right hPk hD)
        _ = twinPrimePartialProduct (6*k)*(1-D) := by ring
        _ ≤ _ := by
          rw [six_factor_step k hk]
          exact mul_le_mul_of_nonneg_left (two_factors k hk) (twinPrimePartialProduct_pos _).le
  unfold twinPrimeConstant
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨N,rfl⟩
  have hN : N ≤ 6*(K+N) := by omega
  have hh := twinPrimePartialProduct_antitone hN
  have hp : 0 ≤ 1/(18*((K+N:ℕ):ℝ)-18) := by
    have hKN : (2:ℝ) ≤ (K+N:ℕ) := by exact_mod_cast (show 2 ≤ K+N by omega)
    exact div_nonneg zero_le_one (by linarith)
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hp) hB).trans ((hInd N).trans hh)

end TwinJacobsthal

namespace SharpBounds

theorem target_bound : B23LemoineSingularSeriesLowerBound (33008007 / 25000000) := by
  let C₂ := TwinJacobsthal.twinPrimeConstant
  refine ⟨C₂, TwinJacobsthal.cutoffProduct_tendsto, ?_⟩
  have h₀ := (TwinJacobsthal.twinProductBracket_divide (by norm_num)
    TwinJacobsthal.bracket100002).1
  have h₁ := TwinJacobsthal.cutoff_block_lower 16667 (by decide)
  norm_num at h₀
  change TwinJacobsthal.twinPrimePartialProduct 100002 * (1 - 1 / (18 * ((16667:ℝ) - 1))) ≤ C₂ at h₁
  have hC : (33008007 / 25000000 : ℝ) ≤ 2*C₂ := by
    have hp := mul_le_mul_of_nonneg_right h₀
      (show (0:ℝ) ≤ 1 - 1 / (18 * ((16667:ℝ)-1)) by norm_num)
    linarith [hp.trans h₁]
  have hC₀ : 0 ≤ 2*C₂ := by linarith
  intro N hN ho
  have hprod : 1 ≤ ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ)-1)/((p : ℝ)-2) := by
    apply Finset.one_le_prod₀
    intro p hp
    have hpr : (2:ℝ)<p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    exact (le_div_iff₀ (sub_pos.mpr hpr)).2 (by linarith)
  exact hC.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod hC₀)

end SharpBounds

#print axioms SharpBounds.target_bound
