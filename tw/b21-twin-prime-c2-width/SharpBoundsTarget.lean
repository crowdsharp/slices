import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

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


open scoped BigOperators
open Filter Topology
set_option linter.constructorNameAsVariable false
namespace TwinJacobsthal
noncomputable section

/-- Exact telescoping for the product over all consecutive integers. -/
theorem twinLocalFactor_prod_range {x : ℝ} (hx : 3≤x) (k : ℕ) :
    (∏ i ∈ Finset.range k, twinLocalFactor (x+(i:ℝ))) =
      ((x-2)/(x-1))*((x+(k:ℝ)-1)/(x+(k:ℝ)-2)) := by
  have h1 : x-1≠0 := by linarith
  have h2 : x-2≠0 := by linarith
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Nat.cast_zero, add_zero]
    field_simp
  | succ k ih =>
    have hk : (0:ℝ)≤k := Nat.cast_nonneg k
    have hk1 : x+(k:ℝ)-1≠0 := by linarith
    have hk2 : x+(k:ℝ)-2≠0 := by linarith
    rw [Finset.prod_range_succ, ih, twinLocalFactor_eq_ratio (by linarith)]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [show x+((k:ℝ)+1)-1=x+(k:ℝ) by ring,
      show x+((k:ℝ)+1)-2=x+(k:ℝ)-1 by ring]
    field_simp [h1, hk1, hk2] <;> ring

theorem twinLocalFactor_prod_range_lower {x : ℝ} (hx : 3≤x) (k : ℕ) :
    (x-2)/(x-1)≤∏ i ∈ Finset.range k, twinLocalFactor (x+(i:ℝ)) := by
  rw [twinLocalFactor_prod_range hx]
  have hk : (0:ℝ)≤k := Nat.cast_nonneg k
  have hden : 0<x+(k:ℝ)-2 := by linarith
  have hratio : 1≤(x+(k:ℝ)-1)/(x+(k:ℝ)-2) := (one_le_div hden).mpr (by linarith)
  have hbase : 0≤(x-2)/(x-1) := div_nonneg (by linarith) (by linarith)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hratio hbase

theorem twinPrimePartialProduct_tail_lower {N : ℕ} (hN : 3≤N) (k : ℕ) :
    twinPrimePartialProduct N*((N:ℝ)-2)/((N:ℝ)-1)≤twinPrimePartialProduct (N+k) := by
  rw [twinPrimePartialProduct_add, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (twinPrimePartialProduct_pos N).le
  apply (twinLocalFactor_prod_range_lower (by exact_mod_cast hN) k).trans
  apply Finset.prod_le_prod₀
  · intro i hi
    apply (twinLocalFactor_pos _).le
    have hNr : (3:ℝ)≤N := by exact_mod_cast hN
    have hir : (0:ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  · intro i hi
    simpa only [Nat.cast_add] using twinLocalFactor_le_primeFactor (N+i)

/-- A rational enclosure for the infinite product from any finite cutoff. -/
theorem twinPrimeConstant_partial_bounds {N : ℕ} (hN : 3≤N) :
    twinPrimePartialProduct N*((N:ℝ)-2)/((N:ℝ)-1)≤twinPrimeConstant ∧
      twinPrimeConstant≤twinPrimePartialProduct N := by
  constructor
  · apply ge_of_tendsto twinPrimePartialProduct_tendsto
    filter_upwards [eventually_ge_atTop N] with M hM
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hM
    exact twinPrimePartialProduct_tail_lower hN k
  · apply le_of_tendsto twinPrimePartialProduct_tendsto
    filter_upwards [eventually_ge_atTop N] with M hM
    exact twinPrimePartialProduct_antitone hM

theorem twinPrimeConstant_partial_error {N : ℕ} (hN : 3≤N) :
    0≤twinPrimePartialProduct N-twinPrimeConstant ∧
      twinPrimePartialProduct N-twinPrimeConstant≤twinPrimePartialProduct N/((N:ℝ)-1) := by
  have h := twinPrimeConstant_partial_bounds hN
  have hNr : (3:ℝ)≤N := by exact_mod_cast hN
  have hden : (N:ℝ)-1≠0 := by linarith
  constructor
  · linarith [h.2]
  · have he : twinPrimePartialProduct N*((N:ℝ)-2)/((N:ℝ)-1)=
        twinPrimePartialProduct N-twinPrimePartialProduct N/((N:ℝ)-1) := by
      field_simp
      ring
    rw [he] at h
    linarith [h.1]

end
end TwinJacobsthal


set_option linter.constructorNameAsVariable false
namespace TwinJacobsthal

/-- A fixed sufficient bound below the certificate cutoff; exhaustive trial division otherwise. -/
def twinTrialBound (n : ℕ) : ℕ := if n<40000 then 200 else n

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

theorem twinTrialBound_sqrt (n : ℕ) : n.sqrt<twinTrialBound n := by
  unfold twinTrialBound
  split_ifs with h
  · exact Nat.sqrt_lt.mpr (by norm_num; exact h)
  · exact Nat.sqrt_lt_self (by omega)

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
set_option maxRecDepth 4000
theorem bracket100 : TwinProductBracket 1000000000000 100 (661377084537,661377084558) := by
  have hc : twinRoundedRun 0 100 (1000000000000,1000000000000) = (661377084537,661377084558) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 0 100 (1000000000000,1000000000000) (twinProductBracket_initial 1000000000000)

theorem bracket200 : TwinProductBracket 1000000000000 200 (660658216870,660658216912) := by
  have hc : twinRoundedRun 100 100 (661377084537,661377084558) = (660658216870,660658216912) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 100 100 (661377084537,661377084558) (bracket100)

theorem bracket300 : TwinProductBracket 1000000000000 300 (660487108147,660487108205) := by
  have hc : twinRoundedRun 200 100 (660658216870,660658216912) = (660487108147,660487108205) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 200 100 (660658216870,660658216912) (bracket200)

theorem bracket400 : TwinProductBracket 1000000000000 400 (660398965442,660398965516) := by
  have hc : twinRoundedRun 300 100 (660487108147,660487108205) = (660398965442,660398965516) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 300 100 (660487108147,660487108205) (bracket300)

theorem bracket500 : TwinProductBracket 1000000000000 500 (660342594308,660342594399) := by
  have hc : twinRoundedRun 400 100 (660398965442,660398965516) = (660342594308,660342594399) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 400 100 (660398965442,660398965516) (bracket400)

theorem bracket600 : TwinProductBracket 1000000000000 600 (660312120518,660312120623) := by
  have hc : twinRoundedRun 500 100 (660342594308,660342594399) = (660312120518,660312120623) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 500 100 (660342594308,660342594399) (bracket500)

theorem bracket700 : TwinProductBracket 1000000000000 700 (660286488564,660286488685) := by
  have hc : twinRoundedRun 600 100 (660312120518,660312120623) = (660286488564,660286488685) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 600 100 (660312120518,660312120623) (bracket600)

theorem bracket800 : TwinProductBracket 1000000000000 800 (660269836036,660269836171) := by
  have hc : twinRoundedRun 700 100 (660286488564,660286488685) = (660269836036,660269836171) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 700 100 (660286488564,660286488685) (bracket700)

theorem bracket900 : TwinProductBracket 1000000000000 900 (660255989157,660255989307) := by
  have hc : twinRoundedRun 800 100 (660269836036,660269836171) = (660255989157,660255989307) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 800 100 (660269836036,660269836171) (bracket800)

theorem bracket1000 : TwinProductBracket 1000000000000 1000 (660245743887,660245744051) := by
  have hc : twinRoundedRun 900 100 (660255989157,660255989307) = (660245743887,660245744051) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 900 100 (660255989157,660255989307) (bracket900)

theorem bracket1100 : TwinProductBracket 1000000000000 1100 (660236151934,660236152114) := by
  have hc : twinRoundedRun 1000 100 (660245743887,660245744051) = (660236151934,660236152114) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 1000 100 (660245743887,660245744051) (bracket1000)

theorem bracket1200 : TwinProductBracket 1000000000000 1200 (660230120756,660230120948) := by
  have hc : twinRoundedRun 1100 100 (660236151934,660236152114) = (660230120756,660230120948) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 1100 100 (660236151934,660236152114) (bracket1100)

theorem bracket1300 : TwinProductBracket 1000000000000 1300 (660223777425,660223777632) := by
  have hc : twinRoundedRun 1200 100 (660230120756,660230120948) = (660223777425,660223777632) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 1200 100 (660230120756,660230120948) (bracket1200)

theorem bracket1400 : TwinProductBracket 1000000000000 1400 (660219729723,660219729941) := by
  have hc : twinRoundedRun 1300 100 (660223777425,660223777632) = (660219729723,660219729941) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 1300 100 (660223777425,660223777632) (bracket1300)

theorem bracket1500 : TwinProductBracket 1000000000000 1500 (660214431496,660214431731) := by
  have hc : twinRoundedRun 1400 100 (660219729723,660219729941) = (660214431496,660214431731) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 1400 100 (660219729723,660219729941) (bracket1400)

theorem bracket1600 : TwinProductBracket 1000000000000 1600 (660211150452,660211150699) := by
  have hc : twinRoundedRun 1500 100 (660214431496,660214431731) = (660211150452,660211150699) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 1500 100 (660214431496,660214431731) (bracket1500)

theorem bracket1700 : TwinProductBracket 1000000000000 1700 (660207482997,660207483259) := by
  have hc : twinRoundedRun 1600 100 (660211150452,660211150699) = (660207482997,660207483259) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 1600 100 (660211150452,660211150699) (bracket1600)

theorem bracket1800 : TwinProductBracket 1000000000000 1800 (660204896754,660204897028) := by
  have hc : twinRoundedRun 1700 100 (660207482997,660207483259) = (660204896754,660204897028) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 1700 100 (660207482997,660207483259) (bracket1700)

theorem bracket1900 : TwinProductBracket 1000000000000 1900 (660202584080,660202584366) := by
  have hc : twinRoundedRun 1800 100 (660204896754,660204897028) = (660202584080,660202584366) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 1800 100 (660204896754,660204897028) (bracket1800)

theorem bracket2000 : TwinProductBracket 1000000000000 2000 (660200333780,660200334079) := by
  have hc : twinRoundedRun 1900 100 (660202584080,660202584366) = (660200333780,660200334079) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 1900 100 (660202584080,660202584366) (bracket1900)

theorem bracket2100 : TwinProductBracket 1000000000000 2100 (660198138402,660198138715) := by
  have hc : twinRoundedRun 2000 100 (660200333780,660200334079) = (660198138402,660198138715) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 2000 100 (660200333780,660200334079) (bracket2000)

theorem bracket2200 : TwinProductBracket 1000000000000 2200 (660196694803,660196695126) := by
  have hc : twinRoundedRun 2100 100 (660198138402,660198138715) = (660196694803,660196695126) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 2100 100 (660198138402,660198138715) (bracket2100)

theorem bracket2300 : TwinProductBracket 1000000000000 2300 (660194739421,660194739759) := by
  have hc : twinRoundedRun 2200 100 (660196694803,660196695126) = (660194739421,660194739759) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 2200 100 (660196694803,660196695126) (bracket2200)

theorem bracket2400 : TwinProductBracket 1000000000000 2400 (660192957216,660192957569) := by
  have hc : twinRoundedRun 2300 100 (660194739421,660194739759) = (660192957216,660192957569) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 2300 100 (660194739421,660194739759) (bracket2300)

theorem bracket2500 : TwinProductBracket 1000000000000 2500 (660191851844,660191852207) := by
  have hc : twinRoundedRun 2400 100 (660192957216,660192957569) = (660191851844,660191852207) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 2400 100 (660192957216,660192957569) (bracket2400)

theorem bracket2600 : TwinProductBracket 1000000000000 2600 (660190734329,660190734703) := by
  have hc : twinRoundedRun 2500 100 (660191851844,660191852207) = (660190734329,660190734703) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 2500 100 (660191851844,660191852207) (bracket2500)

theorem bracket2700 : TwinProductBracket 1000000000000 2700 (660189333561,660189333950) := by
  have hc : twinRoundedRun 2600 100 (660190734329,660190734703) = (660189333561,660189333950) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 2600 100 (660190734329,660190734703) (bracket2600)

theorem bracket2800 : TwinProductBracket 1000000000000 2800 (660188108393,660188108796) := by
  have hc : twinRoundedRun 2700 100 (660189333561,660189333950) = (660188108393,660188108796) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 2700 100 (660189333561,660189333950) (bracket2700)

theorem bracket2900 : TwinProductBracket 1000000000000 2900 (660187130206,660187130621) := by
  have hc : twinRoundedRun 2800 100 (660188108393,660188108796) = (660187130206,660187130621) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 2800 100 (660188108393,660188108796) (bracket2800)

theorem bracket3000 : TwinProductBracket 1000000000000 3000 (660186292703,660186293129) := by
  have hc : twinRoundedRun 2900 100 (660187130206,660187130621) = (660186292703,660186293129) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 2900 100 (660187130206,660187130621) (bracket2900)

theorem bracket3100 : TwinProductBracket 1000000000000 3100 (660185438428,660185438866) := by
  have hc : twinRoundedRun 3000 100 (660186292703,660186293129) = (660185438428,660185438866) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 3000 100 (660186292703,660186293129) (bracket3000)

theorem bracket3200 : TwinProductBracket 1000000000000 3200 (660184774348,660184774796) := by
  have hc : twinRoundedRun 3100 100 (660185438428,660185438866) = (660184774348,660184774796) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 3100 100 (660185438428,660185438866) (bracket3100)

theorem bracket3300 : TwinProductBracket 1000000000000 3300 (660184083106,660184083565) := by
  have hc : twinRoundedRun 3200 100 (660184774348,660184774796) = (660184083106,660184083565) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 3200 100 (660184774348,660184774796) (bracket3200)

theorem bracket3400 : TwinProductBracket 1000000000000 3400 (660183196703,660183197177) := by
  have hc : twinRoundedRun 3300 100 (660184083106,660184083565) = (660183196703,660183197177) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 3300 100 (660184083106,660184083565) (bracket3300)

theorem bracket3500 : TwinProductBracket 1000000000000 3500 (660182587997,660182588482) := by
  have hc : twinRoundedRun 3400 100 (660183196703,660183197177) = (660182587997,660182588482) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 3400 100 (660183196703,660183197177) (bracket3400)

theorem bracket3600 : TwinProductBracket 1000000000000 3600 (660181853725,660181854224) := by
  have hc : twinRoundedRun 3500 100 (660182587997,660182588482) = (660181853725,660181854224) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 3500 100 (660182587997,660182588482) (bracket3500)

theorem bracket3700 : TwinProductBracket 1000000000000 3700 (660181208738,660181209250) := by
  have hc : twinRoundedRun 3600 100 (660181853725,660181854224) = (660181208738,660181209250) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 3600 100 (660181853725,660181854224) (bracket3600)

theorem bracket3800 : TwinProductBracket 1000000000000 3800 (660180644811,660180645335) := by
  have hc : twinRoundedRun 3700 100 (660181208738,660181209250) = (660180644811,660180645335) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 3700 100 (660181208738,660181209250) (bracket3700)

theorem bracket3900 : TwinProductBracket 1000000000000 3900 (660180154346,660180154881) := by
  have hc : twinRoundedRun 3800 100 (660180644811,660180645335) = (660180154346,660180154881) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 3800 100 (660180644811,660180645335) (bracket3800)

theorem bracket4000 : TwinProductBracket 1000000000000 4000 (660179685015,660179685561) := by
  have hc : twinRoundedRun 3900 100 (660180154346,660180154881) = (660179685015,660179685561) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 3900 100 (660180154346,660180154881) (bracket3900)

end TwinJacobsthal

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Twin-prime constant `C₂ = ∏_{p ≥ 3} (1 - 1/(p - 1)²)`
    lies in `[a, b]` with `(hi : ℝ) - (lo : ℝ) ≤ W`. -/
def B21TwinPrimeC2WidthBound (W : ℝ) : Prop :=
  ∃ (C₂ : ℝ) (lo hi : ℚ),
    Filter.Tendsto
      (fun N : ℕ => ∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime, (1 - (((p : ℝ) - 1) ^ 2)⁻¹))
      Filter.atTop (nhds C₂) ∧
    (lo : ℝ) ≤ C₂ ∧ C₂ ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W


theorem target_bound : B21TwinPrimeC2WidthBound (165086739/1000000000000) := by
  have hp := TwinJacobsthal.twinProductBracket_divide (Q := 1000000000000) (n := 4000)
    (B := (660179685015,660179685561)) (by norm_num) TwinJacobsthal.bracket4000
  have ht := TwinJacobsthal.twinPrimeConstant_partial_bounds (N := 4000) (by norm_num)
  refine ⟨_, 660014598822/1000000000000, 660179685561/1000000000000, TwinJacobsthal.cutoffProduct_tendsto, ?_, ?_, ?_⟩
  · push_cast
    apply le_trans _ ht.1
    norm_num at hp ⊢
    linarith [hp.1]
  · apply ht.2.trans (hp.2.trans ?_); norm_num
  · norm_num
end SharpBounds
#print axioms SharpBounds.target_bound
