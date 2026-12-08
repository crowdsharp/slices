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

theorem bracket4100 : TwinProductBracket 1000000000000 4100 (660179079518,660179080079) := by
  have hc : twinRoundedRun 4000 100 (660179685015,660179685561) = (660179079518,660179080079) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 4000 100 (660179685015,660179685561) (bracket4000)

theorem bracket4200 : TwinProductBracket 1000000000000 4200 (660178733129,660178733699) := by
  have hc : twinRoundedRun 4100 100 (660179079518,660179080079) = (660178733129,660178733699) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 4100 100 (660179079518,660179080079) (bracket4100)

theorem bracket4300 : TwinProductBracket 1000000000000 4300 (660178147591,660178148177) := by
  have hc : twinRoundedRun 4200 100 (660178733129,660178733699) = (660178147591,660178148177) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 4200 100 (660178733129,660178733699) (bracket4200)

theorem bracket4400 : TwinProductBracket 1000000000000 4400 (660177834748,660177835343) := by
  have hc : twinRoundedRun 4300 100 (660178147591,660178148177) = (660177834748,660177835343) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 4300 100 (660178147591,660178148177) (bracket4300)

theorem bracket4500 : TwinProductBracket 1000000000000 4500 (660177468104,660177468710) := by
  have hc : twinRoundedRun 4400 100 (660177834748,660177835343) = (660177468104,660177468710) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 4400 100 (660177834748,660177835343) (bracket4400)

theorem bracket4600 : TwinProductBracket 1000000000000 4600 (660177084848,660177085466) := by
  have hc : twinRoundedRun 4500 100 (660177468104,660177468710) = (660177084848,660177085466) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 4500 100 (660177468104,660177468710) (bracket4500)

theorem bracket4700 : TwinProductBracket 1000000000000 4700 (660176718351,660176718981) := by
  have hc : twinRoundedRun 4600 100 (660177084848,660177085466) = (660176718351,660176718981) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 4600 100 (660177084848,660177085466) (bracket4600)

theorem bracket4800 : TwinProductBracket 1000000000000 4800 (660176367892,660176368534) := by
  have hc : twinRoundedRun 4700 100 (660176718351,660176718981) = (660176367892,660176368534) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 4700 100 (660176718351,660176718981) (bracket4700)

theorem bracket4900 : TwinProductBracket 1000000000000 4900 (660176142777,660176143427) := by
  have hc : twinRoundedRun 4800 100 (660176367892,660176368534) = (660176142777,660176143427) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 4800 100 (660176367892,660176368534) (bracket4800)

theorem bracket5000 : TwinProductBracket 1000000000000 5000 (660175738644,660175739309) := by
  have hc : twinRoundedRun 4900 100 (660176142777,660176143427) = (660175738644,660175739309) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 4900 100 (660176142777,660176143427) (bracket4900)

theorem bracket5100 : TwinProductBracket 1000000000000 5100 (660175427426,660175428103) := by
  have hc : twinRoundedRun 5000 100 (660175738644,660175739309) = (660175427426,660175428103) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 5000 100 (660175738644,660175739309) (bracket5000)

theorem bracket5200 : TwinProductBracket 1000000000000 5200 (660175153412,660175154100) := by
  have hc : twinRoundedRun 5100 100 (660175427426,660175428103) = (660175153412,660175154100) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 5100 100 (660175427426,660175428103) (bracket5100)

theorem bracket5300 : TwinProductBracket 1000000000000 5300 (660174914032,660174914730) := by
  have hc : twinRoundedRun 5200 100 (660175153412,660175154100) = (660174914032,660174914730) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 5200 100 (660175153412,660175154100) (bracket5200)

theorem bracket5400 : TwinProductBracket 1000000000000 5400 (660174683489,660174684197) := by
  have hc : twinRoundedRun 5300 100 (660174914032,660174914730) = (660174683489,660174684197) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 5300 100 (660174914032,660174914730) (bracket5300)

theorem bracket5500 : TwinProductBracket 1000000000000 5500 (660174393738,660174394459) := by
  have hc : twinRoundedRun 5400 100 (660174683489,660174684197) = (660174393738,660174394459) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 5400 100 (660174683489,660174684197) (bracket5400)

theorem bracket5600 : TwinProductBracket 1000000000000 5600 (660174114154,660174114888) := by
  have hc : twinRoundedRun 5500 100 (660174393738,660174394459) = (660174114154,660174114888) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 5500 100 (660174393738,660174394459) (bracket5500)

theorem bracket5700 : TwinProductBracket 1000000000000 5700 (660173866644,660173867390) := by
  have hc : twinRoundedRun 5600 100 (660174114154,660174114888) = (660173866644,660173867390) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 5600 100 (660174114154,660174114888) (bracket5600)

theorem bracket5800 : TwinProductBracket 1000000000000 5800 (660173666543,660173667299) := by
  have hc : twinRoundedRun 5700 100 (660173866644,660173867390) = (660173666543,660173667299) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 5700 100 (660173866644,660173867390) (bracket5700)

theorem bracket5900 : TwinProductBracket 1000000000000 5900 (660173357508,660173358280) := by
  have hc : twinRoundedRun 5800 100 (660173666543,660173667299) = (660173357508,660173358280) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 5800 100 (660173666543,660173667299) (bracket5800)

theorem bracket6000 : TwinProductBracket 1000000000000 6000 (660173226684,660173227463) := by
  have hc : twinRoundedRun 5900 100 (660173357508,660173358280) = (660173226684,660173227463) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 5900 100 (660173357508,660173358280) (bracket5900)

theorem bracket6100 : TwinProductBracket 1000000000000 6100 (660173010311,660173011102) := by
  have hc : twinRoundedRun 6000 100 (660173226684,660173227463) = (660173010311,660173011102) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 6000 100 (660173226684,660173227463) (bracket6000)

theorem bracket6200 : TwinProductBracket 1000000000000 6200 (660172818085,660172818887) := by
  have hc : twinRoundedRun 6100 100 (660173010311,660173011102) = (660172818085,660172818887) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 6100 100 (660173010311,660173011102) (bracket6100)

theorem bracket6300 : TwinProductBracket 1000000000000 6300 (660172598293,660172599108) := by
  have hc : twinRoundedRun 6200 100 (660172818085,660172818887) = (660172598293,660172599108) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 6200 100 (660172818085,660172818887) (bracket6200)

theorem bracket6400 : TwinProductBracket 1000000000000 6400 (660172352551,660172353381) := by
  have hc : twinRoundedRun 6300 100 (660172598293,660172599108) = (660172352551,660172353381) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 6300 100 (660172598293,660172599108) (bracket6300)

theorem bracket6500 : TwinProductBracket 1000000000000 6500 (660172225859,660172226697) := by
  have hc : twinRoundedRun 6400 100 (660172352551,660172353381) = (660172225859,660172226697) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 6400 100 (660172352551,660172353381) (bracket6400)

theorem bracket6600 : TwinProductBracket 1000000000000 6600 (660172057052,660172057901) := by
  have hc : twinRoundedRun 6500 100 (660172225859,660172226697) = (660172057052,660172057901) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 6500 100 (660172225859,660172226697) (bracket6500)

theorem bracket6700 : TwinProductBracket 1000000000000 6700 (660171908015,660171908874) := by
  have hc : twinRoundedRun 6600 100 (660172057052,660172057901) = (660171908015,660171908874) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 6600 100 (660172057052,660172057901) (bracket6600)

theorem bracket6800 : TwinProductBracket 1000000000000 6800 (660171733945,660171734816) := by
  have hc : twinRoundedRun 6700 100 (660171908015,660171908874) = (660171733945,660171734816) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 6700 100 (660171908015,660171908874) (bracket6700)

theorem bracket6900 : TwinProductBracket 1000000000000 6900 (660171565041,660171565924) := by
  have hc : twinRoundedRun 6800 100 (660171733945,660171734816) = (660171565041,660171565924) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 6800 100 (660171733945,660171734816) (bracket6800)

theorem bracket7000 : TwinProductBracket 1000000000000 7000 (660171387637,660171388533) := by
  have hc : twinRoundedRun 6900 100 (660171565041,660171565924) = (660171387637,660171388533) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 6900 100 (660171565041,660171565924) (bracket6900)

theorem bracket7100 : TwinProductBracket 1000000000000 7100 (660171267665,660171268570) := by
  have hc : twinRoundedRun 7000 100 (660171387637,660171388533) = (660171267665,660171268570) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 7000 100 (660171387637,660171388533) (bracket7000)

theorem bracket7200 : TwinProductBracket 1000000000000 7200 (660171138322,660171139237) := by
  have hc : twinRoundedRun 7100 100 (660171267665,660171268570) = (660171138322,660171139237) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 7100 100 (660171267665,660171268570) (bracket7100)

theorem bracket7300 : TwinProductBracket 1000000000000 7300 (660170999730,660171000656) := by
  have hc : twinRoundedRun 7200 100 (660171138322,660171139237) = (660170999730,660171000656) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 7200 100 (660171138322,660171139237) (bracket7200)

theorem bracket7400 : TwinProductBracket 1000000000000 7400 (660170889419,660170890354) := by
  have hc : twinRoundedRun 7300 100 (660170999730,660171000656) = (660170889419,660170890354) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 7300 100 (660170999730,660171000656) (bracket7300)

theorem bracket7500 : TwinProductBracket 1000000000000 7500 (660170758887,660170759833) := by
  have hc : twinRoundedRun 7400 100 (660170889419,660170890354) = (660170758887,660170759833) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 7400 100 (660170889419,660170890354) (bracket7400)

theorem bracket7600 : TwinProductBracket 1000000000000 7600 (660170585208,660170586169) := by
  have hc : twinRoundedRun 7500 100 (660170758887,660170759833) = (660170585208,660170586169) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 7500 100 (660170758887,660170759833) (bracket7500)

theorem bracket7700 : TwinProductBracket 1000000000000 7700 (660170449974,660170450947) := by
  have hc : twinRoundedRun 7600 100 (660170585208,660170586169) = (660170449974,660170450947) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 7600 100 (660170585208,660170586169) (bracket7600)

theorem bracket7800 : TwinProductBracket 1000000000000 7800 (660170339915,660170340898) := by
  have hc : twinRoundedRun 7700 100 (660170449974,660170450947) = (660170339915,660170340898) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 7700 100 (660170449974,660170450947) (bracket7700)

theorem bracket7900 : TwinProductBracket 1000000000000 7900 (660170232863,660170233856) := by
  have hc : twinRoundedRun 7800 100 (660170339915,660170340898) = (660170232863,660170233856) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 7800 100 (660170339915,660170340898) (bracket7800)

theorem bracket8000 : TwinProductBracket 1000000000000 8000 (660170128061,660170129064) := by
  have hc : twinRoundedRun 7900 100 (660170232863,660170233856) = (660170128061,660170129064) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 7900 100 (660170232863,660170233856) (bracket7900)

theorem bracket8100 : TwinProductBracket 1000000000000 8100 (660170016106,660170017120) := by
  have hc : twinRoundedRun 8000 100 (660170128061,660170129064) = (660170016106,660170017120) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 8000 100 (660170128061,660170129064) (bracket8000)

theorem bracket8200 : TwinProductBracket 1000000000000 8200 (660169916603,660169917627) := by
  have hc : twinRoundedRun 8100 100 (660170016106,660170017120) = (660169916603,660169917627) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 8100 100 (660170016106,660170017120) (bracket8100)

theorem bracket8300 : TwinProductBracket 1000000000000 8300 (660169780920,660169781958) := by
  have hc : twinRoundedRun 8200 100 (660169916603,660169917627) = (660169780920,660169781958) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 8200 100 (660169916603,660169917627) (bracket8200)

theorem bracket8400 : TwinProductBracket 1000000000000 8400 (660169695779,660169696826) := by
  have hc : twinRoundedRun 8300 100 (660169780920,660169781958) = (660169695779,660169696826) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 8300 100 (660169780920,660169781958) (bracket8300)

theorem bracket8500 : TwinProductBracket 1000000000000 8500 (660169621615,660169622670) := by
  have hc : twinRoundedRun 8400 100 (660169695779,660169696826) = (660169621615,660169622670) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 8400 100 (660169695779,660169696826) (bracket8400)

theorem bracket8600 : TwinProductBracket 1000000000000 8600 (660169513197,660169514264) := by
  have hc : twinRoundedRun 8500 100 (660169621615,660169622670) = (660169513197,660169514264) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 8500 100 (660169621615,660169622670) (bracket8500)

theorem bracket8700 : TwinProductBracket 1000000000000 8700 (660169398655,660169399735) := by
  have hc : twinRoundedRun 8600 100 (660169513197,660169514264) = (660169398655,660169399735) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 8600 100 (660169513197,660169514264) (bracket8600)

theorem bracket8800 : TwinProductBracket 1000000000000 8800 (660169303621,660169304712) := by
  have hc : twinRoundedRun 8700 100 (660169398655,660169399735) = (660169303621,660169304712) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 8700 100 (660169398655,660169399735) (bracket8700)

theorem bracket8900 : TwinProductBracket 1000000000000 8900 (660169193871,660169194975) := by
  have hc : twinRoundedRun 8800 100 (660169303621,660169304712) = (660169193871,660169194975) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 8800 100 (660169303621,660169304712) (bracket8800)

theorem bracket9000 : TwinProductBracket 1000000000000 9000 (660169119728,660169120841) := by
  have hc : twinRoundedRun 8900 100 (660169193871,660169194975) = (660169119728,660169120841) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 8900 100 (660169193871,660169194975) (bracket8900)

theorem bracket9100 : TwinProductBracket 1000000000000 9100 (660169030787,660169031911) := by
  have hc : twinRoundedRun 9000 100 (660169119728,660169120841) = (660169030787,660169031911) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 9000 100 (660169119728,660169120841) (bracket9000)

theorem bracket9200 : TwinProductBracket 1000000000000 9200 (660168936166,660168937302) := by
  have hc : twinRoundedRun 9100 100 (660169030787,660169031911) = (660168936166,660168937302) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 9100 100 (660169030787,660169031911) (bracket9100)

theorem bracket9300 : TwinProductBracket 1000000000000 9300 (660168851236,660168852383) := by
  have hc : twinRoundedRun 9200 100 (660168936166,660168937302) = (660168851236,660168852383) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 9200 100 (660168936166,660168937302) (bracket9200)

theorem bracket9400 : TwinProductBracket 1000000000000 9400 (660168768159,660168769317) := by
  have hc : twinRoundedRun 9300 100 (660168851236,660168852383) = (660168768159,660168769317) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 9300 100 (660168851236,660168852383) (bracket9300)

theorem bracket9500 : TwinProductBracket 1000000000000 9500 (660168657202,660168658375) := by
  have hc : twinRoundedRun 9400 100 (660168768159,660168769317) = (660168657202,660168658375) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 9400 100 (660168768159,660168769317) (bracket9400)

theorem bracket9600 : TwinProductBracket 1000000000000 9600 (660168606425,660168607605) := by
  have hc : twinRoundedRun 9500 100 (660168657202,660168658375) = (660168606425,660168607605) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 9500 100 (660168657202,660168658375) (bracket9500)

theorem bracket9700 : TwinProductBracket 1000000000000 9700 (660168514178,660168515371) := by
  have hc : twinRoundedRun 9600 100 (660168606425,660168607605) = (660168514178,660168515371) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 9600 100 (660168606425,660168607605) (bracket9600)

theorem bracket9800 : TwinProductBracket 1000000000000 9800 (660168437835,660168439039) := by
  have hc : twinRoundedRun 9700 100 (660168514178,660168515371) = (660168437835,660168439039) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 9700 100 (660168514178,660168515371) (bracket9700)

theorem bracket9900 : TwinProductBracket 1000000000000 9900 (660168356077,660168357293) := by
  have hc : twinRoundedRun 9800 100 (660168437835,660168439039) = (660168356077,660168357293) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 9800 100 (660168437835,660168439039) (bracket9800)

theorem bracket10000 : TwinProductBracket 1000000000000 10000 (660168295874,660168297099) := by
  have hc : twinRoundedRun 9900 100 (660168356077,660168357293) = (660168295874,660168297099) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 9900 100 (660168356077,660168357293) (bracket9900)

theorem bracket10100 : TwinProductBracket 1000000000000 10100 (660168224086,660168225322) := by
  have hc : twinRoundedRun 10000 100 (660168295874,660168297099) = (660168224086,660168225322) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 10000 100 (660168295874,660168297099) (bracket10000)

theorem bracket10200 : TwinProductBracket 1000000000000 10200 (660168147192,660168148440) := by
  have hc : twinRoundedRun 10100 100 (660168224086,660168225322) = (660168147192,660168148440) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 10100 100 (660168224086,660168225322) (bracket10100)

theorem bracket10300 : TwinProductBracket 1000000000000 10300 (660168084381,660168085639) := by
  have hc : twinRoundedRun 10200 100 (660168147192,660168148440) = (660168084381,660168085639) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 10200 100 (660168147192,660168148440) (bracket10200)

theorem bracket10400 : TwinProductBracket 1000000000000 10400 (660168010284,660168011554) := by
  have hc : twinRoundedRun 10300 100 (660168084381,660168085639) = (660168010284,660168011554) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 10300 100 (660168084381,660168085639) (bracket10300)

theorem bracket10500 : TwinProductBracket 1000000000000 10500 (660167949909,660167951189) := by
  have hc : twinRoundedRun 10400 100 (660168010284,660168011554) = (660167949909,660167951189) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 10400 100 (660168010284,660168011554) (bracket10400)

theorem bracket10600 : TwinProductBracket 1000000000000 10600 (660167902429,660167903717) := by
  have hc : twinRoundedRun 10500 100 (660167949909,660167951189) = (660167902429,660167903717) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 10500 100 (660167949909,660167951189) (bracket10500)

theorem bracket10700 : TwinProductBracket 1000000000000 10700 (660167832492,660167833792) := by
  have hc : twinRoundedRun 10600 100 (660167902429,660167903717) = (660167832492,660167833792) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 10600 100 (660167902429,660167903717) (bracket10600)

theorem bracket10800 : TwinProductBracket 1000000000000 10800 (660167769621,660167770932) := by
  have hc : twinRoundedRun 10700 100 (660167832492,660167833792) = (660167769621,660167770932) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 10700 100 (660167832492,660167833792) (bracket10700)

theorem bracket10900 : TwinProductBracket 1000000000000 10900 (660167713650,660167714971) := by
  have hc : twinRoundedRun 10800 100 (660167769621,660167770932) = (660167713650,660167714971) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 10800 100 (660167769621,660167770932) (bracket10800)

theorem bracket11000 : TwinProductBracket 1000000000000 11000 (660167658604,660167659935) := by
  have hc : twinRoundedRun 10900 100 (660167713650,660167714971) = (660167658604,660167659935) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 10900 100 (660167713650,660167714971) (bracket10900)

theorem bracket11100 : TwinProductBracket 1000000000000 11100 (660167604616,660167605957) := by
  have hc : twinRoundedRun 11000 100 (660167658604,660167659935) = (660167604616,660167605957) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 11000 100 (660167658604,660167659935) (bracket11000)

theorem bracket11200 : TwinProductBracket 1000000000000 11200 (660167546203,660167547555) := by
  have hc : twinRoundedRun 11100 100 (660167604616,660167605957) = (660167546203,660167547555) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 11100 100 (660167604616,660167605957) (bracket11100)

theorem bracket11300 : TwinProductBracket 1000000000000 11300 (660167494122,660167495484) := by
  have hc : twinRoundedRun 11200 100 (660167546203,660167547555) = (660167494122,660167495484) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 11200 100 (660167546203,660167547555) (bracket11200)

theorem bracket11400 : TwinProductBracket 1000000000000 11400 (660167442886,660167444258) := by
  have hc : twinRoundedRun 11300 100 (660167494122,660167495484) = (660167442886,660167444258) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 11300 100 (660167494122,660167495484) (bracket11300)

theorem bracket11500 : TwinProductBracket 1000000000000 11500 (660167387575,660167388958) := by
  have hc : twinRoundedRun 11400 100 (660167442886,660167444258) = (660167387575,660167388958) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 11400 100 (660167442886,660167444258) (bracket11400)

theorem bracket11600 : TwinProductBracket 1000000000000 11600 (660167343071,660167344463) := by
  have hc : twinRoundedRun 11500 100 (660167387575,660167388958) = (660167343071,660167344463) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 11500 100 (660167387575,660167388958) (bracket11500)

theorem bracket11700 : TwinProductBracket 1000000000000 11700 (660167304207,660167305607) := by
  have hc : twinRoundedRun 11600 100 (660167343071,660167344463) = (660167304207,660167305607) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 11600 100 (660167343071,660167344463) (bracket11600)

theorem bracket11800 : TwinProductBracket 1000000000000 11800 (660167261152,660167262561) := by
  have hc : twinRoundedRun 11700 100 (660167304207,660167305607) = (660167261152,660167262561) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 11700 100 (660167304207,660167305607) (bracket11700)

theorem bracket11900 : TwinProductBracket 1000000000000 11900 (660167204629,660167206050) := by
  have hc : twinRoundedRun 11800 100 (660167261152,660167262561) = (660167204629,660167206050) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 11800 100 (660167261152,660167262561) (bracket11800)

theorem bracket12000 : TwinProductBracket 1000000000000 12000 (660167144471,660167145905) := by
  have hc : twinRoundedRun 11900 100 (660167204629,660167206050) = (660167144471,660167145905) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 11900 100 (660167204629,660167206050) (bracket11900)

theorem bracket12100 : TwinProductBracket 1000000000000 12100 (660167103524,660167104967) := by
  have hc : twinRoundedRun 12000 100 (660167144471,660167145905) = (660167103524,660167104967) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 12000 100 (660167144471,660167145905) (bracket12000)

theorem bracket12200 : TwinProductBracket 1000000000000 12200 (660167054220,660167055674) := by
  have hc : twinRoundedRun 12100 100 (660167103524,660167104967) = (660167054220,660167055674) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 12100 100 (660167103524,660167104967) (bracket12100)

theorem bracket12300 : TwinProductBracket 1000000000000 12300 (660167001417,660167002883) := by
  have hc : twinRoundedRun 12200 100 (660167054220,660167055674) = (660167001417,660167002883) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 12200 100 (660167054220,660167055674) (bracket12200)

theorem bracket12400 : TwinProductBracket 1000000000000 12400 (660166962460,660166963935) := by
  have hc : twinRoundedRun 12300 100 (660167001417,660167002883) = (660166962460,660166963935) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 12300 100 (660167001417,660167002883) (bracket12300)

theorem bracket12500 : TwinProductBracket 1000000000000 12500 (660166907076,660166908564) := by
  have hc : twinRoundedRun 12400 100 (660166962460,660166963935) = (660166907076,660166908564) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 12400 100 (660166962460,660166963935) (bracket12400)

theorem bracket12600 : TwinProductBracket 1000000000000 12600 (660166856732,660166858232) := by
  have hc : twinRoundedRun 12500 100 (660166907076,660166908564) = (660166856732,660166858232) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 12500 100 (660166907076,660166908564) (bracket12500)

theorem bracket12700 : TwinProductBracket 1000000000000 12700 (660166807171,660166808683) := by
  have hc : twinRoundedRun 12600 100 (660166856732,660166858232) = (660166807171,660166808683) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 12600 100 (660166856732,660166858232) (bracket12600)

theorem bracket12800 : TwinProductBracket 1000000000000 12800 (660166766555,660166768077) := by
  have hc : twinRoundedRun 12700 100 (660166807171,660166808683) = (660166766555,660166768077) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 12700 100 (660166807171,660166808683) (bracket12700)

theorem bracket12900 : TwinProductBracket 1000000000000 12900 (660166730566,660166732097) := by
  have hc : twinRoundedRun 12800 100 (660166766555,660166768077) = (660166730566,660166732097) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 12800 100 (660166766555,660166768077) (bracket12800)

theorem bracket13000 : TwinProductBracket 1000000000000 13000 (660166683272,660166684815) := by
  have hc : twinRoundedRun 12900 100 (660166730566,660166732097) = (660166683272,660166684815) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 12900 100 (660166730566,660166732097) (bracket12900)

theorem bracket13100 : TwinProductBracket 1000000000000 13100 (660166640550,660166642104) := by
  have hc : twinRoundedRun 13000 100 (660166683272,660166684815) = (660166640550,660166642104) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 13000 100 (660166683272,660166684815) (bracket13000)

theorem bracket13200 : TwinProductBracket 1000000000000 13200 (660166594722,660166596288) := by
  have hc : twinRoundedRun 13100 100 (660166640550,660166642104) = (660166594722,660166596288) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 13100 100 (660166640550,660166642104) (bracket13100)

theorem bracket13300 : TwinProductBracket 1000000000000 13300 (660166560881,660166562456) := by
  have hc : twinRoundedRun 13200 100 (660166594722,660166596288) = (660166560881,660166562456) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 13200 100 (660166594722,660166596288) (bracket13200)

theorem bracket13400 : TwinProductBracket 1000000000000 13400 (660166523829,660166525414) := by
  have hc : twinRoundedRun 13300 100 (660166560881,660166562456) = (660166523829,660166525414) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 13300 100 (660166560881,660166562456) (bracket13300)

theorem bracket13500 : TwinProductBracket 1000000000000 13500 (660166483698,660166485294) := by
  have hc : twinRoundedRun 13400 100 (660166523829,660166525414) = (660166483698,660166485294) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 13400 100 (660166523829,660166525414) (bracket13400)

theorem bracket13600 : TwinProductBracket 1000000000000 13600 (660166454955,660166456559) := by
  have hc : twinRoundedRun 13500 100 (660166483698,660166485294) = (660166454955,660166456559) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 13500 100 (660166483698,660166485294) (bracket13500)

theorem bracket13700 : TwinProductBracket 1000000000000 13700 (660166412497,660166414113) := by
  have hc : twinRoundedRun 13600 100 (660166454955,660166456559) = (660166412497,660166414113) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 13600 100 (660166454955,660166456559) (bracket13600)

theorem bracket13800 : TwinProductBracket 1000000000000 13800 (660166370579,660166372207) := by
  have hc : twinRoundedRun 13700 100 (660166412497,660166414113) = (660166370579,660166372207) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 13700 100 (660166412497,660166414113) (bracket13700)

theorem bracket13900 : TwinProductBracket 1000000000000 13900 (660166339611,660166341248) := by
  have hc : twinRoundedRun 13800 100 (660166370579,660166372207) = (660166339611,660166341248) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 13800 100 (660166370579,660166372207) (bracket13800)

theorem bracket14000 : TwinProductBracket 1000000000000 14000 (660166302227,660166303875) := by
  have hc : twinRoundedRun 13900 100 (660166339611,660166341248) = (660166302227,660166303875) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 13900 100 (660166339611,660166341248) (bracket13900)

theorem bracket14100 : TwinProductBracket 1000000000000 14100 (660166268779,660166270437) := by
  have hc : twinRoundedRun 14000 100 (660166302227,660166303875) = (660166268779,660166270437) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 14000 100 (660166302227,660166303875) (bracket14000)

theorem bracket14200 : TwinProductBracket 1000000000000 14200 (660166242421,660166244087) := by
  have hc : twinRoundedRun 14100 100 (660166268779,660166270437) = (660166242421,660166244087) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 14100 100 (660166268779,660166270437) (bracket14100)

theorem bracket14300 : TwinProductBracket 1000000000000 14300 (660166219655,660166221328) := by
  have hc : twinRoundedRun 14200 100 (660166242421,660166244087) = (660166219655,660166221328) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 14200 100 (660166242421,660166244087) (bracket14200)

theorem bracket14400 : TwinProductBracket 1000000000000 14400 (660166190775,660166192457) := by
  have hc : twinRoundedRun 14300 100 (660166219655,660166221328) = (660166190775,660166192457) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 14300 100 (660166219655,660166221328) (bracket14300)

theorem bracket14500 : TwinProductBracket 1000000000000 14500 (660166152759,660166154453) := by
  have hc : twinRoundedRun 14400 100 (660166190775,660166192457) = (660166152759,660166154453) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 14400 100 (660166190775,660166192457) (bracket14400)

theorem bracket14600 : TwinProductBracket 1000000000000 14600 (660166115325,660166117031) := by
  have hc : twinRoundedRun 14500 100 (660166152759,660166154453) = (660166115325,660166117031) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 14500 100 (660166152759,660166154453) (bracket14500)

theorem bracket14700 : TwinProductBracket 1000000000000 14700 (660166084560,660166086276) := by
  have hc : twinRoundedRun 14600 100 (660166115325,660166117031) = (660166084560,660166086276) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 14600 100 (660166115325,660166117031) (bracket14600)

theorem bracket14800 : TwinProductBracket 1000000000000 14800 (660166042072,660166043802) := by
  have hc : twinRoundedRun 14700 100 (660166084560,660166086276) = (660166042072,660166043802) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 14700 100 (660166084560,660166086276) (bracket14700)

theorem bracket14900 : TwinProductBracket 1000000000000 14900 (660166006167,660166007909) := by
  have hc : twinRoundedRun 14800 100 (660166042072,660166043802) = (660166006167,660166007909) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 14800 100 (660166042072,660166043802) (bracket14800)

theorem bracket15000 : TwinProductBracket 1000000000000 15000 (660165982529,660165984279) := by
  have hc : twinRoundedRun 14900 100 (660166006167,660166007909) = (660165982529,660165984279) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 14900 100 (660166006167,660166007909) (bracket14900)

theorem bracket15100 : TwinProductBracket 1000000000000 15100 (660165956308,660165958067) := by
  have hc : twinRoundedRun 15000 100 (660165982529,660165984279) = (660165956308,660165958067) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 15000 100 (660165982529,660165984279) (bracket15000)

theorem bracket15200 : TwinProductBracket 1000000000000 15200 (660165921781,660165923552) := by
  have hc : twinRoundedRun 15100 100 (660165956308,660165958067) = (660165921781,660165923552) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 15100 100 (660165956308,660165958067) (bracket15100)

theorem bracket15300 : TwinProductBracket 1000000000000 15300 (660165887755,660165889538) := by
  have hc : twinRoundedRun 15200 100 (660165921781,660165923552) = (660165887755,660165889538) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 15200 100 (660165921781,660165923552) (bracket15200)

theorem bracket15400 : TwinProductBracket 1000000000000 15400 (660165854120,660165855915) := by
  have hc : twinRoundedRun 15300 100 (660165887755,660165889538) = (660165854120,660165855915) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 15300 100 (660165887755,660165889538) (bracket15300)

theorem bracket15500 : TwinProductBracket 1000000000000 15500 (660165823694,660165825500) := by
  have hc : twinRoundedRun 15400 100 (660165854120,660165855915) = (660165823694,660165825500) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 15400 100 (660165854120,660165855915) (bracket15400)

theorem bracket15600 : TwinProductBracket 1000000000000 15600 (660165801854,660165803668) := by
  have hc : twinRoundedRun 15500 100 (660165823694,660165825500) = (660165801854,660165803668) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 15500 100 (660165823694,660165825500) (bracket15500)

theorem bracket15700 : TwinProductBracket 1000000000000 15700 (660165766785,660165768612) := by
  have hc : twinRoundedRun 15600 100 (660165801854,660165803668) = (660165766785,660165768612) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 15600 100 (660165801854,660165803668) (bracket15600)

theorem bracket15800 : TwinProductBracket 1000000000000 15800 (660165734871,660165736710) := by
  have hc : twinRoundedRun 15700 100 (660165766785,660165768612) = (660165734871,660165736710) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 15700 100 (660165766785,660165768612) (bracket15700)

theorem bracket15900 : TwinProductBracket 1000000000000 15900 (660165711211,660165713059) := by
  have hc : twinRoundedRun 15800 100 (660165734871,660165736710) = (660165711211,660165713059) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 15800 100 (660165734871,660165736710) (bracket15800)

theorem bracket16000 : TwinProductBracket 1000000000000 16000 (660165685218,660165687076) := by
  have hc : twinRoundedRun 15900 100 (660165711211,660165713059) = (660165685218,660165687076) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 15900 100 (660165711211,660165713059) (bracket15900)

theorem bracket16100 : TwinProductBracket 1000000000000 16100 (660165654490,660165656360) := by
  have hc : twinRoundedRun 16000 100 (660165685218,660165687076) = (660165654490,660165656360) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 16000 100 (660165685218,660165687076) (bracket16000)

theorem bracket16200 : TwinProductBracket 1000000000000 16200 (660165631710,660165633589) := by
  have hc : twinRoundedRun 16100 100 (660165654490,660165656360) = (660165631710,660165633589) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 16100 100 (660165654490,660165656360) (bracket16100)

theorem bracket16300 : TwinProductBracket 1000000000000 16300 (660165611685,660165613572) := by
  have hc : twinRoundedRun 16200 100 (660165631710,660165633589) = (660165611685,660165613572) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 16200 100 (660165631710,660165633589) (bracket16200)

theorem bracket16400 : TwinProductBracket 1000000000000 16400 (660165589441,660165591337) := by
  have hc : twinRoundedRun 16300 100 (660165611685,660165613572) = (660165589441,660165591337) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 16300 100 (660165611685,660165613572) (bracket16300)

theorem bracket16500 : TwinProductBracket 1000000000000 16500 (660165560157,660165562065) := by
  have hc : twinRoundedRun 16400 100 (660165589441,660165591337) = (660165560157,660165562065) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 16400 100 (660165589441,660165591337) (bracket16400)

theorem bracket16600 : TwinProductBracket 1000000000000 16600 (660165543280,660165545195) := by
  have hc : twinRoundedRun 16500 100 (660165560157,660165562065) = (660165543280,660165545195) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 16500 100 (660165560157,660165562065) (bracket16500)

theorem bracket16700 : TwinProductBracket 1000000000000 16700 (660165512317,660165514245) := by
  have hc : twinRoundedRun 16600 100 (660165543280,660165545195) = (660165512317,660165514245) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 16600 100 (660165543280,660165545195) (bracket16600)

theorem bracket16800 : TwinProductBracket 1000000000000 16800 (660165495835,660165497770) := by
  have hc : twinRoundedRun 16700 100 (660165512317,660165514245) = (660165495835,660165497770) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 16700 100 (660165512317,660165514245) (bracket16700)

theorem bracket16900 : TwinProductBracket 1000000000000 16900 (660165474904,660165476848) := by
  have hc : twinRoundedRun 16800 100 (660165495835,660165497770) = (660165474904,660165476848) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 16800 100 (660165495835,660165497770) (bracket16800)

theorem bracket17000 : TwinProductBracket 1000000000000 17000 (660165447312,660165449268) := by
  have hc : twinRoundedRun 16900 100 (660165474904,660165476848) = (660165447312,660165449268) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 16900 100 (660165474904,660165476848) (bracket16900)

theorem bracket17100 : TwinProductBracket 1000000000000 17100 (660165422319,660165424286) := by
  have hc : twinRoundedRun 17000 100 (660165447312,660165449268) = (660165422319,660165424286) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 17000 100 (660165447312,660165449268) (bracket17000)

theorem bracket17200 : TwinProductBracket 1000000000000 17200 (660165402116,660165404092) := by
  have hc : twinRoundedRun 17100 100 (660165422319,660165424286) = (660165402116,660165404092) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 17100 100 (660165422319,660165424286) (bracket17100)

theorem bracket17300 : TwinProductBracket 1000000000000 17300 (660165382137,660165384122) := by
  have hc : twinRoundedRun 17200 100 (660165402116,660165404092) = (660165382137,660165384122) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 17200 100 (660165402116,660165404092) (bracket17200)

theorem bracket17400 : TwinProductBracket 1000000000000 17400 (660165355829,660165357826) := by
  have hc : twinRoundedRun 17300 100 (660165382137,660165384122) = (660165355829,660165357826) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 17300 100 (660165382137,660165384122) (bracket17300)

theorem bracket17500 : TwinProductBracket 1000000000000 17500 (660165327655,660165329665) := by
  have hc : twinRoundedRun 17400 100 (660165355829,660165357826) = (660165327655,660165329665) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 17400 100 (660165355829,660165357826) (bracket17400)

theorem bracket17600 : TwinProductBracket 1000000000000 17600 (660165306241,660165308261) := by
  have hc : twinRoundedRun 17500 100 (660165327655,660165329665) = (660165306241,660165308261) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 17500 100 (660165327655,660165329665) (bracket17500)

theorem bracket17700 : TwinProductBracket 1000000000000 17700 (660165289285,660165291313) := by
  have hc : twinRoundedRun 17600 100 (660165306241,660165308261) = (660165289285,660165291313) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 17600 100 (660165306241,660165308261) (bracket17600)

theorem bracket17800 : TwinProductBracket 1000000000000 17800 (660165268327,660165270365) := by
  have hc : twinRoundedRun 17700 100 (660165289285,660165291313) = (660165268327,660165270365) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 17700 100 (660165289285,660165291313) (bracket17700)

theorem bracket17900 : TwinProductBracket 1000000000000 17900 (660165251745,660165253791) := by
  have hc : twinRoundedRun 17800 100 (660165268327,660165270365) = (660165251745,660165253791) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 17800 100 (660165268327,660165270365) (bracket17800)

theorem bracket18000 : TwinProductBracket 1000000000000 18000 (660165223040,660165225100) := by
  have hc : twinRoundedRun 17900 100 (660165251745,660165253791) = (660165223040,660165225100) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 17900 100 (660165251745,660165253791) (bracket17900)

theorem bracket18100 : TwinProductBracket 1000000000000 18100 (660165202787,660165204857) := by
  have hc : twinRoundedRun 18000 100 (660165223040,660165225100) = (660165202787,660165204857) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 18000 100 (660165223040,660165225100) (bracket18000)

theorem bracket18200 : TwinProductBracket 1000000000000 18200 (660165180737,660165182818) := by
  have hc : twinRoundedRun 18100 100 (660165202787,660165204857) = (660165180737,660165182818) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 18100 100 (660165202787,660165204857) (bracket18100)

theorem bracket18300 : TwinProductBracket 1000000000000 18300 (660165158919,660165161011) := by
  have hc : twinRoundedRun 18200 100 (660165180737,660165182818) = (660165158919,660165161011) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 18200 100 (660165180737,660165182818) (bracket18200)

theorem bracket18400 : TwinProductBracket 1000000000000 18400 (660165137327,660165139430) := by
  have hc : twinRoundedRun 18300 100 (660165158919,660165161011) = (660165137327,660165139430) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 18300 100 (660165158919,660165161011) (bracket18300)

theorem bracket18500 : TwinProductBracket 1000000000000 18500 (660165115974,660165118088) := by
  have hc : twinRoundedRun 18400 100 (660165137327,660165139430) = (660165115974,660165118088) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 18400 100 (660165137327,660165139430) (bracket18400)

theorem bracket18600 : TwinProductBracket 1000000000000 18600 (660165096774,660165098898) := by
  have hc : twinRoundedRun 18500 100 (660165115974,660165118088) = (660165096774,660165098898) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 18500 100 (660165115974,660165118088) (bracket18500)

theorem bracket18700 : TwinProductBracket 1000000000000 18700 (660165085395,660165087525) := by
  have hc : twinRoundedRun 18600 100 (660165096774,660165098898) = (660165085395,660165087525) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 18600 100 (660165096774,660165098898) (bracket18600)

theorem bracket18800 : TwinProductBracket 1000000000000 18800 (660165064734,660165066875) := by
  have hc : twinRoundedRun 18700 100 (660165085395,660165087525) = (660165064734,660165066875) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 18700 100 (660165085395,660165087525) (bracket18700)

theorem bracket18900 : TwinProductBracket 1000000000000 18900 (660165055444,660165057590) := by
  have hc : twinRoundedRun 18800 100 (660165064734,660165066875) = (660165055444,660165057590) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 18800 100 (660165064734,660165066875) (bracket18800)

theorem bracket19000 : TwinProductBracket 1000000000000 19000 (660165040716,660165042870) := by
  have hc : twinRoundedRun 18900 100 (660165055444,660165057590) = (660165040716,660165042870) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 18900 100 (660165055444,660165057590) (bracket18900)

theorem bracket19100 : TwinProductBracket 1000000000000 19100 (660165020695,660165022860) := by
  have hc : twinRoundedRun 19000 100 (660165040716,660165042870) = (660165020695,660165022860) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 19000 100 (660165040716,660165042870) (bracket19000)

theorem bracket19200 : TwinProductBracket 1000000000000 19200 (660165008095,660165010267) := by
  have hc : twinRoundedRun 19100 100 (660165020695,660165022860) = (660165008095,660165010267) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 19100 100 (660165020695,660165022860) (bracket19100)

theorem bracket19300 : TwinProductBracket 1000000000000 19300 (660164988473,660164990656) := by
  have hc : twinRoundedRun 19200 100 (660165008095,660165010267) = (660164988473,660164990656) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 19200 100 (660165008095,660165010267) (bracket19200)

theorem bracket19400 : TwinProductBracket 1000000000000 19400 (660164972602,660164974794) := by
  have hc : twinRoundedRun 19300 100 (660164988473,660164990656) = (660164972602,660164974794) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 19300 100 (660164988473,660164990656) (bracket19300)

theorem bracket19500 : TwinProductBracket 1000000000000 19500 (660164944661,660164946869) := by
  have hc : twinRoundedRun 19400 100 (660164972602,660164974794) = (660164944661,660164946869) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 19400 100 (660164972602,660164974794) (bracket19400)

theorem bracket19600 : TwinProductBracket 1000000000000 19600 (660164925656,660164927875) := by
  have hc : twinRoundedRun 19500 100 (660164944661,660164946869) = (660164925656,660164927875) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 19500 100 (660164944661,660164946869) (bracket19500)

theorem bracket19700 : TwinProductBracket 1000000000000 19700 (660164913698,660164915924) := by
  have hc : twinRoundedRun 19600 100 (660164925656,660164927875) = (660164913698,660164915924) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 19600 100 (660164925656,660164927875) (bracket19600)

theorem bracket19800 : TwinProductBracket 1000000000000 19800 (660164896763,660164898999) := by
  have hc : twinRoundedRun 19700 100 (660164913698,660164915924) = (660164896763,660164898999) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 19700 100 (660164913698,660164915924) (bracket19700)

theorem bracket19900 : TwinProductBracket 1000000000000 19900 (660164879999,660164882245) := by
  have hc : twinRoundedRun 19800 100 (660164896763,660164898999) = (660164879999,660164882245) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 19800 100 (660164896763,660164898999) (bracket19800)

theorem bracket20000 : TwinProductBracket 1000000000000 20000 (660164860100,660164862358) := by
  have hc : twinRoundedRun 19900 100 (660164879999,660164882245) = (660164860100,660164862358) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 19900 100 (660164879999,660164882245) (bracket19900)

theorem bracket20100 : TwinProductBracket 1000000000000 20100 (660164845308,660164847575) := by
  have hc : twinRoundedRun 20000 100 (660164860100,660164862358) = (660164845308,660164847575) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 20000 100 (660164860100,660164862358) (bracket20000)

theorem bracket20200 : TwinProductBracket 1000000000000 20200 (660164824140,660164826420) := by
  have hc : twinRoundedRun 20100 100 (660164845308,660164847575) = (660164824140,660164826420) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 20100 100 (660164845308,660164847575) (bracket20100)

theorem bracket20300 : TwinProductBracket 1000000000000 20300 (660164809643,660164811932) := by
  have hc : twinRoundedRun 20200 100 (660164824140,660164826420) = (660164809643,660164811932) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 20200 100 (660164824140,660164826420) (bracket20200)

theorem bracket20400 : TwinProductBracket 1000000000000 20400 (660164790521,660164792822) := by
  have hc : twinRoundedRun 20300 100 (660164809643,660164811932) = (660164790521,660164792822) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 20300 100 (660164809643,660164811932) (bracket20300)

theorem bracket20500 : TwinProductBracket 1000000000000 20500 (660164777883,660164780192) := by
  have hc : twinRoundedRun 20400 100 (660164790521,660164792822) = (660164777883,660164780192) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 20400 100 (660164790521,660164792822) (bracket20400)

theorem bracket20600 : TwinProductBracket 1000000000000 20600 (660164762241,660164764560) := by
  have hc : twinRoundedRun 20500 100 (660164777883,660164780192) = (660164762241,660164764560) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 20500 100 (660164777883,660164780192) (bracket20500)

theorem bracket20700 : TwinProductBracket 1000000000000 20700 (660164751401,660164753727) := by
  have hc : twinRoundedRun 20600 100 (660164762241,660164764560) = (660164751401,660164753727) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 20600 100 (660164762241,660164764560) (bracket20600)

theorem bracket20800 : TwinProductBracket 1000000000000 20800 (660164732987,660164735325) := by
  have hc : twinRoundedRun 20700 100 (660164751401,660164753727) = (660164732987,660164735325) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 20700 100 (660164751401,660164753727) (bracket20700)

theorem bracket20900 : TwinProductBracket 1000000000000 20900 (660164719330,660164721677) := by
  have hc : twinRoundedRun 20800 100 (660164732987,660164735325) = (660164719330,660164721677) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 20800 100 (660164732987,660164735325) (bracket20800)

theorem bracket21000 : TwinProductBracket 1000000000000 21000 (660164705784,660164708140) := by
  have hc : twinRoundedRun 20900 100 (660164719330,660164721677) = (660164705784,660164708140) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 20900 100 (660164719330,660164721677) (bracket20900)

theorem bracket21100 : TwinProductBracket 1000000000000 21100 (660164689367,660164691734) := by
  have hc : twinRoundedRun 21000 100 (660164705784,660164708140) = (660164689367,660164691734) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 21000 100 (660164705784,660164708140) (bracket21000)

theorem bracket21200 : TwinProductBracket 1000000000000 21200 (660164670181,660164672561) := by
  have hc : twinRoundedRun 21100 100 (660164689367,660164691734) = (660164670181,660164672561) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 21100 100 (660164689367,660164691734) (bracket21100)

theorem bracket21300 : TwinProductBracket 1000000000000 21300 (660164659940,660164662327) := by
  have hc : twinRoundedRun 21200 100 (660164670181,660164672561) = (660164659940,660164662327) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 21200 100 (660164670181,660164672561) (bracket21200)

theorem bracket21400 : TwinProductBracket 1000000000000 21400 (660164644008,660164646406) := by
  have hc : twinRoundedRun 21300 100 (660164659940,660164662327) = (660164644008,660164646406) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 21300 100 (660164659940,660164662327) (bracket21300)

theorem bracket21500 : TwinProductBracket 1000000000000 21500 (660164629663,660164632071) := by
  have hc : twinRoundedRun 21400 100 (660164644008,660164646406) = (660164629663,660164632071) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 21400 100 (660164644008,660164646406) (bracket21400)

theorem bracket21600 : TwinProductBracket 1000000000000 21600 (660164611180,660164613601) := by
  have hc : twinRoundedRun 21500 100 (660164629663,660164632071) = (660164611180,660164613601) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 21500 100 (660164629663,660164632071) (bracket21500)

theorem bracket21700 : TwinProductBracket 1000000000000 21700 (660164598487,660164600917) := by
  have hc : twinRoundedRun 21600 100 (660164611180,660164613601) = (660164598487,660164600917) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 21600 100 (660164611180,660164613601) (bracket21600)

theorem bracket21800 : TwinProductBracket 1000000000000 21800 (660164583130,660164585571) := by
  have hc : twinRoundedRun 21700 100 (660164598487,660164600917) = (660164583130,660164585571) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 21700 100 (660164598487,660164600917) (bracket21700)

theorem bracket21900 : TwinProductBracket 1000000000000 21900 (660164567911,660164570363) := by
  have hc : twinRoundedRun 21800 100 (660164583130,660164585571) = (660164567911,660164570363) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 21800 100 (660164583130,660164585571) (bracket21800)

theorem bracket22000 : TwinProductBracket 1000000000000 22000 (660164556951,660164559411) := by
  have hc : twinRoundedRun 21900 100 (660164567911,660164570363) = (660164556951,660164559411) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 21900 100 (660164567911,660164570363) (bracket21900)

theorem bracket22100 : TwinProductBracket 1000000000000 22100 (660164539294,660164541767) := by
  have hc : twinRoundedRun 22000 100 (660164556951,660164559411) = (660164539294,660164541767) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 22000 100 (660164556951,660164559411) (bracket22000)

theorem bracket22200 : TwinProductBracket 1000000000000 22200 (660164523137,660164525622) := by
  have hc : twinRoundedRun 22100 100 (660164539294,660164541767) = (660164523137,660164525622) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 22100 100 (660164539294,660164541767) (bracket22100)

theorem bracket22300 : TwinProductBracket 1000000000000 22300 (660164511149,660164513643) := by
  have hc : twinRoundedRun 22200 100 (660164523137,660164525622) = (660164511149,660164513643) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 22200 100 (660164523137,660164525622) (bracket22200)

theorem bracket22400 : TwinProductBracket 1000000000000 22400 (660164499256,660164501759) := by
  have hc : twinRoundedRun 22300 100 (660164511149,660164513643) = (660164499256,660164501759) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 22300 100 (660164511149,660164513643) (bracket22300)

theorem bracket22500 : TwinProductBracket 1000000000000 22500 (660164488774,660164491285) := by
  have hc : twinRoundedRun 22400 100 (660164499256,660164501759) = (660164488774,660164491285) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 22400 100 (660164499256,660164501759) (bracket22400)

theorem bracket22600 : TwinProductBracket 1000000000000 22600 (660164477077,660164479597) := by
  have hc : twinRoundedRun 22500 100 (660164488774,660164491285) = (660164477077,660164479597) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 22500 100 (660164488774,660164491285) (bracket22500)

theorem bracket22700 : TwinProductBracket 1000000000000 22700 (660164461634,660164464166) := by
  have hc : twinRoundedRun 22600 100 (660164477077,660164479597) = (660164461634,660164464166) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 22600 100 (660164477077,660164479597) (bracket22600)

theorem bracket22800 : TwinProductBracket 1000000000000 22800 (660164447594,660164450137) := by
  have hc : twinRoundedRun 22700 100 (660164461634,660164464166) = (660164447594,660164450137) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 22700 100 (660164461634,660164464166) (bracket22700)

theorem bracket22900 : TwinProductBracket 1000000000000 22900 (660164437468,660164440019) := by
  have hc : twinRoundedRun 22800 100 (660164447594,660164450137) = (660164437468,660164440019) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 22800 100 (660164447594,660164450137) (bracket22800)

theorem bracket23000 : TwinProductBracket 1000000000000 23000 (660164426177,660164428737) := by
  have hc : twinRoundedRun 22900 100 (660164437468,660164440019) = (660164426177,660164428737) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 22900 100 (660164437468,660164440019) (bracket22900)

theorem bracket23100 : TwinProductBracket 1000000000000 23100 (660164406283,660164408859) := by
  have hc : twinRoundedRun 23000 100 (660164426177,660164428737) = (660164406283,660164408859) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 23000 100 (660164426177,660164428737) (bracket23000)

theorem bracket23200 : TwinProductBracket 1000000000000 23200 (660164396433,660164399017) := by
  have hc : twinRoundedRun 23100 100 (660164406283,660164408859) = (660164396433,660164399017) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 23100 100 (660164406283,660164408859) (bracket23100)

theorem bracket23300 : TwinProductBracket 1000000000000 23300 (660164384216,660164386810) := by
  have hc : twinRoundedRun 23200 100 (660164396433,660164399017) = (660164384216,660164386810) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 23200 100 (660164396433,660164399017) (bracket23200)

theorem bracket23400 : TwinProductBracket 1000000000000 23400 (660164373312,660164375915) := by
  have hc : twinRoundedRun 23300 100 (660164384216,660164386810) = (660164373312,660164375915) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 23300 100 (660164384216,660164386810) (bracket23300)

theorem bracket23500 : TwinProductBracket 1000000000000 23500 (660164366108,660164368717) := by
  have hc : twinRoundedRun 23400 100 (660164373312,660164375915) = (660164366108,660164368717) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 23400 100 (660164373312,660164375915) (bracket23400)

theorem bracket23600 : TwinProductBracket 1000000000000 23600 (660164351825,660164354446) := by
  have hc : twinRoundedRun 23500 100 (660164366108,660164368717) = (660164351825,660164354446) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 23500 100 (660164366108,660164368717) (bracket23500)

theorem bracket23700 : TwinProductBracket 1000000000000 23700 (660164337651,660164340284) := by
  have hc : twinRoundedRun 23600 100 (660164351825,660164354446) = (660164337651,660164340284) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 23600 100 (660164351825,660164354446) (bracket23600)

theorem bracket23800 : TwinProductBracket 1000000000000 23800 (660164327116,660164329758) := by
  have hc : twinRoundedRun 23700 100 (660164337651,660164340284) = (660164327116,660164329758) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 23700 100 (660164337651,660164340284) (bracket23700)

theorem bracket23900 : TwinProductBracket 1000000000000 23900 (660164312025,660164314680) := by
  have hc : twinRoundedRun 23800 100 (660164327116,660164329758) = (660164312025,660164314680) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 23800 100 (660164327116,660164329758) (bracket23800)

theorem bracket24000 : TwinProductBracket 1000000000000 24000 (660164301661,660164304325) := by
  have hc : twinRoundedRun 23900 100 (660164312025,660164314680) = (660164301661,660164304325) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 23900 100 (660164312025,660164314680) (bracket23900)

theorem bracket24100 : TwinProductBracket 1000000000000 24100 (660164286814,660164289491) := by
  have hc : twinRoundedRun 24000 100 (660164301661,660164304325) = (660164286814,660164289491) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 24000 100 (660164301661,660164304325) (bracket24000)

theorem bracket24200 : TwinProductBracket 1000000000000 24200 (660164273214,660164275903) := by
  have hc : twinRoundedRun 24100 100 (660164286814,660164289491) = (660164273214,660164275903) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 24100 100 (660164286814,660164289491) (bracket24100)

theorem bracket24300 : TwinProductBracket 1000000000000 24300 (660164265345,660164268041) := by
  have hc : twinRoundedRun 24200 100 (660164273214,660164275903) = (660164265345,660164268041) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 24200 100 (660164273214,660164275903) (bracket24200)

theorem bracket24400 : TwinProductBracket 1000000000000 24400 (660164256439,660164259143) := by
  have hc : twinRoundedRun 24300 100 (660164265345,660164268041) = (660164256439,660164259143) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 24300 100 (660164265345,660164268041) (bracket24300)

theorem bracket24500 : TwinProductBracket 1000000000000 24500 (660164245386,660164248100) := by
  have hc : twinRoundedRun 24400 100 (660164256439,660164259143) = (660164245386,660164248100) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 24400 100 (660164256439,660164259143) (bracket24400)

theorem bracket24600 : TwinProductBracket 1000000000000 24600 (660164236614,660164239336) := by
  have hc : twinRoundedRun 24500 100 (660164245386,660164248100) = (660164236614,660164239336) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 24500 100 (660164245386,660164248100) (bracket24500)

theorem bracket24700 : TwinProductBracket 1000000000000 24700 (660164226839,660164229570) := by
  have hc : twinRoundedRun 24600 100 (660164236614,660164239336) = (660164226839,660164229570) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 24600 100 (660164236614,660164239336) (bracket24600)

theorem bracket24800 : TwinProductBracket 1000000000000 24800 (660164218220,660164220959) := by
  have hc : twinRoundedRun 24700 100 (660164226839,660164229570) = (660164218220,660164220959) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 24700 100 (660164226839,660164229570) (bracket24700)

theorem bracket24900 : TwinProductBracket 1000000000000 24900 (660164209663,660164212410) := by
  have hc : twinRoundedRun 24800 100 (660164218220,660164220959) = (660164209663,660164212410) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 24800 100 (660164218220,660164220959) (bracket24800)

theorem bracket25000 : TwinProductBracket 1000000000000 25000 (660164197989,660164200747) := by
  have hc : twinRoundedRun 24900 100 (660164209663,660164212410) = (660164197989,660164200747) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 24900 100 (660164209663,660164212410) (bracket24900)

theorem bracket25100 : TwinProductBracket 1000000000000 25100 (660164189569,660164192335) := by
  have hc : twinRoundedRun 25000 100 (660164197989,660164200747) = (660164189569,660164192335) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 25000 100 (660164197989,660164200747) (bracket25000)

theorem bracket25200 : TwinProductBracket 1000000000000 25200 (660164178080,660164180857) := by
  have hc : twinRoundedRun 25100 100 (660164189569,660164192335) = (660164178080,660164180857) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 25100 100 (660164189569,660164192335) (bracket25100)

theorem bracket25300 : TwinProductBracket 1000000000000 25300 (660164170822,660164173606) := by
  have hc : twinRoundedRun 25200 100 (660164178080,660164180857) = (660164170822,660164173606) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 25200 100 (660164178080,660164180857) (bracket25200)

theorem bracket25400 : TwinProductBracket 1000000000000 25400 (660164158476,660164161272) := by
  have hc : twinRoundedRun 25300 100 (660164170822,660164173606) = (660164158476,660164161272) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 25300 100 (660164170822,660164173606) (bracket25300)

theorem bracket25500 : TwinProductBracket 1000000000000 25500 (660164148273,660164151079) := by
  have hc : twinRoundedRun 25400 100 (660164158476,660164161272) = (660164148273,660164151079) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 25400 100 (660164158476,660164161272) (bracket25400)

theorem bracket25600 : TwinProductBracket 1000000000000 25600 (660164140184,660164142998) := by
  have hc : twinRoundedRun 25500 100 (660164148273,660164151079) = (660164140184,660164142998) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 25500 100 (660164148273,660164151079) (bracket25500)

theorem bracket25700 : TwinProductBracket 1000000000000 25700 (660164128129,660164130955) := by
  have hc : twinRoundedRun 25600 100 (660164140184,660164142998) = (660164128129,660164130955) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 25600 100 (660164140184,660164142998) (bracket25600)

theorem bracket25800 : TwinProductBracket 1000000000000 25800 (660164118168,660164121004) := by
  have hc : twinRoundedRun 25700 100 (660164128129,660164130955) = (660164118168,660164121004) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 25700 100 (660164128129,660164130955) (bracket25700)

theorem bracket25900 : TwinProductBracket 1000000000000 25900 (660164110258,660164113102) := by
  have hc : twinRoundedRun 25800 100 (660164118168,660164121004) = (660164110258,660164113102) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 25800 100 (660164118168,660164121004) (bracket25800)

theorem bracket26000 : TwinProductBracket 1000000000000 26000 (660164098487,660164101343) := by
  have hc : twinRoundedRun 25900 100 (660164110258,660164113102) = (660164098487,660164101343) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 25900 100 (660164110258,660164113102) (bracket25900)

theorem bracket26100 : TwinProductBracket 1000000000000 26100 (660164090695,660164093559) := by
  have hc : twinRoundedRun 26000 100 (660164098487,660164101343) = (660164090695,660164093559) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 26000 100 (660164098487,660164101343) (bracket26000)

theorem bracket26200 : TwinProductBracket 1000000000000 26200 (660164080067,660164082942) := by
  have hc : twinRoundedRun 26100 100 (660164090695,660164093559) = (660164080067,660164082942) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 26100 100 (660164090695,660164093559) (bracket26100)

theorem bracket26300 : TwinProductBracket 1000000000000 26300 (660164069521,660164072407) := by
  have hc : twinRoundedRun 26200 100 (660164080067,660164082942) = (660164069521,660164072407) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 26200 100 (660164080067,660164082942) (bracket26200)

theorem bracket26400 : TwinProductBracket 1000000000000 26400 (660164060010,660164062906) := by
  have hc : twinRoundedRun 26300 100 (660164069521,660164072407) = (660164060010,660164062906) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 26300 100 (660164069521,660164072407) (bracket26300)

theorem bracket26500 : TwinProductBracket 1000000000000 26500 (660164050567,660164053473) := by
  have hc : twinRoundedRun 26400 100 (660164060010,660164062906) = (660164050567,660164053473) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 26400 100 (660164060010,660164062906) (bracket26400)

theorem bracket26600 : TwinProductBracket 1000000000000 26600 (660164043072,660164045986) := by
  have hc : twinRoundedRun 26500 100 (660164050567,660164053473) = (660164043072,660164045986) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 26500 100 (660164050567,660164053473) (bracket26500)

theorem bracket26700 : TwinProductBracket 1000000000000 26700 (660164033781,660164036705) := by
  have hc : twinRoundedRun 26600 100 (660164043072,660164045986) = (660164033781,660164036705) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 26600 100 (660164043072,660164045986) (bracket26600)

theorem bracket26800 : TwinProductBracket 1000000000000 26800 (660164023614,660164026549) := by
  have hc : twinRoundedRun 26700 100 (660164033781,660164036705) = (660164023614,660164026549) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 26700 100 (660164033781,660164036705) (bracket26700)

theorem bracket26900 : TwinProductBracket 1000000000000 26900 (660164012622,660164015569) := by
  have hc : twinRoundedRun 26800 100 (660164023614,660164026549) = (660164012622,660164015569) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 26800 100 (660164023614,660164026549) (bracket26800)

theorem bracket27000 : TwinProductBracket 1000000000000 27000 (660164003529,660164006486) := by
  have hc : twinRoundedRun 26900 100 (660164012622,660164015569) = (660164003529,660164006486) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 26900 100 (660164012622,660164015569) (bracket26900)

theorem bracket27100 : TwinProductBracket 1000000000000 27100 (660163994504,660163997471) := by
  have hc : twinRoundedRun 27000 100 (660164003529,660164006486) = (660163994504,660163997471) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 27000 100 (660164003529,660164006486) (bracket27000)

theorem bracket27200 : TwinProductBracket 1000000000000 27200 (660163987332,660163990307) := by
  have hc : twinRoundedRun 27100 100 (660163994504,660163997471) = (660163987332,660163990307) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 27100 100 (660163994504,660163997471) (bracket27100)

theorem bracket27300 : TwinProductBracket 1000000000000 27300 (660163978445,660163981430) := by
  have hc : twinRoundedRun 27200 100 (660163987332,660163990307) = (660163978445,660163981430) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 27200 100 (660163987332,660163990307) (bracket27200)

theorem bracket27400 : TwinProductBracket 1000000000000 27400 (660163974033,660163977023) := by
  have hc : twinRoundedRun 27300 100 (660163978445,660163981430) = (660163974033,660163977023) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 27300 100 (660163978445,660163981430) (bracket27300)

theorem bracket27500 : TwinProductBracket 1000000000000 27500 (660163965264,660163968264) := by
  have hc : twinRoundedRun 27400 100 (660163974033,660163977023) = (660163965264,660163968264) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 27400 100 (660163974033,660163977023) (bracket27400)

theorem bracket27600 : TwinProductBracket 1000000000000 27600 (660163958299,660163961307) := by
  have hc : twinRoundedRun 27500 100 (660163965264,660163968264) = (660163958299,660163961307) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 27500 100 (660163965264,660163968264) (bracket27500)

theorem bracket27700 : TwinProductBracket 1000000000000 27700 (660163950525,660163953542) := by
  have hc : twinRoundedRun 27600 100 (660163958299,660163961307) = (660163950525,660163953542) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 27600 100 (660163958299,660163961307) (bracket27600)

theorem bracket27800 : TwinProductBracket 1000000000000 27800 (660163938522,660163941553) := by
  have hc : twinRoundedRun 27700 100 (660163950525,660163953542) = (660163938522,660163941553) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 27700 100 (660163950525,660163953542) (bracket27700)

theorem bracket27900 : TwinProductBracket 1000000000000 27900 (660163930850,660163933890) := by
  have hc : twinRoundedRun 27800 100 (660163938522,660163941553) = (660163930850,660163933890) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 27800 100 (660163938522,660163941553) (bracket27800)

theorem bracket28000 : TwinProductBracket 1000000000000 28000 (660163921546,660163924597) := by
  have hc : twinRoundedRun 27900 100 (660163930850,660163933890) = (660163921546,660163924597) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 27900 100 (660163930850,660163933890) (bracket27900)

theorem bracket28100 : TwinProductBracket 1000000000000 28100 (660163912314,660163915376) := by
  have hc : twinRoundedRun 28000 100 (660163921546,660163924597) = (660163912314,660163915376) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 28000 100 (660163921546,660163924597) (bracket28000)

theorem bracket28200 : TwinProductBracket 1000000000000 28200 (660163906476,660163909545) := by
  have hc : twinRoundedRun 28100 100 (660163912314,660163915376) = (660163906476,660163909545) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 28100 100 (660163912314,660163915376) (bracket28100)

theorem bracket28300 : TwinProductBracket 1000000000000 28300 (660163899028,660163902106) := by
  have hc : twinRoundedRun 28200 100 (660163906476,660163909545) = (660163899028,660163902106) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 28200 100 (660163906476,660163909545) (bracket28200)

theorem bracket28400 : TwinProductBracket 1000000000000 28400 (660163893273,660163896358) := by
  have hc : twinRoundedRun 28300 100 (660163899028,660163902106) = (660163893273,660163896358) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 28300 100 (660163899028,660163902106) (bracket28300)

theorem bracket28500 : TwinProductBracket 1000000000000 28500 (660163884293,660163887389) := by
  have hc : twinRoundedRun 28400 100 (660163893273,660163896358) = (660163884293,660163887389) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 28400 100 (660163893273,660163896358) (bracket28400)

theorem bracket28600 : TwinProductBracket 1000000000000 28600 (660163874571,660163877679) := by
  have hc : twinRoundedRun 28500 100 (660163884293,660163887389) = (660163874571,660163877679) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 28500 100 (660163884293,660163887389) (bracket28500)

theorem bracket28700 : TwinProductBracket 1000000000000 28700 (660163863301,660163866423) := by
  have hc : twinRoundedRun 28600 100 (660163874571,660163877679) = (660163863301,660163866423) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 28600 100 (660163874571,660163877679) (bracket28600)

theorem bracket28800 : TwinProductBracket 1000000000000 28800 (660163855308,660163858440) := by
  have hc : twinRoundedRun 28700 100 (660163863301,660163866423) = (660163855308,660163858440) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 28700 100 (660163863301,660163866423) (bracket28700)

theorem bracket28900 : TwinProductBracket 1000000000000 28900 (660163848161,660163851302) := by
  have hc : twinRoundedRun 28800 100 (660163855308,660163858440) = (660163848161,660163851302) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 28800 100 (660163855308,660163858440) (bracket28800)

theorem bracket29000 : TwinProductBracket 1000000000000 29000 (660163841849,660163844998) := by
  have hc : twinRoundedRun 28900 100 (660163848161,660163851302) = (660163841849,660163844998) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 28900 100 (660163848161,660163851302) (bracket28900)

theorem bracket29100 : TwinProductBracket 1000000000000 29100 (660163834798,660163837956) := by
  have hc : twinRoundedRun 29000 100 (660163841849,660163844998) = (660163834798,660163837956) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 29000 100 (660163841849,660163844998) (bracket29000)

theorem bracket29200 : TwinProductBracket 1000000000000 29200 (660163826245,660163829414) := by
  have hc : twinRoundedRun 29100 100 (660163834798,660163837956) = (660163826245,660163829414) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 29100 100 (660163834798,660163837956) (bracket29100)

theorem bracket29300 : TwinProductBracket 1000000000000 29300 (660163818519,660163821698) := by
  have hc : twinRoundedRun 29200 100 (660163826245,660163829414) = (660163818519,660163821698) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 29200 100 (660163826245,660163829414) (bracket29200)

theorem bracket29400 : TwinProductBracket 1000000000000 29400 (660163810086,660163813276) := by
  have hc : twinRoundedRun 29300 100 (660163818519,660163821698) = (660163810086,660163813276) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 29300 100 (660163818519,660163821698) (bracket29300)

theorem bracket29500 : TwinProductBracket 1000000000000 29500 (660163803225,660163806424) := by
  have hc : twinRoundedRun 29400 100 (660163810086,660163813276) = (660163803225,660163806424) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 29400 100 (660163810086,660163813276) (bracket29400)

theorem bracket29600 : TwinProductBracket 1000000000000 29600 (660163795662,660163798871) := by
  have hc : twinRoundedRun 29500 100 (660163803225,660163806424) = (660163795662,660163798871) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 29500 100 (660163803225,660163806424) (bracket29500)

theorem bracket29700 : TwinProductBracket 1000000000000 29700 (660163789650,660163792867) := by
  have hc : twinRoundedRun 29600 100 (660163795662,660163798871) = (660163789650,660163792867) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 29600 100 (660163795662,660163798871) (bracket29600)

theorem bracket29800 : TwinProductBracket 1000000000000 29800 (660163784425,660163787649) := by
  have hc : twinRoundedRun 29700 100 (660163789650,660163792867) = (660163784425,660163787649) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 29700 100 (660163789650,660163792867) (bracket29700)

theorem bracket29900 : TwinProductBracket 1000000000000 29900 (660163777011,660163780245) := by
  have hc : twinRoundedRun 29800 100 (660163784425,660163787649) = (660163777011,660163780245) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 29800 100 (660163784425,660163787649) (bracket29800)

theorem bracket30000 : TwinProductBracket 1000000000000 30000 (660163771854,660163775095) := by
  have hc : twinRoundedRun 29900 100 (660163777011,660163780245) = (660163771854,660163775095) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 29900 100 (660163777011,660163780245) (bracket29900)

theorem bracket30100 : TwinProductBracket 1000000000000 30100 (660163765271,660163768521) := by
  have hc : twinRoundedRun 30000 100 (660163771854,660163775095) = (660163765271,660163768521) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 30000 100 (660163771854,660163775095) (bracket30000)

theorem bracket30200 : TwinProductBracket 1000000000000 30200 (660163756547,660163759809) := by
  have hc : twinRoundedRun 30100 100 (660163765271,660163768521) = (660163756547,660163759809) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 30100 100 (660163765271,660163768521) (bracket30100)

theorem bracket30300 : TwinProductBracket 1000000000000 30300 (660163750048,660163753319) := by
  have hc : twinRoundedRun 30200 100 (660163756547,660163759809) = (660163750048,660163753319) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 30200 100 (660163756547,660163759809) (bracket30200)

theorem bracket30400 : TwinProductBracket 1000000000000 30400 (660163743591,660163746871) := by
  have hc : twinRoundedRun 30300 100 (660163750048,660163753319) = (660163743591,660163746871) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 30300 100 (660163750048,660163753319) (bracket30300)

theorem bracket30500 : TwinProductBracket 1000000000000 30500 (660163737180,660163740469) := by
  have hc : twinRoundedRun 30400 100 (660163743591,660163746871) = (660163737180,660163740469) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 30400 100 (660163743591,660163746871) (bracket30400)

theorem bracket30600 : TwinProductBracket 1000000000000 30600 (660163730808,660163734106) := by
  have hc : twinRoundedRun 30500 100 (660163737180,660163740469) = (660163730808,660163734106) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 30500 100 (660163737180,660163740469) (bracket30500)

theorem bracket30700 : TwinProductBracket 1000000000000 30700 (660163724484,660163727791) := by
  have hc : twinRoundedRun 30600 100 (660163730808,660163734106) = (660163724484,660163727791) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 30600 100 (660163730808,660163734106) (bracket30600)

theorem bracket30800 : TwinProductBracket 1000000000000 30800 (660163718891,660163722206) := by
  have hc : twinRoundedRun 30700 100 (660163724484,660163727791) = (660163718891,660163722206) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 30700 100 (660163724484,660163727791) (bracket30700)

theorem bracket30900 : TwinProductBracket 1000000000000 30900 (660163709865,660163713193) := by
  have hc : twinRoundedRun 30800 100 (660163718891,660163722206) = (660163709865,660163713193) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 30800 100 (660163718891,660163722206) (bracket30800)

theorem bracket31000 : TwinProductBracket 1000000000000 31000 (660163704347,660163707683) := by
  have hc : twinRoundedRun 30900 100 (660163709865,660163713193) = (660163704347,660163707683) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 30900 100 (660163709865,660163713193) (bracket30900)

theorem bracket31100 : TwinProductBracket 1000000000000 31100 (660163697496,660163700842) := by
  have hc : twinRoundedRun 31000 100 (660163704347,660163707683) = (660163697496,660163700842) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 31000 100 (660163704347,660163707683) (bracket31000)

theorem bracket31200 : TwinProductBracket 1000000000000 31200 (660163689330,660163692688) := by
  have hc : twinRoundedRun 31100 100 (660163697496,660163700842) = (660163689330,660163692688) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 31100 100 (660163697496,660163700842) (bracket31100)

theorem bracket31300 : TwinProductBracket 1000000000000 31300 (660163681887,660163685256) := by
  have hc : twinRoundedRun 31200 100 (660163689330,660163692688) = (660163681887,660163685256) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 31200 100 (660163689330,660163692688) (bracket31200)

theorem bracket31400 : TwinProductBracket 1000000000000 31400 (660163673823,660163677204) := by
  have hc : twinRoundedRun 31300 100 (660163681887,660163685256) = (660163673823,660163677204) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 31300 100 (660163681887,660163685256) (bracket31300)

theorem bracket31500 : TwinProductBracket 1000000000000 31500 (660163671156,660163674541) := by
  have hc : twinRoundedRun 31400 100 (660163673823,660163677204) = (660163671156,660163674541) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 31400 100 (660163673823,660163677204) (bracket31400)

theorem bracket31600 : TwinProductBracket 1000000000000 31600 (660163664516,660163667911) := by
  have hc : twinRoundedRun 31500 100 (660163671156,660163674541) = (660163664516,660163667911) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 31500 100 (660163671156,660163674541) (bracket31500)

theorem bracket31700 : TwinProductBracket 1000000000000 31700 (660163657919,660163661324) := by
  have hc : twinRoundedRun 31600 100 (660163664516,660163667911) = (660163657919,660163661324) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 31600 100 (660163664516,660163667911) (bracket31600)

theorem bracket31800 : TwinProductBracket 1000000000000 31800 (660163651365,660163654780) := by
  have hc : twinRoundedRun 31700 100 (660163657919,660163661324) = (660163651365,660163654780) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 31700 100 (660163657919,660163661324) (bracket31700)

theorem bracket31900 : TwinProductBracket 1000000000000 31900 (660163646809,660163650231) := by
  have hc : twinRoundedRun 31800 100 (660163651365,660163654780) = (660163646809,660163650231) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 31800 100 (660163651365,660163654780) (bracket31800)

theorem bracket32000 : TwinProductBracket 1000000000000 32000 (660163642928,660163646356) := by
  have hc : twinRoundedRun 31900 100 (660163646809,660163650231) = (660163642928,660163646356) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 31900 100 (660163646809,660163650231) (bracket31900)

theorem bracket32100 : TwinProductBracket 1000000000000 32100 (660163634569,660163638010) := by
  have hc : twinRoundedRun 32000 100 (660163642928,660163646356) = (660163634569,660163638010) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 32000 100 (660163642928,660163646356) (bracket32000)

theorem bracket32200 : TwinProductBracket 1000000000000 32200 (660163628817,660163632267) := by
  have hc : twinRoundedRun 32100 100 (660163634569,660163638010) = (660163628817,660163632267) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 32100 100 (660163634569,660163638010) (bracket32100)

theorem bracket32300 : TwinProductBracket 1000000000000 32300 (660163623100,660163626559) := by
  have hc : twinRoundedRun 32200 100 (660163628817,660163632267) = (660163623100,660163626559) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 32200 100 (660163628817,660163632267) (bracket32200)

theorem bracket32400 : TwinProductBracket 1000000000000 32400 (660163614891,660163618363) := by
  have hc : twinRoundedRun 32300 100 (660163623100,660163626559) = (660163614891,660163618363) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 32300 100 (660163623100,660163626559) (bracket32300)

theorem bracket32500 : TwinProductBracket 1000000000000 32500 (660163607986,660163611469) := by
  have hc : twinRoundedRun 32400 100 (660163614891,660163618363) = (660163607986,660163611469) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 32400 100 (660163614891,660163618363) (bracket32400)

theorem bracket32600 : TwinProductBracket 1000000000000 32600 (660163601127,660163604621) := by
  have hc : twinRoundedRun 32500 100 (660163607986,660163611469) = (660163601127,660163604621) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 32500 100 (660163607986,660163611469) (bracket32500)

theorem bracket32700 : TwinProductBracket 1000000000000 32700 (660163595546,660163599049) := by
  have hc : twinRoundedRun 32600 100 (660163601127,660163604621) = (660163595546,660163599049) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 32600 100 (660163601127,660163604621) (bracket32600)

theorem bracket32800 : TwinProductBracket 1000000000000 32800 (660163589387,660163592900) := by
  have hc : twinRoundedRun 32700 100 (660163595546,660163599049) = (660163589387,660163592900) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 32700 100 (660163595546,660163599049) (bracket32700)

theorem bracket32900 : TwinProductBracket 1000000000000 32900 (660163584484,660163588005) := by
  have hc : twinRoundedRun 32800 100 (660163589387,660163592900) = (660163584484,660163588005) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 32800 100 (660163589387,660163592900) (bracket32800)

theorem bracket33000 : TwinProductBracket 1000000000000 33000 (660163576575,660163580109) := by
  have hc : twinRoundedRun 32900 100 (660163584484,660163588005) = (660163576575,660163580109) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 32900 100 (660163584484,660163588005) (bracket32900)

theorem bracket33100 : TwinProductBracket 1000000000000 33100 (660163570527,660163574071) := by
  have hc : twinRoundedRun 33000 100 (660163576575,660163580109) = (660163570527,660163574071) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 33000 100 (660163576575,660163580109) (bracket33000)

theorem bracket33200 : TwinProductBracket 1000000000000 33200 (660163564516,660163568070) := by
  have hc : twinRoundedRun 33100 100 (660163570527,660163574071) = (660163564516,660163568070) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 33100 100 (660163570527,660163574071) (bracket33100)

theorem bracket33300 : TwinProductBracket 1000000000000 33300 (660163560929,660163564489) := by
  have hc : twinRoundedRun 33200 100 (660163564516,660163568070) = (660163560929,660163564489) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 33200 100 (660163564516,660163568070) (bracket33200)

theorem bracket33400 : TwinProductBracket 1000000000000 33400 (660163553797,660163557369) := by
  have hc : twinRoundedRun 33300 100 (660163560929,660163564489) = (660163553797,660163557369) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 33300 100 (660163560929,660163564489) (bracket33300)

theorem bracket33500 : TwinProductBracket 1000000000000 33500 (660163547892,660163551474) := by
  have hc : twinRoundedRun 33400 100 (660163553797,660163557369) = (660163547892,660163551474) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 33400 100 (660163553797,660163557369) (bracket33400)

theorem bracket33600 : TwinProductBracket 1000000000000 33600 (660163540850,660163544444) := by
  have hc : twinRoundedRun 33500 100 (660163547892,660163551474) = (660163540850,660163544444) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 33500 100 (660163547892,660163551474) (bracket33500)

theorem bracket33700 : TwinProductBracket 1000000000000 33700 (660163535007,660163538611) := by
  have hc : twinRoundedRun 33600 100 (660163540850,660163544444) = (660163535007,660163538611) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 33600 100 (660163540850,660163544444) (bracket33600)

theorem bracket33800 : TwinProductBracket 1000000000000 33800 (660163528048,660163531664) := by
  have hc : twinRoundedRun 33700 100 (660163535007,660163538611) = (660163528048,660163531664) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 33700 100 (660163535007,660163538611) (bracket33700)

theorem bracket33900 : TwinProductBracket 1000000000000 33900 (660163522283,660163525909) := by
  have hc : twinRoundedRun 33800 100 (660163528048,660163531664) = (660163522283,660163525909) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 33800 100 (660163528048,660163531664) (bracket33800)

theorem bracket34000 : TwinProductBracket 1000000000000 34000 (660163517694,660163521328) := by
  have hc : twinRoundedRun 33900 100 (660163522283,660163525909) = (660163517694,660163521328) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 33900 100 (660163522283,660163525909) (bracket33900)

theorem bracket34100 : TwinProductBracket 1000000000000 34100 (660163514271,660163517911) := by
  have hc : twinRoundedRun 34000 100 (660163517694,660163521328) = (660163514271,660163517911) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 34000 100 (660163517694,660163521328) (bracket34000)

theorem bracket34200 : TwinProductBracket 1000000000000 34200 (660163509172,660163512821) := by
  have hc : twinRoundedRun 34100 100 (660163514271,660163517911) = (660163509172,660163512821) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 34100 100 (660163514271,660163517911) (bracket34100)

theorem bracket34300 : TwinProductBracket 1000000000000 34300 (660163502975,660163506635) := by
  have hc : twinRoundedRun 34200 100 (660163509172,660163512821) = (660163502975,660163506635) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 34200 100 (660163509172,660163512821) (bracket34200)

theorem bracket34400 : TwinProductBracket 1000000000000 34400 (660163496811,660163500482) := by
  have hc : twinRoundedRun 34300 100 (660163502975,660163506635) = (660163496811,660163500482) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 34300 100 (660163502975,660163506635) (bracket34300)

theorem bracket34500 : TwinProductBracket 1000000000000 34500 (660163491245,660163494926) := by
  have hc : twinRoundedRun 34400 100 (660163496811,660163500482) = (660163491245,660163494926) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 34400 100 (660163496811,660163500482) (bracket34400)

theorem bracket34600 : TwinProductBracket 1000000000000 34600 (660163485706,660163489397) := by
  have hc : twinRoundedRun 34500 100 (660163491245,660163494926) = (660163485706,660163489397) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 34500 100 (660163491245,660163494926) (bracket34500)

theorem bracket34700 : TwinProductBracket 1000000000000 34700 (660163479652,660163483354) := by
  have hc : twinRoundedRun 34600 100 (660163485706,660163489397) = (660163479652,660163483354) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 34600 100 (660163485706,660163489397) (bracket34600)

theorem bracket34800 : TwinProductBracket 1000000000000 34800 (660163474725,660163478436) := by
  have hc : twinRoundedRun 34700 100 (660163479652,660163483354) = (660163474725,660163478436) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 34700 100 (660163479652,660163483354) (bracket34700)

theorem bracket34900 : TwinProductBracket 1000000000000 34900 (660163469287,660163473008) := by
  have hc : twinRoundedRun 34800 100 (660163474725,660163478436) = (660163469287,660163473008) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 34800 100 (660163474725,660163478436) (bracket34800)

theorem bracket35000 : TwinProductBracket 1000000000000 35000 (660163465499,660163469227) := by
  have hc : twinRoundedRun 34900 100 (660163469287,660163473008) = (660163465499,660163469227) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 34900 100 (660163469287,660163473008) (bracket34900)

theorem bracket35100 : TwinProductBracket 1000000000000 35100 (660163460123,660163463861) := by
  have hc : twinRoundedRun 35000 100 (660163465499,660163469227) = (660163460123,660163463861) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 35000 100 (660163465499,660163469227) (bracket35000)

theorem bracket35200 : TwinProductBracket 1000000000000 35200 (660163455306,660163459053) := by
  have hc : twinRoundedRun 35100 100 (660163460123,660163463861) = (660163455306,660163459053) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 35100 100 (660163460123,660163463861) (bracket35100)

theorem bracket35300 : TwinProductBracket 1000000000000 35300 (660163450519,660163454275) := by
  have hc : twinRoundedRun 35200 100 (660163455306,660163459053) = (660163450519,660163454275) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 35200 100 (660163455306,660163459053) (bracket35200)

theorem bracket35400 : TwinProductBracket 1000000000000 35400 (660163445757,660163449522) := by
  have hc : twinRoundedRun 35300 100 (660163450519,660163454275) = (660163445757,660163449522) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 35300 100 (660163450519,660163454275) (bracket35300)

theorem bracket35500 : TwinProductBracket 1000000000000 35500 (660163441020,660163444794) := by
  have hc : twinRoundedRun 35400 100 (660163445757,660163449522) = (660163441020,660163444794) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 35400 100 (660163445757,660163449522) (bracket35400)

theorem bracket35600 : TwinProductBracket 1000000000000 35600 (660163434222,660163438009) := by
  have hc : twinRoundedRun 35500 100 (660163441020,660163444794) = (660163434222,660163438009) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 35500 100 (660163441020,660163444794) (bracket35500)

theorem bracket35700 : TwinProductBracket 1000000000000 35700 (660163432142,660163435933) := by
  have hc : twinRoundedRun 35600 100 (660163434222,660163438009) = (660163432142,660163435933) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 35600 100 (660163434222,660163438009) (bracket35600)

theorem bracket35800 : TwinProductBracket 1000000000000 35800 (660163428523,660163432321) := by
  have hc : twinRoundedRun 35700 100 (660163432142,660163435933) = (660163428523,660163432321) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 35700 100 (660163432142,660163435933) (bracket35700)

theorem bracket35900 : TwinProductBracket 1000000000000 35900 (660163422350,660163426160) := by
  have hc : twinRoundedRun 35800 100 (660163428523,660163432321) = (660163422350,660163426160) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 35800 100 (660163428523,660163432321) (bracket35800)

theorem bracket36000 : TwinProductBracket 1000000000000 36000 (660163417240,660163421060) := by
  have hc : twinRoundedRun 35900 100 (660163422350,660163426160) = (660163417240,660163421060) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 35900 100 (660163422350,660163426160) (bracket35900)

theorem bracket36100 : TwinProductBracket 1000000000000 36100 (660163412153,660163415983) := by
  have hc : twinRoundedRun 36000 100 (660163417240,660163421060) = (660163412153,660163415983) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 36000 100 (660163417240,660163421060) (bracket36000)

theorem bracket36200 : TwinProductBracket 1000000000000 36200 (660163408106,660163411944) := by
  have hc : twinRoundedRun 36100 100 (660163412153,660163415983) = (660163408106,660163411944) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 36100 100 (660163412153,660163415983) (bracket36100)

theorem bracket36300 : TwinProductBracket 1000000000000 36300 (660163403078,660163406926) := by
  have hc : twinRoundedRun 36200 100 (660163408106,660163411944) = (660163403078,660163406926) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 36200 100 (660163408106,660163411944) (bracket36200)

theorem bracket36400 : TwinProductBracket 1000000000000 36400 (660163398577,660163402434) := by
  have hc : twinRoundedRun 36300 100 (660163403078,660163406926) = (660163398577,660163402434) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 36300 100 (660163403078,660163406926) (bracket36300)

theorem bracket36500 : TwinProductBracket 1000000000000 36500 (660163394105,660163397971) := by
  have hc : twinRoundedRun 36400 100 (660163398577,660163402434) = (660163394105,660163397971) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 36400 100 (660163398577,660163402434) (bracket36400)

theorem bracket36600 : TwinProductBracket 1000000000000 36600 (660163388667,660163392544) := by
  have hc : twinRoundedRun 36500 100 (660163394105,660163397971) = (660163388667,660163392544) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 36500 100 (660163394105,660163397971) (bracket36500)

theorem bracket36700 : TwinProductBracket 1000000000000 36700 (660163383750,660163387637) := by
  have hc : twinRoundedRun 36600 100 (660163388667,660163392544) = (660163383750,660163387637) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 36600 100 (660163388667,660163392544) (bracket36600)

theorem bracket36800 : TwinProductBracket 1000000000000 36800 (660163377881,660163381780) := by
  have hc : twinRoundedRun 36700 100 (660163383750,660163387637) = (660163377881,660163381780) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 36700 100 (660163383750,660163387637) (bracket36700)

theorem bracket36900 : TwinProductBracket 1000000000000 36900 (660163373503,660163377411) := by
  have hc : twinRoundedRun 36800 100 (660163377881,660163381780) = (660163373503,660163377411) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 36800 100 (660163377881,660163381780) (bracket36800)

theorem bracket37000 : TwinProductBracket 1000000000000 37000 (660163368176,660163372095) := by
  have hc : twinRoundedRun 36900 100 (660163373503,660163377411) = (660163368176,660163372095) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 36900 100 (660163373503,660163377411) (bracket36900)

theorem bracket37100 : TwinProductBracket 1000000000000 37100 (660163363362,660163367291) := by
  have hc : twinRoundedRun 37000 100 (660163368176,660163372095) = (660163363362,660163367291) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 37000 100 (660163368176,660163372095) (bracket37000)

theorem bracket37200 : TwinProductBracket 1000000000000 37200 (660163359532,660163363469) := by
  have hc : twinRoundedRun 37100 100 (660163363362,660163367291) = (660163359532,660163363469) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 37100 100 (660163363362,660163367291) (bracket37100)

theorem bracket37300 : TwinProductBracket 1000000000000 37300 (660163356196,660163360140) := by
  have hc : twinRoundedRun 37200 100 (660163359532,660163363469) = (660163356196,660163360140) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 37200 100 (660163359532,660163363469) (bracket37200)

theorem bracket37400 : TwinProductBracket 1000000000000 37400 (660163350510,660163354466) := by
  have hc : twinRoundedRun 37300 100 (660163356196,660163360140) = (660163350510,660163354466) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 37300 100 (660163356196,660163360140) (bracket37300)

theorem bracket37500 : TwinProductBracket 1000000000000 37500 (660163346743,660163350707) := by
  have hc : twinRoundedRun 37400 100 (660163350510,660163354466) = (660163346743,660163350707) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 37400 100 (660163350510,660163354466) (bracket37400)

theorem bracket37600 : TwinProductBracket 1000000000000 37600 (660163339711,660163343690) := by
  have hc : twinRoundedRun 37500 100 (660163346743,660163350707) = (660163339711,660163343690) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 37500 100 (660163346743,660163350707) (bracket37500)

theorem bracket37700 : TwinProductBracket 1000000000000 37700 (660163335051,660163339040) := by
  have hc : twinRoundedRun 37600 100 (660163339711,660163343690) = (660163335051,660163339040) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 37600 100 (660163339711,660163343690) (bracket37600)

theorem bracket37800 : TwinProductBracket 1000000000000 37800 (660163332733,660163336727) := by
  have hc : twinRoundedRun 37700 100 (660163335051,660163339040) = (660163332733,660163336727) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 37700 100 (660163335051,660163339040) (bracket37700)

theorem bracket37900 : TwinProductBracket 1000000000000 37900 (660163328122,660163332126) := by
  have hc : twinRoundedRun 37800 100 (660163332733,660163336727) = (660163328122,660163332126) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 37800 100 (660163332733,660163336727) (bracket37800)

theorem bracket38000 : TwinProductBracket 1000000000000 38000 (660163323995,660163328008) := by
  have hc : twinRoundedRun 37900 100 (660163328122,660163332126) = (660163323995,660163328008) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 37900 100 (660163328122,660163332126) (bracket37900)

theorem bracket38100 : TwinProductBracket 1000000000000 38100 (660163321256,660163325275) := by
  have hc : twinRoundedRun 38000 100 (660163323995,660163328008) = (660163321256,660163325275) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 38000 100 (660163323995,660163328008) (bracket38000)

theorem bracket38200 : TwinProductBracket 1000000000000 38200 (660163317172,660163321200) := by
  have hc : twinRoundedRun 38100 100 (660163321256,660163325275) = (660163317172,660163321200) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 38100 100 (660163321256,660163325275) (bracket38100)

theorem bracket38300 : TwinProductBracket 1000000000000 38300 (660163312656,660163316694) := by
  have hc : twinRoundedRun 38200 100 (660163317172,660163321200) = (660163312656,660163316694) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 38200 100 (660163317172,660163321200) (bracket38200)

theorem bracket38400 : TwinProductBracket 1000000000000 38400 (660163308161,660163312209) := by
  have hc : twinRoundedRun 38300 100 (660163312656,660163316694) = (660163308161,660163312209) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 38300 100 (660163312656,660163316694) (bracket38300)

theorem bracket38500 : TwinProductBracket 1000000000000 38500 (660163305478,660163309532) := by
  have hc : twinRoundedRun 38400 100 (660163308161,660163312209) = (660163305478,660163309532) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 38400 100 (660163308161,660163312209) (bracket38400)

theorem bracket38600 : TwinProductBracket 1000000000000 38600 (660163302366,660163306427) := by
  have hc : twinRoundedRun 38500 100 (660163305478,660163309532) = (660163302366,660163306427) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 38500 100 (660163305478,660163309532) (bracket38500)

theorem bracket38700 : TwinProductBracket 1000000000000 38700 (660163297058,660163301131) := by
  have hc : twinRoundedRun 38600 100 (660163302366,660163306427) = (660163297058,660163301131) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 38600 100 (660163302366,660163306427) (bracket38600)

theorem bracket38800 : TwinProductBracket 1000000000000 38800 (660163292215,660163296299) := by
  have hc : twinRoundedRun 38700 100 (660163297058,660163301131) = (660163292215,660163296299) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 38700 100 (660163297058,660163301131) (bracket38700)

theorem bracket38900 : TwinProductBracket 1000000000000 38900 (660163288273,660163292366) := by
  have hc : twinRoundedRun 38800 100 (660163292215,660163296299) = (660163288273,660163292366) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 38800 100 (660163292215,660163296299) (bracket38800)

theorem bracket39000 : TwinProductBracket 1000000000000 39000 (660163283916,660163288019) := by
  have hc : twinRoundedRun 38900 100 (660163288273,660163292366) = (660163283916,660163288019) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 38900 100 (660163288273,660163292366) (bracket38900)

theorem bracket39100 : TwinProductBracket 1000000000000 39100 (660163280448,660163284559) := by
  have hc : twinRoundedRun 39000 100 (660163283916,660163288019) = (660163280448,660163284559) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 39000 100 (660163283916,660163288019) (bracket39000)

theorem bracket39200 : TwinProductBracket 1000000000000 39200 (660163275273,660163279396) := by
  have hc : twinRoundedRun 39100 100 (660163280448,660163284559) = (660163275273,660163279396) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 39100 100 (660163280448,660163284559) (bracket39100)

theorem bracket39300 : TwinProductBracket 1000000000000 39300 (660163271409,660163275541) := by
  have hc : twinRoundedRun 39200 100 (660163275273,660163279396) = (660163271409,660163275541) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 39200 100 (660163275273,660163279396) (bracket39200)

theorem bracket39400 : TwinProductBracket 1000000000000 39400 (660163266287,660163270431) := by
  have hc : twinRoundedRun 39300 100 (660163271409,660163275541) = (660163266287,660163270431) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 39300 100 (660163271409,660163275541) (bracket39300)

theorem bracket39500 : TwinProductBracket 1000000000000 39500 (660163263313,660163267464) := by
  have hc : twinRoundedRun 39400 100 (660163266287,660163270431) = (660163263313,660163267464) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 39400 100 (660163266287,660163270431) (bracket39400)

theorem bracket39600 : TwinProductBracket 1000000000000 39600 (660163259508,660163263668) := by
  have hc : twinRoundedRun 39500 100 (660163263313,660163267464) = (660163259508,660163263668) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 39500 100 (660163263313,660163267464) (bracket39500)

theorem bracket39700 : TwinProductBracket 1000000000000 39700 (660163256144,660163260312) := by
  have hc : twinRoundedRun 39600 100 (660163259508,660163263668) = (660163256144,660163260312) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 39600 100 (660163259508,660163263668) (bracket39600)

theorem bracket39800 : TwinProductBracket 1000000000000 39800 (660163251543,660163255722) := by
  have hc : twinRoundedRun 39700 100 (660163256144,660163260312) = (660163251543,660163255722) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 39700 100 (660163256144,660163260312) (bracket39700)

theorem bracket39900 : TwinProductBracket 1000000000000 39900 (660163246549,660163250740) := by
  have hc : twinRoundedRun 39800 100 (660163251543,660163255722) = (660163246549,660163250740) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 39800 100 (660163251543,660163255722) (bracket39800)

theorem bracket40000 : TwinProductBracket 1000000000000 40000 (660163243237,660163247436) := by
  have hc : twinRoundedRun 39900 100 (660163246549,660163250740) = (660163243237,660163247436) := by decide +kernel
  simpa only [hc] using twinRoundedRun_sound 1000000000000 39900 100 (660163246549,660163250740) (bracket39900)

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


theorem target_bound : B21TwinPrimeC2WidthBound (16508693/1000000000000) := by
  have hp := TwinJacobsthal.twinProductBracket_divide (Q := 1000000000000) (n := 40000)
    (B := (660163243237,660163247436)) (by norm_num) TwinJacobsthal.bracket40000
  have ht := TwinJacobsthal.twinPrimeConstant_partial_bounds (N := 40000) (by norm_num)
  refine ⟨_, 660146738743/1000000000000, 660163247436/1000000000000, TwinJacobsthal.cutoffProduct_tendsto, ?_, ?_, ?_⟩
  · push_cast
    apply le_trans _ ht.1
    norm_num at hp ⊢
    linarith [hp.1]
  · apply ht.2.trans (hp.2.trans ?_); norm_num
  · norm_num
end SharpBounds
#print axioms SharpBounds.target_bound
