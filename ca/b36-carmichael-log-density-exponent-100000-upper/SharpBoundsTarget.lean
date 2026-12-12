import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

open Classical

namespace SharpBounds

/-- Finite-Horizon Carmichael Log-Density Exponent log C(100,000) / log(100,000) ≤ C (`log(C(100000)) / log(100000) <= C  (log(16) / log(100000) = 0.240824...)`). -/
def target_pred (C : ℝ) : Prop :=
  Real.log (((((Finset.Icc 3 100000).filter (fun n => ¬ Nat.Prime n ∧ Squarefree n ∧ ∀ p ∈ (Finset.Icc 2 n).filter Nat.Prime, p ∣ n → (p - 1) ∣ (n - 1))).card : ℕ) : ℝ)) ≤ C * Real.log 100000

end SharpBounds

namespace SharpBounds

private def smallDivisors : List ℕ := [2,3,5,7,11,13,17]
private def primeScreen (p : ℕ) : Bool :=
  smallDivisors.all (fun d => p == d || p%d != 0)
private def primes : List ℕ := (List.range' 2 315).filter primeScreen
private def divisorsInList (n : ℕ) : List ℕ := primes.filter (fun p => n%p == 0)
private def korselt (n : ℕ) : Bool :=
  ((divisorsInList n).prod == n) && (divisorsInList n).all (fun p => (n-1)%(p-1) == 0)
private def cap (p : ℕ) : ℕ := min 100000 ((primes.filter (fun q => decide (q ≤ p))).prod)
private def rowSize (p : ℕ) : ℕ := (cap p/p-1)/(p-1)
private def productAt (p t : ℕ) : ℕ := p*(t*(p-1)+1)
private def known : List ℕ :=
  [561,1105,1729,2465,2821,6601,8911,10585,15841,29341,41041,46657,52633,62745,63973,75361]

-- Each row examines the possible quotients for one choice of largest prime factor.
private def rowCheck (p : ℕ) : Bool :=
  (List.range' 1 (rowSize p)).all (fun t =>
    !(korselt (productAt p t)) || known.contains (productAt p t))

private theorem smallPrimeInList {p : ℕ} (hp : p.Prime) (h : p ≤ 17) :
    p ∈ smallDivisors := by
  have hl := hp.two_le
  interval_cases p <;> norm_num [smallDivisors] <;> norm_num at hp

private theorem primesSpec {p : ℕ} : p ∈ primes ↔ p.Prime ∧ p ≤ 316 := by
  rw [primes,List.mem_filter,List.mem_range'_1]
  constructor
  · rintro ⟨⟨hl,hh⟩,ht⟩
    have hp : p.Prime := by
      by_contra hnp
      have hm := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
      have hml : p.minFac ≤ 17 := by
        by_contra! h
        have hsq := Nat.pow_le_pow_left (by omega : 18 ≤ p.minFac) 2
        omega
      have hprime : p.minFac.Prime := Nat.minFac_prime (by omega)
      have hk := List.all_eq_true.mp ht _ (smallPrimeInList hprime hml)
      have hh' := (Nat.not_prime_iff_minFac_lt hl).mp hnp
      simp [Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p),ne_of_gt hh'] at hk
    exact ⟨hp,by omega⟩
  · rintro ⟨hp,ht⟩
    refine ⟨⟨hp.two_le,by omega⟩,List.all_eq_true.mpr ?_⟩
    intro d hd
    have hd2 : 2 ≤ d := by simp [smallDivisors] at hd; omega
    by_cases he : p=d
    · simp [he]
    · have hnd : ¬ d ∣ p := fun h => he ((hp.dvd_iff_eq (by omega)).1 h)
      have hm : p%d ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
      simp [he,hm]

private theorem primesNodup : primes.Nodup := (List.nodup_range').filter primeScreen

private theorem divisorsSpec {n p : ℕ} (hn : n ≠ 0) (hp : p∈primes) :
    p ∈ divisorsInList n ↔ p ∈ n.primeFactors := by
  have hprime := (primesSpec.mp hp).1
  simp [divisorsInList,hp,Nat.mem_primeFactors,hprime,hn,Nat.dvd_iff_mod_eq_zero]

private theorem quotientCongruence {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m)
    (hd : p-1 ∣ p*m-1) : p-1 ∣ m-1 := by
  have he : p*m=(p-1)*m+m := by
    have h := congrArg (fun q : ℕ => q*m) (Nat.sub_add_cancel (show 1 ≤ p by omega))
    simpa only [add_mul,one_mul] using h.symm
  have he' : p*m-1 = (p-1)*m+(m-1) := by omega
  rw [he'] at hd
  exact (Nat.dvd_add_iff_right (dvd_mul_right (p-1) m)).mpr hd

private theorem primeFactorQuotient {n p : ℕ} (hn : 3 ≤ n) (hc : ¬n.Prime)
    (hp : p.Prime) (hd : p ∣ n) (hK : p-1 ∣ n-1) :
    ∃ t : ℕ, 1 ≤ t ∧ n = productAt p t ∧ p*p ≤ n := by
  obtain ⟨m,hm⟩ := hd
  have hm2 : 2 ≤ m := by
    by_contra! hm2
    have h := show m=0 ∨ m=1 by omega
    rcases h with rfl |rfl
    · simp at hm
      omega
    · simp at hm
      exact hc (hm ▸ hp)
  have hq : p-1 ∣ m-1 := quotientCongruence hp.two_le (by omega) (hm ▸ hK)
  have hl : p-1 ≤ m-1 := Nat.le_of_dvd (by omega) hq
  obtain ⟨t,ht⟩ := hq
  have ht1 : 1 ≤ t := by
    by_contra! h
    have ht0 : t=0 := by omega
    rw [ht0,Nat.mul_zero] at ht
    omega
  have hmul : p*p ≤ p*m := Nat.mul_le_mul_left _ (by omega)
  refine ⟨t,ht1,?_ ,hm ▸ hmul⟩
  unfold productAt
  have hm' : m=t*(p-1)+1 := by rw [mul_comm]; omega
  rw [hm,← hm']

private theorem korseltSound {n : ℕ} (hn : n≠0) (hs : Squarefree n)
    (hsmall : ∀ p∈n.primeFactors,p ≤316)
    (hK : ∀ p∈n.primeFactors,p-1∣n-1) : korselt n = true := by
  have hset : (divisorsInList n).toFinset = n.primeFactors := by
    ext p
    rw [List.mem_toFinset]
    constructor
    · intro h
      exact (divisorsSpec hn (List.mem_filter.mp h).1).mp h
    · intro h
      exact (divisorsSpec hn (primesSpec.mpr ⟨(Nat.mem_primeFactors.mp h).1,hsmall p h⟩)).mpr h
  have hnodup : (divisorsInList n).Nodup := primesNodup.filter _
  have hprod : (divisorsInList n).prod = n := by
    rw [← List.map_id (divisorsInList n),← List.prod_toFinset id hnodup,hset]
    exact Nat.prod_primeFactors_of_squarefree hs
  simp only [korselt,hprod,beq_self_eq_true,Bool.true_and]
  apply List.all_eq_true.mpr
  intro p hp
  have h := hK p ((divisorsSpec hn (List.mem_filter.mp hp).1).1 hp)
  simp [Nat.mod_eq_zero_of_dvd h]

private theorem rowBound {n p t : ℕ} (h : n ≤100000) (hs : Squarefree n)
    (hp : p.Prime) (hmax : ∀ q∈n.primeFactors,q≤p)
    (hsmall : ∀ q∈n.primeFactors,q≤316) (he : n=productAt p t) :
    t ≤ rowSize p := by
  let l := primes.filter (fun q => decide (q≤p))
  have hsub : n.primeFactors ⊆ l.toFinset := by
    intro q hq
    simp only [l,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨primesSpec.mpr ⟨(Nat.mem_primeFactors.mp hq).1,hsmall q hq⟩,hmax q hq⟩
  have hprod : n ≤ l.prod := by
    have hp := Finset.prod_le_prod_of_subset_of_one_le (f:=id) hsub (fun q hq _ => by
      have hh := (List.mem_filter.mp (List.mem_toFinset.mp hq)).1
      exact (primesSpec.mp hh).1.one_lt.le)
    change (∏ i ∈ n.primeFactors, i) ≤ ∏ i ∈ l.toFinset, id i at hp
    have hL := List.prod_toFinset id (show l.Nodup from primesNodup.filter _)
    rw [List.map_id] at hL
    rw [Nat.prod_primeFactors_of_squarefree hs,hL] at hp
    exact hp
  have hle : n ≤ cap p := le_min h hprod
  rw [he,productAt,mul_comm] at hle
  have hh := (Nat.le_div_iff_mul_le hp.pos).2 hle
  apply (Nat.le_div_iff_mul_le (by have := hp.two_le; omega)).2
  omega
set_option maxRecDepth 4096 in
private theorem primesLiteral : primes = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313] := rfl

set_option maxRecDepth 4096 in
private theorem row2 : rowCheck 2 = true := rfl
set_option maxRecDepth 4096 in
private theorem row3 : rowCheck 3 = true := rfl
set_option maxRecDepth 4096 in
private theorem row5 : rowCheck 5 = true := rfl
set_option maxRecDepth 4096 in
private theorem row7 : rowCheck 7 = true := rfl
set_option maxRecDepth 4096 in
private theorem row11 : rowCheck 11 = true := rfl
set_option maxRecDepth 4096 in
private theorem row13 : rowCheck 13 = true := rfl
set_option maxRecDepth 4096 in
private theorem row17 : rowCheck 17 = true := rfl
set_option maxRecDepth 4096 in
private theorem row19 : rowCheck 19 = true := rfl
set_option maxRecDepth 4096 in
private theorem row23 : rowCheck 23 = true := rfl
set_option maxRecDepth 4096 in
private theorem row29 : rowCheck 29 = true := rfl
set_option maxRecDepth 4096 in
private theorem row31 : rowCheck 31 = true := rfl
set_option maxRecDepth 4096 in
private theorem row37 : rowCheck 37 = true := rfl
set_option maxRecDepth 4096 in
private theorem row41 : rowCheck 41 = true := rfl
set_option maxRecDepth 4096 in
private theorem row43 : rowCheck 43 = true := rfl
set_option maxRecDepth 4096 in
private theorem row47 : rowCheck 47 = true := rfl
set_option maxRecDepth 4096 in
private theorem row53 : rowCheck 53 = true := rfl
set_option maxRecDepth 4096 in
private theorem row59 : rowCheck 59 = true := rfl
set_option maxRecDepth 4096 in
private theorem row61 : rowCheck 61 = true := rfl
set_option maxRecDepth 4096 in
private theorem row67 : rowCheck 67 = true := rfl
set_option maxRecDepth 4096 in
private theorem row71 : rowCheck 71 = true := rfl
set_option maxRecDepth 4096 in
private theorem row73 : rowCheck 73 = true := rfl
set_option maxRecDepth 4096 in
private theorem row79 : rowCheck 79 = true := rfl
set_option maxRecDepth 4096 in
private theorem row83 : rowCheck 83 = true := rfl
set_option maxRecDepth 4096 in
private theorem row89 : rowCheck 89 = true := rfl
set_option maxRecDepth 4096 in
private theorem row97 : rowCheck 97 = true := rfl
set_option maxRecDepth 4096 in
private theorem row101 : rowCheck 101 = true := rfl
set_option maxRecDepth 4096 in
private theorem row103 : rowCheck 103 = true := rfl
set_option maxRecDepth 4096 in
private theorem row107 : rowCheck 107 = true := rfl
set_option maxRecDepth 4096 in
private theorem row109 : rowCheck 109 = true := rfl
set_option maxRecDepth 4096 in
private theorem row113 : rowCheck 113 = true := rfl
set_option maxRecDepth 4096 in
private theorem row127 : rowCheck 127 = true := rfl
set_option maxRecDepth 4096 in
private theorem row131 : rowCheck 131 = true := rfl
set_option maxRecDepth 4096 in
private theorem row137 : rowCheck 137 = true := rfl
set_option maxRecDepth 4096 in
private theorem row139 : rowCheck 139 = true := rfl
set_option maxRecDepth 4096 in
private theorem row149 : rowCheck 149 = true := rfl
set_option maxRecDepth 4096 in
private theorem row151 : rowCheck 151 = true := rfl
set_option maxRecDepth 4096 in
private theorem row157 : rowCheck 157 = true := rfl
set_option maxRecDepth 4096 in
private theorem row163 : rowCheck 163 = true := rfl
set_option maxRecDepth 4096 in
private theorem row167 : rowCheck 167 = true := rfl
set_option maxRecDepth 4096 in
private theorem row173 : rowCheck 173 = true := rfl
set_option maxRecDepth 4096 in
private theorem row179 : rowCheck 179 = true := rfl
set_option maxRecDepth 4096 in
private theorem row181 : rowCheck 181 = true := rfl
set_option maxRecDepth 4096 in
private theorem row191 : rowCheck 191 = true := rfl
set_option maxRecDepth 4096 in
private theorem row193 : rowCheck 193 = true := rfl
set_option maxRecDepth 4096 in
private theorem row197 : rowCheck 197 = true := rfl
set_option maxRecDepth 4096 in
private theorem row199 : rowCheck 199 = true := rfl
set_option maxRecDepth 4096 in
private theorem row211 : rowCheck 211 = true := rfl
set_option maxRecDepth 4096 in
private theorem row223 : rowCheck 223 = true := rfl
set_option maxRecDepth 4096 in
private theorem row227 : rowCheck 227 = true := rfl
set_option maxRecDepth 4096 in
private theorem row229 : rowCheck 229 = true := rfl
set_option maxRecDepth 4096 in
private theorem row233 : rowCheck 233 = true := rfl
set_option maxRecDepth 4096 in
private theorem row239 : rowCheck 239 = true := rfl
set_option maxRecDepth 4096 in
private theorem row241 : rowCheck 241 = true := rfl
set_option maxRecDepth 4096 in
private theorem row251 : rowCheck 251 = true := rfl
set_option maxRecDepth 4096 in
private theorem row257 : rowCheck 257 = true := rfl
set_option maxRecDepth 4096 in
private theorem row263 : rowCheck 263 = true := rfl
set_option maxRecDepth 4096 in
private theorem row269 : rowCheck 269 = true := rfl
set_option maxRecDepth 4096 in
private theorem row271 : rowCheck 271 = true := rfl
set_option maxRecDepth 4096 in
private theorem row277 : rowCheck 277 = true := rfl
set_option maxRecDepth 4096 in
private theorem row281 : rowCheck 281 = true := rfl
set_option maxRecDepth 4096 in
private theorem row283 : rowCheck 283 = true := rfl
set_option maxRecDepth 4096 in
private theorem row293 : rowCheck 293 = true := rfl
set_option maxRecDepth 4096 in
private theorem row307 : rowCheck 307 = true := rfl
set_option maxRecDepth 4096 in
private theorem row311 : rowCheck 311 = true := rfl
set_option maxRecDepth 4096 in
private theorem row313 : rowCheck 313 = true := rfl

private theorem rowsChecked : primes.all rowCheck = true := by
  simp only [primesLiteral,List.all_cons,List.all_nil,Bool.true_and,
    row2, row3, row5, row7, row11, row13, row17, row19,
    row23, row29, row31, row37, row41, row43, row47, row53,
    row59, row61, row67, row71, row73, row79, row83, row89,
    row97, row101, row103, row107, row109, row113, row127, row131,
    row137, row139, row149, row151, row157, row163, row167, row173,
    row179, row181, row191, row193, row197, row199, row211, row223,
    row227, row229, row233, row239, row241, row251, row257, row263,
    row269, row271, row277, row281, row283, row293, row307, row311,
    row313]

private theorem classified {n : ℕ} (hl : 3 ≤ n) (hh : n ≤100000) (hc : ¬ n.Prime)
    (hs : Squarefree n) (hK : ∀ p∈n.primeFactors,p-1∣n-1) : n ∈ known := by
  have hn : n≠0 := by omega
  have hQ (p : ℕ) (hp : p∈n.primeFactors) :
      ∃ t : ℕ, 1 ≤ t ∧ n=productAt p t ∧ p*p≤n := by
    have he := Nat.mem_primeFactors.mp hp
    exact primeFactorQuotient hl hc he.1 he.2.1 (hK p hp)
  have hsmall (p : ℕ) (hp : p∈n.primeFactors) : p≤316 := by
    obtain ⟨_,_,_,hsq⟩ := hQ p hp
    by_contra! h
    have hsq' := Nat.mul_le_mul (show 317≤p by omega) (show 317≤p by omega)
    omega
  have hne : n.primeFactors.Nonempty := by
    refine ⟨n.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd n,hn⟩⟩
  let p := n.primeFactors.max' hne
  have hp := Finset.max'_mem n.primeFactors hne
  have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
  obtain ⟨t,ht,he,_⟩ := hQ p hp
  have hmax (q : ℕ) (hq : q∈n.primeFactors) : q≤p := Finset.le_max' _ _ hq
  have htb := rowBound hh hs hpp hmax hsmall he
  have hrow := List.all_eq_true.mp rowsChecked p (primesSpec.mpr ⟨hpp,hsmall p hp⟩)
  have htest := List.all_eq_true.mp hrow t (List.mem_range'_1.mpr ⟨ht,by omega⟩)
  rw [← he,korseltSound hn hs hsmall hK] at htest
  simpa using htest

private theorem countLe :
    ((Finset.Icc 3 100000).filter (fun n => ¬ Nat.Prime n ∧ Squarefree n ∧
      ∀ p ∈ (Finset.Icc 2 n).filter Nat.Prime, p ∣ n → (p-1)∣(n-1))).card ≤ 16 := by
  have hs : ((Finset.Icc 3 100000).filter (fun n => ¬ Nat.Prime n ∧ Squarefree n ∧
      ∀ p ∈ (Finset.Icc 2 n).filter Nat.Prime, p ∣ n → (p-1)∣(n-1))) ⊆ known.toFinset := by
    intro n hn
    obtain ⟨hI,hc,hS,hK⟩ := Finset.mem_filter.mp hn
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hI
    apply List.mem_toFinset.mpr (classified hl hu hc hS ?_)
    intro p hp
    obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact hK p (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.two_le,
      Nat.le_of_dvd (by omega) hd⟩,hprime⟩) hd
  have hc : known.toFinset.card = 16 := by decide
  exact (Finset.card_le_card hs).trans_eq hc

private theorem logs :
    Real.log 16 ≤ (240823996532/1000000000000:ℝ)*Real.log 100000 := by
  -- Use the convergent series for log ((1+u)/(1-u)) at u = 1/3 and u = 1/9.
  have h2lo := Real.sum_range_le_log_div (x := (1/3:ℝ)) (by norm_num) (by norm_num) 20
  have h2hi := Real.log_div_le_sum_range_add (x := (1/3:ℝ)) (by norm_num) (by norm_num) 20
  have h5lo := Real.sum_range_le_log_div (x := (1/9:ℝ)) (by norm_num) (by norm_num) 20
  norm_num [Finset.sum_range_succ] at h2lo h2hi h5lo
  have huu : Real.log 2 ≤ (69314718055994532/100000000000000000:ℝ) := by linarith only [h2hi]
  have hlo : (69314718055994530/100000000000000000:ℝ) ≤ Real.log 2 := by linarith only [h2lo]
  have h54 : (22314355131420975/100000000000000000:ℝ) ≤ Real.log (5/4) := by
    have hEq : (5:ℝ)/4 = 1.25 := by norm_num
    rw [hEq]
    linarith only [h5lo]
  rw [show (16:ℝ)=2^4 by norm_num,show (100000:ℝ)=10^5 by norm_num,Real.log_pow,Real.log_pow,
    show (10:ℝ)=2^3*(5/4) by norm_num,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  norm_num
  linarith only [huu,hlo,h54]

theorem target_bound : target_pred (240823996532/1000000000000) := by
  unfold target_pred
  have hn := countLe
  by_cases hz : ((Finset.Icc 3 100000).filter (fun n => ¬ Nat.Prime n ∧ Squarefree n ∧
      ∀ p ∈ (Finset.Icc 2 n).filter Nat.Prime,p ∣ n → (p-1)∣(n-1))).card = 0
  · rw [hz,Nat.cast_zero,Real.log_zero]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  · apply le_trans _ logs
    exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) (by exact_mod_cast hn)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
